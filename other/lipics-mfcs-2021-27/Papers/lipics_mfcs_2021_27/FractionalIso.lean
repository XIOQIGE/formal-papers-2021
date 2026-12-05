module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Isomorphism, Iterated Degree Sequences, and Equitable Partitions

Proves the algebraic and combinatorial equivalences of Theorem 2 from Butti and Dalmau
(LIPIcs MFCS 2021, `doi:10.4230/LIPIcs.MFCS.2021.27`):

- `(1) ↔ (2) ↔ (3)`: equivalence between doubly stochastic intertwining matrices (`FracIso`),
  equality of iterated degree sequences (`SameIteratedDegreeSeq`), and existence of a common
  equitable partition (`HasCommonEquitablePartition`).
- Equivalence-relation properties (`FracIso.refl`, `FracIso.symm`, `FracIso.trans`) and
  isomorphism invariance (`FracIso.of_iso`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Basic Properties of `FracIso` -/

/-- Reflexivity of fractional isomorphism. -/
theorem FracIso.refl {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) : FracIso A A := by
  classical
  refine fracIso_iff.2 ⟨1, 1, isDoublyStochastic_one, isDoublyStochastic_one, fun l ↦ ?_⟩
  simp

/-- Symmetry of fractional isomorphism. -/
theorem FracIso.symm {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : FracIso A B) : FracIso B A := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := fracIso_iff.1 h
  refine fracIso_iff.2 ⟨Xᵀ, Yᵀ, hX.transpose, hY.transpose, fun l ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hXY l
  refine ⟨h2.symm, ?_⟩
  simp only [Matrix.transpose_transpose]
  exact h1.symm

private theorem isDoublyStochastic_mul {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {M : Matrix ι₃ ι₂ ℝ} {N : Matrix ι₂ ι₁ ℝ}
    (hM : IsDoublyStochastic M) (hN : IsDoublyStochastic N) :
    IsDoublyStochastic (M * N) := by
  refine isDoublyStochastic_iff.2 ⟨(isDoublyStochastic_iff.1 hM).1.mul
    (isDoublyStochastic_iff.1 hN).1, ?_⟩
  have ht : IsLeftStochastic ((M * N)ᵀ) := by
    rw [Matrix.transpose_mul]
    exact (isDoublyStochastic_iff.1 hN.transpose).1.mul
      (isDoublyStochastic_iff.1 hM.transpose).1
  have ht' := isLeftStochastic_iff.1 ht
  exact isRightStochastic_iff.2 ⟨fun i j ↦ ht'.1 j i, fun i ↦ ht'.2 i⟩

/-- Transitivity of fractional isomorphism. -/
theorem FracIso.trans {σ : RelSignature.{u}}
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : RelStructure σ α} {B : RelStructure σ β} {C : RelStructure σ γ}
    (h1 : FracIso A B) (h2 : FracIso B C) : FracIso A C := by
  obtain ⟨X₁, Y₁, hX₁, hY₁, hXY₁⟩ := fracIso_iff.1 h1
  obtain ⟨X₂, Y₂, hX₂, hY₂, hXY₂⟩ := fracIso_iff.1 h2
  refine fracIso_iff.2 ⟨X₂ * X₁, Y₂ * Y₁, isDoublyStochastic_mul hX₂ hX₁,
    isDoublyStochastic_mul hY₂ hY₁, fun l ↦ ?_⟩
  obtain ⟨ha1, hb1⟩ := hXY₁ l
  obtain ⟨ha2, hb2⟩ := hXY₂ l
  constructor
  · calc (X₂ * X₁) * incMatrix A l
        = X₂ * (X₁ * incMatrix A l) := Matrix.mul_assoc _ _ _
      _ = X₂ * (incMatrix B l * Y₁) := by rw [ha1]
      _ = (X₂ * incMatrix B l) * Y₁ := (Matrix.mul_assoc _ _ _).symm
      _ = (incMatrix C l * Y₂) * Y₁ := by rw [ha2]
      _ = incMatrix C l * (Y₂ * Y₁) := Matrix.mul_assoc _ _ _
  · rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc incMatrix A l * (Y₁ᵀ * Y₂ᵀ)
        = (incMatrix A l * Y₁ᵀ) * Y₂ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (X₁ᵀ * incMatrix B l) * Y₂ᵀ := by rw [hb1]
      _ = X₁ᵀ * (incMatrix B l * Y₂ᵀ) := Matrix.mul_assoc _ _ _
      _ = X₁ᵀ * (X₂ᵀ * incMatrix C l) := by rw [hb2]
      _ = (X₁ᵀ * X₂ᵀ) * incMatrix C l := (Matrix.mul_assoc _ _ _).symm

/-- Isomorphic structures are fractionally isomorphic. -/
theorem FracIso.of_iso {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (e : RelIso A B) : FracIso A B := by
  classical
  let eC : Constraint A ≃ Constraint B :=
    { toFun := fun c ↦ ⟨c.rel, e.toEquiv ∘ c.tuple, e.map_rel_iff.2 c.mem⟩
      invFun := fun c ↦ ⟨c.rel, e.toEquiv.symm ∘ c.tuple, by
        have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ c.tuple) = c.tuple := by
          funext i; exact e.toEquiv.apply_symm_apply (c.tuple i)
        exact e.map_rel_iff.1 (hcomp.symm ▸ c.mem)⟩
      left_inv := fun c ↦ by
        ext
        · rfl
        · exact heq_of_eq (funext fun i ↦ e.toEquiv.symm_apply_apply (c.tuple i))
      right_inv := fun c ↦ by
        ext
        · rfl
        · exact heq_of_eq (funext fun i ↦ e.toEquiv.apply_symm_apply (c.tuple i)) }
  let X : Matrix β α ℝ := Matrix.of fun b a ↦ if b = e.toEquiv a then 1 else 0
  let Y : Matrix (Constraint B) (Constraint A) ℝ :=
    Matrix.of fun cB cA ↦ if cB = eC cA then 1 else 0
  have hX : IsDoublyStochastic X := by
    refine isDoublyStochastic_iff.2
      ⟨isLeftStochastic_iff.2 ⟨fun b a ↦ by dsimp [X]; split_ifs <;> linarith, fun a ↦ ?_⟩,
       isRightStochastic_iff.2 ⟨fun b a ↦ by dsimp [X]; split_ifs <;> linarith, fun b ↦ ?_⟩⟩
    · simp [X]
    · rw [Finset.sum_eq_single (e.toEquiv.symm b)]
      · simp [X]
      · intro a _ ha
        have : b ≠ e.toEquiv a := fun h ↦ ha (e.toEquiv.symm_apply_eq.2 h).symm
        simp [X, this]
      · intro hne; exact (hne (Finset.mem_univ _)).elim
  have hY : IsDoublyStochastic Y := by
    refine isDoublyStochastic_iff.2
      ⟨isLeftStochastic_iff.2 ⟨fun cB cA ↦ by dsimp [Y]; split_ifs <;> linarith, fun cA ↦ ?_⟩,
       isRightStochastic_iff.2 ⟨fun cB cA ↦ by dsimp [Y]; split_ifs <;> linarith, fun cB ↦ ?_⟩⟩
    · simp [Y]
    · rw [Finset.sum_eq_single (eC.symm cB)]
      · simp [Y]
      · intro cA _ hcA
        have : cB ≠ eC cA := fun h ↦ hcA (eC.symm_apply_eq.2 h).symm
        simp [Y, this]
      · intro hne; exact (hne (Finset.mem_univ _)).elim
  have hlab : ∀ (a : α) (c : Constraint A) (l : Label σ),
      HasLabel A a c l ↔ HasLabel B (e.toEquiv a) (eC c) l := by
    intro a c l
    rw [hasLabel_iff, hasLabel_iff]
    constructor
    · rintro ⟨hR, hpos⟩
      refine ⟨hR, fun i ↦ ?_⟩
      change e.toEquiv (c.tuple i) = e.toEquiv a ↔ (hR ▸ i) ∈ l.pos
      rw [e.toEquiv.injective.eq_iff]
      exact hpos i
    · rintro ⟨hR, hpos⟩
      refine ⟨hR, fun i ↦ ?_⟩
      have hi := hpos i
      change e.toEquiv (c.tuple i) = e.toEquiv a ↔ (hR ▸ i) ∈ l.pos at hi
      rwa [e.toEquiv.injective.eq_iff] at hi
  refine fracIso_iff.2 ⟨X, Y, hX, hY, fun l ↦ ⟨?_, ?_⟩⟩
  · ext b cA
    simp only [Matrix.mul_apply, X, Y, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.toEquiv.symm b), Finset.sum_eq_single (eC cA)]
    · simp only [Equiv.apply_symm_apply, ite_true, one_mul, mul_one]
      by_cases h : HasLabel A (e.toEquiv.symm b) cA l
      · have hb : HasLabel B b (eC cA) l := by
          simpa only [Equiv.apply_symm_apply] using (hlab (e.toEquiv.symm b) cA l).1 h
        rw [incMatrix_apply_of_hasLabel h, incMatrix_apply_of_hasLabel hb]
      · have hb : ¬HasLabel B b (eC cA) l := fun hb ↦
          h ((hlab (e.toEquiv.symm b) cA l).2 (by simpa only [Equiv.apply_symm_apply] using hb))
        rw [incMatrix_apply_of_not_hasLabel h, incMatrix_apply_of_not_hasLabel hb]
    · intro cB _ hcB; simp [hcB]
    · intro hne; exact (hne (Finset.mem_univ _)).elim
    · intro a _ ha
      have : b ≠ e.toEquiv a := fun h ↦ ha (e.toEquiv.symm_apply_eq.2 h).symm
      simp [this]
    · intro hne; exact (hne (Finset.mem_univ _)).elim
  · ext a cB
    simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply]
    rw [Finset.sum_eq_single (eC.symm cB), Finset.sum_eq_single (e.toEquiv a)]
    · simp only [Equiv.apply_symm_apply, ite_true, one_mul, mul_one]
      by_cases h : HasLabel A a (eC.symm cB) l
      · have hb : HasLabel B (e.toEquiv a) cB l := by
          simpa only [Equiv.apply_symm_apply] using (hlab a (eC.symm cB) l).1 h
        rw [incMatrix_apply_of_hasLabel h, incMatrix_apply_of_hasLabel hb]
      · have hb : ¬HasLabel B (e.toEquiv a) cB l := fun hb ↦
          h ((hlab a (eC.symm cB) l).2 (by simpa only [Equiv.apply_symm_apply] using hb))
        rw [incMatrix_apply_of_not_hasLabel h, incMatrix_apply_of_not_hasLabel hb]
    · intro b _ hb; simp [hb]
    · intro hne; exact (hne (Finset.mem_univ _)).elim
    · intro cA _ hcA
      have : cB ≠ eC cA := fun h ↦ hcA (eC.symm_apply_eq.2 h).symm
      simp [this]
    · intro hne; exact (hne (Finset.mem_univ _)).elim

/-! ### 2. `(3) → (1)`: Common Equitable Partition Implies Fractional Isomorphism -/

/-- Theorem 2 `(3) → (1)`: structures with a common equitable partition are fractionally
isomorphic. -/
theorem fracIso_of_hasCommonEquitablePartition {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : HasCommonEquitablePartition A B) : FracIso A B := by
  classical
  obtain ⟨m, n, pA, pB, qA, qB, cParam, dParam, hpCard, hqCard, hcA, hcB, hdA, hdB⟩ :=
    hasCommonEquitablePartition_iff.1 h
  let sizeP : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun a : α ↦ pA a = i).card
  let sizeQ : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun c : Constraint A ↦ qA c = j).card
  have hcardP_A : ∀ i, Nat.card {a : α // pA a = i} = sizeP i := fun i ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardP_B : ∀ i, (Finset.univ.filter fun b : β ↦ pB b = i).card = sizeP i := fun i ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hpCard i, hcardP_A i]
  have hcardQ_A : ∀ j, Nat.card {c : Constraint A // qA c = j} = sizeQ j := fun j ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardQ_B : ∀ j, (Finset.univ.filter fun c : Constraint B ↦ qB c = j).card = sizeQ j :=
    fun j ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hqCard j, hcardQ_A j]
  have hdouble : ∀ i j l, sizeP i * cParam i j l = sizeQ j * dParam j i l := by
    intro i j l
    have hlhs : ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = i),
        (Finset.univ.filter (fun c : Constraint A ↦ qA c = j ∧ HasLabel A a c l)).card =
        sizeP i * cParam i j l := by
      calc ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = i),
            (Finset.univ.filter (fun c : Constraint A ↦ qA c = j ∧ HasLabel A a c l)).card
          = ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = i), cParam i j l := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have hpa : pA a = i := (Finset.mem_filter.1 ha).2
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact hcA i a j l hpa
        _ = sizeP i * cParam i j l := by simp [sizeP]
    have hrhs : ∑ c ∈ Finset.univ.filter (fun c : Constraint A ↦ qA c = j),
        (Finset.univ.filter (fun a : α ↦ pA a = i ∧ HasLabel A a c l)).card =
        sizeQ j * dParam j i l := by
      calc ∑ c ∈ Finset.univ.filter (fun c : Constraint A ↦ qA c = j),
            (Finset.univ.filter (fun a : α ↦ pA a = i ∧ HasLabel A a c l)).card
          = ∑ c ∈ Finset.univ.filter (fun c : Constraint A ↦ qA c = j), dParam j i l := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            have hqc : qA c = j := (Finset.mem_filter.1 hc).2
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact hdA j c i l hqc
        _ = sizeQ j * dParam j i l := by simp [sizeQ]
    rw [← hlhs, ← hrhs]
    simp only [Finset.card_filter]
    rw [Finset.sum_filter, Finset.sum_filter]
    have hL : (∑ a : α, if pA a = i then ∑ c : Constraint A,
          if qA c = j ∧ HasLabel A a c l then 1 else 0 else 0) =
        ∑ a : α, ∑ c : Constraint A,
          if pA a = i ∧ qA c = j ∧ HasLabel A a c l then 1 else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases hpa : pA a = i
        · simp [hpa]
        · simp [hpa]
    have hR : (∑ c : Constraint A, if qA c = j then ∑ a : α,
          if pA a = i ∧ HasLabel A a c l then 1 else 0 else 0) =
        ∑ c : Constraint A, ∑ a : α,
          if pA a = i ∧ qA c = j ∧ HasLabel A a c l then 1 else 0 :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases hqc : qA c = j
        · simp [hqc]
        · simp [hqc]
    rw [hL, hR, Finset.sum_comm]
  let X : Matrix β α ℝ :=
    Matrix.of fun b a ↦ if pB b = pA a then (1 : ℝ) / (sizeP (pA a) : ℝ) else 0
  let Y : Matrix (Constraint B) (Constraint A) ℝ :=
    Matrix.of fun cB cA ↦ if qB cB = qA cA then (1 : ℝ) / (sizeQ (qA cA) : ℝ) else 0
  have hsizeP_pos : ∀ a : α, 0 < sizeP (pA a) := fun a ↦
    Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩⟩
  have hsizeP_pos_B : ∀ b : β, 0 < sizeP (pB b) := fun b ↦ by
    rw [← hcardP_B (pB b)]
    exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩⟩
  have hsizeQ_pos : ∀ c : Constraint A, 0 < sizeQ (qA c) := fun c ↦
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩⟩
  have hsizeQ_pos_B : ∀ c : Constraint B, 0 < sizeQ (qB c) := fun c ↦ by
    rw [← hcardQ_B (qB c)]
    exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩⟩
  have hX : IsDoublyStochastic X := by
    refine isDoublyStochastic_iff.2
      ⟨isLeftStochastic_iff.2 ⟨fun b a ↦ by dsimp [X]; split_ifs <;> positivity, fun a ↦ ?_⟩,
       isRightStochastic_iff.2 ⟨fun b a ↦ by dsimp [X]; split_ifs <;> positivity, fun b ↦ ?_⟩⟩
    · simp only [X, Matrix.of_apply, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, hcardP_B (pA a)]
      have hne : (sizeP (pA a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeP_pos a))
      field_simp [hne]
    · have hsum : ∑ a : α, X b a =
          ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = pB b), (1 : ℝ) / (sizeP (pB b) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [X, Matrix.of_apply]
        by_cases hpa : pA a = pB b
        · simp [hpa]
        · have : pB b ≠ pA a := Ne.symm hpa
          simp [hpa, this]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hne : (sizeP (pB b) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeP_pos_B b))
      change (sizeP (pB b) : ℝ) * (1 / (sizeP (pB b) : ℝ)) = 1
      field_simp [hne]
  have hY : IsDoublyStochastic Y := by
    refine isDoublyStochastic_iff.2
      ⟨isLeftStochastic_iff.2 ⟨fun cB cA ↦ by dsimp [Y]; split_ifs <;> positivity, fun cA ↦ ?_⟩,
       isRightStochastic_iff.2 ⟨fun cB cA ↦ by dsimp [Y]; split_ifs <;> positivity, fun cB ↦ ?_⟩⟩
    · simp only [Y, Matrix.of_apply, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, hcardQ_B (qA cA)]
      have hne : (sizeQ (qA cA) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeQ_pos cA))
      field_simp [hne]
    · have hsum : ∑ cA : Constraint A, Y cB cA =
          ∑ cA ∈ Finset.univ.filter (fun cA : Constraint A ↦ qA cA = qB cB),
            (1 : ℝ) / (sizeQ (qB cB) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun cA _ ↦ ?_
        dsimp only [Y, Matrix.of_apply]
        by_cases hqc : qA cA = qB cB
        · simp [hqc]
        · have : qB cB ≠ qA cA := Ne.symm hqc
          simp [hqc, this]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hne : (sizeQ (qB cB) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeQ_pos_B cB))
      change (sizeQ (qB cB) : ℝ) * (1 / (sizeQ (qB cB) : ℝ)) = 1
      field_simp [hne]
  refine fracIso_iff.2 ⟨X, Y, hX, hY, fun l ↦ ⟨?_, ?_⟩⟩
  · ext b cA
    simp only [Matrix.mul_apply, X, Y, Matrix.of_apply]
    have hlhs : ∑ a : α, (if pB b = pA a then (1 : ℝ) / (sizeP (pA a) : ℝ) else 0) *
          incMatrix A l a cA =
        (dParam (qA cA) (pB b) l : ℝ) / (sizeP (pB b) : ℝ) := by
      have hrew : ∑ a : α, (if pB b = pA a then (1 : ℝ) / (sizeP (pA a) : ℝ) else 0) *
            incMatrix A l a cA =
          ∑ a ∈ Finset.univ.filter (fun a : α ↦ pA a = pB b ∧ HasLabel A a cA l),
            (1 : ℝ) / (sizeP (pB b) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hpa : pA a = pB b
        · by_cases hlab : HasLabel A a cA l
          · simp [hpa, incMatrix_apply_of_hasLabel hlab, hlab]
          · simp [hpa, incMatrix_apply_of_not_hasLabel hlab, hlab]
        · have : pB b ≠ pA a := Ne.symm hpa
          simp [hpa, this]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun a : α ↦ pA a = pB b ∧ HasLabel A a cA l).card =
          dParam (qA cA) (pB b) l := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hdA (qA cA) cA (pB b) l rfl
      rw [hcnt]; ring
    have hrhs : ∑ cB : Constraint B, incMatrix B l b cB *
          (if qB cB = qA cA then (1 : ℝ) / (sizeQ (qA cA) : ℝ) else 0) =
        (cParam (pB b) (qA cA) l : ℝ) / (sizeQ (qA cA) : ℝ) := by
      have hrew : ∑ cB : Constraint B, incMatrix B l b cB *
            (if qB cB = qA cA then (1 : ℝ) / (sizeQ (qA cA) : ℝ) else 0) =
          ∑ cB ∈ Finset.univ.filter (fun cB : Constraint B ↦ qB cB = qA cA ∧ HasLabel B b cB l),
            (1 : ℝ) / (sizeQ (qA cA) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun cB _ ↦ ?_
        by_cases hqc : qB cB = qA cA
        · by_cases hlab : HasLabel B b cB l
          · simp [hqc, incMatrix_apply_of_hasLabel hlab, hlab]
          · simp [hqc, incMatrix_apply_of_not_hasLabel hlab, hlab]
        · simp [hqc]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun cB : Constraint B ↦
            qB cB = qA cA ∧ HasLabel B b cB l).card =
          cParam (pB b) (qA cA) l := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hcB (pB b) b (qA cA) l rfl
      rw [hcnt]; ring
    rw [hlhs, hrhs]
    have hPne : (sizeP (pB b) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeP_pos_B b))
    have hQne : (sizeQ (qA cA) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeQ_pos cA))
    have hd_real : (sizeP (pB b) : ℝ) * (cParam (pB b) (qA cA) l : ℝ) =
        (sizeQ (qA cA) : ℝ) * (dParam (qA cA) (pB b) l : ℝ) := by
      exact_mod_cast hdouble (pB b) (qA cA) l
    field_simp [hPne, hQne]
    linarith
  · ext a cB
    simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply]
    have hlhs : ∑ cA : Constraint A, incMatrix A l a cA *
          (if qB cB = qA cA then (1 : ℝ) / (sizeQ (qA cA) : ℝ) else 0) =
        (cParam (pA a) (qB cB) l : ℝ) / (sizeQ (qB cB) : ℝ) := by
      have hrew : ∑ cA : Constraint A, incMatrix A l a cA *
            (if qB cB = qA cA then (1 : ℝ) / (sizeQ (qA cA) : ℝ) else 0) =
          ∑ cA ∈ Finset.univ.filter (fun cA : Constraint A ↦ qA cA = qB cB ∧ HasLabel A a cA l),
            (1 : ℝ) / (sizeQ (qB cB) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun cA _ ↦ ?_
        by_cases hqc : qA cA = qB cB
        · by_cases hlab : HasLabel A a cA l
          · simp [hqc, incMatrix_apply_of_hasLabel hlab, hlab]
          · simp [hqc, incMatrix_apply_of_not_hasLabel hlab, hlab]
        · have : qB cB ≠ qA cA := Ne.symm hqc
          simp [hqc, this]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun cA : Constraint A ↦
            qA cA = qB cB ∧ HasLabel A a cA l).card =
          cParam (pA a) (qB cB) l := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hcA (pA a) a (qB cB) l rfl
      rw [hcnt]; ring
    have hrhs : ∑ b : β, (if pB b = pA a then (1 : ℝ) / (sizeP (pA a) : ℝ) else 0) *
          incMatrix B l b cB =
        (dParam (qB cB) (pA a) l : ℝ) / (sizeP (pA a) : ℝ) := by
      have hrew : ∑ b : β, (if pB b = pA a then (1 : ℝ) / (sizeP (pA a) : ℝ) else 0) *
            incMatrix B l b cB =
          ∑ b ∈ Finset.univ.filter (fun b : β ↦ pB b = pA a ∧ HasLabel B b cB l),
            (1 : ℝ) / (sizeP (pA a) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hpb : pB b = pA a
        · by_cases hlab : HasLabel B b cB l
          · simp [hpb, incMatrix_apply_of_hasLabel hlab, hlab]
          · simp [hpb, incMatrix_apply_of_not_hasLabel hlab, hlab]
        · simp [hpb]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun b : β ↦ pB b = pA a ∧ HasLabel B b cB l).card =
          dParam (qB cB) (pA a) l := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hdB (qB cB) cB (pA a) l rfl
      rw [hcnt]; ring
    rw [hlhs, hrhs]
    have hPne : (sizeP (pA a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeP_pos a))
    have hQne : (sizeQ (qB cB) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hsizeQ_pos_B cB))
    have hd_real : (sizeP (pA a) : ℝ) * (cParam (pA a) (qB cB) l : ℝ) =
        (sizeQ (qB cB) : ℝ) * (dParam (qB cB) (pA a) l : ℝ) := by
      exact_mod_cast hdouble (pA a) (qB cB) l
    field_simp [hPne, hQne]
    linarith

/-! ### 3. `(1) → (2)`: Fractional Isomorphism Implies Same Iterated Degree Sequence -/

/-- Sum-of-squares intertwining rigidity for doubly stochastic matrices: if `X *ᵥ uA = uB` and
`Xᵀ *ᵥ uB = uA`, then `uA a = uB b` whenever `X b a > 0`. -/
theorem eq_of_doublyStochastic_intertwine {α β : Type*} [Fintype α] [Fintype β]
    {X : Matrix β α ℝ} (hX : IsDoublyStochastic X)
    {uA : α → ℝ} {uB : β → ℝ}
    (h1 : X *ᵥ uA = uB) (h2 : Xᵀ *ᵥ uB = uA)
    {a : α} {b : β} (hpos : 0 < X b a) : uA a = uB b := by
  have hXL := isLeftStochastic_iff.1 (isDoublyStochastic_iff.1 hX).1
  have hXR := isRightStochastic_iff.1 (isDoublyStochastic_iff.1 hX).2
  have hnorm : ∑ a' : α, (uA a') ^ 2 = ∑ b' : β, (uB b') ^ 2 := by
    calc ∑ a' : α, (uA a') ^ 2
        = ∑ a' : α, uA a' * (Xᵀ *ᵥ uB) a' := by
          refine Finset.sum_congr rfl fun a' _ ↦ by rw [h2, sq]
      _ = ∑ a' : α, ∑ b' : β, uA a' * (X b' a' * uB b') := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      _ = ∑ b' : β, ∑ a' : α, uB b' * (X b' a' * uA a') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
      _ = ∑ b' : β, uB b' * (X *ᵥ uA) b' := by
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ b' : β, (uB b') ^ 2 := by
          refine Finset.sum_congr rfl fun b' _ ↦ by rw [h1, sq]
  have hsq_sum : ∑ a' : α, ∑ b' : β, X b' a' * (uA a' - uB b') ^ 2 = 0 := by
    have hexp : ∑ a' : α, ∑ b' : β, X b' a' * (uA a' - uB b') ^ 2 =
        (∑ a' : α, (∑ b' : β, X b' a') * (uA a') ^ 2) -
        2 * (∑ b' : β, uB b' * (X *ᵥ uA) b') +
        (∑ b' : β, (∑ a' : α, X b' a') * (uB b') ^ 2) := by
      have hstep : ∀ a' : α, ∑ b' : β, X b' a' * (uA a' - uB b') ^ 2 =
          (∑ b' : β, X b' a' * (uA a') ^ 2) -
          (∑ b' : β, 2 * (uB b' * (X b' a' * uA a'))) +
          (∑ b' : β, X b' a' * (uB b') ^ 2) := fun a' ↦ by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b' _ ↦ by ring
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1' : ∑ a' : α, ∑ b' : β, X b' a' * (uA a') ^ 2 =
          ∑ a' : α, (∑ b' : β, X b' a') * (uA a') ^ 2 :=
        Finset.sum_congr rfl fun a' _ ↦ (Finset.sum_mul _ _ _).symm
      have h2' : ∑ a' : α, ∑ b' : β, 2 * (uB b' * (X b' a' * uA a')) =
          2 * ∑ b' : β, uB b' * (X *ᵥ uA) b' := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      have h3' : ∑ a' : α, ∑ b' : β, X b' a' * (uB b') ^ 2 =
          ∑ b' : β, (∑ a' : α, X b' a') * (uB b') ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ ↦ (Finset.sum_mul _ _ _).symm
      rw [h1', h2', h3']
    rw [hexp]
    have hA : ∑ a' : α, (∑ b' : β, X b' a') * (uA a') ^ 2 = ∑ a' : α, (uA a') ^ 2 :=
      Finset.sum_congr rfl fun a' _ ↦ by rw [hXL.2 a', one_mul]
    have hB : ∑ b' : β, (∑ a' : α, X b' a') * (uB b') ^ 2 = ∑ b' : β, (uB b') ^ 2 :=
      Finset.sum_congr rfl fun b' _ ↦ by rw [hXR.2 b', one_mul]
    have hmid : ∑ b' : β, uB b' * (X *ᵥ uA) b' = ∑ b' : β, (uB b') ^ 2 :=
      Finset.sum_congr rfl fun b' _ ↦ by rw [h1, sq]
    rw [hA, hB, hmid, hnorm]
    ring
  have hterm_zero : X b a * (uA a - uB b) ^ 2 = 0 := by
    have ha_zero : ∑ b' : β, X b' a * (uA a - uB b') ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
        Finset.sum_nonneg fun b' _ ↦ mul_nonneg (hXL.1 b' a') (sq_nonneg _)).1
        hsq_sum a (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
      mul_nonneg (hXL.1 b' a) (sq_nonneg _)).1 ha_zero b (Finset.mem_univ b)
  have hsq_zero : (uA a - uB b) ^ 2 = 0 := (mul_eq_zero.1 hterm_zero).resolve_left (ne_of_gt hpos)
  linarith [sq_eq_zero_iff.1 hsq_zero]

/-- If `X` is doubly stochastic and its support preserves `fA` and `fB`, then `fA` and `fB`
induce identical color multisets. -/
theorem multiset_map_eq_of_doublyStochastic_support {α β γ : Type*}
    [Fintype α] [Fintype β] {X : Matrix β α ℝ} (hX : IsDoublyStochastic X)
    {fA : α → γ} {fB : β → γ} (hsupp : ∀ a b, 0 < X b a → fA a = fB b) :
    (Finset.univ : Finset α).val.map fA = (Finset.univ : Finset β).val.map fB := by
  classical
  have hXL := isLeftStochastic_iff.1 (isDoublyStochastic_iff.1 hX).1
  have hXR := isRightStochastic_iff.1 (isDoublyStochastic_iff.1 hX).2
  refine Multiset.ext.2 fun c ↦ ?_
  have hcntA : ((Finset.univ : Finset α).val.map fA).count c =
      (Finset.univ.filter fun a : α ↦ fA a = c).card := by
    rw [Multiset.count_map, Finset.card_def, ← Finset.filter_val]
    congr 2; ext a; simp only [Finset.mem_filter, eq_comm]
  have hcntB : ((Finset.univ : Finset β).val.map fB).count c =
      (Finset.univ.filter fun b : β ↦ fB b = c).card := by
    rw [Multiset.count_map, Finset.card_def, ← Finset.filter_val]
    congr 2; ext b; simp only [Finset.mem_filter, eq_comm]
  rw [hcntA, hcntB]
  suffices hR : ((Finset.univ.filter fun a : α ↦ fA a = c).card : ℝ) =
      ((Finset.univ.filter fun b : β ↦ fB b = c).card : ℝ) by
    exact_mod_cast hR
  calc ((Finset.univ.filter fun a : α ↦ fA a = c).card : ℝ)
      = ∑ a ∈ Finset.univ.filter (fun a : α ↦ fA a = c), (1 : ℝ) := by simp
    _ = ∑ a ∈ Finset.univ.filter (fun a : α ↦ fA a = c), ∑ b : β, X b a :=
        Finset.sum_congr rfl fun a _ ↦ (hXL.2 a).symm
    _ = ∑ a ∈ Finset.univ.filter (fun a : α ↦ fA a = c),
          ∑ b ∈ Finset.univ.filter (fun b : β ↦ fB b = c), X b a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : fB b = c
        · simp [hb]
        · have hzero : X b a = 0 := by
            rcases lt_or_eq_of_le (hXL.1 b a) with hpos | heq
            · exact (hb ((hsupp a b hpos).symm.trans (Finset.mem_filter.1 ha).2)).elim
            · exact heq.symm
          simp [hb, hzero]
    _ = ∑ b ∈ Finset.univ.filter (fun b : β ↦ fB b = c),
          ∑ a ∈ Finset.univ.filter (fun a : α ↦ fA a = c), X b a := Finset.sum_comm
    _ = ∑ b ∈ Finset.univ.filter (fun b : β ↦ fB b = c), ∑ a : α, X b a := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : fA a = c
        · simp [ha]
        · have hzero : X b a = 0 := by
            rcases lt_or_eq_of_le (hXL.1 b a) with hpos | heq
            · exact (ha ((hsupp a b hpos).trans (Finset.mem_filter.1 hb).2)).elim
            · exact heq.symm
          simp [ha, hzero]
    _ = ∑ b ∈ Finset.univ.filter (fun b : β ↦ fB b = c), (1 : ℝ) :=
        Finset.sum_congr rfl fun b _ ↦ hXR.2 b
    _ = ((Finset.univ.filter fun b : β ↦ fB b = c).card : ℝ) := by simp

/-- Indicator intertwining from support preservation of a doubly stochastic matrix. -/
theorem mulVec_indicator_of_support {α β γ : Type*} [Fintype α] [Fintype β]
    {X : Matrix β α ℝ} (hX : IsDoublyStochastic X)
    {fA : α → γ} {fB : β → γ} (hsupp : ∀ a b, 0 < X b a → fA a = fB b) (c : γ) :
    let vA : α → ℝ := fun a ↦ @ite ℝ (fA a = c) (Classical.propDecidable _) 1 0
    let vB : β → ℝ := fun b ↦ @ite ℝ (fB b = c) (Classical.propDecidable _) 1 0
    X *ᵥ vA = vB ∧ Xᵀ *ᵥ vB = vA := by
  classical
  have hXL := isLeftStochastic_iff.1 (isDoublyStochastic_iff.1 hX).1
  have hXR := isRightStochastic_iff.1 (isDoublyStochastic_iff.1 hX).2
  dsimp only
  constructor
  · ext b
    simp only [Matrix.mulVec, dotProduct]
    by_cases hb : fB b = c
    · simp only [hb, ite_true]
      calc ∑ a : α, X b a * (if fA a = c then (1 : ℝ) else 0)
          = ∑ a : α, X b a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rcases lt_or_eq_of_le (hXL.1 b a) with hpos | heq
            · have ha : fA a = c := (hsupp a b hpos).trans hb
              simp [ha]
            · simp [← heq]
        _ = 1 := hXR.2 b
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rcases lt_or_eq_of_le (hXL.1 b a) with hpos | heq
      · have ha : fA a ≠ c := fun h ↦ hb ((hsupp a b hpos).symm.trans h)
        simp [ha]
      · simp [← heq]
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases ha : fA a = c
    · simp only [ha, ite_true]
      calc ∑ b : β, X b a * (if fB b = c then (1 : ℝ) else 0)
          = ∑ b : β, X b a := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rcases lt_or_eq_of_le (hXL.1 b a) with hpos | heq
            · have hb : fB b = c := (hsupp a b hpos).symm.trans ha
              simp [hb]
            · simp [← heq]
        _ = 1 := hXL.2 a
    · simp only [ha, ite_false]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rcases lt_or_eq_of_le (hXL.1 b a) with hpos | heq
      · have hb : fB b ≠ c := fun h ↦ ha ((hsupp a b hpos).trans h)
        simp [hb]
      · simp [← heq]

/-- Theorem 2 `(1) → (2)`: fractionally isomorphic structures have the same iterated degree
sequence. -/
theorem sameIteratedDegreeSeq_of_fracIso {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : FracIso A B) : SameIteratedDegreeSeq A B := by
  classical
  obtain ⟨X, Y, hX, hY, hXY⟩ := fracIso_iff.1 h
  have hsupp : ∀ k : ℕ,
      (∀ a b, 0 < X b a → iteratedDegree A k (.inl a) = iteratedDegree B k (.inl b)) ∧
      (∀ cA cB, 0 < Y cB cA → iteratedDegree A k (.inr cA) = iteratedDegree B k (.inr cB)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun a b _ ↦ (iteratedDegree_zero_inl A a).trans (iteratedDegree_zero_inl B b).symm,
        fun cA cB _ ↦ (iteratedDegree_zero_inr A cA).trans (iteratedDegree_zero_inr B cB).symm⟩
    | succ k ih =>
      obtain ⟨ihV, ihC⟩ := ih
      constructor
      · intro a b hpos
        refine Multiset.ext.2 fun ⟨l, col⟩ ↦ ?_
        let vA : Constraint A → ℝ := fun c ↦ if iteratedDegree A k (.inr c) = col then 1 else 0
        let vB : Constraint B → ℝ := fun c ↦ if iteratedDegree B k (.inr c) = col then 1 else 0
        have hv := mulVec_indicator_of_support hY ihC col
        have h1 : X *ᵥ (incMatrix A l *ᵥ vA) = incMatrix B l *ᵥ vB := by
          rw [Matrix.mulVec_mulVec, (hXY l).1, ← Matrix.mulVec_mulVec, hv.1]
        have h2 : Xᵀ *ᵥ (incMatrix B l *ᵥ vB) = incMatrix A l *ᵥ vA := by
          rw [Matrix.mulVec_mulVec, ← (hXY l).2, ← Matrix.mulVec_mulVec, hv.2]
        have heq := eq_of_doublyStochastic_intertwine hX h1 h2 hpos
        have hcntA : ((iteratedDegree A (k + 1) (.inl a)).count (l, col) : ℝ) =
            (incMatrix A l *ᵥ vA) a := by
          rw [iteratedDegree_succ_inl]
          simp only [Multiset.count_map, Matrix.mulVec, dotProduct, vA]
          rw [show (Multiset.filter (fun c ↦ (l, col) =
              (matrixLabel A a c, iteratedDegree A k (.inr c))) Finset.univ.val).card =
              (Finset.univ.filter fun c ↦
                matrixLabel A a c = l ∧ iteratedDegree A k (.inr c) = col).card from by
            rw [Finset.card_def, ← Finset.filter_val]
            congr 2; ext c; simp only [Prod.mk.injEq, eq_comm]]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hlab : HasLabel A a c l
          · have hml : matrixLabel A a c = l := (hasLabel_iff_matrixLabel_eq A a c l).1 hlab
            by_cases hcol : iteratedDegree A k (.inr c) = col <;>
              simp [hml, hcol, incMatrix_apply_of_hasLabel hlab]
          · have hml : matrixLabel A a c ≠ l := fun h ↦
              hlab ((hasLabel_iff_matrixLabel_eq A a c l).2 h)
            simp [hml, incMatrix_apply_of_not_hasLabel hlab]
        have hcntB : ((iteratedDegree B (k + 1) (.inl b)).count (l, col) : ℝ) =
            (incMatrix B l *ᵥ vB) b := by
          rw [iteratedDegree_succ_inl]
          simp only [Multiset.count_map, Matrix.mulVec, dotProduct, vB]
          rw [show (Multiset.filter (fun c ↦ (l, col) =
              (matrixLabel B b c, iteratedDegree B k (.inr c))) Finset.univ.val).card =
              (Finset.univ.filter fun c ↦
                matrixLabel B b c = l ∧ iteratedDegree B k (.inr c) = col).card from by
            rw [Finset.card_def, ← Finset.filter_val]
            congr 2; ext c; simp only [Prod.mk.injEq, eq_comm]]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hlab : HasLabel B b c l
          · have hml : matrixLabel B b c = l := (hasLabel_iff_matrixLabel_eq B b c l).1 hlab
            by_cases hcol : iteratedDegree B k (.inr c) = col <;>
              simp [hml, hcol, incMatrix_apply_of_hasLabel hlab]
          · have hml : matrixLabel B b c ≠ l := fun h ↦
              hlab ((hasLabel_iff_matrixLabel_eq B b c l).2 h)
            simp [hml, incMatrix_apply_of_not_hasLabel hlab]
        exact_mod_cast hcntA.trans (heq.trans hcntB.symm)
      · intro cA cB hpos
        refine Multiset.ext.2 fun ⟨l, col⟩ ↦ ?_
        let wA : α → ℝ := fun a ↦ if iteratedDegree A k (.inl a) = col then 1 else 0
        let wB : β → ℝ := fun b ↦ if iteratedDegree B k (.inl b) = col then 1 else 0
        have hw := mulVec_indicator_of_support hX ihV col
        have htr1 : Y * (incMatrix A l)ᵀ = (incMatrix B l)ᵀ * X := by
          have := congrArg Matrix.transpose (hXY l).2
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
        have htr2 : Yᵀ * (incMatrix B l)ᵀ = (incMatrix A l)ᵀ * Xᵀ := by
          have := congrArg Matrix.transpose (hXY l).1
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this.symm
        have h1 : Y *ᵥ ((incMatrix A l)ᵀ *ᵥ wA) = (incMatrix B l)ᵀ *ᵥ wB := by
          rw [Matrix.mulVec_mulVec, htr1, ← Matrix.mulVec_mulVec, hw.1]
        have h2 : Yᵀ *ᵥ ((incMatrix B l)ᵀ *ᵥ wB) = (incMatrix A l)ᵀ *ᵥ wA := by
          rw [Matrix.mulVec_mulVec, htr2, ← Matrix.mulVec_mulVec, hw.2]
        have heq := eq_of_doublyStochastic_intertwine hY h1 h2 hpos
        have hcntA : ((iteratedDegree A (k + 1) (.inr cA)).count (l, col) : ℝ) =
            ((incMatrix A l)ᵀ *ᵥ wA) cA := by
          rw [iteratedDegree_succ_inr]
          simp only [Multiset.count_map, Matrix.mulVec, dotProduct, Matrix.transpose_apply, wA]
          rw [show (Multiset.filter (fun a ↦ (l, col) =
              (matrixLabel A a cA, iteratedDegree A k (.inl a))) Finset.univ.val).card =
              (Finset.univ.filter fun a ↦
                matrixLabel A a cA = l ∧ iteratedDegree A k (.inl a) = col).card from by
            rw [Finset.card_def, ← Finset.filter_val]
            congr 2; ext a; simp only [Prod.mk.injEq, eq_comm]]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hlab : HasLabel A a cA l
          · have hml : matrixLabel A a cA = l := (hasLabel_iff_matrixLabel_eq A a cA l).1 hlab
            by_cases hcol : iteratedDegree A k (.inl a) = col <;>
              simp [hml, hcol, incMatrix_apply_of_hasLabel hlab]
          · have hml : matrixLabel A a cA ≠ l := fun h ↦
              hlab ((hasLabel_iff_matrixLabel_eq A a cA l).2 h)
            simp [hml, incMatrix_apply_of_not_hasLabel hlab]
        have hcntB : ((iteratedDegree B (k + 1) (.inr cB)).count (l, col) : ℝ) =
            ((incMatrix B l)ᵀ *ᵥ wB) cB := by
          rw [iteratedDegree_succ_inr]
          simp only [Multiset.count_map, Matrix.mulVec, dotProduct, Matrix.transpose_apply, wB]
          rw [show (Multiset.filter (fun b ↦ (l, col) =
              (matrixLabel B b cB, iteratedDegree B k (.inl b))) Finset.univ.val).card =
              (Finset.univ.filter fun b ↦
                matrixLabel B b cB = l ∧ iteratedDegree B k (.inl b) = col).card from by
            rw [Finset.card_def, ← Finset.filter_val]
            congr 2; ext b; simp only [Prod.mk.injEq, eq_comm]]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hlab : HasLabel B b cB l
          · have hml : matrixLabel B b cB = l := (hasLabel_iff_matrixLabel_eq B b cB l).1 hlab
            by_cases hcol : iteratedDegree B k (.inl b) = col <;>
              simp [hml, hcol, incMatrix_apply_of_hasLabel hlab]
          · have hml : matrixLabel B b cB ≠ l := fun h ↦
              hlab ((hasLabel_iff_matrixLabel_eq B b cB l).2 h)
            simp [hml, incMatrix_apply_of_not_hasLabel hlab]
        exact_mod_cast hcntA.trans (heq.trans hcntB.symm)
  refine sameIteratedDegreeSeq_iff.2 fun k ↦ ?_
  have hV := multiset_map_eq_of_doublyStochastic_support hX (hsupp k).1
  have hC := multiset_map_eq_of_doublyStochastic_support hY (hsupp k).2
  have hsplitA : (Finset.univ : Finset (α ⊕ Constraint A)).val.map (iteratedDegree A k) =
      (Finset.univ : Finset α).val.map (fun a ↦ iteratedDegree A k (.inl a)) +
      (Finset.univ : Finset (Constraint A)).val.map (fun c ↦ iteratedDegree A k (.inr c)) := by
    refine Multiset.ext.2 fun x ↦ ?_
    simp only [Multiset.count_add, Multiset.count_map]
    rw [← Finset.filter_val, ← Finset.filter_val, ← Finset.filter_val,
      ← Finset.card_def, ← Finset.card_def, ← Finset.card_def,
      Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  have hsplitB : (Finset.univ : Finset (β ⊕ Constraint B)).val.map (iteratedDegree B k) =
      (Finset.univ : Finset β).val.map (fun b ↦ iteratedDegree B k (.inl b)) +
      (Finset.univ : Finset (Constraint B)).val.map (fun c ↦ iteratedDegree B k (.inr c)) := by
    refine Multiset.ext.2 fun x ↦ ?_
    simp only [Multiset.count_add, Multiset.count_map]
    rw [← Finset.filter_val, ← Finset.filter_val, ← Finset.filter_val,
      ← Finset.card_def, ← Finset.card_def, ← Finset.card_def,
      Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  rw [hsplitA, hsplitB]
  exact congrArg₂ (· + ·) hV hC

/-! ### 4. `(2) → (3)`: Same Iterated Degree Sequence Implies Common Equitable Partition -/

private theorem multiset_map_sum_univ {ι₁ ι₂ γ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ ⊕ ι₂ → γ) :
    (Finset.univ : Finset (ι₁ ⊕ ι₂)).val.map f =
      (Finset.univ : Finset ι₁).val.map (fun a ↦ f (.inl a)) +
      (Finset.univ : Finset ι₂).val.map (fun b ↦ f (.inr b)) := by
  classical
  refine Multiset.ext.2 fun x ↦ ?_
  simp only [Multiset.count_add, Multiset.count_map]
  rw [← Finset.filter_val, ← Finset.filter_val, ← Finset.filter_val,
    ← Finset.card_def, ← Finset.card_def, ← Finset.card_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]

/-- Truncation of round `k + 1` vertex and constraint colors to round `k`. -/
private def truncateIterColor (σ : RelSignature.{u}) :
    (k : ℕ) → Bool → IteratedColor σ (k + 1) → IteratedColor σ k
  | 0, false, _ => .inl PUnit.unit
  | 0, true, _ => .inr PUnit.unit
  | k + 1, false, ms => ms.map fun p ↦ (p.1, truncateIterColor σ k true p.2)
  | k + 1, true, ms => ms.map fun p ↦ (p.1, truncateIterColor σ k false p.2)

private theorem truncateIterColor_iteratedDegree {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α) :
    ∀ (k : ℕ),
      (∀ a : α, truncateIterColor σ k false (iteratedDegree A (k + 1) (.inl a)) =
        iteratedDegree A k (.inl a)) ∧
      (∀ c : Constraint A, truncateIterColor σ k true (iteratedDegree A (k + 1) (.inr c)) =
        iteratedDegree A k (.inr c))
  | 0 => ⟨fun a ↦ (iteratedDegree_zero_inl A a).symm,
      fun c ↦ (iteratedDegree_zero_inr A c).symm⟩
  | k + 1 => by
    obtain ⟨ihV, ihC⟩ := truncateIterColor_iteratedDegree A k
    constructor
    · intro a
      rw [iteratedDegree_succ_inl, iteratedDegree_succ_inl]
      simp only [truncateIterColor, Multiset.map_map, Function.comp_def, ihC]
      rfl
    · intro c
      rw [iteratedDegree_succ_inr, iteratedDegree_succ_inr]
      simp only [truncateIterColor, Multiset.map_map, Function.comp_def, ihV]
      rfl

/-- Predicate distinguishing vertex colors from constraint colors when both universes and
constraint sets are nonempty. -/
private def isVertexIterColor (σ : RelSignature.{u}) : (k : ℕ) → IteratedColor σ k → Prop
  | 0, .inl _ => True
  | 0, .inr _ => False
  | k + 1, (ms : Multiset (Label σ × IteratedColor σ k)) =>
      ∃ p ∈ ms, ¬isVertexIterColor σ k p.2

private theorem isVertexIterColor_iteratedDegree {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] (A : RelStructure σ α)
    [Nonempty α] [Nonempty (Constraint A)] :
    ∀ k : ℕ,
      (∀ a : α, isVertexIterColor σ k (iteratedDegree A k (.inl a))) ∧
      (∀ c : Constraint A, ¬isVertexIterColor σ k (iteratedDegree A k (.inr c)))
  | 0 => ⟨fun a ↦ by rw [iteratedDegree_zero_inl]; simp [isVertexIterColor],
      fun c h ↦ by rw [iteratedDegree_zero_inr] at h; simp [isVertexIterColor] at h⟩
  | k + 1 => by
    obtain ⟨ihV, ihC⟩ := isVertexIterColor_iteratedDegree A k
    constructor
    · intro a
      rw [iteratedDegree_succ_inl]
      obtain ⟨c₀⟩ := ‹Nonempty (Constraint A)›
      refine ⟨(matrixLabel A a c₀, iteratedDegree A k (.inr c₀)), ?_, ihC c₀⟩
      exact Multiset.mem_map.2 ⟨c₀, Finset.mem_univ c₀, rfl⟩
    · intro c h
      rw [iteratedDegree_succ_inr] at h
      rcases h with ⟨p, hp, hnot⟩
      rcases Multiset.mem_map.1 hp with ⟨a, _, rfl⟩
      exact hnot (ihV a)

/-- From `SameIteratedDegreeSeq A B`, the vertex color multisets and constraint color multisets
agree separately at every round `k`. -/
private theorem sameIteratedDegreeSeq_split {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : SameIteratedDegreeSeq A B) (k : ℕ) :
    (Finset.univ : Finset α).val.map (fun a ↦ iteratedDegree A k (.inl a)) =
      (Finset.univ : Finset β).val.map (fun b ↦ iteratedDegree B k (.inl b)) ∧
    (Finset.univ : Finset (Constraint A)).val.map (fun c ↦ iteratedDegree A k (.inr c)) =
      (Finset.univ : Finset (Constraint B)).val.map (fun c ↦ iteratedDegree B k (.inr c)) := by
  classical
  have h' := sameIteratedDegreeSeq_iff.1 h
  have h0 := h' 0
  rw [multiset_map_sum_univ, multiset_map_sum_univ] at h0
  have hcardV : Fintype.card α = Fintype.card β := by
    have hc := congrArg (fun ms ↦ (ms.filter (isVertexIterColor σ 0)).card) h0
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_map,
      Multiset.card_map, Function.comp_def] at hc
    rw [Multiset.filter_eq_self.2 (fun a _ ↦ by
        rw [iteratedDegree_zero_inl]; simp [isVertexIterColor]),
      Multiset.filter_eq_nil.2 (fun c _ ↦ by
        rw [iteratedDegree_zero_inr]; simp [isVertexIterColor]),
      Multiset.filter_eq_self.2 (fun b _ ↦ by
        rw [iteratedDegree_zero_inl]; simp [isVertexIterColor]),
      Multiset.filter_eq_nil.2 (fun c _ ↦ by
        rw [iteratedDegree_zero_inr]; simp [isVertexIterColor]),
      Multiset.card_zero, Multiset.card_zero, add_zero, add_zero, Finset.card_val,
      Finset.card_univ, Finset.card_val, Finset.card_univ] at hc
    exact hc
  have hcardC : Fintype.card (Constraint A) = Fintype.card (Constraint B) := by
    have hc := congrArg (fun ms ↦ (ms.filter (fun c ↦ ¬isVertexIterColor σ 0 c)).card) h0
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_map,
      Multiset.card_map, Function.comp_def] at hc
    rw [Multiset.filter_eq_nil.2 (fun a _ ↦ by
        rw [iteratedDegree_zero_inl]; simp [isVertexIterColor]),
      Multiset.filter_eq_self.2 (fun c _ ↦ by
        rw [iteratedDegree_zero_inr]; simp [isVertexIterColor]),
      Multiset.filter_eq_nil.2 (fun b _ ↦ by
        rw [iteratedDegree_zero_inl]; simp [isVertexIterColor]),
      Multiset.filter_eq_self.2 (fun c _ ↦ by
        rw [iteratedDegree_zero_inr]; simp [isVertexIterColor]),
      Multiset.card_zero, Multiset.card_zero, zero_add, zero_add, Finset.card_val,
      Finset.card_univ, Finset.card_val, Finset.card_univ] at hc
    exact hc
  have hk := h' k
  rw [multiset_map_sum_univ, multiset_map_sum_univ] at hk
  rcases isEmpty_or_nonempty α with hα | hα
  · have hβ : IsEmpty β := Fintype.card_eq_zero_iff.1 (hcardV ▸ Fintype.card_eq_zero)
    simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, zero_add] at hk ⊢
    exact ⟨trivial, hk⟩
  · rcases isEmpty_or_nonempty (Constraint A) with hCA | hCA
    · have hCB : IsEmpty (Constraint B) :=
        Fintype.card_eq_zero_iff.1 (hcardC ▸ Fintype.card_eq_zero)
      simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, add_zero] at hk ⊢
      exact ⟨hk, trivial⟩
    · have hβ : Nonempty β := Fintype.card_pos_iff.1 (hcardV ▸ Fintype.card_pos)
      have hCB : Nonempty (Constraint B) := Fintype.card_pos_iff.1 (hcardC ▸ Fintype.card_pos)
      have hdisjA := isVertexIterColor_iteratedDegree A k
      have hdisjB := isVertexIterColor_iteratedDegree B k
      have hfiltV := congrArg (Multiset.filter (isVertexIterColor σ k)) hk
      have hfiltC := congrArg (Multiset.filter (fun c ↦ ¬isVertexIterColor σ k c)) hk
      simp only [Multiset.filter_add, Multiset.filter_map] at hfiltV hfiltC
      have hfvA : Multiset.filter (fun a ↦ isVertexIterColor σ k (iteratedDegree A k (.inl a)))
          (Finset.univ : Finset α).val = Finset.univ.val :=
        Multiset.filter_eq_self.2 fun a _ ↦ hdisjA.1 a
      have hfvB : Multiset.filter (fun b ↦ isVertexIterColor σ k (iteratedDegree B k (.inl b)))
          (Finset.univ : Finset β).val = Finset.univ.val :=
        Multiset.filter_eq_self.2 fun b _ ↦ hdisjB.1 b
      have hfcA0 : Multiset.filter (fun c ↦ isVertexIterColor σ k (iteratedDegree A k (.inr c)))
          (Finset.univ : Finset (Constraint A)).val = 0 :=
        Multiset.filter_eq_nil.2 fun c _ ↦ hdisjA.2 c
      have hfcB0 : Multiset.filter (fun c ↦ isVertexIterColor σ k (iteratedDegree B k (.inr c)))
          (Finset.univ : Finset (Constraint B)).val = 0 :=
        Multiset.filter_eq_nil.2 fun c _ ↦ hdisjB.2 c
      have hfvA0 : Multiset.filter (fun a ↦ ¬isVertexIterColor σ k (iteratedDegree A k (.inl a)))
          (Finset.univ : Finset α).val = 0 :=
        Multiset.filter_eq_nil.2 fun a _ ↦ not_not.2 (hdisjA.1 a)
      have hfvB0 : Multiset.filter (fun b ↦ ¬isVertexIterColor σ k (iteratedDegree B k (.inl b)))
          (Finset.univ : Finset β).val = 0 :=
        Multiset.filter_eq_nil.2 fun b _ ↦ not_not.2 (hdisjB.1 b)
      have hfcA : Multiset.filter (fun c ↦ ¬isVertexIterColor σ k (iteratedDegree A k (.inr c)))
          (Finset.univ : Finset (Constraint A)).val = Finset.univ.val :=
        Multiset.filter_eq_self.2 fun c _ ↦ hdisjA.2 c
      have hfcB : Multiset.filter (fun c ↦ ¬isVertexIterColor σ k (iteratedDegree B k (.inr c)))
          (Finset.univ : Finset (Constraint B)).val = Finset.univ.val :=
        Multiset.filter_eq_self.2 fun c _ ↦ hdisjB.2 c
      simp only [Function.comp_def, hfvA, hfvB, hfcA0, hfcB0, Multiset.map_zero,
        add_zero] at hfiltV
      simp only [Function.comp_def, hfvA0, hfvB0, hfcA, hfcB, Multiset.map_zero,
        zero_add] at hfiltC
      exact ⟨hfiltV, hfiltC⟩

/-- Theorem 2 `(2) → (3)`: structures with the same iterated degree sequence admit a common
equitable partition. -/
theorem hasCommonEquitablePartition_of_sameIteratedDegreeSeq {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (h : SameIteratedDegreeSeq A B) : HasCommonEquitablePartition A B := by
  classical
  let colV : (k : ℕ) → α ⊕ β → IteratedColor σ k :=
    fun k ↦ Sum.elim (fun a ↦ iteratedDegree A k (.inl a)) (fun b ↦ iteratedDegree B k (.inl b))
  let colC : (k : ℕ) → Constraint A ⊕ Constraint B → IteratedColor σ k :=
    fun k ↦ Sum.elim (fun c ↦ iteratedDegree A k (.inr c)) (fun c ↦ iteratedDegree B k (.inr c))
  let imgV : (k : ℕ) → Finset (IteratedColor σ k) := fun k ↦ Finset.univ.image (colV k)
  let imgC : (k : ℕ) → Finset (IteratedColor σ k) := fun k ↦ Finset.univ.image (colC k)
  have himgV_eq : ∀ k, (imgV (k + 1)).image (truncateIterColor σ k false) = imgV k := by
    intro k
    ext c
    simp only [imgV, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x | y, rfl⟩, rfl⟩
      · exact ⟨.inl x, ((truncateIterColor_iteratedDegree A k).1 x).symm⟩
      · exact ⟨.inr y, ((truncateIterColor_iteratedDegree B k).1 y).symm⟩
    · rintro ⟨x | y, rfl⟩
      · exact ⟨iteratedDegree A (k + 1) (.inl x), ⟨.inl x, rfl⟩,
          (truncateIterColor_iteratedDegree A k).1 x⟩
      · exact ⟨iteratedDegree B (k + 1) (.inl y), ⟨.inr y, rfl⟩,
          (truncateIterColor_iteratedDegree B k).1 y⟩
  have himgC_eq : ∀ k, (imgC (k + 1)).image (truncateIterColor σ k true) = imgC k := by
    intro k
    ext c
    simp only [imgC, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x | y, rfl⟩, rfl⟩
      · exact ⟨.inl x, ((truncateIterColor_iteratedDegree A k).2 x).symm⟩
      · exact ⟨.inr y, ((truncateIterColor_iteratedDegree B k).2 y).symm⟩
    · rintro ⟨x | y, rfl⟩
      · exact ⟨iteratedDegree A (k + 1) (.inr x), ⟨.inl x, rfl⟩,
          (truncateIterColor_iteratedDegree A k).2 x⟩
      · exact ⟨iteratedDegree B (k + 1) (.inr y), ⟨.inr y, rfl⟩,
          (truncateIterColor_iteratedDegree B k).2 y⟩
  have hmonoV : ∀ k, (imgV k).card ≤ (imgV (k + 1)).card := fun k ↦ by
    rw [← himgV_eq k]; exact Finset.card_image_le
  have hmonoC : ∀ k, (imgC k).card ≤ (imgC (k + 1)).card := fun k ↦ by
    rw [← himgC_eq k]; exact Finset.card_image_le
  let N := Fintype.card (α ⊕ β) + Fintype.card (Constraint A ⊕ Constraint B)
  have hleN : ∀ k, (imgV k).card + (imgC k).card ≤ N := fun k ↦
    Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hex_stab : ∃ k ≤ N,
      (imgV (k + 1)).card = (imgV k).card ∧ (imgC (k + 1)).card = (imgC k).card := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ t ≤ N + 1, t ≤ (imgV t).card + (imgC t).card := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hstep := hno t (by omega)
        have hmV := hmonoV t
        have hmC := hmonoC t
        by_cases hVeq : (imgV (t + 1)).card = (imgV t).card
        · have hCne := hstep hVeq
          omega
        · omega
    have hcontra := hgrow (N + 1) le_rfl
    have hbd := hleN (N + 1)
    omega
  obtain ⟨k, _, hstabV, hstabC⟩ := hex_stab
  have hinjV : Set.InjOn (truncateIterColor σ k false) (imgV (k + 1)) := by
    rw [← Finset.card_image_iff]
    rw [himgV_eq k, hstabV]
  have hinjC : Set.InjOn (truncateIterColor σ k true) (imgC (k + 1)) := by
    rw [← Finset.card_image_iff]
    rw [himgC_eq k, hstabC]
  have hliftV : ∀ x y : α ⊕ β, colV k x = colV k y → colV (k + 1) x = colV (k + 1) y := by
    intro x y hxy
    refine hinjV (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      (Finset.mem_image_of_mem _ (Finset.mem_univ y)) ?_
    have htx : truncateIterColor σ k false (colV (k + 1) x) = colV k x := by
      cases x with
      | inl a => exact (truncateIterColor_iteratedDegree A k).1 a
      | inr b => exact (truncateIterColor_iteratedDegree B k).1 b
    have hty : truncateIterColor σ k false (colV (k + 1) y) = colV k y := by
      cases y with
      | inl a => exact (truncateIterColor_iteratedDegree A k).1 a
      | inr b => exact (truncateIterColor_iteratedDegree B k).1 b
    rw [htx, hty, hxy]
  have hliftC : ∀ x y : Constraint A ⊕ Constraint B,
      colC k x = colC k y → colC (k + 1) x = colC (k + 1) y := by
    intro x y hxy
    refine hinjC (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      (Finset.mem_image_of_mem _ (Finset.mem_univ y)) ?_
    have htx : truncateIterColor σ k true (colC (k + 1) x) = colC k x := by
      cases x with
      | inl c => exact (truncateIterColor_iteratedDegree A k).2 c
      | inr c => exact (truncateIterColor_iteratedDegree B k).2 c
    have hty : truncateIterColor σ k true (colC (k + 1) y) = colC k y := by
      cases y with
      | inl c => exact (truncateIterColor_iteratedDegree A k).2 c
      | inr c => exact (truncateIterColor_iteratedDegree B k).2 c
    rw [htx, hty, hxy]
  let eV : ↥(imgV k) ≃ Fin (imgV k).card := Fintype.equivFinOfCardEq (Fintype.card_coe (imgV k))
  let eC : ↥(imgC k) ≃ Fin (imgC k).card := Fintype.equivFinOfCardEq (Fintype.card_coe (imgC k))
  let pA : α → Fin (imgV k).card :=
    fun a ↦ eV ⟨colV k (.inl a), Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl a))⟩
  let pB : β → Fin (imgV k).card :=
    fun b ↦ eV ⟨colV k (.inr b), Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr b))⟩
  let qA : Constraint A → Fin (imgC k).card :=
    fun c ↦ eC ⟨colC k (.inl c), Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl c))⟩
  let qB : Constraint B → Fin (imgC k).card :=
    fun c ↦ eC ⟨colC k (.inr c), Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr c))⟩
  have hpA_iff : ∀ a i, pA a = i ↔ iteratedDegree A k (.inl a) = (eV.symm i).1 := fun a i ↦ by
    constructor
    · intro hpa
      exact congrArg Subtype.val ((eV.eq_symm_apply).2 (by simpa [pA] using hpa))
    · intro hcol
      change eV ⟨colV k (.inl a), _⟩ = i
      have hsub : (⟨colV k (.inl a),
            Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl a))⟩ : ↥(imgV k)) = eV.symm i :=
        Subtype.ext hcol
      rw [hsub, Equiv.apply_symm_apply]
  have hpB_iff : ∀ b i, pB b = i ↔ iteratedDegree B k (.inl b) = (eV.symm i).1 := fun b i ↦ by
    constructor
    · intro hpb
      exact congrArg Subtype.val ((eV.eq_symm_apply).2 (by simpa [pB] using hpb))
    · intro hcol
      change eV ⟨colV k (.inr b), _⟩ = i
      have hsub : (⟨colV k (.inr b),
            Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr b))⟩ : ↥(imgV k)) = eV.symm i :=
        Subtype.ext hcol
      rw [hsub, Equiv.apply_symm_apply]
  have hqA_iff : ∀ c j, qA c = j ↔ iteratedDegree A k (.inr c) = (eC.symm j).1 := fun c j ↦ by
    constructor
    · intro hqc
      exact congrArg Subtype.val ((eC.eq_symm_apply).2 (by simpa [qA] using hqc))
    · intro hcol
      change eC ⟨colC k (.inl c), _⟩ = j
      have hsub : (⟨colC k (.inl c),
            Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl c))⟩ : ↥(imgC k)) = eC.symm j :=
        Subtype.ext hcol
      rw [hsub, Equiv.apply_symm_apply]
  have hqB_iff : ∀ c j, qB c = j ↔ iteratedDegree B k (.inr c) = (eC.symm j).1 := fun c j ↦ by
    constructor
    · intro hqc
      exact congrArg Subtype.val ((eC.eq_symm_apply).2 (by simpa [qB] using hqc))
    · intro hcol
      change eC ⟨colC k (.inr c), _⟩ = j
      have hsub : (⟨colC k (.inr c),
            Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr c))⟩ : ↥(imgC k)) = eC.symm j :=
        Subtype.ext hcol
      rw [hsub, Equiv.apply_symm_apply]
  have hsplit_k := sameIteratedDegreeSeq_split h k
  have hmemA_of_imgV : ∀ i : Fin (imgV k).card, ∃ a : α, pA a = i := by
    intro i
    rcases Finset.mem_image.1 (eV.symm i).property with ⟨a | b, _, hab⟩
    · exact ⟨a, (hpA_iff a i).2 hab⟩
    · have hinB : iteratedDegree B k (.inl b) ∈
          (Finset.univ : Finset β).val.map (fun b' ↦ iteratedDegree B k (.inl b')) :=
        Multiset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩
      rw [← hsplit_k.1] at hinB
      rcases Multiset.mem_map.1 hinB with ⟨a, _, ha⟩
      exact ⟨a, (hpA_iff a i).2 (ha.trans hab)⟩
  have hmemA_of_imgC : ∀ j : Fin (imgC k).card, ∃ c : Constraint A, qA c = j := by
    intro j
    rcases Finset.mem_image.1 (eC.symm j).property with ⟨c | c, _, hc⟩
    · exact ⟨c, (hqA_iff c j).2 hc⟩
    · have hinB : iteratedDegree B k (.inr c) ∈
          (Finset.univ : Finset (Constraint B)).val.map (fun c' ↦ iteratedDegree B k (.inr c')) :=
        Multiset.mem_map.2 ⟨c, Finset.mem_univ c, rfl⟩
      rw [← hsplit_k.2] at hinB
      rcases Multiset.mem_map.1 hinB with ⟨cA, _, hcA⟩
      exact ⟨cA, (hqA_iff cA j).2 (hcA.trans hc)⟩
  let repV : Fin (imgV k).card → α := fun i ↦ (hmemA_of_imgV i).choose
  let repC : Fin (imgC k).card → Constraint A := fun j ↦ (hmemA_of_imgC j).choose
  let cParam : Fin (imgV k).card → Fin (imgC k).card → Label σ → ℕ :=
    fun i j l ↦ (iteratedDegree A (k + 1) (.inl (repV i))).count (l, (eC.symm j).1)
  let dParam : Fin (imgC k).card → Fin (imgV k).card → Label σ → ℕ :=
    fun j i l ↦ (iteratedDegree A (k + 1) (.inr (repC j))).count (l, (eV.symm i).1)
  refine hasCommonEquitablePartition_iff.2
    ⟨(imgV k).card, (imgC k).card, pA, pB, qA, qB, cParam, dParam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    have hcnt := congrArg (Multiset.count (eV.symm i).1) hsplit_k.1
    simp only [Multiset.count_map] at hcnt
    have hA : (Finset.univ.filter fun a : α ↦ pA a = i).card =
        (Multiset.filter (fun a : α ↦ (eV.symm i).1 = iteratedDegree A k (.inl a))
          Finset.univ.val).card := by
      rw [Finset.card_def, ← Finset.filter_val]
      congr 2; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpA_iff, eq_comm]
    have hB : (Finset.univ.filter fun b : β ↦ pB b = i).card =
        (Multiset.filter (fun b : β ↦ (eV.symm i).1 = iteratedDegree B k (.inl b))
          Finset.univ.val).card := by
      rw [Finset.card_def, ← Finset.filter_val]
      congr 2; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpB_iff, eq_comm]
    rw [hA, hB, hcnt]
  · intro j
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    have hcnt := congrArg (Multiset.count (eC.symm j).1) hsplit_k.2
    simp only [Multiset.count_map] at hcnt
    have hA : (Finset.univ.filter fun c : Constraint A ↦ qA c = j).card =
        (Multiset.filter (fun c : Constraint A ↦ (eC.symm j).1 = iteratedDegree A k (.inr c))
          Finset.univ.val).card := by
      rw [Finset.card_def, ← Finset.filter_val]
      congr 2; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqA_iff, eq_comm]
    have hB : (Finset.univ.filter fun c : Constraint B ↦ qB c = j).card =
        (Multiset.filter (fun c : Constraint B ↦ (eC.symm j).1 = iteratedDegree B k (.inr c))
          Finset.univ.val).card := by
      rw [Finset.card_def, ← Finset.filter_val]
      congr 2; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqB_iff, eq_comm]
    rw [hA, hB, hcnt]
  · intro i a j l hpa
    have hcol_eq : colV k (.inl a) = colV k (.inl (repV i)) :=
      ((hpA_iff a i).1 hpa).trans ((hpA_iff (repV i) i).1 (hmemA_of_imgV i).choose_spec).symm
    have hstep : iteratedDegree A (k + 1) (.inl a) = iteratedDegree A (k + 1) (.inl (repV i)) :=
      hliftV (.inl a) (.inl (repV i)) hcol_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only [cParam]
    rw [← hstep, iteratedDegree_succ_inl, Multiset.count_map, Finset.card_def, ← Finset.filter_val]
    congr 2; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hqA_iff,
      hasLabel_iff_matrixLabel_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩
  · intro i b j l hpb
    have hcol_eq : colV k (.inr b) = colV k (.inl (repV i)) :=
      ((hpB_iff b i).1 hpb).trans ((hpA_iff (repV i) i).1 (hmemA_of_imgV i).choose_spec).symm
    have hstep : iteratedDegree B (k + 1) (.inl b) = iteratedDegree A (k + 1) (.inl (repV i)) :=
      hliftV (.inr b) (.inl (repV i)) hcol_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only [cParam]
    rw [← hstep, iteratedDegree_succ_inl, Multiset.count_map, Finset.card_def, ← Finset.filter_val]
    congr 2; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hqB_iff,
      hasLabel_iff_matrixLabel_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩
  · intro j c i l hqc
    have hcol_eq : colC k (.inl c) = colC k (.inl (repC j)) :=
      ((hqA_iff c j).1 hqc).trans ((hqA_iff (repC j) j).1 (hmemA_of_imgC j).choose_spec).symm
    have hstep : iteratedDegree A (k + 1) (.inr c) = iteratedDegree A (k + 1) (.inr (repC j)) :=
      hliftC (.inl c) (.inl (repC j)) hcol_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only [dParam]
    rw [← hstep, iteratedDegree_succ_inr, Multiset.count_map, Finset.card_def, ← Finset.filter_val]
    congr 2; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hpA_iff,
      hasLabel_iff_matrixLabel_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩
  · intro j c i l hqc
    have hcol_eq : colC k (.inr c) = colC k (.inl (repC j)) :=
      ((hqB_iff c j).1 hqc).trans ((hqA_iff (repC j) j).1 (hmemA_of_imgC j).choose_spec).symm
    have hstep : iteratedDegree B (k + 1) (.inr c) = iteratedDegree A (k + 1) (.inr (repC j)) :=
      hliftC (.inr c) (.inl (repC j)) hcol_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only [dParam]
    rw [← hstep, iteratedDegree_succ_inr, Multiset.count_map, Finset.card_def, ← Finset.filter_val]
    congr 2; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hpB_iff,
      hasLabel_iff_matrixLabel_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩

end Papers.lipics_mfcs_2021_27
