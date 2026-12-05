module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2104_08905.DyckAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Symmetries and Excess Handovers

This module formalizes matrix symmetries for optimal `(n, k)`-schemes and the theory of excess
handovers from Section 3 (`Theorem 3.14` through `Remark 3.17`, `Proposition 3.20`, and the
transposition non-closure example from `Examples 3.11`) of *The Biker-Hiker Problem*
(`arXiv:2104.08905`):

1. **Canonical Dyck-word symmetries (`Lemma 3.15`)**: `canonicalStepList` is invariant under row
   permutations `rowPermMatrix π M`, maps to its dual reverse `dualReverseList` under binary
   duality `dualMatrix M`, and maps to the dual reverse of the complementary stage under row
   reversal `rowRevMatrix M` for row-uniform matrices.
2. **Transformed assignment mappings and symmetry closure (`Definition 3.16`, `Remark 3.17`,
   `Theorem 3.14`)**: explicit optimal assignment transformations `rowPermAssignment`,
   `compAssignment`, and `rowRevAssignment`, proving directly that `rowPermMatrix`,
   `rowRevMatrix`, and `dualMatrix` preserve optimality.
3. **Excess handovers and symmetry invariance (`Proposition 3.20`)**: `excessHandoversAtSum`,
   `excessHandoversAt`, `excessHandovers`, and `IsReduced`, together with invariance under row
   permutation, binary dual, and (for row-uniform matrices) row reversal.
4. **Transposition non-closure (`Examples 3.11`)**: `exampleM2_transpose_isOptimalKMatrix` and
   `exists_isOptimalKMatrix_not_transpose`.

## Main declarations

- `canonicalStepList_rowPermMatrix`, `canonicalStepList_dualMatrix`,
  `canonicalStepList_rowRevMatrix`
- `rowPermAssignment`, `rowRevAssignment`, `compAssignment`
- `isOptimalAssignment_rowPermAssignment`, `isOptimalAssignment_compAssignment`,
  `isOptimalAssignment_rowRevAssignment`
- `isOptimalKMatrix_rowPermMatrix`, `isOptimalKMatrix_rowRevMatrix`, `isOptimalKMatrix_dualMatrix`
- `isOptimalMatrix_rowPermMatrix`, `isOptimalMatrix_rowRevMatrix`, `isOptimalMatrix_dualMatrix`
- `excessHandoversAtSum`, `excessHandoversAt`, `excessHandovers`, `IsReduced`,
  `isReduced_iff_forall_ne`
- `excessHandovers_rowPermMatrix`, `excessHandovers_dualMatrix`, `excessHandovers_rowRevMatrix`
- `exampleM2_transpose_isOptimalKMatrix`, `exists_isOptimalKMatrix_not_transpose`

## Source correspondence

- `main.tex`:
  - Examples 3.11 (transpose non-closure) -> `exampleM2_transpose_isOptimalKMatrix`,
    `exists_isOptimalKMatrix_not_transpose`
  - Theorem 3.14 -> `isOptimalKMatrix_rowPermMatrix`, `isOptimalKMatrix_rowRevMatrix`,
    `isOptimalKMatrix_dualMatrix`, `isOptimalMatrix_rowPermMatrix`,
    `isOptimalMatrix_rowRevMatrix`, `isOptimalMatrix_dualMatrix`
  - Lemma 3.15(i)–(iii) -> `canonicalStepList_rowPermMatrix`, `canonicalStepList_dualMatrix`,
    `canonicalStepList_rowRevMatrix`
  - Definition 3.16 -> `compAssignment`
  - Remark 3.17 -> `rowPermAssignment`, `rowRevAssignment`,
    `isOptimalAssignment_rowPermAssignment`, `isOptimalAssignment_compAssignment`,
    `isOptimalAssignment_rowRevAssignment`
  - Proposition 3.20 -> `excessHandovers_rowPermMatrix`, `excessHandovers_dualMatrix`,
    `excessHandovers_rowRevMatrix`
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix
open DyckStep

/-! ### Canonical Dyck-word symmetries -/

private def pairLE (a b : ℤ × Bool) : Bool :=
  if a.1 ≠ b.1 then decide (b.1 < a.1) else if a.2 ≠ b.2 then a.2 else true

private theorem pairLE_antisymm {a b : ℤ × Bool}
    (hab : pairLE a b = true) (hba : pairLE b a = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [pairLE] at hab hba
  split_ifs at hab hba <;> cases a2 <;> cases b2 <;> simp_all <;> omega

private theorem pairLE_of_canonicalOrderLE {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} {x y : TaggedMember M j hj} (h : canonicalOrderLE x y = true) :
    pairLE (x.psum, x.is10) (y.psum, y.is10) = true := by
  rw [canonicalOrderLE_def] at h
  simp only [pairLE] at h ⊢; split_ifs at h ⊢ <;> simp_all

private theorem pairLE_flip_sub {c : ℤ} {a b : ℤ × Bool} (h : pairLE a b = true) :
    pairLE (c - b.1, !b.2) (c - a.1, !a.2) = true := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [pairLE] at h ⊢; split_ifs at h ⊢ <;> cases a2 <;> cases b2 <;> simp_all

private def pairToDyckStep (p : ℤ × Bool) : DyckStep :=
  if p.2 then U else D

private theorem canonicalStepList_eq_map_pairToDyckStep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) :
    canonicalStepList M j hj =
      ((canonicalMemberList M j hj).map (fun x ↦ (x.psum, x.is10))).map pairToDyckStep := by
  rw [canonicalStepList_def, List.map_map]; rfl

private theorem pairwise_pairLE_canonicalKeys {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) :
    ((canonicalMemberList M j hj).map (fun x ↦ (x.psum, x.is10))).Pairwise
      (fun a b ↦ pairLE a b = true) :=
  (List.pairwise_map).mpr ((sorted_canonicalMemberList M j hj).imp fun h ↦
    pairLE_of_canonicalOrderLE h)

private theorem perm_map_of_taggedEquiv {n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {j₁ : Fin n₁} {hj₁ : j₁.val + 1 < n₁}
    {M₂ : Matrix (Fin n₂) (Fin n₂) ℤ} {j₂ : Fin n₂} {hj₂ : j₂.val + 1 < n₂}
    (e : TaggedMember M₁ j₁ hj₁ ≃ TaggedMember M₂ j₂ hj₂) :
    ((canonicalMemberList M₁ j₁ hj₁).map e).Perm (canonicalMemberList M₂ j₂ hj₂) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_canonicalMemberList M₁ j₁ hj₁).map e.injective)
    (nodup_canonicalMemberList M₂ j₂ hj₂)).mpr fun y ↦ ?_
  exact ⟨fun _ ↦ mem_canonicalMemberList M₂ j₂ hj₂ y,
    fun _ ↦ List.mem_map.mpr ⟨e.symm y, mem_canonicalMemberList M₁ j₁ hj₁ (e.symm y),
      e.apply_symm_apply y⟩⟩

private theorem canonicalStepList_eq_of_equiv {n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {j₁ : Fin n₁} {hj₁ : j₁.val + 1 < n₁}
    {M₂ : Matrix (Fin n₂) (Fin n₂) ℤ} {j₂ : Fin n₂} {hj₂ : j₂.val + 1 < n₂}
    (e : TaggedMember M₁ j₁ hj₁ ≃ TaggedMember M₂ j₂ hj₂)
    (hpres : ∀ x, (e x).psum = x.psum ∧ (e x).is10 = x.is10) :
    canonicalStepList M₁ j₁ hj₁ = canonicalStepList M₂ j₂ hj₂ := by
  have hperm1 : ((canonicalMemberList M₁ j₁ hj₁).map (fun x ↦ (x.psum, x.is10))).Perm
      ((canonicalMemberList M₂ j₂ hj₂).map (fun y ↦ (y.psum, y.is10))) := by
    have h := (perm_map_of_taggedEquiv e).map (fun y ↦ (y.psum, y.is10))
    have hmap : ((canonicalMemberList M₁ j₁ hj₁).map e).map (fun y ↦ (y.psum, y.is10)) =
        (canonicalMemberList M₁ j₁ hj₁).map (fun x ↦ (x.psum, x.is10)) := by
      rw [List.map_map]; exact List.map_congr_left fun x _ ↦ Prod.ext (hpres x).1 (hpres x).2
    rwa [hmap] at h
  have heq : (canonicalMemberList M₁ j₁ hj₁).map (fun x ↦ (x.psum, x.is10)) =
      (canonicalMemberList M₂ j₂ hj₂).map (fun y ↦ (y.psum, y.is10)) :=
    hperm1.eq_of_pairwise (fun _ _ _ _ ↦ pairLE_antisymm)
      (pairwise_pairLE_canonicalKeys M₁ j₁ hj₁) (pairwise_pairLE_canonicalKeys M₂ j₂ hj₂)
  rw [canonicalStepList_eq_map_pairToDyckStep, canonicalStepList_eq_map_pairToDyckStep, heq]

private theorem canonicalStepList_eq_dualReverse_of_equiv {n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {j₁ : Fin n₁} {hj₁ : j₁.val + 1 < n₁}
    {M₂ : Matrix (Fin n₂) (Fin n₂) ℤ} {j₂ : Fin n₂} {hj₂ : j₂.val + 1 < n₂}
    (c : ℤ) (e : TaggedMember M₁ j₁ hj₁ ≃ TaggedMember M₂ j₂ hj₂)
    (hpres : ∀ x, (e x).psum = c - x.psum ∧ (e x).is10 = !x.is10) :
    canonicalStepList M₁ j₁ hj₁ = dualReverseList (canonicalStepList M₂ j₂ hj₂) := by
  let g : ℤ × Bool → ℤ × Bool := fun p ↦ (c - p.1, !p.2)
  have hg_inv : ∀ x : TaggedMember M₁ j₁ hj₁, g ((e x).psum, (e x).is10) = (x.psum, x.is10) :=
    fun x ↦ by simp [g, (hpres x).1, (hpres x).2]
  have hperm : ((canonicalMemberList M₁ j₁ hj₁).map (fun x ↦ (x.psum, x.is10))).Perm
      (((canonicalMemberList M₂ j₂ hj₂).map (fun y ↦ (y.psum, y.is10))).reverse.map g) := by
    have h0 := (perm_map_of_taggedEquiv e).map (fun y ↦ (y.psum, y.is10))
    have h1 := ((List.reverse_perm _).trans (h0.trans (List.reverse_perm _).symm)).map g
    have hmap : (((canonicalMemberList M₁ j₁ hj₁).map e).map
        (fun y ↦ (y.psum, y.is10))).reverse.map g =
        ((canonicalMemberList M₁ j₁ hj₁).map (fun x ↦ (x.psum, x.is10))).reverse := by
      rw [List.map_map, ← List.map_reverse, ← List.map_reverse, List.map_map]
      exact List.map_congr_left fun x _ ↦ hg_inv x
    rw [hmap] at h1
    exact (List.reverse_perm _).symm.trans h1
  have hpairR : (((canonicalMemberList M₂ j₂ hj₂).map
      (fun y ↦ (y.psum, y.is10))).reverse.map g).Pairwise (fun a b ↦ pairLE a b = true) :=
    List.pairwise_map.mpr (List.pairwise_reverse.mpr
      ((pairwise_pairLE_canonicalKeys M₂ j₂ hj₂).imp fun h ↦ pairLE_flip_sub h))
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ ↦ pairLE_antisymm)
    (pairwise_pairLE_canonicalKeys M₁ j₁ hj₁) hpairR
  rw [canonicalStepList_eq_map_pairToDyckStep, heq, dualReverseList_def,
    canonicalStepList_eq_map_pairToDyckStep]
  simp only [List.map_map, ← List.map_reverse]
  refine List.map_congr_left fun x _ ↦ ?_
  dsimp [g, pairToDyckStep]; cases x.is10 <;> simp

theorem mem_partSet10_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet10 (rowPermMatrix π M) j hj ↔ π i ∈ partSet10 M j hj := by
  simp [mem_partSet10, rowPermMatrix_apply]

theorem mem_partSet01_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet01 (rowPermMatrix π M) j hj ↔ π i ∈ partSet01 M j hj := by
  simp [mem_partSet01, rowPermMatrix_apply]

theorem mem_partSet10_dualMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet10 (dualMatrix M) j hj ↔ i ∈ partSet01 M j hj := by
  simp only [mem_partSet10, mem_partSet01, dualMatrix_apply]; omega

theorem mem_partSet01_dualMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet01 (dualMatrix M) j hj ↔ i ∈ partSet10 M j hj := by
  simp only [mem_partSet01, mem_partSet10, dualMatrix_apply]; omega

private theorem fin_rev_eq_succ {n : ℕ} (j j' : Fin n) (hj' : j'.val + 1 < n)
    (hsum : j.val + j'.val + 2 = n) : j.rev = ⟨j'.val + 1, hj'⟩ := by
  ext; simp only [Fin.val_rev]; omega

private theorem fin_succ_rev_eq {n : ℕ} (j j' : Fin n) (hj : j.val + 1 < n)
    (hsum : j.val + j'.val + 2 = n) : (⟨j.val + 1, hj⟩ : Fin n).rev = j' := by
  ext; simp only [Fin.val_rev]; omega

theorem mem_partSet10_rowRevMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j j' : Fin n) (hj : j.val + 1 < n) (hj' : j'.val + 1 < n) (hsum : j.val + j'.val + 2 = n)
    (i : Fin n) :
    i ∈ partSet10 (rowRevMatrix M) j hj ↔ i ∈ partSet01 M j' hj' := by
  simp only [mem_partSet10, mem_partSet01, rowRevMatrix_apply,
    fin_rev_eq_succ j j' hj' hsum, fin_succ_rev_eq j j' hj hsum, and_comm]

theorem mem_partSet01_rowRevMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j j' : Fin n) (hj : j.val + 1 < n) (hj' : j'.val + 1 < n) (hsum : j.val + j'.val + 2 = n)
    (i : Fin n) :
    i ∈ partSet01 (rowRevMatrix M) j hj ↔ i ∈ partSet10 M j' hj' := by
  simp only [mem_partSet01, mem_partSet10, rowRevMatrix_apply,
    fin_rev_eq_succ j j' hj' hsum, fin_succ_rev_eq j j' hj hsum, and_comm]

/-- Row permutations leave every canonical Dyck-step word unchanged. -/
theorem canonicalStepList_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    canonicalStepList (rowPermMatrix π M) j hj = canonicalStepList M j hj := by
  let e : TaggedMember (rowPermMatrix π M) j hj ≃ TaggedMember M j hj :=
    { toFun := fun x ↦
        ⟨π x.idx, x.is10, x.psum, by
          cases hb : x.is10
          · simpa [hb, mem_partSet01_rowPermMatrix] using x.mem_spec
          · simpa [hb, mem_partSet10_rowPermMatrix] using x.mem_spec,
          by simpa [partialRowSum_rowPermMatrix] using x.psum_spec⟩
      invFun := fun y ↦
        ⟨π.symm y.idx, y.is10, y.psum, by
          cases hb : y.is10
          · simpa [hb, mem_partSet01_rowPermMatrix] using y.mem_spec
          · simpa [hb, mem_partSet10_rowPermMatrix] using y.mem_spec,
          by simpa [partialRowSum_rowPermMatrix] using y.psum_spec⟩
      left_inv := fun x ↦ TaggedMember.ext' (by simp) rfl
      right_inv := fun y ↦ TaggedMember.ext' (by simp) rfl }
  exact canonicalStepList_eq_of_equiv e fun x ↦ ⟨rfl, rfl⟩

/-- Binary duality transforms each canonical word to its dual reverse word. -/
theorem canonicalStepList_dualMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) :
    canonicalStepList (dualMatrix M) j hj = dualReverseList (canonicalStepList M j hj) := by
  let c : ℤ := (j.val : ℤ) + 1
  let e : TaggedMember (dualMatrix M) j hj ≃ TaggedMember M j hj :=
    { toFun := fun x ↦
        ⟨x.idx, !x.is10, c - x.psum, by
          have hx := x.mem_spec
          cases hb : x.is10 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Bool.not_true] at hx ⊢
          · exact (mem_partSet01_dualMatrix M j hj x.idx).mp hx
          · exact (mem_partSet10_dualMatrix M j hj x.idx).mp hx,
          by rw [x.psum_spec, partialRowSum_dualMatrix]; dsimp [c]; omega⟩
      invFun := fun y ↦
        ⟨y.idx, !y.is10, c - y.psum, by
          have hy := y.mem_spec
          cases hb : y.is10 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            Bool.not_true] at hy ⊢
          · exact (mem_partSet10_dualMatrix M j hj y.idx).mpr hy
          · exact (mem_partSet01_dualMatrix M j hj y.idx).mpr hy,
          by rw [y.psum_spec, partialRowSum_dualMatrix]⟩
      left_inv := fun x ↦ TaggedMember.ext' rfl (by simp)
      right_inv := fun y ↦ TaggedMember.ext' rfl (by simp) }
  exact canonicalStepList_eq_dualReverse_of_equiv c e fun x ↦ ⟨rfl, rfl⟩

/-- For row `k`-uniform matrices, reversing columns maps the canonical word at `j` to the dual
reverse of the canonical word at the complementary index `j'` (`j + j' + 2 = n`). -/
theorem canonicalStepList_rowRevMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (j j' : Fin n) (hj : j.val + 1 < n) (hj' : j'.val + 1 < n)
    (hsum : j.val + j'.val + 2 = n) :
    canonicalStepList (rowRevMatrix M) j hj = dualReverseList (canonicalStepList M j' hj') := by
  let e : TaggedMember (rowRevMatrix M) j hj ≃ TaggedMember M j' hj' :=
    { toFun := fun x ↦
        ⟨x.idx, !x.is10, (k : ℤ) - x.psum, by
          cases hb : x.is10
          · simpa [hb, mem_partSet01_rowRevMatrix M j j' hj hj' hsum] using x.mem_spec
          · simpa [hb, mem_partSet10_rowRevMatrix M j j' hj hj' hsum] using x.mem_spec,
          by rw [x.psum_spec]; linarith [partialRowSum_rowRevMatrix_add hM x.idx j j' hsum]⟩
      invFun := fun y ↦
        ⟨y.idx, !y.is10, (k : ℤ) - y.psum, by
          cases hb : y.is10
          · simpa [hb, mem_partSet10_rowRevMatrix M j j' hj hj' hsum] using y.mem_spec
          · simpa [hb, mem_partSet01_rowRevMatrix M j j' hj hj' hsum] using y.mem_spec,
          by rw [y.psum_spec]; linarith [partialRowSum_rowRevMatrix_add hM y.idx j j' hsum]⟩
      left_inv := fun x ↦ TaggedMember.ext' rfl (by simp)
      right_inv := fun y ↦ TaggedMember.ext' rfl (by simp) }
  exact canonicalStepList_eq_dualReverse_of_equiv (k : ℤ) e fun x ↦ ⟨rfl, rfl⟩

/-! ### Transformed assignment mappings and symmetry closure -/

private theorem disjoint_partSet00_partSet01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) : Disjoint (partSet00 M j hj) (partSet01 M j hj) := by
  rw [Finset.disjoint_left]; intro i h1 h2; simp_all

private theorem disjoint_partSet00_partSet10 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) : Disjoint (partSet00 M j hj) (partSet10 M j hj) := by
  rw [Finset.disjoint_left]; intro i h1 h2; simp_all

/-- Row-permuted assignment mapping `(π⁻¹ ∘ φ ∘ π)` associated to `rowPermMatrix π M`. -/
def rowPermAssignment {n : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ≃. Fin n) :
    Fin n ≃. Fin n :=
  (π.toPEquiv.trans φ).trans π.symm.toPEquiv

/-- Definitional equation for `rowPermAssignment`. -/
theorem rowPermAssignment_def {n : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ≃. Fin n) :
    rowPermAssignment π φ = (π.toPEquiv.trans φ).trans π.symm.toPEquiv := rfl

/-- `rowPermAssignment π φ i = some i'` iff `φ (π i) = some (π i')`. -/
@[simp]
theorem rowPermAssignment_eq_some_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ≃. Fin n)
    (i i' : Fin n) : rowPermAssignment π φ i = some i' ↔ φ (π i) = some (π i') := by
  simp only [rowPermAssignment, PEquiv.trans_eq_some, Equiv.toPEquiv_apply, Option.some.injEq]
  exact ⟨fun ⟨b, ⟨a, ha0, ha⟩, hb⟩ ↦ by
      rw [← ha0] at ha; rw [← hb, Equiv.apply_symm_apply]; exact ha,
    fun h ↦ ⟨π i', ⟨π i, rfl, h⟩, Equiv.symm_apply_apply π i'⟩⟩

/-- `(rowPermAssignment π φ).symm i' = some i` iff `φ.symm (π i') = some (π i)`. -/
@[simp]
theorem rowPermAssignment_symm_eq_some_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (φ : Fin n ≃. Fin n) (i i' : Fin n) :
    (rowPermAssignment π φ).symm i' = some i ↔ φ.symm (π i') = some (π i) := by
  rw [PEquiv.eq_some_iff, PEquiv.eq_some_iff, rowPermAssignment_eq_some_iff]

/-- `(rowPermAssignment π φ i).isSome` iff `(φ (π i)).isSome`. -/
@[simp]
theorem rowPermAssignment_isSome_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ≃. Fin n)
    (i : Fin n) : (rowPermAssignment π φ i).isSome ↔ (φ (π i)).isSome := by
  simp only [Option.isSome_iff_exists, rowPermAssignment_eq_some_iff]
  exact ⟨fun ⟨i', hi'⟩ ↦ ⟨π i', hi'⟩, fun ⟨y, hy⟩ ↦ ⟨π.symm y, by simpa using hy⟩⟩

/-- `((rowPermAssignment π φ).symm i').isSome` iff `(φ.symm (π i')).isSome`. -/
@[simp]
theorem rowPermAssignment_symm_isSome_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (φ : Fin n ≃. Fin n) (i' : Fin n) :
    ((rowPermAssignment π φ).symm i').isSome ↔ (φ.symm (π i')).isSome := by
  simp only [Option.isSome_iff_exists, rowPermAssignment_symm_eq_some_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨x, hx⟩ ↦ ⟨π.symm x, by simpa using hx⟩⟩

/-- Row-reversed assignment mapping `φ.symm` associated to `rowRevMatrix M`. -/
def rowRevAssignment {n : ℕ} (φ : Fin n ≃. Fin n) : Fin n ≃. Fin n := φ.symm

/-- Definitional equation for `rowRevAssignment`. -/
theorem rowRevAssignment_def {n : ℕ} (φ : Fin n ≃. Fin n) :
    rowRevAssignment φ = φ.symm := rfl

/-- Applying `rowRevAssignment φ` yields `φ.symm`. -/
@[simp]
theorem rowRevAssignment_apply {n : ℕ} (φ : Fin n ≃. Fin n) (i : Fin n) :
    rowRevAssignment φ i = φ.symm i := rfl

/-- Inverting `rowRevAssignment φ` yields `φ`. -/
@[simp]
theorem rowRevAssignment_symm {n : ℕ} (φ : Fin n ≃. Fin n) :
    (rowRevAssignment φ).symm = φ := rfl

/-- Complementary assignment mapping for `dualMatrix M` at handover `(j, j + 1)`: acts as
`some i` on `partSet00 M j hj`, as `φ.symm i` (restricted to `partSet10 M j hj`) on
`partSet01 M j hj`, and as `none` elsewhere. -/
def compAssignment {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n)
    (φ : Fin n ≃. Fin n) : Fin n ≃. Fin n where
  toFun i :=
    if i ∈ partSet00 M j hj then some i
    else if i ∈ partSet01 M j hj then
      (φ.symm i).bind fun i' ↦ if i' ∈ partSet10 M j hj then some i' else none
    else none
  invFun i' :=
    if i' ∈ partSet00 M j hj then some i'
    else if i' ∈ partSet10 M j hj then
      (φ i').bind fun i ↦ if i ∈ partSet01 M j hj then some i else none
    else none
  inv i i' := by
    have hd01 := Finset.disjoint_left.mp (disjoint_partSet00_partSet01 M j hj)
    have hd10 := Finset.disjoint_left.mp (disjoint_partSet00_partSet10 M j hj)
    by_cases h00 : i ∈ partSet00 M j hj <;> by_cases h00' : i' ∈ partSet00 M j hj
    · simp [h00, h00', eq_comm]
    · rw [ite_eq_left h00, ite_eq_right h00']
      by_cases h10' : i' ∈ partSet10 M j hj
      · rw [ite_eq_left h10', Option.bind_eq_some_iff]
        constructor
        · rintro ⟨a, _, ha⟩
          split_ifs at ha with ha01
          · exact absurd ((Option.some.inj ha) ▸ ha01) (hd01 h00)
        · intro h; exact absurd (Option.some.inj h ▸ h00) h00'
      · rw [ite_eq_right h10']
        constructor
        · intro h; cases h
        · intro h; exact absurd (Option.some.inj h ▸ h00) h00'
    · rw [ite_eq_left h00', ite_eq_right h00]
      by_cases h01 : i ∈ partSet01 M j hj
      · rw [ite_eq_left h01, Option.bind_eq_some_iff]
        constructor
        · intro h; exact absurd (Option.some.inj h.symm ▸ h00') h00
        · rintro ⟨b, _, hb⟩
          split_ifs at hb with hb10
          · exact absurd ((Option.some.inj hb) ▸ hb10) (hd10 h00')
      · rw [ite_eq_right h01]
        constructor
        · intro h; exact absurd (Option.some.inj h.symm ▸ h00') h00
        · intro h; cases h
    · rw [ite_eq_right h00, ite_eq_right h00']
      by_cases h01 : i ∈ partSet01 M j hj <;> by_cases h10' : i' ∈ partSet10 M j hj
      · rw [ite_eq_left h01, ite_eq_left h10', Option.bind_eq_some_iff, Option.bind_eq_some_iff]
        constructor
        · rintro ⟨a, haφ, ha⟩
          split_ifs at ha with ha01
          obtain rfl := Option.some.inj ha
          exact ⟨i', (φ.eq_some_iff).mpr haφ, by rw [ite_eq_left h10']⟩
        · rintro ⟨b, hbφ, hb⟩
          split_ifs at hb with hb10
          obtain rfl := Option.some.inj hb
          exact ⟨i, (φ.eq_some_iff).mp hbφ, by rw [ite_eq_left h01]⟩
      · rw [ite_eq_left h01, ite_eq_right h10', Option.bind_eq_some_iff]
        constructor
        · intro h; cases h
        · rintro ⟨b, _, hb⟩; split_ifs at hb with hb10
          exact absurd ((Option.some.inj hb) ▸ hb10) h10'
      · rw [ite_eq_right h01, ite_eq_left h10', Option.bind_eq_some_iff]
        constructor
        · rintro ⟨a, _, ha⟩; split_ifs at ha with ha01
          exact absurd ((Option.some.inj ha) ▸ ha01) h01
        · intro h; cases h
      · rw [ite_eq_right h01, ite_eq_right h10']
        constructor <;> intro h <;> cases h

/-- On `partSet00 M j hj`, `compAssignment M j hj φ` acts as the identity `some i`. -/
@[simp]
theorem compAssignment_apply_of_mem_partSet00 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j : Fin n} {hj : j.val + 1 < n} (φ : Fin n ≃. Fin n) {i : Fin n}
    (hi : i ∈ partSet00 M j hj) : compAssignment M j hj φ i = some i := by
  change (if i ∈ partSet00 M j hj then some i else _) = some i; rw [ite_eq_left hi]

/-- On `partSet00 M j hj`, the inverse of `compAssignment M j hj φ` acts as `some i'`. -/
@[simp]
theorem compAssignment_symm_apply_of_mem_partSet00 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j : Fin n} {hj : j.val + 1 < n} (φ : Fin n ≃. Fin n) {i' : Fin n}
    (hi' : i' ∈ partSet00 M j hj) : (compAssignment M j hj φ).symm i' = some i' := by
  change (if i' ∈ partSet00 M j hj then some i' else _) = some i'; rw [ite_eq_left hi']

/-- Outside `partSet00 ∪ partSet01`, `compAssignment M j hj φ` evaluates to `none`. -/
theorem compAssignment_apply_eq_none {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j : Fin n} {hj : j.val + 1 < n} (φ : Fin n ≃. Fin n) {i : Fin n}
    (h00 : i ∉ partSet00 M j hj) (h01 : i ∉ partSet01 M j hj) :
    compAssignment M j hj φ i = none := by
  change (if i ∈ partSet00 M j hj then some i else if i ∈ partSet01 M j hj then _ else none) =
    none
  rw [ite_eq_right h00, ite_eq_right h01]

/-- Outside `partSet00 ∪ partSet10`, `(compAssignment M j hj φ).symm` evaluates to `none`. -/
theorem compAssignment_symm_apply_eq_none {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j : Fin n} {hj : j.val + 1 < n} (φ : Fin n ≃. Fin n) {i' : Fin n}
    (h00 : i' ∉ partSet00 M j hj) (h10 : i' ∉ partSet10 M j hj) :
    (compAssignment M j hj φ).symm i' = none := by
  change (if i' ∈ partSet00 M j hj then some i' else if i' ∈ partSet10 M j hj then _ else none) =
    none
  rw [ite_eq_right h00, ite_eq_right h10]

theorem mem_partSet10_of_symm_eq_some {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (ha : IsAssignmentMapping M j hj φ) (hf : FixesContinuations M j hj φ)
    {i i' : Fin n} (hi : i ∈ partSet01 M j hj) (hφ : φ.symm i = some i') :
    i' ∈ partSet10 M j hj := by
  have hi_eq := (φ.eq_some_iff).mp hφ
  have hm := ha.eq_one_of_eq_some hi_eq
  refine (mem_partSet10 M j hj i').mpr ⟨hm.1, ?_⟩
  rcases hbin i' ⟨j.val + 1, hj⟩ with h0 | h1
  · exact h0
  · exfalso
    have heq : i = i' := Option.some.inj (hi_eq.symm.trans ((hf i').mpr ⟨hm.1, h1⟩))
    have hi0 := ((mem_partSet01 M j hj i).mp hi).1
    rw [heq, hm.1] at hi0; cases hi0

theorem mem_partSet01_of_eq_some {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (ha : IsAssignmentMapping M j hj φ) (hf : FixesContinuations M j hj φ)
    {i' i : Fin n} (hi' : i' ∈ partSet10 M j hj) (hφ : φ i' = some i) :
    i ∈ partSet01 M j hj := by
  have hm := ha.eq_one_of_eq_some hφ
  refine (mem_partSet01 M j hj i).mpr ⟨?_, hm.2⟩
  rcases hbin i j with h0 | h1
  · exact h0
  · exfalso
    have heq : i' = i := Option.some.inj
      (((φ.eq_some_iff).mpr hφ).symm.trans ((φ.eq_some_iff).mpr ((hf i).mpr ⟨h1, hm.2⟩)))
    have hi'0 := ((mem_partSet10 M j hj i').mp hi').2
    rw [heq, hm.2] at hi'0; cases hi'0

/-- Under an assignment mapping fixing continuations on a binary matrix, `compAssignment` acts on
`partSet01 M j hj` exactly as `φ.symm`. -/
theorem compAssignment_apply_of_mem_partSet01 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (ha : IsAssignmentMapping M j hj φ) (hf : FixesContinuations M j hj φ) {i : Fin n}
    (hi : i ∈ partSet01 M j hj) : compAssignment M j hj φ i = φ.symm i := by
  have hnot00 := Finset.disjoint_left.mp (disjoint_partSet00_partSet01 M j hj).symm hi
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp ((ha.2 i).mpr ((mem_partSet01 M j hj i).mp hi).2)
  have hi'10 := mem_partSet10_of_symm_eq_some hbin ha hf hi hi'
  change (if i ∈ partSet00 M j hj then some i else if i ∈ partSet01 M j hj then
    (φ.symm i).bind fun x ↦ if x ∈ partSet10 M j hj then some x else none else none) = φ.symm i
  rw [ite_eq_right hnot00, ite_eq_left hi, hi']
  change (if i' ∈ partSet10 M j hj then some i' else none) = some i'
  rw [ite_eq_left hi'10]

/-- Under an assignment mapping fixing continuations on a binary matrix,
`(compAssignment M j hj φ).symm` acts on `partSet10 M j hj` exactly as `φ`. -/
theorem compAssignment_symm_apply_of_mem_partSet10 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (ha : IsAssignmentMapping M j hj φ) (hf : FixesContinuations M j hj φ) {i' : Fin n}
    (hi' : i' ∈ partSet10 M j hj) : (compAssignment M j hj φ).symm i' = φ i' := by
  have hnot00 := Finset.disjoint_left.mp (disjoint_partSet00_partSet10 M j hj).symm hi'
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((ha.1 i').mpr ((mem_partSet10 M j hj i').mp hi').1)
  have hi01 := mem_partSet01_of_eq_some hbin ha hf hi' hi
  change (if i' ∈ partSet00 M j hj then some i' else if i' ∈ partSet10 M j hj then
    (φ i').bind fun x ↦ if x ∈ partSet01 M j hj then some x else none else none) = φ i'
  rw [ite_eq_right hnot00, ite_eq_left hi', hi]
  change (if i ∈ partSet01 M j hj then some i else none) = some i
  rw [ite_eq_left hi01]

/-- Row permutation transforms any optimal assignment mapping at `j` into an optimal assignment
mapping for `rowPermMatrix π M`. -/
theorem isOptimalAssignment_rowPermAssignment {n : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (hφ : IsOptimalAssignment M j hj φ) :
    IsOptimalAssignment (rowPermMatrix π M) j hj (rowPermAssignment π φ) := by
  refine ⟨⟨fun i ↦ ?_, fun i' ↦ ?_⟩, fun i ↦ ?_, fun i i' h ↦ ?_⟩
  · simpa [rowPermMatrix_apply] using hφ.1.1 (π i)
  · simpa [rowPermMatrix_apply] using hφ.1.2 (π i')
  · simpa [rowPermMatrix_apply, Option.some.injEq] using
      (rowPermAssignment_eq_some_iff π φ i i).trans
        (by simpa [Option.some.injEq] using hφ.2.1 (π i))
  · rw [rowPermAssignment_eq_some_iff] at h
    simpa [partialRowSum_rowPermMatrix] using hφ.2.2 (π i) (π i') h

/-- The complementary assignment `compAssignment M j hj φ` is an optimal assignment mapping for
`dualMatrix M` whenever `M` is binary and `φ` is an optimal assignment mapping for `M`. -/
theorem isOptimalAssignment_compAssignment {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (hφ : IsOptimalAssignment M j hj φ) :
    IsOptimalAssignment (dualMatrix M) j hj (compAssignment M j hj φ) := by
  refine ⟨⟨fun i ↦ ?_, fun i' ↦ ?_⟩, fun i ↦ ?_, fun i i' h ↦ ?_⟩
  · by_cases h00 : i ∈ partSet00 M j hj
    · simp only [compAssignment_apply_of_mem_partSet00 φ h00, Option.isSome_some,
        dualMatrix_apply, true_iff]; have hm := (mem_partSet00 M j hj i).mp h00; omega
    · by_cases h01 : i ∈ partSet01 M j hj
      · rw [compAssignment_apply_of_mem_partSet01 hbin hφ.1 hφ.2.1 h01, hφ.1.2 i]
        have hm := (mem_partSet01 M j hj i).mp h01; simp [dualMatrix_apply, hm.1, hm.2]
      · rw [compAssignment_apply_eq_none φ h00 h01]
        simp only [Option.isSome_none, Bool.false_eq_true, dualMatrix_apply, false_iff]
        intro h1; rcases hbin i ⟨j.val + 1, hj⟩ with hz | ho
        · exact h00 ((mem_partSet00 M j hj i).mpr ⟨by omega, hz⟩)
        · exact h01 ((mem_partSet01 M j hj i).mpr ⟨by omega, ho⟩)
  · by_cases h00 : i' ∈ partSet00 M j hj
    · simp only [compAssignment_symm_apply_of_mem_partSet00 φ h00, Option.isSome_some,
        dualMatrix_apply, true_iff]; have hm := (mem_partSet00 M j hj i').mp h00; omega
    · by_cases h10 : i' ∈ partSet10 M j hj
      · rw [compAssignment_symm_apply_of_mem_partSet10 hbin hφ.1 hφ.2.1 h10, hφ.1.1 i']
        have hm := (mem_partSet10 M j hj i').mp h10; simp [dualMatrix_apply, hm.1, hm.2]
      · rw [compAssignment_symm_apply_eq_none φ h00 h10]
        simp only [Option.isSome_none, Bool.false_eq_true, dualMatrix_apply, false_iff]
        intro h1; rcases hbin i' j with hz | ho
        · exact h00 ((mem_partSet00 M j hj i').mpr ⟨hz, by omega⟩)
        · exact h10 ((mem_partSet10 M j hj i').mpr ⟨ho, by omega⟩)
  · constructor
    · intro h
      by_cases h00 : i ∈ partSet00 M j hj
      · have hm := (mem_partSet00 M j hj i).mp h00; simp [dualMatrix_apply, hm.1, hm.2]
      · by_cases h01 : i ∈ partSet01 M j hj
        · rw [compAssignment_apply_of_mem_partSet01 hbin hφ.1 hφ.2.1 h01] at h
          exact absurd (mem_partSet10_of_symm_eq_some hbin hφ.1 hφ.2.1 h01 h)
            (Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj).symm h01)
        · rw [compAssignment_apply_eq_none φ h00 h01] at h; cases h
    · intro ⟨h1, h2⟩
      exact compAssignment_apply_of_mem_partSet00 φ ((mem_partSet00 M j hj i).mpr
        ⟨by simpa [dualMatrix_apply] using h1, by simpa [dualMatrix_apply] using h2⟩)
  · by_cases h00 : i ∈ partSet00 M j hj
    · rw [compAssignment_apply_of_mem_partSet00 φ h00, Option.some.injEq] at h
      subst h; exact le_rfl
    · by_cases h01 : i ∈ partSet01 M j hj
      · rw [compAssignment_apply_of_mem_partSet01 hbin hφ.1 hφ.2.1 h01] at h
        have hns := hφ.2.2 i' i ((φ.eq_some_iff).mp h)
        rw [partialRowSum_dualMatrix, partialRowSum_dualMatrix]; omega
      · rw [compAssignment_apply_eq_none φ h00 h01] at h; cases h

/-- For a row `k`-uniform matrix, `rowRevAssignment φ = φ.symm` at the complementary column `j'`
(`j + j' + 2 = n`) is an optimal assignment mapping for `rowRevMatrix M` at `j`. -/
theorem isOptimalAssignment_rowRevAssignment {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) {j j' : Fin n} {hj : j.val + 1 < n} {hj' : j'.val + 1 < n}
    (hsum : j.val + j'.val + 2 = n) {φ : Fin n ≃. Fin n} (hφ : IsOptimalAssignment M j' hj' φ) :
    IsOptimalAssignment (rowRevMatrix M) j hj (rowRevAssignment φ) := by
  refine ⟨⟨fun i ↦ ?_, fun i' ↦ ?_⟩, fun i ↦ ?_, fun i i' h ↦ ?_⟩
  · simpa [rowRevMatrix_apply, fin_rev_eq_succ j j' hj' hsum] using hφ.1.2 i
  · simpa [rowRevMatrix_apply, fin_succ_rev_eq j j' hj hsum] using hφ.1.1 i'
  · rw [rowRevAssignment_apply, PEquiv.eq_some_iff, hφ.2.1 i, rowRevMatrix_apply,
      rowRevMatrix_apply, fin_rev_eq_succ j j' hj' hsum, fin_succ_rev_eq j j' hj hsum, and_comm]
  · rw [rowRevAssignment_apply, PEquiv.eq_some_iff] at h
    have hns := hφ.2.2 i' i h
    linarith [partialRowSum_rowRevMatrix_add hM i j j' hsum,
      partialRowSum_rowRevMatrix_add hM i' j j' hsum]

/-- Row permutation preserves `k`-optimality. -/
theorem isOptimalKMatrix_rowPermMatrix {n k : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) ℤ} (hopt : IsOptimalKMatrix k M) :
    IsOptimalKMatrix k (rowPermMatrix π M) := by
  obtain ⟨hK, hassign⟩ := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mp hopt
  exact (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mpr
    ⟨hK.rowPermMatrix π, fun j hj ↦
      ⟨rowPermAssignment π (hassign j hj).choose,
       isOptimalAssignment_rowPermAssignment π (hassign j hj).choose_spec⟩⟩

/-- Row permutation preserves `k`-optimality as an equivalence. -/
theorem isOptimalKMatrix_rowPermMatrix_iff {n k : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalKMatrix k (rowPermMatrix π M) ↔ IsOptimalKMatrix k M :=
  ⟨fun h ↦ by simpa using isOptimalKMatrix_rowPermMatrix π⁻¹ h,
   fun h ↦ isOptimalKMatrix_rowPermMatrix π h⟩

/-- Row reversal preserves `k`-optimality. -/
theorem isOptimalKMatrix_rowRevMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) : IsOptimalKMatrix k (rowRevMatrix M) := by
  obtain ⟨hK, hassign⟩ := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mp hopt
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mpr
    ⟨hK.rowRevMatrix, fun j hj ↦ ?_⟩
  let j' : Fin n := ⟨n - 2 - j.val, by omega⟩
  obtain ⟨φ, hφ⟩ := hassign j' (by dsimp [j']; omega)
  exact ⟨rowRevAssignment φ,
    isOptimalAssignment_rowRevAssignment hK.isRowKUniform (by dsimp [j']; omega) hφ⟩

/-- Row reversal preserves `k`-optimality as an equivalence. -/
theorem isOptimalKMatrix_rowRevMatrix_iff {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalKMatrix k (rowRevMatrix M) ↔ IsOptimalKMatrix k M :=
  ⟨fun h ↦ by simpa using isOptimalKMatrix_rowRevMatrix h, fun h ↦ isOptimalKMatrix_rowRevMatrix h⟩

/-- Binary duality transforms a `k`-optimal matrix into an `(n - k)`-optimal matrix. -/
theorem isOptimalKMatrix_dualMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) : IsOptimalKMatrix (n - k) (dualMatrix M) := by
  obtain ⟨hK, hassign⟩ := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mp hopt
  exact (isOptimalKMatrix_iff_exists_optimalAssignment_of_le (Nat.sub_le n k)).mpr
    ⟨hK.dualMatrix, fun j hj ↦
      ⟨compAssignment M j hj (hassign j hj).choose,
       isOptimalAssignment_compAssignment hK.1 (hassign j hj).choose_spec⟩⟩

/-- For `k ≤ n`, `dualMatrix M` is `(n - k)`-optimal iff `M` is `k`-optimal. -/
theorem isOptimalKMatrix_dualMatrix_iff {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalKMatrix (n - k) (dualMatrix M) ↔ IsOptimalKMatrix k M :=
  ⟨fun h ↦ by
      have h' := isOptimalKMatrix_dualMatrix h
      rwa [dualMatrix_dualMatrix, Nat.sub_sub_self hk] at h',
   fun h ↦ isOptimalKMatrix_dualMatrix h⟩

/-- Row permutation preserves matrix optimality. -/
theorem isOptimalMatrix_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) ℤ} (hopt : IsOptimalMatrix M) :
    IsOptimalMatrix (rowPermMatrix π M) := by
  rcases hopt with ⟨hbin, k, _, hKS⟩
  exact (isOptimalKMatrix_rowPermMatrix π ⟨hbin, hKS⟩).isOptimalMatrix

/-- Row permutation preserves matrix optimality as an equivalence. -/
theorem isOptimalMatrix_rowPermMatrix_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalMatrix (rowPermMatrix π M) ↔ IsOptimalMatrix M :=
  ⟨fun h ↦ by simpa using isOptimalMatrix_rowPermMatrix π⁻¹ h,
   fun h ↦ isOptimalMatrix_rowPermMatrix π h⟩

/-- Row reversal preserves matrix optimality. -/
theorem isOptimalMatrix_rowRevMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalMatrix M) : IsOptimalMatrix (rowRevMatrix M) := by
  rcases hopt with ⟨hbin, k, _, hKS⟩
  exact (isOptimalKMatrix_rowRevMatrix ⟨hbin, hKS⟩).isOptimalMatrix

/-- Row reversal preserves matrix optimality as an equivalence. -/
theorem isOptimalMatrix_rowRevMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalMatrix (rowRevMatrix M) ↔ IsOptimalMatrix M :=
  ⟨fun h ↦ by simpa using isOptimalMatrix_rowRevMatrix h, fun h ↦ isOptimalMatrix_rowRevMatrix h⟩

/-- Binary duality preserves matrix optimality. -/
theorem isOptimalMatrix_dualMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalMatrix M) : IsOptimalMatrix (dualMatrix M) := by
  rcases hopt with ⟨hbin, k, _, hKS⟩
  exact (isOptimalKMatrix_dualMatrix ⟨hbin, hKS⟩).isOptimalMatrix

/-- Binary duality preserves matrix optimality as an equivalence. -/
theorem isOptimalMatrix_dualMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsOptimalMatrix (dualMatrix M) ↔ IsOptimalMatrix M :=
  ⟨fun h ↦ by simpa using isOptimalMatrix_dualMatrix h, fun h ↦ isOptimalMatrix_dualMatrix h⟩

/-! ### Excess handovers and symmetry invariance -/

/-- Number of excess handovers at stage `(j, j + 1)` occurring at partial row sum `s`, namely
the minimum of the counts in `partSet10` and `partSet01` with partial sum `s`. -/
def excessHandoversAtSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (s : ℤ) : ℕ :=
  min ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s).card
    ((partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s).card

/-- Definitional equation for `excessHandoversAtSum`. -/
theorem excessHandoversAtSum_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (s : ℤ) :
    excessHandoversAtSum M j hj s =
      min ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s).card
        ((partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s).card := rfl

/-- Total number of excess handovers of `M` at stage handover `(j, j + 1)`. -/
def excessHandoversAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : ℕ :=
  ∑ s ∈ Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1), excessHandoversAtSum M j hj s

/-- Definitional equation for `excessHandoversAt`. -/
theorem excessHandoversAt_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    excessHandoversAt M j hj =
      ∑ s ∈ Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1), excessHandoversAtSum M j hj s := rfl

/-- Total number of excess handovers across all intermediate staging posts of `M`. -/
def excessHandovers {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  ∑ j : Fin n, if hj : j.val + 1 < n then excessHandoversAt M j hj else 0

/-- Definitional equation for `excessHandovers`. -/
theorem excessHandovers_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    excessHandovers M =
      ∑ j : Fin n, if hj : j.val + 1 < n then excessHandoversAt M j hj else 0 := rfl

/-- A matrix is reduced if it has zero excess handovers. -/
def IsReduced {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  excessHandovers M = 0

/-- Definitional characterization of `IsReduced`. -/
theorem isReduced_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsReduced M ↔ excessHandovers M = 0 := Iff.rfl

private theorem excessHandoversAtSum_eq_zero_of_not_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (j : Fin n) (hj : j.val + 1 < n) {s : ℤ}
    (hno : ∀ i, partialRowSum M i j = s → False) :
    excessHandoversAtSum M j hj s = 0 := by
  rw [excessHandoversAtSum_def]
  have hemp : ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    exact hno i (Finset.mem_filter.mp hi).2
  rw [hemp, Finset.card_empty, Nat.zero_min]

/-- For a binary matrix, `IsReduced M` holds iff no cyclist handing over a bicycle at any staging
post has the same partial row sum as a pedestrian picking up a bicycle at that post. -/
theorem isReduced_iff_forall_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) :
    IsReduced M ↔
      ∀ (j : Fin n) (hj : j.val + 1 < n),
        ∀ i₁ ∈ partSet10 M j hj, ∀ i₂ ∈ partSet01 M j hj,
          partialRowSum M i₁ j ≠ partialRowSum M i₂ j := by
  rw [isReduced_def, excessHandovers_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h0 j hj i₁ hi₁ i₂ hi₂ heq
    have hj0 := h0 j (Finset.mem_univ j)
    simp only [hj, ↓reduceDIte, excessHandoversAt_def, Finset.sum_eq_zero_iff] at hj0
    let s : ℤ := partialRowSum M i₁ j
    have hs0 := hj0 s (Finset.mem_Icc.mpr
      ⟨partialRowSum_nonneg hbin i₁ j, partialRowSum_le_succ hbin i₁ j⟩)
    rw [excessHandoversAtSum_def] at hs0
    have hc1 : 0 < ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s).card :=
      Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, rfl⟩⟩
    have hc2 : 0 < ((partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s).card :=
      Finset.card_pos.mpr ⟨i₂, Finset.mem_filter.mpr ⟨hi₂, heq.symm⟩⟩
    omega
  · intro hne j _
    split_ifs with hj
    · rw [excessHandoversAt_def, Finset.sum_eq_zero_iff]; intro s _; rw [excessHandoversAtSum_def]
      by_cases h1 : ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s).Nonempty
      · obtain ⟨i₁, hi₁⟩ := h1
        have hi₁_f := Finset.mem_filter.mp hi₁
        have hemp : ((partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro i₂ hi₂
          have hi₂_f := Finset.mem_filter.mp hi₂
          exact hne j hj i₁ hi₁_f.1 i₂ hi₂_f.1 (hi₁_f.2.trans hi₂_f.2.symm)
        rw [hemp, Finset.card_empty, Nat.min_zero]
      · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, Nat.zero_min]
    · rfl

private theorem card_filter_rowPerm_bij {n : ℕ} (π : Equiv.Perm (Fin n))
    (A B : Finset (Fin n)) (P Q : Fin n → ℤ) (s : ℤ)
    (hmem : ∀ i, i ∈ A ↔ π i ∈ B) (hval : ∀ i, P i = Q (π i)) :
    (A.filter fun i ↦ P i = s).card = (B.filter fun i ↦ Q i = s).card :=
  Finset.card_bij (fun i _ ↦ π i)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨(hmem i).mp hi.1, (hval i).symm.trans hi.2⟩)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun i hi ↦ ⟨π.symm i, by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨(hmem (π.symm i)).mpr (by simpa using hi.1),
        by rw [hval, Equiv.apply_symm_apply]; exact hi.2⟩, by simp⟩)

/-- Row permutation preserves the number of excess handovers. -/
theorem excessHandovers_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) :
    excessHandovers (rowPermMatrix π M) = excessHandovers M := by
  simp only [excessHandovers_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp only [excessHandoversAt_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [excessHandoversAtSum_def, excessHandoversAtSum_def,
      card_filter_rowPerm_bij π (partSet10 (rowPermMatrix π M) j hj) (partSet10 M j hj)
        (fun i ↦ partialRowSum (rowPermMatrix π M) i j) (fun i ↦ partialRowSum M i j) s
        (mem_partSet10_rowPermMatrix π M j hj) (fun i ↦ partialRowSum_rowPermMatrix π M i j),
      card_filter_rowPerm_bij π (partSet01 (rowPermMatrix π M) j hj) (partSet01 M j hj)
        (fun i ↦ partialRowSum (rowPermMatrix π M) i j) (fun i ↦ partialRowSum M i j) s
        (mem_partSet01_rowPermMatrix π M j hj) (fun i ↦ partialRowSum_rowPermMatrix π M i j)]
  · rfl

/-- Binary duality preserves the number of excess handovers. -/
theorem excessHandovers_dualMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    excessHandovers (dualMatrix M) = excessHandovers M := by
  simp only [excessHandovers_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp only [excessHandoversAt_def]
    refine Finset.sum_bij (fun s _ ↦ ((j.val : ℤ) + 1) - s)
      (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨((j.val : ℤ) + 1) - s,
        by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
      (fun s _ ↦ ?_)
    rw [excessHandoversAtSum_def, excessHandoversAtSum_def, min_comm]
    congr 1 <;> congr 1 <;> ext i <;>
      simp only [Finset.mem_filter, mem_partSet01_dualMatrix, mem_partSet10_dualMatrix,
        partialRowSum_dualMatrix] <;>
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  · rfl

private theorem excessHandoversAt_eq_sum_Icc {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (j : Fin n) (hj : j.val + 1 < n) :
    excessHandoversAt M j hj =
      ∑ s ∈ Finset.Icc (0 : ℤ) (k : ℤ), excessHandoversAtSum M j hj s := by
  rw [excessHandoversAt_def]
  let I := Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1)
  let J := Finset.Icc (0 : ℤ) (k : ℤ)
  have hbound : ∀ {s : ℤ}, (∃ i, partialRowSum M i j = s) → s ∈ I ∩ J := fun ⟨i, hi⟩ ↦
    Finset.mem_inter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi ▸ partialRowSum_nonneg hM.1 i j,
         hi ▸ partialRowSum_le_succ hM.1 i j⟩,
       Finset.mem_Icc.mpr ⟨hi ▸ partialRowSum_nonneg hM.1 i j,
         hi ▸ partialRowSum_le_k hM i j⟩⟩
  have h1 : ∑ s ∈ I, excessHandoversAtSum M j hj s =
      ∑ s ∈ I ∩ J, excessHandoversAtSum M j hj s :=
    (Finset.sum_subset Finset.inter_subset_left fun s _ hs ↦
      excessHandoversAtSum_eq_zero_of_not_bounds j hj fun i hi ↦ hs (hbound ⟨i, hi⟩)).symm
  have h2 : ∑ s ∈ J, excessHandoversAtSum M j hj s =
      ∑ s ∈ I ∩ J, excessHandoversAtSum M j hj s :=
    (Finset.sum_subset Finset.inter_subset_right fun s _ hs ↦
      excessHandoversAtSum_eq_zero_of_not_bounds j hj fun i hi ↦ hs (hbound ⟨i, hi⟩)).symm
  exact h1.trans h2.symm

/-- For a row `k`-uniform matrix, reversing columns preserves the number of excess handovers. -/
theorem excessHandovers_rowRevMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) : excessHandovers (rowRevMatrix M) = excessHandovers M := by
  let revPred : Fin n → Fin n := fun j ↦
    if hj : j.val + 1 < n then ⟨n - 2 - j.val, by omega⟩ else j
  have hinv : Function.Involutive revPred := fun j ↦ by
    dsimp [revPred]
    by_cases hj : j.val + 1 < n
    · have hj' : (n - 2 - j.val) + 1 < n := by omega
      simp only [hj, ↓reduceDIte, hj']
      ext; simp; omega
    · simp [hj]
  let e : Equiv.Perm (Fin n) := Function.Involutive.toPerm revPred hinv
  rw [excessHandovers_def, excessHandovers_def]
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  by_cases hj : j.val + 1 < n
  · let j' : Fin n := ⟨n - 2 - j.val, by omega⟩
    have hj' : j'.val + 1 < n := by dsimp [j']; omega
    have hej : e j = j' := by simp [e, revPred, hj, j']
    have hsum : j.val + j'.val + 2 = n := by dsimp [j']; omega
    simp only [hj, ↓reduceDIte, hej, hj']
    rw [excessHandoversAt_eq_sum_Icc hM.rowRevMatrix j hj, excessHandoversAt_eq_sum_Icc hM j' hj']
    refine Finset.sum_bij (fun s _ ↦ (k : ℤ) - s)
      (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨(k : ℤ) - s, by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩)
      (fun s _ ↦ ?_)
    rw [excessHandoversAtSum_def, excessHandoversAtSum_def, min_comm]
    congr 1 <;> congr 1 <;> ext i
    · simp only [Finset.mem_filter, mem_partSet01_rowRevMatrix M j j' hj hj' hsum]
      have hadd := partialRowSum_rowRevMatrix_add hM i j j' hsum
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    · simp only [Finset.mem_filter, mem_partSet10_rowRevMatrix M j j' hj hj' hsum]
      have hadd := partialRowSum_rowRevMatrix_add hM i j j' hsum
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  · have hej : e j = j := by simp [e, revPred, hj]
    simp [hj, hej]

/-- Every `k`-optimal matrix has the same number of excess handovers after row reversal. -/
theorem excessHandovers_rowRevMatrix_of_optimal {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) : excessHandovers (rowRevMatrix M) = excessHandovers M :=
  excessHandovers_rowRevMatrix hopt.isKUniform.isRowKUniform

/-! ### Transposition non-closure (`Examples 3.11`) -/

/-- The transpose `exampleM2ᵀ` of the minimal non-optimal `6 × 6` 3-uniform matrix `exampleM2`
is `3`-optimal, since `exampleM2ᵀ` is a row permutation of `exampleM1`. -/
theorem exampleM2_transpose_isOptimalKMatrix : IsOptimalKMatrix 3 exampleM2ᵀ := by
  let π : Equiv.Perm (Fin 6) := Equiv.swap 2 3
  have heq : exampleM2ᵀ = rowPermMatrix π exampleM1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [heq]
  exact isOptimalKMatrix_rowPermMatrix π exampleM1_isOptimalKMatrix

/-- The class of optimal binary matrices is not closed under transposition. -/
theorem exists_isOptimalKMatrix_not_transpose :
    ∃ M : Matrix (Fin 6) (Fin 6) ℤ, IsOptimalKMatrix 3 M ∧ ¬ IsOptimalKMatrix 3 Mᵀ :=
  ⟨exampleM2ᵀ, exampleM2_transpose_isOptimalKMatrix,
    by simpa [Matrix.transpose_transpose] using exampleM2_not_isOptimalKMatrix⟩

end Papers.arxiv_2104_08905
