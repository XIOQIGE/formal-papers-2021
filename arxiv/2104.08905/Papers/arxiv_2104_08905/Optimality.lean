module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.PEquiv
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2104_08905.Defs

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Schemes, Assignment Mappings, Cohort Condition, and Matrix Symmetries

This module builds on `Papers.arxiv_2104_08905.Defs` to establish the main optimality
characterizations and matrix symmetries for the `(n, k)` Biker-Hiker problem:

1. **Handover partition sets and assignment mappings**: `partSet11`, `partSet10`, `partSet01`,
   `partSet00`, `IsAssignmentMapping`, `FixesContinuations`, `IsNonStallingAssignment`, and
   `IsOptimalAssignment`.
2. **Characterization of optimal schemes (Theorem 3.2)**: cycle/chain bypass lemma
   `exists_optimalAssignment_of_nonStalling`, prefix-dominance equivalence
   `exists_optimalAssignment_iff_forall_card_le`, and the full optimality characterization
   `isOptimalKMatrix_iff_exists_optimalAssignment` /
   `isOptimalMatrix_iff_exists_optimalAssignment`.
3. **Cohort cycle-availability condition (Proposition 2.3)**:
   `isOptimalKScheme_iff_kUniform_and_cohortAvailable`.
4. **Matrix symmetries (Definition 3.13 & Section 4)**: `rowPermMatrix`, `rowRevMatrix`,
   `colRevMatrix`, and `dualMatrix` with their uniformity, partial-sum, and ride-count lemmas.

## Main declarations

- `partSet11`, `partSet10`, `partSet01`, `partSet00`
- `IsAssignmentMapping`, `FixesContinuations`, `IsNonStallingAssignment`, `IsOptimalAssignment`
- `exists_optimalAssignment_of_nonStalling`, `exists_optimalAssignment_iff_forall_card_le`
- `isOptimalKMatrix_iff_exists_optimalAssignment`, `isOptimalMatrix_iff_exists_optimalAssignment`
- `isOptimalKScheme_iff_kUniform_and_cohortAvailable`
- `rowPermMatrix`, `rowRevMatrix`, `colRevMatrix`, `dualMatrix`

## Source correspondence

- `main.tex`:
  - Proposition 2.3 -> `isOptimalKScheme_iff_kUniform_and_cohortAvailable`
  - Definition 3.1 -> `IsAssignmentMapping`
  - Theorem 3.2 -> `exists_optimalAssignment_of_nonStalling`,
    `isOptimalKMatrix_iff_exists_optimalAssignment`, `isOptimalMatrix_iff_exists_optimalAssignment`
  - Definition 3.3(i)–(ii) -> `IsOptimalAssignment`, `partSet11`, `partSet10`, `partSet01`,
    `partSet00`
  - Definition 3.13 & Section 4 `M_c` -> `rowPermMatrix`, `rowRevMatrix`, `colRevMatrix`,
    `dualMatrix`
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Partition sets, assignment mappings, Theorem 3.2, and Proposition 2.3 -/

/-- Travellers cycling both stage `j` and stage `j + 1`. -/
def partSet11 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 1

/-- Travellers cycling stage `j` and walking stage `j + 1`. -/
def partSet10 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 0

/-- Travellers walking stage `j` and cycling stage `j + 1`. -/
def partSet01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1

/-- Travellers walking both stage `j` and stage `j + 1`. -/
def partSet00 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 0

@[simp]
theorem mem_partSet11 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet11 M j hj ↔ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 1 := by simp [partSet11]

@[simp]
theorem mem_partSet10 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet10 M j hj ↔ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 0 := by simp [partSet10]

@[simp]
theorem mem_partSet01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet01 M j hj ↔ M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1 := by simp [partSet01]

@[simp]
theorem mem_partSet00 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (i : Fin n) :
    i ∈ partSet00 M j hj ↔ M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 0 := by simp [partSet00]

theorem disjoint_partSet11_partSet10 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : Disjoint (partSet11 M j hj) (partSet10 M j hj) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; simp_all

theorem disjoint_partSet11_partSet01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : Disjoint (partSet11 M j hj) (partSet01 M j hj) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; simp_all

theorem disjoint_partSet10_partSet01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : Disjoint (partSet10 M j hj) (partSet01 M j hj) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂; simp_all

theorem partSet11_union_partSet10 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsBinaryMatrix M) (j : Fin n) (hj : j.val + 1 < n) :
    partSet11 M j hj ∪ partSet10 M j hj = Finset.univ.filter fun i ↦ M i j = 1 := by
  ext i; simp only [Finset.mem_union, mem_partSet11, mem_partSet10, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases hM i ⟨j.val + 1, hj⟩ with h | h <;> simp [h]

theorem partSet11_union_partSet01 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsBinaryMatrix M) (j : Fin n) (hj : j.val + 1 < n) :
    partSet11 M j hj ∪ partSet01 M j hj =
      Finset.univ.filter fun i ↦ M i ⟨j.val + 1, hj⟩ = 1 := by
  ext i; simp only [Finset.mem_union, mem_partSet11, mem_partSet01, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases hM i j with h | h <;> simp [h]

theorem card_partSet10_eq_card_partSet01 {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsColKUniform k M) (j : Fin n) (hj : j.val + 1 < n) :
    (partSet10 M j hj).card = (partSet01 M j hj).card := by
  have h1 : (partSet11 M j hj).card + (partSet10 M j hj).card = k := by
    rw [← Finset.card_union_of_disjoint (disjoint_partSet11_partSet10 M j hj),
      partSet11_union_partSet10 hM.1 j hj, hM.card_filter_eq j]
  have h2 : (partSet11 M j hj).card + (partSet01 M j hj).card = k := by
    rw [← Finset.card_union_of_disjoint (disjoint_partSet11_partSet01 M j hj),
      partSet11_union_partSet01 hM.1 j hj, hM.card_filter_eq ⟨j.val + 1, hj⟩]
  omega

/-- A partial bijection `φ : Fin n ≃. Fin n` is an assignment mapping at handover `(j, j + 1)`
if its domain is `{i | M i j = 1}` and its range is `{i' | M i' (j + 1) = 1}`. -/
def IsAssignmentMapping {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) : Prop :=
  (∀ i, (φ i).isSome ↔ M i j = 1) ∧
    (∀ i', (φ.symm i').isSome ↔ M i' ⟨j.val + 1, hj⟩ = 1)

theorem isAssignmentMapping_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) :
    IsAssignmentMapping M j hj φ ↔
      (∀ i, (φ i).isSome ↔ M i j = 1) ∧
        (∀ i', (φ.symm i').isSome ↔ M i' ⟨j.val + 1, hj⟩ = 1) := Iff.rfl

/-- `φ` fixes continuations if `φ i = some i` iff `i` cycles both stage `j` and `j + 1`. -/
def FixesContinuations {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) : Prop :=
  ∀ i, φ i = some i ↔ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 1

theorem fixesContinuations_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) :
    FixesContinuations M j hj φ ↔
      ∀ i, φ i = some i ↔ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 1 := Iff.rfl

/-- `φ` is non-stalling if whenever `φ i = some i'`, `i` has cycled at least as many stages as
`i'` through stage `j`. -/
def IsNonStallingAssignment {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (_hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) : Prop :=
  ∀ i i', φ i = some i' → partialRowSum M i' j ≤ partialRowSum M i j

theorem isNonStallingAssignment_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) :
    IsNonStallingAssignment M j hj φ ↔
      ∀ i i', φ i = some i' → partialRowSum M i' j ≤ partialRowSum M i j := Iff.rfl

/-- An assignment mapping is optimal if it fixes continuations and is non-stalling. -/
def IsOptimalAssignment {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) : Prop :=
  IsAssignmentMapping M j hj φ ∧ FixesContinuations M j hj φ ∧
    IsNonStallingAssignment M j hj φ

theorem isOptimalAssignment_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n) :
    IsOptimalAssignment M j hj φ ↔
      IsAssignmentMapping M j hj φ ∧ FixesContinuations M j hj φ ∧
        IsNonStallingAssignment M j hj φ := Iff.rfl

theorem IsAssignmentMapping.eq_one_of_eq_some {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (hφ : IsAssignmentMapping M j hj φ) {i i' : Fin n} (h : φ i = some i') :
    M i j = 1 ∧ M i' ⟨j.val + 1, hj⟩ = 1 :=
  ⟨(hφ.1 i).mp (by simp [h]), (hφ.2 i').mp (by simp [(φ.eq_some_iff).mpr h])⟩

private def pequivOfSubtypeEquiv {n : ℕ} {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (e : { i : Fin n // P i } ≃ { i' : Fin n // Q i' }) : Fin n ≃. Fin n where
  toFun i := if h : P i then some (e ⟨i, h⟩).1 else none
  invFun i' := if h' : Q i' then some (e.symm ⟨i', h'⟩).1 else none
  inv i i' := by
    by_cases hi : P i <;> by_cases hi' : Q i'
    · simp only [hi, ↓reduceDIte, hi', Option.some.injEq]
      exact ⟨fun h ↦ by
          have : e.symm ⟨i', hi'⟩ = ⟨i, hi⟩ := Subtype.ext h
          exact congrArg Subtype.val ((Equiv.symm_apply_eq e).mp this).symm,
        fun h ↦ by
          have : (⟨i', hi'⟩ : { x // Q x }) = e ⟨i, hi⟩ := Subtype.ext h.symm
          exact congrArg Subtype.val ((Equiv.symm_apply_eq e).mpr this)⟩
    · have hne : (e ⟨i, hi⟩).1 ≠ i' := fun h ↦ hi' (h ▸ (e ⟨i, hi⟩).2)
      simp [hi, hi', hne]
    · have hne : (e.symm ⟨i', hi'⟩).1 ≠ i := fun h ↦ hi (h ▸ (e.symm ⟨i', hi'⟩).2)
      simp [hi, hi', hne]
    · simp [hi, hi']

/-- Any non-stalling assignment mapping can be modified (by resolving cycles and maximal chains
through `partSet11`) into an optimal assignment mapping fixing all continuations. -/
theorem exists_optimalAssignment_of_nonStalling {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j : Fin n} (hj : j.val + 1 < n) {φ : Fin n ≃. Fin n}
    (hφ : IsAssignmentMapping M j hj φ) (hns : IsNonStallingAssignment M j hj φ) :
    ∃ ψ : Fin n ≃. Fin n, IsOptimalAssignment M j hj ψ := by
  let defect (f : Fin n ≃. Fin n) : Finset (Fin n) :=
    (partSet11 M j hj).filter fun i ↦ f i ≠ some i
  have hrec : ∀ m (f : Fin n ≃. Fin n), (defect f).card = m →
      IsAssignmentMapping M j hj f → IsNonStallingAssignment M j hj f →
      ∃ ψ : Fin n ≃. Fin n, IsOptimalAssignment M j hj ψ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro f hm hf hfns
      by_cases hne : (defect f).Nonempty
      · obtain ⟨i, hi_mem⟩ := hne
        have hi_p11 := (mem_partSet11 M j hj i).mp (Finset.mem_filter.mp hi_mem).1
        have hi_ne : f i ≠ some i := (Finset.mem_filter.mp hi_mem).2
        obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp ((hf.1 i).mpr hi_p11.1)
        obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp ((hf.2 i).mpr hi_p11.2)
        have hi₀' : f i₀ = some i := (f.eq_some_iff).mp hi₀
        have hne_i' : i' ≠ i := fun h ↦ hi_ne (h ▸ hi')
        have hne_i₀ : i₀ ≠ i := fun h ↦ hi_ne (h ▸ hi₀')
        have h_not_x_i : ∀ x, x ≠ i → x ≠ i₀ → f x ≠ some i := fun x _ hxi₀ hfx ↦
          hxi₀ (Option.some.inj (((f.eq_some_iff).mpr hfx).symm.trans hi₀))
        have h_not_x_i' : ∀ x, x ≠ i → x ≠ i₀ → f x ≠ some i' := fun x hxi _ hfx ↦
          hxi (Option.some.inj (((f.eq_some_iff).mpr hfx).symm.trans ((f.eq_some_iff).mpr hi')))
        let g : Fin n ≃. Fin n :=
          { toFun := fun x ↦ if x = i then some i else if x = i₀ then some i' else f x
            invFun := fun y ↦ if y = i then some i else if y = i' then some i₀ else f.symm y
            inv := fun x y ↦ by
              have hl : (if x = i then some i else if x = i₀ then some i' else f x) = some y →
                  (if y = i then some i else if y = i' then some i₀ else f.symm y) = some x := by
                intro h
                by_cases hxi : x = i
                · simp only [hxi, ↓reduceIte] at h
                  have hyi : y = i := (Option.some.inj h).symm
                  simp [hyi, hxi]
                · simp only [hxi, ↓reduceIte] at h
                  by_cases hxi₀ : x = i₀
                  · simp only [hxi₀, ↓reduceIte] at h
                    have hyi' : y = i' := (Option.some.inj h).symm
                    simp [hyi', hne_i', hxi₀]
                  · simp only [hxi₀, ↓reduceIte] at h
                    have hyi : y ≠ i := fun hy ↦ h_not_x_i x hxi hxi₀ (hy ▸ h)
                    have hyi' : y ≠ i' := fun hy ↦ h_not_x_i' x hxi hxi₀ (hy ▸ h)
                    simp [hyi, hyi', (f.eq_some_iff).mpr h]
              have hr : (if y = i then some i else if y = i' then some i₀ else f.symm y) = some x →
                  (if x = i then some i else if x = i₀ then some i' else f x) = some y := by
                intro h
                by_cases hyi : y = i
                · simp only [hyi, ↓reduceIte] at h
                  have hxi : x = i := (Option.some.inj h).symm
                  simp [hxi, hyi]
                · simp only [hyi, ↓reduceIte] at h
                  by_cases hyi' : y = i'
                  · simp only [hyi', ↓reduceIte] at h
                    have hxi₀ : x = i₀ := (Option.some.inj h).symm
                    simp [hxi₀, hne_i₀, hyi']
                  · simp only [hyi', ↓reduceIte] at h
                    have hfx : f x = some y := (f.eq_some_iff).mp h
                    have hxi : x ≠ i := fun hx ↦
                      hyi' (Option.some.inj ((hfx.symm.trans (hx ▸ hi'))))
                    have hxi₀ : x ≠ i₀ := fun hx ↦
                      hyi (Option.some.inj ((hfx.symm.trans (hx ▸ hi₀'))))
                    simp [hxi, hxi₀, hfx]
              exact ⟨hr, hl⟩ }
        have hg_assign : IsAssignmentMapping M j hj g := by
          refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
          · dsimp [g]; split_ifs with hxi hxi₀
            · simp [hxi, hi_p11.1]
            · simp [hxi₀, (hf.eq_one_of_eq_some hi₀').1]
            · exact hf.1 x
          · change (if y = i then some i else if y = i' then some i₀ else f.symm y).isSome =
              true ↔ _
            split_ifs with hyi hyi'
            · simp [hyi, hi_p11.2]
            · simp [hyi', (hf.eq_one_of_eq_some hi').2]
            · exact hf.2 y
        have hg_ns : IsNonStallingAssignment M j hj g := by
          intro x y hxy; dsimp [g] at hxy
          by_cases hxi : x = i
          · simp only [hxi, ↓reduceIte] at hxy
            rw [hxi, Option.some.inj hxy]
          · simp only [hxi, ↓reduceIte] at hxy
            by_cases hxi₀ : x = i₀
            · simp only [hxi₀, ↓reduceIte] at hxy
              rw [hxi₀, ← Option.some.inj hxy]
              exact le_trans (hfns i i' hi') (hfns i₀ i hi₀')
            · simp only [hxi₀, ↓reduceIte] at hxy
              exact hfns x y hxy
        have hsub : defect g ⊆ (defect f).erase i := by
          intro x hx
          simp only [defect, Finset.mem_filter, mem_partSet11] at hx
          have hxi : x ≠ i := fun h ↦ hx.2 (by subst h; simp [g])
          refine Finset.mem_erase.mpr ⟨hxi, Finset.mem_filter.mpr ⟨by simp [hx.1], fun hfx ↦ ?_⟩⟩
          by_cases hxi₀ : x = i₀
          · subst hxi₀; rw [hi₀'] at hfx; exact hne_i₀ (Option.some.inj hfx).symm
          · exact hx.2 (by simpa [g, hxi, hxi₀] using hfx)
        have hcard_lt : (defect g).card < m := by
          rw [← hm]
          exact (Finset.card_le_card hsub).trans_lt (by
            rw [Finset.card_erase_of_mem hi_mem]
            exact Nat.sub_lt (Finset.card_pos.mpr ⟨i, hi_mem⟩) Nat.one_pos)
        exact ih (defect g).card hcard_lt g rfl hg_assign hg_ns
      · refine ⟨f, hf, fun x ↦ ⟨fun hfx ↦ hf.eq_one_of_eq_some hfx, fun ⟨hx1, hx2⟩ ↦ ?_⟩, hfns⟩
        exact by_contra fun hne_some ↦ hne ⟨x, Finset.mem_filter.mpr ⟨by simp [hx1, hx2], hne_some⟩⟩
  exact hrec (defect φ).card φ rfl hφ hns

private theorem exists_inj_of_dominance {α β : Type*} [Fintype α] [Fintype β]
    (vα : α → ℤ) (vβ : β → ℤ)
    (hdom : ∀ s : ℤ,
      (Finset.univ.filter fun a : α ↦ s ≤ vα a).card ≤
        (Finset.univ.filter fun b : β ↦ s ≤ vβ b).card) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a : α, vα a ≤ vβ (f a) := by
  classical
  refine (Fintype.all_card_le_filter_rel_iff_exists_injective (fun a b ↦ vα a ≤ vβ b)).mp ?_
  intro A
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := A.exists_min_image vα hA
    have hA_sub : A ⊆ Finset.univ.filter fun a : α ↦ vα a₀ ≤ vα a :=
      fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha₀_min a ha⟩
    have hB_sub : (Finset.univ.filter fun b : β ↦ vα a₀ ≤ vβ b) ⊆
        Finset.univ.filter fun b : β ↦ ∃ a ∈ A, vα a ≤ vβ b :=
      fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ b, a₀, ha₀_mem, (Finset.mem_filter.mp hb).2⟩
    exact (Finset.card_le_card hA_sub).trans ((hdom (vα a₀)).trans (Finset.card_le_card hB_sub))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]; exact Nat.zero_le _

/-- Existence of an optimal assignment mapping at `(j, j + 1)` is equivalent to prefix
dominance of partial row sums between `partSet10` and `partSet01`. -/
theorem exists_optimalAssignment_iff_forall_card_le {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsColKUniform k M) {j : Fin n} (hj : j.val + 1 < n) :
    (∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ) ↔
      ∀ s : ℤ, ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card ≤
        ((partSet10 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card := by
  constructor
  · rintro ⟨φ, hφ_a, hφ_fix, hφ_ns⟩ s
    have hmap : ∀ i' ∈ (partSet01 M j hj).filter (fun i ↦ s ≤ partialRowSum M i j),
        ∃ i, φ.symm i' = some i ∧ i ∈ (partSet10 M j hj).filter
          (fun x ↦ s ≤ partialRowSum M x j) := by
      intro i' hi'
      simp only [Finset.mem_filter, mem_partSet01] at hi'
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((hφ_a.2 i').mpr hi'.1.2)
      have hi_fwd : φ i = some i' := (φ.eq_some_iff).mp hi
      have him : M i j = 1 := (hφ_a.eq_one_of_eq_some hi_fwd).1
      have hi_zero : M i ⟨j.val + 1, hj⟩ = 0 := by
        rcases hM.1 i ⟨j.val + 1, hj⟩ with h0 | h1
        · exact h0
        · have heq := Option.some.inj (hi_fwd.symm.trans ((hφ_fix i).mpr ⟨him, h1⟩))
          subst heq; rw [hi'.1.1] at him; cases him
      exact ⟨i, hi, Finset.mem_filter.mpr ⟨(mem_partSet10 M j hj i).mpr ⟨him, hi_zero⟩,
        le_trans hi'.2 (hφ_ns i i' hi_fwd)⟩⟩
    refine Finset.card_le_card_of_injOn (fun i' ↦ (φ.symm i').getD i')
      (fun i' hi' ↦ by obtain ⟨i, hi, hiT⟩ := hmap i' hi'; simpa [hi] using hiT)
      (fun i'₁ hi'₁ i'₂ hi'₂ h ↦ by
        obtain ⟨i₁, hi₁, _⟩ := hmap i'₁ hi'₁; obtain ⟨i₂, hi₂, _⟩ := hmap i'₂ hi'₂
        have heq : i₁ = i₂ := by simpa [hi₁, hi₂] using h
        subst heq
        exact Option.some.inj (((φ.eq_some_iff).mp hi₁).symm.trans ((φ.eq_some_iff).mp hi₂)))
  · intro hdom
    let A := { i' : Fin n // i' ∈ partSet01 M j hj }
    let B := { i : Fin n // i ∈ partSet10 M j hj }
    have hdom' : ∀ s : ℤ,
        (Finset.univ.filter fun a : A ↦ s ≤ partialRowSum M a.1 j).card ≤
          (Finset.univ.filter fun b : B ↦ s ≤ partialRowSum M b.1 j).card := by
      intro s
      have hA : (Finset.univ.filter fun a : A ↦ s ≤ partialRowSum M a.1 j).card =
          ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card :=
        Finset.card_bij (fun a _ ↦ a.1)
          (fun a ha ↦ Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      have hB : (Finset.univ.filter fun b : B ↦ s ≤ partialRowSum M b.1 j).card =
          ((partSet10 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card :=
        Finset.card_bij (fun b _ ↦ b.1)
          (fun b hb ↦ Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      rw [hA, hB]; exact hdom s
    obtain ⟨f, hf_inj, hf_le⟩ := exists_inj_of_dominance
      (fun a : A ↦ partialRowSum M a.1 j) (fun b : B ↦ partialRowSum M b.1 j) hdom'
    have hcard_eq : Fintype.card A = Fintype.card B := by
      simp only [A, B, Fintype.card_coe]; exact (card_partSet10_eq_card_partSet01 hM j hj).symm
    let e : B ≃ A := (Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)).symm
    have he_le : ∀ b : B, partialRowSum M (e b).1 j ≤ partialRowSum M b.1 j := fun b ↦ by
      have hfe : f (e b) = b :=
        (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, hcard_eq⟩)).apply_symm_apply b
      simpa [hfe] using hf_le (e b)
    classical
    let C₁ := { i : Fin n // i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj }
    let C₂ := { i' : Fin n // i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj }
    let toC₂ : C₁ → C₂ := fun x ↦
      if h11 : x.1 ∈ partSet11 M j hj then ⟨x.1, Or.inl h11⟩
      else ⟨(e ⟨x.1, x.2.resolve_left h11⟩).1, Or.inr (e ⟨x.1, x.2.resolve_left h11⟩).2⟩
    let invC₁ : C₂ → C₁ := fun x ↦
      if h11 : x.1 ∈ partSet11 M j hj then ⟨x.1, Or.inl h11⟩
      else ⟨(e.symm ⟨x.1, x.2.resolve_left h11⟩).1, Or.inr (e.symm ⟨x.1, x.2.resolve_left h11⟩).2⟩
    have htoC₂_pos : ∀ (x : C₁) (h11 : x.1 ∈ partSet11 M j hj),
        toC₂ x = ⟨x.1, Or.inl h11⟩ := fun x h11 ↦ by simp only [toC₂, h11, ↓reduceDIte]
    have htoC₂_neg : ∀ (x : C₁) (h11 : x.1 ∉ partSet11 M j hj),
        toC₂ x = ⟨(e ⟨x.1, x.2.resolve_left h11⟩).1, Or.inr (e ⟨x.1, x.2.resolve_left h11⟩).2⟩ :=
      fun x h11 ↦ by simp only [toC₂, h11, ↓reduceDIte]
    have hinvC₁_pos : ∀ (x : C₂) (h11 : x.1 ∈ partSet11 M j hj),
        invC₁ x = ⟨x.1, Or.inl h11⟩ := fun x h11 ↦ by simp only [invC₁, h11, ↓reduceDIte]
    have hinvC₁_neg : ∀ (x : C₂) (h11 : x.1 ∉ partSet11 M j hj),
        invC₁ x = ⟨(e.symm ⟨x.1, x.2.resolve_left h11⟩).1,
          Or.inr (e.symm ⟨x.1, x.2.resolve_left h11⟩).2⟩ := fun x h11 ↦ by
      simp only [invC₁, h11, ↓reduceDIte]
    let efull : C₁ ≃ C₂ :=
      { toFun := toC₂
        invFun := invC₁
        left_inv := fun ⟨i, hi⟩ ↦ by
          by_cases h11 : i ∈ partSet11 M j hj
          · rw [htoC₂_pos ⟨i, hi⟩ h11, hinvC₁_pos _ h11]
          · have h10 := hi.resolve_left h11
            have hnot : (e ⟨i, h10⟩).1 ∉ partSet11 M j hj := fun hm ↦
              Finset.disjoint_left.mp (disjoint_partSet11_partSet01 M j hj) hm (e ⟨i, h10⟩).2
            rw [htoC₂_neg ⟨i, hi⟩ h11, hinvC₁_neg _ hnot]
            apply Subtype.ext
            change (e.symm ⟨(e ⟨i, h10⟩).1, _⟩).1 = i
            have hsub : (⟨(e ⟨i, h10⟩).1, (Or.inr (e ⟨i, h10⟩).2 :
                (e ⟨i, h10⟩).1 ∈ partSet11 M j hj ∨
                  (e ⟨i, h10⟩).1 ∈ partSet01 M j hj).resolve_left hnot⟩ : A) =
                e ⟨i, h10⟩ := Subtype.ext rfl
            rw [hsub, e.symm_apply_apply]
        right_inv := fun ⟨i', hi'⟩ ↦ by
          by_cases h11 : i' ∈ partSet11 M j hj
          · rw [hinvC₁_pos ⟨i', hi'⟩ h11, htoC₂_pos _ h11]
          · have h01 := hi'.resolve_left h11
            have hnot : (e.symm ⟨i', h01⟩).1 ∉ partSet11 M j hj := fun hm ↦
              Finset.disjoint_left.mp (disjoint_partSet11_partSet10 M j hj)
                hm (e.symm ⟨i', h01⟩).2
            rw [hinvC₁_neg ⟨i', hi'⟩ h11, htoC₂_neg _ hnot]
            apply Subtype.ext
            change (e ⟨(e.symm ⟨i', h01⟩).1, _⟩).1 = i'
            have hsub : (⟨(e.symm ⟨i', h01⟩).1, (Or.inr (e.symm ⟨i', h01⟩).2 :
                (e.symm ⟨i', h01⟩).1 ∈ partSet11 M j hj ∨
                  (e.symm ⟨i', h01⟩).1 ∈ partSet10 M j hj).resolve_left hnot⟩ : B) =
                e.symm ⟨i', h01⟩ := Subtype.ext rfl
            rw [hsub, e.apply_symm_apply] }
    let ψ := pequivOfSubtypeEquiv efull
    refine ⟨ψ, ⟨fun i ↦ ?_, fun i' ↦ ?_⟩, fun i ↦ ?_, fun i i' h ↦ ?_⟩
    · change (if h : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj
        then some (efull ⟨i, h⟩).1 else none).isSome = true ↔ M i j = 1
      split_ifs with h
      · simp only [Option.isSome_some, true_iff]
        rcases h with h11 | h10
        · exact ((mem_partSet11 M j hj i).mp h11).1
        · exact ((mem_partSet10 M j hj i).mp h10).1
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hm; rcases hM.1 i ⟨j.val + 1, hj⟩ with h0 | h1
        · exact h (Or.inr ((mem_partSet10 M j hj i).mpr ⟨hm, h0⟩))
        · exact h (Or.inl ((mem_partSet11 M j hj i).mpr ⟨hm, h1⟩))
    · change (if h' : i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj
        then some (efull.symm ⟨i', h'⟩).1 else none).isSome = true ↔ M i' ⟨j.val + 1, hj⟩ = 1
      split_ifs with h'
      · simp only [Option.isSome_some, true_iff]
        rcases h' with h11 | h01
        · exact ((mem_partSet11 M j hj i').mp h11).2
        · exact ((mem_partSet01 M j hj i').mp h01).2
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hm; rcases hM.1 i' j with h0 | h1
        · exact h' (Or.inr ((mem_partSet01 M j hj i').mpr ⟨h0, hm⟩))
        · exact h' (Or.inl ((mem_partSet11 M j hj i').mpr ⟨h1, hm⟩))
    · change (if h : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj
        then some (efull ⟨i, h⟩).1 else none) = some i ↔ M i j = 1 ∧ M i ⟨j.val + 1, hj⟩ = 1
      split_ifs with h
      · by_cases h11 : i ∈ partSet11 M j hj
        · have hefull : (efull ⟨i, h⟩).1 = i := congrArg Subtype.val (htoC₂_pos ⟨i, h⟩ h11)
          rw [hefull]; simp [(mem_partSet11 M j hj i).mp h11]
        · have h10 := h.resolve_left h11
          have hefull : (efull ⟨i, h⟩).1 = (e ⟨i, h10⟩).1 :=
            congrArg Subtype.val (htoC₂_neg ⟨i, h⟩ h11)
          have hmem : (e ⟨i, h10⟩).1 ∈ partSet01 M j hj := (e ⟨i, h10⟩).2
          rw [Option.some.injEq, hefull]
          exact ⟨fun heq ↦ absurd (heq ▸ hmem)
              (Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj) h10),
            fun hm ↦ absurd ((mem_partSet11 M j hj i).mpr hm) h11⟩
      · simp only [false_iff, not_and]
        intro hm1 hm2; exact h (Or.inl ((mem_partSet11 M j hj i).mpr ⟨hm1, hm2⟩))
    · change (if h : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj
        then some (efull ⟨i, h⟩).1 else none) = some i' at h
      split_ifs at h with hi
      by_cases h11 : i ∈ partSet11 M j hj
      · have hefull : (efull ⟨i, hi⟩).1 = i := congrArg Subtype.val (htoC₂_pos ⟨i, hi⟩ h11)
        have heq : i = i' := hefull ▸ Option.some.inj h
        subst heq; exact le_rfl
      · have hefull : (efull ⟨i, hi⟩).1 = (e ⟨i, hi.resolve_left h11⟩).1 :=
          congrArg Subtype.val (htoC₂_neg ⟨i, hi⟩ h11)
        have heq : (e ⟨i, hi.resolve_left h11⟩).1 = i' := hefull ▸ Option.some.inj h
        rw [← heq]; exact he_le ⟨i, hi.resolve_left h11⟩

private noncomputable def bikeOfStage {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hCol : IsColKUniform k M)
    (hassign : ∀ (j : Fin n) (hj : j.val + 1 < n),
      ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ) :
    ∀ (j : ℕ) (hj : j < n) (i : Fin n), M i ⟨j, hj⟩ = 1 → Fin k
  | 0, hj, i, hi => by
    classical
    let e0 : { x : Fin n // M x ⟨0, hj⟩ = 1 } ≃ Fin k :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hCol.card_filter_eq ⟨0, hj⟩)
    exact e0 ⟨i, hi⟩
  | j + 1, hj, i', hi' =>
    let j0 : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
    let φ : Fin n ≃. Fin n := Classical.choose (hassign j0 hj)
    let hφ : IsOptimalAssignment M j0 hj φ := Classical.choose_spec (hassign j0 hj)
    have hsome : (φ.symm i').isSome := (hφ.1.2 i').mpr hi'
    let i : Fin n := (φ.symm i').get hsome
    have hi : M i j0 = 1 :=
      (hφ.1.eq_one_of_eq_some ((φ.eq_some_iff).mp (Option.some_get hsome).symm)).1
    bikeOfStage hCol hassign j (Nat.lt_of_succ_lt hj) i hi

private theorem bikeOfStage_inj {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hCol : IsColKUniform k M)
    (hassign : ∀ (j : Fin n) (hj : j.val + 1 < n),
      ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ) :
    ∀ (j : ℕ) (hj : j < n) (i₁ i₂ : Fin n)
      (h₁ : M i₁ ⟨j, hj⟩ = 1) (h₂ : M i₂ ⟨j, hj⟩ = 1),
      bikeOfStage hCol hassign j hj i₁ h₁ = bikeOfStage hCol hassign j hj i₂ h₂ → i₁ = i₂ := by
  intro j
  induction j with
  | zero =>
    intro hj i₁ i₂ h₁ h₂ hb
    classical
    let e0 : { x : Fin n // M x ⟨0, hj⟩ = 1 } ≃ Fin k :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hCol.card_filter_eq ⟨0, hj⟩)
    change e0 ⟨i₁, h₁⟩ = e0 ⟨i₂, h₂⟩ at hb
    exact congrArg Subtype.val (e0.injective hb)
  | succ j ih =>
    intro hj i'₁ i'₂ h₁ h₂ hb
    dsimp [bikeOfStage] at hb
    let j0 : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
    let φ := Classical.choose (hassign j0 hj)
    have hφ := Classical.choose_spec (hassign j0 hj)
    have hs₁ : (φ.symm i'₁).isSome := (hφ.1.2 i'₁).mpr h₁
    have hs₂ : (φ.symm i'₂).isSome := (hφ.1.2 i'₂).mpr h₂
    have heq := ih (Nat.lt_of_succ_lt hj) ((φ.symm i'₁).get hs₁) ((φ.symm i'₂).get hs₂)
      ((hφ.1.eq_one_of_eq_some ((φ.eq_some_iff).mp (Option.some_get hs₁).symm)).1)
      ((hφ.1.eq_one_of_eq_some ((φ.eq_some_iff).mp (Option.some_get hs₂).symm)).1) hb
    exact Option.some.inj (by
      calc some i'₁ = φ ((φ.symm i'₁).get hs₁) :=
            ((φ.eq_some_iff).mp (Option.some_get hs₁).symm).symm
        _ = φ ((φ.symm i'₂).get hs₂) := by rw [heq]
        _ = some i'₂ := (φ.eq_some_iff).mp (Option.some_get hs₂).symm)

private theorem isOptimalKMatrix_of_uniform_and_assign {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hK : IsKUniform k M)
    (hassign : ∀ (j : Fin n) (hj : j.val + 1 < n),
      ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ) :
    IsOptimalKMatrix k M := by
  refine ⟨hK.1, hk, fun vw vc hvw hvc ↦ ?_⟩
  let S := schemeOfMatrix M
  have hS : ∀ i j, S i j = true ↔ M i j = 1 := fun i j ↦ by simp [S]
  let exec : SchemeExecution vw vc k S :=
    { arr := unstalledArrival vw vc M
      dep := fun i j ↦ unstalledArrival vw vc M i j.castSucc
      bike := fun i j hij ↦ bikeOfStage hK.isColKUniform hassign j.val j.isLt i ((hS i j).mp hij)
      arr_zero := unstalledArrival_zero vw vc M
      arr_le_dep := fun _ _ ↦ le_rfl
      arr_succ := fun i j ↦ by
        rw [unstalledArrival_succ_eq_add vw vc hK.1 i j]
        cases hs : S i j
        · simp [show M i j ≠ 1 by simpa [S] using hs]
        · simp [show M i j = 1 by simpa [S] using hs]
      bike_inj := fun j i₁ i₂ h₁ h₂ hb ↦
        bikeOfStage_inj hK.isColKUniform hassign j.val j.isLt i₁ i₂
          ((hS i₁ j).mp h₁) ((hS i₂ j).mp h₂) hb
      bike_handover := fun j hj i' h' ↦ by
        let φ := Classical.choose (hassign j hj)
        have hφ := Classical.choose_spec (hassign j hj)
        have h'm : M i' ⟨j.val + 1, hj⟩ = 1 := (hS i' ⟨j.val + 1, hj⟩).mp h'
        have hsome : (φ.symm i').isSome := (hφ.1.2 i').mpr h'm
        let i : Fin n := (φ.symm i').get hsome
        have hi_eq : φ i = some i' := (φ.eq_some_iff).mp (Option.some_get hsome).symm
        have him : M i j = 1 := (hφ.1.eq_one_of_eq_some hi_eq).1
        refine ⟨i, (hS i j).mpr him, ?_, ?_⟩
        · change bikeOfStage hK.isColKUniform hassign j.val j.isLt i him =
            bikeOfStage hK.isColKUniform hassign (j.val + 1) hj i' h'm
          rfl
        · have harr := (unstalledArrival_succ_le_iff hvw hvc M i i' j).mpr (hφ.2.2 i i' hi_eq)
          rwa [show (⟨j.val + 1, hj⟩ : Fin n).castSucc = j.succ by ext; simp] }
  exact ⟨exec, fun i ↦ unstalledArrival_last vw vc hK.isRowKUniform i⟩

private theorem exists_optimalAssignment_of_isOptimalKMatrix {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hopt : IsOptimalKMatrix k M)
    (j : Fin n) (hj : j.val + 1 < n) :
    ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ := by
  have : NeZero n := ⟨by omega⟩
  have hK : IsKUniform k M := hopt.isKUniform
  obtain ⟨exec, hall⟩ := hopt.2.2 1 2 zero_lt_one one_lt_two
  have heq : makespan exec = optimalTime n k 1 2 :=
    (makespan_eq_optimalTime_iff zero_lt_one one_lt_two exec).mpr hall
  have hgap := dep_eq_arr_of_makespan_eq_optimalTime zero_lt_one one_lt_two exec heq
  have harr_eq : ∀ i (p : Fin (n + 1)), exec.arr i p = unstalledArrival 1 2 M i p := by
    intro i ⟨p, hp⟩
    induction p with
    | zero =>
      rw [show (⟨0, hp⟩ : Fin (n + 1)) = 0 from rfl, exec.arr_zero, unstalledArrival_zero]
    | succ p ih =>
      have hp' : p < n := by omega
      let q : Fin n := ⟨p, hp'⟩
      have hcast : q.castSucc = ⟨p, Nat.lt_trans hp' (Nat.lt_succ_self n)⟩ := rfl
      rw [show (⟨p + 1, hp⟩ : Fin (n + 1)) = q.succ from rfl, exec.arr_succ i q, hgap i q]
      change exec.arr i ⟨p, Nat.lt_trans hp' (Nat.lt_succ_self n)⟩ + _ =
        unstalledArrival 1 2 M i q.succ
      rw [ih (Nat.lt_trans hp' (Nat.lt_succ_self n)), unstalledArrival_succ_eq_add 1 2 hopt.1 i q,
        hcast]
      rcases hopt.1 i q with h0 | h1
      · simp [schemeOfMatrix_apply, h0]
      · simp [schemeOfMatrix_apply, h1]
  let A := { i : Fin n // M i j = 1 }
  let B := { i' : Fin n // M i' ⟨j.val + 1, hj⟩ = 1 }
  have hg_ex : ∀ b : B, ∃ a : A,
      exec.bike a.1 j (by simp [schemeOfMatrix_apply, a.2]) =
        exec.bike b.1 ⟨j.val + 1, hj⟩ (by simp [schemeOfMatrix_apply, b.2]) ∧
      partialRowSum M b.1 j ≤ partialRowSum M a.1 j := by
    intro b
    obtain ⟨i, hiS, hbike, htime⟩ :=
      exec.bike_handover j hj b.1 (by simp [schemeOfMatrix_apply, b.2])
    have him : M i j = 1 := by simpa [schemeOfMatrix_apply] using hiS
    have htime' : unstalledArrival 1 2 M i j.succ ≤ unstalledArrival 1 2 M b.1 j.succ := by
      have hcast : (⟨j.val + 1, hj⟩ : Fin n).castSucc = j.succ := by ext; simp
      rw [← harr_eq i j.succ, ← harr_eq b.1 j.succ, ← hcast, ← hgap b.1 ⟨j.val + 1, hj⟩]
      exact htime
    exact ⟨⟨i, him⟩, hbike,
      (unstalledArrival_succ_le_iff zero_lt_one one_lt_two M i b.1 j).mp htime'⟩
  classical
  let g : B → A := fun b ↦ Classical.choose (hg_ex b)
  have hg_spec : ∀ b : B,
      exec.bike (g b).1 j (by simp [schemeOfMatrix_apply, (g b).2]) =
        exec.bike b.1 ⟨j.val + 1, hj⟩ (by simp [schemeOfMatrix_apply, b.2]) ∧
      partialRowSum M b.1 j ≤ partialRowSum M (g b).1 j :=
    fun b ↦ Classical.choose_spec (hg_ex b)
  have hg_inj : Function.Injective g := fun b₁ b₂ hgb ↦ by
    have hbike : exec.bike b₁.1 ⟨j.val + 1, hj⟩ (by simp [schemeOfMatrix_apply, b₁.2]) =
        exec.bike b₂.1 ⟨j.val + 1, hj⟩ (by simp [schemeOfMatrix_apply, b₂.2]) := by
      rw [← (hg_spec b₁).1, ← (hg_spec b₂).1]; congr 1; exact congrArg Subtype.val hgb
    exact Subtype.ext (exec.bike_inj ⟨j.val + 1, hj⟩ b₁.1 b₂.1 _ _ hbike)
  have hcard_eq : Fintype.card B = Fintype.card A := by
    simp only [A, B, Fintype.card_subtype]
    rw [hK.isColKUniform.card_filter_eq ⟨j.val + 1, hj⟩, hK.isColKUniform.card_filter_eq j]
  let e : A ≃ B := (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)).symm
  let φ := pequivOfSubtypeEquiv e
  refine exists_optimalAssignment_of_nonStalling hj (φ := φ) ⟨fun i ↦ ?_, fun i' ↦ ?_⟩
    (fun i i' h ↦ ?_)
  · change (if h : M i j = 1 then some (e ⟨i, h⟩).1 else none).isSome = true ↔ M i j = 1
    split_ifs with hi <;> simp [hi]
  · change (if h' : M i' ⟨j.val + 1, hj⟩ = 1 then some (e.symm ⟨i', h'⟩).1 else none).isSome =
      true ↔ M i' ⟨j.val + 1, hj⟩ = 1
    split_ifs with hi' <;> simp [hi']
  · change (if h : M i j = 1 then some (e ⟨i, h⟩).1 else none) = some i' at h
    split_ifs at h with hi
    have hgb : g (e ⟨i, hi⟩) = ⟨i, hi⟩ :=
      (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, hcard_eq⟩)).apply_symm_apply ⟨i, hi⟩
    have hle := (hg_spec (e ⟨i, hi⟩)).2
    rw [hgb, Option.some.inj h] at hle
    exact hle

/-- For `k ≤ n`, `M` is `k`-optimal iff `M` is `k`-uniform and admits an optimal assignment
mapping at every intermediate staging post. -/
theorem isOptimalKMatrix_iff_exists_optimalAssignment_of_le {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} :
    IsOptimalKMatrix k M ↔
      IsKUniform k M ∧ ∀ (j : Fin n) (hj : j.val + 1 < n),
        ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ :=
  ⟨fun hopt ↦ ⟨hopt.isKUniform, fun j hj ↦ exists_optimalAssignment_of_isOptimalKMatrix hopt j hj⟩,
   fun ⟨hK, hassign⟩ ↦ isOptimalKMatrix_of_uniform_and_assign hk hK hassign⟩

/-- For nonempty `n`, `M` is `k`-optimal iff `M` is `k`-uniform and admits an optimal assignment
mapping at every intermediate staging post. -/
theorem isOptimalKMatrix_iff_exists_optimalAssignment {n k : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℤ} :
    IsOptimalKMatrix k M ↔
      IsKUniform k M ∧ ∀ (j : Fin n) (hj : j.val + 1 < n),
        ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ :=
  ⟨fun hopt ↦ (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mp hopt,
   fun ⟨hK, hassign⟩ ↦ (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hK.k_le).mpr
     ⟨hK, hassign⟩⟩

/-- A binary matrix `M` is optimal iff there exists `k ≤ n` such that `M` is `k`-uniform and
admits an optimal assignment mapping at every intermediate staging post. -/
theorem isOptimalMatrix_iff_exists_optimalAssignment {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} :
    IsOptimalMatrix M ↔
      ∃ k ≤ n, IsKUniform k M ∧ ∀ (j : Fin n) (hj : j.val + 1 < n),
        ∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ := by
  constructor
  · rintro ⟨hbin, k, hk, hKS⟩
    obtain ⟨hK, hassign⟩ := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mp ⟨hbin, hKS⟩
    exact ⟨k, hk, hK, hassign⟩
  · rintro ⟨k, hk, hK, hassign⟩
    exact ((isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mpr
      ⟨hK, hassign⟩).isOptimalMatrix

private theorem card_arr_le_succ_decomp {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc)
    (S : Scheme n) (j : Fin n) (hj : j.val + 1 < n) (i₀ : Fin n) :
    let M := incidenceMatrix S
    let s₀ := partialRowSum M i₀ j
    let F := Finset.univ.filter fun i : Fin n ↦
      unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ
    ((Finset.univ.filter fun i ↦
        unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
          S i ⟨j.val + 1, hj⟩ = true).card =
      (F ∩ partSet11 M j hj).card +
        ((partSet01 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j).card) ∧
    ((Finset.univ.filter fun i ↦
        unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
          S i j = true).card =
      (F ∩ partSet11 M j hj).card +
        ((partSet10 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j).card) := by
  intro M s₀ F
  have hF_iff : ∀ i : Fin n, i ∈ F ↔ s₀ ≤ partialRowSum M i j := fun i ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
      unstalledArrival_succ_le_iff hvw hvc M i i₀ j, s₀]
  constructor
  · have hdisj : Disjoint (F ∩ partSet11 M j hj) (F ∩ partSet01 M j hj) :=
      (disjoint_partSet11_partSet01 M j hj).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hfilt : F ∩ partSet01 M j hj =
        (partSet01 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j := by
      ext i; simp only [Finset.mem_inter, Finset.mem_filter, hF_iff, and_comm]
    rw [← hfilt, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, mem_partSet11, mem_partSet01, F, M]
    cases hs0 : S i j <;> cases hs1 : S i ⟨j.val + 1, hj⟩ <;> simp [hs0, hs1]
  · have hdisj : Disjoint (F ∩ partSet11 M j hj) (F ∩ partSet10 M j hj) :=
      (disjoint_partSet11_partSet10 M j hj).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hfilt : F ∩ partSet10 M j hj =
        (partSet10 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j := by
      ext i; simp only [Finset.mem_inter, Finset.mem_filter, hF_iff, and_comm]
    rw [← hfilt, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter, mem_partSet11, mem_partSet10, F, M]
    cases hs0 : S i j <;> cases hs1 : S i ⟨j.val + 1, hj⟩ <;> simp [hs0, hs1]

private theorem card_arr_le_succ_split {n : ℕ} (vw vc : ℝ) (S : Scheme n) (j : Fin n)
    (hj : j.val + 1 < n) (t : ℝ) :
    let M := incidenceMatrix S
    let C := Finset.univ.filter fun i ↦ unstalledArrival vw vc M i j.succ = t
    (Finset.univ.filter fun i ↦
        unstalledArrival vw vc M i j.succ ≤ t ∧ S i ⟨j.val + 1, hj⟩ = true).card =
      (Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ < t ∧ S i ⟨j.val + 1, hj⟩ = true).card +
        (C.filter fun i ↦ S i ⟨j.val + 1, hj⟩ = true).card := by
  intro M C
  have hdisj : Disjoint
      (Finset.univ.filter fun i ↦
        unstalledArrival vw vc M i j.succ < t ∧ S i ⟨j.val + 1, hj⟩ = true)
      (C.filter fun i ↦ S i ⟨j.val + 1, hj⟩ = true) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, C] at h1 h2; linarith
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, C]
  exact ⟨fun ⟨hle, hS⟩ ↦
      (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨h, hS⟩) (fun h ↦ Or.inr ⟨h, hS⟩),
    fun h ↦ h.elim (fun ⟨h, hS⟩ ↦ ⟨h.le, hS⟩) (fun ⟨h, hS⟩ ↦ ⟨h.le, hS⟩)⟩

/-- For `k ≤ n` and fixed speeds `0 < vw < vc`, `S` is `k`-optimal iff `incidenceMatrix S` is
`k`-uniform and at every intermediate post `j.succ`, every nonempty arriving cohort `C` finds at
least as many available cycles as travellers in `C` scheduled to cycle stage `j + 1`. -/
theorem isOptimalKScheme_iff_kUniform_and_cohortAvailable_of_le {n k : ℕ} (hk : k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {S : Scheme n} :
    IsOptimalKScheme k S ↔
      IsKUniform k (incidenceMatrix S) ∧
        ∀ (j : Fin n) (hj : j.val + 1 < n) (t : ℝ),
          let M := incidenceMatrix S
          let C := Finset.univ.filter fun i ↦ unstalledArrival vw vc M i j.succ = t
          C.Nonempty →
            (C.filter fun i ↦ S i ⟨j.val + 1, hj⟩ = true).card ≤
              (Finset.univ.filter fun i ↦
                unstalledArrival vw vc M i j.succ ≤ t ∧ S i j = true).card -
                (Finset.univ.filter fun i ↦
                  unstalledArrival vw vc M i j.succ < t ∧ S i ⟨j.val + 1, hj⟩ = true).card := by
  let M := incidenceMatrix S
  rw [← isOptimalKMatrix_incidenceMatrix_iff S,
    isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk]
  constructor
  · rintro ⟨hK, hassign⟩
    refine ⟨hK, fun j hj t _ ↦ ?_⟩
    have hdom := (exists_optimalAssignment_iff_forall_card_le hK.isColKUniform hj).mp
      (hassign j hj)
    have hle_t : (Finset.univ.filter fun i ↦
        unstalledArrival vw vc M i j.succ ≤ t ∧ S i ⟨j.val + 1, hj⟩ = true).card ≤
        (Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ ≤ t ∧ S i j = true).card := by
      let F := Finset.univ.filter fun i : Fin n ↦ unstalledArrival vw vc M i j.succ ≤ t
      by_cases hF : F.Nonempty
      · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
          F.exists_max_image (fun i ↦ unstalledArrival vw vc M i j.succ) hF
        have hsub : F = Finset.univ.filter fun i : Fin n ↦
            unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ := by
          ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi ↦ hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
            fun hi ↦ le_trans hi (Finset.mem_filter.mp hi₀_mem).2⟩
        obtain ⟨h01, h10⟩ := card_arr_le_succ_decomp hvw hvc S j hj i₀
        have hsub_t : (Finset.univ.filter fun i ↦
            unstalledArrival vw vc M i j.succ ≤ t ∧ S i ⟨j.val + 1, hj⟩ = true) =
            (Finset.univ.filter fun i ↦
              unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
                S i ⟨j.val + 1, hj⟩ = true) := by
          ext i
          have hmem : i ∈ F ↔ i ∈ Finset.univ.filter fun x : Fin n ↦
              unstalledArrival vw vc M x j.succ ≤ unstalledArrival vw vc M i₀ j.succ := by
            rw [hsub]
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmem.mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hmem.mpr h1, h2⟩⟩
        have hsub_t' : (Finset.univ.filter fun i ↦
            unstalledArrival vw vc M i j.succ ≤ t ∧ S i j = true) =
            (Finset.univ.filter fun i ↦
              unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
                S i j = true) := by
          ext i
          have hmem : i ∈ F ↔ i ∈ Finset.univ.filter fun x : Fin n ↦
              unstalledArrival vw vc M x j.succ ≤ unstalledArrival vw vc M i₀ j.succ := by
            rw [hsub]
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmem.mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hmem.mpr h1, h2⟩⟩
        rw [hsub_t, hsub_t']
        change (Finset.univ.filter fun i ↦
            unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
              S i ⟨j.val + 1, hj⟩ = true).card ≤
          (Finset.univ.filter fun i ↦
            unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
              S i j = true).card
        rw [h01, h10, ← hsub]
        exact Nat.add_le_add_left (hdom (partialRowSum M i₀ j)) _
      · have hemp : (Finset.univ.filter fun i ↦
            unstalledArrival vw vc M i j.succ ≤ t ∧ S i ⟨j.val + 1, hj⟩ = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          exact fun hle ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩⟩ hF
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    rw [card_arr_le_succ_split vw vc S j hj t] at hle_t
    exact Nat.le_sub_of_add_le' hle_t
  · rintro ⟨hK, hcoh⟩
    refine ⟨hK, fun j hj ↦ ?_⟩
    rw [exists_optimalAssignment_iff_forall_card_le hK.isColKUniform hj]
    have hrec : ∀ (m : ℕ) (i₀ : Fin n),
        (Finset.univ.filter fun i : Fin n ↦
          unstalledArrival vw vc M i j.succ < unstalledArrival vw vc M i₀ j.succ).card = m →
        (Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
            S i ⟨j.val + 1, hj⟩ = true).card ≤
        (Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
            S i j = true).card := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i₀ hm
        let t := unstalledArrival vw vc M i₀ j.succ
        let C := Finset.univ.filter fun i ↦ unstalledArrival vw vc M i j.succ = t
        have hcoh_t := hcoh j hj t ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
        let Bset := Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ < t ∧ S i ⟨j.val + 1, hj⟩ = true
        let Aset := Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ ≤ t ∧ S i j = true
        have hBA : Bset.card ≤ Aset.card := by
          by_cases hB : Bset.Nonempty
          · obtain ⟨i₁, hi₁_mem, hi₁_max⟩ :=
              Bset.exists_max_image (fun i ↦ unstalledArrival vw vc M i j.succ) hB
            have hi₁_lt : unstalledArrival vw vc M i₁ j.succ < t :=
              (Finset.mem_filter.mp hi₁_mem).2.1
            have hcard_lt : (Finset.univ.filter fun i : Fin n ↦
                unstalledArrival vw vc M i j.succ <
                  unstalledArrival vw vc M i₁ j.succ).card < m := by
              rw [← hm]
              refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact lt_trans hi hi₁_lt
              · have hlt := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ i₁, hi₁_lt⟩))).2
                exact lt_irrefl _ hlt
            have hPi₁ := ih _ hcard_lt i₁ rfl
            have hB_eq : Bset.card ≤ (Finset.univ.filter fun i ↦
                unstalledArrival vw vc M i j.succ ≤
                  unstalledArrival vw vc M i₁ j.succ ∧ S i ⟨j.val + 1, hj⟩ = true).card :=
              Finset.card_le_card fun i hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bset] at hi ⊢
                exact ⟨hi₁_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), hi.2⟩
            have hA_le : (Finset.univ.filter fun i ↦
                unstalledArrival vw vc M i j.succ ≤
                  unstalledArrival vw vc M i₁ j.succ ∧ S i j = true).card ≤ Aset.card :=
              Finset.card_le_card fun i hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Aset] at hi ⊢
                exact ⟨le_trans hi.1 hi₁_lt.le, hi.2⟩
            exact hB_eq.trans (hPi₁.trans hA_le)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]; exact Nat.zero_le _
        have hsplit := card_arr_le_succ_split vw vc S j hj t
        have hle_sum : (Finset.univ.filter fun i ↦
            unstalledArrival vw vc M i j.succ ≤ t ∧ S i ⟨j.val + 1, hj⟩ = true).card ≤
            Aset.card := by
          rw [hsplit]
          change Bset.card + (C.filter fun i ↦ S i ⟨j.val + 1, hj⟩ = true).card ≤ Aset.card
          have hc : (C.filter fun i ↦ S i ⟨j.val + 1, hj⟩ = true).card ≤
              Aset.card - Bset.card := hcoh_t
          omega
        exact hle_sum
    intro s
    by_cases h01 : ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
        ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).exists_min_image
          (fun i ↦ partialRowSum M i j) h01
      let s₀ : ℤ := partialRowSum M i₀ j
      have hs_le : s ≤ s₀ := (Finset.mem_filter.mp hi₀_mem).2
      have h01_eq : ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j) =
          ((partSet01 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j) := by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun hi ↦ ⟨hi.1, hi₀_min i (Finset.mem_filter.mpr hi)⟩,
          fun hi ↦ ⟨hi.1, le_trans hs_le hi.2⟩⟩
      have h10_sub : ((partSet10 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j) ⊆
          ((partSet10 M j hj).filter fun i ↦ s ≤ partialRowSum M i j) :=
        fun i hi ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, le_trans hs_le (Finset.mem_filter.mp hi).2⟩
      have h_arr := hrec _ i₀ rfl
      obtain ⟨h01', h10'⟩ := card_arr_le_succ_decomp hvw hvc S j hj i₀
      change (Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
            S i ⟨j.val + 1, hj⟩ = true).card =
          (_ ∩ partSet11 M j hj).card +
            ((partSet01 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j).card at h01'
      change (Finset.univ.filter fun i ↦
          unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i₀ j.succ ∧
            S i j = true).card =
          (_ ∩ partSet11 M j hj).card +
            ((partSet10 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j).card at h10'
      rw [h01', h10'] at h_arr
      have hs₀_dom : ((partSet01 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j).card ≤
          ((partSet10 M j hj).filter fun i ↦ s₀ ≤ partialRowSum M i j).card := by omega
      change ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card ≤
        ((partSet10 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card
      rw [h01_eq]; exact hs₀_dom.trans (Finset.card_le_card h10_sub)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h01, Finset.card_empty]; exact Nat.zero_le _

/-- For nonempty `n` and fixed speeds `0 < vw < vc`, `S` is `k`-optimal iff `incidenceMatrix S`
is `k`-uniform and every arriving cohort at every intermediate post finds enough available
cycles. -/
theorem isOptimalKScheme_iff_kUniform_and_cohortAvailable {n k : ℕ} [NeZero n]
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {S : Scheme n} :
    IsOptimalKScheme k S ↔
      IsKUniform k (incidenceMatrix S) ∧
        ∀ (j : Fin n) (hj : j.val + 1 < n) (t : ℝ),
          let M := incidenceMatrix S
          let C := Finset.univ.filter fun i ↦ unstalledArrival vw vc M i j.succ = t
          C.Nonempty →
            (C.filter fun i ↦ S i ⟨j.val + 1, hj⟩ = true).card ≤
              (Finset.univ.filter fun i ↦
                unstalledArrival vw vc M i j.succ ≤ t ∧ S i j = true).card -
                (Finset.univ.filter fun i ↦
                  unstalledArrival vw vc M i j.succ < t ∧ S i ⟨j.val + 1, hj⟩ = true).card :=
  ⟨fun hopt ↦ (isOptimalKScheme_iff_kUniform_and_cohortAvailable_of_le hopt.k_le hvw hvc).mp hopt,
   fun ⟨hK, hcoh⟩ ↦ (isOptimalKScheme_iff_kUniform_and_cohortAvailable_of_le hK.k_le hvw hvc).mpr
     ⟨hK, hcoh⟩⟩

/-! ### Matrix symmetry operations -/

/-- Row permutation of `M` by `π : Equiv.Perm (Fin n)`: `(rowPermMatrix π M) i j = M (π i) j`. -/
def rowPermMatrix {n m : ℕ} (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin m) ℤ) :
    Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ M (π i) j

/-- Row reversal of `M` (reversing column order): `(rowRevMatrix M) i j = M i j.rev`. -/
def rowRevMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ M i j.rev

/-- Column reversal of `M` (reversing row order): `(colRevMatrix M) i j = M i.rev j`. -/
def colRevMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ M i.rev j

/-- Binary dual of `M`: `(dualMatrix M) i j = 1 - M i j`. -/
def dualMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ 1 - M i j

theorem rowPermMatrix_def {n m : ℕ} (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin m) ℤ) :
    rowPermMatrix π M = Matrix.of fun i j ↦ M (π i) j := rfl

theorem rowRevMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    rowRevMatrix M = Matrix.of fun i j ↦ M i j.rev := rfl

theorem colRevMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    colRevMatrix M = Matrix.of fun i j ↦ M i.rev j := rfl

theorem dualMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    dualMatrix M = Matrix.of fun i j ↦ 1 - M i j := rfl

@[simp]
theorem rowPermMatrix_apply {n m : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    rowPermMatrix π M i j = M (π i) j := rfl

@[simp]
theorem rowRevMatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin n) (j : Fin m) : rowRevMatrix M i j = M i j.rev := rfl

@[simp]
theorem colRevMatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin n) (j : Fin m) : colRevMatrix M i j = M i.rev j := rfl

@[simp]
theorem dualMatrix_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin n) (j : Fin m) : dualMatrix M i j = 1 - M i j := rfl

@[simp]
theorem rowPermMatrix_one {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    rowPermMatrix 1 M = M := by ext i j; simp

@[simp]
theorem rowPermMatrix_inv_cancel {n m : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin m) ℤ) : rowPermMatrix π⁻¹ (rowPermMatrix π M) = M := by ext i j; simp

@[simp]
theorem rowPermMatrix_cancel_inv {n m : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin m) ℤ) : rowPermMatrix π (rowPermMatrix π⁻¹ M) = M := by ext i j; simp

@[simp]
theorem rowRevMatrix_rowRevMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    rowRevMatrix (rowRevMatrix M) = M := by ext i j; simp

@[simp]
theorem colRevMatrix_colRevMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    colRevMatrix (colRevMatrix M) = M := by ext i j; simp

@[simp]
theorem dualMatrix_dualMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    dualMatrix (dualMatrix M) = M := by ext i j; simp

theorem rowRevMatrix_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    (rowRevMatrix M)ᵀ = colRevMatrix Mᵀ := by ext i j; rfl

theorem colRevMatrix_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    (colRevMatrix M)ᵀ = rowRevMatrix Mᵀ := by ext i j; rfl

theorem dualMatrix_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    (dualMatrix M)ᵀ = dualMatrix Mᵀ := by ext i j; rfl

theorem rowRevMatrix_colRevMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ) :
    rowRevMatrix (colRevMatrix M) = colRevMatrix (rowRevMatrix M) := by ext i j; rfl

theorem IsBinaryMatrix.rowPermMatrix {n m : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsBinaryMatrix M) :
    IsBinaryMatrix (rowPermMatrix π M) := fun i j ↦ hM (π i) j

theorem IsBinaryMatrix.rowRevMatrix {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) : IsBinaryMatrix (rowRevMatrix M) := fun i j ↦ hM i j.rev

theorem IsBinaryMatrix.colRevMatrix {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) : IsBinaryMatrix (colRevMatrix M) := fun i j ↦ hM i.rev j

theorem IsBinaryMatrix.dualMatrix {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsBinaryMatrix M) : IsBinaryMatrix (dualMatrix M) := fun i j ↦ by
  rcases hM i j with h | h <;> simp [h]

theorem IsRowKUniform.rowPermMatrix {n m k : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsRowKUniform k M) :
    IsRowKUniform k (rowPermMatrix π M) := ⟨hM.1.rowPermMatrix π, fun i ↦ hM.2 (π i)⟩

theorem IsColKUniform.rowPermMatrix {n m k : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin m) ℤ} (hM : IsColKUniform k M) :
    IsColKUniform k (rowPermMatrix π M) := ⟨hM.1.rowPermMatrix π, fun j ↦ by
  simpa [rowPermMatrix] using (Equiv.sum_comp π (fun i ↦ M i j)).trans (hM.2 j)⟩

theorem IsKUniform.rowPermMatrix {n k : ℕ} (π : Equiv.Perm (Fin n))
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsKUniform k M) :
    IsKUniform k (rowPermMatrix π M) :=
  (isKUniform_iff_row_col k _).mpr
    ⟨hM.isRowKUniform.rowPermMatrix π, hM.isColKUniform.rowPermMatrix π⟩

theorem IsRowKUniform.rowRevMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsRowKUniform k M) : IsRowKUniform k (rowRevMatrix M) := ⟨hM.1.rowRevMatrix, fun i ↦ by
  simpa [rowRevMatrix] using (Equiv.sum_comp Fin.revPerm (fun j ↦ M i j)).trans (hM.2 i)⟩

theorem IsColKUniform.rowRevMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsColKUniform k M) : IsColKUniform k (rowRevMatrix M) :=
  ⟨hM.1.rowRevMatrix, fun j ↦ hM.2 j.rev⟩

theorem IsKUniform.rowRevMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) : IsKUniform k (rowRevMatrix M) :=
  (isKUniform_iff_row_col k _).mpr ⟨hM.isRowKUniform.rowRevMatrix, hM.isColKUniform.rowRevMatrix⟩

theorem IsRowKUniform.colRevMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsRowKUniform k M) : IsRowKUniform k (colRevMatrix M) :=
  ⟨hM.1.colRevMatrix, fun i ↦ hM.2 i.rev⟩

theorem IsColKUniform.colRevMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsColKUniform k M) : IsColKUniform k (colRevMatrix M) := ⟨hM.1.colRevMatrix, fun j ↦ by
  simpa [colRevMatrix] using (Equiv.sum_comp Fin.revPerm (fun i ↦ M i j)).trans (hM.2 j)⟩

theorem IsKUniform.colRevMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) : IsKUniform k (colRevMatrix M) :=
  (isKUniform_iff_row_col k _).mpr ⟨hM.isRowKUniform.colRevMatrix, hM.isColKUniform.colRevMatrix⟩

theorem IsRowKUniform.dualMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsRowKUniform k M) : IsRowKUniform (m - k) (dualMatrix M) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨hM.1.dualMatrix, fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn⟩
    have hk : k ≤ m := hM.k_le
    refine ⟨hM.1.dualMatrix, fun i ↦ ?_⟩
    simp only [dualMatrix_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hM.2 i]
    omega

theorem IsColKUniform.dualMatrix {n m k : ℕ} {M : Matrix (Fin n) (Fin m) ℤ}
    (hM : IsColKUniform k M) : IsColKUniform (n - k) (dualMatrix M) := by
  have h := (hM.transpose.dualMatrix).transpose
  rwa [← dualMatrix_transpose] at h

theorem IsKUniform.dualMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) : IsKUniform (n - k) (dualMatrix M) :=
  (isKUniform_iff_row_col _ _).mpr ⟨hM.isRowKUniform.dualMatrix, hM.isColKUniform.dualMatrix⟩

theorem partialRowSum_rowPermMatrix {n m : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    partialRowSum (rowPermMatrix π M) i j = partialRowSum M (π i) j := rfl

theorem partialRowSum_dualMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (i : Fin n) (j : Fin m) :
    partialRowSum (dualMatrix M) i j = ((j.val : ℤ) + 1) - partialRowSum M i j := by
  simp only [partialRowSum_def, dualMatrix_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Fin.card_Iic, nsmul_eq_mul, mul_one]
  omega

theorem partialRowSum_rowRevMatrix_add {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (i : Fin n) (j j' : Fin n) (hsum : j.val + j'.val + 2 = n) :
    partialRowSum (rowRevMatrix M) i j + partialRowSum M i j' = (k : ℤ) := by
  rw [partialRowSum_def, partialRowSum_def]
  have hbij : ∑ l ∈ Finset.Iic j, (rowRevMatrix M) i l = ∑ l ∈ Finset.Ioi j', M i l := by
    refine Finset.sum_bij (fun l _ ↦ l.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
      (fun _ _ ↦ rfl)
    · intro l hl; simp only [Finset.mem_Iic, Fin.le_def] at hl
      simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_rev]; omega
    · intro l hl; simp only [Finset.mem_Ioi, Fin.lt_def] at hl
      exact ⟨l.rev, by simp only [Finset.mem_Iic, Fin.le_def, Fin.val_rev]; omega, Fin.rev_rev l⟩
  have huniv : Finset.Iic j' ∪ Finset.Ioi j' = Finset.univ := by
    ext l; simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
    exact le_or_gt l j'
  have hdisj : Disjoint (Finset.Iic j') (Finset.Ioi j') := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [Finset.mem_Iic, Finset.mem_Ioi] at h1 h2; exact not_lt_of_ge h1 h2
  rw [hbij, add_comm, ← Finset.sum_union hdisj, huniv, hM.2 i]

theorem rowRides_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    rowRides (rowPermMatrix π M) i = rowRides M (π i) := rfl

theorem totalRides_rowPermMatrix {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) : totalRides (rowPermMatrix π M) = totalRides M := by
  simp_rw [totalRides_def, rowRides_rowPermMatrix]
  exact Equiv.sum_comp π (fun i ↦ rowRides M i)

end Papers.arxiv_2104_08905
