module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Order.Partition.Finpartition

/-!
# Linear Systems of Equations: Rank, Positivity, Abundance, and Density

Foundational linear-algebraic definitions and structural lemmas for integer systems `A *ᵥ x = b`
formalizing Sections 1–2 of `solutions-systems-draft_06.tex`:
minimal block representatives of finite partitions, integer matrix rank over `ℚ`, column
submatrices, solution sets and proper solutions, positive and abundant integer matrices,
column-drop rank `r_Q(A)`, and system density `c(A)`.

## Main declarations

* `partReps`, `partRepsEmb`, `partByIndex`, `indexOf`: minimal block representatives, ordered
  block enumeration, and block indexing for finite partitions of `Fin m`.
* `intRank`, `colSubmatrix`: rank of an integer matrix over `ℚ` and column-subset restriction,
  with monotonicity and column-removal characterizations.
* `solSet`, `properSolSet`: integer solution sets `S(A, b)` and injective (proper) solution sets
  `S₀(A, b)`.
* `IsPositive`, `IsPositive.exists_proper_pos_sol`, `IsPositive.intRank_erase_eq`,
  `IsPositive.intRank_le_compl_add_sub_one`: positive integer matrices, existence of proper
  positive kernel solutions, single-column rank invariance, and complementary rank bounds.
* `IsAbundant`, `IsAbundant.three_le_cols`, `IsAbundant.intRank_le_compl_add_sub_two`,
  `IsAbundant.exists_ne_zero_sol_erase`: abundant integer matrices and non-vanishing kernel
  solutions on punctured column sets.
* `colDropRank`, `systemDensity`,
  `IsPositive.tendsto_pow_colDropRank_of_tendsto_systemDensity`: column-drop rank `r_Q(A)` and
  system density `c(A)` with asymptotic threshold propagation.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`:
* `\label{defn:positive_abundant}`: `IsPositive`, `IsAbundant`.
* `\label{defn:proper}`: `properSolSet`.
* `\label{defn:systemdensity}`: `colDropRank`, `systemDensity`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Matrix
open scoped Matrix Finset

/-! ### 1. Finite partition representatives and block indexing on `Fin m` -/

section PartReps

variable {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m)))

/-- Minimal representative elements of the blocks of a finite partition `P` of `Fin m`. -/
def partReps : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ j ∈ P.part i, i ≤ j

theorem partReps_def : partReps P = Finset.univ.filter fun i ↦ ∀ j ∈ P.part i, i ≤ j := rfl

@[simp, grind =]
theorem mem_partReps {P : Finpartition (Finset.univ : Finset (Fin m))} {i : Fin m} :
    i ∈ partReps P ↔ ∀ j ∈ P.part i, i ≤ j := by simp [partReps_def]

theorem card_partReps : #(partReps P) = #P.parts := by
  rw [partReps_def]; convert P.card_filter_forall_mem_part_ge

/-- Order-preserving enumeration of the minimal block representatives of `P`. -/
def partRepsEmb : Fin P.parts.card ↪o Fin m := (partReps P).orderEmbOfFin (card_partReps P)

theorem partRepsEmb_def :
    partRepsEmb P = (partReps P).orderEmbOfFin (card_partReps P) := rfl

theorem partRepsEmb_mem_partReps (k : Fin P.parts.card) : partRepsEmb P k ∈ partReps P :=
  Finset.orderEmbOfFin_mem (partReps P) (card_partReps P) k

theorem partRepsEmb_strictMono : StrictMono (partRepsEmb P) := (partRepsEmb P).strictMono

theorem partRepsEmb_le_of_mem_part {k : Fin P.parts.card} {j : Fin m}
    (hj : j ∈ P.part (partRepsEmb P k)) : partRepsEmb P k ≤ j :=
  (mem_partReps.mp (partRepsEmb_mem_partReps P k)) j hj

/-- The `k`-th block of `P`, ordered by increasing minimal representative. -/
def partByIndex (k : Fin P.parts.card) : Finset (Fin m) := P.part (partRepsEmb P k)

theorem partByIndex_def (k : Fin P.parts.card) : partByIndex P k = P.part (partRepsEmb P k) := rfl

theorem partRepsEmb_mem_partByIndex (k : Fin P.parts.card) :
    partRepsEmb P k ∈ partByIndex P k := P.mem_part (Finset.mem_univ _)

theorem partByIndex_mem_parts (k : Fin P.parts.card) : partByIndex P k ∈ P.parts :=
  P.part_mem.2 (Finset.mem_univ _)

theorem partByIndex_injective : Function.Injective (partByIndex P) := by
  intro k₁ k₂ h
  have h12 : partRepsEmb P k₁ ∈ P.part (partRepsEmb P k₂) := by
    rw [← partByIndex_def P k₂, ← h]; exact partRepsEmb_mem_partByIndex P k₁
  have h21 : partRepsEmb P k₂ ∈ P.part (partRepsEmb P k₁) := by
    rw [← partByIndex_def P k₁, h]; exact partRepsEmb_mem_partByIndex P k₂
  exact (partRepsEmb P).injective
    (le_antisymm (partRepsEmb_le_of_mem_part P h21) (partRepsEmb_le_of_mem_part P h12))

theorem partByIndex_disjoint {k₁ k₂ : Fin P.parts.card} (hne : k₁ ≠ k₂) :
    Disjoint (partByIndex P k₁) (partByIndex P k₂) :=
  P.disjoint (partByIndex_mem_parts P k₁) (partByIndex_mem_parts P k₂)
    ((partByIndex_injective P).ne hne)

private lemma image_partByIndex_eq_parts :
    (Finset.univ : Finset (Fin P.parts.card)).image (partByIndex P) = P.parts := by
  refine Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun k _ ↦ partByIndex_mem_parts P k) ?_
  rw [Finset.card_image_of_injective _ (partByIndex_injective P), Finset.card_fin]

theorem existsUnique_mem_partByIndex (j : Fin m) :
    ∃! k : Fin P.parts.card, j ∈ partByIndex P k := by
  have hmem : P.part j ∈ (Finset.univ : Finset (Fin P.parts.card)).image (partByIndex P) := by
    rw [image_partByIndex_eq_parts P]; exact P.part_mem.2 (Finset.mem_univ j)
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
  have hjk : j ∈ partByIndex P k := by rw [hk]; exact P.mem_part (Finset.mem_univ j)
  refine ⟨k, hjk, fun k' hk' ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (partByIndex_disjoint P hne) hk' hjk⟩

theorem sum_partByIndex {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    (∑ k : Fin P.parts.card, ∑ j ∈ partByIndex P k, f j) = ∑ j : Fin m, f j := by
  rw [← Finset.sum_image (f := fun B ↦ ∑ j ∈ B, f j) fun k₁ _ k₂ _ h ↦
    partByIndex_injective P h, image_partByIndex_eq_parts P]
  have hid : (∑ B ∈ P.parts, ∑ j ∈ B, f j) = ∑ B ∈ P.parts, ∑ j ∈ id B, f j := rfl
  rw [hid, ← Finset.sum_biUnion P.supIndep.pairwiseDisjoint, P.biUnion_parts]

/-- Unique block index `k : Fin P.parts.card` containing `j : Fin m`. -/
noncomputable def indexOf (j : Fin m) : Fin P.parts.card :=
  (existsUnique_mem_partByIndex P j).exists.choose

theorem indexOf_def (j : Fin m) :
    indexOf P j = (existsUnique_mem_partByIndex P j).exists.choose := rfl

theorem mem_partByIndex_indexOf (j : Fin m) : j ∈ partByIndex P (indexOf P j) :=
  (existsUnique_mem_partByIndex P j).exists.choose_spec

@[simp]
theorem indexOf_eq_iff {P : Finpartition (Finset.univ : Finset (Fin m))}
    {j : Fin m} {k : Fin P.parts.card} : indexOf P j = k ↔ j ∈ partByIndex P k :=
  ⟨fun h ↦ h ▸ mem_partByIndex_indexOf P j,
    fun h ↦ (existsUnique_mem_partByIndex P j).unique (mem_partByIndex_indexOf P j) h⟩

@[simp, grind =]
theorem indexOf_partRepsEmb {P : Finpartition (Finset.univ : Finset (Fin m))}
    (k : Fin P.parts.card) : indexOf P (partRepsEmb P k) = k :=
  indexOf_eq_iff.mpr (partRepsEmb_mem_partByIndex P k)

theorem partByIndex_indexOf (j : Fin m) : partByIndex P (indexOf P j) = P.part j :=
  (P.part_eq_of_mem (partByIndex_mem_parts P (indexOf P j)) (mem_partByIndex_indexOf P j)).symm

theorem indexOf_eq_indexOf_iff {j₁ j₂ : Fin m} :
    indexOf P j₁ = indexOf P j₂ ↔ j₂ ∈ P.part j₁ := by
  rw [indexOf_eq_iff, partByIndex_indexOf P, Finpartition.mem_part_comm]

@[simp]
theorem partReps_bot :
    partReps (⊥ : Finpartition (Finset.univ : Finset (Fin m))) = Finset.univ := by
  ext i; simp [Finpartition.part_bot]

theorem partRepsEmb_bot
    (k : Fin (⊥ : Finpartition (Finset.univ : Finset (Fin m))).parts.card) :
    partRepsEmb (⊥ : Finpartition (Finset.univ : Finset (Fin m))) k =
      finCongr ((Finpartition.card_bot (Finset.univ : Finset (Fin m))).trans
        (Finset.card_fin m)) k := by
  have hcard : (⊥ : Finpartition (Finset.univ : Finset (Fin m))).parts.card = m :=
    (Finpartition.card_bot (Finset.univ : Finset (Fin m))).trans (Finset.card_fin m)
  have hcard_r := card_partReps (⊥ : Finpartition (Finset.univ : Finset (Fin m)))
  have hf := Finset.orderEmbOfFin_unique hcard_r
    (fun j ↦ partRepsEmb_mem_partReps (⊥ : Finpartition (Finset.univ : Finset (Fin m))) j)
    (partRepsEmb_strictMono (⊥ : Finpartition (Finset.univ : Finset (Fin m))))
  have hg := Finset.orderEmbOfFin_unique hcard_r
    (f := fun j : Fin (⊥ : Finpartition (Finset.univ : Finset (Fin m))).parts.card ↦
      finCongr hcard j)
    (fun j ↦ by rw [partReps_bot]; exact Finset.mem_univ _)
    (fun a b hab ↦ hab)
  exact congrFun (hf.trans hg.symm) k

theorem partByIndex_bot
    (k : Fin (⊥ : Finpartition (Finset.univ : Finset (Fin m))).parts.card) :
    partByIndex (⊥ : Finpartition (Finset.univ : Finset (Fin m))) k =
      {finCongr ((Finpartition.card_bot (Finset.univ : Finset (Fin m))).trans
        (Finset.card_fin m)) k} := by
  rw [partByIndex_def, partRepsEmb_bot, Finpartition.part_bot (Finset.mem_univ _)]

theorem card_parts_lt_of_ne_bot (hP : P ≠ ⊥) : #P.parts < m := by
  refine lt_of_le_of_ne ((card_partReps P).symm.trans_le
    ((Finset.card_le_univ _).trans_eq (Finset.card_fin m))) fun heq ↦ hP ?_
  have hcard : (⊥ : Finpartition (Finset.univ : Finset (Fin m))).parts.card ≤ #P.parts := by
    rw [Finpartition.card_bot, Finset.card_fin, heq]
  exact (Finpartition.eq_of_le_of_card_parts_le bot_le hcard).symm

end PartReps

/-! ### 2. Integer rank and column submatrices -/

section IntRank

variable {r m : Type*}

/-- Rank of an integer matrix `A`, defined as the rank of `A` cast to `ℚ`. -/
noncomputable def intRank [Fintype m] (A : Matrix r m ℤ) : ℕ :=
  (A.map ((↑) : ℤ → ℚ)).rank

theorem intRank_def [Fintype m] (A : Matrix r m ℤ) :
    intRank A = (A.map ((↑) : ℤ → ℚ)).rank := rfl

@[simp, grind =]
theorem intRank_zero [Fintype m] : intRank (0 : Matrix r m ℤ) = 0 := by
  rw [intRank_def]; convert Matrix.rank_zero (m := r) (n := m) (R := ℚ); ext i j; simp

theorem intRank_submatrix_le {r₀ m₀ : Type*} [Fintype m] [Fintype m₀]
    (A : Matrix r m ℤ) (f : r₀ → r) (g : m₀ → m) :
    intRank (A.submatrix f g) ≤ intRank A := by
  rw [intRank_def, intRank_def, ← submatrix_map]
  exact rank_submatrix_le (A.map ((↑) : ℤ → ℚ)) f g

theorem intRank_reindex {r₀ m₀ : Type*} [Fintype m] [Fintype m₀]
    (e₁ : r ≃ r₀) (e₂ : m ≃ m₀) (A : Matrix r m ℤ) :
    intRank (A.reindex e₁ e₂) = intRank A := rank_reindex e₁ e₂ (A.map ((↑) : ℤ → ℚ))

@[simp]
theorem intRank_submatrix {r₀ m₀ : Type*} [Fintype m] [Fintype m₀]
    (A : Matrix r m ℤ) (e₁ : r₀ ≃ r) (e₂ : m₀ ≃ m) :
    intRank (A.submatrix e₁ e₂) = intRank A := by
  rw [intRank_def, intRank_def, ← submatrix_map]; exact rank_submatrix (A.map ((↑) : ℤ → ℚ)) e₁ e₂

theorem intRank_transpose [Fintype r] [Fintype m] (A : Matrix r m ℤ) :
    intRank Aᵀ = intRank A := by
  rw [intRank_def, intRank_def, transpose_map]; exact rank_transpose (A.map ((↑) : ℤ → ℚ))

theorem intRank_le_card_rows [Fintype r] [Fintype m] (A : Matrix r m ℤ) :
    intRank A ≤ Fintype.card r := rank_le_card_height (A.map ((↑) : ℤ → ℚ))

theorem intRank_le_card_cols [Fintype m] (A : Matrix r m ℤ) :
    intRank A ≤ Fintype.card m := rank_le_card_width (A.map ((↑) : ℤ → ℚ))

theorem intRank_eq_zero_of_isEmpty_cols [Fintype m] [IsEmpty m]
    (A : Matrix r m ℤ) : intRank A = 0 :=
  Nat.eq_zero_of_le_zero ((intRank_le_card_cols A).trans_eq Fintype.card_eq_zero)

theorem intRank_eq_zero_of_isEmpty_rows [IsEmpty r] [Fintype m] (A : Matrix r m ℤ) :
    intRank A = 0 := by
  have : Fintype r := Fintype.ofIsEmpty
  exact Nat.eq_zero_of_le_zero ((intRank_le_card_rows A).trans_eq Fintype.card_eq_zero)

theorem cols_pos_of_intRank_pos {m : ℕ} {A : Matrix r (Fin m) ℤ}
    (h : 0 < intRank A) : 0 < m :=
  Nat.pos_of_ne_zero fun hm ↦ by subst hm; have := intRank_eq_zero_of_isEmpty_cols A; omega

private lemma exists_pos_nat_mul_eq_intCast {s : Type*} [Finite s] (v : s → ℚ) :
    ∃ (d : ℕ) (x : s → ℤ), 0 < d ∧ ∀ j, (x j : ℚ) = (d : ℚ) * v j := by
  have : Fintype s := Fintype.ofFinite s
  let d : ℕ := ∏ j : s, (v j).den
  have hd : 0 < d := Finset.prod_pos fun j _ ↦ Rat.den_pos (v j)
  refine ⟨d, fun j ↦ (v j).num * ↑(d / (v j).den), hd, fun j ↦ ?_⟩
  have hdvd : (v j).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hj_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (v j))
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hj_ne, ← Rat.mul_den_eq_num]; field_simp

/-- An integer matrix with at least one nonzero entry has positive `intRank`. -/
theorem intRank_pos_of_col_ne_zero {m : Type*} [Fintype m]
    {A : Matrix r m ℤ} {a : r} {j : m} (h : A a j ≠ 0) : 0 < intRank A := by
  classical
  by_contra h0
  have hbot : LinearMap.range (A.map ((↑) : ℤ → ℚ)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [← Matrix.rank, ← intRank_def]; omega)
  have hzero : ((A.map ((↑) : ℤ → ℚ)).mulVecLin (Pi.single j 1)) a = 0 := by
    have hmem : (A.map ((↑) : ℤ → ℚ)).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℚ (r → ℚ)) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact congrFun hmem a
  simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.single_apply] at hzero
  exact h (Int.cast_eq_zero.mp hzero)

end IntRank

section ColSubmatrix

variable {r m : Type*}

/-- Restriction of `A : Matrix r m ℤ` to the columns in `Q : Finset m`. -/
def colSubmatrix (A : Matrix r m ℤ) (Q : Finset m) : Matrix r Q ℤ := A.submatrix id Subtype.val

theorem colSubmatrix_def (A : Matrix r m ℤ) (Q : Finset m) :
    colSubmatrix A Q = A.submatrix id Subtype.val := rfl

@[simp, grind =]
theorem colSubmatrix_apply (A : Matrix r m ℤ) (Q : Finset m) (i : r) (j : Q) :
    colSubmatrix A Q i j = A i j.1 := rfl

theorem intRank_colSubmatrix_le [Fintype m] (A : Matrix r m ℤ) (Q : Finset m) :
    intRank (colSubmatrix A Q) ≤ intRank A := intRank_submatrix_le A id Subtype.val

theorem intRank_colSubmatrix_mono (A : Matrix r m ℤ) {Q₁ Q₂ : Finset m}
    (hQ : Q₁ ⊆ Q₂) : intRank (colSubmatrix A Q₁) ≤ intRank (colSubmatrix A Q₂) :=
  intRank_submatrix_le (colSubmatrix A Q₂) id (Set.inclusion hQ)

@[simp]
theorem intRank_colSubmatrix_univ [Fintype m] (A : Matrix r m ℤ) :
    intRank (colSubmatrix A (Finset.univ : Finset m)) = intRank A :=
  intRank_submatrix A (Equiv.refl r)
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem intRank_colSubmatrix_empty (A : Matrix r m ℤ) :
    intRank (colSubmatrix A (∅ : Finset m)) = 0 :=
  intRank_eq_zero_of_isEmpty_cols (colSubmatrix A ∅)

theorem intRank_colSubmatrix_insert_le_add_one [DecidableEq m]
    (A : Matrix r m ℤ) (Q : Finset m) (i : m) :
    intRank (colSubmatrix A (insert i Q)) ≤ intRank (colSubmatrix A Q) + 1 := by
  by_cases hi : i ∈ Q
  · rw [Finset.insert_eq_of_mem hi]; exact Nat.le_succ _
  · let M := (colSubmatrix A (insert i Q)).map ((↑) : ℤ → ℚ)
    let N := (colSubmatrix A Q).map ((↑) : ℤ → ℚ)
    let col_i : r → ℚ := fun a ↦ (A a i : ℚ)
    let e : Option Q ≃ ↥(insert i Q) :=
      { toFun := fun o ↦ match o with
          | none => ⟨i, Finset.mem_insert_self i Q⟩
          | some j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
        invFun := fun j ↦ if hj : j.1 = i then none else
          some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
        left_inv := fun k ↦ by cases k with
          | none => simp
          | some j => have hj : j.1 ≠ i := fun h ↦ hi (h ▸ j.2); simp [hj]
        right_inv := fun j ↦ by by_cases hj : j.1 = i <;> simp [hj, Subtype.ext_iff] }
    have hle : LinearMap.range M.mulVecLin ≤
        LinearMap.range N.mulVecLin ⊔ Submodule.span ℚ {col_i} := by
      rintro _ ⟨x, rfl⟩
      let y : Q → ℚ := fun j ↦ x ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      have hdecomp : M *ᵥ x = N *ᵥ y + x ⟨i, Finset.mem_insert_self i Q⟩ • col_i := by
        ext a
        simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← e.sum_comp (fun j ↦ M a j * x j), Fintype.sum_option]
        simp [M, N, y, e, col_i, add_comm, mul_comm]
      rw [mulVecLin_apply, hdecomp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    have hspan : Module.finrank ℚ (Submodule.span ℚ {col_i}) ≤ 1 := by
      simpa using finrank_span_le_card ({col_i} : Set (r → ℚ))
    exact (Submodule.finrank_mono hle).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hspan _))

private lemma intRank_colSubmatrix_union_le [DecidableEq m]
    (A : Matrix r m ℤ) (Q S : Finset m) :
    intRank (colSubmatrix A (Q ∪ S)) ≤ intRank (colSubmatrix A Q) + #S := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.card_empty, add_zero]
  | @insert a s ha ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem ha]
    exact (intRank_colSubmatrix_insert_le_add_one A (Q ∪ s) a).trans (Nat.add_le_add_right ih 1)

theorem intRank_colSubmatrix_le_add_card_sdiff [DecidableEq m]
    (A : Matrix r m ℤ) {Q₁ Q₂ : Finset m} (hQ : Q₁ ⊆ Q₂) :
    intRank (colSubmatrix A Q₂) ≤ intRank (colSubmatrix A Q₁) + #(Q₂ \ Q₁) := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hQ]
  exact intRank_colSubmatrix_union_le A Q₁ (Q₂ \ Q₁)

theorem exists_sol_colSubmatrix_ne_zero_iff_intRank_erase_eq [DecidableEq m]
    (A : Matrix r m ℤ) {Q : Finset m} {i : m} (hi : i ∈ Q) :
    intRank (colSubmatrix A (Q.erase i)) = intRank (colSubmatrix A Q) ↔
      ∃ x : Q → ℤ, colSubmatrix A Q *ᵥ x = 0 ∧ x ⟨i, hi⟩ ≠ 0 := by
  let B := colSubmatrix A Q
  let B' := colSubmatrix A (Q.erase i)
  let Bℚ := B.map ((↑) : ℤ → ℚ)
  let B'ℚ := B'.map ((↑) : ℤ → ℚ)
  let e : ↥(Q.erase i) → Q := fun j ↦ ⟨j.1, Finset.mem_of_mem_erase j.2⟩
  let eqv : Option ↥(Q.erase i) ≃ Q :=
    { toFun := fun o ↦ match o with
        | none => ⟨i, hi⟩
        | some j => e j
      invFun := fun j ↦ if hj : j.1 = i then none else some ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
      left_inv := fun k ↦ by cases k with
        | none => simp
        | some j => simp [e, (Finset.mem_erase.mp j.2).1]
      right_inv := fun j ↦ by by_cases hj : j.1 = i <;> simp [hj, e, Subtype.ext_iff] }
  let extZero : (↥(Q.erase i) → ℚ) → (Q → ℚ) := fun y j ↦
    if hj : j.1 = i then 0 else y ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
  have hextZero (y : ↥(Q.erase i) → ℚ) : Bℚ *ᵥ extZero y = B'ℚ *ᵥ y := by
    ext a
    simp only [mulVec, dotProduct]
    rw [← eqv.sum_comp fun j ↦ Bℚ a j * extZero y j, Fintype.sum_option]
    have h0 : Bℚ a (eqv none) * extZero y (eqv none) = 0 := by simp [eqv, extZero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [eqv, extZero, (Finset.mem_erase.mp j.2).1, Bℚ, B'ℚ, B, B', e]
  have hle_range : LinearMap.range B'ℚ.mulVecLin ≤ LinearMap.range Bℚ.mulVecLin := by
    rintro _ ⟨y, rfl⟩; exact ⟨extZero y, by rw [mulVecLin_apply, mulVecLin_apply, hextZero]⟩
  constructor
  · intro hrk
    obtain ⟨y, hy⟩ : Bℚ.mulVecLin (Pi.single ⟨i, hi⟩ 1) ∈ LinearMap.range B'ℚ.mulVecLin := by
      rw [Submodule.eq_of_le_of_finrank_eq hle_range hrk]; exact ⟨Pi.single ⟨i, hi⟩ 1, rfl⟩
    let v : Q → ℚ := Pi.single ⟨i, hi⟩ 1 - extZero y
    have hv_ker : Bℚ *ᵥ v = 0 := by
      simp only [v, mulVec_sub]; rw [← mulVecLin_apply, ← hy, mulVecLin_apply, hextZero, sub_self]
    have hvi : v ⟨i, hi⟩ = 1 := by simp [v, extZero]
    obtain ⟨d, x, hd, hx⟩ := exists_pos_nat_mul_eq_intCast v
    refine ⟨x, ?_, fun hxi0 ↦ ?_⟩
    · ext a
      have hq : (Bℚ *ᵥ (fun j ↦ (x j : ℚ))) a = (d : ℚ) * (Bℚ *ᵥ v) a := by
        simp only [mulVec, dotProduct, Bℚ, map_apply, hx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hv_ker, Pi.zero_apply, mul_zero] at hq
      have hq' : ((B *ᵥ x) a : ℚ) = (Bℚ *ᵥ fun j ↦ (x j : ℚ)) a := by
        simp only [mulVec, dotProduct, Bℚ, map_apply, Int.cast_sum, Int.cast_mul]
      exact Int.cast_injective (α := ℚ) (hq'.trans hq)
    · have h0 : (x ⟨i, hi⟩ : ℚ) = 0 := by simp [hxi0]
      rw [hx ⟨i, hi⟩, hvi, mul_one] at h0; exact (Nat.cast_ne_zero.mpr hd.ne') h0
  · rintro ⟨x, hx, hxi⟩
    refine le_antisymm (intRank_colSubmatrix_mono A (Finset.erase_subset i Q)) ?_
    have hge_range : LinearMap.range Bℚ.mulVecLin ≤ LinearMap.range B'ℚ.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      let v : Q → ℚ := fun j ↦ (x j : ℚ)
      have hv_ker : Bℚ *ᵥ v = 0 := by
        ext a
        have hq : ((B *ᵥ x) a : ℚ) = (Bℚ *ᵥ v) a := by
          simp only [mulVec, dotProduct, Bℚ, map_apply, v, Int.cast_sum, Int.cast_mul]
        rw [← hq, hx, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]
      let w' : Q → ℚ := w - (w ⟨i, hi⟩ / v ⟨i, hi⟩) • v
      have hw'i : w' ⟨i, hi⟩ = 0 := by
        simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hxi : v ⟨i, hi⟩ ≠ 0), sub_self]
      let y : ↥(Q.erase i) → ℚ := fun j ↦ w' (e j)
      have hext_eq : extZero y = w' := by
        ext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj; subst hj'; simpa [extZero] using hw'i.symm
        · simp [extZero, y, hj, e]
      refine ⟨y, ?_⟩
      calc B'ℚ.mulVecLin y = Bℚ *ᵥ extZero y := (hextZero y).symm
        _ = Bℚ *ᵥ w' := by rw [hext_eq]
        _ = Bℚ *ᵥ w - (w ⟨i, hi⟩ / v ⟨i, hi⟩) • (Bℚ *ᵥ v) := by simp [w', mulVec_sub, mulVec_smul]
        _ = Bℚ.mulVecLin w := by rw [hv_ker, smul_zero, sub_zero, mulVecLin_apply]
    exact Submodule.finrank_mono hge_range

end ColSubmatrix

/-! ### 3. Solution sets, proper solutions, positive and abundant matrices -/

section SolutionsAndPositivity

variable {r m : Type*}

/-- Integer solution set `S(A, b) = {x : m → ℤ | A *ᵥ x = b}`. -/
def solSet [Fintype m] (A : Matrix r m ℤ) (b : r → ℤ) : Set (m → ℤ) := {x | A *ᵥ x = b}

theorem solSet_def [Fintype m] (A : Matrix r m ℤ) (b : r → ℤ) :
    solSet A b = {x | A *ᵥ x = b} := rfl

@[simp, grind =]
theorem mem_solSet [Fintype m] {A : Matrix r m ℤ} {b : r → ℤ} {x : m → ℤ} :
    x ∈ solSet A b ↔ A *ᵥ x = b := Iff.rfl

/-- Proper (injective) integer solution set `S₀(A, b)`. -/
def properSolSet [Fintype m] (A : Matrix r m ℤ) (b : r → ℤ) : Set (m → ℤ) :=
  {x ∈ solSet A b | Function.Injective x}

theorem properSolSet_def [Fintype m] (A : Matrix r m ℤ) (b : r → ℤ) :
    properSolSet A b = {x ∈ solSet A b | Function.Injective x} := rfl

@[simp, grind =]
theorem mem_properSolSet [Fintype m] {A : Matrix r m ℤ} {b : r → ℤ} {x : m → ℤ} :
    x ∈ properSolSet A b ↔ A *ᵥ x = b ∧ Function.Injective x := Iff.rfl

theorem properSolSet_subset_solSet [Fintype m] (A : Matrix r m ℤ) (b : r → ℤ) :
    properSolSet A b ⊆ solSet A b := fun _ hx ↦ hx.1

/-- An integer matrix `A` is *positive* if `A *ᵥ x = 0` has an all-positive integer solution and
every pair of distinct columns can be separated by some integer kernel vector. -/
def IsPositive [Fintype m] (A : Matrix r m ℤ) : Prop :=
  (∃ x ∈ solSet A 0, ∀ j, 0 < x j) ∧ ∀ i j : m, i ≠ j → ∃ x ∈ solSet A 0, x i ≠ x j

theorem isPositive_def [Fintype m] (A : Matrix r m ℤ) :
    IsPositive A =
      ((∃ x ∈ solSet A 0, ∀ j, 0 < x j) ∧ ∀ i j : m, i ≠ j → ∃ x ∈ solSet A 0, x i ≠ x j) := rfl

@[simp, grind =]
theorem isPositive_iff [Fintype m] {A : Matrix r m ℤ} :
    IsPositive A ↔
      (∃ x : m → ℤ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j) ∧
        ∀ i j : m, i ≠ j → ∃ x : m → ℤ, A *ᵥ x = 0 ∧ x i ≠ x j := Iff.rfl

theorem isPositive_reindex_iff {r₀ m₀ : Type*} [Fintype m] [Fintype m₀]
    (e₁ : r ≃ r₀) (e₂ : m ≃ m₀) (A : Matrix r m ℤ) :
    IsPositive (A.reindex e₁ e₂) ↔ IsPositive A := by
  have hmul (x : m → ℤ) : (A.reindex e₁ e₂) *ᵥ (x ∘ e₂.symm) = (A *ᵥ x) ∘ e₁.symm := by
    ext i; simpa [mulVec, dotProduct] using (e₂.symm.sum_comp fun j ↦ A (e₁.symm i) j * x j)
  have hmul' (y : m₀ → ℤ) : A *ᵥ (y ∘ e₂) = ((A.reindex e₁ e₂) *ᵥ y) ∘ e₁ := by
    ext i
    have hi := congrFun (hmul (y ∘ e₂)) (e₁ i)
    have hcomp : (y ∘ e₂) ∘ e₂.symm = y := funext fun j ↦ by simp
    simpa [hcomp, e₁.symm_apply_apply] using hi.symm
  constructor
  · rintro ⟨⟨y, hy0, hypos⟩, hysep⟩
    refine ⟨⟨y ∘ e₂, by simp only [mem_solSet] at hy0 ⊢; rw [hmul', hy0]; rfl,
      fun j ↦ hypos (e₂ j)⟩, fun i j hij ↦ ?_⟩
    obtain ⟨z, hz0, hzne⟩ := hysep (e₂ i) (e₂ j) (e₂.injective.ne hij)
    exact ⟨z ∘ e₂, by simp only [mem_solSet] at hz0 ⊢; rw [hmul', hz0]; rfl, hzne⟩
  · rintro ⟨⟨x, hx0, hxpos⟩, hxsep⟩
    refine ⟨⟨x ∘ e₂.symm, by simp only [mem_solSet] at hx0 ⊢; rw [hmul, hx0]; rfl,
      fun j ↦ hxpos (e₂.symm j)⟩, fun i j hij ↦ ?_⟩
    obtain ⟨z, hz0, hzne⟩ := hxsep (e₂.symm i) (e₂.symm j) (e₂.symm.injective.ne hij)
    exact ⟨z ∘ e₂.symm, by simp only [mem_solSet] at hz0 ⊢; rw [hmul, hz0]; rfl, hzne⟩

theorem IsPositive.reindex {r₀ m₀ : Type*} [Fintype m] [Fintype m₀] {A : Matrix r m ℤ}
    (hA : IsPositive A) (e₁ : r ≃ r₀) (e₂ : m ≃ m₀) : IsPositive (A.reindex e₁ e₂) :=
  (isPositive_reindex_iff e₁ e₂ A).mpr hA

theorem IsPositive.exists_proper_pos_sol [Fintype m] {A : Matrix r m ℤ} (hA : IsPositive A) :
    ∃ x ∈ properSolSet A 0, ∀ j, 0 < x j := by
  classical
  let badPairs (z : m → ℤ) : Finset (m × m) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ z p.1 = z p.2
  have step : ∀ k : ℕ, ∀ z : m → ℤ,
      A *ᵥ z = 0 → (∀ j, 0 < z j) → (badPairs z).card = k →
      ∃ x ∈ properSolSet A 0, ∀ j, 0 < x j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro z hz0 hzpos hcard
      by_cases hinj : Function.Injective z
      · exact ⟨z, ⟨hz0, hinj⟩, hzpos⟩
      · obtain ⟨i, j, hzij, hij⟩ := Function.not_injective_iff.mp hinj
        have hij_mem : (i, j) ∈ badPairs z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hzij⟩
        obtain ⟨y, hy0, hyij⟩ := hA.2 i j hij
        let S : ℤ := ∑ a : m, ((y a).natAbs : ℤ)
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ Int.natCast_nonneg _
        have hle_S (a : m) : |y a| ≤ S := by
          rw [Int.abs_eq_natAbs]
          exact Finset.single_le_sum (fun b _ ↦ Int.natCast_nonneg _) (Finset.mem_univ a)
        let C : ℤ := 1 + 2 * S
        have hC_pos : 0 < C := by omega
        let z' : m → ℤ := C • z + y
        have hz'0 : A *ᵥ z' = 0 := by rw [mulVec_add, mulVec_smul, hz0, smul_zero, zero_add, hy0]
        have hz'pos (a : m) : 0 < z' a := by
          have hCa : C ≤ C * z a := le_mul_of_one_le_right hC_pos.le (hzpos a)
          have hya : -|y a| ≤ y a := neg_abs_le (y a)
          have hle := hle_S a
          change 0 < C * z a + y a; omega
        have hsub : badPairs z' ⊂ badPairs z := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(i, j), hij_mem, fun hij' ↦ hyij ?_⟩
            have hzij' : C * z i + y i = C * z j + y j := (Finset.mem_filter.mp hij').2.2
            rw [hzij] at hzij'; omega
          · intro ⟨u, v⟩ huv
            rw [Finset.mem_filter] at huv ⊢
            refine ⟨Finset.mem_univ _, huv.2.1, ?_⟩
            by_contra hne
            have hdif : C * (z u - z v) = y v - y u := by
              have hzuv : C * z u + y u = C * z v + y v := huv.2.2; linarith
            have habs_dif : C ≤ |C * (z u - z v)| := by
              rw [abs_mul, abs_of_pos hC_pos]
              exact le_mul_of_one_le_right hC_pos.le (Int.one_le_abs (sub_ne_zero.mpr hne))
            have habs_y : |y v - y u| ≤ 2 * S :=
              (abs_sub (y v) (y u)).trans (by have := hle_S v; have := hle_S u; omega)
            have hcontr : C ≤ 2 * S := habs_dif.trans (hdif ▸ habs_y)
            omega
        exact ih (badPairs z').card (hcard ▸ Finset.card_lt_card hsub) z' hz'0 hz'pos rfl
  obtain ⟨x, hx0, hxpos⟩ := hA.1
  exact step (badPairs x).card x hx0 hxpos rfl

/-- Removing any single column from a positive integer matrix preserves `intRank`. -/
theorem IsPositive.intRank_erase_eq [Fintype m] [DecidableEq m]
    {A : Matrix r m ℤ} (hA : IsPositive A) (i : m) :
    intRank (colSubmatrix A (Finset.univ.erase i)) = intRank A := by
  rw [← intRank_colSubmatrix_univ A,
    exists_sol_colSubmatrix_ne_zero_iff_intRank_erase_eq A (Finset.mem_univ i)]
  obtain ⟨x, hx0, hxpos⟩ := hA.1
  refine ⟨fun j ↦ x j.1, ?_, (hxpos i).ne'⟩
  ext a; simpa [mulVec, dotProduct, Finset.sum_coe_sort] using congrFun hx0 a

/-- Removing any single column as `{j : m // j ≠ i}` from a positive matrix preserves `intRank`. -/
theorem IsPositive.intRank_submatrix_ne_eq [Fintype m] [DecidableEq m]
    {A : Matrix r m ℤ} (hA : IsPositive A) (i : m) :
    intRank (A.submatrix id (Subtype.val : {j : m // j ≠ i} → m)) = intRank A := by
  let e : {j : m // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
     fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heq : A.submatrix id (Subtype.val : {j : m // j ≠ i} → m) =
      (colSubmatrix A (Finset.univ.erase i)).submatrix (Equiv.refl r) e := rfl
  rw [heq, intRank_submatrix]; exact hA.intRank_erase_eq i

/-- Complementary rank bound for positive matrices:
`intRank A ≤ intRank (colSubmatrix A Qᶜ) + (#Q - 1)` for nonempty `Q`. -/
theorem IsPositive.intRank_le_compl_add_sub_one [Fintype m] [DecidableEq m]
    {A : Matrix r m ℤ} (hA : IsPositive A) {Q : Finset m} (hQ : Q.Nonempty) :
    intRank A ≤ intRank (colSubmatrix A Qᶜ) + (#Q - 1) := by
  obtain ⟨i, hi⟩ := hQ
  have hsub : Qᶜ ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hij ↦ (Finset.mem_compl.mp hj) (hij ▸ hi), Finset.mem_univ _⟩
  have hsdiff : (Finset.univ.erase i) \ Qᶜ = Q.erase i := by ext j; simp
  have hle := intRank_colSubmatrix_le_add_card_sdiff A hsub
  rw [hA.intRank_erase_eq i, hsdiff, Finset.card_erase_of_mem hi] at hle
  exact hle

/-- A positive matrix of positive rank has at least `2` columns. -/
theorem IsPositive.two_le_cols_of_intRank_pos {m : ℕ} {A : Matrix r (Fin m) ℤ}
    (hA : IsPositive A) (hrk : 0 < intRank A) : 2 ≤ m := by
  have hm : 0 < m := cols_pos_of_intRank_pos hrk
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  have h0 := hA.intRank_erase_eq (0 : Fin 1)
  have hempty : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  rw [hempty, intRank_colSubmatrix_empty] at h0; omega

end SolutionsAndPositivity

section Abundance

variable {r : Type*} {m : ℕ}

/-- An integer matrix `A : Matrix r (Fin m) ℤ` is *abundant* if `0 < intRank A` and deleting any
two columns leaves `intRank` unchanged. -/
def IsAbundant (A : Matrix r (Fin m) ℤ) : Prop :=
  0 < intRank A ∧ ∀ Q : Finset (Fin m), m - 2 ≤ #Q → intRank (colSubmatrix A Q) = intRank A

theorem isAbundant_def (A : Matrix r (Fin m) ℤ) :
    IsAbundant A =
      (0 < intRank A ∧
        ∀ Q : Finset (Fin m), m - 2 ≤ #Q → intRank (colSubmatrix A Q) = intRank A) := rfl

@[simp, grind =]
theorem isAbundant_iff {A : Matrix r (Fin m) ℤ} :
    IsAbundant A ↔
      0 < intRank A ∧
        ∀ Q : Finset (Fin m), m - 2 ≤ #Q → intRank (colSubmatrix A Q) = intRank A :=
  Iff.rfl

theorem IsAbundant.intRank_pos {A : Matrix r (Fin m) ℤ} (hA : IsAbundant A) :
    0 < intRank A := hA.1

/-- An abundant matrix has at least `3` columns. -/
theorem IsAbundant.three_le_cols {A : Matrix r (Fin m) ℤ} (hA : IsAbundant A) :
    3 ≤ m := by
  by_contra hlt
  have heq := hA.2 ∅ (by omega)
  rw [intRank_colSubmatrix_empty] at heq
  have := hA.intRank_pos; omega

/-- Complementary rank bound for abundant matrices:
`intRank A ≤ intRank (colSubmatrix A Qᶜ) + (#Q - 2)` when `2 ≤ #Q`. -/
theorem IsAbundant.intRank_le_compl_add_sub_two {A : Matrix r (Fin m) ℤ}
    (hA : IsAbundant A) {Q : Finset (Fin m)} (hQ : 2 ≤ #Q) :
    intRank A ≤ intRank (colSubmatrix A Qᶜ) + (#Q - 2) := by
  obtain ⟨S, hSQ, hScard⟩ := Finset.exists_subset_card_eq hQ
  have hsdiff : Sᶜ \ Qᶜ = Q \ S := by ext j; simp [and_comm]
  have hle := intRank_colSubmatrix_le_add_card_sdiff A (Finset.compl_subset_compl.mpr hSQ)
  rw [hA.2 Sᶜ (by rw [Finset.card_compl, Fintype.card_fin, hScard]), hsdiff,
    Finset.card_sdiff_of_subset hSQ, hScard] at hle
  exact hle

/-- Deleting any single column from an abundant matrix leaves a kernel vector with all entries
nonzero. -/
theorem IsAbundant.exists_ne_zero_sol_colSubmatrix_erase {A : Matrix r (Fin m) ℤ}
    (hA : IsAbundant A) (i : Fin m) :
    ∃ y : ↥(Finset.univ.erase i) → ℤ,
      colSubmatrix A (Finset.univ.erase i) *ᵥ y = 0 ∧ ∀ j, y j ≠ 0 := by
  classical
  let Q := Finset.univ.erase i
  let B := colSubmatrix A Q
  have hBQ : intRank B = intRank A :=
    hA.2 Q (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  have hcol_sol (k : Q) : ∃ x : Q → ℤ, B *ᵥ x = 0 ∧ x k ≠ 0 := by
    have heq : intRank (colSubmatrix A (Q.erase k.1)) = intRank B :=
      (hA.2 (Q.erase k.1) (by
        rw [Finset.card_erase_of_mem k.2, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]; omega)).trans hBQ.symm
    exact (exists_sol_colSubmatrix_ne_zero_iff_intRank_erase_eq A k.2).mp heq
  let zerosOf (y : Q → ℤ) : Finset Q := Finset.univ.filter fun j ↦ y j = 0
  have step : ∀ k : ℕ, ∀ y : Q → ℤ,
      B *ᵥ y = 0 → (zerosOf y).card = k → ∃ z : Q → ℤ, B *ᵥ z = 0 ∧ ∀ j, z j ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hy0 hcard
      by_cases hnz : ∀ j, y j ≠ 0
      · exact ⟨y, hy0, hnz⟩
      · push Not at hnz
        obtain ⟨j₀, hj₀⟩ := hnz
        obtain ⟨x, hx0, hxj₀⟩ := hcol_sol j₀
        let C : ℤ := 1 + ∑ a : Q, ((x a).natAbs : ℤ)
        have hC_pos : 0 < C := by
          have : 0 ≤ ∑ a : Q, ((x a).natAbs : ℤ) :=
            Finset.sum_nonneg fun a _ ↦ Int.natCast_nonneg _
          omega
        let y' : Q → ℤ := C • y + x
        have hy'0 : B *ᵥ y' = 0 := by rw [mulVec_add, mulVec_smul, hy0, smul_zero, zero_add, hx0]
        have hsub : zerosOf y' ⊂ zerosOf y := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩, fun hj' ↦ hxj₀ ?_⟩
            have h0 : C * y j₀ + x j₀ = 0 := (Finset.mem_filter.mp hj').2
            rw [hj₀, mul_zero, zero_add] at h0; exact h0
          · intro a ha
            rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hya
            have habs_Cy : C ≤ |C * y a| := by
              rw [abs_mul, abs_of_pos hC_pos]
              exact le_mul_of_one_le_right hC_pos.le (Int.one_le_abs hya)
            have habs_x : |x a| < C := by
              have hle := Finset.single_le_sum (f := fun b : Q ↦ ((x b).natAbs : ℤ))
                (fun b _ ↦ Int.natCast_nonneg _) (Finset.mem_univ a)
              change |x a| < 1 + ∑ b : Q, ((x b).natAbs : ℤ)
              rw [Int.abs_eq_natAbs]; omega
            have h0 : C * y a + x a = 0 := ha.2
            have habs_eq : |C * y a| = |x a| := by rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
            omega
        exact ih (zerosOf y').card (hcard ▸ Finset.card_lt_card hsub) y' hy'0 rfl
  exact step (zerosOf 0).card 0 (mulVec_zero _) rfl

/-- Subtype form of `IsAbundant.exists_ne_zero_sol_colSubmatrix_erase` on `{j : Fin m // j ≠ i}`. -/
theorem IsAbundant.exists_ne_zero_sol_erase {A : Matrix r (Fin m) ℤ}
    (hA : IsAbundant A) (i : Fin m) :
    ∃ y : {j : Fin m // j ≠ i} → ℤ, (A.submatrix id Subtype.val) *ᵥ y = 0 ∧ ∀ j, y j ≠ 0 := by
  obtain ⟨z, hz0, hznz⟩ := hA.exists_ne_zero_sol_colSubmatrix_erase i
  let e : {j : Fin m // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
     fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨z ∘ e, ?_, fun j ↦ hznz (e j)⟩
  ext a
  have ha := congrFun hz0 a
  have hsum : (∑ j : {j : Fin m // j ≠ i}, A a j.1 * z (e j)) =
      ∑ k : ↥(Finset.univ.erase i), A a k.1 * z k := e.sum_comp fun k ↦ A a k.1 * z k
  simpa [mulVec, dotProduct] using hsum.trans ha

end Abundance

/-! ### 4. Column-drop rank and system density -/

section Density

variable {r m : ℕ}

/-- Column-drop rank `r_Q(A) = intRank A - intRank (colSubmatrix A Qᶜ)`. -/
noncomputable def colDropRank (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) : ℕ :=
  intRank A - intRank (colSubmatrix A Qᶜ)

theorem colDropRank_def (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    colDropRank A Q = intRank A - intRank (colSubmatrix A Qᶜ) := rfl

theorem colDropRank_le_intRank (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    colDropRank A Q ≤ intRank A := Nat.sub_le _ _

theorem colDropRank_le_card (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    colDropRank A Q ≤ #Q := by
  have hle := intRank_colSubmatrix_le_add_card_sdiff A (Finset.subset_univ Qᶜ)
  rw [intRank_colSubmatrix_univ, Finset.sdiff_eq_inter_compl, compl_compl,
    Finset.univ_inter] at hle
  rw [colDropRank_def]; omega

@[simp]
theorem colDropRank_empty (A : Matrix (Fin r) (Fin m) ℤ) : colDropRank A ∅ = 0 := by
  rw [colDropRank_def, Finset.compl_empty, intRank_colSubmatrix_univ, Nat.sub_self]

@[simp]
theorem colDropRank_univ (A : Matrix (Fin r) (Fin m) ℤ) :
    colDropRank A Finset.univ = intRank A := by
  rw [colDropRank_def, Finset.compl_univ, intRank_colSubmatrix_empty, Nat.sub_zero]

theorem IsPositive.colDropRank_lt_card {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A)
    {Q : Finset (Fin m)} (hQ : Q.Nonempty) : colDropRank A Q < #Q := by
  have hle := hA.intRank_le_compl_add_sub_one hQ
  have hpos : 0 < #Q := hQ.card_pos
  rw [colDropRank_def]; omega

/-- System density `c(A) = sup_{Q ≠ ∅} |Q| / (|Q| - r_Q(A))`. -/
noncomputable def systemDensity (A : Matrix (Fin r) (Fin m) ℤ) : ℝ :=
  sSup {x : ℝ | ∃ Q : Finset (Fin m),
    Q.Nonempty ∧ x = (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ))}

theorem systemDensity_def (A : Matrix (Fin r) (Fin m) ℤ) :
    systemDensity A = sSup {x : ℝ | ∃ Q : Finset (Fin m),
      Q.Nonempty ∧ x = (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ))} := rfl

private noncomputable def densityFinset (A : Matrix (Fin r) (Fin m) ℤ) : Finset ℝ :=
  (Finset.univ.filter Finset.Nonempty).image fun Q ↦
    (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ))

private lemma coe_densityFinset (A : Matrix (Fin r) (Fin m) ℤ) :
    (densityFinset A : Set ℝ) =
      {x : ℝ | ∃ Q : Finset (Fin m),
        Q.Nonempty ∧ x = (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ))} := by
  ext x; simp [densityFinset, eq_comm]

theorem div_le_systemDensity (A : Matrix (Fin r) (Fin m) ℤ) {Q : Finset (Fin m)}
    (hQ : Q.Nonempty) :
    (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) ≤ systemDensity A := by
  have hmem : (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) ∈ densityFinset A :=
    Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩, rfl⟩
  rw [systemDensity_def, ← coe_densityFinset]
  exact le_csSup (densityFinset A).finite_toSet.bddAbove hmem

theorem systemDensity_le_iff (A : Matrix (Fin r) (Fin m) ℤ) (hm : 0 < m) {c : ℝ} :
    systemDensity A ≤ c ↔
      ∀ Q : Finset (Fin m), Q.Nonempty →
        (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) ≤ c := by
  have hne : (densityFinset A).Nonempty := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ⟨_, Finset.mem_image.mpr
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩, rfl⟩⟩
  rw [systemDensity_def, ← coe_densityFinset,
    (Finset.isGreatest_max' (densityFinset A) hne).csSup_eq, Finset.max'_le_iff]
  simp only [densityFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h Q hQ ↦ h _ ⟨Q, hQ, rfl⟩, fun h x ⟨Q, hQ, hx⟩ ↦ hx ▸ h Q hQ⟩

theorem exists_eq_systemDensity (A : Matrix (Fin r) (Fin m) ℤ) (hm : 0 < m) :
    ∃ Q : Finset (Fin m), Q.Nonempty ∧
      systemDensity A = (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) := by
  have hne : (densityFinset A).Nonempty := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ⟨_, Finset.mem_image.mpr
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩, rfl⟩⟩
  rw [systemDensity_def, ← coe_densityFinset,
    (Finset.isGreatest_max' (densityFinset A) hne).csSup_eq]
  have hmem := Finset.max'_mem (densityFinset A) hne
  simp only [densityFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨Q, hQ, hQeq⟩ := hmem
  exact ⟨Q, hQ, hQeq.symm⟩

/-- For a positive matrix with `0 < m`, `1 ≤ systemDensity A`. -/
theorem one_le_systemDensity {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A) (hm : 0 < m) :
    1 ≤ systemDensity A := by
  let Q : Finset (Fin m) := {⟨0, hm⟩}
  have hQ : Q.Nonempty := Finset.singleton_nonempty _
  have hlt := hA.colDropRank_lt_card hQ
  have h0 : colDropRank A Q = 0 := by have : #Q = 1 := Finset.card_singleton _; omega
  simpa [Q, h0] using div_le_systemDensity A hQ

/-- Threshold propagation: if `n * p n ^ c(A) → ∞` (with `0 ≤ p n ≤ 1` eventually), then
`n ^ (#Q - r_Q(A)) * p n ^ #Q → ∞` for every nonempty `Q`. -/
theorem IsPositive.tendsto_pow_colDropRank_of_tendsto_systemDensity
    {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A) {p : ℕ → ℝ}
    (hp : ∀ᶠ n in Filter.atTop, 0 ≤ p n ∧ p n ≤ 1)
    (htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ systemDensity A)
      Filter.atTop Filter.atTop)
    {Q : Finset (Fin m)} (hQ : Q.Nonempty) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (#Q - colDropRank A Q) * (p n) ^ #Q)
      Filter.atTop Filter.atTop := by
  have hm : 0 < m := by obtain ⟨j, -⟩ := hQ; exact j.pos
  have hc_pos : 0 < systemDensity A := lt_of_lt_of_le zero_lt_one (one_le_systemDensity hA hm)
  have hlt : colDropRank A Q < #Q := hA.colDropRank_lt_card hQ
  let d : ℕ := #Q - colDropRank A Q
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hq_pos : 0 < #Q := hQ.card_pos
  have hdiv : (#Q : ℝ) / (d : ℝ) ≤ systemDensity A := by
    have hsub : (#Q : ℝ) - (colDropRank A Q : ℝ) = (d : ℝ) := by rw [Nat.cast_sub hlt.le]
    simpa [hsub] using div_le_systemDensity A hQ
  have hmul_le : (#Q : ℝ) ≤ systemDensity A * (d : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mp hdiv
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((Filter.tendsto_pow_atTop hd_pos.ne').comp htend)
  filter_upwards [hp] with n ⟨hp0, hp1⟩
  by_cases hpzero : p n = 0
  · simp [hpzero, hd_pos.ne', hq_pos.ne', hc_pos.ne']
  · have hp_pos : 0 < p n := lt_of_le_of_ne hp0 (Ne.symm hpzero)
    have hrpow : (p n) ^ (systemDensity A * (d : ℝ)) ≤ (p n) ^ (#Q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 hmul_le
    rw [Real.rpow_mul hp0, Real.rpow_natCast, Real.rpow_natCast] at hrpow
    calc ((n : ℝ) * (p n) ^ systemDensity A) ^ d
        = (n : ℝ) ^ d * ((p n) ^ systemDensity A) ^ d := mul_pow _ _ _
      _ ≤ (n : ℝ) ^ d * (p n) ^ #Q :=
          mul_le_mul_of_nonneg_left hrpow (pow_nonneg (Nat.cast_nonneg n) d)

end Density

end Papers.arxiv_2111_03526
