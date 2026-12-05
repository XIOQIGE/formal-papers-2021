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

public import Papers.arxiv_2111_03526.LinearAlgebra

/-!
# Partition Contractions, Type-`P` Solutions, and Strictly Balanced Matrices

Formalizes partition contractions, solution type partitions, non-trivial and type-`P` solution
sets, the bijective reduction to proper solutions, strictly balanced integer matrices, and the
3-term arithmetic progression witness `![1, -2, 1]` from Sections 1–2 of
`solutions-systems-draft_06.tex`.

## Main declarations

* `contractedMatrix`, `validPartSet`, `posPartSet`, `solFinpartition`, `nonTrivialSolSet`,
  `typeSolSet`, `contractedSolEquiv`, `ncard_nonTrivialSolSet_inter_eq`,
  `card_filter_nonTrivialSolSet_eq`: partition contractions `A_P`, valid and positive partition
  sets, solution type partitions, non-trivial/type-`P` solution sets, and the bijective reduction
  to proper solutions.
* `IsStrictlyBalanced`, `threeAPMatrix`, `isStrictlyBalanced_threeAPMatrix`,
  `exists_nonTrivialSol_not_mem_posPartSet_zero`: strictly balanced systems, the concrete 3-AP
  witness `[[1, -2, 1]]`, and a sharpness witness for positivity on zero-bearing solutions.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`:
* `\label{defn:nontrivial}`: `contractedMatrix`, `validPartSet`, `solFinpartition`,
  `nonTrivialSolSet`.
* `\label{defn:strictlyBalanced}`: `IsStrictlyBalanced`.
* `\label{defn:typeP-solutions}`: `posPartSet`, `typeSolSet`.
* `\label{lemma:nontrivial_reduced_proper}`: `contractedSolEquiv`,
  `ncard_nonTrivialSolSet_inter_eq`, `card_filter_nonTrivialSolSet_eq`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Matrix
open scoped Matrix Finset

/-! ### 1. Contraction, valid/positive partition sets, and proper-solution equivalence -/

section Contraction

variable {r m : ℕ}

/-- Contracted matrix `A_P` obtained by summing the columns of `A` within each block of `P`. -/
def contractedMatrix (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) : Matrix (Fin r) (Fin P.parts.card) ℤ :=
  Matrix.of fun i k ↦ ∑ j ∈ partByIndex P k, A i j

theorem contractedMatrix_def (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    contractedMatrix A P = Matrix.of fun i k ↦ ∑ j ∈ partByIndex P k, A i j := rfl

@[simp, grind =]
theorem contractedMatrix_apply (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (i : Fin r) (k : Fin P.parts.card) :
    contractedMatrix A P i k = ∑ j ∈ partByIndex P k, A i j := rfl

theorem contractedMatrix_bot (A : Matrix (Fin r) (Fin m) ℤ) :
    (contractedMatrix A ⊥).reindex (Equiv.refl (Fin r))
      (finCongr ((Finpartition.card_bot (Finset.univ : Finset (Fin m))).trans
        (Finset.card_fin m))) = A := by
  ext i j; simp [reindex_apply, contractedMatrix_apply, partByIndex_bot]

theorem intRank_contractedMatrix_bot (A : Matrix (Fin r) (Fin m) ℤ) :
    intRank (contractedMatrix A ⊥) = intRank A := by
  have h := congrArg intRank (contractedMatrix_bot A)
  rwa [intRank_reindex] at h

theorem intRank_contractedMatrix_le (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    intRank (contractedMatrix A P) ≤ intRank A := by
  let M := (contractedMatrix A P).map ((↑) : ℤ → ℚ)
  let N := A.map ((↑) : ℤ → ℚ)
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.range N.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    refine ⟨fun j ↦ y (indexOf P j), ?_⟩
    ext i
    simp only [mulVecLin_apply, mulVec, dotProduct, M, N, map_apply, contractedMatrix_apply]
    push_cast
    rw [← sum_partByIndex P fun j ↦ (A i j : ℚ) * y (indexOf P j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [indexOf_eq_iff.mpr hj]
  exact Submodule.finrank_mono hle

/-- Finset `validPartSet A` (`𝔓(A)`) of partitions preserving `intRank` under contraction. -/
noncomputable def validPartSet (A : Matrix (Fin r) (Fin m) ℤ) :
    Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  @Finset.filter _ (fun P ↦ intRank (contractedMatrix A P) = intRank A)
    (Classical.decPred _) Finset.univ

theorem validPartSet_def (A : Matrix (Fin r) (Fin m) ℤ) :
    validPartSet A =
      @Finset.filter _ (fun P ↦ intRank (contractedMatrix A P) = intRank A)
        (Classical.decPred _) Finset.univ := rfl

theorem mem_validPartSet {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} :
    P ∈ validPartSet A ↔ intRank (contractedMatrix A P) = intRank A := by
  simp [validPartSet_def]

theorem bot_mem_validPartSet (A : Matrix (Fin r) (Fin m) ℤ) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ validPartSet A :=
  mem_validPartSet.mpr (intRank_contractedMatrix_bot A)

/-- Finset `posPartSet A` (`𝔓₀(A)`) of valid partitions whose contraction is positive. -/
noncomputable def posPartSet (A : Matrix (Fin r) (Fin m) ℤ) :
    Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  @Finset.filter _ (fun P ↦ IsPositive (contractedMatrix A P))
    (Classical.decPred _) (validPartSet A)

theorem posPartSet_def (A : Matrix (Fin r) (Fin m) ℤ) :
    posPartSet A =
      @Finset.filter _ (fun P ↦ IsPositive (contractedMatrix A P))
        (Classical.decPred _) (validPartSet A) := rfl

theorem mem_posPartSet {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} :
    P ∈ posPartSet A ↔ P ∈ validPartSet A ∧ IsPositive (contractedMatrix A P) := by
  simp [posPartSet_def]

theorem posPartSet_subset_validPartSet (A : Matrix (Fin r) (Fin m) ℤ) :
    posPartSet A ⊆ validPartSet A := fun _ hP ↦ (mem_posPartSet.mp hP).1

theorem bot_mem_posPartSet {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ posPartSet A := by
  refine mem_posPartSet.mpr ⟨bot_mem_validPartSet A, ?_⟩
  have hpos := hA.reindex (Equiv.refl (Fin r)).symm
    (finCongr ((Finpartition.card_bot (Finset.univ : Finset (Fin m))).trans
      (Finset.card_fin m))).symm
  rwa [← contractedMatrix_bot A, reindex_apply] at hpos

/-- Finite partition `p(x)` of `Fin m` induced by the level sets of `x : Fin m → ℤ`. -/
def solFinpartition (x : Fin m → ℤ) : Finpartition (Finset.univ : Finset (Fin m)) :=
  @Finpartition.ofSetoid (Fin m) _ _ (Setoid.ker x)
    (fun a b ↦ inferInstanceAs (Decidable (x a = x b)))

theorem solFinpartition_def (x : Fin m → ℤ) :
    solFinpartition x = @Finpartition.ofSetoid (Fin m) _ _ (Setoid.ker x)
      (fun a b ↦ inferInstanceAs (Decidable (x a = x b))) := rfl

@[simp, grind =]
theorem mem_part_solFinpartition {x : Fin m → ℤ} {i j : Fin m} :
    j ∈ (solFinpartition x).part i ↔ x i = x j :=
  @Finpartition.mem_part_ofSetoid_iff_rel (Fin m) _ i _ (Setoid.ker x)
    (fun a b ↦ inferInstanceAs (Decidable (x a = x b))) j

theorem mem_part_iff_of_solFinpartition_eq
    {P : Finpartition (Finset.univ : Finset (Fin m))} {x : Fin m → ℤ}
    (hx : solFinpartition x = P) {i j : Fin m} :
    j ∈ P.part i ↔ x i = x j := by
  subst hx; exact mem_part_solFinpartition

theorem solFinpartition_eq_bot_iff_injective {x : Fin m → ℤ} :
    solFinpartition x = ⊥ ↔ Function.Injective x := by
  constructor
  · intro h i j hij
    have hmem : j ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin m))).part i := by
      rw [← h, mem_part_solFinpartition]; exact hij
    simpa [Finpartition.part_bot (Finset.mem_univ i), eq_comm] using hmem
  · intro hinj
    refine Finpartition.ext_of_part fun i _ ↦ ?_
    ext j
    rw [mem_part_solFinpartition, Finpartition.part_bot (Finset.mem_univ i), Finset.mem_singleton]
    exact ⟨fun h ↦ (hinj h).symm, fun h ↦ h ▸ rfl⟩

/-- Non-trivial integer solution set `S₁(A, b)`. -/
def nonTrivialSolSet (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℤ) : Set (Fin m → ℤ) :=
  {x ∈ solSet A b | solFinpartition x ∈ validPartSet A}

theorem nonTrivialSolSet_def (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℤ) :
    nonTrivialSolSet A b = {x ∈ solSet A b | solFinpartition x ∈ validPartSet A} := rfl

@[simp, grind =]
theorem mem_nonTrivialSolSet {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ} {x : Fin m → ℤ} :
    x ∈ nonTrivialSolSet A b ↔ A *ᵥ x = b ∧ solFinpartition x ∈ validPartSet A := Iff.rfl

/-- Type-`P` solution set `S_𝔓(A, b)` restricted to partitions in `Pset`. -/
def typeSolSet (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) :
    Set (Fin m → ℤ) :=
  {x ∈ solSet A b | solFinpartition x ∈ Pset}

theorem typeSolSet_def (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) :
    typeSolSet A Pset b = {x ∈ solSet A b | solFinpartition x ∈ Pset} := rfl

@[simp, grind =]
theorem mem_typeSolSet {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {b : Fin r → ℤ} {x : Fin m → ℤ} :
    x ∈ typeSolSet A Pset b ↔ A *ᵥ x = b ∧ solFinpartition x ∈ Pset := Iff.rfl

theorem typeSolSet_validPartSet (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℤ) :
    typeSolSet A (validPartSet A) b = nonTrivialSolSet A b := rfl

theorem typeSolSet_singleton_bot (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℤ) :
    typeSolSet A {⊥} b = properSolSet A b := by
  ext x; simp [solFinpartition_eq_bot_iff_injective]

private lemma mulVec_eq_contractedMatrix_mulVec (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (y : Fin P.parts.card → ℤ) :
    A *ᵥ (fun j ↦ y (indexOf P j)) = contractedMatrix A P *ᵥ y := by
  ext i
  simp only [mulVec, dotProduct, contractedMatrix_apply]
  rw [← sum_partByIndex P fun j ↦ A i j * y (indexOf P j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [indexOf_eq_iff.mpr hj]

private lemma mulVec_contractedMatrix_of_solFinpartition_eq (A : Matrix (Fin r) (Fin m) ℤ)
    {P : Finpartition (Finset.univ : Finset (Fin m))} {x : Fin m → ℤ}
    (hx : solFinpartition x = P) :
    contractedMatrix A P *ᵥ (fun k ↦ x (partRepsEmb P k)) = A *ᵥ x := by
  have hconst (j : Fin m) : x (partRepsEmb P (indexOf P j)) = x j :=
    (mem_part_iff_of_solFinpartition_eq hx).mp (mem_partByIndex_indexOf P j)
  calc contractedMatrix A P *ᵥ (fun k ↦ x (partRepsEmb P k))
      = A *ᵥ (fun j ↦ x (partRepsEmb P (indexOf P j))) :=
        (mulVec_eq_contractedMatrix_mulVec A P _).symm
    _ = A *ᵥ x := by congr 1; exact funext hconst

/-- Explicit equivalence between type-`P` solutions of `A *ᵥ x = b` in `T^m` and proper solutions
of `(contractedMatrix A P) *ᵥ y = b` in `T^{#P.parts}`. -/
noncomputable def contractedSolEquiv (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (T : Set ℤ) :
    {x : Fin m → ℤ | x ∈ solSet A b ∧ solFinpartition x = P ∧ ∀ j, x j ∈ T} ≃
      {y : Fin P.parts.card → ℤ |
        y ∈ properSolSet (contractedMatrix A P) b ∧ ∀ k, y k ∈ T} where
  toFun x := ⟨fun k ↦ x.1 (partRepsEmb P k), by
    refine ⟨⟨?_, ?_⟩, fun k ↦ x.2.2.2 (partRepsEmb P k)⟩
    · rw [mem_solSet, mulVec_contractedMatrix_of_solFinpartition_eq A x.2.2.1]
      exact mem_solSet.mp x.2.1
    · intro k₁ k₂ heq
      have hmem : partRepsEmb P k₂ ∈ partByIndex P k₁ :=
        (mem_part_iff_of_solFinpartition_eq x.2.2.1).mpr heq
      simpa using (indexOf_eq_iff.mpr hmem).symm⟩
  invFun y := ⟨fun j ↦ y.1 (indexOf P j), by
    refine ⟨?_, ?_, fun j ↦ y.2.2 (indexOf P j)⟩
    · rw [mem_solSet, mulVec_eq_contractedMatrix_mulVec]; exact y.2.1.1
    · refine Finpartition.ext_of_part fun j₁ _ ↦ ?_
      ext j₂
      rw [mem_part_solFinpartition, y.2.1.2.eq_iff, indexOf_eq_indexOf_iff P]⟩
  left_inv x := Subtype.ext (funext fun j ↦
    (mem_part_iff_of_solFinpartition_eq x.2.2.1).mp
      (partByIndex_def P (indexOf P j) ▸ mem_partByIndex_indexOf P j))
  right_inv y := Subtype.ext (funext fun k ↦ by simp)

@[simp, grind =]
theorem contractedSolEquiv_apply (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (T : Set ℤ)
    (x : {x : Fin m → ℤ | x ∈ solSet A b ∧ solFinpartition x = P ∧ ∀ j, x j ∈ T})
    (k : Fin P.parts.card) : (contractedSolEquiv A P b T x).1 k = x.1 (partRepsEmb P k) := rfl

@[simp, grind =]
theorem contractedSolEquiv_symm_apply (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (T : Set ℤ)
    (y : {y : Fin P.parts.card → ℤ |
      y ∈ properSolSet (contractedMatrix A P) b ∧ ∀ k, y k ∈ T}) (j : Fin m) :
    ((contractedSolEquiv A P b T).symm y).1 j = y.1 (indexOf P j) := rfl

theorem mem_posPartSet_of_nonempty_pos_properSolSet {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hP : P ∈ validPartSet A)
    (hy : ∃ y ∈ properSolSet (contractedMatrix A P) 0, ∀ k, 0 < y k) :
    P ∈ posPartSet A := by
  obtain ⟨y, ⟨hy0, hyinj⟩, hypos⟩ := hy
  exact mem_posPartSet.mpr ⟨hP, ⟨⟨y, hy0, hypos⟩, fun k₁ k₂ hne ↦ ⟨y, hy0, hyinj.ne hne⟩⟩⟩

/-- For positive-entry tuples (`∀ j, x j ∈ T` with `∀ z ∈ T, 0 < z`), homogeneous solutions in
`nonTrivialSolSet A 0` agree with those in `typeSolSet A (posPartSet A) 0`. -/
theorem posPartSet_nonTrivialSolSet_hom_eq_of_pos (A : Matrix (Fin r) (Fin m) ℤ)
    {T : Set ℤ} (hT : ∀ z ∈ T, 0 < z) :
    {x ∈ typeSolSet A (posPartSet A) 0 | ∀ j, x j ∈ T} =
      {x ∈ nonTrivialSolSet A 0 | ∀ j, x j ∈ T} := by
  ext x
  refine ⟨fun ⟨⟨hx0, hxP⟩, hxT⟩ ↦ ⟨⟨hx0, (mem_posPartSet.mp hxP).1⟩, hxT⟩, ?_⟩
  rintro ⟨⟨hx0, hxval⟩, hxT⟩
  refine ⟨⟨hx0, mem_posPartSet_of_nonempty_pos_properSolSet hxval ?_⟩, hxT⟩
  have hy := (contractedSolEquiv A (solFinpartition x) 0 T ⟨x, hx0, rfl, hxT⟩).2
  exact ⟨_, hy.1, fun k ↦ hT _ (hy.2 k)⟩

/-- On all-positive integer tuples (`∀ j, 0 < x j`), `typeSolSet A (posPartSet A) 0` coincides with
`nonTrivialSolSet A 0`. -/
theorem posPartSet_nonTrivialSolSet_hom_eq (A : Matrix (Fin r) (Fin m) ℤ) :
    {x ∈ typeSolSet A (posPartSet A) 0 | ∀ j, 0 < x j} =
      {x ∈ nonTrivialSolSet A 0 | ∀ j, 0 < x j} :=
  posPartSet_nonTrivialSolSet_hom_eq_of_pos A (T := {z : ℤ | 0 < z}) fun _ h ↦ h

/-- `Set.ncard` form of the contraction bijection for a single partition `P`. -/
theorem ncard_typeSolSet_singleton_inter_eq (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (T : Set ℤ) :
    {x ∈ typeSolSet A {P} b | ∀ j, x j ∈ T}.ncard =
      {y ∈ properSolSet (contractedMatrix A P) b | ∀ k, y k ∈ T}.ncard := by
  have hL : {x ∈ typeSolSet A {P} b | ∀ j, x j ∈ T} =
      {x : Fin m → ℤ | x ∈ solSet A b ∧ solFinpartition x = P ∧ ∀ j, x j ∈ T} := by
    ext x; simp [and_assoc]
  rw [hL, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (contractedSolEquiv A P b T)

/-- `Set.ncard` form of the contraction bijection for `P ∈ validPartSet A`. -/
theorem ncard_nonTrivialSolSet_inter_eq {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hP : P ∈ validPartSet A)
    (b : Fin r → ℤ) (T : Set ℤ) :
    {x ∈ nonTrivialSolSet A b | solFinpartition x = P ∧ ∀ j, x j ∈ T}.ncard =
      {y ∈ properSolSet (contractedMatrix A P) b | ∀ k, y k ∈ T}.ncard := by
  rw [← ncard_typeSolSet_singleton_inter_eq A P b T]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, mem_nonTrivialSolSet, mem_typeSolSet, Finset.mem_singleton]
  exact ⟨fun ⟨⟨hx0, _⟩, hxP, hxT⟩ ↦ ⟨⟨hx0, hxP⟩, hxT⟩,
    fun ⟨⟨hx0, hxP⟩, hxT⟩ ↦ ⟨⟨hx0, hxP ▸ hP⟩, hxP, hxT⟩⟩

/-- `Finset.card` form of the contraction bijection for a single partition `P`. -/
theorem card_filter_typeSolSet_singleton_eq (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (T : Finset ℤ) :
    @Finset.card (Fin m → ℤ)
        (@Finset.filter _ (fun x ↦ x ∈ typeSolSet A {P} b) (Classical.decPred _)
          (Fintype.piFinset fun _ ↦ T)) =
      @Finset.card (Fin P.parts.card → ℤ)
        (@Finset.filter _ (fun y ↦ y ∈ properSolSet (contractedMatrix A P) b)
          (Classical.decPred _) (Fintype.piFinset fun _ ↦ T)) := by
  let e := contractedSolEquiv A P b (T : Set ℤ)
  refine Finset.card_bij (fun x _ k ↦ x (partRepsEmb P k)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxT, hx0, hxP⟩ := by simpa [Fintype.mem_piFinset] using hx
    have hy := (e ⟨x, hx0, hxP, fun j ↦ hxT j⟩).2
    simpa [Fintype.mem_piFinset] using ⟨hy.2, hy.1⟩
  · intro x₁ hx₁ x₂ hx₂ h
    obtain ⟨hxT1, hx01, hxP1⟩ := by simpa [Fintype.mem_piFinset] using hx₁
    obtain ⟨hxT2, hx02, hxP2⟩ := by simpa [Fintype.mem_piFinset] using hx₂
    have heq := congrArg e.symm (Subtype.ext h :
      e ⟨x₁, hx01, hxP1, fun j ↦ hxT1 j⟩ = e ⟨x₂, hx02, hxP2, fun j ↦ hxT2 j⟩)
    simpa using congrArg Subtype.val heq
  · intro y hy
    obtain ⟨hyT, hyprop⟩ := by simpa [Fintype.mem_piFinset] using hy
    let x := e.symm ⟨y, hyprop, fun k ↦ hyT k⟩
    refine ⟨x.1, by simpa [Fintype.mem_piFinset] using ⟨x.2.2.2, x.2.1, x.2.2.1⟩, ?_⟩
    exact congrArg Subtype.val (e.right_inv ⟨y, hyprop, fun k ↦ hyT k⟩)

/-- `Finset.card` form of the contraction bijection for `P ∈ validPartSet A`. -/
theorem card_filter_nonTrivialSolSet_eq {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hP : P ∈ validPartSet A)
    (b : Fin r → ℤ) (T : Finset ℤ) :
    @Finset.card (Fin m → ℤ)
        (@Finset.filter _ (fun x ↦ x ∈ nonTrivialSolSet A b ∧ solFinpartition x = P)
          (Classical.decPred _) (Fintype.piFinset fun _ ↦ T)) =
      @Finset.card (Fin P.parts.card → ℤ)
        (@Finset.filter _ (fun y ↦ y ∈ properSolSet (contractedMatrix A P) b)
          (Classical.decPred _) (Fintype.piFinset fun _ ↦ T)) := by
  rw [← card_filter_typeSolSet_singleton_eq A P b T]
  congr 1; ext x
  simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_nonTrivialSolSet, mem_typeSolSet,
    Finset.mem_singleton]
  exact ⟨fun ⟨hxT, ⟨hx0, _⟩, hxP⟩ ↦ ⟨hxT, hx0, hxP⟩,
    fun ⟨hxT, hx0, hxP⟩ ↦ ⟨hxT, ⟨hx0, hxP ▸ hP⟩, hxP⟩⟩

theorem nonempty_typeSolSet_singleton_iff_nonempty_properSolSet_contractedMatrix
    (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) :
    (typeSolSet A {P} b).Nonempty ↔ (properSolSet (contractedMatrix A P) b).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (contractedSolEquiv A P b Set.univ ⟨x, by simpa using hx⟩).2.1⟩
  · rintro ⟨y, hy⟩
    let x := ((contractedSolEquiv A P b Set.univ).symm ⟨y, hy, fun _ ↦ trivial⟩).2
    exact ⟨_, mem_typeSolSet.mpr ⟨x.1, Finset.mem_singleton.mpr x.2.1⟩⟩

end Contraction

/-! ### 2. Strictly balanced matrices and concrete witnesses -/

section StrictlyBalancedAndWitnesses

/-- A matrix `A : Matrix (Fin r) (Fin m) ℤ` is *strictly balanced* if `0 < m`, `A` is positive,
`c(A) = m / (m - intRank A)`, `|Q| / (|Q| - r_Q(A)) < c(A)` on proper nonempty `Q`, and
`c(A_P) < c(A)` for all `P ∈ posPartSet A \ {⊥}`. -/
def IsStrictlyBalanced {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) : Prop :=
  0 < m ∧ IsPositive A ∧
    systemDensity A = (m : ℝ) / ((m : ℝ) - (intRank A : ℝ)) ∧
    (∀ Q : Finset (Fin m), Q.Nonempty → Q ≠ Finset.univ →
      (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) < systemDensity A) ∧
    (∀ P ∈ posPartSet A, P ≠ ⊥ → systemDensity (contractedMatrix A P) < systemDensity A)

theorem isStrictlyBalanced_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) :
    IsStrictlyBalanced A =
      (0 < m ∧ IsPositive A ∧
        systemDensity A = (m : ℝ) / ((m : ℝ) - (intRank A : ℝ)) ∧
        (∀ Q : Finset (Fin m), Q.Nonempty → Q ≠ Finset.univ →
          (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) < systemDensity A) ∧
        (∀ P ∈ posPartSet A, P ≠ ⊥ → systemDensity (contractedMatrix A P) < systemDensity A)) :=
  rfl

@[simp, grind =]
theorem isStrictlyBalanced_iff {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} :
    IsStrictlyBalanced A ↔
      0 < m ∧ IsPositive A ∧
        systemDensity A = (m : ℝ) / ((m : ℝ) - (intRank A : ℝ)) ∧
        (∀ Q : Finset (Fin m), Q.Nonempty → Q ≠ Finset.univ →
          (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) < systemDensity A) ∧
        (∀ P ∈ posPartSet A, P ≠ ⊥ → systemDensity (contractedMatrix A P) < systemDensity A) :=
  Iff.rfl

theorem IsStrictlyBalanced.cols_pos {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (h : IsStrictlyBalanced A) : 0 < m := h.1

theorem IsStrictlyBalanced.isPositive {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (h : IsStrictlyBalanced A) : IsPositive A := h.2.1

theorem IsStrictlyBalanced.systemDensity_eq {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (h : IsStrictlyBalanced A) : systemDensity A = (m : ℝ) / ((m : ℝ) - (intRank A : ℝ)) :=
  h.2.2.1

theorem IsStrictlyBalanced.div_lt_systemDensity {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (h : IsStrictlyBalanced A) {Q : Finset (Fin m)} (hQ : Q.Nonempty) (hQu : Q ≠ Finset.univ) :
    (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) < systemDensity A := h.2.2.2.1 Q hQ hQu

theorem IsStrictlyBalanced.contractedMatrix_systemDensity_lt {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} (h : IsStrictlyBalanced A)
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hP : P ∈ posPartSet A) (hne : P ≠ ⊥) :
    systemDensity (contractedMatrix A P) < systemDensity A := h.2.2.2.2 P hP hne

/-- The 3-term arithmetic progression matrix `[[1, -2, 1]]`. -/
def threeAPMatrix : Matrix (Fin 1) (Fin 3) ℤ := Matrix.of fun _ j ↦ ![1, -2, 1] j

theorem threeAPMatrix_def : threeAPMatrix = Matrix.of fun _ j ↦ ![1, -2, 1] j := rfl

private lemma intRank_colSubmatrix_threeAPMatrix {Q : Finset (Fin 3)} (hQ : Q.Nonempty) :
    intRank (colSubmatrix threeAPMatrix Q) = 1 := by
  refine le_antisymm (by simpa using intRank_le_card_rows (colSubmatrix threeAPMatrix Q)) ?_
  obtain ⟨j, hj⟩ := hQ
  refine intRank_pos_of_col_ne_zero (a := 0) (j := ⟨j, hj⟩) ?_
  simp only [colSubmatrix_apply, threeAPMatrix_def, of_apply]
  fin_cases j <;> decide

/-- `threeAPMatrix` has `intRank` equal to `1`. -/
theorem intRank_threeAPMatrix : intRank threeAPMatrix = 1 := by
  rw [← intRank_colSubmatrix_univ]
  exact intRank_colSubmatrix_threeAPMatrix Finset.univ_nonempty

/-- `threeAPMatrix` is positive. -/
theorem isPositive_threeAPMatrix : IsPositive threeAPMatrix := by
  have hsol : threeAPMatrix *ᵥ ![1, 2, 3] = 0 := by
    ext i; fin_cases i; simp [threeAPMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨⟨![1, 2, 3], hsol, fun j ↦ by fin_cases j <;> norm_num⟩,
    fun i j hij ↦ ⟨![1, 2, 3], hsol, by fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- `threeAPMatrix` is abundant. -/
theorem isAbundant_threeAPMatrix : IsAbundant threeAPMatrix := by
  refine ⟨by rw [intRank_threeAPMatrix]; norm_num, fun Q hQ ↦ ?_⟩
  rw [intRank_colSubmatrix_threeAPMatrix (Finset.card_pos.mp (by omega)), intRank_threeAPMatrix]

private lemma compl_nonempty_of_ne_univ {m : ℕ} {Q : Finset (Fin m)} (hQu : Q ≠ Finset.univ) :
    Qᶜ.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hQu <| Finset.eq_univ_iff_forall.mpr fun i ↦
    by_contra fun hi ↦ Finset.notMem_empty i (h ▸ Finset.mem_compl.mpr hi)

/-- `threeAPMatrix` has system density `3 / 2`. -/
theorem systemDensity_threeAPMatrix : systemDensity threeAPMatrix = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [systemDensity_le_iff threeAPMatrix (by norm_num)]
    intro Q hQ
    by_cases hQu : Q = Finset.univ
    · subst hQu
      simp only [Finset.card_univ, Fintype.card_fin, colDropRank_univ, intRank_threeAPMatrix]
      norm_num
    · have hcd : colDropRank threeAPMatrix Q = 0 := by
        rw [colDropRank_def, intRank_colSubmatrix_threeAPMatrix (compl_nonempty_of_ne_univ hQu),
          intRank_threeAPMatrix]
      have hpos : (0 : ℝ) < (#Q : ℝ) := Nat.cast_pos.mpr hQ.card_pos
      rw [hcd, Nat.cast_zero, sub_zero, div_self hpos.ne']; norm_num
  · have hle := div_le_systemDensity threeAPMatrix
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
    rw [Finset.card_univ, Fintype.card_fin, colDropRank_univ, intRank_threeAPMatrix] at hle
    norm_num at hle; exact hle

/-- `threeAPMatrix` is strictly balanced. -/
theorem isStrictlyBalanced_threeAPMatrix : IsStrictlyBalanced threeAPMatrix := by
  refine ⟨by norm_num, isPositive_threeAPMatrix, ?_, ?_, ?_⟩
  · rw [systemDensity_threeAPMatrix, intRank_threeAPMatrix]; norm_num
  · intro Q hQ hQu
    have hcd : colDropRank threeAPMatrix Q = 0 := by
      rw [colDropRank_def, intRank_colSubmatrix_threeAPMatrix (compl_nonempty_of_ne_univ hQu),
        intRank_threeAPMatrix]
    have hpos : (0 : ℝ) < (#Q : ℝ) := Nat.cast_pos.mpr hQ.card_pos
    rw [hcd, Nat.cast_zero, sub_zero, div_self hpos.ne', systemDensity_threeAPMatrix]; norm_num
  · intro P hP hne
    exfalso
    obtain ⟨hval, hpos⟩ := mem_posPartSet.mp hP
    have hrank1 : intRank (contractedMatrix threeAPMatrix P) = 1 :=
      (mem_validPartSet.mp hval).trans intRank_threeAPMatrix
    have hlt3 : #P.parts < 3 := card_parts_lt_of_ne_bot P hne
    have hne0 : 0 < #P.parts :=
      (P.parts_nonempty (Finset.univ_nonempty (α := Fin 3)).ne_empty).card_pos
    have hsum0 : ∑ k : Fin P.parts.card, contractedMatrix threeAPMatrix P 0 k = 0 := by
      simp only [contractedMatrix_apply]
      rw [sum_partByIndex P fun j ↦ threeAPMatrix 0 j]
      simp [threeAPMatrix_def, Fin.sum_univ_three]
    have hcases : P.parts.card = 1 ∨ P.parts.card = 2 := by omega
    rcases hcases with hk | hk
    · have huniv1 : (Finset.univ : Finset (Fin P.parts.card)) = {⟨0, hne0⟩} := by
        ext k; simp [Fin.ext_iff]; omega
      have h0 : contractedMatrix threeAPMatrix P 0 ⟨0, hne0⟩ = 0 := by
        simpa [huniv1] using hsum0
      have hzero : contractedMatrix threeAPMatrix P = 0 := by
        ext i k
        have hi : i = 0 := Subsingleton.elim i 0
        have hk0 : k = ⟨0, hne0⟩ := Fin.ext (by omega)
        subst hi; subst hk0; exact h0
      rw [hzero, intRank_zero] at hrank1; omega
    · let k0 : Fin P.parts.card := ⟨0, hne0⟩
      let k1 : Fin P.parts.card := ⟨1, by omega⟩
      have hk_ne : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      have huniv2 : (Finset.univ : Finset (Fin P.parts.card)) = {k0, k1} := by
        ext k; simp [k0, k1, Fin.ext_iff]; omega
      have h01 : contractedMatrix threeAPMatrix P 0 k0 +
          contractedMatrix threeAPMatrix P 0 k1 = 0 := by
        simpa [huniv2, Finset.sum_pair hk_ne] using hsum0
      have ha0 : contractedMatrix threeAPMatrix P 0 k0 ≠ 0 := by
        intro hz
        have hz1 : contractedMatrix threeAPMatrix P 0 k1 = 0 := by omega
        have hzero : contractedMatrix threeAPMatrix P = 0 := by
          ext i k
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          by_cases h0 : k.1 = 0
          · have hk0 : k = k0 := Fin.ext h0; rw [hk0]; exact hz
          · have hlt2 : k.1 < 2 := lt_of_lt_of_eq k.isLt hk
            have hk1 : k = k1 := Fin.ext (show k.1 = 1 by omega)
            rw [hk1]; exact hz1
        rw [hzero, intRank_zero] at hrank1; omega
      obtain ⟨y, hy0, hyne⟩ := hpos.2 k0 k1 hk_ne
      have hy_eq : contractedMatrix threeAPMatrix P 0 k0 * y k0 +
          contractedMatrix threeAPMatrix P 0 k1 * y k1 = 0 := by
        have h := congrFun hy0 0
        rw [mulVec, dotProduct] at h
        change (∑ k ∈ (Finset.univ : Finset (Fin P.parts.card)),
          contractedMatrix threeAPMatrix P 0 k * y k) = 0 at h
        rwa [huniv2, Finset.sum_pair hk_ne] at h
      have hneg : contractedMatrix threeAPMatrix P 0 k1 =
          -contractedMatrix threeAPMatrix P 0 k0 := eq_neg_of_add_eq_zero_right h01
      rw [hneg] at hy_eq
      have hmul0 : contractedMatrix threeAPMatrix P 0 k0 * (y k0 - y k1) = 0 := by linarith
      exact hyne (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left ha0))

/-- Sharpness witness: for the positive abundant matrix `[[1, -1, 2, -1]]`, the zero-bearing
solution `![1, 1, 0, 0]` lies in `nonTrivialSolSet A 0` while its contracted matrix `[[0, 1]]`
is not positive, showing positivity of entries is needed in `posPartSet_nonTrivialSolSet_hom_eq`. -/
theorem exists_nonTrivialSol_not_mem_posPartSet_zero :
    ∃ (A : Matrix (Fin 1) (Fin 4) ℤ) (x : Fin 4 → ℤ),
      IsPositive A ∧ IsAbundant A ∧ x ∈ nonTrivialSolSet A 0 ∧
        solFinpartition x ∉ posPartSet A := by
  let A : Matrix (Fin 1) (Fin 4) ℤ := Matrix.of fun _ j ↦ ![1, -1, 2, -1] j
  let x : Fin 4 → ℤ := ![1, 1, 0, 0]
  have hsol (v : Fin 4 → ℤ) (hv : v 0 - v 1 + 2 * v 2 - v 3 = 0) : A *ᵥ v = 0 := by
    ext a; fin_cases a
    simp only [A, mulVec, dotProduct, of_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    linarith
  have hA1 : intRank A = 1 := le_antisymm (by simpa using intRank_le_card_rows A)
    (intRank_pos_of_col_ne_zero (a := 0) (j := 0) (by decide))
  have hApos : IsPositive A := by
    refine ⟨⟨![1, 3, 2, 2], hsol _ (by decide), fun j ↦ by fin_cases j <;> norm_num⟩,
      fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    all_goals first
    | exact absurd rfl hij
    | exact ⟨![1, 1, 0, 0], hsol _ (by decide), by decide⟩
    | exact ⟨![0, 2, 1, 0], hsol _ (by decide), by decide⟩
  have hAab : IsAbundant A := by
    refine ⟨by rw [hA1]; norm_num, fun Q hQ ↦ ?_⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < #Q)
    refine le_antisymm ((intRank_le_card_rows (colSubmatrix A Q)).trans (by simp [hA1])) ?_
    rw [hA1]
    refine intRank_pos_of_col_ne_zero (a := 0) (j := ⟨j, hj⟩) ?_
    simp only [colSubmatrix_apply, A, of_apply]
    fin_cases j <;> decide
  set P := solFinpartition x
  have hreps : partReps P = {0, 2} := by
    ext j
    simp only [mem_partReps, Finset.mem_insert, Finset.mem_singleton]
    fin_cases j
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ b _ ↦ Fin.zero_le b⟩
    · exact ⟨fun h ↦ absurd (h 0 (mem_part_solFinpartition.mpr rfl)) (by decide),
        fun h ↦ False.elim ((by decide : ¬ (1 : Fin 4) = 0 ∧ ¬ (1 : Fin 4) = 2) |> fun ⟨h0, h2⟩ ↦
          h.elim h0 h2)⟩
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ b hb ↦ ?_⟩
      rw [mem_part_solFinpartition] at hb
      fin_cases b
      · exact absurd hb (by simp [x])
      · exact absurd hb (by simp [x])
      · decide
      · decide
    · exact ⟨fun h ↦ absurd (h 2 (mem_part_solFinpartition.mpr rfl)) (by decide),
        fun h ↦ False.elim ((by decide : ¬ (3 : Fin 4) = 0 ∧ ¬ (3 : Fin 4) = 2) |> fun ⟨h0, h2⟩ ↦
          h.elim h0 h2)⟩
  have hcard : P.parts.card = 2 := by rw [← card_partReps P, hreps]; decide
  let k0 : Fin P.parts.card := ⟨0, by omega⟩
  let k1 : Fin P.parts.card := ⟨1, by omega⟩
  have hk_ne : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
  have hemb_eq :
      ⇑(partRepsEmb P) = fun k : Fin P.parts.card ↦ if k.1 = 0 then (0 : Fin 4) else 2 :=
    (Finset.orderEmbOfFin_unique (card_partReps P)
      (f := fun k : Fin P.parts.card ↦ if k.1 = 0 then (0 : Fin 4) else 2)
      (fun k ↦ by by_cases hk : k.1 = 0 <;> simp [hk, hreps])
      (fun a b hab ↦ by
        rw [Fin.lt_def] at hab ⊢
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [ha, hb] <;> omega)).symm
  have hpart0 : partByIndex P k0 = {0, 1} := by
    rw [partByIndex_def, hemb_eq]; ext j; fin_cases j <;> simp [k0, P, x]
  have hpart1 : partByIndex P k1 = {2, 3} := by
    rw [partByIndex_def, hemb_eq]; ext j; fin_cases j <;> simp [k1, P, x]
  have hcol0 : contractedMatrix A P 0 k0 = 0 := by simp [contractedMatrix_apply, hpart0, A]
  have hcol1 : contractedMatrix A P 0 k1 = 1 := by simp [contractedMatrix_apply, hpart1, A]
  have hrank : intRank (contractedMatrix A P) = intRank A := by
    refine le_antisymm (intRank_contractedMatrix_le A P) ?_
    rw [hA1]
    exact intRank_pos_of_col_ne_zero (a := 0) (j := k1) (by rw [hcol1]; norm_num)
  refine ⟨A, x, hApos, hAab, ⟨hsol x (by decide), mem_validPartSet.mpr hrank⟩, fun hposP ↦ ?_⟩
  obtain ⟨y, hy0, hypos⟩ := (mem_posPartSet.mp hposP).2.1
  have huniv2 : (Finset.univ : Finset (Fin P.parts.card)) = {k0, k1} := by
    ext k; simp [k0, k1, Fin.ext_iff]; omega
  have hy_eq : contractedMatrix A P 0 k0 * y k0 + contractedMatrix A P 0 k1 * y k1 = 0 := by
    have h := congrFun hy0 0
    rw [mulVec, dotProduct] at h
    change (∑ k ∈ (Finset.univ : Finset (Fin P.parts.card)),
      contractedMatrix A P 0 k * y k) = 0 at h
    rwa [huniv2, Finset.sum_pair hk_ne] at h
  rw [hcol0, hcol1, zero_mul, zero_add, one_mul] at hy_eq
  have := hypos k1; omega

end StrictlyBalancedAndWitnesses

end Papers.arxiv_2111_03526
