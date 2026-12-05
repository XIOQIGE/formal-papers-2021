module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Compositions and decompositions of binary relations",
arXiv:2111.06282 (v1), https://arxiv.org/abs/2111.06282. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2111_06282.IncidenceSemiring

/-!
# Decompositions of Binary Relations and the Three-Step Solution Algorithm

This module formalizes the solvability criteria, solution characterizations, three-step solution
algorithm, worked finite examples, converse duality, and an infinite-index non-vacuity witness for
relational equations `R ○ X = S` and `X ○ R = S` on an arbitrary index type `I` from Ivan Chajda
and Helmut Länger, *Compositions and decompositions of binary relations* (`arXiv:2111.06282v1`).

Using the incidence-matrix calculus `SetRel.incidenceMatrix` from `IncidenceSemiring`, we define
column vectors `Matrix.colVec`, subset column suprema `Matrix.colSup`, row-support sets
`Matrix.oneRowSet` (`A_i`), zero-column loci `Matrix.zeroColSet` (`B_k`), and forbidden-row unions
`Matrix.forbiddenRowUnion` (`C_k`) without finiteness or decidable-equality assumptions on `I`.
We formalize the column-subset characterization, the general solvability and solution criteria, the
explicit three-step algorithm `SetRel.algorithmSolution` (with soundness and completeness), the
exact four-solution finite example on `Fin 3`, converse duality for `X ○ R = S`, and an infinite
family of solutions to an equation on `ℕ`.

## Main declarations

* `Matrix.colVec`, `Matrix.colSup`: column vectors and subset column suprema over `Fin 2`.
* `Matrix.oneRowSet`, `Matrix.zeroColSet`, `Matrix.forbiddenRowUnion`: the row supports `A_i`,
  column zero loci `B_k`, and forbidden row unions `C_k`.
* `SetRel.ofColSubsets`, `SetRel.comp_ofColSubsets_eq_iff`,
  `SetRel.comp_eq_iff_exists_colSubsets`: column-subset parameterization of solutions to
  `R ○ X = S`.
* `SetRel.exists_comp_eq_iff_forall_exists_colSup`, `SetRel.exists_comp_eq_iff_inter_eq_empty`,
  `SetRel.forall_exists_colSup_iff_inter_eq_empty`: three-way solvability equivalence.
* `SetRel.exists_comp_eq_iff_sdiff_nonempty`, `SetRel.comp_eq_iff_forbidden_and_witness`: general
  solvability criterion `A_i \ C_k ≠ ∅` and solution characterization.
* `SetRel.algorithmSolution`, `SetRel.incidenceMatrix_algorithmSolution_eq_zero`,
  `SetRel.incidenceMatrix_algorithmSolution_witness`, `SetRel.comp_algorithmSolution_eq`,
  `SetRel.exists_algorithmSolution_eq_of_comp_eq`: the three-step solution algorithm, its step
  invariants, soundness, and completeness.
* `SetRel.decompExampleR`, `SetRel.decompExampleS`, `SetRel.decompExample_sol_set_eq`,
  `SetRel.decompExample_sol_ncard`: worked finite example on `Fin 3` with exactly four solutions.
* `SetRel.comp_right_eq_iff_inv_comp_eq`, `SetRel.exists_comp_right_eq_iff_inv`: converse duality
  for `X ○ R = S`.
* `SetRel.natSuccRel`, `SetRel.natTargetRel`, `SetRel.exists_natSuccRel_comp_eq_natTargetRel`,
  `SetRel.infinite_natSuccRel_sol_set`: infinite-index witness on `ℕ` with infinitely many
  solutions.

## Source correspondence

* Column vectors and subset suprema (`main.tex`, lines 391–396): `Matrix.colVec`,
  `Matrix.colSup`, `Matrix.colSup_empty`.
* Row supports, zero loci, and forbidden unions (`main.tex`, lines 401, 484–490):
  `Matrix.oneRowSet`, `Matrix.zeroColSet`, `Matrix.forbiddenRowUnion`.
* Column-subset characterization (Theorem 11, `main.tex`, lines 400–444):
  `SetRel.ofColSubsets`, `SetRel.comp_ofColSubsets_eq_iff`,
  `SetRel.comp_eq_iff_exists_colSubsets`, `SetRel.exists_comp_eq_iff_forall_exists_colSup`,
  `SetRel.exists_comp_eq_iff_inter_eq_empty`, `SetRel.forall_exists_colSup_iff_inter_eq_empty`.
* General solvability and solution characterization (Theorem 14, `main.tex`, lines 483–522):
  `SetRel.exists_comp_eq_iff_sdiff_nonempty`, `SetRel.comp_eq_iff_forbidden_and_witness`.
* Three-step solution algorithm (`main.tex`, lines 524–532): `SetRel.algorithmSolution`,
  `SetRel.incidenceMatrix_algorithmSolution_eq_zero`,
  `SetRel.incidenceMatrix_algorithmSolution_witness`, `SetRel.comp_algorithmSolution_eq`,
  `SetRel.exists_algorithmSolution_eq_of_comp_eq`.
* Worked examples & non-necessity of functional left factor (Examples 4 & 15,
  `main.tex`, lines 164–216, 286, 535–566):
  `SetRel.decompExampleR`, `SetRel.decompExampleS`, `SetRel.decompExampleSol1`–`Sol4`,
  `SetRel.decompExampleR_oneRowSet_*`, `SetRel.decompExampleS_zeroColSet_*`,
  `SetRel.decompExample_forbiddenRowUnion_*`, `SetRel.decompExample_sol_set_eq`,
  `SetRel.decompExample_sol_ncard`, `SetRel.exists_decompExample_comp_eq`,
  `SetRel.not_exists_kroneckerDelta_decompExampleR`.
* Final remark on converse duality (`main.tex`, lines 570–572):
  `SetRel.comp_right_eq_iff_inv_comp_eq`, `SetRel.exists_comp_right_eq_iff_inv`.
-/

public section

open scoped SetRel

namespace Papers.arxiv_2111_06282

namespace Matrix

private lemma fin2_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin2_ne_one_iff_eq_zero {x : Fin 2} : x ≠ 1 ↔ x = 0 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_ne_zero_iff_eq_one {x : Fin 2} : x ≠ 0 ↔ x = 1 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_eq_iff {a b : Fin 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_eq_iff_zero {a b : Fin 2} : a = b ↔ (a = 0 ↔ b = 0) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_le_one (x : Fin 2) : x ≤ 1 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_iSup_eq_one_iff {I : Type*} {f : I → Fin 2} :
    (⨆ k : I, f k) = 1 ↔ ∃ k : I, f k = 1 := by
  constructor
  · intro h
    by_contra! hne
    have hle : (⨆ k : I, f k) ≤ 0 := iSup_le fun k ↦ (fin2_ne_one_iff_eq_zero.mp (hne k)).le
    rw [h] at hle
    exact absurd hle (by decide)
  · rintro ⟨k, hk⟩
    exact le_antisymm (fin2_le_one _) (hk ▸ le_iSup f k)

private lemma fin2_prop_iSup_eq_one_iff {p : Prop} {x : Fin 2} :
    (⨆ _ : p, x) = 1 ↔ p ∧ x = 1 := by
  constructor
  · intro h
    by_cases hp : p
    · refine ⟨hp, ?_⟩
      have hle : x ≤ ⨆ _ : p, x := le_iSup (fun _ : p ↦ x) hp
      have hge : (⨆ _ : p, x) ≤ x := iSup_le fun _ ↦ le_rfl
      exact le_antisymm (h ▸ hle) (h ▸ hge)
    · have hle : (⨆ _ : p, x) ≤ 0 := iSup_le fun hpf ↦ absurd hpf hp
      rw [h] at hle
      exact absurd hle (by decide)
  · rintro ⟨hp, hx⟩
    exact le_antisymm (fin2_le_one _) (hx ▸ le_iSup (fun _ : p ↦ x) hp)

/-- The `k`-th column vector `fun i ↦ A i k` of a `{0, 1}`-matrix `A`. -/
def colVec {I : Type*} (A : Matrix I I (Fin 2)) (k : I) : I → Fin 2 :=
  fun i ↦ A i k

/-- Definitional unfolding of `Matrix.colVec`. -/
theorem colVec_def {I : Type*} (A : Matrix I I (Fin 2)) (k : I) :
    colVec A k = fun i ↦ A i k := by
  rfl

/-- Entry `i` of `Matrix.colVec A k` is `A i k`. -/
@[simp, grind =]
theorem colVec_apply {I : Type*} (A : Matrix I I (Fin 2)) (k i : I) :
    colVec A k i = A i k := by
  rfl

/-- The entrywise supremum `fun i ↦ ⨆ k ∈ J, A i k` of the columns of `A` indexed by `J : Set I`,
with convention `0` when `J = ∅`. -/
noncomputable def colSup {I : Type*} (A : Matrix I I (Fin 2)) (J : Set I) : I → Fin 2 :=
  fun i ↦ ⨆ k ∈ J, A i k

/-- Definitional unfolding of `Matrix.colSup`. -/
theorem colSup_def {I : Type*} (A : Matrix I I (Fin 2)) (J : Set I) :
    colSup A J = fun i ↦ ⨆ k ∈ J, A i k := by
  rfl

/-- Entry `i` of `Matrix.colSup A J` is `⨆ k ∈ J, A i k`. -/
@[simp, grind =]
theorem colSup_apply {I : Type*} (A : Matrix I I (Fin 2)) (J : Set I) (i : I) :
    colSup A J i = ⨆ k ∈ J, A i k := by
  rfl

/-- Empty-index convention for `Matrix.colSup`: the supremum over `∅` is the zero vector. -/
@[simp]
theorem colSup_empty {I : Type*} (A : Matrix I I (Fin 2)) :
    colSup A ∅ = 0 := by
  funext i
  rw [colSup_apply, Pi.zero_apply, ← fin2_ne_one_iff_eq_zero, Ne, fin2_iSup_eq_one_iff]
  rintro ⟨k, hk⟩
  rw [fin2_prop_iSup_eq_one_iff] at hk
  exact hk.1

/-- Entry `i` of `Matrix.colSup A J` equals `1` if and only if some `k ∈ J` has `A i k = 1`. -/
@[grind =]
theorem colSup_apply_eq_one_iff {I : Type*} (A : Matrix I I (Fin 2)) (J : Set I) (i : I) :
    colSup A J i = 1 ↔ ∃ k ∈ J, A i k = 1 := by
  rw [colSup_apply, fin2_iSup_eq_one_iff]
  exact exists_congr fun k ↦ fin2_prop_iSup_eq_one_iff

/-- Entry `i` of `Matrix.colSup A J` equals `0` if and only if every `k ∈ J` has `A i k = 0`. -/
@[grind =]
theorem colSup_apply_eq_zero_iff {I : Type*} (A : Matrix I I (Fin 2)) (J : Set I) (i : I) :
    colSup A J i = 0 ↔ ∀ k ∈ J, A i k = 0 := by
  rw [← fin2_ne_one_iff_eq_zero, Ne, colSup_apply_eq_one_iff]
  push Not
  exact forall₂_congr fun _ _ ↦ fin2_ne_one_iff_eq_zero

/-- The `1`-support `{j : I | A i j = 1}` of row `i` of a `{0, 1}`-matrix `A`. -/
def oneRowSet {I : Type*} (A : Matrix I I (Fin 2)) (i : I) : Set I :=
  {j : I | A i j = 1}

/-- Definitional unfolding of `Matrix.oneRowSet`. -/
theorem oneRowSet_def {I : Type*} (A : Matrix I I (Fin 2)) (i : I) :
    oneRowSet A i = {j : I | A i j = 1} := by
  rfl

/-- Membership characterization for `Matrix.oneRowSet`. -/
@[simp, grind =]
theorem mem_oneRowSet {I : Type*} {A : Matrix I I (Fin 2)} {i j : I} :
    j ∈ oneRowSet A i ↔ A i j = 1 := by
  rfl

/-- The `0`-locus `{i : I | B i k = 0}` of column `k` of a `{0, 1}`-matrix `B`. -/
def zeroColSet {I : Type*} (B : Matrix I I (Fin 2)) (k : I) : Set I :=
  {i : I | B i k = 0}

/-- Definitional unfolding of `Matrix.zeroColSet`. -/
theorem zeroColSet_def {I : Type*} (B : Matrix I I (Fin 2)) (k : I) :
    zeroColSet B k = {i : I | B i k = 0} := by
  rfl

/-- Membership characterization for `Matrix.zeroColSet`. -/
@[simp, grind =]
theorem mem_zeroColSet {I : Type*} {B : Matrix I I (Fin 2)} {k i : I} :
    i ∈ zeroColSet B k ↔ B i k = 0 := by
  rfl

/-- The union `⋃ l ∈ zeroColSet B k, oneRowSet A l` of row `1`-supports of `A` across indices `l`
where column `k` of `B` vanishes. -/
def forbiddenRowUnion {I : Type*} (A B : Matrix I I (Fin 2)) (k : I) : Set I :=
  ⋃ l ∈ zeroColSet B k, oneRowSet A l

/-- Definitional unfolding of `Matrix.forbiddenRowUnion`. -/
theorem forbiddenRowUnion_def {I : Type*} (A B : Matrix I I (Fin 2)) (k : I) :
    forbiddenRowUnion A B k = ⋃ l ∈ zeroColSet B k, oneRowSet A l := by
  rfl

/-- Membership characterization for `Matrix.forbiddenRowUnion`. -/
@[simp, grind =]
theorem mem_forbiddenRowUnion {I : Type*} {A B : Matrix I I (Fin 2)} {k j : I} :
    j ∈ forbiddenRowUnion A B k ↔ ∃ l : I, B l k = 0 ∧ A l j = 1 := by
  rw [forbiddenRowUnion_def, Set.mem_iUnion₂]
  simp only [exists_prop, mem_zeroColSet, mem_oneRowSet]

end Matrix

namespace SetRel

private lemma fin2_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin2_ne_one_iff_eq_zero {x : Fin 2} : x ≠ 1 ↔ x = 0 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_ne_zero_iff_eq_one {x : Fin 2} : x ≠ 0 ↔ x = 1 := by
  rcases fin2_eq_zero_or_eq_one x with rfl | rfl <;> decide

private lemma fin2_eq_iff {a b : Fin 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma fin2_eq_iff_zero {a b : Fin 2} : a = b ↔ (a = 0 ↔ b = 0) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

/-- The binary relation `{(i, j) | i ∈ X_col j}` assembled from a column-subset family
`X_col : I → Set I`. -/
def ofColSubsets {I : Type*} (X_col : I → Set I) : SetRel I I :=
  {p : I × I | p.1 ∈ X_col p.2}

/-- Definitional unfolding of `SetRel.ofColSubsets`. -/
theorem ofColSubsets_def {I : Type*} (X_col : I → Set I) :
    ofColSubsets X_col = {p : I × I | p.1 ∈ X_col p.2} := by
  rfl

/-- Membership characterization for `SetRel.ofColSubsets`. -/
@[simp, grind =]
theorem mem_ofColSubsets {I : Type*} {X_col : I → Set I} {i j : I} :
    (i, j) ∈ ofColSubsets X_col ↔ i ∈ X_col j := by
  rfl

/-- A relation assembled from column subsets `X_col` satisfies `R ○ ofColSubsets X_col = S` if and
only if for every `k : I`, the supremum of columns of `incidenceMatrix R` over `X_col k` equals the
`k`-th column vector of `incidenceMatrix S`. -/
theorem comp_ofColSubsets_eq_iff {I : Type*} (R S : SetRel I I) (X_col : I → Set I) :
    R ○ ofColSubsets X_col = S ↔
      ∀ k : I,
        Matrix.colSup (incidenceMatrix R) (X_col k) = Matrix.colVec (incidenceMatrix S) k := by
  rw [← incidenceMatrix_inj, incidenceMatrix_comp]
  constructor
  · intro h k
    funext i
    refine fin2_eq_iff.mpr ?_
    have hik := fin2_eq_iff.mp (congrFun (congrFun h i) k)
    rw [Matrix.boolMul_apply_eq_one_iff] at hik
    rw [Matrix.colSup_apply_eq_one_iff, Matrix.colVec_apply]
    simpa only [incidenceMatrix_apply_eq_one_iff, mem_ofColSubsets, and_comm] using hik
  · intro h
    refine Matrix.ext fun i k ↦ fin2_eq_iff.mpr ?_
    have hik := fin2_eq_iff.mp (congrFun (h k) i)
    rw [Matrix.colSup_apply_eq_one_iff, Matrix.colVec_apply] at hik
    rw [Matrix.boolMul_apply_eq_one_iff]
    simpa only [incidenceMatrix_apply_eq_one_iff, mem_ofColSubsets, and_comm] using hik

/-- Exhaustive column-subset characterization of solutions: `R ○ X = S` if and only if `X` arises
as `SetRel.ofColSubsets X_col` for a family `X_col : I → Set I` satisfying the column-supremum
equation for all `k : I`. -/
theorem comp_eq_iff_exists_colSubsets {I : Type*} (R S X : SetRel I I) :
    R ○ X = S ↔
      ∃ X_col : I → Set I,
        (∀ k : I,
          Matrix.colSup (incidenceMatrix R) (X_col k) = Matrix.colVec (incidenceMatrix S) k) ∧
        X = ofColSubsets X_col := by
  constructor
  · intro hX
    let X_col : I → Set I := fun k ↦ {i : I | (i, k) ∈ X}
    have hEq : X = ofColSubsets X_col := by
      ext ⟨i, k⟩
      rfl
    refine ⟨X_col, ?_, hEq⟩
    rw [hEq] at hX
    exact (comp_ofColSubsets_eq_iff R S X_col).mp hX
  · rintro ⟨X_col, hsup, rfl⟩
    exact (comp_ofColSubsets_eq_iff R S X_col).mpr hsup

/-- Solvability of `R ○ X = S` is equivalent to the existence, for each `k : I`, of a subset
`X_k : Set I` realizing column `k` of `incidenceMatrix S` as a column supremum of
`incidenceMatrix R`. -/
theorem exists_comp_eq_iff_forall_exists_colSup {I : Type*} (R S : SetRel I I) :
    (∃ X : SetRel I I, R ○ X = S) ↔
      ∀ k : I, ∃ X_k : Set I,
        Matrix.colSup (incidenceMatrix R) X_k = Matrix.colVec (incidenceMatrix S) k := by
  constructor
  · rintro ⟨X, hX⟩ k
    rcases (comp_eq_iff_exists_colSubsets R S X).mp hX with ⟨X_col, hsup, _⟩
    exact ⟨X_col k, hsup k⟩
  · intro hk
    classical
    let X_col : I → Set I := fun k ↦ (hk k).choose
    refine ⟨ofColSubsets X_col, (comp_ofColSubsets_eq_iff R S X_col).mpr fun k ↦ ?_⟩
    exact (hk k).choose_spec

private lemma colSup_eq_colVec_iff_inter_eq_empty {I : Type*} (A B : Matrix I I (Fin 2))
    (k : I) (X_k : Set I) :
    Matrix.colSup A X_k = Matrix.colVec B k ↔
      ∀ i : I, Matrix.oneRowSet A i ∩ X_k = ∅ ↔ B i k = 0 := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.colVec_apply, fin2_eq_iff_zero, Matrix.colSup_apply_eq_zero_iff]
  refine iff_congr ?_ Iff.rfl
  rw [Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun j ↦ ?_
  rw [Set.mem_inter_iff, Matrix.mem_oneRowSet, and_comm, not_and]
  simp only [← ne_eq, fin2_ne_one_iff_eq_zero]

/-- Equivalence between the column-supremum solvability condition and the row-intersection
disjointness condition for `R ○ X = S`. -/
theorem forall_exists_colSup_iff_inter_eq_empty {I : Type*} (R S : SetRel I I) :
    (∀ k : I, ∃ X_k : Set I,
        Matrix.colSup (incidenceMatrix R) X_k = Matrix.colVec (incidenceMatrix S) k) ↔
      ∀ k : I, ∃ X_k : Set I,
        ∀ i : I, Matrix.oneRowSet (incidenceMatrix R) i ∩ X_k = ∅ ↔ incidenceMatrix S i k = 0 :=
  forall_congr' fun k ↦ exists_congr fun X_k ↦
    colSup_eq_colVec_iff_inter_eq_empty (incidenceMatrix R) (incidenceMatrix S) k X_k

/-- Solvability of `R ○ X = S` is equivalent to the existence, for each `k : I`, of a subset
`X_k : Set I` whose intersection with `oneRowSet (incidenceMatrix R) i` is empty if and only if
`incidenceMatrix S i k = 0`. -/
theorem exists_comp_eq_iff_inter_eq_empty {I : Type*} (R S : SetRel I I) :
    (∃ X : SetRel I I, R ○ X = S) ↔
      ∀ k : I, ∃ X_k : Set I,
        ∀ i : I, Matrix.oneRowSet (incidenceMatrix R) i ∩ X_k = ∅ ↔ incidenceMatrix S i k = 0 :=
  (exists_comp_eq_iff_forall_exists_colSup R S).trans (forall_exists_colSup_iff_inter_eq_empty R S)

/-- Characterization of all solutions `X` to `R ○ X = S`: `X` is a solution if and only if every
entry `(j, k)` with `j` in the forbidden union `C_k` is `0`, and for every `k` and `i ∉ B_k` there
is a witness `j ∈ A_i \ C_k` with `incidenceMatrix X j k = 1`. -/
theorem comp_eq_iff_forbidden_and_witness {I : Type*} (R S X : SetRel I I) :
    R ○ X = S ↔
      (∀ k : I, ∀ j ∈ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k,
        incidenceMatrix X j k = 0) ∧
      (∀ k : I, ∀ i ∈ (Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k),
        ∃ j ∈ Matrix.oneRowSet (incidenceMatrix R) i \
          Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k,
          incidenceMatrix X j k = 1) := by
  constructor
  · intro hX
    have hzero :
        ∀ k : I, ∀ j ∈ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k,
          incidenceMatrix X j k = 0 := by
      intro k j hj
      rw [Matrix.mem_forbiddenRowUnion] at hj
      rcases hj with ⟨l, hSl, hRl⟩
      rw [incidenceMatrix_apply_eq_zero_iff] at hSl
      rw [incidenceMatrix_apply_eq_one_iff] at hRl
      rw [incidenceMatrix_apply_eq_zero_iff]
      intro hjX
      exact hSl (hX ▸ ⟨j, hRl, hjX⟩)
    refine ⟨hzero, fun k i hi ↦ ?_⟩
    rw [Set.mem_sdiff, Matrix.mem_zeroColSet, ← ne_eq, fin2_ne_zero_iff_eq_one,
      incidenceMatrix_apply_eq_one_iff] at hi
    rw [← hX, _root_.SetRel.mem_comp] at hi
    rcases hi.2 with ⟨j, hij, hjk⟩
    refine ⟨j, ⟨?_, fun hjC ↦ ?_⟩, incidenceMatrix_apply_of_mem hjk⟩
    · exact (Matrix.mem_oneRowSet).mpr (incidenceMatrix_apply_of_mem hij)
    · have h0 := hzero k j hjC
      rw [incidenceMatrix_apply_eq_zero_iff] at h0
      exact h0 hjk
  · rintro ⟨hzero, hwit⟩
    ext ⟨i, k⟩
    constructor
    · rintro ⟨j, hij, hjk⟩
      by_contra hnot
      have hjC : j ∈ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k := by
        rw [Matrix.mem_forbiddenRowUnion]
        exact ⟨i, (incidenceMatrix_apply_eq_zero_iff).mpr hnot, incidenceMatrix_apply_of_mem hij⟩
      have h0 := hzero k j hjC
      rw [incidenceMatrix_apply_eq_zero_iff] at h0
      exact h0 hjk
    · intro hik
      have hi : i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k := by
        refine ⟨trivial, ?_⟩
        rw [Matrix.mem_zeroColSet, incidenceMatrix_apply_eq_zero_iff]
        exact not_not.mpr hik
      rcases hwit k i hi with ⟨j, ⟨hjA, _⟩, hjX⟩
      rw [Matrix.mem_oneRowSet, incidenceMatrix_apply_eq_one_iff] at hjA
      rw [incidenceMatrix_apply_eq_one_iff] at hjX
      exact ⟨j, hjA, hjX⟩

/-- General solvability criterion for `R ○ X = S`: a solution exists if and only if
`A_i \ C_k` is nonempty for all `k : I` and all `i ∈ Set.univ \ B_k`. -/
theorem exists_comp_eq_iff_sdiff_nonempty {I : Type*} (R S : SetRel I I) :
    (∃ X : SetRel I I, R ○ X = S) ↔
      ∀ k : I, ∀ i ∈ (Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k),
        (Matrix.oneRowSet (incidenceMatrix R) i \
          Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k).Nonempty := by
  constructor
  · rintro ⟨X, hX⟩ k i hi
    rcases ((comp_eq_iff_forbidden_and_witness R S X).mp hX).2 k i hi with ⟨j, hj, _⟩
    exact ⟨j, hj⟩
  · intro hne
    let X : SetRel I I :=
      {p : I × I | p.1 ∉ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) p.2}
    refine ⟨X, (comp_eq_iff_forbidden_and_witness R S X).mpr ⟨?_, ?_⟩⟩
    · intro k j hj
      rw [incidenceMatrix_apply_eq_zero_iff]
      exact fun hnot ↦ hnot hj
    · intro k i hi
      rcases hne k i hi with ⟨j, hj⟩
      refine ⟨j, hj, ?_⟩
      exact incidenceMatrix_apply_of_mem hj.2

/-- The relation constructed by the three-step solution algorithm for `R ○ X = S` from a witness
selector `w` and a free-choice relation `U : SetRel I I`. -/
def algorithmSolution {I : Type*} (R S : SetRel I I)
    (w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k))
    (U : SetRel I I) : SetRel I I :=
  {p : I × I |
    p.1 ∉ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) p.2 ∧
      ((∃ (i : I) (hi : i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) p.2),
        (w p.2 i hi : I) = p.1) ∨ p ∈ U)}

/-- Definitional unfolding of `SetRel.algorithmSolution`. -/
theorem algorithmSolution_def {I : Type*} (R S : SetRel I I)
    (w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k))
    (U : SetRel I I) :
    algorithmSolution R S w U =
      {p : I × I |
        p.1 ∉ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) p.2 ∧
          ((∃ (i : I) (hi : i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) p.2),
            (w p.2 i hi : I) = p.1) ∨ p ∈ U)} := by
  rfl

/-- Membership characterization for `SetRel.algorithmSolution`. -/
@[simp, grind =]
theorem mem_algorithmSolution {I : Type*} {R S : SetRel I I}
    {w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k)}
    {U : SetRel I I} {j k : I} :
    (j, k) ∈ algorithmSolution R S w U ↔
      j ∉ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k ∧
        ((∃ (i : I) (hi : i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k),
          (w k i hi : I) = j) ∨ (j, k) ∈ U) := by
  rfl

/-- Step (1) of the solution algorithm: every entry `(j, k)` with `j` in the forbidden union `C_k`
is `0` in `algorithmSolution R S w U`. -/
theorem incidenceMatrix_algorithmSolution_eq_zero {I : Type*} (R S : SetRel I I)
    (w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k))
    (U : SetRel I I) {k j : I}
    (hj : j ∈ Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k) :
    incidenceMatrix (algorithmSolution R S w U) j k = 0 := by
  rw [incidenceMatrix_apply_eq_zero_iff, mem_algorithmSolution]
  exact fun ⟨hnot, _⟩ ↦ hnot hj

/-- Step (2) of the solution algorithm: every chosen witness entry `(w k i hi, k)` is `1` in
`algorithmSolution R S w U`. -/
theorem incidenceMatrix_algorithmSolution_witness {I : Type*} (R S : SetRel I I)
    (w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k))
    (U : SetRel I I) {k i : I}
    (hi : i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k) :
    incidenceMatrix (algorithmSolution R S w U) (w k i hi : I) k = 1 := by
  rw [incidenceMatrix_apply_eq_one_iff, mem_algorithmSolution]
  exact ⟨(w k i hi).2.2, Or.inl ⟨i, hi, rfl⟩⟩

/-- Soundness of the three-step solution algorithm: for every witness selector `w` and every
free-choice relation `U`, `algorithmSolution R S w U` satisfies `R ○ X = S`. -/
theorem comp_algorithmSolution_eq {I : Type*} (R S : SetRel I I)
    (w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k))
    (U : SetRel I I) :
    R ○ algorithmSolution R S w U = S := by
  refine (comp_eq_iff_forbidden_and_witness R S (algorithmSolution R S w U)).mpr ⟨?_, ?_⟩
  · exact fun _ _ hj ↦ incidenceMatrix_algorithmSolution_eq_zero R S w U hj
  · exact fun k i hi ↦
      ⟨(w k i hi : I), (w k i hi).2, incidenceMatrix_algorithmSolution_witness R S w U hi⟩

/-- Completeness of the three-step solution algorithm: every solution `X` of `R ○ X = S` is
produced by `algorithmSolution R S w X` for a suitable witness selector `w`. -/
theorem exists_algorithmSolution_eq_of_comp_eq {I : Type*} {R S X : SetRel I I}
    (hX : R ○ X = S) :
    ∃ w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k),
      algorithmSolution R S w X = X := by
  classical
  rcases (comp_eq_iff_forbidden_and_witness R S X).mp hX with ⟨hzero, hwit⟩
  let w : ∀ (k i : I), i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix S) k →
      ↥(Matrix.oneRowSet (incidenceMatrix R) i \
        Matrix.forbiddenRowUnion (incidenceMatrix R) (incidenceMatrix S) k) :=
    fun k i hi ↦ ⟨(hwit k i hi).choose, (hwit k i hi).choose_spec.1⟩
  refine ⟨w, ?_⟩
  ext ⟨j, k⟩
  rw [mem_algorithmSolution]
  constructor
  · rintro ⟨_, ⟨i, hi, heq⟩ | hjk⟩
    · have hjX : incidenceMatrix X (w k i hi : I) k = 1 := (hwit k i hi).choose_spec.2
      rw [heq, incidenceMatrix_apply_eq_one_iff] at hjX
      exact hjX
    · exact hjk
  · intro hjk
    refine ⟨fun hjC ↦ ?_, Or.inr hjk⟩
    have h0 := hzero k j hjC
    rw [incidenceMatrix_apply_eq_zero_iff] at h0
    exact h0 hjk

/-! ### Worked finite example on `Fin 3` -/

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x := by
  intro x
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

/-- Relation `R = {(0, 1), (1, 0), (2, 1), (2, 2)}` on `Fin 3` (indexing `{0, 1, 2}` for
`{1, 2, 3}`). -/
def decompExampleR : SetRel (Fin 3) (Fin 3) :=
  {(0, 1), (1, 0), (2, 1), (2, 2)}

/-- Definitional unfolding of `SetRel.decompExampleR`. -/
theorem decompExampleR_def :
    decompExampleR = ({(0, 1), (1, 0), (2, 1), (2, 2)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- Relation `S = {(0, 0), (0, 1), (2, 0), (2, 1)}` on `Fin 3`. -/
def decompExampleS : SetRel (Fin 3) (Fin 3) :=
  {(0, 0), (0, 1), (2, 0), (2, 1)}

/-- Definitional unfolding of `SetRel.decompExampleS`. -/
theorem decompExampleS_def :
    decompExampleS = ({(0, 0), (0, 1), (2, 0), (2, 1)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- First solution `{(1, 0), (1, 1)}` of `decompExampleR ○ X = decompExampleS`. -/
def decompExampleSol1 : SetRel (Fin 3) (Fin 3) :=
  {(1, 0), (1, 1)}

/-- Definitional unfolding of `SetRel.decompExampleSol1`. -/
theorem decompExampleSol1_def :
    decompExampleSol1 = ({(1, 0), (1, 1)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- Second solution `{(1, 0), (1, 1), (2, 0)}` of `decompExampleR ○ X = decompExampleS`. -/
def decompExampleSol2 : SetRel (Fin 3) (Fin 3) :=
  {(1, 0), (1, 1), (2, 0)}

/-- Definitional unfolding of `SetRel.decompExampleSol2`. -/
theorem decompExampleSol2_def :
    decompExampleSol2 = ({(1, 0), (1, 1), (2, 0)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- Third solution `{(1, 0), (1, 1), (2, 1)}` of `decompExampleR ○ X = decompExampleS`. -/
def decompExampleSol3 : SetRel (Fin 3) (Fin 3) :=
  {(1, 0), (1, 1), (2, 1)}

/-- Definitional unfolding of `SetRel.decompExampleSol3`. -/
theorem decompExampleSol3_def :
    decompExampleSol3 = ({(1, 0), (1, 1), (2, 1)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- Fourth solution `{(1, 0), (1, 1), (2, 0), (2, 1)}` of `decompExampleR ○ X = decompExampleS`. -/
def decompExampleSol4 : SetRel (Fin 3) (Fin 3) :=
  {(1, 0), (1, 1), (2, 0), (2, 1)}

/-- Definitional unfolding of `SetRel.decompExampleSol4`. -/
theorem decompExampleSol4_def :
    decompExampleSol4 = ({(1, 0), (1, 1), (2, 0), (2, 1)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- Row `0` support of `incidenceMatrix decompExampleR` equals `{1}`. -/
theorem decompExampleR_oneRowSet_zero :
    Matrix.oneRowSet (incidenceMatrix decompExampleR) 0 = {1} := by
  ext j
  rw [Matrix.mem_oneRowSet, incidenceMatrix_apply_eq_one_iff]
  revert j
  exact fin3_forall (by simp [decompExampleR]) (by simp [decompExampleR]) (by simp [decompExampleR])

/-- Row `1` support of `incidenceMatrix decompExampleR` equals `{0}`. -/
theorem decompExampleR_oneRowSet_one :
    Matrix.oneRowSet (incidenceMatrix decompExampleR) 1 = {0} := by
  ext j
  rw [Matrix.mem_oneRowSet, incidenceMatrix_apply_eq_one_iff]
  revert j
  exact fin3_forall (by simp [decompExampleR]) (by simp [decompExampleR]) (by simp [decompExampleR])

/-- Row `2` support of `incidenceMatrix decompExampleR` equals `{1, 2}`. -/
theorem decompExampleR_oneRowSet_two :
    Matrix.oneRowSet (incidenceMatrix decompExampleR) 2 = {1, 2} := by
  ext j
  rw [Matrix.mem_oneRowSet, incidenceMatrix_apply_eq_one_iff]
  revert j
  exact fin3_forall (by simp [decompExampleR]) (by simp [decompExampleR]) (by simp [decompExampleR])

/-- Column `0` zero locus of `incidenceMatrix decompExampleS` equals `{1}`. -/
theorem decompExampleS_zeroColSet_zero :
    Matrix.zeroColSet (incidenceMatrix decompExampleS) 0 = {1} := by
  ext i
  rw [Matrix.mem_zeroColSet, incidenceMatrix_apply_eq_zero_iff]
  revert i
  exact fin3_forall (by simp [decompExampleS]) (by simp [decompExampleS]) (by simp [decompExampleS])

/-- Column `1` zero locus of `incidenceMatrix decompExampleS` equals `{1}`. -/
theorem decompExampleS_zeroColSet_one :
    Matrix.zeroColSet (incidenceMatrix decompExampleS) 1 = {1} := by
  ext i
  rw [Matrix.mem_zeroColSet, incidenceMatrix_apply_eq_zero_iff]
  revert i
  exact fin3_forall (by simp [decompExampleS]) (by simp [decompExampleS]) (by simp [decompExampleS])

/-- Column `2` zero locus of `incidenceMatrix decompExampleS` equals `Set.univ`. -/
theorem decompExampleS_zeroColSet_two :
    Matrix.zeroColSet (incidenceMatrix decompExampleS) 2 = Set.univ := by
  ext i
  rw [Matrix.mem_zeroColSet, incidenceMatrix_apply_eq_zero_iff]
  revert i
  exact fin3_forall (by simp [decompExampleS]) (by simp [decompExampleS]) (by simp [decompExampleS])

/-- Forbidden union at column `0` for `(decompExampleR, decompExampleS)` equals `{0}`. -/
theorem decompExample_forbiddenRowUnion_zero :
    Matrix.forbiddenRowUnion (incidenceMatrix decompExampleR)
      (incidenceMatrix decompExampleS) 0 = {0} := by
  ext j
  rw [Matrix.forbiddenRowUnion_def, Set.mem_iUnion₂]
  simp only [exists_prop, decompExampleS_zeroColSet_zero, Set.mem_singleton_iff, exists_eq_left,
    decompExampleR_oneRowSet_one]

/-- Forbidden union at column `1` for `(decompExampleR, decompExampleS)` equals `{0}`. -/
theorem decompExample_forbiddenRowUnion_one :
    Matrix.forbiddenRowUnion (incidenceMatrix decompExampleR)
      (incidenceMatrix decompExampleS) 1 = {0} := by
  ext j
  rw [Matrix.forbiddenRowUnion_def, Set.mem_iUnion₂]
  simp only [exists_prop, decompExampleS_zeroColSet_one, Set.mem_singleton_iff, exists_eq_left,
    decompExampleR_oneRowSet_one]

/-- Forbidden union at column `2` for `(decompExampleR, decompExampleS)` equals `Set.univ`. -/
theorem decompExample_forbiddenRowUnion_two :
    Matrix.forbiddenRowUnion (incidenceMatrix decompExampleR)
      (incidenceMatrix decompExampleS) 2 = Set.univ := by
  ext j
  rw [Matrix.forbiddenRowUnion_def, Set.mem_iUnion₂]
  simp only [exists_prop, decompExampleS_zeroColSet_two, Set.mem_univ, true_and]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  revert j
  exact fin3_forall
    ⟨1, by rw [decompExampleR_oneRowSet_one]; rfl⟩
    ⟨0, by rw [decompExampleR_oneRowSet_zero]; rfl⟩
    ⟨2, by rw [decompExampleR_oneRowSet_two]; exact Or.inr rfl⟩

private lemma decompExample_one_mem_oneRowSet (i : Fin 3) (hi : i ≠ 1) :
    (1 : Fin 3) ∈ Matrix.oneRowSet (incidenceMatrix decompExampleR) i := by
  revert i hi
  refine fin3_forall (fun _ ↦ ?_) (fun h ↦ absurd rfl h) (fun _ ↦ ?_)
  · rw [decompExampleR_oneRowSet_zero]
    rfl
  · rw [decompExampleR_oneRowSet_two]
    exact Or.inl rfl

private lemma decompExample_mem_of_hwit {X : SetRel (Fin 3) (Fin 3)} {k : Fin 3}
    (hB : Matrix.zeroColSet (incidenceMatrix decompExampleS) k = {1})
    (hC : Matrix.forbiddenRowUnion (incidenceMatrix decompExampleR)
      (incidenceMatrix decompExampleS) k = {0})
    (hwit : ∀ i ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix decompExampleS) k,
      ∃ j ∈ Matrix.oneRowSet (incidenceMatrix decompExampleR) i \
        Matrix.forbiddenRowUnion (incidenceMatrix decompExampleR)
          (incidenceMatrix decompExampleS) k,
        incidenceMatrix X j k = 1) :
    (1, k) ∈ X := by
  have hi0 : (0 : Fin 3) ∈ Set.univ \ Matrix.zeroColSet (incidenceMatrix decompExampleS) k := by
    rw [hB]
    exact ⟨trivial, by decide⟩
  rcases hwit 0 hi0 with ⟨j, hj, hjX⟩
  rw [decompExampleR_oneRowSet_zero, hC] at hj
  have hj1 : j = 1 := hj.1
  subst hj1
  rwa [incidenceMatrix_apply_eq_one_iff] at hjX

private lemma decompExample_sol_iff (X : SetRel (Fin 3) (Fin 3)) :
    decompExampleR ○ X = decompExampleS ↔
      (0, 0) ∉ X ∧ (0, 1) ∉ X ∧ (0, 2) ∉ X ∧ (1, 2) ∉ X ∧ (2, 2) ∉ X ∧
        (1, 0) ∈ X ∧ (1, 1) ∈ X := by
  rw [comp_eq_iff_forbidden_and_witness]
  constructor
  · rintro ⟨hzero, hwit⟩
    have h00 : (0, 0) ∉ X := by
      have h := hzero 0 0 (by rw [decompExample_forbiddenRowUnion_zero]; rfl)
      rwa [incidenceMatrix_apply_eq_zero_iff] at h
    have h01 : (0, 1) ∉ X := by
      have h := hzero 1 0 (by rw [decompExample_forbiddenRowUnion_one]; rfl)
      rwa [incidenceMatrix_apply_eq_zero_iff] at h
    have h02 : (0, 2) ∉ X := by
      have h := hzero 2 0 (by rw [decompExample_forbiddenRowUnion_two]; trivial)
      rwa [incidenceMatrix_apply_eq_zero_iff] at h
    have h12 : (1, 2) ∉ X := by
      have h := hzero 2 1 (by rw [decompExample_forbiddenRowUnion_two]; trivial)
      rwa [incidenceMatrix_apply_eq_zero_iff] at h
    have h22 : (2, 2) ∉ X := by
      have h := hzero 2 2 (by rw [decompExample_forbiddenRowUnion_two]; trivial)
      rwa [incidenceMatrix_apply_eq_zero_iff] at h
    exact ⟨h00, h01, h02, h12, h22,
      decompExample_mem_of_hwit decompExampleS_zeroColSet_zero
        decompExample_forbiddenRowUnion_zero (hwit 0),
      decompExample_mem_of_hwit decompExampleS_zeroColSet_one
        decompExample_forbiddenRowUnion_one (hwit 1)⟩
  · rintro ⟨h00, h01, h02, h12, h22, h10, h11⟩
    refine ⟨fun k j hj ↦ ?_, fun k i hi ↦ ?_⟩
    · rw [incidenceMatrix_apply_eq_zero_iff]
      revert k hj
      refine fin3_forall ?_ ?_ ?_
      · intro hj
        rw [decompExample_forbiddenRowUnion_zero, Set.mem_singleton_iff] at hj
        rwa [hj]
      · intro hj
        rw [decompExample_forbiddenRowUnion_one, Set.mem_singleton_iff] at hj
        rwa [hj]
      · intro _
        revert j
        exact fin3_forall (fun _ ↦ h02) (fun _ ↦ h12) (fun _ ↦ h22)
    · revert k hi
      refine fin3_forall ?_ ?_ ?_
      · intro hi
        rw [Set.mem_sdiff, decompExampleS_zeroColSet_zero, Set.mem_singleton_iff] at hi
        refine ⟨1, ⟨decompExample_one_mem_oneRowSet i hi.2, ?_⟩, incidenceMatrix_apply_of_mem h10⟩
        rw [decompExample_forbiddenRowUnion_zero, Set.mem_singleton_iff]
        decide
      · intro hi
        rw [Set.mem_sdiff, decompExampleS_zeroColSet_one, Set.mem_singleton_iff] at hi
        refine ⟨1, ⟨decompExample_one_mem_oneRowSet i hi.2, ?_⟩, incidenceMatrix_apply_of_mem h11⟩
        rw [decompExample_forbiddenRowUnion_one, Set.mem_singleton_iff]
        decide
      · intro hi
        rw [Set.mem_sdiff, decompExampleS_zeroColSet_two] at hi
        exact absurd trivial hi.2

/-- Exact characterization of the solution set of `decompExampleR ○ X = decompExampleS` on `Fin 3`:
there are precisely the four solutions `decompExampleSol1`, `decompExampleSol2`,
`decompExampleSol3`, and `decompExampleSol4`. -/
theorem decompExample_sol_set_eq :
    {X : SetRel (Fin 3) (Fin 3) | decompExampleR ○ X = decompExampleS} =
      {decompExampleSol1, decompExampleSol2, decompExampleSol3, decompExampleSol4} := by
  ext X
  rw [Set.mem_ofPred_eq, decompExample_sol_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h00, h01, h02, h12, h22, h10, h11⟩
    have hsplit : ∀ (a b : Fin 3), (a, b) ∈ X →
        (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
      intro a b hab
      revert a b hab
      refine fin3_forall ?_ ?_ ?_
      · exact fin3_forall (fun h ↦ absurd h h00) (fun h ↦ absurd h h01) (fun h ↦ absurd h h02)
      · exact fin3_forall (fun _ ↦ Or.inl ⟨rfl, rfl⟩) (fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩))
          (fun h ↦ absurd h h12)
      · exact fin3_forall (fun _ ↦ Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (fun _ ↦ Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (fun h ↦ absurd h h22)
    by_cases h20 : (2, 0) ∈ X <;> by_cases h21 : (2, 1) ∈ X
    · right; right; right
      ext ⟨a, b⟩
      simp only [decompExampleSol4, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨hsplit a b, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · right; left
      ext ⟨a, b⟩
      simp only [decompExampleSol2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · rcases hsplit a b hab with h | h | h | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd hab h21
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · right; right; left
      ext ⟨a, b⟩
      simp only [decompExampleSol3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · rcases hsplit a b hab with h | h | ⟨rfl, rfl⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hab h20
        · exact Or.inr (Or.inr h)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · left
      ext ⟨a, b⟩
      simp only [decompExampleSol1, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · rcases hsplit a b hab with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hab h20
        · exact absurd hab h21
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp [decompExampleSol1, decompExampleSol2, decompExampleSol3, decompExampleSol4]

/-- `decompExampleSol1` is distinct from `decompExampleSol2`. -/
theorem decompExampleSol1_ne_sol2 : decompExampleSol1 ≠ decompExampleSol2 := by
  intro h
  have hmem : ((2 : Fin 3), (0 : Fin 3)) ∈ decompExampleSol2 := by simp [decompExampleSol2]
  rw [← h] at hmem
  simp [decompExampleSol1] at hmem

/-- `decompExampleSol1` is distinct from `decompExampleSol3`. -/
theorem decompExampleSol1_ne_sol3 : decompExampleSol1 ≠ decompExampleSol3 := by
  intro h
  have hmem : ((2 : Fin 3), (1 : Fin 3)) ∈ decompExampleSol3 := by simp [decompExampleSol3]
  rw [← h] at hmem
  simp [decompExampleSol1] at hmem

/-- `decompExampleSol1` is distinct from `decompExampleSol4`. -/
theorem decompExampleSol1_ne_sol4 : decompExampleSol1 ≠ decompExampleSol4 := by
  intro h
  have hmem : ((2 : Fin 3), (0 : Fin 3)) ∈ decompExampleSol4 := by simp [decompExampleSol4]
  rw [← h] at hmem
  simp [decompExampleSol1] at hmem

/-- `decompExampleSol2` is distinct from `decompExampleSol3`. -/
theorem decompExampleSol2_ne_sol3 : decompExampleSol2 ≠ decompExampleSol3 := by
  intro h
  have hmem : ((2 : Fin 3), (0 : Fin 3)) ∈ decompExampleSol2 := by simp [decompExampleSol2]
  rw [h] at hmem
  simp [decompExampleSol3] at hmem

/-- `decompExampleSol2` is distinct from `decompExampleSol4`. -/
theorem decompExampleSol2_ne_sol4 : decompExampleSol2 ≠ decompExampleSol4 := by
  intro h
  have hmem : ((2 : Fin 3), (1 : Fin 3)) ∈ decompExampleSol4 := by simp [decompExampleSol4]
  rw [← h] at hmem
  simp [decompExampleSol2] at hmem

/-- `decompExampleSol3` is distinct from `decompExampleSol4`. -/
theorem decompExampleSol3_ne_sol4 : decompExampleSol3 ≠ decompExampleSol4 := by
  intro h
  have hmem : ((2 : Fin 3), (0 : Fin 3)) ∈ decompExampleSol4 := by simp [decompExampleSol4]
  rw [← h] at hmem
  simp [decompExampleSol3] at hmem

/-- The equation `decompExampleR ○ X = decompExampleS` has cardinality `4` of solutions. -/
theorem decompExample_sol_ncard :
    Set.ncard {X : SetRel (Fin 3) (Fin 3) | decompExampleR ○ X = decompExampleS} = 4 := by
  rw [decompExample_sol_set_eq]
  have h1 : decompExampleSol1 ∉
      ({decompExampleSol2, decompExampleSol3, decompExampleSol4} :
        Set (SetRel (Fin 3) (Fin 3))) := by
    simp [decompExampleSol1_ne_sol2, decompExampleSol1_ne_sol3, decompExampleSol1_ne_sol4]
  have h2 : decompExampleSol2 ∉
      ({decompExampleSol3, decompExampleSol4} : Set (SetRel (Fin 3) (Fin 3))) := by
    simp [decompExampleSol2_ne_sol3, decompExampleSol2_ne_sol4]
  have h3 : decompExampleSol3 ∉ ({decompExampleSol4} : Set (SetRel (Fin 3) (Fin 3))) := by
    simp [decompExampleSol3_ne_sol4]
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

/-- The relational equation `decompExampleR ○ X = decompExampleS` on `Fin 3` is solvable. -/
theorem exists_decompExample_comp_eq :
    ∃ X : SetRel (Fin 3) (Fin 3), decompExampleR ○ X = decompExampleS := by
  refine ⟨decompExampleSol1, ?_⟩
  have hmem : decompExampleSol1 ∈
      {X : SetRel (Fin 3) (Fin 3) | decompExampleR ○ X = decompExampleS} := by
    rw [decompExample_sol_set_eq]
    exact Or.inl rfl
  exact hmem

/-- No self-map `f : Fin 3 → Fin 3` represents `incidenceMatrix decompExampleR` as
`[δ_{j, f(i)}]`, showing that the functional-left-factor condition is not necessary for solvability
of `R ○ X = S`. -/
theorem not_exists_kroneckerDelta_decompExampleR :
    ¬ ∃ f : Fin 3 → Fin 3,
      incidenceMatrix decompExampleR = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i) := by
  rintro ⟨f, hf⟩
  have h21 : incidenceMatrix decompExampleR 2 1 = 1 :=
    incidenceMatrix_apply_of_mem (by simp [decompExampleR])
  have h22 : incidenceMatrix decompExampleR 2 2 = 1 :=
    incidenceMatrix_apply_of_mem (by simp [decompExampleR])
  rw [hf, Matrix.of_apply, Matrix.kroneckerDelta_eq_one_iff] at h21 h22
  have hne : (1 : Fin 3) ≠ 2 := by decide
  exact hne (h21.trans h22.symm)

/-! ### Converse duality for `X ○ R = S` -/

/-- Converse duality for right-factor relational equations: `X ○ R = S` if and only if
`R.inv ○ X.inv = S.inv`. -/
theorem comp_right_eq_iff_inv_comp_eq {I : Type*} (R S X : SetRel I I) :
    X ○ R = S ↔ R.inv ○ X.inv = S.inv := by
  constructor
  · intro h
    rw [← h, _root_.SetRel.inv_comp]
  · intro h
    have h' := congrArg SetRel.inv h
    simpa only [_root_.SetRel.inv_comp, _root_.SetRel.inv_inv] using h'

/-- Existence of a solution to `X ○ R = S` is equivalent to solvability of the dual equation
`R.inv ○ Y = S.inv`. -/
theorem exists_comp_right_eq_iff_inv {I : Type*} (R S : SetRel I I) :
    (∃ X : SetRel I I, X ○ R = S) ↔ (∃ Y : SetRel I I, R.inv ○ Y = S.inv) := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X.inv, (comp_right_eq_iff_inv_comp_eq R S X).mp hX⟩
  · rintro ⟨Y, hY⟩
    refine ⟨Y.inv, (comp_right_eq_iff_inv_comp_eq R S Y.inv).mpr ?_⟩
    simpa only [_root_.SetRel.inv_inv] using hY

/-! ### Infinite intended-domain non-vacuity witness (`I = ℕ`) -/

/-- Step-1-or-2 relation on `ℕ`: `(n, m) ∈ natSuccRel` iff `m = n + 1` or `m = n + 2`. -/
def natSuccRel : SetRel ℕ ℕ :=
  {p : ℕ × ℕ | p.2 = p.1 + 1 ∨ p.2 = p.1 + 2}

/-- Definitional unfolding of `SetRel.natSuccRel`. -/
theorem natSuccRel_def :
    natSuccRel = {p : ℕ × ℕ | p.2 = p.1 + 1 ∨ p.2 = p.1 + 2} := by
  rfl

/-- Membership characterization for `SetRel.natSuccRel`. -/
@[simp, grind =]
theorem mem_natSuccRel {n m : ℕ} :
    (n, m) ∈ natSuccRel ↔ m = n + 1 ∨ m = n + 2 := by
  rfl

/-- Target relation on `ℕ`: `(n, m) ∈ natTargetRel` iff `n + 2 ≤ m`. -/
def natTargetRel : SetRel ℕ ℕ :=
  {p : ℕ × ℕ | p.1 + 2 ≤ p.2}

/-- Definitional unfolding of `SetRel.natTargetRel`. -/
theorem natTargetRel_def :
    natTargetRel = {p : ℕ × ℕ | p.1 + 2 ≤ p.2} := by
  rfl

/-- Membership characterization for `SetRel.natTargetRel`. -/
@[simp, grind =]
theorem mem_natTargetRel {n m : ℕ} :
    (n, m) ∈ natTargetRel ↔ n + 2 ≤ m := by
  rfl

/-- Verification via `SetRel.exists_comp_eq_iff_sdiff_nonempty` that `natSuccRel ○ X = natTargetRel`
is solvable on the infinite index type `ℕ`. -/
theorem exists_natSuccRel_comp_eq_natTargetRel :
    ∃ X : SetRel ℕ ℕ, natSuccRel ○ X = natTargetRel := by
  rw [exists_comp_eq_iff_sdiff_nonempty]
  intro k i hi
  rw [Set.mem_sdiff, Matrix.mem_zeroColSet, ← ne_eq, fin2_ne_zero_iff_eq_one,
    incidenceMatrix_apply_eq_one_iff, mem_natTargetRel] at hi
  refine ⟨i + 1, ?_, ?_⟩
  · rw [Matrix.mem_oneRowSet, incidenceMatrix_apply_eq_one_iff, mem_natSuccRel]
    exact Or.inl rfl
  · rw [Matrix.mem_forbiddenRowUnion]
    rintro ⟨l, hSl, hRl⟩
    rw [incidenceMatrix_apply_eq_zero_iff, mem_natTargetRel] at hSl
    rw [incidenceMatrix_apply_eq_one_iff, mem_natSuccRel] at hRl
    omega

/-- Explicit family of distinct solutions `natExampleSol m` on `ℕ` indexed by `m : ℕ`. -/
def natExampleSol (m : ℕ) : SetRel ℕ ℕ :=
  {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.1 < p.2 ∧ ¬ (p.1 = 1 ∧ p.2 = m + 3)}

/-- Definitional unfolding of `SetRel.natExampleSol`. -/
theorem natExampleSol_def (m : ℕ) :
    natExampleSol m = {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.1 < p.2 ∧ ¬ (p.1 = 1 ∧ p.2 = m + 3)} := by
  rfl

/-- Membership characterization for `SetRel.natExampleSol`. -/
@[simp, grind =]
theorem mem_natExampleSol {m j k : ℕ} :
    (j, k) ∈ natExampleSol m ↔ 2 ≤ k ∧ j < k ∧ ¬ (j = 1 ∧ k = m + 3) := by
  rfl

/-- Every relation `natExampleSol m` satisfies `natSuccRel ○ natExampleSol m = natTargetRel`. -/
theorem natSuccRel_comp_natExampleSol (m : ℕ) :
    natSuccRel ○ natExampleSol m = natTargetRel := by
  ext ⟨i, k⟩
  rw [_root_.SetRel.mem_comp, mem_natTargetRel]
  constructor
  · rintro ⟨j, hij, hjk⟩
    rw [mem_natSuccRel] at hij
    rw [mem_natExampleSol] at hjk
    omega
  · intro hik
    by_cases h0 : i = 0 ∧ k = m + 3
    · refine ⟨2, Or.inr (by omega), ?_⟩
      rw [mem_natExampleSol]
      omega
    · refine ⟨i + 1, Or.inl rfl, ?_⟩
      rw [mem_natExampleSol]
      omega

/-- The solution family `m ↦ natExampleSol m` is injective. -/
theorem natExampleSol_injective : Function.Injective natExampleSol := by
  intro m₁ m₂ h
  by_contra hne
  have hmem : (1, m₁ + 3) ∈ natExampleSol m₂ := by
    rw [mem_natExampleSol]
    omega
  rw [← h, mem_natExampleSol] at hmem
  exact hmem.2.2 ⟨rfl, rfl⟩

/-- The equation `natSuccRel ○ X = natTargetRel` on `ℕ` admits infinitely many solutions. -/
theorem infinite_natSuccRel_sol_set :
    {X : SetRel ℕ ℕ | natSuccRel ○ X = natTargetRel}.Infinite :=
  Set.infinite_of_injective_forall_mem natExampleSol_injective natSuccRel_comp_natExampleSol

end SetRel

end Papers.arxiv_2111_06282
