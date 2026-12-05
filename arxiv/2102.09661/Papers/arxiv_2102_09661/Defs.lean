module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import TauCeti.Geometry.Manifold.Instances.Stiefel

/-!
# Core Definitions for Orthogonal Tensor Recovery under Locally Correlated Noise

This module defines the canonical tensor, slice, support, orthogonality, and coupled linear-system
objects for arXiv:2102.09661 inside `namespace Papers.arxiv_2102_09661`, stated on shared
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.outerProd`, `Matrix.frobeniusInner`,
`Matrix.frobeniusNorm`, `Matrix.IsOrthonormalCols`, `Matrix.stiefelMatrixSet`, and
`TauCeti.stiefel`).

All indices in `Fin n` are `0`-based (`i : Fin n` corresponds to `i.1 + 1` in `\llbracket 1, n
\rrbracket`), preserving exact coordinate distances `natDist i.1 j.1 = |(i : ℤ) - j|`.

## Main declarations

* Index and support geometry: `natDist`, `sliceIndex`, `intervalSet`, `bandDiagSet`, `quadSuppSet`,
  `unknownSliceSupport`, `unknownMatSubmodule`, `unknownOuterRowsSubmodule`,
  `unknownInnerRowsSubmodule`, `innerRowsPart`, `outerRowsPart`, `noiseSupport`,
  `SylvesterVarIdx`, `SylvesterEqIdx`, `unkCount`, `eqCount`, `SecondSylvesterVarIdx`,
  `SecondSylvesterEqIdx`, `Step5EqIdx`.
* Tensors, slices, and orthogonality (`ass:ON`): `cpTensor`, `tensorSlice`, `cpSliceMatrix`,
  `noiseModelCorrupted`, `AssumpON`, `exists_unit_reparam_of_pairwise_orthogonal`,
  `isOrthonormalCols_iff_mem_stiefel`.
* Coupled linear systems for Steps 1, 3, and 5: `sylvesterPair`, `sylvesterQuad`, `sylvesterRhs`,
  `sylvesterEqsHold`, `sylvesterMatrix`, `sylvesterRhsVec`, `secondSylvesterPair`,
  `secondSylvesterRhs`, `secondSylvesterEqsHold`, `step5Matrix`, `step5RhsVec`.

## Source correspondence

* `draft.tex` (`arXiv:2102.09661`):
  - Section `\label{sec:notation}` (lines 136–171): tensor products, Frobenius inner product/norm,
    slices, matrix support.
  - Section `\label{sec:statement}` (lines 173–248): `\eqref{eq:intro}`,
    `\eqref{eq:motivaton_unknown}`, `\eqref{eq:def_sparsity}`, `\eqref{eq:defT}`, Assumption
    `\label{ass:ON}`, unit-vector normalization (line 245).
  - Section `\label{sec:alg_general}` (lines 295–560): `\eqref{ex:choose_slices}`,
    `\eqref{eq:cond_disjoint}`, `\eqref{eq:two_slices}`, `\eqref{eq:solve_setup}`,
    `\eqref{eq:solve_N}`, `\eqref{eq:sylvester}`, `\eqref{eq:defI1}`–`\eqref{eq:defI2}`,
    `\eqref{eq:solve_N2nd}`, `\eqref{eq:recover_C}`–`\eqref{eq:system_last}`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for theorem-level discrepancies.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Index sets, slices, and unknown matrix subspaces -/

section IndexSets

/-- Absolute distance `|x - y|` on natural numbers. -/
def natDist (x y : ℕ) : ℕ := (x - y) + (y - x)

/-- Definitional unfolding of `natDist`. -/
theorem natDist_def (x y : ℕ) : natDist x y = (x - y) + (y - x) := by rfl

@[simp, grind =] theorem natDist_self (x : ℕ) : natDist x x = 0 := by simp [natDist]

theorem natDist_comm (x y : ℕ) : natDist x y = natDist y x := by simp [natDist, add_comm]

theorem natDist_triangle (x y z : ℕ) : natDist x z ≤ natDist x y + natDist y z := by
  simp only [natDist]; omega

/-- Distinguished slice center `k_i = (2b + 1)i` (in `0`-based coordinates matching
`k_i = (2b + 1)(i - 1) + 1` in `\eqref{ex:choose_slices}`). -/
def sliceIndex (b i : ℕ) : ℕ := (2 * b + 1) * i

/-- Definitional unfolding of `sliceIndex`. -/
theorem sliceIndex_def (b i : ℕ) : sliceIndex b i = (2 * b + 1) * i := by rfl

/-- Evaluation of `sliceIndex` at `0`. -/
@[simp, grind =] theorem sliceIndex_zero (b : ℕ) : sliceIndex b 0 = 0 := by simp [sliceIndex]

/-- Strict monotonicity of `sliceIndex b` in `i`. -/
theorem strictMono_sliceIndex (b : ℕ) : StrictMono (sliceIndex b) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left hij (by omega)

/-- Width-`b` interval `\mathcal{I}_k(b) = \{j \in \mathrm{Fin}\, n : |j - k| \le b\}` around
center `k : ℕ`. -/
def intervalSet (n k b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ natDist j.1 k ≤ b

/-- Definitional unfolding of `intervalSet`. -/
theorem intervalSet_def (n k b : ℕ) :
    intervalSet n k b = Finset.univ.filter fun j : Fin n ↦ natDist j.1 k ≤ b := by rfl

/-- Membership criterion for `intervalSet n k b`. -/
@[simp, grind =] theorem mem_intervalSet_iff {n k b : ℕ} {j : Fin n} :
    j ∈ intervalSet n k b ↔ natDist j.1 k ≤ b := by
  simp [intervalSet]

/-- Monotonicity of `intervalSet` in the radius `b`. -/
theorem intervalSet_mono {n k b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    intervalSet n k b₁ ⊆ intervalSet n k b₂ := fun j hj ↦ by
  simp only [mem_intervalSet_iff] at hj ⊢; omega

/-- Cardinality bound `|intervalSet n k b| ≤ 2 * b + 1`. -/
theorem card_intervalSet_le (n k b : ℕ) : (intervalSet n k b).card ≤ 2 * b + 1 := by
  have hsub : (intervalSet n k b).image Fin.val ⊆ Finset.Icc (k - b) (k + b) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_intervalSet_iff, natDist_def] at hj
    rw [Finset.mem_Icc]
    omega
  calc (intervalSet n k b).card
      = ((intervalSet n k b).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Icc (k - b) (k + b)).card := Finset.card_le_card hsub
    _ = k + b + 1 - (k - b) := Nat.card_Icc _ _
    _ ≤ 2 * b + 1 := by omega

/-- Cardinality bound at center `k = 0`: `|intervalSet n 0 b| ≤ b + 1`. -/
theorem card_intervalSet_zero_le (n b : ℕ) : (intervalSet n 0 b).card ≤ b + 1 := by
  have hsub : (intervalSet n 0 b).image Fin.val ⊆ Finset.Icc 0 b := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_intervalSet_iff, natDist_def] at hj
    rw [Finset.mem_Icc]
    omega
  calc (intervalSet n 0 b).card
      = ((intervalSet n 0 b).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Icc 0 b).card := Finset.card_le_card hsub
    _ = b + 1 := by simp

/-- Pairwise disjointness of `intervalSet n (sliceIndex b i) b` across distinct slice indices. -/
theorem disjoint_intervalSet_sliceIndex {n b i j : ℕ} (hij : i ≠ j) :
    Disjoint (intervalSet n (sliceIndex b i) b) (intervalSet n (sliceIndex b j) b) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_intervalSet_iff, sliceIndex_def] at hxi hxj
  have hdist := natDist_triangle ((2 * b + 1) * i) x.1 ((2 * b + 1) * j)
  rw [natDist_comm x.1 ((2 * b + 1) * i)] at hxi
  have hgap : natDist ((2 * b + 1) * i) ((2 * b + 1) * j) ≥ 2 * b + 1 := by
    simp only [natDist]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (2 * b + 1) * i ≤ (2 * b + 1) * j := Nat.mul_le_mul_left _ hlt.le
      have hdiff : (2 * b + 1) * j - (2 * b + 1) * i = (2 * b + 1) * (j - i) :=
        (Nat.mul_sub _ _ _).symm
      have hpos : 2 * b + 1 ≤ (2 * b + 1) * (j - i) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hle : (2 * b + 1) * j ≤ (2 * b + 1) * i := Nat.mul_le_mul_left _ hgt.le
      have hdiff : (2 * b + 1) * i - (2 * b + 1) * j = (2 * b + 1) * (i - j) :=
        (Nat.mul_sub _ _ _).symm
      have hpos : 2 * b + 1 ≤ (2 * b + 1) * (i - j) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  omega

/-- Band-diagonal index set `\mathcal{D}(b) = \{(i, j) : |i - j| \le b\}`. -/
def bandDiagSet (n b : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ natDist p.1.1 p.2.1 ≤ b

/-- Definitional unfolding of `bandDiagSet`. -/
theorem bandDiagSet_def (n b : ℕ) :
    bandDiagSet n b = Finset.univ.filter fun p : Fin n × Fin n ↦ natDist p.1.1 p.2.1 ≤ b := by
  rfl

/-- Membership criterion for `bandDiagSet n b`. -/
@[simp, grind =] theorem mem_bandDiagSet_iff {n b : ℕ} {p : Fin n × Fin n} :
    p ∈ bandDiagSet n b ↔ natDist p.1.1 p.2.1 ≤ b := by
  simp [bandDiagSet]

/-- Unknown entry support for slice `k` at bandwidth `b`:
`\mathcal{D}(b) \cup (\mathcal{I}_k(b) \times \llbracket 1, n\rrbracket)
\cup (\llbracket 1, n\rrbracket \times \mathcal{I}_k(b))`. -/
def unknownSliceSupport (n b k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦
    natDist p.1.1 p.2.1 ≤ b ∨ p.1 ∈ intervalSet n k b ∨ p.2 ∈ intervalSet n k b

/-- Definitional unfolding of `unknownSliceSupport`. -/
theorem unknownSliceSupport_def (n b k : ℕ) :
    unknownSliceSupport n b k = Finset.univ.filter fun p : Fin n × Fin n ↦
      natDist p.1.1 p.2.1 ≤ b ∨ p.1 ∈ intervalSet n k b ∨ p.2 ∈ intervalSet n k b := by rfl

/-- Membership criterion for `unknownSliceSupport n b k`. -/
@[simp, grind =] theorem mem_unknownSliceSupport_iff {n b k : ℕ} {p : Fin n × Fin n} :
    p ∈ unknownSliceSupport n b k ↔
      natDist p.1.1 p.2.1 ≤ b ∨ natDist p.1.1 k ≤ b ∨ natDist p.2.1 k ≤ b := by
  simp [unknownSliceSupport]

/-- Quadratic-term support set `\mathcal{I}_{ij}(b)` from the unlabelled lemma before
`lemma:count`: `\mathcal{D}(2b)` together with rows and columns in
`\mathcal{I}_i(2b) \cup \mathcal{I}_j(2b)`. -/
def quadSuppSet (n b i j : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦
    natDist p.1.1 p.2.1 ≤ 2 * b ∨ p.1 ∈ intervalSet n i (2 * b) ∨
      p.2 ∈ intervalSet n i (2 * b) ∨ p.1 ∈ intervalSet n j (2 * b) ∨
      p.2 ∈ intervalSet n j (2 * b)

/-- Definitional unfolding of `quadSuppSet`. -/
theorem quadSuppSet_def (n b i j : ℕ) :
    quadSuppSet n b i j = Finset.univ.filter fun p : Fin n × Fin n ↦
      natDist p.1.1 p.2.1 ≤ 2 * b ∨ p.1 ∈ intervalSet n i (2 * b) ∨
        p.2 ∈ intervalSet n i (2 * b) ∨ p.1 ∈ intervalSet n j (2 * b) ∨
        p.2 ∈ intervalSet n j (2 * b) := by rfl

/-- Membership criterion for `quadSuppSet n b i j`. -/
@[simp, grind =] theorem mem_quadSuppSet_iff {n b i j : ℕ} {p : Fin n × Fin n} :
    p ∈ quadSuppSet n b i j ↔
      natDist p.1.1 p.2.1 ≤ 2 * b ∨ natDist p.1.1 i ≤ 2 * b ∨
        natDist p.2.1 i ≤ 2 * b ∨ natDist p.1.1 j ≤ 2 * b ∨ natDist p.2.1 j ≤ 2 * b := by
  simp [quadSuppSet]

/-- Submodule `\mathcal{U}(k)` of `n × n` real matrices whose nonzero entries lie in
`unknownSliceSupport n b k`. -/
def unknownMatSubmodule (n b k : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | ∀ r c : Fin n, M r c ≠ 0 → (r, c) ∈ unknownSliceSupport n b k}
  zero_mem' _ _ h := False.elim (h rfl)
  add_mem' {X Y} hX hY r c hrc := by
    by_contra hnot
    have hX0 : X r c = 0 := not_not.mp fun hx ↦ hnot (hX r c hx)
    have hY0 : Y r c = 0 := not_not.mp fun hy ↦ hnot (hY r c hy)
    exact hrc (by simp [hX0, hY0])
  smul_mem' _ {X} hX r c hrc := by
    apply hX r c
    intro hx
    exact hrc (by simp [hx])

/-- Definitional unfolding of `unknownMatSubmodule`. -/
theorem unknownMatSubmodule_def (n b k : ℕ) :
    (unknownMatSubmodule n b k : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {M | ∀ r c : Fin n, M r c ≠ 0 → (r, c) ∈ unknownSliceSupport n b k} := by rfl

/-- Membership criterion for `unknownMatSubmodule n b k`. -/
@[simp, grind =] theorem mem_unknownMatSubmodule_iff {n b k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ unknownMatSubmodule n b k ↔
      ∀ r c : Fin n, (r, c) ∉ unknownSliceSupport n b k → M r c = 0 := by
  change (∀ r c, M r c ≠ 0 → (r, c) ∈ unknownSliceSupport n b k) ↔ _
  exact ⟨fun h r c hc ↦ not_not.mp fun hne ↦ hc (h r c hne),
    fun h r c hne ↦ by_contra fun hc ↦ hne (h r c hc)⟩

/-- Submodule of matrices in `\mathcal{U}(k)` whose nonzero rows lie strictly outside
`\mathcal{I}_k(2b)` (the unknown variables determined in Step 1). -/
def unknownOuterRowsSubmodule (n b k : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  unknownMatSubmodule n b k ⊓
    { carrier := {M | ∀ r ∈ intervalSet n k (2 * b), ∀ c : Fin n, M r c = 0}
      zero_mem' _ _ _ := rfl
      add_mem' {X Y} hX hY r hr c := by simp [hX r hr c, hY r hr c]
      smul_mem' a {X} hX r hr c := by simp [hX r hr c] }

/-- Membership criterion for `unknownOuterRowsSubmodule n b k`. -/
@[simp, grind =] theorem mem_unknownOuterRowsSubmodule_iff {n b k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ unknownOuterRowsSubmodule n b k ↔
      M ∈ unknownMatSubmodule n b k ∧ ∀ r ∈ intervalSet n k (2 * b), ∀ c : Fin n, M r c = 0 :=
  Iff.rfl

/-- Submodule of matrices in `\mathcal{U}(k)` whose nonzero rows lie inside `\mathcal{I}_k(2b)`
(the remaining unknowns determined in Step 3, `\eqref{eq:solve_N2nd}`). -/
def unknownInnerRowsSubmodule (n b k : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  unknownMatSubmodule n b k ⊓
    { carrier := {M | ∀ r : Fin n, r ∉ intervalSet n k (2 * b) → ∀ c : Fin n, M r c = 0}
      zero_mem' _ _ _ := rfl
      add_mem' {X Y} hX hY r hr c := by simp [hX r hr c, hY r hr c]
      smul_mem' a {X} hX r hr c := by simp [hX r hr c] }

/-- Membership criterion for `unknownInnerRowsSubmodule n b k`. -/
@[simp, grind =] theorem mem_unknownInnerRowsSubmodule_iff {n b k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ unknownInnerRowsSubmodule n b k ↔
      M ∈ unknownMatSubmodule n b k ∧
        ∀ r : Fin n, r ∉ intervalSet n k (2 * b) → ∀ c : Fin n, M r c = 0 :=
  Iff.rfl

/-- Inner-row restriction of `M` to rows in `\mathcal{I}_k(2b)`. -/
def innerRowsPart (n k b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r ∈ intervalSet n k (2 * b) then M r c else 0

/-- Outer-row restriction of `M` to rows outside `\mathcal{I}_k(2b)`. -/
def outerRowsPart (n k b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r ∈ intervalSet n k (2 * b) then 0 else M r c

@[simp, grind =] theorem innerRowsPart_apply (n k b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) :
    innerRowsPart n k b M r c = if r ∈ intervalSet n k (2 * b) then M r c else 0 := by rfl

@[simp, grind =] theorem outerRowsPart_apply (n k b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) :
    outerRowsPart n k b M r c = if r ∈ intervalSet n k (2 * b) then 0 else M r c := by rfl

theorem innerRowsPart_add_outerRowsPart (n k b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    innerRowsPart n k b M + outerRowsPart n k b M = M := by
  ext r c
  by_cases hr : r ∈ intervalSet n k (2 * b) <;> simp [hr]

theorem innerRowsPart_mem_unknownInnerRowsSubmodule {n b k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ unknownMatSubmodule n b k) :
    innerRowsPart n k b M ∈ unknownInnerRowsSubmodule n b k := by
  rw [mem_unknownInnerRowsSubmodule_iff, mem_unknownMatSubmodule_iff]
  refine ⟨fun r c hrc ↦ ?_, fun r hr c ↦ ?_⟩
  · simp only [innerRowsPart_apply]
    split_ifs
    · exact mem_unknownMatSubmodule_iff.mp hM r c hrc
    · rfl
  · simp [hr]

theorem outerRowsPart_mem_unknownOuterRowsSubmodule {n b k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ unknownMatSubmodule n b k) :
    outerRowsPart n k b M ∈ unknownOuterRowsSubmodule n b k := by
  rw [mem_unknownOuterRowsSubmodule_iff, mem_unknownMatSubmodule_iff]
  refine ⟨fun r c hrc ↦ ?_, fun r hr c ↦ ?_⟩
  · simp only [outerRowsPart_apply]
    split_ifs
    · rfl
    · exact mem_unknownMatSubmodule_iff.mp hM r c hrc
  · simp [hr]

end IndexSets

/-! ### 2. Tensors, slices, noise pattern, and Assumption 1 (`ass:ON`) -/

section TensorAndAssumpON

/-- The locally correlated noise sparsity pattern `\eqref{eq:def_sparsity}` in `Fin 3 → Fin n`:
`\{(i_1, i_2, i_3) : \exists k \neq \ell, |i_k - i_\ell| \le b\}`. -/
def noiseSupport (n b : ℕ) : Set (Fin 3 → Fin n) :=
  {θ : Fin 3 → Fin n | ∃ p q : Fin 3, p ≠ q ∧ natDist (θ p).1 (θ q).1 ≤ b}

/-- Definitional unfolding of `noiseSupport`. -/
theorem noiseSupport_def (n b : ℕ) :
    noiseSupport n b =
      {θ : Fin 3 → Fin n | ∃ p q : Fin 3, p ≠ q ∧ natDist (θ p).1 (θ q).1 ≤ b} := by rfl

/-- Membership criterion for `noiseSupport n b`. -/
@[simp, grind =] theorem mem_noiseSupport_iff {n b : ℕ} {θ : Fin 3 → Fin n} :
    θ ∈ noiseSupport n b ↔ ∃ p q : Fin 3, p ≠ q ∧ natDist (θ p).1 (θ q).1 ≤ b := Iff.rfl

/-- Rank-`r` 3-tensor `T = \sum_{k=1}^r a_k \otimes b_k \otimes c_k` built from factor matrices
`A, B, C : Matrix (Fin n) (Fin r) ℝ` via `Matrix.outerProd`. -/
def cpTensor {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ) : (Fin 3 → Fin n) → ℝ :=
  ∑ k : Fin r, Matrix.outerProd ![fun i ↦ A i k, fun j ↦ B j k, fun l ↦ C l k]

/-- Definitional unfolding of `cpTensor`. -/
theorem cpTensor_def {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ) :
    cpTensor A B C =
      ∑ k : Fin r, Matrix.outerProd ![fun i ↦ A i k, fun j ↦ B j k, fun l ↦ C l k] := by rfl

/-- Coordinate evaluation of `cpTensor A B C`. -/
@[simp, grind =] theorem cpTensor_apply {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (θ : Fin 3 → Fin n) :
    cpTensor A B C θ = ∑ k : Fin r, A (θ 0) k * B (θ 1) k * C (θ 2) k := by
  simp only [cpTensor, Finset.sum_apply, Matrix.outerProd_apply, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The `l`-th slice `T(\cdot, \cdot, l)` of a 3-tensor `T : (Fin 3 → Fin n) → ℝ`. -/
def tensorSlice {n : ℕ} (T : (Fin 3 → Fin n) → ℝ) (l : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ T ![i, j, l]

/-- Definitional unfolding of `tensorSlice`. -/
theorem tensorSlice_def {n : ℕ} (T : (Fin 3 → Fin n) → ℝ) (l : Fin n) :
    tensorSlice T l = Matrix.of fun i j ↦ T ![i, j, l] := by rfl

/-- Coordinate evaluation of `tensorSlice T l`. -/
@[simp, grind =] theorem tensorSlice_apply {n : ℕ} (T : (Fin 3 → Fin n) → ℝ) (l i j : Fin n) :
    tensorSlice T l i j = T ![i, j, l] := by rfl

/-- Extensionality of 3-tensors via all `n` slices `tensorSlice`. -/
theorem eq_of_tensorSlice_eq {n : ℕ} {T₁ T₂ : (Fin 3 → Fin n) → ℝ}
    (h : ∀ l : Fin n, tensorSlice T₁ l = tensorSlice T₂ l) : T₁ = T₂ := by
  ext θ
  have hθ : θ = ![θ 0, θ 1, θ 2] := by ext k; fin_cases k <;> rfl
  rw [hθ]
  exact congr_fun (congr_fun (h (θ 2)) (θ 0)) (θ 1)

/-- Matrix form `A * diagonal (C l) * Bᵀ` of the `l`-th slice of `cpTensor A B C`. -/
def cpSliceMatrix {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ) (l : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * Matrix.diagonal (C l) * Bᵀ

/-- Definitional unfolding of `cpSliceMatrix`. -/
theorem cpSliceMatrix_def {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ) (l : Fin n) :
    cpSliceMatrix A B C l = A * Matrix.diagonal (C l) * Bᵀ := by rfl

/-- Entrywise evaluation of `cpSliceMatrix`. -/
@[simp, grind =] theorem cpSliceMatrix_apply {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (l i j : Fin n) :
    cpSliceMatrix A B C l i j = ∑ k : Fin r, A i k * C l k * B j k := by
  rw [cpSliceMatrix_def, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Each slice of `cpTensor A B C` equals `A * diagonal (C l) * Bᵀ`. -/
@[simp, grind =] theorem tensorSlice_cpTensor {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (l : Fin n) : tensorSlice (cpTensor A B C) l = cpSliceMatrix A B C l := by
  ext i j
  simp only [tensorSlice_apply, cpTensor_apply, cpSliceMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- If `supp(E) ⊆ noiseSupport n b`, then every slice `tensorSlice E l` belongs to
`unknownMatSubmodule n b l.1`. -/
theorem tensorSlice_mem_unknownMatSubmodule {n b : ℕ} {E : (Fin 3 → Fin n) → ℝ}
    (hE : ∀ θ, θ ∉ noiseSupport n b → E θ = 0) (l : Fin n) :
    tensorSlice E l ∈ unknownMatSubmodule n b l.1 := by
  rw [mem_unknownMatSubmodule_iff]
  intro r c hrc
  rw [tensorSlice_apply]
  apply hE
  rw [mem_noiseSupport_iff]
  rintro ⟨p, q, hpq, hdist⟩
  rw [mem_unknownSliceSupport_iff] at hrc
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · have h : natDist r.1 c.1 ≤ b := hdist
    exact hrc (Or.inl h)
  · have h : natDist r.1 l.1 ≤ b := hdist
    exact hrc (Or.inr (Or.inl h))
  · have h : natDist c.1 r.1 ≤ b := hdist
    exact hrc (Or.inl (by rwa [natDist_comm]))
  · exact absurd rfl hpq
  · have h : natDist c.1 l.1 ≤ b := hdist
    exact hrc (Or.inr (Or.inr h))
  · have h : natDist l.1 r.1 ≤ b := hdist
    exact hrc (Or.inr (Or.inl (by rwa [natDist_comm])))
  · have h : natDist l.1 c.1 ≤ b := hdist
    exact hrc (Or.inr (Or.inr (by rwa [natDist_comm])))
  · exact absurd rfl hpq

/-- Motivation identity `\eqref{eq:motivaton_unknown}`: if covariance matrices `Q12 k`, `Q13 k`,
`Q23 k` are band-diagonal of width `b`, the sum of cross terms has support in `noiseSupport n b`. -/
def noiseModelCorrupted {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (Q12 Q13 Q23 : Fin r → Matrix (Fin n) (Fin n) ℝ) : (Fin 3 → Fin n) → ℝ :=
  cpTensor A B C + fun θ ↦ ∑ k : Fin r,
    (Q12 k (θ 0) (θ 1) * C (θ 2) k + Q13 k (θ 0) (θ 2) * B (θ 1) k +
      A (θ 0) k * Q23 k (θ 1) (θ 2))

theorem noiseModelCorrupted_sub_mem_noiseSupport {n r b : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    {Q12 Q13 Q23 : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (h12 : ∀ k r' c', natDist r'.1 c'.1 > b → Q12 k r' c' = 0)
    (h13 : ∀ k r' c', natDist r'.1 c'.1 > b → Q13 k r' c' = 0)
    (h23 : ∀ k r' c', natDist r'.1 c'.1 > b → Q23 k r' c' = 0)
    {θ : Fin 3 → Fin n} (hθ : θ ∉ noiseSupport n b) :
    (noiseModelCorrupted A B C Q12 Q13 Q23 - cpTensor A B C) θ = 0 := by
  change (cpTensor A B C θ + ∑ k : Fin r, _) - cpTensor A B C θ = 0
  rw [add_sub_cancel_left]
  rw [mem_noiseSupport_iff] at hθ
  push Not at hθ
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have d01 : natDist (θ 0).1 (θ 1).1 > b := hθ 0 1 (by decide)
  have d02 : natDist (θ 0).1 (θ 2).1 > b := hθ 0 2 (by decide)
  have d12 : natDist (θ 1).1 (θ 2).1 > b := hθ 1 2 (by decide)
  rw [h12 k _ _ d01, h13 k _ _ d02, h23 k _ _ d12]
  ring

/-- Assumption `\ref{ass:ON}` with unit-norm normalization (Section 3.2): both `A` and `B`
belong to `Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
def AssumpON {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  A.IsOrthonormalCols ∧ B.IsOrthonormalCols

/-- Definitional unfolding of `AssumpON`. -/
theorem assumpON_def {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ) :
    AssumpON A B ↔ A.IsOrthonormalCols ∧ B.IsOrthonormalCols := Iff.rfl

/-- Simplification equivalence for `AssumpON`. -/
@[simp, grind =] theorem assumpON_iff {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ} :
    AssumpON A B ↔ A.IsOrthonormalCols ∧ B.IsOrthonormalCols := Iff.rfl

/-- Equivalence bridging `AssumpON A B` to `Matrix.stiefelMatrixSet`. -/
theorem assumpON_iff_mem_stiefelMatrixSet {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ} :
    AssumpON A B ↔
      A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧
      B ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := Iff.rfl

/-- Equivalence bridging `Q.IsOrthonormalCols` to `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r`. -/
theorem isOrthonormalCols_iff_mem_stiefel {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ} :
    Q.IsOrthonormalCols ↔
      (fun j ↦ WithLp.toLp 2 (Q.col j)) ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) r := by
  rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun j₁ j₂ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mul_apply, Matrix.one_apply]
  have hdot : (WithLp.toLp 2 (Q.col j₂)) ⬝ᵥ (WithLp.toLp 2 (Q.col j₁)) =
      ∑ i : Fin n, Qᵀ j₁ i * Q i j₂ := by
    change dotProduct (Q.col j₂) (Q.col j₁) = _
    simp only [dotProduct, Matrix.col_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot, eq_comm]

theorem AssumpON.left {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ} (h : AssumpON A B) :
    A.IsOrthonormalCols := h.1

theorem AssumpON.right {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ} (h : AssumpON A B) :
    B.IsOrthonormalCols := h.2

theorem AssumpON.rank_le {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ} (h : AssumpON A B) :
    r ≤ n := h.1.le_of_fin

theorem AssumpON.mulVec_injective_left {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ}
    (h : AssumpON A B) : Function.Injective A.mulVec := h.1.mulVec_injective

theorem AssumpON.mulVec_injective_right {n r : ℕ} {A B : Matrix (Fin n) (Fin r) ℝ}
    (h : AssumpON A B) : Function.Injective B.mulVec := h.2.mulVec_injective

/-- Unit normalization lemma (Section 3.2, line 245): any CP decomposition with pairwise
orthogonal nonzero column sets `A, B` admits unit-orthonormal reparameterization `(A', B', C')`
satisfying `AssumpON A' B'` and `cpTensor A' B' C' = cpTensor A B C`. -/
theorem exists_unit_reparam_of_pairwise_orthogonal {n r : ℕ}
    {A B C : Matrix (Fin n) (Fin r) ℝ}
    (hA_orth : Pairwise fun k l : Fin r ↦ A.col k ⬝ᵥ A.col l = 0)
    (hB_orth : Pairwise fun k l : Fin r ↦ B.col k ⬝ᵥ B.col l = 0)
    (hA_nz : ∀ k : Fin r, A.col k ≠ 0) (hB_nz : ∀ k : Fin r, B.col k ≠ 0) :
    ∃ A' B' C' : Matrix (Fin n) (Fin r) ℝ,
      AssumpON A' B' ∧ cpTensor A' B' C' = cpTensor A B C := by
  let nA : Fin r → ℝ := fun k ↦ Real.sqrt (A.col k ⬝ᵥ A.col k)
  let nB : Fin r → ℝ := fun k ↦ Real.sqrt (B.col k ⬝ᵥ B.col k)
  have hAnn : ∀ k, 0 ≤ A.col k ⬝ᵥ A.col k := fun k ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hBnn : ∀ k, 0 ≤ B.col k ⬝ᵥ B.col k := fun k ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnA_pos : ∀ k, 0 < nA k := fun k ↦ Real.sqrt_pos.mpr (lt_of_le_of_ne (hAnn k)
    (Ne.symm (mt dotProduct_self_eq_zero.mp (hA_nz k))))
  have hnB_pos : ∀ k, 0 < nB k := fun k ↦ Real.sqrt_pos.mpr (lt_of_le_of_ne (hBnn k)
    (Ne.symm (mt dotProduct_self_eq_zero.mp (hB_nz k))))
  let A' : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ A i k / nA k
  let B' : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j k ↦ B j k / nB k
  let C' : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l k ↦ nA k * nB k * C l k
  refine ⟨A', B', C', ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, A'ᵀ k i * A' i l) =
        (nA k)⁻¹ * (nA l)⁻¹ * (A.col k ⬝ᵥ A.col l) := by
      simp only [A', Matrix.transpose_apply, Matrix.of_apply, dotProduct, Matrix.col_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    by_cases hkl : k = l
    · subst hkl
      have hsq : A.col k ⬝ᵥ A.col k = nA k * nA k := (Real.mul_self_sqrt (hAnn k)).symm
      rw [hsq]
      simp only [↓reduceIte]
      field_simp [(hnA_pos k).ne']
    · simp only [hkl, ↓reduceIte, hA_orth hkl, mul_zero]
  · rw [Matrix.isOrthonormalCols_iff]; ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, B'ᵀ k i * B' i l) =
        (nB k)⁻¹ * (nB l)⁻¹ * (B.col k ⬝ᵥ B.col l) := by
      simp only [B', Matrix.transpose_apply, Matrix.of_apply, dotProduct, Matrix.col_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    by_cases hkl : k = l
    · subst hkl
      have hsq : B.col k ⬝ᵥ B.col k = nB k * nB k := (Real.mul_self_sqrt (hBnn k)).symm
      rw [hsq]
      simp only [↓reduceIte]
      field_simp [(hnB_pos k).ne']
    · simp only [hkl, ↓reduceIte, hB_orth hkl, mul_zero]
  · ext θ
    simp only [cpTensor_apply, A', B', C', Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := (hnA_pos k).ne'
    have h2 := (hnB_pos k).ne'
    field_simp

end TensorAndAssumpON

/-! ### 3. Coupled Sylvester equations for Steps 1, 3, and 5 -/

section LinearSystems

/-- Linear Sylvester expression `X₁ M₂ᵀ - M₂ X₁ᵀ + M₁ X₂ᵀ - X₂ M₁ᵀ` in `\eqref{eq:sylvester}`. -/
def sylvesterPair {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X₁ * M₂ᵀ - M₂ * X₁ᵀ + M₁ * X₂ᵀ - X₂ * M₁ᵀ

/-- Definitional unfolding of `sylvesterPair`. -/
theorem sylvesterPair_def {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterPair M₁ M₂ X₁ X₂ = X₁ * M₂ᵀ - M₂ * X₁ᵀ + M₁ * X₂ᵀ - X₂ * M₁ᵀ := by rfl

/-- Coordinate evaluation of `sylvesterPair M₁ M₂ X₁ X₂`. -/
@[simp, grind =] theorem sylvesterPair_apply {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n) :
    sylvesterPair M₁ M₂ X₁ X₂ p q =
      ∑ c : Fin n, (X₁ p c * M₂ q c - M₂ p c * X₁ q c + M₁ p c * X₂ q c - X₂ p c * M₁ q c) := by
  simp only [sylvesterPair_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem sylvesterPair_skew {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    sylvesterPair M₁ M₂ X₁ X₂ q p = - sylvesterPair M₁ M₂ X₁ X₂ p q := by
  simp only [sylvesterPair_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

theorem sylvesterPair_diag {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    sylvesterPair M₁ M₂ X₁ X₂ p p = 0 := by
  have h := sylvesterPair_skew M₁ M₂ X₁ X₂ p p
  linarith

theorem sylvesterPair_swap {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterPair M₂ M₁ X₂ X₁ = - sylvesterPair M₁ M₂ X₁ X₂ := by
  ext p q; simp only [sylvesterPair_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Quadratic commutator term `X₂ X₁ᵀ - X₁ X₂ᵀ` omitted from `\eqref{eq:sylvester}`. -/
def sylvesterQuad {n : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X₂ * X₁ᵀ - X₁ * X₂ᵀ

/-- Definitional unfolding of `sylvesterQuad`. -/
theorem sylvesterQuad_def {n : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterQuad X₁ X₂ = X₂ * X₁ᵀ - X₁ * X₂ᵀ := by rfl

@[simp, grind =] theorem sylvesterQuad_apply {n : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n) :
    sylvesterQuad X₁ X₂ p q = ∑ c : Fin n, (X₂ p c * X₁ q c - X₁ p c * X₂ q c) := by
  simp [sylvesterQuad_def, Matrix.mul_apply, Finset.sum_sub_distrib]

/-- Right-hand side `M₁ M₂ᵀ - M₂ M₁ᵀ` of `\eqref{eq:solve_N}`. -/
def sylvesterRhs {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M₁ * M₂ᵀ - M₂ * M₁ᵀ

/-- Definitional unfolding of `sylvesterRhs`. -/
theorem sylvesterRhs_def {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterRhs M₁ M₂ = M₁ * M₂ᵀ - M₂ * M₁ᵀ := by rfl

@[simp, grind =] theorem sylvesterRhs_apply {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n) :
    sylvesterRhs M₁ M₂ p q = ∑ c : Fin n, (M₁ p c * M₂ q c - M₂ p c * M₁ q c) := by
  simp [sylvesterRhs_def, Matrix.mul_apply, Finset.sum_sub_distrib]

theorem sylvesterRhs_skew {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    sylvesterRhs M₁ M₂ q p = - sylvesterRhs M₁ M₂ p q := by
  simp only [sylvesterRhs_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

theorem sylvesterRhs_diag {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    sylvesterRhs M₁ M₂ p p = 0 := by
  have h := sylvesterRhs_skew M₁ M₂ p p; linarith

theorem sylvesterRhs_swap {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterRhs M₂ M₁ = - sylvesterRhs M₁ M₂ := by
  ext p q; simp only [sylvesterRhs_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Exact identity `\eqref{eq:solve_setup}`–`\eqref{eq:solve_N}` for true slices
`Mᵢ = Tᵢ + Xᵢ` where `Tᵢ = A * diagonal (C lᵢ) * Bᵀ` and `Bᵀ * B = 1`. -/
theorem sylvesterPair_add_quad_eq_rhs {n r : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    (hB : B.IsOrthonormalCols) (l₁ l₂ : Fin n) (X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    let M₁ := cpSliceMatrix A B C l₁ + X₁
    let M₂ := cpSliceMatrix A B C l₂ + X₂
    sylvesterPair M₁ M₂ X₁ X₂ + sylvesterQuad X₁ X₂ = sylvesterRhs M₁ M₂ := by
  intro M₁ M₂
  have hTT : cpSliceMatrix A B C l₁ * (cpSliceMatrix A B C l₂)ᵀ =
      cpSliceMatrix A B C l₂ * (cpSliceMatrix A B C l₁)ᵀ := by
    simp only [cpSliceMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hBB : Bᵀ * B = 1 := Matrix.isOrthonormalCols_iff.mp hB
    calc A * (Matrix.diagonal (C l₁) * (Bᵀ * (B * (Matrix.diagonal (C l₂) * Aᵀ))))
        = A * (Matrix.diagonal (C l₁) * ((Bᵀ * B) * (Matrix.diagonal (C l₂) * Aᵀ))) := by
          simp only [Matrix.mul_assoc]
      _ = A * ((Matrix.diagonal (C l₁) * Matrix.diagonal (C l₂)) * Aᵀ) := by
          rw [hBB, Matrix.one_mul, Matrix.mul_assoc]
      _ = A * ((Matrix.diagonal (C l₂) * Matrix.diagonal (C l₁)) * Aᵀ) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext k; simp [mul_comm]
      _ = A * (Matrix.diagonal (C l₂) * ((Bᵀ * B) * (Matrix.diagonal (C l₁) * Aᵀ))) := by
          rw [hBB, Matrix.one_mul, Matrix.mul_assoc]
      _ = A * (Matrix.diagonal (C l₂) * (Bᵀ * (B * (Matrix.diagonal (C l₁) * Aᵀ)))) := by
          simp only [Matrix.mul_assoc]
  have h0 : (M₁ - X₁) * (M₂ - X₂)ᵀ - (M₂ - X₂) * (M₁ - X₁)ᵀ = 0 := by
    simp only [M₁, M₂, add_sub_cancel_right, hTT, sub_self]
  rw [sylvesterPair_def, sylvesterQuad_def, sylvesterRhs_def]
  calc X₁ * M₂ᵀ - M₂ * X₁ᵀ + M₁ * X₂ᵀ - X₂ * M₁ᵀ + (X₂ * X₁ᵀ - X₁ * X₂ᵀ)
      = M₁ * M₂ᵀ - M₂ * M₁ᵀ - ((M₁ - X₁) * (M₂ - X₂)ᵀ - (M₂ - X₂) * (M₁ - X₁)ᵀ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
    _ = M₁ * M₂ᵀ - M₂ * M₁ᵀ := by rw [h0, sub_zero]

/-- Full Sylvester equations `\eqref{eq:sylvester}` on `(i, j, p, q)`. -/
def sylvesterEqsHold {n : ℕ} (b : ℕ) {m : ℕ} (M X : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin m, ∀ p q : Fin n, (p, q) ∉ quadSuppSet n b (sliceIndex b i) (sliceIndex b j) →
    sylvesterPair (M i) (M j) (X i) (X j) p q = sylvesterRhs (M i) (M j) p q

/-- Characterization of `sylvesterEqsHold`. -/
@[simp] theorem sylvesterEqsHold_iff {n : ℕ} (b : ℕ) {m : ℕ}
    (M X : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sylvesterEqsHold b M X ↔
      ∀ i j : Fin m, ∀ p q : Fin n,
        (p, q) ∉ quadSuppSet n b (sliceIndex b i) (sliceIndex b j) →
          sylvesterPair (M i) (M j) (X i) (X j) p q = sylvesterRhs (M i) (M j) p q :=
  Iff.rfl

/-- Variable index set for the outer rows `r ∉ I_{k_i}(2b)` in `U(k_i)`. -/
abbrev SylvesterVarIdx (n b m : ℕ) : Type :=
  {v : Fin m × Fin n × Fin n //
    v.2.1 ∉ intervalSet n (sliceIndex b v.1) (2 * b) ∧
    (v.2.1, v.2.2) ∈ unknownSliceSupport n b (sliceIndex b v.1)}

/-- Non-redundant upper-triangular equation index set `(i < j, p < q)` outside
`\mathcal{I}_{k_i k_j}(b)`. -/
abbrev SylvesterEqIdx (n b m : ℕ) : Type :=
  {e : Fin m × Fin m × Fin n × Fin n //
    e.1 < e.2.1 ∧ e.2.2.1 < e.2.2.2 ∧
    (e.2.2.1, e.2.2.2) ∉ quadSuppSet n b (sliceIndex b e.1) (sliceIndex b e.2.1)}

/-- Number of unknown entries `\sum_{i=1}^m n_i` in Step 1 (`\eqref{eq:sylvester}`). -/
def unkCount (n b m : ℕ) : ℕ := Fintype.card (SylvesterVarIdx n b m)

/-- Definitional unfolding of `unkCount`. -/
theorem unkCount_def (n b m : ℕ) :
    unkCount n b m = Fintype.card (SylvesterVarIdx n b m) := by rfl

/-- Number of independent scalar linear equations in Step 1 (`\eqref{eq:sylvester}`). -/
def eqCount (n b m : ℕ) : ℕ := Fintype.card (SylvesterEqIdx n b m)

/-- Definitional unfolding of `eqCount`. -/
theorem eqCount_def (n b m : ℕ) :
    eqCount n b m = Fintype.card (SylvesterEqIdx n b m) := by rfl

/-- Linear map sending a coordinate vector `x : SylvesterVarIdx n b m → ℝ` to a family of outer-row
matrices `X : Fin m → Matrix (Fin n) (Fin n) ℝ`. -/
def varVecToMatrices {n b m : ℕ} (x : SylvesterVarIdx n b m → ℝ)
    (i : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if h : r ∉ intervalSet n (sliceIndex b i) (2 * b) ∧
        (r, c) ∈ unknownSliceSupport n b (sliceIndex b i)
    then x ⟨(i, r, c), h⟩ else 0

@[simp, grind =] theorem varVecToMatrices_apply {n b m : ℕ} (x : SylvesterVarIdx n b m → ℝ)
    (i : Fin m) (r c : Fin n) :
    varVecToMatrices x i r c =
      if h : r ∉ intervalSet n (sliceIndex b i) (2 * b) ∧
          (r, c) ∈ unknownSliceSupport n b (sliceIndex b i)
      then x ⟨(i, r, c), h⟩ else 0 := by rfl

theorem varVecToMatrices_apply_of_mem {n b m : ℕ} (x : SylvesterVarIdx n b m → ℝ)
    (v : SylvesterVarIdx n b m) :
    varVecToMatrices x v.1.1 v.1.2.1 v.1.2.2 = x v := by
  simp [varVecToMatrices_apply, v.2]

theorem varVecToMatrices_apply_of_not_mem {n b m : ℕ} (x : SylvesterVarIdx n b m → ℝ)
    {i : Fin m} {r c : Fin n}
    (h : ¬ (r ∉ intervalSet n (sliceIndex b i) (2 * b) ∧
      (r, c) ∈ unknownSliceSupport n b (sliceIndex b i))) :
    varVecToMatrices x i r c = 0 := by
  rw [varVecToMatrices_apply, dite_eq_right_iff]
  intro hc
  exact absurd hc h

theorem varVecToMatrices_mem {n b m : ℕ} (x : SylvesterVarIdx n b m → ℝ) (i : Fin m) :
    varVecToMatrices x i ∈ unknownOuterRowsSubmodule n b (sliceIndex b i) := by
  rw [mem_unknownOuterRowsSubmodule_iff, mem_unknownMatSubmodule_iff]
  refine ⟨fun r c hrc ↦ ?_, fun r hr c ↦ ?_⟩
  · simp [varVecToMatrices_apply, hrc]
  · simp [varVecToMatrices_apply, hr]

/-- Coordinate extraction inverse to `varVecToMatrices`. -/
def matricesToVarVec {n : ℕ} (b : ℕ) {m : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (v : SylvesterVarIdx n b m) : ℝ :=
  X v.1.1 v.1.2.1 v.1.2.2

@[simp, grind =] theorem matricesToVarVec_apply {n b m : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) ℝ) (v : SylvesterVarIdx n b m) :
    matricesToVarVec b X v = X v.1.1 v.1.2.1 v.1.2.2 := by rfl

theorem varVecToMatrices_matricesToVarVec {n b m : ℕ}
    {X : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i : Fin m, X i ∈ unknownOuterRowsSubmodule n b (sliceIndex b i)) :
    varVecToMatrices (matricesToVarVec b X) = X := by
  ext i r c
  rw [varVecToMatrices_apply]
  split_ifs with h
  · rfl
  · have hmem := mem_unknownOuterRowsSubmodule_iff.mp (hX i)
    by_cases hr : r ∈ intervalSet n (sliceIndex b i) (2 * b)
    · exact (hmem.2 r hr c).symm
    · exact (mem_unknownMatSubmodule_iff.mp hmem.1 r c fun hc ↦ h ⟨hr, hc⟩).symm

theorem matricesToVarVec_varVecToMatrices {n b m : ℕ} (x : SylvesterVarIdx n b m → ℝ) :
    matricesToVarVec b (varVecToMatrices x) = x := by
  ext v; simp [varVecToMatrices_apply, v.2]

/-- Explicit matrix `L` of the coupled Sylvester system `\eqref{eq:sylvester}`. -/
def sylvesterMatrix {n : ℕ} (b : ℕ) {m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SylvesterEqIdx n b m) (SylvesterVarIdx n b m) ℝ :=
  Matrix.of fun e v ↦
    let i := e.1.1
    let j := e.1.2.1
    let p := e.1.2.2.1
    let q := e.1.2.2.2
    let iv := v.1.1
    let r := v.1.2.1
    let c := v.1.2.2
    (if iv = i then (if r = p then M j q c else 0) - (if r = q then M j p c else 0) else 0) +
    (if iv = j then (if r = q then M i p c else 0) - (if r = p then M i q c else 0) else 0)

@[simp, grind =] theorem sylvesterMatrix_apply {n b m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (e : SylvesterEqIdx n b m) (v : SylvesterVarIdx n b m) :
    sylvesterMatrix b M e v =
      (if v.1.1 = e.1.1 then
        (if v.1.2.1 = e.1.2.2.1 then M e.1.2.1 e.1.2.2.2 v.1.2.2 else 0) -
        (if v.1.2.1 = e.1.2.2.2 then M e.1.2.1 e.1.2.2.1 v.1.2.2 else 0) else 0) +
      (if v.1.1 = e.1.2.1 then
        (if v.1.2.1 = e.1.2.2.2 then M e.1.1 e.1.2.2.1 v.1.2.2 else 0) -
        (if v.1.2.1 = e.1.2.2.1 then M e.1.1 e.1.2.2.2 v.1.2.2 else 0) else 0) := by rfl

/-- Right-hand side vector of the matrix system `\eqref{eq:sylvester}`. -/
def sylvesterRhsVec {n : ℕ} (b : ℕ) {m : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    SylvesterEqIdx n b m → ℝ :=
  fun e ↦ sylvesterRhs (M e.1.1) (M e.1.2.1) e.1.2.2.1 e.1.2.2.2

@[simp, grind =] theorem sylvesterRhsVec_apply {n b m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (e : SylvesterEqIdx n b m) :
    sylvesterRhsVec b M e = sylvesterRhs (M e.1.1) (M e.1.2.1) e.1.2.2.1 e.1.2.2.2 := by rfl

private lemma sum_sylvesterVarIdx_eq {n b m : ℕ} (f : Fin m × Fin n × Fin n → ℝ)
    (hf : ∀ (iv : Fin m) (r c : Fin n),
      ¬ (r ∉ intervalSet n (sliceIndex b iv.1) (2 * b) ∧
          (r, c) ∈ unknownSliceSupport n b (sliceIndex b iv.1)) →
      f (iv, r, c) = 0) :
    (∑ v : SylvesterVarIdx n b m, f v.1) =
      ∑ iv : Fin m, ∑ r : Fin n, ∑ c : Fin n, f (iv, r, c) := by
  classical
  let q : Fin m × Fin n × Fin n → Prop := fun u ↦
    u.2.1 ∉ intervalSet n (sliceIndex b u.1.1) (2 * b) ∧
      (u.2.1, u.2.2) ∈ unknownSliceSupport n b (sliceIndex b u.1.1)
  have hsub : (∑ v : SylvesterVarIdx n b m, f v.1) =
      ∑ u ∈ Finset.univ.filter q, f u :=
    (Finset.sum_subtype (Finset.univ.filter q) (fun _ ↦ by simp [q]) f).symm
  rw [hsub, Finset.sum_filter]
  have hfilt : (∑ u : Fin m × Fin n × Fin n, if q u then f u else 0) =
      ∑ u : Fin m × Fin n × Fin n, f u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases u with ⟨iv, r, c⟩
    split_ifs with h
    · rfl
    · exact (hf iv r c h).symm
  rw [hfilt, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun iv _ ↦ by rw [Fintype.sum_prod_type]

theorem sylvesterMatrix_mulVec_apply {n b m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : SylvesterVarIdx n b m → ℝ)
    (e : SylvesterEqIdx n b m) :
    (sylvesterMatrix b M *ᵥ x) e =
      sylvesterPair (M e.1.1) (M e.1.2.1)
        (varVecToMatrices x e.1.1) (varVecToMatrices x e.1.2.1) e.1.2.2.1 e.1.2.2.2 := by
  classical
  rcases e with ⟨⟨i, j, p, q⟩, hij, hpq, hsupp⟩
  let f : Fin m × Fin n × Fin n → ℝ := fun u ↦
    (if u.1 = i then
      (if u.2.1 = p then varVecToMatrices x i p u.2.2 * M j q u.2.2 else 0) -
      (if u.2.1 = q then M j p u.2.2 * varVecToMatrices x i q u.2.2 else 0) else 0) +
    (if u.1 = j then
      (if u.2.1 = q then M i p u.2.2 * varVecToMatrices x j q u.2.2 else 0) -
      (if u.2.1 = p then varVecToMatrices x j p u.2.2 * M i q u.2.2 else 0) else 0)
  have hf_val : ∀ v : SylvesterVarIdx n b m,
      sylvesterMatrix b M ⟨(i, j, p, q), hij, hpq, hsupp⟩ v * x v = f v.1 := by
    rintro ⟨⟨iv, r, c⟩, hr, hrc⟩
    dsimp only at hr hrc
    have hx_eq : varVecToMatrices x iv r c = x ⟨(iv, r, c), hr, hrc⟩ :=
      varVecToMatrices_apply_of_mem x ⟨(iv, r, c), hr, hrc⟩
    simp only [f, sylvesterMatrix_apply]
    by_cases hvi : iv = i
    · subst hvi
      have hvj : iv ≠ j := hij.ne
      simp only [hvj, ↓reduceIte, add_zero]
      by_cases hrp : r = p
      · subst hrp
        have hrq : r ≠ q := hpq.ne
        simp only [hrq, ↓reduceIte, sub_zero, hx_eq]
        ring
      · by_cases hrq : r = q
        · subst hrq
          simp only [hrp, ↓reduceIte, zero_sub, hx_eq]
          ring
        · simp [hrp, hrq]
    · by_cases hvj : iv = j
      · subst hvj
        simp only [hvi, ↓reduceIte, zero_add]
        by_cases hrp : r = p
        · subst hrp
          have hrq : r ≠ q := hpq.ne
          simp only [hrq, ↓reduceIte, zero_sub, hx_eq]
          ring
        · by_cases hrq : r = q
          · subst hrq
            simp only [hrp, ↓reduceIte, sub_zero, hx_eq]
          · simp [hrp, hrq]
      · simp [hvi, hvj]
  have hf_zero : ∀ (iv : Fin m) (r c : Fin n),
      ¬ (r ∉ intervalSet n (sliceIndex b iv.1) (2 * b) ∧
          (r, c) ∈ unknownSliceSupport n b (sliceIndex b iv.1)) →
      f (iv, r, c) = 0 := by
    intro iv r c hnot
    simp only [f]
    by_cases hvi : iv = i
    · subst hvi
      have hvj : iv ≠ j := hij.ne
      by_cases hrp : r = p
      · subst hrp
        rw [varVecToMatrices_apply_of_not_mem x hnot]
        simp [hvj, hpq.ne]
      · by_cases hrq : r = q
        · subst hrq
          rw [varVecToMatrices_apply_of_not_mem x hnot]
          simp [hvj, hrp]
        · simp [hvj, hrp, hrq]
    · by_cases hvj : iv = j
      · subst hvj
        by_cases hrp : r = p
        · subst hrp
          rw [varVecToMatrices_apply_of_not_mem x hnot]
          simp [hvi, hpq.ne]
        · by_cases hrq : r = q
          · subst hrq
            rw [varVecToMatrices_apply_of_not_mem x hnot]
            simp [hvi, hrp]
          · simp [hvi, hrp, hrq]
      · simp [hvi, hvj]
  change sylvesterMatrix b M ⟨(i, j, p, q), hij, hpq, hsupp⟩ ⬝ᵥ x = _
  rw [dotProduct]
  simp_rw [hf_val]
  rw [sum_sylvesterVarIdx_eq f hf_zero, sylvesterPair_apply]
  simp only [f]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (fun iv _ hiv ↦ by simp [hiv])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  have hj_term :
      (∑ iv : Fin m, ∑ r : Fin n, ∑ c : Fin n,
        if iv = j then
          (if r = q then M i p c * varVecToMatrices x j q c else 0) -
          (if r = p then varVecToMatrices x j p c * M i q c else 0) else 0) =
      ∑ c : Fin n, (M i p c * varVecToMatrices x j q c - varVecToMatrices x j p c * M i q c) := by
    rw [Finset.sum_eq_single j (fun iv _ hiv ↦ by simp [hiv])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp only [↓reduceIte]
    have hj1 :
        (∑ r : Fin n, ∑ c : Fin n, if r = q then M i p c * varVecToMatrices x j q c else 0) =
        ∑ c : Fin n, M i p c * varVecToMatrices x j q c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Finset.sum_ite_eq']
    have hj2 :
        (∑ r : Fin n, ∑ c : Fin n, if r = p then varVecToMatrices x j p c * M i q c else 0) =
        ∑ c : Fin n, varVecToMatrices x j p c * M i q c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Finset.sum_ite_eq']
    simp_rw [Finset.sum_sub_distrib]
    rw [hj1, hj2]
  have hi_term :
      (∑ r : Fin n, ∑ c : Fin n,
        if i = i then
          (if r = p then varVecToMatrices x i p c * M j q c else 0) -
          (if r = q then M j p c * varVecToMatrices x i q c else 0) else 0) =
      ∑ c : Fin n, (varVecToMatrices x i p c * M j q c - M j p c * varVecToMatrices x i q c) := by
    simp only [↓reduceIte]
    have hi1 :
        (∑ r : Fin n, ∑ c : Fin n, if r = p then varVecToMatrices x i p c * M j q c else 0) =
        ∑ c : Fin n, varVecToMatrices x i p c * M j q c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Finset.sum_ite_eq']
    have hi2 :
        (∑ r : Fin n, ∑ c : Fin n, if r = q then M j p c * varVecToMatrices x i q c else 0) =
        ∑ c : Fin n, M j p c * varVecToMatrices x i q c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Finset.sum_ite_eq']
    simp_rw [Finset.sum_sub_distrib]
    rw [hi1, hi2]
  rw [hi_term, hj_term, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Equivalence between the full Sylvester system `\eqref{eq:sylvester}` on outer-row matrices
and the matrix equation `sylvesterMatrix b M *ᵥ x = sylvesterRhsVec b M`. -/
theorem sylvesterEqsHold_iff_matrix_mulVec {n b m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : SylvesterVarIdx n b m → ℝ) :
    sylvesterEqsHold b M (varVecToMatrices x) ↔
      sylvesterMatrix b M *ᵥ x = sylvesterRhsVec b M := by
  constructor
  · intro h
    ext e
    rw [sylvesterMatrix_mulVec_apply, sylvesterRhsVec_apply]
    exact h e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2.2.2
  · intro h i j p q hsupp
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy p q with hpq | rfl | hqp
      · have he := congr_fun h ⟨(i, j, p, q), hij, hpq, hsupp⟩
        rwa [sylvesterMatrix_mulVec_apply, sylvesterRhsVec_apply] at he
      · rw [sylvesterPair_diag, sylvesterRhs_diag]
      · have hsupp' : (q, p) ∉ quadSuppSet n b (sliceIndex b i) (sliceIndex b j) := by
          intro hq
          apply hsupp
          simp only [mem_quadSuppSet_iff, natDist_comm] at hq ⊢
          tauto
        have he := congr_fun h ⟨(i, j, q, p), hij, hqp, hsupp'⟩
        rw [sylvesterMatrix_mulVec_apply, sylvesterRhsVec_apply] at he
        rw [sylvesterPair_skew (M i) (M j) _ _ q p, sylvesterRhs_skew (M i) (M j) q p, he]
    · simp
    · have hsupp' : (p, q) ∉ quadSuppSet n b (sliceIndex b j) (sliceIndex b i) := by
        intro hq
        apply hsupp
        simp only [mem_quadSuppSet_iff] at hq ⊢
        tauto
      rw [sylvesterPair_swap, sylvesterRhs_swap]
      simp only [Matrix.neg_apply, neg_inj]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have he := congr_fun h ⟨(j, i, p, q), hji, hpq, hsupp'⟩
        rw [sylvesterMatrix_mulVec_apply, sylvesterRhsVec_apply] at he
        exact he
      · rw [sylvesterPair_diag, sylvesterRhs_diag]
      · have hsupp'' : (q, p) ∉ quadSuppSet n b (sliceIndex b j) (sliceIndex b i) := by
          intro hq
          apply hsupp'
          simp only [mem_quadSuppSet_iff, natDist_comm] at hq ⊢
          tauto
        have he := congr_fun h ⟨(j, i, q, p), hji, hqp, hsupp''⟩
        rw [sylvesterMatrix_mulVec_apply, sylvesterRhsVec_apply] at he
        rw [sylvesterPair_skew (M j) (M i) _ _ q p, sylvesterRhs_skew (M j) (M i) q p, he]

/-- Step 3 linear expression `M₁ᵀ X₂ - M₂ᵀ X₁ - (M₁ᵀ X₂ - M₂ᵀ X₁)ᵀ` from `\eqref{eq:solve_N2nd}`. -/
def secondSylvesterPair {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M₁ᵀ * X₂ - M₂ᵀ * X₁ - (M₁ᵀ * X₂ - M₂ᵀ * X₁)ᵀ

/-- Step 3 right-hand side `M₁ᵀ M₂ - M₂ᵀ M₁`. -/
def secondSylvesterRhs {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M₁ᵀ * M₂ - M₂ᵀ * M₁

theorem secondSylvesterPair_def {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterPair M₁ M₂ X₁ X₂ = M₁ᵀ * X₂ - M₂ᵀ * X₁ - (M₁ᵀ * X₂ - M₂ᵀ * X₁)ᵀ := by rfl

theorem secondSylvesterRhs_def {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterRhs M₁ M₂ = M₁ᵀ * M₂ - M₂ᵀ * M₁ := by rfl

theorem secondSylvester_identity {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    (M₁ - X₁)ᵀ * (M₂ - X₂) - (M₂ - X₂)ᵀ * (M₁ - X₁) =
      secondSylvesterRhs M₁ M₂ - secondSylvesterPair M₁ M₂ X₁ X₂ +
        (X₁ᵀ * X₂ - X₂ᵀ * X₁) := by
  rw [secondSylvesterRhs_def, secondSylvesterPair_def]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  abel

/-- Step 3 variable index set for inner rows `r ∈ I_{k_i}(2b)` on `i ∈ I`. -/
abbrev SecondSylvesterVarIdx (n b m : ℕ) (I : Finset (Fin m)) : Type :=
  {v : Fin m × Fin n × Fin n //
    v.1 ∈ I ∧ v.2.1 ∈ intervalSet n (sliceIndex b v.1) (2 * b) ∧
    (v.2.1, v.2.2) ∈ unknownSliceSupport n b (sliceIndex b v.1)}

/-- Step 3 equation index set `(i < j in I, p < q)`. -/
abbrev SecondSylvesterEqIdx (n m : ℕ) (I : Finset (Fin m)) : Type :=
  {e : Fin m × Fin m × Fin n × Fin n //
    e.1 ∈ I ∧ e.2.1 ∈ I ∧ e.1 < e.2.1 ∧ e.2.2.1 < e.2.2.2}

/-- Step 3 equations `\eqref{eq:solve_N2nd}` for `i, j ∈ I`. -/
def secondSylvesterEqsHold {n m : ℕ} (I : Finset (Fin m))
    (M X : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, secondSylvesterPair (M i) (M j) (X i) (X j) = secondSylvesterRhs (M i) (M j)

/-- Characterization of `secondSylvesterEqsHold`. -/
@[simp] theorem secondSylvesterEqsHold_iff {n m : ℕ} (I : Finset (Fin m))
    (M X : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterEqsHold I M X ↔
      ∀ i ∈ I, ∀ j ∈ I,
        secondSylvesterPair (M i) (M j) (X i) (X j) = secondSylvesterRhs (M i) (M j) :=
  Iff.rfl

/-- Step 5 equation index set `(i, j) ∉ supp(U(l))` for slice `l : Fin n`. -/
abbrev Step5EqIdx (n b : ℕ) (l : Fin n) : Type :=
  {p : Fin n × Fin n // p ∉ unknownSliceSupport n b l.1}

/-- Step 5 linear system matrix `[A(i, k) B(j, k)]` in `\eqref{eq:system_last}`. -/
def step5Matrix {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ) (b : ℕ) (l : Fin n) :
    Matrix (Step5EqIdx n b l) (Fin r) ℝ :=
  Matrix.of fun p k ↦ A p.1.1 k * B p.1.2 k

@[simp, grind =] theorem step5Matrix_apply {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (b : ℕ) (l : Fin n) (p : Step5EqIdx n b l) (k : Fin r) :
    step5Matrix A B b l p k = A p.1.1 k * B p.1.2 k := by rfl

/-- Step 5 right-hand side vector `[M_l(i, j)]` in `\eqref{eq:system_last}`. -/
def step5RhsVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : ℕ) (l : Fin n) :
    Step5EqIdx n b l → ℝ :=
  fun p ↦ M p.1.1 p.1.2

@[simp, grind =] theorem step5RhsVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : ℕ) (l : Fin n) (p : Step5EqIdx n b l) :
    step5RhsVec M b l p = M p.1.1 p.1.2 := by rfl

/-- Exact consistency of `\eqref{eq:system_last}` for `M = cpSliceMatrix A B C l + N` with
`N ∈ unknownMatSubmodule n b l.1`. -/
theorem step5Matrix_mulVec_eq_rhs {n r b : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    {N M : Matrix (Fin n) (Fin n) ℝ} {l : Fin n}
    (hM : M = cpSliceMatrix A B C l + N) (hN : N ∈ unknownMatSubmodule n b l.1) :
    step5Matrix A B b l *ᵥ C l = step5RhsVec M b l := by
  ext p
  change step5Matrix A B b l p ⬝ᵥ C l = step5RhsVec M b l p
  rw [dotProduct, step5RhsVec_apply, hM, Matrix.add_apply, cpSliceMatrix_apply,
    mem_unknownMatSubmodule_iff.mp hN p.1.1 p.1.2 p.2, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [step5Matrix_apply]; ring

end LinearSystems

end Papers.arxiv_2102_09661
