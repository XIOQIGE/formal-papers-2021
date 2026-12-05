module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.DistributedGridAlgo

import Mathlib.Tactic

/-!
# Trace Infrastructure and Witness Definitions for Algorithm 2 Errata (`SecRef{PA}`)

This module defines the unedited Algorithm 2 pseudocode variants (`alg2Loop3Raw`, `alg2Loop4Raw`,
and `alg2Loop4WithRawLoop3`) from lines 878 and 883 of
`stubbornly.tex` along with cubical cell-incidence, signature, and
priority-queue trace lemmas supporting the Algorithm 2 counterexamples in
`Papers.arxiv-2111.09295.DistributedGridErrata`.

## Main declarations

- **Unedited Algorithm 2 pseudocode (`stubbornly.tex`, lines 878 and 883)**:
  `alg2Loop3Raw`, `alg2Loop4Raw`, and `alg2Loop4WithRawLoop3`.
- **Cubical cell-vertex, signature, and priority-queue step lemmas**:
  `mem_verts_rectHorizEdge_iff`, `mem_verts_rectVertEdge_iff`, `mem_verts_rectCell2D_iff`,
  `mem_rectComplex_and_rectVertex_mem`, `cellSignature_two_of_gt`, `cellSignature_four_of_gt`,
  `minCellByG_eq_of_lt`, `runLowerStarLoop_step1a_unpaired`, `runLowerStarLoop_step1b_unpaired`,
  and `runLowerStarLoop_step2_min`.
- **Loop 3 counterexample witness data (`2 × 2` grid)**:
  `loop3GridVal`, `loop3CounterG`, `loop3CounterG_injOn`, `l3v14`..`l3pw`, and `l3_lowerStar_iff`.

## Source correspondence

- `stubbornly.tex`, Algorithm 2 Loop 3 (line 878) and Loop 4 (line 883): `alg2Loop3Raw`,
  `alg2Loop4Raw`, and `alg2Loop4WithRawLoop3`.

## Formalization Notes

- Defines the raw pseudocode variants whose discrepancies are proved in
  `Papers.arxiv-2111.09295.DistributedGridErrata`.
-/

public section

namespace Papers.arxiv_2111_09295

section RawAlgorithm2

/-- Unedited Loop 3 pseudocode (`stubbornly.tex`, line 878), subtracting
`V_{i, j}^\cap[1, 0] \ V_{i, j}^\cap[1, 1]` instead of
`V_{i, j}^\cap[0, 1] \ V_{i, j}^\cap[1, 1]`. -/
noncomputable def alg2Loop3Raw (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0, j => alg2VertOverlapNbhd01 G g 0 j
  | i + 1, j =>
      (alg2Loop3Raw G g i j ∪ alg2VertOverlapNbhd01 G g (i + 1) j) \
        (alg2CornerOverlapNbhd10 G g i j \ alg2CornerOverlapNbhd11 G g i j)

/-- Unedited Loop 4 pseudocode (`stubbornly.tex`, line 883), indexing `V'_{m, j}` instead of the
accumulated `V'_j`. -/
noncomputable def alg2Loop4Raw (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0 => alg2Loop1 G g (G.m - 1) 0
  | j + 1 =>
      (alg2Loop1 G g (G.m - 1) j ∪ alg2Loop1 G g (G.m - 1) (j + 1)) \
        (alg2Loop2 G g (G.m - 1) j \ alg2Loop3 G g (G.m - 1) j)

/-- Loop 4 fed by the unedited Loop 3 output `alg2Loop3Raw`. -/
noncomputable def alg2Loop4WithRawLoop3 (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    ℕ → Set (CubicalCellPair (ℕ ⊕ ℕ))
  | 0 => alg2Loop1 G g (G.m - 1) 0
  | j + 1 =>
      (alg2Loop4WithRawLoop3 G g j ∪ alg2Loop1 G g (G.m - 1) (j + 1)) \
        (alg2Loop2 G g (G.m - 1) j \ alg2Loop3Raw G g (G.m - 1) j)

/-- Base case of `alg2Loop3Raw`. -/
theorem alg2Loop3Raw_zero (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (j : ℕ) :
    alg2Loop3Raw G g 0 j = alg2VertOverlapNbhd01 G g 0 j := by rfl

/-- Step case of `alg2Loop3Raw`. -/
theorem alg2Loop3Raw_succ (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (i j : ℕ) :
    alg2Loop3Raw G g (i + 1) j =
      (alg2Loop3Raw G g i j ∪ alg2VertOverlapNbhd01 G g (i + 1) j) \
        (alg2CornerOverlapNbhd10 G g i j \ alg2CornerOverlapNbhd11 G g i j) := by rfl

/-- Base case of `alg2Loop4Raw`. -/
theorem alg2Loop4Raw_zero (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    alg2Loop4Raw G g 0 = alg2Loop1 G g (G.m - 1) 0 := by rfl

/-- Step case of `alg2Loop4Raw`. -/
theorem alg2Loop4Raw_succ (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (j : ℕ) :
    alg2Loop4Raw G g (j + 1) =
      (alg2Loop1 G g (G.m - 1) j ∪ alg2Loop1 G g (G.m - 1) (j + 1)) \
        (alg2Loop2 G g (G.m - 1) j \ alg2Loop3 G g (G.m - 1) j) := by rfl

/-- Base case of `alg2Loop4WithRawLoop3`. -/
theorem alg2Loop4WithRawLoop3_zero (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) :
    alg2Loop4WithRawLoop3 G g 0 = alg2Loop1 G g (G.m - 1) 0 := by rfl

/-- Step case of `alg2Loop4WithRawLoop3`. -/
theorem alg2Loop4WithRawLoop3_succ (G : GridSubdivision) (g : (ℕ ⊕ ℕ → Bool) → ℝ) (j : ℕ) :
    alg2Loop4WithRawLoop3 G g (j + 1) =
      (alg2Loop4WithRawLoop3 G g j ∪ alg2Loop1 G g (G.m - 1) (j + 1)) \
        (alg2Loop2 G g (G.m - 1) j \ alg2Loop3Raw G g (G.m - 1) j) := by rfl

end RawAlgorithm2

section GridTraceInfrastructure

/-- Vertex membership characterization for a horizontal grid `1`-cell `rectHorizEdge i j`. -/
theorem mem_verts_rectHorizEdge_iff (i j : ℕ) (v : ℕ ⊕ ℕ → Bool) :
    v ∈ (rectHorizEdge i j).verts ↔ v = rectVertex i j ∨ v = rectVertex (i + 1) j := by
  rw [rectHorizEdge_def, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq,
    mem_verts_pathEdge_iff, Subcube.verts_vertex, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1 | h1, h2⟩ <;> [left; right] <;> ext z <;> cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (funext fun k ↦ rectVertex_inl i j k),
        funext fun k ↦ rectVertex_inr i j k⟩
    · exact ⟨Or.inr (funext fun k ↦ rectVertex_inl (i + 1) j k),
        funext fun k ↦ rectVertex_inr (i + 1) j k⟩

/-- Vertex membership characterization for a vertical grid `1`-cell `rectVertEdge i j`. -/
theorem mem_verts_rectVertEdge_iff (i j : ℕ) (v : ℕ ⊕ ℕ → Bool) :
    v ∈ (rectVertEdge i j).verts ↔ v = rectVertex i j ∨ v = rectVertex i (j + 1) := by
  rw [rectVertEdge_def, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq,
    Subcube.verts_vertex, Set.mem_singleton_iff, mem_verts_pathEdge_iff]
  constructor
  · rintro ⟨h1, h2 | h2⟩ <;> [left; right] <;> ext z <;> cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
  · rintro (rfl | rfl)
    · exact ⟨funext fun k ↦ rectVertex_inl i j k,
        Or.inl (funext fun k ↦ rectVertex_inr i j k)⟩
    · exact ⟨funext fun k ↦ rectVertex_inl i (j + 1) k,
        Or.inr (funext fun k ↦ rectVertex_inr i (j + 1) k)⟩

/-- Vertex membership characterization for a unit `2`-cell `rectCell2D i j`. -/
theorem mem_verts_rectCell2D_iff (i j : ℕ) (v : ℕ ⊕ ℕ → Bool) :
    v ∈ (rectCell2D i j).verts ↔
      v = rectVertex i j ∨ v = rectVertex (i + 1) j ∨
        v = rectVertex i (j + 1) ∨ v = rectVertex (i + 1) (j + 1) := by
  rw [rectCell2D_def, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq,
    mem_verts_pathEdge_iff, mem_verts_pathEdge_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · left; ext z; cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
    · right; right; left; ext z; cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
    · right; left; ext z; cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
    · right; right; right; ext z; cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl (funext fun k ↦ rectVertex_inl i j k),
        Or.inl (funext fun k ↦ rectVertex_inr i j k)⟩
    · exact ⟨Or.inr (funext fun k ↦ rectVertex_inl (i + 1) j k),
        Or.inl (funext fun k ↦ rectVertex_inr (i + 1) j k)⟩
    · exact ⟨Or.inl (funext fun k ↦ rectVertex_inl i (j + 1) k),
        Or.inr (funext fun k ↦ rectVertex_inr i (j + 1) k)⟩
    · exact ⟨Or.inr (funext fun k ↦ rectVertex_inl (i + 1) (j + 1) k),
        Or.inr (funext fun k ↦ rectVertex_inr (i + 1) (j + 1) k)⟩

/-- Every horizontal edge `rectHorizEdge i j` is finite-dimensional. -/
theorem rectHorizEdge_isFiniteDim (i j : ℕ) : (rectHorizEdge i j).IsFiniteDim := by
  rw [rectHorizEdge_def, Subcube.isFiniteDim_sumEquivProd_iff, OrderIso.apply_symm_apply]
  exact ⟨pathEdge_isFiniteDim i, Subcube.isFiniteDim_vertex _⟩

/-- Every vertical edge `rectVertEdge i j` is finite-dimensional. -/
theorem rectVertEdge_isFiniteDim (i j : ℕ) : (rectVertEdge i j).IsFiniteDim := by
  rw [rectVertEdge_def, Subcube.isFiniteDim_sumEquivProd_iff, OrderIso.apply_symm_apply]
  exact ⟨Subcube.isFiniteDim_vertex _, pathEdge_isFiniteDim j⟩

/-- `rectHorizEdge i j` is the bottom face of `rectCell2D i j`. -/
theorem rectHorizEdge_le_rectCell2D_bottom (i j : ℕ) :
    rectHorizEdge i j ≤ rectCell2D i j :=
  Subcube.le_iff_verts_subset.mpr fun _ hv ↦ by
    rcases (mem_verts_rectHorizEdge_iff i j _).mp hv with rfl | rfl <;>
      exact (mem_verts_rectCell2D_iff i j _).mpr (by tauto)

/-- `rectHorizEdge i (j + 1)` is the top face of `rectCell2D i j`. -/
theorem rectHorizEdge_le_rectCell2D_top (i j : ℕ) :
    rectHorizEdge i (j + 1) ≤ rectCell2D i j :=
  Subcube.le_iff_verts_subset.mpr fun _ hv ↦ by
    rcases (mem_verts_rectHorizEdge_iff i (j + 1) _).mp hv with rfl | rfl <;>
      exact (mem_verts_rectCell2D_iff i j _).mpr (by tauto)

/-- `rectVertEdge i j` is the left face of `rectCell2D i j`. -/
theorem rectVertEdge_le_rectCell2D_left (i j : ℕ) :
    rectVertEdge i j ≤ rectCell2D i j :=
  Subcube.le_iff_verts_subset.mpr fun _ hv ↦ by
    rcases (mem_verts_rectVertEdge_iff i j _).mp hv with rfl | rfl <;>
      exact (mem_verts_rectCell2D_iff i j _).mpr (by tauto)

/-- `rectVertEdge (i + 1) j` is the right face of `rectCell2D i j`. -/
theorem rectVertEdge_le_rectCell2D_right (i j : ℕ) :
    rectVertEdge (i + 1) j ≤ rectCell2D i j :=
  Subcube.le_iff_verts_subset.mpr fun _ hv ↦ by
    rcases (mem_verts_rectVertEdge_iff (i + 1) j _).mp hv with rfl | rfl <;>
      exact (mem_verts_rectCell2D_iff i j _).mpr (by tauto)

/-- Non-face witness from a vertex belonging to `σ` and missing from `τ`. -/
theorem not_le_of_vert_mem_notMem {ι : Type*} {σ τ : Subcube ι} {v : ι → Bool}
    (hvσ : v ∈ σ.verts) (hvτ : v ∉ τ.verts) : ¬ σ ≤ τ := fun hle ↦
  hvτ (Subcube.le_iff_verts_subset.mp hle hvσ)

/-- Dimension inequality implies cell inequality. -/
theorem ne_of_dim_ne {ι : Type*} {a b : Subcube ι} (h : a.dim ≠ b.dim) : a ≠ b :=
  fun heq ↦ h (congrArg Subcube.dim heq)

/-- Exact classification of all cells in `rectComplex a d e f` incident to `rectVertex x y`. -/
theorem mem_rectComplex_and_rectVertex_mem {a d e f x y : ℕ}
    (ha : a ≤ x) (hd : x ≤ d) (he : e ≤ y) (hf : y ≤ f) {σ : Subcube (ℕ ⊕ ℕ)} :
    (σ ∈ rectComplex a d e f ∧ rectVertex x y ∈ σ.verts) ↔
      σ = Subcube.vertex (rectVertex x y) ∨
      (x < d ∧ σ = rectHorizEdge x y) ∨
      (a < x ∧ σ = rectHorizEdge (x - 1) y) ∨
      (y < f ∧ σ = rectVertEdge x y) ∨
      (e < y ∧ σ = rectVertEdge x (y - 1)) ∨
      (x < d ∧ y < f ∧ σ = rectCell2D x y) ∨
      (a < x ∧ y < f ∧ σ = rectCell2D (x - 1) y) ∨
      (x < d ∧ e < y ∧ σ = rectCell2D x (y - 1)) ∨
      (a < x ∧ e < y ∧ σ = rectCell2D (x - 1) (y - 1)) := by
  have hσeq : σ = Subcube.sumEquivProd.symm
      ((Subcube.sumEquivProd σ).1, (Subcube.sumEquivProd σ).2) :=
    (Subcube.sumEquivProd.symm_apply_apply σ).symm
  have hpt : ∀ x₀ y₀, Subcube.vertex (rectVertex x₀ y₀) =
      Subcube.sumEquivProd.symm
        (Subcube.vertex (pathVertex x₀), Subcube.vertex (pathVertex y₀)) :=
    fun x₀ y₀ ↦ by rw [rectVertex_def, vertex_sumElim_eq_sumEquivProd_symm]
  constructor
  · rintro ⟨hmem, hv⟩
    rw [mem_rectComplex_iff, mem_pathComplex_iff, mem_pathComplex_iff] at hmem
    rw [hσeq, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq] at hv
    have hx_eq : rectVertex x y ∘ Sum.inl = pathVertex x := funext fun k ↦ rectVertex_inl x y k
    have hy_eq : rectVertex x y ∘ Sum.inr = pathVertex y := funext fun k ↦ rectVertex_inr x y k
    have hv' : pathVertex x ∈ (Subcube.sumEquivProd σ).1.verts ∧
        pathVertex y ∈ (Subcube.sumEquivProd σ).2.verts :=
      ⟨hx_eq ▸ hv.1, hy_eq ▸ hv.2⟩
    rcases hmem.1 with ⟨i, hai, hid, h1⟩ | ⟨i, hai, hid, h1⟩ <;>
      rcases hmem.2 with ⟨j, hej, hjf, h2⟩ | ⟨j, hej, hjf, h2⟩
    · rw [h1, Subcube.verts_vertex, Set.mem_singleton_iff, pathVertex_inj_iff] at hv'
      rw [h2, Subcube.verts_vertex, Set.mem_singleton_iff, pathVertex_inj_iff] at hv'
      obtain rfl : i = x := hv'.1.symm; obtain rfl : j = y := hv'.2.symm
      left; rw [hσeq, h1, h2, ← hpt]
    · rw [h1, Subcube.verts_vertex, Set.mem_singleton_iff, pathVertex_inj_iff] at hv'
      rw [h2, mem_verts_pathEdge_iff, pathVertex_inj_iff, pathVertex_inj_iff] at hv'
      obtain rfl : i = x := hv'.1.symm
      rcases hv'.2 with hyj | hyj
      · obtain rfl : j = y := hyj.symm
        right; right; right; left; exact ⟨hjf, by rw [hσeq, h1, h2, ← rectVertEdge_def]⟩
      · obtain rfl : j = y - 1 := by omega
        right; right; right; right; left
        exact ⟨by omega, by rw [hσeq, h1, h2, ← rectVertEdge_def]⟩
    · rw [h1, mem_verts_pathEdge_iff, pathVertex_inj_iff, pathVertex_inj_iff] at hv'
      rw [h2, Subcube.verts_vertex, Set.mem_singleton_iff, pathVertex_inj_iff] at hv'
      obtain rfl : j = y := hv'.2.symm
      rcases hv'.1 with hxi | hxi
      · obtain rfl : i = x := hxi.symm
        right; left; exact ⟨hid, by rw [hσeq, h1, h2, ← rectHorizEdge_def]⟩
      · obtain rfl : i = x - 1 := by omega
        right; right; left; exact ⟨by omega, by rw [hσeq, h1, h2, ← rectHorizEdge_def]⟩
    · rw [h1, mem_verts_pathEdge_iff, pathVertex_inj_iff, pathVertex_inj_iff] at hv'
      rw [h2, mem_verts_pathEdge_iff, pathVertex_inj_iff, pathVertex_inj_iff] at hv'
      rcases hv'.1 with hxi | hxi <;> rcases hv'.2 with hyj | hyj
      · obtain rfl : i = x := hxi.symm; obtain rfl : j = y := hyj.symm
        right; right; right; right; right; left
        exact ⟨hid, hjf, by rw [hσeq, h1, h2, ← rectCell2D_def]⟩
      · obtain rfl : i = x := hxi.symm; obtain rfl : j = y - 1 := by omega
        right; right; right; right; right; right; right; left
        exact ⟨hid, by omega, by rw [hσeq, h1, h2, ← rectCell2D_def]⟩
      · obtain rfl : i = x - 1 := by omega
        obtain rfl : j = y := hyj.symm
        right; right; right; right; right; right; left
        exact ⟨by omega, hjf, by rw [hσeq, h1, h2, ← rectCell2D_def]⟩
      · obtain rfl : i = x - 1 := by omega
        obtain rfl : j = y - 1 := by omega
        right; right; right; right; right; right; right; right
        exact ⟨by omega, by omega, by rw [hσeq, h1, h2, ← rectCell2D_def]⟩
  · rintro (rfl | ⟨hxd, rfl⟩ | ⟨hax, rfl⟩ | ⟨hyf, rfl⟩ | ⟨hey, rfl⟩ | ⟨hxd, hyf, rfl⟩ |
      ⟨hax, hyf, rfl⟩ | ⟨hxd, hey, rfl⟩ | ⟨hax, hey, rfl⟩)
    · refine ⟨?_, by simp⟩
      rw [hpt, sumEquivProd_symm_mem_rectComplex_iff, mem_pathComplex_iff, mem_pathComplex_iff]
      exact ⟨Or.inl ⟨x, ha, hd, rfl⟩, Or.inl ⟨y, he, hf, rfl⟩⟩
    · refine ⟨?_, (mem_verts_rectHorizEdge_iff x y _).mpr (Or.inl rfl)⟩
      rw [rectHorizEdge_def, sumEquivProd_symm_mem_rectComplex_iff, mem_pathComplex_iff,
        mem_pathComplex_iff]
      exact ⟨Or.inr ⟨x, ha, hxd, rfl⟩, Or.inl ⟨y, he, hf, rfl⟩⟩
    · refine ⟨?_, (mem_verts_rectHorizEdge_iff (x - 1) y _).mpr
        (Or.inr (by rw [Nat.sub_add_cancel (by omega : 1 ≤ x)]))⟩
      rw [rectHorizEdge_def, sumEquivProd_symm_mem_rectComplex_iff, mem_pathComplex_iff,
        mem_pathComplex_iff]
      exact ⟨Or.inr ⟨x - 1, by omega, by omega, rfl⟩, Or.inl ⟨y, he, hf, rfl⟩⟩
    · refine ⟨?_, (mem_verts_rectVertEdge_iff x y _).mpr (Or.inl rfl)⟩
      rw [rectVertEdge_def, sumEquivProd_symm_mem_rectComplex_iff, mem_pathComplex_iff,
        mem_pathComplex_iff]
      exact ⟨Or.inl ⟨x, ha, hd, rfl⟩, Or.inr ⟨y, he, hyf, rfl⟩⟩
    · refine ⟨?_, (mem_verts_rectVertEdge_iff x (y - 1) _).mpr
        (Or.inr (by rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]))⟩
      rw [rectVertEdge_def, sumEquivProd_symm_mem_rectComplex_iff, mem_pathComplex_iff,
        mem_pathComplex_iff]
      exact ⟨Or.inl ⟨x, ha, hd, rfl⟩, Or.inr ⟨y - 1, by omega, by omega, rfl⟩⟩
    · exact ⟨rectCell2D_mem_rectComplex_iff.mpr ⟨⟨ha, hxd⟩, ⟨he, hyf⟩⟩,
        (mem_verts_rectCell2D_iff x y _).mpr (Or.inl rfl)⟩
    · refine ⟨rectCell2D_mem_rectComplex_iff.mpr ⟨⟨by omega, by omega⟩, ⟨he, hyf⟩⟩, ?_⟩
      exact (mem_verts_rectCell2D_iff (x - 1) y _).mpr
        (Or.inr (Or.inl (by rw [Nat.sub_add_cancel (by omega : 1 ≤ x)])))
    · refine ⟨rectCell2D_mem_rectComplex_iff.mpr ⟨⟨ha, hxd⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      exact (mem_verts_rectCell2D_iff x (y - 1) _).mpr
        (Or.inr (Or.inr (Or.inl (by rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]))))
    · refine ⟨rectCell2D_mem_rectComplex_iff.mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      exact (mem_verts_rectCell2D_iff (x - 1) (y - 1) _).mpr
        (Or.inr (Or.inr (Or.inr
          (by rw [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y)]))))

/-- Explicit descending list computation for `cellSignature g c`. -/
theorem cellSignature_eq_of_list {ι : Type*} {g : (ι → Bool) → ℝ} {c : Subcube ι}
    (hfin : c.IsFiniteDim) {l : List ℝ} (hdec : l.Pairwise (· > ·))
    (hmem : ∀ r : ℝ, r ∈ l ↔ ∃ v ∈ c.verts, g v = r) :
    cellSignature g c = l := by
  classical
  let instV : Fintype c.verts := (verts_finite_of_isFiniteDim hfin).fintype
  rw [cellSignature_of_isFiniteDim g hfin instV]
  have himg : (@Set.toFinset _ c.verts instV).image g = l.toFinset := by
    ext r
    simp only [Finset.mem_image, @Set.mem_toFinset _ _ instV, List.mem_toFinset]
    exact (hmem r).symm
  rw [himg]
  exact (List.toFinset_sort (· ≥ ·) (hdec.imp ne_of_gt)).mpr (hdec.imp le_of_lt)

/-- Two-vertex signature formula `cellSignature g c = [g v₁, g v₂]` when `g v₂ < g v₁`. -/
theorem cellSignature_two_of_gt {ι : Type*} {g : (ι → Bool) → ℝ} {c : Subcube ι}
    (hfin : c.IsFiniteDim) {v₁ v₂ : ι → Bool}
    (hverts : ∀ v, v ∈ c.verts ↔ v = v₁ ∨ v = v₂) (hgt : g v₂ < g v₁) :
    cellSignature g c = [g v₁, g v₂] :=
  cellSignature_eq_of_list hfin
    (List.pairwise_cons.mpr ⟨fun _ hr ↦ (List.mem_singleton.mp hr).symm ▸ hgt,
      List.pairwise_singleton _ _⟩)
    fun r ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨v₁, (hverts v₁).mpr (Or.inl rfl), rfl⟩
        · exact ⟨v₂, (hverts v₂).mpr (Or.inr rfl), rfl⟩
      · rintro ⟨z, hz, rfl⟩; rcases (hverts z).mp hz with rfl | rfl <;> tauto

/-- Four-vertex signature formula when `g v₄ < g v₃ < g v₂ < g v₁`. -/
theorem cellSignature_four_of_gt {ι : Type*} {g : (ι → Bool) → ℝ} {c : Subcube ι}
    (hfin : c.IsFiniteDim) {v₁ v₂ v₃ v₄ : ι → Bool}
    (hverts : ∀ v, v ∈ c.verts ↔ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (h12 : g v₂ < g v₁) (h23 : g v₃ < g v₂) (h34 : g v₄ < g v₃) :
    cellSignature g c = [g v₁, g v₂, g v₃, g v₄] := by
  refine cellSignature_eq_of_list hfin ?_ fun r ↦ ?_
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
      List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl <;> linarith
    · rcases hr with rfl | rfl <;> linarith
    · subst hr; linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨v₁, (hverts v₁).mpr (Or.inl rfl), rfl⟩
      · exact ⟨v₂, (hverts v₂).mpr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨v₃, (hverts v₃).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨v₄, (hverts v₄).mpr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    · rintro ⟨z, hz, rfl⟩; rcases (hverts z).mp hz with rfl | rfl | rfl | rfl <;> tauto

private theorem lex_not_symm : ∀ l₁ l₂ : List ℝ, List.Lex (· < ·) l₁ l₂ → ¬ List.Lex (· < ·) l₂ l₁
  | [], _, _, h₂ => by cases h₂
  | _ :: _, [], h₁, _ => by cases h₁
  | _ :: xs, _ :: ys, h₁, h₂ => by
      cases h₁ with
      | rel hxy => cases h₂ with | rel hyx => linarith | cons => linarith
      | cons hxs =>
        cases h₂ with | rel hyx => linarith | cons hys => exact lex_not_symm xs ys hxs hys

private theorem lex_ne : ∀ l₁ l₂ : List ℝ, List.Lex (· < ·) l₁ l₂ → l₁ ≠ l₂
  | [], _, h => by cases h; exact (List.cons_ne_nil _ _).symm
  | _ :: _, [], h => by cases h
  | x :: xs, _ :: ys, h => fun hq ↦ by
      rcases List.cons.inj hq with ⟨rfl, rfl⟩
      cases h with
      | rel hxx => exact lt_irrefl x hxx
      | cons hxs => exact lex_ne xs xs hxs rfl

/-- Minimum cell selection criterion for `minCellByG` on any finite nonempty set `S`. -/
theorem minCellByG_eq_of_lt {ι : Type*} (g : (ι → Bool) → ℝ)
    {S : Finset (Subcube ι)} (hne : S.Nonempty) {a : Subcube ι} (ha : a ∈ S)
    (hlt : ∀ b ∈ S, b ≠ a → List.Lex (· < ·) (cellSignature g a) (cellSignature g b)) :
    minCellByG g S hne = a := by
  by_contra hne_a
  have h1 := hlt _ (minCellByG_mem (g := g) hne) hne_a
  rcases minCellByG_min (g := g) hne ha with hbad | heq
  · exact lex_not_symm _ _ h1 hbad
  · exact lex_ne _ _ h1 heq.symm

/-- Priority-queue Step 1a specialization when `unpairedFacesIn L used τ = {σ}`. -/
theorem runLowerStarLoop_step1a_unpaired {ι : Type*} [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used) (hpq1 : pqOne.Nonempty)
    {τ σ : Subcube ι} (hmin : minCellByG g pqOne hpq1 = τ)
    (hunp : unpairedFacesIn L used τ = {σ}) (hle : σ ≤ τ) (hdim : τ.dim = σ.dim + 1)
    {used' pqOne'' pqZero' : Finset (Subcube ι)} {paired' : Finset (CubicalCellPair ι)}
    (hu : used' = insert σ (insert τ used))
    (hp1 : pqOne'' = ((pqOne.erase τ).erase σ) ∪ readyCofacesIn L used' σ ∪
      readyCofacesIn L used' τ)
    (hp0 : pqZero' = pqZero.erase σ)
    (hpa : paired' = insert ⟨σ, τ, hle, hdim⟩ paired) :
    runLowerStarLoop g L used pqOne pqZero paired crit =
      runLowerStarLoop g L used' pqOne'' pqZero' paired' crit := by
  classical
  have hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card = 1 := by
    rw [hmin, hunp, Finset.card_singleton]
  have hσeq : Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) = σ := by
    have hm : Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ∈
        unpairedFacesIn L used (minCellByG g pqOne hpq1) :=
      Classical.choose_spec (Finset.card_pos.mp (hcard ▸ Nat.one_pos))
    have hm' : Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ∈
        unpairedFacesIn L used τ := hmin ▸ hm
    rwa [hunp, Finset.mem_singleton] at hm'
  have hpair : Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ≤
      minCellByG g pqOne hpq1 ∧ (minCellByG g pqOne hpq1).dim =
      (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))).dim + 1 :=
    hσeq.symm ▸ hmin.symm ▸ ⟨hle, hdim⟩
  rw [runLowerStarLoop_eq_step1a g L used pqOne pqZero paired crit hsub hpq1 hcard hpair]
  have hsubst : ∀ {u₁ u₂ p1₁ p1₂ p0₁ p0₂ : Finset (Subcube ι)}
      {pa₁ pa₂ : Finset (CubicalCellPair ι)},
      u₁ = u₂ → p1₁ = p1₂ → p0₁ = p0₂ → pa₁ = pa₂ →
      runLowerStarLoop g L u₁ p1₁ p0₁ pa₁ crit =
        runLowerStarLoop g L u₂ p1₂ p0₂ pa₂ crit := by
    intro u₁ u₂ p1₁ p1₂ p0₁ p0₂ pa₁ pa₂ ha hb hc hd; subst ha hb hc hd; rfl
  refine hsubst (by rw [hu, hσeq, hmin]) (by rw [hp1, hu, hσeq, hmin]) (by rw [hp0, hσeq]) ?_
  rw [hpa]
  congr 1
  ext1 <;> [exact hσeq; exact hmin]

/-- Priority-queue Step 1b specialization when `(unpairedFacesIn L used τ).card ≠ 1`. -/
theorem runLowerStarLoop_step1b_unpaired {ι : Type*} [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used) (hpq1 : pqOne.Nonempty)
    {τ : Subcube ι} (hmin : minCellByG g pqOne hpq1 = τ)
    (hunp : (unpairedFacesIn L used τ).card ≠ 1) :
    runLowerStarLoop g L used pqOne pqZero paired crit =
      runLowerStarLoop g L used (pqOne.erase τ) (insert τ pqZero) paired crit := by
  classical
  have hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card ≠ 1 := by rwa [hmin]
  rw [runLowerStarLoop_eq_step1b g L used pqOne pqZero paired crit hsub hpq1 hcard, hmin]

/-- Priority-queue Step 2 specialization when `pqOne` is empty and `minCellByG g pqZero = δ`. -/
theorem runLowerStarLoop_step2_min {ι : Type*} [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used)
    (hpq1 : ¬ pqOne.Nonempty) (hpq0 : pqZero.Nonempty)
    {δ : Subcube ι} (hmin : minCellByG g pqZero hpq0 = δ) :
    runLowerStarLoop g L used pqOne pqZero paired crit =
      runLowerStarLoop g L (insert δ used) (readyCofacesIn L (insert δ used) δ)
        (pqZero.erase δ) paired (insert δ crit) := by
  classical
  rw [runLowerStarLoop_eq_step2 g L used pqOne pqZero paired crit hsub hpq1 hpq0, hmin]

/-- Decodable horizontal coordinate on vertices in `[0, 6] × [0, 9]`. -/
def coordX6 (v : ℕ ⊕ ℕ → Bool) : ℕ :=
  (Finset.range 6).sum fun k ↦ if v (Sum.inl k) then 1 else 0

/-- Decodable vertical coordinate on vertices in `[0, 6] × [0, 9]`. -/
def coordY9 (v : ℕ ⊕ ℕ → Bool) : ℕ :=
  (Finset.range 9).sum fun k ↦ if v (Sum.inr k) then 1 else 0

private theorem sum_range_decide_lt {n x : ℕ} (hx : x ≤ n) :
    ((Finset.range n).sum fun k ↦ if decide (k < x) then (1 : ℕ) else 0) = x := by
  have hf : (Finset.range n).filter (fun k ↦ k < x) = Finset.range x := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hk ↦ ⟨by omega, hk⟩⟩
  calc ((Finset.range n).sum fun k ↦ if decide (k < x) then (1 : ℕ) else 0)
      = ((Finset.range n).filter (fun k ↦ k < x)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]; simp
    _ = (Finset.range x).card := by rw [hf]
    _ = x := Finset.card_range x

/-- Recovery of `x` from `coordX6 (rectVertex x y)` for `x ≤ 6`. -/
theorem coordX6_rectVertex {x y : ℕ} (hx : x ≤ 6) : coordX6 (rectVertex x y) = x := by
  simp only [coordX6, rectVertex_inl]; exact sum_range_decide_lt hx

/-- Recovery of `y` from `coordY9 (rectVertex x y)` for `y ≤ 9`. -/
theorem coordY9_rectVertex {x y : ℕ} (hy : y ≤ 9) : coordY9 (rectVertex x y) = y := by
  simp only [coordY9, rectVertex_inr]; exact sum_range_decide_lt hy

end GridTraceInfrastructure

section Loop3WitnessData

/-- Natural-number lookup table for the `2 × 2` Loop 3 counterexample grayscale values. -/
def loop3GridValNat (x y : ℕ) : ℕ :=
  if x = 1 ∧ y = 4 then 100
  else if x = 1 ∧ y = 5 then 1
  else if x = 0 ∧ y = 4 then 2
  else if x = 0 ∧ y = 3 then 3
  else if x = 0 ∧ y = 5 then 4
  else if x = 1 ∧ y = 3 then 5
  else if x = 2 ∧ y = 4 then 6
  else if x = 2 ∧ y = 3 then 7
  else if x = 2 ∧ y = 5 then 8
  else 1000 + x + 10 * y

/-- Integer-grid grayscale lookup function for the `2 × 2` Loop 3 counterexample. -/
noncomputable def loop3GridVal (x y : ℕ) : ℝ :=
  (loop3GridValNat x y : ℝ)

/-- Ambient vertex grayscale function for the `2 × 2` Loop 3 counterexample. -/
noncomputable def loop3CounterG (v : ℕ ⊕ ℕ → Bool) : ℝ :=
  loop3GridVal (coordX6 v) (coordY9 v)

/-- Evaluation of `loop3CounterG` on grid vertices in `[0, 6] × [0, 9]`. -/
theorem loop3CounterG_rectVertex {x y : ℕ} (hx : x ≤ 6) (hy : y ≤ 9) :
    loop3CounterG (rectVertex x y) = loop3GridVal x y := by
  rw [loop3CounterG, coordX6_rectVertex hx, coordY9_rectVertex hy]

private theorem loop3GridValNat_outside {x y : ℕ} (h : 2 < x ∨ y < 3 ∨ 5 < y) :
    loop3GridValNat x y = 1000 + x + 10 * y := by
  rw [loop3GridValNat]
  iterate 9 rw [ite_eq_right (by omega)]

private theorem loop3GridValNat_inside_le :
    ∀ x y : Fin 3, loop3GridValNat x.1 (y.1 + 3) ≤ 100 := by decide

private theorem loop3GridValNat_inside_inj :
    ∀ x₁ y₁ x₂ y₂ : Fin 3,
      loop3GridValNat x₁.1 (y₁.1 + 3) = loop3GridValNat x₂.1 (y₂.1 + 3) →
      x₁.1 = x₂.1 ∧ y₁.1 = y₂.1 := by decide

/-- Injectivity of `loop3CounterG` on the vertices of `[0, 6] × [0, 6]`. -/
theorem loop3CounterG_injOn :
    Set.InjOn loop3CounterG (rectComplex 0 6 0 6).vertexSet := by
  intro u hu v hv huv
  obtain ⟨x₁, y₁, _, hx₁, _, hy₁, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hu
  obtain ⟨x₂, y₂, _, hx₂, _, hy₂, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hv
  rw [loop3CounterG_rectVertex hx₁ (by omega), loop3CounterG_rectVertex hx₂ (by omega),
    loop3GridVal, loop3GridVal] at huv
  have hnat : loop3GridValNat x₁ y₁ = loop3GridValNat x₂ y₂ := Nat.cast_injective huv
  have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
    by_cases h1 : x₁ ≤ 2 ∧ 3 ≤ y₁ ∧ y₁ ≤ 5 <;> by_cases h2 : x₂ ≤ 2 ∧ 3 ≤ y₂ ∧ y₂ ≤ 5
    · have h1y : y₁ - 3 < 3 := by omega
      have h2y : y₂ - 3 < 3 := by omega
      have hnat' : loop3GridValNat x₁ (y₁ - 3 + 3) = loop3GridValNat x₂ (y₂ - 3 + 3) := by
        simpa [Nat.sub_add_cancel h1.2.1, Nat.sub_add_cancel h2.2.1] using hnat
      have hres := loop3GridValNat_inside_inj ⟨x₁, by omega⟩ ⟨y₁ - 3, h1y⟩
        ⟨x₂, by omega⟩ ⟨y₂ - 3, h2y⟩ hnat'
      dsimp only at hres
      exact ⟨hres.1, by omega⟩
    · have hle := loop3GridValNat_inside_le ⟨x₁, by omega⟩ ⟨y₁ - 3, by omega⟩
      dsimp only at hle
      rw [Nat.sub_add_cancel h1.2.1] at hle
      rw [loop3GridValNat_outside (x := x₂) (y := y₂) (by omega)] at hnat
      omega
    · have hle := loop3GridValNat_inside_le ⟨x₂, by omega⟩ ⟨y₂ - 3, by omega⟩
      dsimp only at hle
      rw [Nat.sub_add_cancel h2.2.1] at hle
      rw [loop3GridValNat_outside (x := x₁) (y := y₁) (by omega)] at hnat
      omega
    · rw [loop3GridValNat_outside (x := x₁) (y := y₁) (by omega),
        loop3GridValNat_outside (x := x₂) (y := y₂) (by omega)] at hnat
      omega
  rw [hxy.1, hxy.2]

/-- Central witness vertex `(1, 4)` for the Loop 3 counterexample. -/
def l3v14 : Subcube (ℕ ⊕ ℕ) := Subcube.vertex (rectVertex 1 4)
/-- Upper vertical edge `{1} × [4, 5]` incident to `(1, 4)`. -/
def l3eU : Subcube (ℕ ⊕ ℕ) := rectVertEdge 1 4
/-- Left horizontal edge `[0, 1] × {4}` incident to `(1, 4)`. -/
def l3eL : Subcube (ℕ ⊕ ℕ) := rectHorizEdge 0 4
/-- Lower vertical edge `{1} × [3, 4]` incident to `(1, 4)`. -/
def l3eD : Subcube (ℕ ⊕ ℕ) := rectVertEdge 1 3
/-- Right horizontal edge `[1, 2] × {4}` incident to `(1, 4)`. -/
def l3eR : Subcube (ℕ ⊕ ℕ) := rectHorizEdge 1 4
/-- Upper-right `2`-cell `[1, 2] × [4, 5]` incident to `(1, 4)`. -/
def l3Q1 : Subcube (ℕ ⊕ ℕ) := rectCell2D 1 4
/-- Upper-left `2`-cell `[0, 1] × [4, 5]` incident to `(1, 4)`. -/
def l3Q01 : Subcube (ℕ ⊕ ℕ) := rectCell2D 0 4
/-- Lower-right `2`-cell `[1, 2] × [3, 4]` incident to `(1, 4)`. -/
def l3Q2 : Subcube (ℕ ⊕ ℕ) := rectCell2D 1 3
/-- Lower-left `2`-cell `[0, 1] × [3, 4]` incident to `(1, 4)`. -/
def l3Q00 : Subcube (ℕ ⊕ ℕ) := rectCell2D 0 3

/-- Witness `1`-to-`2` cell pair `([1, 2] × {4} ≤ [1, 2] × [3, 4])` omitted by `alg2Loop3Raw`. -/
def l3pw : CubicalCellPair (ℕ ⊕ ℕ) :=
  ⟨l3eR, l3Q2, rectHorizEdge_le_rectCell2D_top 1 3, by simp [l3eR, l3Q2]⟩

/-- Face of `l3pw`. -/
theorem l3pw_face : l3pw.face = l3eR := by rfl
/-- Coface of `l3pw`. -/
theorem l3pw_coface : l3pw.coface = l3Q2 := by rfl
/-- Unfolding of `l3v14`. -/
theorem l3v14_def : l3v14 = Subcube.vertex (rectVertex 1 4) := by rfl
/-- `l3v14 ≤ l3eU`. -/
theorem l3_v14_le_eU : l3v14 ≤ l3eU :=
  Subcube.vertex_le_iff.mpr ((mem_verts_rectVertEdge_iff 1 4 _).mpr (Or.inl rfl))
/-- `l3v14 ≤ l3eL`. -/
theorem l3_v14_le_eL : l3v14 ≤ l3eL :=
  Subcube.vertex_le_iff.mpr ((mem_verts_rectHorizEdge_iff 0 4 _).mpr (Or.inr rfl))
/-- `l3v14 ≤ l3eD`. -/
theorem l3_v14_le_eD : l3v14 ≤ l3eD :=
  Subcube.vertex_le_iff.mpr ((mem_verts_rectVertEdge_iff 1 3 _).mpr (Or.inr rfl))
/-- `l3v14 ≤ l3eR`. -/
theorem l3_v14_le_eR : l3v14 ≤ l3eR :=
  Subcube.vertex_le_iff.mpr ((mem_verts_rectHorizEdge_iff 1 4 _).mpr (Or.inl rfl))
/-- `l3eU ≤ l3Q1`. -/
theorem l3_eU_le_Q1 : l3eU ≤ l3Q1 := rectVertEdge_le_rectCell2D_left 1 4
/-- `l3eU ≤ l3Q01`. -/
theorem l3_eU_le_Q01 : l3eU ≤ l3Q01 := rectVertEdge_le_rectCell2D_right 0 4
/-- `l3eL ≤ l3Q01`. -/
theorem l3_eL_le_Q01 : l3eL ≤ l3Q01 := rectHorizEdge_le_rectCell2D_bottom 0 4
/-- `l3eL ≤ l3Q00`. -/
theorem l3_eL_le_Q00 : l3eL ≤ l3Q00 := rectHorizEdge_le_rectCell2D_top 0 3
/-- `l3eD ≤ l3Q00`. -/
theorem l3_eD_le_Q00 : l3eD ≤ l3Q00 := rectVertEdge_le_rectCell2D_right 0 3
/-- `l3eD ≤ l3Q2`. -/
theorem l3_eD_le_Q2 : l3eD ≤ l3Q2 := rectVertEdge_le_rectCell2D_left 1 3
/-- `l3eR ≤ l3Q1`. -/
theorem l3_eR_le_Q1 : l3eR ≤ l3Q1 := rectHorizEdge_le_rectCell2D_bottom 1 4
/-- `l3eR ≤ l3Q2`. -/
theorem l3_eR_le_Q2 : l3eR ≤ l3Q2 := rectHorizEdge_le_rectCell2D_top 1 3

/-- Dimension of `l3v14`. -/
theorem l3_dim_v14 : l3v14.dim = 0 := Subcube.dim_vertex _
/-- Dimension of `l3eU`. -/
theorem l3_dim_eU : l3eU.dim = 1 := rectVertEdge_dim 1 4
/-- Dimension of `l3eL`. -/
theorem l3_dim_eL : l3eL.dim = 1 := rectHorizEdge_dim 0 4
/-- Dimension of `l3eD`. -/
theorem l3_dim_eD : l3eD.dim = 1 := rectVertEdge_dim 1 3
/-- Dimension of `l3eR`. -/
theorem l3_dim_eR : l3eR.dim = 1 := rectHorizEdge_dim 1 4
/-- Dimension of `l3Q1`. -/
theorem l3_dim_Q1 : l3Q1.dim = 2 := rectCell2D_dim 1 4
/-- Dimension of `l3Q01`. -/
theorem l3_dim_Q01 : l3Q01.dim = 2 := rectCell2D_dim 0 4
/-- Dimension of `l3Q2`. -/
theorem l3_dim_Q2 : l3Q2.dim = 2 := rectCell2D_dim 1 3
/-- Dimension of `l3Q00`. -/
theorem l3_dim_Q00 : l3Q00.dim = 2 := rectCell2D_dim 0 3

/-- `l3eU ≠ l3eL`. -/
theorem l3_eU_ne_eL : l3eU ≠ l3eL := fun h ↦ by
  dsimp only [l3eU, l3eL] at h
  have := (mem_verts_rectHorizEdge_iff 0 4 (rectVertex 1 5)).mp
    (h ▸ (mem_verts_rectVertEdge_iff 1 4 _).mpr (Or.inr rfl))
  rcases this with h1 | h1 <;> exact absurd (rectVertex_injective h1).2 (by omega)

/-- `l3eU ≠ l3eD`. -/
theorem l3_eU_ne_eD : l3eU ≠ l3eD := fun h ↦ by
  dsimp only [l3eU, l3eD] at h
  have := (mem_verts_rectVertEdge_iff 1 3 (rectVertex 1 5)).mp
    (h ▸ (mem_verts_rectVertEdge_iff 1 4 _).mpr (Or.inr rfl))
  rcases this with h1 | h1 <;> exact absurd (rectVertex_injective h1).2 (by omega)

/-- `l3eU ≠ l3eR`. -/
theorem l3_eU_ne_eR : l3eU ≠ l3eR := fun h ↦ by
  dsimp only [l3eU, l3eR] at h
  have := (mem_verts_rectHorizEdge_iff 1 4 (rectVertex 1 5)).mp
    (h ▸ (mem_verts_rectVertEdge_iff 1 4 _).mpr (Or.inr rfl))
  rcases this with h1 | h1 <;> exact absurd (rectVertex_injective h1).2 (by omega)

/-- `l3eL ≠ l3eD`. -/
theorem l3_eL_ne_eD : l3eL ≠ l3eD := fun h ↦ by
  dsimp only [l3eL, l3eD] at h
  have := (mem_verts_rectVertEdge_iff 1 3 (rectVertex 0 4)).mp
    (h ▸ (mem_verts_rectHorizEdge_iff 0 4 _).mpr (Or.inl rfl))
  rcases this with h1 | h1 <;> exact absurd (rectVertex_injective h1).1 (by omega)

/-- `l3eL ≠ l3eR`. -/
theorem l3_eL_ne_eR : l3eL ≠ l3eR := fun h ↦ by
  dsimp only [l3eL, l3eR] at h
  have := (mem_verts_rectHorizEdge_iff 1 4 (rectVertex 0 4)).mp
    (h ▸ (mem_verts_rectHorizEdge_iff 0 4 _).mpr (Or.inl rfl))
  rcases this with h1 | h1 <;> exact absurd (rectVertex_injective h1).1 (by omega)

/-- `l3eD ≠ l3eR`. -/
theorem l3_eD_ne_eR : l3eD ≠ l3eR := fun h ↦ by
  dsimp only [l3eD, l3eR] at h
  have := (mem_verts_rectHorizEdge_iff 1 4 (rectVertex 1 3)).mp
    (h ▸ (mem_verts_rectVertEdge_iff 1 3 _).mpr (Or.inl rfl))
  rcases this with h1 | h1 <;> exact absurd (rectVertex_injective h1).2 (by omega)

/-- Two `rectCell2D` squares with distinct bottom-left indices are unequal. -/
theorem l3_Q_ne {i₁ j₁ i₂ j₂ : ℕ} (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    rectCell2D i₁ j₁ ≠ rectCell2D i₂ j₂ := fun h ↦ by
  have ⟨hi, hj⟩ := rectCell2D_injective h
  rcases hne with h1 | h2 <;> [exact h1 hi; exact h2 hj]

/-- `l3Q01 ≠ l3Q1`. -/
theorem l3_Q01_ne_Q1 : l3Q01 ≠ l3Q1 := l3_Q_ne (Or.inl (by omega))
/-- `l3Q01 ≠ l3Q2`. -/
theorem l3_Q01_ne_Q2 : l3Q01 ≠ l3Q2 := l3_Q_ne (Or.inl (by omega))
/-- `l3Q01 ≠ l3Q00`. -/
theorem l3_Q01_ne_Q00 : l3Q01 ≠ l3Q00 := l3_Q_ne (Or.inr (by omega))
/-- `l3Q00 ≠ l3Q1`. -/
theorem l3_Q00_ne_Q1 : l3Q00 ≠ l3Q1 := l3_Q_ne (Or.inl (by omega))
/-- `l3Q00 ≠ l3Q2`. -/
theorem l3_Q00_ne_Q2 : l3Q00 ≠ l3Q2 := l3_Q_ne (Or.inl (by omega))
/-- `l3Q1 ≠ l3Q2`. -/
theorem l3_Q1_ne_Q2 : l3Q1 ≠ l3Q2 := l3_Q_ne (Or.inr (by omega))

/-- `¬ l3eU ≤ l3Q2`. -/
theorem l3_not_eU_le_Q2 : ¬ l3eU ≤ l3Q2 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectVertEdge_iff 1 4 _).mpr (Or.inr rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 1 3 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).2 (by omega)

/-- `¬ l3eU ≤ l3Q00`. -/
theorem l3_not_eU_le_Q00 : ¬ l3eU ≤ l3Q00 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectVertEdge_iff 1 4 _).mpr (Or.inr rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 0 3 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).2 (by omega)

/-- `¬ l3eL ≤ l3Q1`. -/
theorem l3_not_eL_le_Q1 : ¬ l3eL ≤ l3Q1 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectHorizEdge_iff 0 4 _).mpr (Or.inl rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 1 4 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).1 (by omega)

/-- `¬ l3eL ≤ l3Q2`. -/
theorem l3_not_eL_le_Q2 : ¬ l3eL ≤ l3Q2 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectHorizEdge_iff 0 4 _).mpr (Or.inl rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 1 3 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).1 (by omega)

/-- `¬ l3eD ≤ l3Q1`. -/
theorem l3_not_eD_le_Q1 : ¬ l3eD ≤ l3Q1 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectVertEdge_iff 1 3 _).mpr (Or.inl rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 1 4 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).2 (by omega)

/-- `¬ l3eD ≤ l3Q01`. -/
theorem l3_not_eD_le_Q01 : ¬ l3eD ≤ l3Q01 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectVertEdge_iff 1 3 _).mpr (Or.inl rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 0 4 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).2 (by omega)

/-- `¬ l3eR ≤ l3Q01`. -/
theorem l3_not_eR_le_Q01 : ¬ l3eR ≤ l3Q01 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectHorizEdge_iff 1 4 _).mpr (Or.inr rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 0 4 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).1 (by omega)

/-- `¬ l3eR ≤ l3Q00`. -/
theorem l3_not_eR_le_Q00 : ¬ l3eR ≤ l3Q00 :=
  not_le_of_vert_mem_notMem ((mem_verts_rectHorizEdge_iff 1 4 _).mpr (Or.inr rfl)) fun h ↦ by
    rcases (mem_verts_rectCell2D_iff 0 3 _).mp h with h1 | h1 | h1 | h1 <;>
      exact absurd (rectVertex_injective h1).1 (by omega)

private theorem l3_g_val {x y : ℕ} (hx : x ≤ 6) (hy : y ≤ 9) :
    loop3CounterG (rectVertex x y) = (loop3GridValNat x y : ℝ) :=
  loop3CounterG_rectVertex hx hy

private theorem l3_g14 : loop3CounterG (rectVertex 1 4) = 100 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 1 4 = 100 from rfl]; norm_num
private theorem l3_g15 : loop3CounterG (rectVertex 1 5) = 1 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 1 5 = 1 from rfl]; norm_num
private theorem l3_g04 : loop3CounterG (rectVertex 0 4) = 2 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 0 4 = 2 from rfl]; norm_num
private theorem l3_g03 : loop3CounterG (rectVertex 0 3) = 3 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 0 3 = 3 from rfl]; norm_num
private theorem l3_g05 : loop3CounterG (rectVertex 0 5) = 4 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 0 5 = 4 from rfl]; norm_num
private theorem l3_g13 : loop3CounterG (rectVertex 1 3) = 5 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 1 3 = 5 from rfl]; norm_num
private theorem l3_g24 : loop3CounterG (rectVertex 2 4) = 6 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 2 4 = 6 from rfl]; norm_num
private theorem l3_g23 : loop3CounterG (rectVertex 2 3) = 7 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 2 3 = 7 from rfl]; norm_num
private theorem l3_g25 : loop3CounterG (rectVertex 2 5) = 8 := by
  rw [l3_g_val (by omega) (by omega), show loop3GridValNat 2 5 = 8 from rfl]; norm_num

/-- Signature `[100, 1]` of `l3eU` under `loop3CounterG`. -/
theorem l3_sig_eU : cellSignature loop3CounterG l3eU = [100, 1] := by
  have h := cellSignature_two_of_gt (v₁ := rectVertex 1 4) (v₂ := rectVertex 1 5)
    (rectVertEdge_isFiniteDim 1 4)
    (fun v ↦ mem_verts_rectVertEdge_iff 1 4 v) (by linarith [l3_g14, l3_g15])
  rwa [l3_g14, l3_g15] at h

/-- Signature `[100, 2]` of `l3eL` under `loop3CounterG`. -/
theorem l3_sig_eL : cellSignature loop3CounterG l3eL = [100, 2] := by
  have h := cellSignature_two_of_gt (v₁ := rectVertex 1 4) (v₂ := rectVertex 0 4)
    (rectHorizEdge_isFiniteDim 0 4)
    (fun v ↦ by rw [mem_verts_rectHorizEdge_iff, or_comm]) (by linarith [l3_g14, l3_g04])
  rwa [l3_g14, l3_g04] at h

/-- Signature `[100, 5]` of `l3eD` under `loop3CounterG`. -/
theorem l3_sig_eD : cellSignature loop3CounterG l3eD = [100, 5] := by
  have h := cellSignature_two_of_gt (v₁ := rectVertex 1 4) (v₂ := rectVertex 1 3)
    (rectVertEdge_isFiniteDim 1 3)
    (fun v ↦ by rw [mem_verts_rectVertEdge_iff, or_comm]) (by linarith [l3_g14, l3_g13])
  rwa [l3_g14, l3_g13] at h

/-- Signature `[100, 6]` of `l3eR` under `loop3CounterG`. -/
theorem l3_sig_eR : cellSignature loop3CounterG l3eR = [100, 6] := by
  have h := cellSignature_two_of_gt (v₁ := rectVertex 1 4) (v₂ := rectVertex 2 4)
    (rectHorizEdge_isFiniteDim 1 4)
    (fun v ↦ mem_verts_rectHorizEdge_iff 1 4 v) (by linarith [l3_g14, l3_g24])
  rwa [l3_g14, l3_g24] at h

/-- Signature `[100, 4, 2, 1]` of `l3Q01` under `loop3CounterG`. -/
theorem l3_sig_Q01 : cellSignature loop3CounterG l3Q01 = [100, 4, 2, 1] := by
  have h := cellSignature_four_of_gt
    (v₁ := rectVertex 1 4) (v₂ := rectVertex 0 5) (v₃ := rectVertex 0 4) (v₄ := rectVertex 1 5)
    (rectCell2D_isFiniteDim 0 4)
    (fun v ↦ by rw [mem_verts_rectCell2D_iff]; tauto)
    (by linarith [l3_g14, l3_g05]) (by linarith [l3_g05, l3_g04]) (by linarith [l3_g04, l3_g15])
  rwa [l3_g14, l3_g05, l3_g04, l3_g15] at h

/-- Signature `[100, 5, 3, 2]` of `l3Q00` under `loop3CounterG`. -/
theorem l3_sig_Q00 : cellSignature loop3CounterG l3Q00 = [100, 5, 3, 2] := by
  have h := cellSignature_four_of_gt
    (v₁ := rectVertex 1 4) (v₂ := rectVertex 1 3) (v₃ := rectVertex 0 3) (v₄ := rectVertex 0 4)
    (rectCell2D_isFiniteDim 0 3)
    (fun v ↦ by rw [mem_verts_rectCell2D_iff]; tauto)
    (by linarith [l3_g14, l3_g13]) (by linarith [l3_g13, l3_g03]) (by linarith [l3_g03, l3_g04])
  rwa [l3_g14, l3_g13, l3_g03, l3_g04] at h

/-- Signature `[100, 7, 6, 5]` of `l3Q2` under `loop3CounterG`. -/
theorem l3_sig_Q2 : cellSignature loop3CounterG l3Q2 = [100, 7, 6, 5] := by
  have h := cellSignature_four_of_gt
    (v₁ := rectVertex 1 4) (v₂ := rectVertex 2 3) (v₃ := rectVertex 2 4) (v₄ := rectVertex 1 3)
    (rectCell2D_isFiniteDim 1 3)
    (fun v ↦ by rw [mem_verts_rectCell2D_iff]; tauto)
    (by linarith [l3_g14, l3_g23]) (by linarith [l3_g23, l3_g24]) (by linarith [l3_g24, l3_g13])
  rwa [l3_g14, l3_g23, l3_g24, l3_g13] at h

/-- Signature `[100, 8, 6, 1]` of `l3Q1` under `loop3CounterG`. -/
theorem l3_sig_Q1 : cellSignature loop3CounterG l3Q1 = [100, 8, 6, 1] := by
  have h := cellSignature_four_of_gt
    (v₁ := rectVertex 1 4) (v₂ := rectVertex 2 5) (v₃ := rectVertex 2 4) (v₄ := rectVertex 1 5)
    (rectCell2D_isFiniteDim 1 4)
    (fun v ↦ by rw [mem_verts_rectCell2D_iff]; tauto)
    (by linarith [l3_g14, l3_g25]) (by linarith [l3_g25, l3_g24]) (by linarith [l3_g24, l3_g15])
  rwa [l3_g14, l3_g25, l3_g24, l3_g15] at h

/-- Lower star of `(1, 4)` in any sub-rectangle `rectComplex a d e f` containing `(1, 4)`. -/
theorem l3_lowerStar_iff {a d e f : ℕ} (ha : a ≤ 1) (hd : 1 ≤ d)
    (he : e ≤ 4) (hf : 4 ≤ f) (σ : Subcube (ℕ ⊕ ℕ)) :
    σ ∈ lowerStar (rectComplex a d e f) loop3CounterG (rectVertex 1 4) ↔
      σ = l3v14 ∨
      (4 < f ∧ σ = l3eU) ∨
      (a < 1 ∧ σ = l3eL) ∨
      (e < 4 ∧ σ = l3eD) ∨
      (1 < d ∧ σ = l3eR) ∨
      (1 < d ∧ 4 < f ∧ σ = l3Q1) ∨
      (a < 1 ∧ 4 < f ∧ σ = l3Q01) ∨
      (1 < d ∧ e < 4 ∧ σ = l3Q2) ∨
      (a < 1 ∧ e < 4 ∧ σ = l3Q00) := by
  have hle : ∀ x y, x ≤ 2 → 3 ≤ y → y ≤ 5 →
      loop3CounterG (rectVertex x y) ≤ loop3CounterG (rectVertex 1 4) := fun x y hx h3y hy5 ↦ by
    rw [l3_g_val (by omega) (by omega), l3_g14]
    have hbox := loop3GridValNat_inside_le ⟨x, by omega⟩ ⟨y - 3, by omega⟩
    dsimp only at hbox
    rw [Nat.sub_add_cancel h3y] at hbox
    exact_mod_cast hbox
  rw [mem_lowerStar_iff, CubicalComplex.mem_cells_iff, ← and_assoc,
    mem_rectComplex_and_rectVertex_mem ha hd he hf]
  constructor
  · rintro ⟨hmem, _⟩
    norm_num at hmem
    rcases hmem with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨by omega, h2, rfl⟩)))))))
  · rintro (rfl | ⟨h4f, rfl⟩ | ⟨ha1, rfl⟩ | ⟨he4, rfl⟩ | ⟨h1d, rfl⟩ |
      ⟨h1d, h4f, rfl⟩ | ⟨ha1, h4f, rfl⟩ | ⟨h1d, he4, rfl⟩ | ⟨ha1, he4, rfl⟩)
    · refine ⟨Or.inl rfl, fun y hy ↦ by rw [(by simpa [l3v14] using hy : y = rectVertex 1 4)]⟩
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨h4f, rfl⟩))), fun y hy ↦ ?_⟩
      rcases (mem_verts_rectVertEdge_iff 1 4 y).mp hy with rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨ha1, rfl⟩)), fun y hy ↦ ?_⟩
      rcases (mem_verts_rectHorizEdge_iff 0 4 y).mp hy with rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he4, rfl⟩)))), fun y hy ↦ ?_⟩
      rcases (mem_verts_rectVertEdge_iff 1 3 y).mp hy with rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inl ⟨h1d, rfl⟩), fun y hy ↦ ?_⟩
      rcases (mem_verts_rectHorizEdge_iff 1 4 y).mp hy with rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1d, h4f, rfl⟩))))),
        fun y hy ↦ ?_⟩
      rcases (mem_verts_rectCell2D_iff 1 4 y).mp hy with rfl | rfl | rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, h4f, rfl⟩)))))),
        fun y hy ↦ ?_⟩
      rcases (mem_verts_rectCell2D_iff 0 4 y).mp hy with rfl | rfl | rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1d, he4, rfl⟩))))))),
        fun y hy ↦ ?_⟩
      rcases (mem_verts_rectCell2D_iff 1 3 y).mp hy with rfl | rfl | rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha1, he4, rfl⟩))))))),
        fun y hy ↦ ?_⟩
      rcases (mem_verts_rectCell2D_iff 0 3 y).mp hy with rfl | rfl | rfl | rfl <;>
        exact hle _ _ (by omega) (by omega) (by omega)

end Loop3WitnessData

end Papers.arxiv_2111_09295
