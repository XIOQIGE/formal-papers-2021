module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Data.Finset.SymmDiff

/-!
# Johnson Graph Adjacency and Up–Down Incidence Operators

This module formalizes the Johnson graph adjacency operator $A_{\alpha, k}$ and the single-step
and iterated up/down incidence operators for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Johnson graph adjacency operator**: `johnsonAdjOp` on `Johnson.Space α k` induced by
   `SimpleGraph.johnsonGraph α k`, symmetry (`inner_johnsonAdjOp_eq_inner`), matrix/neighbor-sum
   identifications, and equivalence of graph adjacency with symmetric-difference / $\ell_1$
   Hamming distance `2` (`johnsonGraph_adj_iff_card_symmDiff`, `johnsonGraph_adj_iff_l1_dist`).
2. **Up, down, and iterated incidence operators**: single-step operators `upOp`
   ($P^{\uparrow}_{\alpha, k}$) and `downOp` ($P^{\downarrow}_{\alpha, k}$ with `downOp 0 = 0`),
   adjointness (`inner_upOp_eq_inner_downOp`, `adjoint_upOp`), quadratic composites `veeOp`
   ($P^{\vee}_{\alpha, k}$) and `wedgeOp` ($P^{\wedge}_{\alpha, k}$), and iterated operators
   `iterUpOp` ($P^{\uparrow}_{\alpha, i, k}$) and `iterDownOp` ($P^{\downarrow}_{\alpha, k, i}$)
   with exact factorial comparisons to `Johnson.inclOpAdj` and `Johnson.inclOp`.

## Main declarations

- `Papers.arxiv_2111_03213.johnsonAdjOp`, `Papers.arxiv_2111_03213.johnsonAdjOp_def`,
  `Papers.arxiv_2111_03213.johnsonAdjOp_apply`, `Papers.arxiv_2111_03213.johnsonAdjOp_zero`,
  `Papers.arxiv_2111_03213.inner_johnsonAdjOp_eq_inner`,
  `Papers.arxiv_2111_03213.isSymmetric_johnsonAdjOp`,
  `Papers.arxiv_2111_03213.johnsonGraph_adj_iff_card_symmDiff`,
  `Papers.arxiv_2111_03213.johnsonGraph_adj_iff_l1_dist`.
- `Papers.arxiv_2111_03213.upOp`, `Papers.arxiv_2111_03213.downOp`,
  `Papers.arxiv_2111_03213.veeOp`, `Papers.arxiv_2111_03213.wedgeOp`,
  `Papers.arxiv_2111_03213.iterUpOp`, `Papers.arxiv_2111_03213.iterDownOp`,
  `Papers.arxiv_2111_03213.inner_upOp_eq_inner_downOp`, `Papers.arxiv_2111_03213.adjoint_upOp`,
  `Papers.arxiv_2111_03213.inner_iterUpOp_eq_inner_iterDownOp`,
  `Papers.arxiv_2111_03213.iterUpOp_eq_factorial_smul_inclOpAdj`,
  `Papers.arxiv_2111_03213.iterDownOp_eq_factorial_smul_inclOp`.

## Source correspondence

From `slicenew.tex` (`arXiv:2111.03213v1`), Section 3.0:
- Johnson graph and adjacency operator $A_{n, k}$ (lines 221–222): `johnsonAdjOp`,
  `johnsonGraph_adj_iff_card_symmDiff`, `johnsonGraph_adj_iff_l1_dist`.
- Eq. `\eqref{eq:updef}` ($P^{\uparrow}_{n, k}$, $P^{\downarrow}_{n, k+1}$, lines 231–237): `upOp`,
  `downOp`, `inner_upOp_eq_inner_downOp`, `adjoint_upOp`.
- Iterated and quadratic operators $P^{\uparrow}_{n, i, k}$, $P^{\downarrow}_{n, k, i}$,
  $P^{\vee}_{n, k}$, $P^{\wedge}_{n, k}$ (lines 240–250): `iterUpOp`, `iterDownOp`, `veeOp`,
  `wedgeOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace symmDiff

/-! ### 1. Johnson Graph Adjacency Operator -/

section Adjacency

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The adjacency operator $A_{\alpha, k}$ of the Johnson graph `SimpleGraph.johnsonGraph α k`
acting on `Johnson.Space α k`. -/
noncomputable def johnsonAdjOp (k : ℕ) : Space α k →ₗ[ℝ] Space α k :=
  kernelOp fun x y ↦ if (SimpleGraph.johnsonGraph α k).Adj x y then 1 else 0

/-- Definitional unfolding of `johnsonAdjOp`. -/
theorem johnsonAdjOp_def (k : ℕ) :
    johnsonAdjOp (α := α) k =
      kernelOp fun x y ↦ if (SimpleGraph.johnsonGraph α k).Adj x y then 1 else 0 := by rfl

@[simp, grind =]
theorem johnsonAdjOp_apply (k : ℕ) (f : Space α k) (x : Slice α k) :
    johnsonAdjOp k f x =
      ∑ y : Slice α k, if (SimpleGraph.johnsonGraph α k).Adj x y then f y else 0 := by
  rw [johnsonAdjOp_def, kernelOp_apply]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Coordinate formula for `johnsonAdjOp` as a sum over `neighborFinset`. -/
theorem johnsonAdjOp_apply_eq_sum_neighborFinset (k : ℕ) (f : Space α k) (x : Slice α k) :
    johnsonAdjOp k f x = ∑ y ∈ (SimpleGraph.johnsonGraph α k).neighborFinset x, f y := by
  rw [johnsonAdjOp_apply, ← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext y; simp [SimpleGraph.mem_neighborFinset]

/-- Coordinate formula for `johnsonAdjOp` via Mathlib's `SimpleGraph.adjMatrix`. -/
theorem johnsonAdjOp_apply_eq_adjMatrix_mulVec (k : ℕ) (f : Space α k) (x : Slice α k) :
    johnsonAdjOp k f x =
      Matrix.mulVec ((SimpleGraph.johnsonGraph α k).adjMatrix ℝ) (fun y ↦ f y) x := by
  rw [johnsonAdjOp_apply_eq_sum_neighborFinset, SimpleGraph.adjMatrix_mulVec_apply]

/-- At `k = 0`, the Johnson graph has no edges, so `johnsonAdjOp 0 = 0`. -/
@[simp, grind =] theorem johnsonAdjOp_zero : johnsonAdjOp (α := α) 0 = 0 := by
  ext f x; simp [johnsonAdjOp_apply]

/-- Self-adjointness of `johnsonAdjOp`: `⟪johnsonAdjOp k u, v⟫ = ⟪u, johnsonAdjOp k v⟫`. -/
theorem inner_johnsonAdjOp_eq_inner (k : ℕ) (u v : Space α k) :
    ⟪johnsonAdjOp k u, v⟫ = ⟪u, johnsonAdjOp k v⟫ := by
  simp only [inner_space_eq, johnsonAdjOp_apply, sum_mul, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [SimpleGraph.johnsonGraph_adj, inter_comm]; split_ifs <;> ring

/-- `johnsonAdjOp k` is a symmetric linear operator on `Johnson.Space α k`. -/
theorem isSymmetric_johnsonAdjOp (k : ℕ) : (johnsonAdjOp (α := α) k).IsSymmetric :=
  inner_johnsonAdjOp_eq_inner k

omit [Fintype α] in
/-- Two `k`-slices are adjacent in `SimpleGraph.johnsonGraph α k` iff their symmetric difference
has cardinality `2`. -/
theorem johnsonGraph_adj_iff_card_symmDiff (k : ℕ) (x y : Slice α k) :
    (SimpleGraph.johnsonGraph α k).Adj x y ↔ #(x.1 ∆ y.1) = 2 := by
  rw [SimpleGraph.johnsonGraph_adj, Finset.symmDiff_def]
  have h1 := card_sdiff_add_card_inter x.1 y.1; have h2 := card_sdiff_add_card_inter y.1 x.1
  rw [x.2] at h1; rw [y.2, inter_comm] at h2
  rw [card_union_of_disjoint disjoint_sdiff_sdiff]; omega

/-- The $\ell_1$ distance between the `{0, 1}`-indicator functions of two finite sets equals the
cardinality of their symmetric difference. -/
theorem sum_abs_sub_indicator_eq_card_symmDiff (A B : Finset α) :
    ∑ a : α, |(if a ∈ A then (1 : ℝ) else 0) - (if a ∈ B then 1 else 0)| = (#(A ∆ B) : ℝ) := by
  have hterm : ∀ a : α,
      |(if a ∈ A then (1 : ℝ) else 0) - (if a ∈ B then 1 else 0)| =
        if a ∈ A ∆ B then (1 : ℝ) else 0 := fun a ↦ by
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [ha, hb, mem_symmDiff]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Equivalence between Johnson graph adjacency and $\ell_1$ Hamming distance `2` between
indicator vectors. -/
theorem johnsonGraph_adj_iff_l1_dist (k : ℕ) (x y : Slice α k) :
    (SimpleGraph.johnsonGraph α k).Adj x y ↔
      ∑ a : α, |(if a ∈ x.1 then (1 : ℝ) else 0) - (if a ∈ y.1 then 1 else 0)| = 2 := by
  rw [johnsonGraph_adj_iff_card_symmDiff, sum_abs_sub_indicator_eq_card_symmDiff]
  exact_mod_cast Iff.rfl

end Adjacency

/-! ### 2. Up, Down, and Iterated Incidence Operators -/

section UpDown

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Single-step upward incidence operator $P^{\uparrow}_{\alpha, k} : \mathrm{Space}\,\alpha\,k
\to \mathrm{Space}\,\alpha\,(k + 1)$. -/
noncomputable def upOp (k : ℕ) : Space α k →ₗ[ℝ] Space α (k + 1) := inclOpAdj k (k + 1)

/-- Definitional unfolding of `upOp`. -/
theorem upOp_def (k : ℕ) : upOp (α := α) k = inclOpAdj k (k + 1) := by rfl

@[simp, grind =] theorem upOp_apply (k : ℕ) (f : Space α k) (A : Slice α (k + 1)) :
    upOp k f A = ∑ S : Slice α k, if S.1 ⊆ A.1 then f S else 0 := by
  rw [upOp_def, inclOpAdj_apply]

/-- Evaluation of `upOp k f A` by summing over elements `a ∈ A.1` removed from `A`. -/
theorem upOp_apply_eq_sum_erase (k : ℕ) (f : Space α k) (A : Slice α (k + 1)) :
    upOp k f A =
      ∑ a ∈ A.1.attach, f ⟨A.1.erase a.1, by rw [card_erase_of_mem a.2, A.2]; simp⟩ := by
  rw [upOp_apply, ← sum_filter]
  refine (Finset.sum_bij
    (fun (a : {x // x ∈ A.1}) _ ↦ ⟨A.1.erase a.1, by rw [card_erase_of_mem a.2, A.2]; simp⟩)
    ?_ ?_ ?_ ?_).symm
  · intro a _; simp [erase_subset]
  · intro a₁ _ a₂ _ h
    have heq : A.1.erase a₁.1 = A.1.erase a₂.1 := congrArg Subtype.val h
    by_contra hne
    have hmem : a₁.1 ∈ A.1.erase a₁.1 :=
      heq.symm ▸ mem_erase.mpr ⟨fun h12 ↦ hne (Subtype.ext h12), a₁.2⟩
    exact (mem_erase.mp hmem).1 rfl
  · intro S hS; simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨a, ha⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hS, A.2, S.2]; simp)
    refine ⟨⟨a, (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a)).1⟩, mem_univ _, Subtype.ext ?_⟩
    ext x; simp only [mem_erase]
    refine ⟨fun ⟨hxa, hxA⟩ ↦ by_contra fun hxS ↦ ?_, fun hxS ↦ ⟨fun hxa ↦ ?_, hS hxS⟩⟩
    · exact hxa <| by simpa [ha] using mem_sdiff.mpr ⟨hxA, hxS⟩
    · exact (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a : a ∈ A.1 \ S.1)).2 (hxa ▸ hxS)
  · intro _ _; rfl

/-- Single-step downward incidence operator $P^{\downarrow}_{\alpha, k} : \mathrm{Space}\,\alpha\,k
\to \mathrm{Space}\,\alpha\,(k - 1)$, defined as `0` at `k = 0` and `inclOp k (k + 1)` at
`k + 1`. -/
noncomputable def downOp : ∀ k : ℕ, Space α k →ₗ[ℝ] Space α (k - 1)
  | 0 => 0
  | k + 1 => inclOp k (k + 1)

@[simp, grind =] theorem downOp_zero : downOp (α := α) 0 = 0 := by rfl

/-- Definitional unfolding of `downOp (k + 1)`. -/
theorem downOp_succ_def (k : ℕ) :
    (downOp (α := α) (k + 1) : Space α (k + 1) →ₗ[ℝ] Space α k) = inclOp k (k + 1) := by rfl

@[simp, grind =] theorem downOp_succ_apply (k : ℕ) (f : Space α (k + 1)) (S : Slice α k) :
    downOp (k + 1) f S = ∑ A : Slice α (k + 1), if S.1 ⊆ A.1 then f A else 0 := by
  rw [downOp_succ_def, inclOp_apply]

/-- Evaluation of `downOp k` for `1 ≤ k`. -/
theorem downOp_apply {k : ℕ} (hk : 1 ≤ k) (f : Space α k) (S : Slice α (k - 1)) :
    downOp k f S = ∑ A : Slice α k, if S.1 ⊆ A.1 then f A else 0 := by
  cases k with | zero => omega | succ m => simp

/-- Evaluation of `downOp (k + 1) f S` by summing over elements `a ∉ S.1` inserted into `S`. -/
theorem downOp_succ_apply_eq_sum_insert (k : ℕ) (f : Space α (k + 1)) (S : Slice α k) :
    downOp (k + 1) f S =
      ∑ a ∈ S.1ᶜ.attach,
        f ⟨insert a.1 S.1, by rw [card_insert_of_notMem (mem_compl.mp a.2), S.2]⟩ := by
  rw [downOp_succ_apply, ← sum_filter]
  refine (Finset.sum_bij
    (fun (a : {x // x ∈ S.1ᶜ}) _ ↦
      ⟨insert a.1 S.1, by rw [card_insert_of_notMem (mem_compl.mp a.2), S.2]⟩)
    ?_ ?_ ?_ ?_).symm
  · intro a _; simp [subset_insert]
  · intro a₁ _ a₂ _ h
    have heq : insert a₁.1 S.1 = insert a₂.1 S.1 := congrArg Subtype.val h
    have hmem : a₁.1 ∈ insert a₂.1 S.1 := by rw [← heq]; exact mem_insert_self a₁.1 S.1
    rcases mem_insert.mp hmem with h12 | hS
    · exact Subtype.ext h12
    · exact False.elim (mem_compl.mp a₁.2 hS)
  · intro A hA; simp only [mem_filter, mem_univ, true_and] at hA
    obtain ⟨a, ha⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hA, A.2, S.2]; simp)
    have ha' : a ∈ A.1 \ S.1 := ha.symm ▸ mem_singleton_self a
    refine ⟨⟨a, mem_compl.mpr (mem_sdiff.mp ha').2⟩, mem_univ _, Subtype.ext ?_⟩
    ext x; simp only [mem_insert]
    refine ⟨by rintro (rfl | hxS); exacts [(mem_sdiff.mp ha').1, hA hxS], fun hxA ↦ ?_⟩
    by_cases hxS : x ∈ S.1
    · exact Or.inr hxS
    · left; simpa [ha] using (mem_sdiff.mpr ⟨hxA, hxS⟩ : x ∈ A.1 \ S.1)
  · intro _ _; rfl

/-- Adjointness of `upOp` and `downOp`: `⟪upOp k u, v⟫ = ⟪u, downOp (k + 1) v⟫`. -/
theorem inner_upOp_eq_inner_downOp (k : ℕ) (u : Space α k) (v : Space α (k + 1)) :
    ⟪upOp k u, v⟫ = ⟪u, downOp (k + 1) v⟫ := by
  rw [upOp_def, downOp_succ_def, real_inner_comm, ← inner_inclOp_eq_inner_inclOpAdj,
    real_inner_comm]

/-- Adjointness of `downOp` and `upOp`: `⟪downOp (k + 1) u, v⟫ = ⟪u, upOp k v⟫`. -/
theorem inner_downOp_eq_inner_upOp (k : ℕ) (u : Space α (k + 1)) (v : Space α k) :
    ⟪downOp (k + 1) u, v⟫ = ⟪u, upOp k v⟫ := by
  rw [real_inner_comm, ← inner_upOp_eq_inner_downOp, real_inner_comm]

@[simp] theorem adjoint_upOp (k : ℕ) :
    (upOp (α := α) k).adjoint = (downOp (k + 1) : Space α (k + 1) →ₗ[ℝ] Space α k) := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; exact inner_downOp_eq_inner_upOp k

@[simp] theorem adjoint_downOp (k : ℕ) :
    (downOp (α := α) (k + 1) : Space α (k + 1) →ₗ[ℝ] Space α k).adjoint = upOp k := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; exact inner_upOp_eq_inner_downOp k

/-- The operator $P^{\vee}_{\alpha, k} = P^{\uparrow}_{\alpha, k - 1} P^{\downarrow}_{\alpha, k}$
on `Johnson.Space α k` (`0` at `k = 0`). -/
noncomputable def veeOp : ∀ k : ℕ, Space α k →ₗ[ℝ] Space α k
  | 0 => 0
  | k + 1 => (upOp k).comp (downOp (k + 1))

@[simp, grind =] theorem veeOp_zero : veeOp (α := α) 0 = 0 := by rfl

/-- Definitional unfolding of `veeOp (k + 1)`. -/
theorem veeOp_succ_def (k : ℕ) :
    veeOp (α := α) (k + 1) =
      (upOp k).comp (downOp (k + 1) : Space α (k + 1) →ₗ[ℝ] Space α k) := by rfl

@[simp, grind =] theorem veeOp_succ_apply (k : ℕ) (f : Space α (k + 1)) :
    veeOp (k + 1) f = upOp k (downOp (k + 1) f) := by rfl

/-- The operator $P^{\wedge}_{\alpha, k} = P^{\downarrow}_{\alpha, k + 1} P^{\uparrow}_{\alpha, k}$
on `Johnson.Space α k`. -/
noncomputable def wedgeOp (k : ℕ) : Space α k →ₗ[ℝ] Space α k :=
  (downOp (k + 1) : Space α (k + 1) →ₗ[ℝ] Space α k).comp (upOp k)

/-- Definitional unfolding of `wedgeOp`. -/
theorem wedgeOp_def (k : ℕ) :
    wedgeOp (α := α) k =
      (downOp (k + 1) : Space α (k + 1) →ₗ[ℝ] Space α k).comp (upOp k) := by rfl

@[simp, grind =] theorem wedgeOp_apply (k : ℕ) (f : Space α k) :
    wedgeOp k f = downOp (k + 1) (upOp k f) := by rfl

/-- Self-adjointness of `veeOp`: `⟪veeOp k u, v⟫ = ⟪u, veeOp k v⟫`. -/
theorem inner_veeOp_eq_inner (k : ℕ) (u v : Space α k) :
    ⟪veeOp k u, v⟫ = ⟪u, veeOp k v⟫ := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [veeOp_succ_apply]; rw [inner_upOp_eq_inner_downOp, inner_downOp_eq_inner_upOp]

/-- Self-adjointness of `wedgeOp`: `⟪wedgeOp k u, v⟫ = ⟪u, wedgeOp k v⟫`. -/
theorem inner_wedgeOp_eq_inner (k : ℕ) (u v : Space α k) :
    ⟪wedgeOp k u, v⟫ = ⟪u, wedgeOp k v⟫ := by
  simp only [wedgeOp_apply]; rw [inner_downOp_eq_inner_upOp, inner_upOp_eq_inner_downOp]

/-- Inner product identity `⟪upOp k u, upOp k v⟫ = ⟪u, wedgeOp k v⟫`. -/
theorem inner_upOp_eq_inner_wedgeOp (k : ℕ) (u v : Space α k) :
    ⟪upOp k u, upOp k v⟫ = ⟪u, wedgeOp k v⟫ := by
  rw [inner_upOp_eq_inner_downOp, wedgeOp_apply]

/-- Inner product identity `⟪downOp (k + 1) u, downOp (k + 1) v⟫ = ⟪u, veeOp (k + 1) v⟫`. -/
theorem inner_downOp_eq_inner_veeOp (k : ℕ) (u v : Space α (k + 1)) :
    ⟪downOp (k + 1) u, downOp (k + 1) v⟫ = ⟪u, veeOp (k + 1) v⟫ := by
  rw [inner_downOp_eq_inner_upOp, veeOp_succ_apply]

/-- Iterated upward operator $P^{\uparrow}_{\alpha, i, k} : \mathrm{Space}\,\alpha\,i \to
\mathrm{Space}\,\alpha\,k$, equal to `LinearMap.id` for `i = k`, `(upOp (k - 1)).comp ...` for
`i < k`, and `0` for `k < i`. -/
noncomputable def iterUpOp (i : ℕ) : (k : ℕ) → Space α i →ₗ[ℝ] Space α k
  | 0 => if h : i = 0 then h ▸ LinearMap.id else 0
  | k + 1 =>
    if h : i = k + 1 then h ▸ LinearMap.id
    else if i ≤ k then (upOp k).comp (iterUpOp i k)
    else 0

@[simp, grind =] theorem iterUpOp_self (i : ℕ) : iterUpOp (α := α) i i = LinearMap.id := by
  cases i <;> simp [iterUpOp]

/-- Left-step recurrence for `iterUpOp`: for `i ≤ k`,
`iterUpOp i (k + 1) = (upOp k).comp (iterUpOp i k)`. -/
theorem iterUpOp_succ_of_le {i k : ℕ} (hik : i ≤ k) :
    iterUpOp (α := α) i (k + 1) = (upOp k).comp (iterUpOp i k) := by
  simp [iterUpOp, show i ≠ k + 1 by omega, hik]

/-- Vanishing of `iterUpOp i k` when `k < i`. -/
theorem iterUpOp_eq_zero_of_lt {i k : ℕ} (hki : k < i) : iterUpOp (α := α) i k = 0 := by
  cases k with
  | zero => simp [iterUpOp, show i ≠ 0 by omega]
  | succ k => simp [iterUpOp, show i ≠ k + 1 by omega, show ¬ i ≤ k by omega]

/-- Right-step recurrence for `iterUpOp`: for `i ≤ k`,
`iterUpOp i (k + 1) = (iterUpOp (i + 1) (k + 1)).comp (upOp i)`. -/
theorem iterUpOp_comp_upOp {i k : ℕ} (hik : i ≤ k) :
    iterUpOp (α := α) i (k + 1) = (iterUpOp (i + 1) (k + 1)).comp (upOp i) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [iterUpOp_succ_of_le le_rfl, iterUpOp_self, iterUpOp_self, LinearMap.comp_id,
      LinearMap.id_comp]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · simp [iterUpOp_succ_of_le le_rfl]
    · rw [iterUpOp_succ_of_le hik, iterUpOp_succ_of_le (by omega : i + 1 ≤ k + 1),
        ih (by omega), LinearMap.comp_assoc]

/-- Composition law for `iterUpOp`: for `i ≤ j ≤ k`,
`(iterUpOp j k).comp (iterUpOp i j) = iterUpOp i k`. -/
theorem iterUpOp_comp_iterUpOp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (iterUpOp (α := α) j k).comp (iterUpOp i j) = iterUpOp i k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · rw [iterUpOp_succ_of_le (by omega : j ≤ k), iterUpOp_succ_of_le (by omega : i ≤ k),
        LinearMap.comp_assoc, ih (by omega)]

/-- Exact relation between `iterUpOp` and `Johnson.inclOpAdj`: for `i ≤ k`,
`iterUpOp i k = ((k - i).factorial : ℝ) • inclOpAdj i k`. -/
theorem iterUpOp_eq_factorial_smul_inclOpAdj {i k : ℕ} (hik : i ≤ k) :
    iterUpOp (α := α) i k = ((k - i).factorial : ℝ) • inclOpAdj i k := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    exact LinearMap.ext fun f ↦ by simp [inclOpAdj_self_eq_id]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · exact LinearMap.ext fun f ↦ by simp [inclOpAdj_self_eq_id]
    · have hik' : i ≤ k := by omega
      rw [iterUpOp_succ_of_le hik', ih hik']
      refine LinearMap.ext fun f ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, upOp_def, map_smul,
        inclOpAdj_comp_inclOpAdj hik', smul_smul]
      have hch : (k + 1 - i).choose (k - i) = k + 1 - i := by
        rw [← Nat.choose_symm (by omega : k - i ≤ k + 1 - i),
          show k + 1 - i - (k - i) = 1 by omega, Nat.choose_one_right]
      have hfac : (k + 1 - i).factorial = (k + 1 - i) * (k - i).factorial := by
        rw [show k + 1 - i = (k - i) + 1 by omega, Nat.factorial_succ]
      rw [hch, hfac, Nat.cast_mul]; congr 1; ring

/-- Iterated downward operator $P^{\downarrow}_{\alpha, k, i} : \mathrm{Space}\,\alpha\,k \to
\mathrm{Space}\,\alpha\,i$, equal to `LinearMap.id` for `k = i`, `(iterDownOp (k - 1) i).comp
(downOp k)` for `i < k`, and `0` for `k < i`. -/
noncomputable def iterDownOp : (k i : ℕ) → Space α k →ₗ[ℝ] Space α i
  | 0, 0 => LinearMap.id
  | 0, _ + 1 => 0
  | k + 1, i =>
    if h : k + 1 = i then h ▸ LinearMap.id
    else if i ≤ k then (iterDownOp k i).comp (downOp (k + 1))
    else 0

@[simp, grind =]
theorem iterDownOp_self (k : ℕ) : iterDownOp (α := α) k k = LinearMap.id := by
  cases k <;> simp [iterDownOp]

/-- Right-step recurrence for `iterDownOp`: for `i ≤ k`,
`iterDownOp (k + 1) i = (iterDownOp k i).comp (downOp (k + 1))`. -/
theorem iterDownOp_succ_of_le {i k : ℕ} (hik : i ≤ k) :
    iterDownOp (α := α) (k + 1) i = (iterDownOp k i).comp (downOp (k + 1)) := by
  simp [iterDownOp, show k + 1 ≠ i by omega, hik]

/-- Vanishing of `iterDownOp k i` when `k < i`. -/
theorem iterDownOp_eq_zero_of_lt {k i : ℕ} (hki : k < i) : iterDownOp (α := α) k i = 0 := by
  cases k with
  | zero => cases i with | zero => omega | succ i => simp [iterDownOp]
  | succ k => simp [iterDownOp, show k + 1 ≠ i by omega, show ¬ i ≤ k by omega]

/-- Adjointness of `iterUpOp` and `iterDownOp` for all `i, k : ℕ`. -/
theorem inner_iterUpOp_eq_inner_iterDownOp (i k : ℕ) (u : Space α i) (v : Space α k) :
    ⟪iterUpOp i k u, v⟫ = ⟪u, iterDownOp k i v⟫ := by
  induction k with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      rw [iterUpOp_eq_zero_of_lt (Nat.succ_pos i), iterDownOp_eq_zero_of_lt (Nat.succ_pos i)]
      simp
  | succ k ih =>
    rcases lt_trichotomy i (k + 1) with hlt | rfl | hgt
    · have hik : i ≤ k := by omega
      rw [iterUpOp_succ_of_le hik, iterDownOp_succ_of_le hik, LinearMap.comp_apply,
        LinearMap.comp_apply, inner_upOp_eq_inner_downOp, ih]
    · simp
    · rw [iterUpOp_eq_zero_of_lt hgt, iterDownOp_eq_zero_of_lt hgt]; simp

/-- Adjointness of `iterDownOp` and `iterUpOp` for all `k, i : ℕ`. -/
theorem inner_iterDownOp_eq_inner_iterUpOp (k i : ℕ) (u : Space α k) (v : Space α i) :
    ⟪iterDownOp k i u, v⟫ = ⟪u, iterUpOp i k v⟫ := by
  rw [real_inner_comm, ← inner_iterUpOp_eq_inner_iterDownOp, real_inner_comm]

@[simp]
theorem adjoint_iterUpOp (i k : ℕ) : (iterUpOp (α := α) i k).adjoint = iterDownOp k i := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; exact inner_iterDownOp_eq_inner_iterUpOp k i

@[simp]
theorem adjoint_iterDownOp (k i : ℕ) : (iterDownOp (α := α) k i).adjoint = iterUpOp i k := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; exact inner_iterUpOp_eq_inner_iterDownOp i k

/-- Left-step recurrence for `iterDownOp`: for `i ≤ k`,
`iterDownOp (k + 1) i = (downOp (i + 1)).comp (iterDownOp (k + 1) (i + 1))`. -/
theorem iterDownOp_eq_downOp_comp {i k : ℕ} (hik : i ≤ k) :
    iterDownOp (α := α) (k + 1) i =
      (downOp (i + 1) : Space α (i + 1) →ₗ[ℝ] Space α i).comp (iterDownOp (k + 1) (i + 1)) := by
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [LinearMap.comp_apply, inner_iterDownOp_eq_inner_iterUpOp, inner_downOp_eq_inner_upOp,
    inner_iterDownOp_eq_inner_iterUpOp, ← LinearMap.comp_apply, ← iterUpOp_comp_upOp hik]

/-- Composition law for `iterDownOp`: for `i ≤ j ≤ k`,
`(iterDownOp j i).comp (iterDownOp k j) = iterDownOp k i`. -/
theorem iterDownOp_comp_iterDownOp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (iterDownOp (α := α) j i).comp (iterDownOp k j) = iterDownOp k i := by
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [LinearMap.comp_apply, inner_iterDownOp_eq_inner_iterUpOp, inner_iterDownOp_eq_inner_iterUpOp,
    inner_iterDownOp_eq_inner_iterUpOp, ← LinearMap.comp_apply, iterUpOp_comp_iterUpOp hij hjk]

/-- Exact relation between `iterDownOp` and `Johnson.inclOp`: for `i ≤ k`,
`iterDownOp k i = ((k - i).factorial : ℝ) • inclOp i k`. -/
theorem iterDownOp_eq_factorial_smul_inclOp {i k : ℕ} (hik : i ≤ k) :
    iterDownOp (α := α) k i = ((k - i).factorial : ℝ) • inclOp i k := by
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [LinearMap.smul_apply, inner_iterDownOp_eq_inner_iterUpOp,
    iterUpOp_eq_factorial_smul_inclOpAdj hik, LinearMap.smul_apply, inner_smul_right,
    inner_smul_left, ← inner_inclOp_eq_inner_inclOpAdj]
  simp

end UpDown

end Papers.arxiv_2111_03213
