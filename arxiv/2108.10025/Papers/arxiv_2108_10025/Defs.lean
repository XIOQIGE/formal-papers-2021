module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Data.EReal.Basic

/-!
# Body-Centered Cubic Lattice, Spatial Symmetries, $L^\infty$ Packing, and Subregions

This module constructs the $d$-dimensional body-centered cubic (BCC) lattice $(\mathbb{V},
\mathbb{E})$, its spatial hyperoctahedral automorphisms, $L^\infty$ metric and greedy separated
subset extraction, and its lattice subregions (half-spaces, half-slabs, slabs, boxes, cylinder
boxes, and boundary faces/orthants).

## Main declarations

- `bccSubgroup`, `BCCVertex`, `bccEvenVertex`, `bccLastCoord`, `bccGraph`, `bccNeighbors`,
  `bccTranslateIso`, `bccTranslateSet`, `intLatticeTwoIsoBCC`, `bccTwoToDimEmbedding`:
  the $d$-dimensional BCC lattice, its $2^d$-element neighbor finsets, lattice translations,
  planar square-lattice rotational isomorphism, and canonical dimension-lift embedding.
- `bccSpatialFlipIso`, `bccSpatialSwapIso`: hyperoctahedral coordinate reflections and
  permutations preserving the vertical coordinate $x_d$ and the origin.
- `bccLInfDist`, `exists_bccLInfDist_separated_subset`: $L^\infty$ distance on $\mathbb{V}$ and
  greedy extraction of $(R + 1)$-separated subsets.
- `bccHalfSpace`, `bccHalfSlab`, `bccSlab`, `bccBox`, `bccFinBox`, `bccRectBox`, `bccSeedBox`,
  `bccSeedFinset`, `bccCylBox`, `bccCylFinset`, `bccSlabLevel`, `bccTopFace`, `bccSideFace`,
  `bccPosSideFace`, `bccTopOrthant`, `bccPosSideOrthant`: lattice subregions and boundary faces
  together with orthant covering decompositions.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{section model}`: `bccSubgroup`, `BCCVertex`, `bccLastCoord`, `bccGraph`,
  `intLatticeTwoIsoBCC`.
- `\label{appendix proof of prop percolation at smaller probability}`: `bccLInfDist`,
  `exists_bccLInfDist_separated_subset`, `bccSeedBox`, `bccCylBox`, `bccSlabLevel`,
  `bccTopFace`, `bccSideFace`, `bccPosSideFace`, `bccTopOrthant`, `bccPosSideOrthant`,
  `bccTopFace_eq_iUnion_bccTopOrthant`, `bccSideFace_eq_iUnion_bccPosSideOrthant_images`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. The $d$-dimensional Body-Centered Cubic (BCC) Lattice -/

section BCCLattice

/-- Additive subgroup $\mathbb{V} \le \mathbb{Z}^d$ of vectors with equal coordinate parity. -/
def bccSubgroup (d : ℕ) : AddSubgroup (Fin d → ℤ) where
  carrier := {x : Fin d → ℤ | ∀ i j : Fin d, x i % 2 = x j % 2}
  add_mem' {x y} hx hy i j := by have := hx i j; have := hy i j; dsimp; omega
  zero_mem' _ _ := rfl
  neg_mem' {x} hx i j := by have := hx i j; dsimp; omega
@[simp, grind =] theorem mem_bccSubgroup {d : ℕ} {x : Fin d → ℤ} :
    x ∈ bccSubgroup d ↔ ∀ i j : Fin d, x i % 2 = x j % 2 := (Iff.rfl)
theorem coe_bccSubgroup (d : ℕ) :
    (bccSubgroup d : Set (Fin d → ℤ)) =
      {x : Fin d → ℤ | ∀ i j : Fin d, x i % 2 = x j % 2} := (rfl)
/-- Decidable membership in `bccSubgroup d`. -/
scoped instance instDecidablePredMemBccSubgroup (d : ℕ) : DecidablePred (· ∈ bccSubgroup d) :=
  fun x ↦ inferInstanceAs (Decidable (∀ i j : Fin d, x i % 2 = x j % 2))

/-- Vertex type $\mathbb{V}$ of the $d$-dimensional body-centered cubic (BCC) lattice. -/
abbrev BCCVertex (d : ℕ) : Type := ↥(bccSubgroup d)
@[ext] theorem BCCVertex.ext {d : ℕ} {x y : BCCVertex d}
    (h : ∀ i : Fin d, x.1 i = y.1 i) : x = y := Subtype.ext (funext h)
@[simp] theorem BCCVertex.zero_val_apply {d : ℕ} (i : Fin d) : (0 : BCCVertex d).1 i = 0 := rfl
@[simp] theorem BCCVertex.add_val_apply {d : ℕ} (x y : BCCVertex d) (i : Fin d) :
    (x + y).1 i = x.1 i + y.1 i := rfl
@[simp] theorem BCCVertex.neg_val_apply {d : ℕ} (x : BCCVertex d) (i : Fin d) :
    (-x).1 i = -x.1 i := rfl
@[simp] theorem BCCVertex.sub_val_apply {d : ℕ} (x y : BCCVertex d) (i : Fin d) :
    (x - y).1 i = x.1 i - y.1 i := rfl
@[simp] theorem BCCVertex.nsmul_val_apply {d : ℕ} (n : ℕ) (x : BCCVertex d) (i : Fin d) :
    (n • x).1 i = n • x.1 i := rfl
@[simp] theorem BCCVertex.zsmul_val_apply {d : ℕ} (n : ℤ) (x : BCCVertex d) (i : Fin d) :
    (n • x).1 i = n • x.1 i := rfl

/-- Constructor for even-coordinate vertices $2 c \in \mathbb{V}$. -/
def bccEvenVertex {d : ℕ} (c : Fin d → ℤ) : BCCVertex d :=
  ⟨fun i ↦ 2 * c i, mem_bccSubgroup.mpr fun i j ↦ by omega⟩
theorem bccEvenVertex_def {d : ℕ} (c : Fin d → ℤ) :
    bccEvenVertex c = ⟨fun i ↦ 2 * c i, mem_bccSubgroup.mpr fun i j ↦ by omega⟩ := (rfl)
@[simp, grind =] theorem bccEvenVertex_val_apply {d : ℕ} (c : Fin d → ℤ) (i : Fin d) :
    (bccEvenVertex c).1 i = 2 * c i := (rfl)

/-- Additive homomorphism extracting the last ($d$-th) coordinate $x_d \in \mathbb{Z}$ (or $0$ if
$d = 0$). -/
def bccLastCoord (d : ℕ) : BCCVertex d →+ ℤ where
  toFun x := if h : 0 < d then x.1 ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
  map_zero' := by split_ifs <;> rfl
  map_add' x y := by split_ifs <;> rfl
theorem bccLastCoord_def (d : ℕ) (x : BCCVertex d) :
    bccLastCoord d x = if h : 0 < d then x.1 ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩ else 0 := (rfl)
theorem bccLastCoord_of_pos {d : ℕ} (hd : 0 < d) (x : BCCVertex d) :
    bccLastCoord d x = x.1 ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  rw [bccLastCoord_def]; split_ifs; rfl
@[simp] theorem bccLastCoord_zero_dim (x : BCCVertex 0) : bccLastCoord 0 x = 0 := (rfl)
@[simp] theorem bccLastCoord_succ (d : ℕ) (x : BCCVertex (d + 1)) :
    bccLastCoord (d + 1) x = x.1 (Fin.last d) := bccLastCoord_of_pos (Nat.succ_pos d) x

/-- Sign integer $+1$ for `true` and $-1$ for `false`. -/
def bccSignInt (b : Bool) : ℤ := if b then 1 else -1
theorem bccSignInt_def (b : Bool) : bccSignInt b = if b then 1 else -1 := (rfl)
@[simp, grind =] theorem bccSignInt_true : bccSignInt true = 1 := (rfl)
@[simp, grind =] theorem bccSignInt_false : bccSignInt false = -1 := (rfl)
theorem bccSignInt_mul_self (b : Bool) : bccSignInt b * bccSignInt b = 1 := by cases b <;> decide
theorem abs_bccSignInt (b : Bool) : |bccSignInt b| = 1 := by cases b <;> decide
theorem abs_mul_bccSignInt (z : ℤ) (b : Bool) : |z * bccSignInt b| = |z| := by cases b <;> simp

/-- The $d$-dimensional BCC lattice graph $(\mathbb{V}, \mathbb{E})$: distinct vertices $x, y$
are adjacent iff $|x_i - y_i| = 1$ for every $i \in \mathrm{Fin}\,d$. -/
def bccGraph (d : ℕ) : SimpleGraph (BCCVertex d) where
  Adj x y := x ≠ y ∧ ∀ i : Fin d, |x.1 i - y.1 i| = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ by rw [abs_sub_comm]; exact h.2 i⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Decidable adjacency on `bccGraph d`. -/
scoped instance instDecidableRelBccGraphAdj (d : ℕ) : DecidableRel (bccGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ∀ i : Fin d, |x.1 i - y.1 i| = 1))
@[simp, grind =] theorem bccGraph_adj {d : ℕ} {x y : BCCVertex d} :
    (bccGraph d).Adj x y ↔ x ≠ y ∧ ∀ i : Fin d, |x.1 i - y.1 i| = 1 := (Iff.rfl)
theorem bccGraph_adj_of_pos {d : ℕ} (hd : 0 < d) {x y : BCCVertex d} :
    (bccGraph d).Adj x y ↔ ∀ i : Fin d, |x.1 i - y.1 i| = 1 := by
  refine ⟨fun h ↦ (bccGraph_adj.mp h).2, fun h ↦ bccGraph_adj.mpr ⟨fun hxy ↦ ?_, h⟩⟩
  subst hxy; have h0 := h ⟨0, hd⟩; simp at h0
theorem abs_bccLastCoord_sub_le_one_of_adj {d : ℕ} {x y : BCCVertex d}
    (h : (bccGraph d).Adj x y) : |bccLastCoord d x - bccLastCoord d y| ≤ 1 := by
  by_cases hd : 0 < d
  · rw [bccLastCoord_of_pos hd, bccLastCoord_of_pos hd, (bccGraph_adj.mp h).2 _]
  · obtain rfl : d = 0 := by omega
    simp
theorem abs_bccLastCoord_sub_eq_one_of_adj {d : ℕ} (hd : 0 < d) {x y : BCCVertex d}
    (h : (bccGraph d).Adj x y) : |bccLastCoord d x - bccLastCoord d y| = 1 := by
  rw [bccLastCoord_of_pos hd, bccLastCoord_of_pos hd]; exact (bccGraph_adj.mp h).2 _

/-- Diagonal unit step vector in `BCCVertex d` associated to $\tau : \mathrm{Fin}\,d \to
\mathrm{Bool}$. -/
def bccSignVec {d : ℕ} (τ : Fin d → Bool) : BCCVertex d :=
  ⟨fun i ↦ bccSignInt (τ i), mem_bccSubgroup.mpr fun i j ↦ by cases τ i <;> cases τ j <;> decide⟩
@[simp, grind =] theorem bccSignVec_val_apply {d : ℕ} (τ : Fin d → Bool) (i : Fin d) :
    (bccSignVec τ).1 i = bccSignInt (τ i) := (rfl)

/-- Explicit `Finset` of neighbors of $x \in \mathbb{V}$ in `bccGraph d`. -/
def bccNeighbors {d : ℕ} (x : BCCVertex d) : Finset (BCCVertex d) :=
  ((Finset.univ : Finset (Fin d → Bool)).image (fun τ ↦ x + bccSignVec τ)).erase x
theorem bccNeighbors_def {d : ℕ} (x : BCCVertex d) :
    bccNeighbors x =
      ((Finset.univ : Finset (Fin d → Bool)).image (fun τ ↦ x + bccSignVec τ)).erase x := (rfl)
@[simp, grind =] theorem mem_bccNeighbors_iff {d : ℕ} {x y : BCCVertex d} :
    y ∈ bccNeighbors x ↔ (bccGraph d).Adj x y := by
  rw [bccNeighbors_def, Finset.mem_erase, Finset.mem_image, bccGraph_adj]
  refine ⟨fun ⟨hyx, τ, _, hτ⟩ ↦ ⟨hyx.symm, fun i ↦ ?_⟩, fun ⟨hxy, hadj⟩ ↦ ⟨hxy.symm, ?_⟩⟩
  · subst hτ
    simp only [BCCVertex.add_val_apply, bccSignVec_val_apply, sub_add_cancel_left, abs_neg]
    exact abs_bccSignInt (τ i)
  · refine ⟨fun i ↦ decide (y.1 i = x.1 i + 1), Finset.mem_univ _, BCCVertex.ext fun i ↦ ?_⟩
    have hi := hadj i; simp only [BCCVertex.add_val_apply, bccSignVec_val_apply]
    by_cases h1 : y.1 i = x.1 i + 1
    · simp [h1]
    · have h2 : y.1 i = x.1 i - 1 := by
        rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hi with h | h <;> omega
      rw [decide_eq_false h1]; simp [h2]; omega
/-- Finiteness of the neighbor set in `bccGraph d`. -/
scoped instance instFintypeBccGraphNeighborSet (d : ℕ) (x : BCCVertex d) :
    Fintype ((bccGraph d).neighborSet x) :=
  Fintype.ofFinset (bccNeighbors x) fun _ ↦ mem_bccNeighbors_iff
@[simp] theorem bccGraph_neighborFinset {d : ℕ} (x : BCCVertex d) :
    (bccGraph d).neighborFinset x = bccNeighbors x := by ext y; simp
theorem card_bccNeighbors_of_pos {d : ℕ} (hd : 0 < d) (x : BCCVertex d) :
    (bccNeighbors x).card = 2 ^ d := by
  have hx_notMem :
      x ∉ (Finset.univ : Finset (Fin d → Bool)).image (fun τ ↦ x + bccSignVec τ) := by
    intro hmem; obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp hmem
    have h0 := congrArg (fun z : BCCVertex d ↦ z.1 ⟨0, hd⟩) hτ
    dsimp at h0; cases hb : τ ⟨0, hd⟩ <;> simp [hb] at h0
  have hinj : Function.Injective (fun τ : Fin d → Bool ↦ x + bccSignVec τ) := by
    intro τ₁ τ₂ h; ext i
    have hi := congrArg (fun z : BCCVertex d ↦ z.1 i) h
    simp only [BCCVertex.add_val_apply, bccSignVec_val_apply, add_right_inj] at hi
    cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp_all
  rw [bccNeighbors_def, Finset.erase_eq_of_notMem hx_notMem,
    Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
theorem bccGraph_degree_of_pos {d : ℕ} (hd : 0 < d) (x : BCCVertex d) :
    (bccGraph d).degree x = 2 ^ d := by
  rw [← card_neighborFinset_eq_degree, bccGraph_neighborFinset, card_bccNeighbors_of_pos hd]

/-- Lattice translation graph automorphism $y \mapsto y + v$ of `bccGraph d`. -/
def bccTranslateIso {d : ℕ} (v : BCCVertex d) : bccGraph d ≃g bccGraph d where
  toFun y := y + v
  invFun y := y - v
  left_inv y := add_sub_cancel_right y v
  right_inv y := sub_add_cancel y v
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, bccGraph_adj, ne_eq, add_left_inj, BCCVertex.add_val_apply,
      add_sub_add_right_eq_sub]
@[simp, grind =] theorem bccTranslateIso_apply {d : ℕ} (v y : BCCVertex d) :
    bccTranslateIso v y = y + v := (rfl)
@[simp, grind =] theorem bccTranslateIso_symm_apply {d : ℕ} (v y : BCCVertex d) :
    (bccTranslateIso v).symm y = y - v := (rfl)

/-- Translate $\widehat{\mathbb{V}} + v = \{y + v \mid y \in \widehat{\mathbb{V}}\}$. -/
def bccTranslateSet {d : ℕ} (S : Set (BCCVertex d)) (v : BCCVertex d) : Set (BCCVertex d) :=
  (· + v) '' S
theorem bccTranslateSet_def {d : ℕ} (S : Set (BCCVertex d)) (v : BCCVertex d) :
    bccTranslateSet S v = (· + v) '' S := (rfl)
@[simp, grind =] theorem mem_bccTranslateSet_iff {d : ℕ} {S : Set (BCCVertex d)}
    {v y : BCCVertex d} : y ∈ bccTranslateSet S v ↔ y - v ∈ S := by
  rw [bccTranslateSet_def, Set.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx, fun hy ↦ ⟨y - v, hy, sub_add_cancel y v⟩⟩
theorem add_mem_bccTranslateSet_iff {d : ℕ} {S : Set (BCCVertex d)} {x v : BCCVertex d} :
    x + v ∈ bccTranslateSet S v ↔ x ∈ S := by simp
@[simp] theorem bccTranslateSet_zero {d : ℕ} (S : Set (BCCVertex d)) :
    bccTranslateSet S 0 = S := by ext y; simp
@[simp] theorem bccTranslateSet_singleton {d : ℕ} (x v : BCCVertex d) :
    bccTranslateSet {x} v = {x + v} := by ext y; simp [sub_eq_iff_eq_add]
@[simp] theorem bccTranslateSet_univ {d : ℕ} (v : BCCVertex d) :
    bccTranslateSet Set.univ v = Set.univ := by ext y; simp
theorem bccTranslateSet_add {d : ℕ} (S : Set (BCCVertex d)) (u v : BCCVertex d) :
    bccTranslateSet (bccTranslateSet S u) v = bccTranslateSet S (u + v) := by
  ext y; simp [sub_sub, add_comm]

/-- Rotational graph isomorphism $\mathbb{Z}^2 \simeq_g \mathbb{V}_2$ sending $(u_0, u_1)$ to
$(u_0 - u_1, u_0 + u_1)$. -/
def intLatticeTwoIsoBCC : intLatticeGraph 2 ≃g bccGraph 2 where
  toFun u := ⟨fun i ↦ if i.1 = 0 then u 0 - u 1 else u 0 + u 1, mem_bccSubgroup.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp <;> omega⟩
  invFun x := fun i ↦ if i.1 = 0 then (x.1 0 + x.1 1) / 2 else (x.1 1 - x.1 0) / 2
  left_inv u := by ext i; fin_cases i <;> dsimp <;> omega
  right_inv x := by have := mem_bccSubgroup.mp x.2 0 1; ext i; fin_cases i <;> dsimp <;> omega
  map_rel_iff' {u v} := by
    rw [bccGraph_adj_of_pos (by decide), intLatticeGraph_adj, Fin.sum_univ_two]
    simp only [Equiv.coe_fn_mk, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero]
    rw [show u 0 - u 1 - (v 0 - v 1) = (u 0 - v 0) - (u 1 - v 1) by ring,
      show u 0 + u 1 - (v 0 + v 1) = (u 0 - v 0) + (u 1 - v 1) by ring]
    set a := u 0 - v 0; set b := u 1 - v 1
    constructor
    · rintro ⟨ha, hb⟩
      rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp ha with h | h <;>
        rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hb with g | g <;>
        · have hc : a = 1 ∧ b = 0 ∨ a = -1 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 0 ∧ b = -1 := by omega
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · intro hab
      have h0 : |a| = 0 ∧ |b| = 1 ∨ |a| = 1 ∧ |b| = 0 := by
        have := abs_nonneg a; have := abs_nonneg b; omega
      rcases h0 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · have ha' : a = 0 := abs_eq_zero.mp ha0
        rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hb1 with hb' | hb' <;> simp [ha', hb']
      · have hb' : b = 0 := abs_eq_zero.mp hb0
        rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp ha1 with ha' | ha' <;> simp [hb', ha']
@[simp] theorem intLatticeTwoIsoBCC_apply_zero (u : Fin 2 → ℤ) :
    (intLatticeTwoIsoBCC u).1 0 = u 0 - u 1 := (rfl)
@[simp] theorem intLatticeTwoIsoBCC_apply_one (u : Fin 2 → ℤ) :
    (intLatticeTwoIsoBCC u).1 1 = u 0 + u 1 := (rfl)
@[simp] theorem intLatticeTwoIsoBCC_symm_apply_zero (x : BCCVertex 2) :
    intLatticeTwoIsoBCC.symm x 0 = (x.1 0 + x.1 1) / 2 := (rfl)
@[simp] theorem intLatticeTwoIsoBCC_symm_apply_one (x : BCCVertex 2) :
    intLatticeTwoIsoBCC.symm x 1 = (x.1 1 - x.1 0) / 2 := (rfl)
@[simp] theorem intLatticeTwoIsoBCC_zero : intLatticeTwoIsoBCC 0 = 0 := by
  ext i; fin_cases i <;> rfl
theorem bccLastCoord_intLatticeTwoIsoBCC (u : Fin 2 → ℤ) :
    bccLastCoord 2 (intLatticeTwoIsoBCC u) = u 0 + u 1 := (rfl)

/-- Canonical dimension-lift graph embedding $\mathbb{V}_2 \hookrightarrow_g \mathbb{V}_d$ for
$d \ge 2$, sending $(x_0, x_1)$ to $(x_0 \bmod 2, \dots, x_0 \bmod 2, x_0, x_1)$. -/
def bccTwoToDimEmbedding {d : ℕ} (hd : 2 ≤ d) : bccGraph 2 ↪g bccGraph d where
  toFun x := ⟨fun i ↦
      if i.1 < d - 2 then x.1 0 % 2 else if i.1 = d - 2 then x.1 0 else x.1 1,
    mem_bccSubgroup.mpr fun i j ↦ by
      have h01 := mem_bccSubgroup.mp x.2 0 1; split_ifs <;> omega⟩
  inj' x y h := by
    have h0 := congrArg (fun z : BCCVertex d ↦ z.1 ⟨d - 2, by omega⟩) h
    have h1 := congrArg (fun z : BCCVertex d ↦ z.1 ⟨d - 1, by omega⟩) h
    have hlt1 : ¬(d - 1 < d - 2) := by omega
    have heq1 : ¬(d - 1 = d - 2) := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte, hlt1, heq1] at h0 h1
    ext i; fin_cases i <;> assumption
  map_rel_iff' {x y} := by
    rw [bccGraph_adj_of_pos (by omega), bccGraph_adj_of_pos (by decide), Fin.forall_fin_two]
    change (∀ i : Fin d,
        |(if i.1 < d - 2 then x.1 0 % 2 else if i.1 = d - 2 then x.1 0 else x.1 1) -
          (if i.1 < d - 2 then y.1 0 % 2 else if i.1 = d - 2 then y.1 0 else y.1 1)| = 1) ↔
      |x.1 0 - y.1 0| = 1 ∧ |x.1 1 - y.1 1| = 1
    refine ⟨fun h ↦ ⟨by simpa [Nat.lt_irrefl] using h ⟨d - 2, by omega⟩, ?_⟩,
      fun ⟨h0, h1⟩ i ↦ ?_⟩
    · have hlt1 : ¬(d - 1 < d - 2) := by omega
      have heq1 : ¬(d - 1 = d - 2) := by omega
      simpa [hlt1, heq1] using h ⟨d - 1, by omega⟩
    · split_ifs
      · rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp h0 with hc | hc <;>
          have hpar : (x.1 0 % 2 = 0 ∧ y.1 0 % 2 = 1) ∨
            (x.1 0 % 2 = 1 ∧ y.1 0 % 2 = 0) := by omega
        · rcases hpar with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;> simp [hx0, hy0]
        · rcases hpar with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;> simp [hx0, hy0]
      · exact h0
      · exact h1
@[simp] theorem bccTwoToDimEmbedding_val_apply {d : ℕ} (hd : 2 ≤ d) (x : BCCVertex 2) (i : Fin d) :
    (bccTwoToDimEmbedding hd x).1 i =
      if i.1 < d - 2 then x.1 0 % 2 else if i.1 = d - 2 then x.1 0 else x.1 1 := (rfl)
@[simp] theorem bccTwoToDimEmbedding_zero {d : ℕ} (hd : 2 ≤ d) :
    bccTwoToDimEmbedding hd 0 = 0 := by
  ext i; rw [bccTwoToDimEmbedding_val_apply, BCCVertex.zero_val_apply]; split_ifs <;> simp
@[simp] theorem bccLastCoord_bccTwoToDimEmbedding {d : ℕ} (hd : 2 ≤ d) (x : BCCVertex 2) :
    bccLastCoord d (bccTwoToDimEmbedding hd x) = bccLastCoord 2 x := by
  rw [bccLastCoord_of_pos (by omega), bccLastCoord_of_pos (by decide),
    bccTwoToDimEmbedding_val_apply]
  have hlt1 : ¬(d - 1 < d - 2) := by omega
  have heq1 : ¬(d - 1 = d - 2) := by omega
  simp [hlt1, heq1]

end BCCLattice

/-! ### 2. Spatial Hyperoctahedral Automorphisms -/

section SpatialSymmetries

private def bccSpatialFlipEquiv {d : ℕ} (sgn : Fin (d - 1) → Bool) :
    BCCVertex d ≃ BCCVertex d where
  toFun x := ⟨fun i ↦ if h : i.1 < d - 1 then
      (if sgn ⟨i.1, h⟩ then -x.1 i else x.1 i) else x.1 i,
    mem_bccSubgroup.mpr fun i j ↦ by have := mem_bccSubgroup.mp x.2 i j; split_ifs <;> omega⟩
  invFun x := ⟨fun i ↦ if h : i.1 < d - 1 then
      (if sgn ⟨i.1, h⟩ then -x.1 i else x.1 i) else x.1 i,
    mem_bccSubgroup.mpr fun i j ↦ by have := mem_bccSubgroup.mp x.2 i j; split_ifs <;> omega⟩
  left_inv x := by ext i; dsimp only; split_ifs <;> simp
  right_inv x := by ext i; dsimp only; split_ifs <;> simp

/-- Spatial sign-flip automorphism of `bccGraph d` negating each coordinate `i.1 < d - 1` where
`sgn ⟨i.1, h⟩ = true` and fixing the vertical coordinate `d - 1`. -/
def bccSpatialFlipIso {d : ℕ} (sgn : Fin (d - 1) → Bool) : bccGraph d ≃g bccGraph d :=
  { bccSpatialFlipEquiv sgn with
    map_rel_iff' := fun {x y} ↦ by
      simp only [bccGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      change |(if h : i.1 < d - 1 then (if sgn ⟨i.1, h⟩ then -x.1 i else x.1 i) else x.1 i) -
        (if h : i.1 < d - 1 then (if sgn ⟨i.1, h⟩ then -y.1 i else y.1 i) else y.1 i)| = 1 ↔ _
      split_ifs
      · rw [show -x.1 i - -y.1 i = -(x.1 i - y.1 i) by ring, abs_neg]
      · rfl
      · rfl }
@[simp, grind =] theorem bccSpatialFlipIso_val_apply {d : ℕ} (sgn : Fin (d - 1) → Bool)
    (x : BCCVertex d) (i : Fin d) :
    (bccSpatialFlipIso sgn x).1 i =
      if h : i.1 < d - 1 then (if sgn ⟨i.1, h⟩ then -x.1 i else x.1 i) else x.1 i := (rfl)
@[simp] theorem bccSpatialFlipIso_symm {d : ℕ} (sgn : Fin (d - 1) → Bool) :
    (bccSpatialFlipIso sgn).symm = bccSpatialFlipIso sgn := (rfl)
@[simp] theorem bccLastCoord_bccSpatialFlipIso {d : ℕ} (sgn : Fin (d - 1) → Bool)
    (x : BCCVertex d) : bccLastCoord d (bccSpatialFlipIso sgn x) = bccLastCoord d x := by
  by_cases hd : 0 < d
  · rw [bccLastCoord_of_pos hd, bccLastCoord_of_pos hd, bccSpatialFlipIso_val_apply]; simp
  · obtain rfl : d = 0 := by omega
    simp
@[simp] theorem bccSpatialFlipIso_zero {d : ℕ} (sgn : Fin (d - 1) → Bool) :
    bccSpatialFlipIso sgn 0 = 0 := by
  ext i; rw [bccSpatialFlipIso_val_apply, BCCVertex.zero_val_apply]; split_ifs <;> simp
theorem bccSpatialFlipIso_involutive {d : ℕ} (sgn : Fin (d - 1) → Bool) (x : BCCVertex d) :
    bccSpatialFlipIso sgn (bccSpatialFlipIso sgn x) = x :=
  (bccSpatialFlipIso sgn).symm_apply_apply x

private def bccSpatialPermFin {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) : Equiv.Perm (Fin d) where
  toFun i := if h : i.1 < d - 1 then ⟨(π ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < d - 1 then ⟨(π.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    dsimp only; split_ifs with h1 h2
    · exact Fin.ext (by simp)
    · exact False.elim (h2 (π ⟨i.1, h1⟩).2)
    · rfl
  right_inv i := by
    dsimp only; split_ifs with h1 h2
    · exact Fin.ext (by simp)
    · exact False.elim (h2 (π.symm ⟨i.1, h1⟩).2)
    · rfl

private def bccSpatialSwapEquiv {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) :
    BCCVertex d ≃ BCCVertex d where
  toFun x := ⟨fun i ↦ x.1 (bccSpatialPermFin π i),
    mem_bccSubgroup.mpr fun _ _ ↦ mem_bccSubgroup.mp x.2 _ _⟩
  invFun x := ⟨fun i ↦ x.1 ((bccSpatialPermFin π).symm i),
    mem_bccSubgroup.mpr fun _ _ ↦ mem_bccSubgroup.mp x.2 _ _⟩
  left_inv x := by ext i; dsimp only; rw [(bccSpatialPermFin π).apply_symm_apply]
  right_inv x := by ext i; dsimp only; rw [(bccSpatialPermFin π).symm_apply_apply]

/-- Spatial coordinate-permutation automorphism of `bccGraph d` permuting coordinates
`i.1 < d - 1` via `π` and fixing the vertical coordinate `d - 1`. -/
def bccSpatialSwapIso {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) : bccGraph d ≃g bccGraph d :=
  { bccSpatialSwapEquiv π with
    map_rel_iff' := fun {x y} ↦ by
      simp only [bccGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ h (bccSpatialPermFin π i)⟩
      simpa [bccSpatialSwapEquiv] using h ((bccSpatialPermFin π).symm i) }

@[simp, grind =]
theorem bccSpatialSwapIso_val_apply {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) (x : BCCVertex d)
    (i : Fin d) :
    (bccSpatialSwapIso π x).1 i =
      if h : i.1 < d - 1 then x.1 ⟨(π ⟨i.1, h⟩).1, by omega⟩ else x.1 i := by
  change x.1 (bccSpatialPermFin π i) = _; dsimp [bccSpatialPermFin]; split_ifs <;> rfl

@[simp] theorem bccSpatialSwapIso_symm {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) :
    (bccSpatialSwapIso π).symm = bccSpatialSwapIso π.symm := (rfl)

@[simp] theorem bccLastCoord_bccSpatialSwapIso {d : ℕ} (π : Equiv.Perm (Fin (d - 1)))
    (x : BCCVertex d) : bccLastCoord d (bccSpatialSwapIso π x) = bccLastCoord d x := by
  by_cases hd : 0 < d
  · rw [bccLastCoord_of_pos hd, bccLastCoord_of_pos hd, bccSpatialSwapIso_val_apply]; simp
  · obtain rfl : d = 0 := by omega
    simp

@[simp] theorem bccSpatialSwapIso_zero {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) :
    bccSpatialSwapIso π 0 = 0 := by
  ext i; rw [bccSpatialSwapIso_val_apply, BCCVertex.zero_val_apply]; split_ifs <;> simp

end SpatialSymmetries

/-! ### 3. $L^\infty$ Distance -/

section LInfMetric

/-- $L^\infty$ distance $L^\infty(x, y) = \max_i |x_i - y_i|$ on `BCCVertex d`. -/
def bccLInfDist {d : ℕ} (x y : BCCVertex d) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (x.1 i - y.1 i).natAbs
theorem bccLInfDist_def {d : ℕ} (x y : BCCVertex d) :
    bccLInfDist x y = Finset.univ.sup fun i : Fin d ↦ (x.1 i - y.1 i).natAbs := (rfl)
@[simp, grind =] theorem bccLInfDist_le_iff {d : ℕ} {x y : BCCVertex d} {R : ℕ} :
    bccLInfDist x y ≤ R ↔ ∀ i : Fin d, (x.1 i - y.1 i).natAbs ≤ R := by
  rw [bccLInfDist_def, Finset.sup_le_iff]; simp
theorem bccLInfDist_comm {d : ℕ} (x y : BCCVertex d) : bccLInfDist x y = bccLInfDist y x := by
  refine le_antisymm (bccLInfDist_le_iff.mpr fun i ↦ ?_) (bccLInfDist_le_iff.mpr fun i ↦ ?_)
  · rw [← Int.natAbs_neg, neg_sub]
    exact Finset.le_sup (f := fun j : Fin d ↦ (y.1 j - x.1 j).natAbs) (Finset.mem_univ i)
  · rw [← Int.natAbs_neg, neg_sub]
    exact Finset.le_sup (f := fun j : Fin d ↦ (x.1 j - y.1 j).natAbs) (Finset.mem_univ i)
@[simp] theorem bccLInfDist_self {d : ℕ} (x : BCCVertex d) : bccLInfDist x x = 0 :=
  Nat.eq_zero_of_le_zero (bccLInfDist_le_iff.mpr fun _ ↦ by simp)
theorem bccLInfDist_triangle {d : ℕ} (x y z : BCCVertex d) :
    bccLInfDist x z ≤ bccLInfDist x y + bccLInfDist y z := by
  rw [bccLInfDist_le_iff]; intro i
  have h1 : (x.1 i - y.1 i).natAbs ≤ bccLInfDist x y :=
    Finset.le_sup (f := fun j : Fin d ↦ (x.1 j - y.1 j).natAbs) (Finset.mem_univ i)
  have h2 : (y.1 i - z.1 i).natAbs ≤ bccLInfDist y z :=
    Finset.le_sup (f := fun j : Fin d ↦ (y.1 j - z.1 j).natAbs) (Finset.mem_univ i)
  have htri := Int.natAbs_add_le (x.1 i - y.1 i) (y.1 i - z.1 i)
  simp only [sub_add_sub_cancel] at htri; omega
theorem bccLInfDist_add_right {d : ℕ} (x y v : BCCVertex d) :
    bccLInfDist (x + v) (y + v) = bccLInfDist x y := by simp [bccLInfDist_def]
theorem bccLInfDist_eq_zero_iff {d : ℕ} {x y : BCCVertex d} : bccLInfDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ BCCVertex.ext fun i ↦ ?_, fun h ↦ by subst h; exact bccLInfDist_self x⟩
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp
    (Nat.eq_zero_of_le_zero ((bccLInfDist_le_iff.mp h.le) i)))

end LInfMetric

/-! ### 4. Lattice Subregions, Greedy $L^\infty$ Packing, and Boundary Faces -/

section Subregions

/-- Half-space $\mathbb{H} = \{x \in \mathbb{V} \mid x_d \ge 0\}$. -/
def bccHalfSpace (d : ℕ) : Set (BCCVertex d) := {x | 0 ≤ bccLastCoord d x}
theorem bccHalfSpace_def (d : ℕ) : bccHalfSpace d = {x | 0 ≤ bccLastCoord d x} := (rfl)
@[simp, grind =] theorem mem_bccHalfSpace_iff {d : ℕ} {x : BCCVertex d} :
    x ∈ bccHalfSpace d ↔ 0 ≤ bccLastCoord d x := (Iff.rfl)
theorem zero_mem_bccHalfSpace (d : ℕ) : (0 : BCCVertex d) ∈ bccHalfSpace d := by simp
theorem bccTranslateSet_bccHalfSpace_of_lastCoord_zero {d : ℕ} {v : BCCVertex d}
    (hv : bccLastCoord d v = 0) : bccTranslateSet (bccHalfSpace d) v = bccHalfSpace d := by
  ext y; simp [hv]
/-- $e$-dimensional half-slab $\mathbb{Q}_l^e$. -/
def bccHalfSlab (d e l : ℕ) : Set (BCCVertex d) :=
  {x | (∀ i : Fin d, i.1 < d - e → |x.1 i| ≤ (l : ℤ)) ∧ 0 ≤ bccLastCoord d x}
theorem bccHalfSlab_def (d e l : ℕ) : bccHalfSlab d e l =
    {x | (∀ i : Fin d, i.1 < d - e → |x.1 i| ≤ (l : ℤ)) ∧ 0 ≤ bccLastCoord d x} := (rfl)
@[simp, grind =] theorem mem_bccHalfSlab_iff {d e l : ℕ} {x : BCCVertex d} :
    x ∈ bccHalfSlab d e l ↔
      (∀ i : Fin d, i.1 < d - e → |x.1 i| ≤ (l : ℤ)) ∧ 0 ≤ bccLastCoord d x := (Iff.rfl)
theorem zero_mem_bccHalfSlab (d e l : ℕ) : (0 : BCCVertex d) ∈ bccHalfSlab d e l := by simp
theorem bccHalfSlab_subset_bccHalfSpace (d e l : ℕ) : bccHalfSlab d e l ⊆ bccHalfSpace d :=
  fun _ hx ↦ hx.2
@[simp] theorem bccHalfSlab_self (d l : ℕ) : bccHalfSlab d d l = bccHalfSpace d := by ext x; simp
theorem bccHalfSlab_two_dim (l : ℕ) : bccHalfSlab 2 2 l = bccHalfSpace 2 := bccHalfSlab_self 2 l
theorem bccHalfSlab_mono_width {d e l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    bccHalfSlab d e l₁ ⊆ bccHalfSlab d e l₂ :=
  fun _ hx ↦ ⟨fun i hi ↦ (hx.1 i hi).trans (Nat.cast_le.mpr hl), hx.2⟩
theorem bccHalfSlab_mono_dim {d e₁ e₂ l : ℕ} (he : e₁ ≤ e₂) :
    bccHalfSlab d e₁ l ⊆ bccHalfSlab d e₂ l :=
  fun _ hx ↦ ⟨fun i hi ↦ hx.1 i (by omega), hx.2⟩
/-- When $e < d$, no two vertices of $\mathbb{Q}_0^e$ are adjacent in `bccGraph d`. -/
theorem no_adj_bccHalfSlab_zero_of_lt {d e : ℕ} (he : e < d) {x y : BCCVertex d}
    (hx : x ∈ bccHalfSlab d e 0) (hy : y ∈ bccHalfSlab d e 0) : ¬(bccGraph d).Adj x y := by
  intro hadj
  have hlt : (0 : ℕ) < d - e := by omega
  have h1 : x.1 ⟨0, by omega⟩ = 0 := abs_nonpos_iff.mp (by simpa using hx.1 ⟨0, by omega⟩ hlt)
  have h2 : y.1 ⟨0, by omega⟩ = 0 := abs_nonpos_iff.mp (by simpa using hy.1 ⟨0, by omega⟩ hlt)
  have hstep := (bccGraph_adj.mp hadj).2 ⟨0, by omega⟩
  rw [h1, h2] at hstep; simp at hstep
theorem bccTwoToDimEmbedding_mem_bccHalfSlab {d : ℕ} (hd : 2 ≤ d) {x : BCCVertex 2}
    (hx : x ∈ bccHalfSpace 2) : bccTwoToDimEmbedding hd x ∈ bccHalfSlab d 2 1 := by
  refine ⟨fun i hi ↦ ?_, by simpa using hx⟩
  simp only [bccTwoToDimEmbedding_val_apply, hi, ↓reduceIte, Nat.cast_one]
  have := Int.emod_nonneg (x.1 0) (by decide : (2 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (x.1 0) (by decide : (0 : ℤ) < 2)
  exact abs_le.mpr ⟨by omega, by omega⟩
theorem bccTwoToDimEmbedding_mem_bccHalfSpace_iff {d : ℕ} (hd : 2 ≤ d) {x : BCCVertex 2} :
    bccTwoToDimEmbedding hd x ∈ bccHalfSpace d ↔ x ∈ bccHalfSpace 2 := by simp
/-- Horizontal slab $\mathbb{S}_t = \{x \in \mathbb{V} \mid 0 \le x_d \le t\}$. -/
def bccSlab (d t : ℕ) : Set (BCCVertex d) :=
  {x | 0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ)}
theorem bccSlab_def (d t : ℕ) :
    bccSlab d t = {x | 0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ)} := (rfl)
@[simp, grind =] theorem mem_bccSlab_iff {d t : ℕ} {x : BCCVertex d} :
    x ∈ bccSlab d t ↔ 0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ) := (Iff.rfl)
theorem zero_mem_bccSlab (d t : ℕ) : (0 : BCCVertex d) ∈ bccSlab d t := by simp
theorem bccSlab_subset_bccHalfSpace (d t : ℕ) : bccSlab d t ⊆ bccHalfSpace d := fun _ hx ↦ hx.1
theorem bccSlab_mono {d t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : bccSlab d t₁ ⊆ bccSlab d t₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (Nat.cast_le.mpr ht)⟩
theorem bccTranslateSet_bccSlab_of_lastCoord_zero {d t : ℕ} {v : BCCVertex d}
    (hv : bccLastCoord d v = 0) : bccTranslateSet (bccSlab d t) v = bccSlab d t := by
  ext y; simp [hv]
/-- Extended-real rectangular box $B(\prod_i [lo_i, hi_i]) \subseteq \mathbb{V}$. -/
def bccBox {d : ℕ} (lo hi : Fin d → EReal) : Set (BCCVertex d) :=
  {x | ∀ i : Fin d, lo i ≤ ((x.1 i : ℝ) : EReal) ∧ ((x.1 i : ℝ) : EReal) ≤ hi i}
theorem bccBox_def {d : ℕ} (lo hi : Fin d → EReal) : bccBox lo hi =
    {x | ∀ i : Fin d, lo i ≤ ((x.1 i : ℝ) : EReal) ∧ ((x.1 i : ℝ) : EReal) ≤ hi i} := (rfl)
@[simp, grind =] theorem mem_bccBox_iff {d : ℕ} {lo hi : Fin d → EReal} {x : BCCVertex d} :
    x ∈ bccBox lo hi ↔
      ∀ i : Fin d, lo i ≤ ((x.1 i : ℝ) : EReal) ∧ ((x.1 i : ℝ) : EReal) ≤ hi i := (Iff.rfl)
theorem bccBox_mono {d : ℕ} {lo₁ hi₁ lo₂ hi₂ : Fin d → EReal} (hlo : lo₂ ≤ lo₁)
    (hhi : hi₁ ≤ hi₂) : bccBox lo₁ hi₁ ⊆ bccBox lo₂ hi₂ :=
  fun _ hx i ↦ ⟨(hlo i).trans (hx i).1, (hx i).2.trans (hhi i)⟩
/-- Integer rectangular box $\{x \in \mathbb{V} \mid \forall i,\, lo_i \le x_i \le hi_i\}$. -/
def bccRectBox {d : ℕ} (lo hi : Fin d → ℤ) : Set (BCCVertex d) :=
  {x | ∀ i : Fin d, lo i ≤ x.1 i ∧ x.1 i ≤ hi i}
theorem bccRectBox_def {d : ℕ} (lo hi : Fin d → ℤ) :
    bccRectBox lo hi = {x | ∀ i : Fin d, lo i ≤ x.1 i ∧ x.1 i ≤ hi i} := (rfl)
@[simp, grind =] theorem mem_bccRectBox_iff {d : ℕ} {lo hi : Fin d → ℤ} {x : BCCVertex d} :
    x ∈ bccRectBox lo hi ↔ ∀ i : Fin d, lo i ≤ x.1 i ∧ x.1 i ≤ hi i := (Iff.rfl)
/-- Finite integer rectangular box `Finset` in `BCCVertex d`. -/
def bccFinBox {d : ℕ} (lo hi : Fin d → ℤ) : Finset (BCCVertex d) :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (lo i) (hi i)).subtype (· ∈ bccSubgroup d)
theorem bccFinBox_def {d : ℕ} (lo hi : Fin d → ℤ) : bccFinBox lo hi =
    (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (lo i) (hi i)).subtype (· ∈ bccSubgroup d) := (rfl)
@[simp, grind =] theorem mem_bccFinBox_iff {d : ℕ} {lo hi : Fin d → ℤ} {x : BCCVertex d} :
    x ∈ bccFinBox lo hi ↔ ∀ i : Fin d, lo i ≤ x.1 i ∧ x.1 i ≤ hi i := by
  simp [bccFinBox_def, Fintype.mem_piFinset]
theorem coe_bccFinBox {d : ℕ} (lo hi : Fin d → ℤ) :
    (bccFinBox lo hi : Set (BCCVertex d)) = bccRectBox lo hi := by ext x; simp
theorem coe_bccFinBox_eq_bccBox {d : ℕ} (lo hi : Fin d → ℤ) :
    (bccFinBox lo hi : Set (BCCVertex d)) =
      bccBox (fun i ↦ ((lo i : ℝ) : EReal)) (fun i ↦ ((hi i : ℝ) : EReal)) := by
  ext x
  simp only [Finset.mem_coe, mem_bccFinBox_iff, mem_bccBox_iff, EReal.coe_le_coe_iff, Int.cast_le]
theorem finite_bccBox_int {d : ℕ} (lo hi : Fin d → ℤ) :
    (bccBox (fun i ↦ ((lo i : ℝ) : EReal)) (fun i ↦ ((hi i : ℝ) : EReal))).Finite := by
  rw [← coe_bccFinBox_eq_bccBox]; exact Finset.finite_toSet _
theorem card_bccFinBox_le {d : ℕ} (lo hi : Fin d → ℤ) :
    (bccFinBox lo hi).card ≤ ∏ i : Fin d, (Finset.Icc (lo i) (hi i)).card := by
  rw [bccFinBox_def, ← Fintype.card_piFinset]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun _ hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)

/-- **Greedy $L^\infty$-packing lemma**: any finite set $S \subseteq \mathbb{V}$ of size at least
$m (2 R + 1)^d$ contains a subset $T \subseteq S$ of size at least $m$ with pairwise $L^\infty$
distance at least $R + 1$. -/
theorem exists_bccLInfDist_separated_subset {d : ℕ} (m R : ℕ) (S : Finset (BCCVertex d))
    (hcard : m * (2 * R + 1) ^ d ≤ S.card) :
    ∃ T ⊆ S, m ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R + 1 ≤ bccLInfDist x y := by
  induction m generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset S, le_rfl, by simp⟩
  | succ m ih =>
    have hpow : 1 ≤ (2 * R + 1) ^ d := Nat.one_le_pow d _ (by omega)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < S.card by nlinarith)
    set B : Finset (BCCVertex d) := S.filter fun y ↦ bccLInfDist x₀ y ≤ R
    have hB_sub : B ⊆ bccFinBox (fun i ↦ x₀.1 i - (R : ℤ)) (fun i ↦ x₀.1 i + (R : ℤ)) :=
      fun y hy ↦ mem_bccFinBox_iff.mpr fun i ↦ by
        have := bccLInfDist_le_iff.mp (Finset.mem_filter.mp hy).2 i; omega
    have hB_card : B.card ≤ (2 * R + 1) ^ d := by
      refine (Finset.card_le_card hB_sub).trans ((card_bccFinBox_le _ _).trans ?_)
      simp [show ∀ i : Fin d, (Finset.Icc (x₀.1 i - (R : ℤ)) (x₀.1 i + (R : ℤ))).card = 2 * R + 1
        from fun i ↦ by rw [Int.card_Icc]; omega]
    have hB_sub_S : B ⊆ S := Finset.filter_subset _ S
    have hrem : m * (2 * R + 1) ^ d ≤ (S \ B).card := by
      rw [Finset.card_sdiff_of_subset hB_sub_S]
      have : (m + 1) * (2 * R + 1) ^ d = m * (2 * R + 1) ^ d + (2 * R + 1) ^ d := by ring
      omega
    obtain ⟨T', hT'_sub, hT'_card, hT'_sep⟩ := ih (S \ B) hrem
    have hx₀_notMem : x₀ ∉ T' := fun h ↦
      (Finset.mem_sdiff.mp (hT'_sub h)).2 (Finset.mem_filter.mpr ⟨hx₀, by simp⟩)
    have hsep0 : ∀ z ∈ T', R + 1 ≤ bccLInfDist x₀ z := fun z hz ↦ by
      have : ¬(bccLInfDist x₀ z ≤ R) := fun hle ↦ (Finset.mem_sdiff.mp (hT'_sub hz)).2
        (Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hT'_sub hz), hle⟩)
      omega
    refine ⟨insert x₀ T', Finset.insert_subset hx₀ (hT'_sub.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem hx₀_notMem]; omega, fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact False.elim (hxy rfl)
    · exact hsep0 y hy'
    · rw [bccLInfDist_comm]; exact hsep0 x hx'
    · exact hT'_sep x hx' y hy' hxy

/-- Finite cylinder box $B([-l, l]^{d-1} \times [0, t]) \subseteq \mathbb{V}$. -/
def bccCylBox (d l t : ℕ) : Set (BCCVertex d) :=
  {x | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (l : ℤ)) ∧
    0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ)}
theorem bccCylBox_def (d l t : ℕ) : bccCylBox d l t =
    {x | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (l : ℤ)) ∧
      0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ)} := (rfl)
@[simp, grind =] theorem mem_bccCylBox_iff {d l t : ℕ} {x : BCCVertex d} :
    x ∈ bccCylBox d l t ↔ (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (l : ℤ)) ∧
      0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ) := (Iff.rfl)
/-- Finite cylinder box `Finset` corresponding to `bccCylBox d l t`. -/
def bccCylFinset (d l t : ℕ) : Finset (BCCVertex d) :=
  bccFinBox (fun i ↦ if i.1 < d - 1 then -(l : ℤ) else 0)
    (fun i ↦ if i.1 < d - 1 then (l : ℤ) else (t : ℤ))
theorem bccCylFinset_def (d l t : ℕ) : bccCylFinset d l t =
    bccFinBox (fun i ↦ if i.1 < d - 1 then -(l : ℤ) else 0)
      (fun i ↦ if i.1 < d - 1 then (l : ℤ) else (t : ℤ)) := (rfl)
theorem coe_bccCylFinset (d l t : ℕ) :
    (bccCylFinset d l t : Set (BCCVertex d)) = bccCylBox d l t := by
  ext x; rw [bccCylFinset_def, Finset.mem_coe, mem_bccFinBox_iff, mem_bccCylBox_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ abs_le.mpr (by simpa [hi] using h i), ?_⟩, fun ⟨hsp, h0, ht⟩ i ↦ ?_⟩
  · by_cases hd : 0 < d
    · rw [bccLastCoord_of_pos hd]; simpa [Nat.lt_irrefl] using h ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    · obtain rfl : d = 0 := by omega
      simp
  · by_cases hi : i.1 < d - 1
    · simpa [hi] using abs_le.mp (hsp i hi)
    · have hd : 0 < d := Nat.zero_lt_of_lt i.2
      have hieq : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      subst hieq; rw [bccLastCoord_of_pos hd] at h0 ht; simp [h0, ht]
theorem finite_bccCylBox (d l t : ℕ) : (bccCylBox d l t).Finite := by
  rw [← coe_bccCylFinset]; exact Finset.finite_toSet _
theorem bccCylBox_mono {d l₁ l₂ t₁ t₂ : ℕ} (hl : l₁ ≤ l₂) (ht : t₁ ≤ t₂) :
    bccCylBox d l₁ t₁ ⊆ bccCylBox d l₂ t₂ :=
  fun _ hx ↦ ⟨fun i hi ↦ (hx.1 i hi).trans (Nat.cast_le.mpr hl),
    hx.2.1, hx.2.2.trans (Nat.cast_le.mpr ht)⟩
theorem bccCylBox_subset_bccSlab (d l t : ℕ) : bccCylBox d l t ⊆ bccSlab d t := fun _ hx ↦ hx.2
theorem bccCylBox_subset_bccHalfSpace (d l t : ℕ) : bccCylBox d l t ⊆ bccHalfSpace d :=
  fun _ hx ↦ hx.2.1
theorem bccSpatialFlipIso_image_bccCylBox {d : ℕ} (sgn : Fin (d - 1) → Bool) (l t : ℕ) :
    (bccSpatialFlipIso sgn) '' bccCylBox d l t = bccCylBox d l t := by
  have hmem : ∀ y : BCCVertex d, y ∈ bccCylBox d l t → bccSpatialFlipIso sgn y ∈ bccCylBox d l t :=
    fun y hy ↦ ⟨fun i hi ↦ by
      rw [bccSpatialFlipIso_val_apply, dite_eq_left hi]; split_ifs <;> simpa using hy.1 i hi,
      by simpa using hy.2⟩
  ext x; refine ⟨?_, fun hx ↦ ⟨bccSpatialFlipIso sgn x, hmem x hx,
    bccSpatialFlipIso_involutive sgn x⟩⟩
  rintro ⟨y, hy, rfl⟩; exact hmem y hy
theorem bccSpatialSwapIso_image_bccCylBox {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) (l t : ℕ) :
    (bccSpatialSwapIso π) '' bccCylBox d l t = bccCylBox d l t := by
  have hmem : ∀ (ρ : Equiv.Perm (Fin (d - 1))) (y : BCCVertex d),
      y ∈ bccCylBox d l t → bccSpatialSwapIso ρ y ∈ bccCylBox d l t := fun ρ y hy ↦
    ⟨fun i hi ↦ by
      rw [bccSpatialSwapIso_val_apply, dite_eq_left hi]
      exact hy.1 ⟨(ρ ⟨i.1, hi⟩).1, by omega⟩ (ρ ⟨i.1, hi⟩).2, by simpa using hy.2⟩
  ext x; refine ⟨?_, fun hx ↦ ⟨bccSpatialSwapIso π.symm x, hmem π.symm x hx,
    (bccSpatialSwapIso π).apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩; exact hmem π y hy

/-- Origin-plane seed box $B([-r, r]^{d-1} \times 0) \subseteq \mathbb{V}$. -/
def bccSeedBox (d r : ℕ) : Set (BCCVertex d) :=
  {x | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (r : ℤ)) ∧ bccLastCoord d x = 0}
theorem bccSeedBox_def (d r : ℕ) :
    bccSeedBox d r =
      {x | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (r : ℤ)) ∧ bccLastCoord d x = 0} := (rfl)
@[simp, grind =] theorem mem_bccSeedBox_iff {d r : ℕ} {x : BCCVertex d} :
    x ∈ bccSeedBox d r ↔
      (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (r : ℤ)) ∧ bccLastCoord d x = 0 := (Iff.rfl)
theorem bccSeedBox_eq_bccCylBox_zero (d r : ℕ) : bccSeedBox d r = bccCylBox d r 0 := by
  ext x; simp only [mem_bccSeedBox_iff, mem_bccCylBox_iff, Nat.cast_zero]
  exact and_congr_right fun _ ↦ by omega
/-- Finite seed box `Finset` corresponding to `bccSeedBox d r`. -/
def bccSeedFinset (d r : ℕ) : Finset (BCCVertex d) := bccCylFinset d r 0
theorem bccSeedFinset_def (d r : ℕ) : bccSeedFinset d r = bccCylFinset d r 0 := (rfl)
theorem coe_bccSeedFinset (d r : ℕ) : (bccSeedFinset d r : Set (BCCVertex d)) = bccSeedBox d r := by
  rw [bccSeedFinset_def, coe_bccCylFinset, bccSeedBox_eq_bccCylBox_zero]
theorem finite_bccSeedBox (d r : ℕ) : (bccSeedBox d r).Finite := by
  rw [bccSeedBox_eq_bccCylBox_zero]; exact finite_bccCylBox d r 0
theorem bccSeedBox_mono {d r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : bccSeedBox d r₁ ⊆ bccSeedBox d r₂ := by
  rw [bccSeedBox_eq_bccCylBox_zero, bccSeedBox_eq_bccCylBox_zero]; exact bccCylBox_mono hr le_rfl
theorem bccSeedBox_subset_bccCylBox {d r l t : ℕ} (hrl : r ≤ l) :
    bccSeedBox d r ⊆ bccCylBox d l t := by
  rw [bccSeedBox_eq_bccCylBox_zero]; exact bccCylBox_mono hrl (Nat.zero_le t)
theorem bccSpatialFlipIso_image_bccSeedBox {d : ℕ} (sgn : Fin (d - 1) → Bool) (r : ℕ) :
    (bccSpatialFlipIso sgn) '' bccSeedBox d r = bccSeedBox d r := by
  rw [bccSeedBox_eq_bccCylBox_zero]; exact bccSpatialFlipIso_image_bccCylBox sgn r 0
theorem bccSpatialSwapIso_image_bccSeedBox {d : ℕ} (π : Equiv.Perm (Fin (d - 1))) (r : ℕ) :
    (bccSpatialSwapIso π) '' bccSeedBox d r = bccSeedBox d r := by
  rw [bccSeedBox_eq_bccCylBox_zero]; exact bccSpatialSwapIso_image_bccCylBox π r 0

/-- Horizontal hyperplane level $T(\infty, t) = \{x \in \mathbb{V} \mid x_d = t\}$. -/
def bccSlabLevel (d t : ℕ) : Set (BCCVertex d) := {x | bccLastCoord d x = (t : ℤ)}
theorem bccSlabLevel_def (d t : ℕ) : bccSlabLevel d t = {x | bccLastCoord d x = (t : ℤ)} := (rfl)
@[simp, grind =] theorem mem_bccSlabLevel_iff {d t : ℕ} {x : BCCVertex d} :
    x ∈ bccSlabLevel d t ↔ bccLastCoord d x = (t : ℤ) := (Iff.rfl)
/-- Top face $T(l, t) = \{x \in B([-l, l]^{d-1} \times [0, t]) \mid x_d = t\}$. -/
def bccTopFace (d l t : ℕ) : Set (BCCVertex d) :=
  {x | x ∈ bccCylBox d l t ∧ bccLastCoord d x = (t : ℤ)}
theorem bccTopFace_def (d l t : ℕ) :
    bccTopFace d l t = {x | x ∈ bccCylBox d l t ∧ bccLastCoord d x = (t : ℤ)} := (rfl)
@[simp, grind =] theorem mem_bccTopFace_iff {d l t : ℕ} {x : BCCVertex d} :
    x ∈ bccTopFace d l t ↔ x ∈ bccCylBox d l t ∧ bccLastCoord d x = (t : ℤ) := (Iff.rfl)
/-- Lateral boundary $F(l, t)$. -/
def bccSideFace (d l t : ℕ) : Set (BCCVertex d) :=
  {x | x ∈ bccCylBox d l t ∧ ∃ i : Fin d, i.1 < d - 1 ∧ |x.1 i| = (l : ℤ)}
theorem bccSideFace_def (d l t : ℕ) :
    bccSideFace d l t =
      {x | x ∈ bccCylBox d l t ∧ ∃ i : Fin d, i.1 < d - 1 ∧ |x.1 i| = (l : ℤ)} := (rfl)
@[simp, grind =] theorem mem_bccSideFace_iff {d l t : ℕ} {x : BCCVertex d} :
    x ∈ bccSideFace d l t ↔
      x ∈ bccCylBox d l t ∧ ∃ i : Fin d, i.1 < d - 1 ∧ |x.1 i| = (l : ℤ) := (Iff.rfl)
/-- Positive $(d - 1)$-st lateral face $F_{(d-1)^+}(l, t)$ for $d \ge 2$ (empty for $d < 2$). -/
def bccPosSideFace (d l t : ℕ) : Set (BCCVertex d) :=
  {x | x ∈ bccSideFace d l t ∧ if h : 2 ≤ d then x.1 ⟨d - 2, by omega⟩ = (l : ℤ) else False}
theorem bccPosSideFace_def (d l t : ℕ) :
    bccPosSideFace d l t = {x | x ∈ bccSideFace d l t ∧
      if h : 2 ≤ d then x.1 ⟨d - 2, by omega⟩ = (l : ℤ) else False} := (rfl)
@[simp, grind =] theorem mem_bccPosSideFace_iff {d l t : ℕ} {x : BCCVertex d} :
    x ∈ bccPosSideFace d l t ↔ x ∈ bccSideFace d l t ∧
      if h : 2 ≤ d then x.1 ⟨d - 2, by omega⟩ = (l : ℤ) else False := (Iff.rfl)
/-- Top-face orthant $T^u(l, t)$ indexed by $u : \mathrm{Fin}\,(d - 1) \to \mathrm{Bool}$. -/
def bccTopOrthant {d : ℕ} (u : Fin (d - 1) → Bool) (l t : ℕ) : Set (BCCVertex d) :=
  {x | x ∈ bccTopFace d l t ∧ ∀ i : Fin (d - 1),
    0 ≤ x.1 ⟨i.1, by omega⟩ * bccSignInt (u i) ∧ x.1 ⟨i.1, by omega⟩ * bccSignInt (u i) ≤ (l : ℤ)}
theorem bccTopOrthant_def {d : ℕ} (u : Fin (d - 1) → Bool) (l t : ℕ) :
    bccTopOrthant u l t = {x | x ∈ bccTopFace d l t ∧ ∀ i : Fin (d - 1),
      0 ≤ x.1 ⟨i.1, by omega⟩ * bccSignInt (u i) ∧
      x.1 ⟨i.1, by omega⟩ * bccSignInt (u i) ≤ (l : ℤ)} := (rfl)
@[simp, grind =]
theorem mem_bccTopOrthant_iff {d : ℕ} {u : Fin (d - 1) → Bool} {l t : ℕ} {x : BCCVertex d} :
    x ∈ bccTopOrthant u l t ↔ x ∈ bccTopFace d l t ∧ ∀ i : Fin (d - 1),
      0 ≤ x.1 ⟨i.1, by omega⟩ * bccSignInt (u i) ∧
      x.1 ⟨i.1, by omega⟩ * bccSignInt (u i) ≤ (l : ℤ) := (Iff.rfl)
/-- Positive side-face orthant $F^v_{(d-1)^+}(l, t)$ for $v : \mathrm{Fin}\,(d - 2) \to
\mathrm{Bool}$. -/
def bccPosSideOrthant {d : ℕ} (v : Fin (d - 2) → Bool) (l t : ℕ) : Set (BCCVertex d) :=
  {x | x ∈ bccPosSideFace d l t ∧ ∀ i : Fin (d - 2),
    0 ≤ x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ∧ x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ≤ (l : ℤ)}
theorem bccPosSideOrthant_def {d : ℕ} (v : Fin (d - 2) → Bool) (l t : ℕ) :
    bccPosSideOrthant v l t = {x | x ∈ bccPosSideFace d l t ∧ ∀ i : Fin (d - 2),
      0 ≤ x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ∧
      x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ≤ (l : ℤ)} := (rfl)
@[simp, grind =]
theorem mem_bccPosSideOrthant_iff {d : ℕ} {v : Fin (d - 2) → Bool} {l t : ℕ} {x : BCCVertex d} :
    x ∈ bccPosSideOrthant v l t ↔ x ∈ bccPosSideFace d l t ∧ ∀ i : Fin (d - 2),
      0 ≤ x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ∧
      x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ≤ (l : ℤ) := (Iff.rfl)

private lemma mul_bccSignInt_decide_bounds {a b : ℤ} (h : |a| ≤ b) :
    0 ≤ a * bccSignInt (decide (0 ≤ a)) ∧ a * bccSignInt (decide (0 ≤ a)) ≤ b := by
  by_cases h0 : 0 ≤ a
  · rw [decide_eq_true_eq.mpr h0, bccSignInt_true, mul_one]; exact ⟨h0, (le_abs_self a).trans h⟩
  · rw [decide_eq_false h0, bccSignInt_false]; have := abs_of_neg (not_le.mp h0); omega

/-- Decomposition $T(l, t) = \bigcup_u T^u(l, t)$ of the top face into $2^{d - 1}$ orthants. -/
theorem bccTopFace_eq_iUnion_bccTopOrthant (d l t : ℕ) :
    bccTopFace d l t = ⋃ u : Fin (d - 1) → Bool, bccTopOrthant u l t := by
  ext x; simp only [Set.mem_iUnion, mem_bccTopOrthant_iff]
  exact ⟨fun hx ↦ ⟨fun i ↦ decide (0 ≤ x.1 ⟨i.1, by omega⟩), hx,
    fun i ↦ mul_bccSignInt_decide_bounds (hx.1.1 ⟨i.1, by omega⟩ i.2)⟩, fun ⟨_, hx, _⟩ ↦ hx⟩

/-- Spatial sign-flip symmetry between top-face orthants $T^{u_1}(l, t)$ and $T^{u_2}(l, t)$. -/
theorem bccSpatialFlipIso_image_bccTopOrthant {d : ℕ} (u₁ u₂ : Fin (d - 1) → Bool) (l t : ℕ) :
    (bccSpatialFlipIso fun i ↦ xor (u₁ i) (u₂ i)) '' bccTopOrthant u₁ l t =
      bccTopOrthant u₂ l t := by
  let sgn : Fin (d - 1) → Bool := fun i ↦ xor (u₁ i) (u₂ i)
  have hcoord : ∀ (y : BCCVertex d) (i : Fin (d - 1)),
      (bccSpatialFlipIso sgn y).1 ⟨i.1, by omega⟩ * bccSignInt (u₂ i) =
        y.1 ⟨i.1, by omega⟩ * bccSignInt (u₁ i) := fun y i ↦ by
    rw [bccSpatialFlipIso_val_apply, dite_eq_left i.2]
    change (if xor (u₁ i) (u₂ i) then -y.1 ⟨i.1, by omega⟩ else y.1 ⟨i.1, by omega⟩) *
        bccSignInt (u₂ i) = y.1 ⟨i.1, by omega⟩ * bccSignInt (u₁ i)
    cases u₁ i <;> cases u₂ i <;> simp
  have hcyl : ∀ y : BCCVertex d, y ∈ bccCylBox d l t →
      bccSpatialFlipIso sgn y ∈ bccCylBox d l t := fun y hy ↦ by
    rw [← bccSpatialFlipIso_image_bccCylBox sgn l t]; exact ⟨y, hy, rfl⟩
  ext x
  refine ⟨?_, fun hx ↦ ⟨bccSpatialFlipIso sgn x, ⟨⟨hcyl x hx.1.1, by simpa using hx.1.2⟩,
      fun i ↦ by
        have hc := hcoord (bccSpatialFlipIso sgn x) i
        rw [bccSpatialFlipIso_involutive] at hc; rw [← hc]; exact hx.2 i⟩,
    bccSpatialFlipIso_involutive sgn x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨⟨hcyl y hy.1.1, by simpa using hy.1.2⟩, fun i ↦ by rw [hcoord]; exact hy.2 i⟩

/-- Spatial sign-flip symmetry between positive side-face orthants $F^{v_1}_{(d-1)^+}(l, t)$ and
$F^{v_2}_{(d-1)^+}(l, t)$ fixing coordinate $d - 2$. -/
theorem bccSpatialFlipIso_image_bccPosSideOrthant {d : ℕ} (hd : 2 ≤ d)
    (v₁ v₂ : Fin (d - 2) → Bool) (l t : ℕ) :
    (bccSpatialFlipIso
      fun i ↦ if h : i.1 < d - 2 then xor (v₁ ⟨i.1, h⟩) (v₂ ⟨i.1, h⟩) else false) ''
      bccPosSideOrthant v₁ l t = bccPosSideOrthant v₂ l t := by
  let sgn : Fin (d - 1) → Bool :=
    fun i ↦ if h : i.1 < d - 2 then xor (v₁ ⟨i.1, h⟩) (v₂ ⟨i.1, h⟩) else false
  have hfix : ∀ y : BCCVertex d,
      (bccSpatialFlipIso sgn y).1 ⟨d - 2, by omega⟩ = y.1 ⟨d - 2, by omega⟩ := fun y ↦ by
    rw [bccSpatialFlipIso_val_apply, dite_eq_left (by omega : d - 2 < d - 1)]; simp [sgn]
  have hcoord : ∀ (y : BCCVertex d) (i : Fin (d - 2)),
      (bccSpatialFlipIso sgn y).1 ⟨i.1, by omega⟩ * bccSignInt (v₂ i) =
        y.1 ⟨i.1, by omega⟩ * bccSignInt (v₁ i) := fun y i ↦ by
    rw [bccSpatialFlipIso_val_apply, dite_eq_left (by omega : i.1 < d - 1),
      show sgn ⟨i.1, by omega⟩ = xor (v₁ i) (v₂ i) by simp [sgn, i.2]]
    cases v₁ i <;> cases v₂ i <;> simp
  have hside : ∀ y : BCCVertex d, y ∈ bccSideFace d l t →
      bccSpatialFlipIso sgn y ∈ bccSideFace d l t := fun y hy ↦
    ⟨by rw [← bccSpatialFlipIso_image_bccCylBox sgn l t]; exact ⟨y, hy.1, rfl⟩,
      let ⟨i, hi, heq⟩ := hy.2
      ⟨i, hi, by rw [bccSpatialFlipIso_val_apply, dite_eq_left hi]; split_ifs <;> simpa using heq⟩⟩
  ext x
  refine ⟨?_, fun hx ↦ ⟨bccSpatialFlipIso sgn x,
      ⟨⟨hside x hx.1.1, by rw [dite_eq_left hd, hfix]; simpa [hd] using hx.1.2⟩,
        fun i ↦ by
          have hc := hcoord (bccSpatialFlipIso sgn x) i
          rw [bccSpatialFlipIso_involutive] at hc; rw [← hc]; exact hx.2 i⟩,
    bccSpatialFlipIso_involutive sgn x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨⟨hside y hy.1.1, by rw [dite_eq_left hd, hfix]; simpa [hd] using hy.1.2⟩,
    fun i ↦ by rw [hcoord]; exact hy.2 i⟩

/-- Covering of the lateral face $F(l, t)$ ($d \ge 2$) by the $2 (d - 1) 2^{d - 2}$ images of
positive side-face orthants $F^v_{(d-1)^+}(l, t)$ under `bccSpatialSwapIso` and
`bccSpatialFlipIso`. -/
theorem bccSideFace_eq_iUnion_bccPosSideOrthant_images {d : ℕ} (hd : 2 ≤ d) (l t : ℕ) :
    bccSideFace d l t =
      ⋃ (k : Fin (d - 1)) (s : Bool) (v : Fin (d - 2) → Bool),
        (fun z ↦ bccSpatialSwapIso (Equiv.swap k ⟨d - 2, by omega⟩)
          (bccSpatialFlipIso (fun j ↦ if j = ⟨d - 2, by omega⟩ then s else false) z)) ''
          bccPosSideOrthant v l t := by
  let lastSp : Fin (d - 1) := ⟨d - 2, by omega⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hx; obtain ⟨i, hi, hxi⟩ := hx.2
    let k : Fin (d - 1) := ⟨i.1, hi⟩
    let π : Equiv.Perm (Fin (d - 1)) := Equiv.swap k lastSp
    let y : BCCVertex d := bccSpatialSwapIso π x
    have hy_cyl : y ∈ bccCylBox d l t := by
      rw [← bccSpatialSwapIso_image_bccCylBox π l t]; exact ⟨x, hx.1, rfl⟩
    have hy_last : |y.1 ⟨d - 2, by omega⟩| = (l : ℤ) := by
      rw [show y.1 ⟨d - 2, by omega⟩ = x.1 i by
        rw [bccSpatialSwapIso_val_apply, dite_eq_left (by omega : d - 2 < d - 1)]
        exact congrArg x.1 (Fin.ext (show (π lastSp).1 = i.1 by simp [π, k])), hxi]
    let s : Bool := decide (y.1 ⟨d - 2, by omega⟩ < 0)
    let sgn : Fin (d - 1) → Bool := fun j ↦ if j = lastSp then s else false
    let z : BCCVertex d := bccSpatialFlipIso sgn y
    have hz_cyl : z ∈ bccCylBox d l t := by
      rw [← bccSpatialFlipIso_image_bccCylBox sgn l t]; exact ⟨y, hy_cyl, rfl⟩
    have hz_last : z.1 ⟨d - 2, by omega⟩ = (l : ℤ) := by
      rw [bccSpatialFlipIso_val_apply, dite_eq_left (by omega : d - 2 < d - 1),
        show sgn ⟨d - 2, by omega⟩ = s by simp [sgn, lastSp]]
      by_cases hneg : y.1 ⟨d - 2, by omega⟩ < 0
      · simp only [s, decide_eq_true_eq.mpr hneg, ↓reduceIte]; rwa [abs_of_neg hneg] at hy_last
      · simp only [s, decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
        rwa [abs_of_nonneg (not_lt.mp hneg)] at hy_last
    refine ⟨k, s, fun j ↦ decide (0 ≤ z.1 ⟨j.1, by omega⟩), z,
      ⟨⟨⟨hz_cyl, ⟨d - 2, by omega⟩, show d - 2 < d - 1 by omega, by simp [hz_last]⟩,
        by simp [hd, hz_last]⟩,
        fun j ↦ mul_bccSignInt_decide_bounds
          (hz_cyl.1 ⟨j.1, by omega⟩ (show j.1 < d - 1 by omega))⟩,
      ?_⟩
    rw [bccSpatialFlipIso_involutive sgn y]
    calc bccSpatialSwapIso π (bccSpatialSwapIso π x)
        = (bccSpatialSwapIso π).symm (bccSpatialSwapIso π x) := by
          rw [bccSpatialSwapIso_symm, Equiv.symm_swap]
      _ = x := (bccSpatialSwapIso π).symm_apply_apply x
  · rintro ⟨k, s, v, z, hz, rfl⟩
    let π : Equiv.Perm (Fin (d - 1)) := Equiv.swap k lastSp
    let sgn : Fin (d - 1) → Bool := fun j ↦ if j = lastSp then s else false
    have hy_cyl : bccSpatialFlipIso sgn z ∈ bccCylBox d l t := by
      rw [← bccSpatialFlipIso_image_bccCylBox sgn l t]; exact ⟨z, hz.1.1.1, rfl⟩
    have hx_cyl : bccSpatialSwapIso π (bccSpatialFlipIso sgn z) ∈ bccCylBox d l t := by
      rw [← bccSpatialSwapIso_image_bccCylBox π l t]; exact ⟨_, hy_cyl, rfl⟩
    refine ⟨hx_cyl, ⟨k.1, by omega⟩, k.2, ?_⟩
    rw [bccSpatialSwapIso_val_apply, dite_eq_left k.2,
      show (⟨(π ⟨k.1, k.2⟩).1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ from
        Fin.ext (by simp [π, lastSp]),
      bccSpatialFlipIso_val_apply, dite_eq_left (by omega : d - 2 < d - 1)]
    have hz_eq : z.1 ⟨d - 2, by omega⟩ = (l : ℤ) := by simpa [hd] using hz.1.2
    split_ifs <;> simp [hz_eq]

end Subregions

end Papers.arxiv_2108_10025
