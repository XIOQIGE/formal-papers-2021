module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.RelIso.Basic

/-!
# Core Definitions for Multiple Twins in Permutations

Foundational definitions and basic order-isomorphism, standardization, and monotonicity properties
for block, tight, and block-tight $r$-twins in permutations, following Dudek, Grytczuk, and
Ruciński (*Tight multiple twins in permutations*, `arXiv:2105.02591`, Sections 1, 3, 4, 5, and 6):

1. **Order-similarity and standardization**: `Similar` for equal-length sequences in preorders,
   symmetry/reversal/monotone-relabeling invariance, and `standardize` reducing any injective
   sequence `Fin n → α` in a linear order to a permutation in `Equiv.Perm (Fin n)`.
2. **Subsequences, blocks, and multiple twins**: `IsBlockEmb`, `shiftEmb`, `HasRTwins`,
   `HasBlockRTwins`, `HasTightRTwins`, and `HasBlockTightRTwins`, together with implication and
   monotonicity lemmas.
3. **Extremal functions and asymptotic probability**: `btPerm`, `bt`, `ttPerm`, `tt`, `bttPerm`,
   `btt`, `tightTwinThreshold` ($f(r, k)$), `maxBlockTwinMult` ($r_{bt}^{(k)}(\pi)$),
   `maxTightTwinMult` ($r_{tt}^{(k)}(\pi)$), `minMaxBlockTwinMult` ($r_{bt}^{(k)}(n)$),
   `minMaxTightTwinMult` ($r_{tt}^{(k)}(n)$), and `Aas` (asymptotically almost surely under
   `Equiv.Perm.uniformMeasure (Fin n)`).

## Main declarations

- `Similar`, `standardize`, `similar_standardize_comp`
- `IsBlockEmb`, `shiftEmb`, `HasRTwins`, `HasBlockRTwins`, `HasTightRTwins`,
  `HasBlockTightRTwins`
- `btPerm`, `bt`, `ttPerm`, `tt`, `bttPerm`, `btt`, `tightTwinThreshold`,
  `maxBlockTwinMult`, `maxTightTwinMult`, `minMaxBlockTwinMult`, `minMaxTightTwinMult`, `Aas`

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 1 (definitions of
  similarity, block, $r$-twins, tight $r$-twins, block $r$-twins, block-tight $r$-twins,
  $tt^{(r)}(n)$, $f(r, k)$, $bt^{(r)}(n)$, $r_{bt}^{(k)}(\pi)$, $r_{tt}^{(k)}(\pi)$,
  $btt^{(r)}(n)$), Section 3 (``), Section 4 (``, ``),
  Section 5 (``, definition of a.a.s.), and Section 6 (``).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermDefs (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### 1. Order-Similarity and Standardization -/

section Similarity

/-- Two sequences `x : Fin k → α` and `y : Fin k → β` of length `k` are **similar** if they
preserve the same strict relative order: `x i < x j ↔ y i < y j` for all `i, j : Fin k`. -/
def Similar {k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (x : Fin k → α) (y : Fin k → β) : Prop :=
  ∀ i j : Fin k, x i < x j ↔ y i < y j

/-- Definitional unfolding of `Similar`. -/
theorem similar_def {k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (x : Fin k → α) (y : Fin k → β) :
    Similar x y = ∀ i j : Fin k, x i < x j ↔ y i < y j :=
  rfl

/-- Characterization of `Similar`. -/
@[simp, grind =]
theorem similar_iff {k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {x : Fin k → α} {y : Fin k → β} :
    Similar x y ↔ ∀ i j : Fin k, x i < x j ↔ y i < y j :=
  Iff.rfl

/-- Similarity is reflexive. -/
@[refl]
theorem Similar.refl {k : ℕ} {α : Type*} [Preorder α] (x : Fin k → α) : Similar x x :=
  fun _ _ ↦ Iff.rfl

/-- Similarity is symmetric. -/
@[symm]
theorem Similar.symm {k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {x : Fin k → α} {y : Fin k → β} (h : Similar x y) : Similar y x :=
  fun i j ↦ (h i j).symm

/-- Similarity is transitive. -/
theorem Similar.trans {k : ℕ} {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {x : Fin k → α} {y : Fin k → β} {z : Fin k → γ}
    (hxy : Similar x y) (hyz : Similar y z) : Similar x z :=
  fun i j ↦ (hxy i j).trans (hyz i j)

/-- Any two sequences of length `k ≤ 1` are similar. -/
theorem similar_of_le_one {k : ℕ} (hk : k ≤ 1) {α β : Type*} [Preorder α] [Preorder β]
    (x : Fin k → α) (y : Fin k → β) : Similar x y := by
  intro i j
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp

/-- Two injective sequences of length `2` in linear orders are similar iff they have the same
direction (`x 0 < x 1 ↔ y 0 < y 1`). -/
theorem similar_finTwo_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x : Fin 2 → α} {y : Fin 2 → β} (hx : Function.Injective x) (hy : Function.Injective y) :
    Similar x y ↔ (x 0 < x 1 ↔ y 0 < y 1) := by
  refine ⟨fun h ↦ h 0 1, fun h01 i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simp
  · exact h01
  · constructor
    · intro h10
      have hne : y 0 ≠ y 1 := hy.ne (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (h01.mpr hlt) (not_lt_of_gt h10)
      · exact hgt
    · intro h10
      have hne : x 0 ≠ x 1 := hx.ne (by decide)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (h01.mp hlt) (not_lt_of_gt h10)
      · exact hgt
  · simp

/-- Composing with a strictly monotone function preserves similarity. -/
theorem similar_of_strictMono {k : ℕ} {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) (x : Fin k → α) :
    Similar (f ∘ x) x :=
  fun _ _ ↦ hf.lt_iff_lt

/-- Composing both sequences with strictly antitone functions preserves similarity. -/
theorem similar_comp_strictAnti {k : ℕ} {α β α' β' : Type*}
    [LinearOrder α] [LinearOrder β] [Preorder α'] [Preorder β']
    {f : α → α'} {g : β → β'} (hf : StrictAnti f) (hg : StrictAnti g)
    {x : Fin k → α} {y : Fin k → β} :
    Similar (f ∘ x) (g ∘ y) ↔ Similar x y := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · exact hf.lt_iff_gt.symm.trans ((h j i).trans hg.lt_iff_gt)
  · exact hf.lt_iff_gt.trans ((h j i).trans hg.lt_iff_gt.symm)

/-- Negating both sequences in linearly ordered additive groups preserves similarity. -/
theorem similar_comp_neg {k : ℕ} {α β : Type*}
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {x : Fin k → α} {y : Fin k → β} :
    Similar (fun i ↦ -x i) (fun i ↦ -y i) ↔ Similar x y :=
  similar_comp_strictAnti (fun _ _ h ↦ neg_lt_neg h) (fun _ _ h ↦ neg_lt_neg h)

/-- Reversing both sequences via `Fin.rev` preserves similarity. -/
theorem similar_comp_rev {k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {x : Fin k → α} {y : Fin k → β} :
    Similar (x ∘ Fin.rev) (y ∘ Fin.rev) ↔ Similar x y := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h (Fin.rev i) (Fin.rev j)⟩
  simpa using h (Fin.rev i) (Fin.rev j)

/-- Restricting similar sequences along an index map preserves similarity. -/
theorem Similar.comp_emb {m k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {x : Fin k → α} {y : Fin k → β} (h : Similar x y) (e : Fin m → Fin k) :
    Similar (x ∘ e) (y ∘ e) :=
  fun i j ↦ h (e i) (e j)

/-- For an injective sequence `x : Fin n → α` in a linear order, the rank of `x i` among all
entries of `x` is strictly less than `n`. -/
lemma rank_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {x : Fin n → α} (hx : Function.Injective x) (i : Fin n) :
    #(Finset.univ.filter fun j : Fin n ↦ x j < x i) < n := by
  have hsub : (Finset.univ.filter fun j : Fin n ↦ x j < x i) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase]
    exact ⟨fun hij ↦ by subst hij; exact lt_irrefl _ hj.2, Finset.mem_univ j⟩
  have hlt : #(Finset.univ.erase i) < n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i)) Nat.one_pos
  exact (Finset.card_le_card hsub).trans_lt hlt

/-- The rank map `i ↦ ⟨#{j | x j < x i}, _⟩ : Fin n → Fin n` of an injective sequence `x`. -/
def rankMap {n : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) (i : Fin n) : Fin n :=
  ⟨#(Finset.univ.filter fun j : Fin n ↦ x j < x i), rank_lt hx i⟩

/-- `rankMap x hx` strictly preserves order: `rankMap x hx i < rankMap x hx j ↔ x i < x j`. -/
theorem rankMap_lt_iff {n : ℕ} {α : Type*} [LinearOrder α]
    {x : Fin n → α} (hx : Function.Injective x) (i j : Fin n) :
    rankMap x hx i < rankMap x hx j ↔ x i < x j := by
  simp only [rankMap, Fin.mk_lt_mk]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hle
    have hsub : (Finset.univ.filter fun k : Fin n ↦ x k < x j) ⊆
        (Finset.univ.filter fun k : Fin n ↦ x k < x i) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, lt_of_lt_of_le hk.2 (not_lt.mp hle)⟩
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt
  · refine Finset.card_lt_card ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, hk.2.trans hlt⟩
    · rw [Finset.not_subset]
      refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, hlt⟩
      · rw [Finset.mem_filter]
        exact fun h ↦ lt_irrefl _ h.2

/-- **Standardization (reduced form)**: any injective sequence `x : Fin n → α` in a linear order
reduces canonically to a permutation `standardize x hx : Equiv.Perm (Fin n)` with the exact same
relative order. -/
noncomputable def standardize {n : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (rankMap x hx)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ by
        rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
        · exact absurd ((rankMap_lt_iff hx i j).mpr hlt) (by rw [hij]; exact lt_irrefl _)
        · exact hx heq
        · exact absurd ((rankMap_lt_iff hx j i).mpr hgt) (by rw [hij]; exact lt_irrefl _),
      rfl⟩)

/-- Pointwise evaluation of `standardize`. -/
@[simp]
theorem standardize_apply {n : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) (i : Fin n) :
    standardize x hx i = rankMap x hx i :=
  rfl

/-- `standardize x hx` preserves strict order on indices. -/
theorem standardize_lt_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) (i j : Fin n) :
    standardize x hx i < standardize x hx j ↔ x i < x j :=
  rankMap_lt_iff hx i j

/-- Any subsequence of `standardize x hx` is similar to the corresponding subsequence of `x`. -/
theorem similar_standardize_comp {n k : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) (e : Fin k → Fin n) :
    Similar (fun i ↦ standardize x hx (e i)) (fun i ↦ x (e i)) :=
  fun i j ↦ standardize_lt_iff x hx (e i) (e j)

end Similarity

/-! ### 2. Subsequences, Blocks, and Multiple Twins -/

section Twins

/-- An order-embedding `e : Fin k ↪o Fin n` is a **block** if its entries occupy consecutive
positions `s, s + 1, ..., s + k - 1`. -/
def IsBlockEmb {n k : ℕ} (e : Fin k ↪o Fin n) : Prop :=
  ∃ s : ℕ, ∀ i : Fin k, (e i : ℕ) = s + i

/-- Definitional unfolding of `IsBlockEmb`. -/
theorem isBlockEmb_def {n k : ℕ} (e : Fin k ↪o Fin n) :
    IsBlockEmb e = ∃ s : ℕ, ∀ i : Fin k, (e i : ℕ) = s + i :=
  rfl

/-- The canonical block embedding `i ↦ ⟨s + i, _⟩ : Fin k ↪o Fin n` for `s + k ≤ n`. -/
def shiftEmb {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n) : Fin k ↪o Fin n where
  toFun i := ⟨s + i, by omega⟩
  inj' _ _ hij := Fin.ext (Nat.add_left_cancel (Fin.mk.inj hij))
  map_rel_iff' := Nat.add_le_add_iff_left

/-- Pointwise evaluation of `shiftEmb`. -/
@[simp]
theorem shiftEmb_apply {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n) (i : Fin k) :
    (shiftEmb s hsk i : ℕ) = s + i :=
  rfl

/-- `shiftEmb s hsk` is a block embedding. -/
theorem isBlockEmb_shiftEmb {n k : ℕ} (s : ℕ) (hsk : s + k ≤ n) :
    IsBlockEmb (shiftEmb s hsk) :=
  ⟨s, fun _ ↦ rfl⟩

/-- Every nonempty block embedding `e : Fin k ↪o Fin n` equals `shiftEmb s hsk` for
`s = e ⟨0, hk⟩`. -/
theorem exists_shiftEmb_of_isBlockEmb {n k : ℕ} (hk : 1 ≤ k) {e : Fin k ↪o Fin n}
    (he : IsBlockEmb e) :
    ∃ (s : ℕ) (hsk : s + k ≤ n), e = shiftEmb s hsk := by
  rcases he with ⟨s, hs⟩
  have hsk : s + k ≤ n := by
    have hlast := (e ⟨k - 1, by omega⟩).isLt
    have heq := hs ⟨k - 1, by omega⟩
    dsimp only at heq
    omega
  refine ⟨s, hsk, ?_⟩
  ext i
  exact hs i

/-- A sequence `π : Fin n → α` contains **$r$-twins of length $k$** if there exist $r$ pairwise
disjoint subsequences `emb 0, ..., emb (r - 1) : Fin k ↪o Fin n` that are pairwise similar under
`π`. -/
def HasRTwins {n : ℕ} {α : Type*} [Preorder α] (π : Fin n → α) (r k : ℕ) : Prop :=
  ∃ emb : Fin r → (Fin k ↪o Fin n),
    (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
    (∀ a b : Fin r, Similar (π ∘ emb a) (π ∘ emb b))

/-- A sequence `π : Fin n → α` contains **block $r$-twins of length $k$** if there exist $r$
pairwise disjoint, pairwise similar block embeddings of length $k$ in `π`. -/
def HasBlockRTwins {n : ℕ} {α : Type*} [Preorder α] (π : Fin n → α) (r k : ℕ) : Prop :=
  ∃ emb : Fin r → (Fin k ↪o Fin n),
    (∀ a : Fin r, IsBlockEmb (emb a)) ∧
    (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
    (∀ a b : Fin r, Similar (π ∘ emb a) (π ∘ emb b))

/-- A sequence `π : Fin n → α` contains **tight $r$-twins of length $k$** if there exist $r$
pairwise disjoint, pairwise similar subsequences of length $k$ whose union occupies a contiguous
block of length `r * k`. -/
def HasTightRTwins {n : ℕ} {α : Type*} [Preorder α] (π : Fin n → α) (r k : ℕ) : Prop :=
  ∃ (s : ℕ) (hs : s + r * k ≤ n) (emb : Fin r → (Fin k ↪o Fin n)),
    (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
    (∀ a b : Fin r, Similar (π ∘ emb a) (π ∘ emb b)) ∧
    (⋃ a : Fin r, Set.range (emb a)) = Set.range (shiftEmb s hs)

/-- Index bound for block `a : Fin r` at offset `i : Fin k` inside a window `[s, s + r * k)`. -/
theorem block_index_lt {n s r k : ℕ} (hs : s + r * k ≤ n) (a : Fin r) (i : Fin k) :
    s + (a : ℕ) * k + (i : ℕ) < n := by
  have ha : (a : ℕ) + 1 ≤ r := a.isLt
  have hmul : ((a : ℕ) + 1) * k ≤ r * k := Nat.mul_le_mul_right k ha
  have hi : (i : ℕ) < k := i.isLt
  linarith

/-- A sequence `π : Fin n → α` contains **block-tight $r$-twins of length $k$** if there exist
$r$ consecutive blocks of length $k$ (with no gaps in between) that are pairwise similar. -/
def HasBlockTightRTwins {n : ℕ} {α : Type*} [Preorder α] (π : Fin n → α) (r k : ℕ) : Prop :=
  ∃ (s : ℕ) (hs : s + r * k ≤ n),
    ∀ a b : Fin r,
      Similar (fun i : Fin k ↦ π ⟨s + (a : ℕ) * k + (i : ℕ), block_index_lt hs a i⟩)
        (fun i : Fin k ↦ π ⟨s + (b : ℕ) * k + (i : ℕ), block_index_lt hs b i⟩)

private lemma block_start_add_le {n s r k : ℕ} (hs : s + r * k ≤ n) (a : Fin r) :
    s + (a : ℕ) * k + k ≤ n := by
  have ha : (a : ℕ) + 1 ≤ r := a.isLt
  have hmul : ((a : ℕ) + 1) * k ≤ r * k := Nat.mul_le_mul_right k ha
  linarith

/-- Block-tight $r$-twins are tight $r$-twins. -/
theorem HasBlockTightRTwins.hasTightRTwins {n r k : ℕ} {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasBlockTightRTwins π r k) : HasTightRTwins π r k := by
  rcases h with ⟨s, hs, hsim⟩
  let emb : Fin r → (Fin k ↪o Fin n) := fun a ↦ shiftEmb (s + (a : ℕ) * k) (block_start_add_le hs a)
  refine ⟨s, hs, emb, ?_, fun a b ↦ hsim a b, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    have hj' : s + (b : ℕ) * k + (j : ℕ) = s + (a : ℕ) * k + (i : ℕ) := Fin.mk.inj hj
    rcases hab.lt_or_gt with h1 | h2
    · have ha1 : ((a : ℕ) + 1) * k ≤ (b : ℕ) * k := Nat.mul_le_mul_right k h1
      have hi : (i : ℕ) < k := i.isLt
      linarith
    · have hb1 : ((b : ℕ) + 1) * k ≤ (a : ℕ) * k := Nat.mul_le_mul_right k h2
      have hjlt : (j : ℕ) < k := j.isLt
      linarith
  · ext x
    simp only [Set.mem_iUnion, Set.mem_range, emb, shiftEmb_apply, Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, i, hxi⟩
      refine ⟨⟨(a : ℕ) * k + (i : ℕ), ?_⟩, ?_⟩
      · have ha : (a : ℕ) + 1 ≤ r := a.isLt
        have hmul : ((a : ℕ) + 1) * k ≤ r * k := Nat.mul_le_mul_right k ha
        have hi : (i : ℕ) < k := i.isLt
        linarith
      · dsimp only
        omega
    · rintro ⟨t, htx⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 t
      · refine ⟨⟨(t : ℕ) / k, (Nat.div_lt_iff_lt_mul hk).mpr t.isLt⟩,
          ⟨(t : ℕ) % k, Nat.mod_lt _ hk⟩, ?_⟩
        dsimp only
        have hdiv := Nat.div_add_mod (t : ℕ) k
        rw [mul_comm] at hdiv
        omega

/-- Block-tight $r$-twins are block $r$-twins. -/
theorem HasBlockTightRTwins.hasBlockRTwins {n r k : ℕ} {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasBlockTightRTwins π r k) : HasBlockRTwins π r k := by
  rcases h with ⟨s, hs, hsim⟩
  let emb : Fin r → (Fin k ↪o Fin n) := fun a ↦ shiftEmb (s + (a : ℕ) * k) (block_start_add_le hs a)
  refine ⟨emb, fun a ↦ isBlockEmb_shiftEmb _ _, ?_, fun a b ↦ hsim a b⟩
  intro a b hab
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  have hj' : s + (b : ℕ) * k + (j : ℕ) = s + (a : ℕ) * k + (i : ℕ) := Fin.mk.inj hj
  rcases hab.lt_or_gt with h1 | h2
  · have ha1 : ((a : ℕ) + 1) * k ≤ (b : ℕ) * k := Nat.mul_le_mul_right k h1
    have hi : (i : ℕ) < k := i.isLt
    linarith
  · have hb1 : ((b : ℕ) + 1) * k ≤ (a : ℕ) * k := Nat.mul_le_mul_right k h2
    have hjlt : (j : ℕ) < k := j.isLt
    linarith

/-- Tight $r$-twins are $r$-twins. -/
theorem HasTightRTwins.hasRTwins {n r k : ℕ} {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasTightRTwins π r k) : HasRTwins π r k := by
  rcases h with ⟨_, _, emb, hdisj, hsim, _⟩
  exact ⟨emb, hdisj, hsim⟩

/-- Block $r$-twins are $r$-twins. -/
theorem HasBlockRTwins.hasRTwins {n r k : ℕ} {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasBlockRTwins π r k) : HasRTwins π r k := by
  rcases h with ⟨emb, _, hdisj, hsim⟩
  exact ⟨emb, hdisj, hsim⟩

/-- Any sequence has $r$-twins, block $r$-twins, tight $r$-twins, and block-tight $r$-twins of
length `0`. -/
theorem hasBlockTightRTwins_zero {n r : ℕ} {α : Type*} [Preorder α] (π : Fin n → α) :
    HasBlockTightRTwins π r 0 :=
  ⟨0, by simp, fun _ _ i ↦ Fin.elim0 i⟩

/-- Any sequence has block-tight $r$-twins of length `1` whenever `r ≤ n`. -/
theorem hasBlockTightRTwins_one {n r : ℕ} (hrn : r ≤ n) {α : Type*} [Preorder α] (π : Fin n → α) :
    HasBlockTightRTwins π r 1 :=
  ⟨0, by simpa using hrn, fun a b ↦ similar_of_le_one le_rfl _ _⟩

/-- Any sequence of length `n ≥ k` has block-tight $1$-twins of length `k`. -/
theorem hasBlockTightRTwins_one_left {n k : ℕ} (hkn : k ≤ n) {α : Type*} [Preorder α]
    (π : Fin n → α) :
    HasBlockTightRTwins π 1 k :=
  ⟨0, by simpa using hkn, fun a b ↦ by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    exact Similar.refl _⟩

/-- Monotonicity of `HasBlockRTwins` in the twin length `k`: shorter sub-blocks remain block
$r$-twins. -/
theorem HasBlockRTwins.mono_length {n r k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasBlockRTwins π r k₂) : HasBlockRTwins π r k₁ := by
  rcases h with ⟨emb, hblk, hdisj, hsim⟩
  let restrict : Fin k₁ ↪o Fin k₂ := Fin.castLEOrderEmb hk
  refine ⟨fun a ↦ restrict.trans (emb a), fun a ↦ ?_, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · rcases hblk a with ⟨s, hs⟩
    exact ⟨s, fun i ↦ hs (restrict i)⟩
  · refine Set.disjoint_of_subset ?_ ?_ (hdisj a b hab)
    · rintro _ ⟨i, rfl⟩; exact ⟨restrict i, rfl⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨restrict i, rfl⟩
  · exact (hsim a b).comp_emb restrict

/-- Monotonicity of `HasBlockRTwins` in the multiplicity `r`. -/
theorem HasBlockRTwins.mono_mult {n r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasBlockRTwins π r₂ k) : HasBlockRTwins π r₁ k := by
  rcases h with ⟨emb, hblk, hdisj, hsim⟩
  let idx : Fin r₁ → Fin r₂ := Fin.castLE hr
  refine ⟨fun a ↦ emb (idx a), fun a ↦ hblk (idx a),
    fun a b hab ↦ hdisj (idx a) (idx b) (fun heq ↦ hab (Fin.castLE_injective hr heq)),
    fun a b ↦ hsim (idx a) (idx b)⟩

/-- Cardinality bound: if `HasRTwins π r k`, then `r * k ≤ n`. -/
theorem HasRTwins.mul_le {n r k : ℕ} {α : Type*} [Preorder α]
    {π : Fin n → α} (h : HasRTwins π r k) : r * k ≤ n := by
  rcases h with ⟨emb, hdisj, _⟩
  classical
  let S : Fin r → Finset (Fin n) := fun a ↦ Finset.univ.map (emb a).toEmbedding
  have hS_disj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S := by
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_map] at hxa hxb
    rcases hxa with ⟨i, _, rfl⟩
    rcases hxb with ⟨j, _, hj⟩
    exact Set.disjoint_left.mp (hdisj a b hab) ⟨i, rfl⟩ ⟨j, hj⟩
  have hcard : #(Finset.univ.biUnion S) = r * k := by
    rw [Finset.card_biUnion hS_disj]
    simp [S]
  calc
    r * k = #(Finset.univ.biUnion S) := hcard.symm
    _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- Standardization preserves `HasTightRTwins`. -/
theorem hasTightRTwins_standardize_iff {n r k : ℕ} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) :
    HasTightRTwins (standardize x hx) r k ↔ HasTightRTwins x r k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩
    refine ⟨s, hs, emb, hdisj, fun a b ↦ ?_, hunion⟩
    exact (similar_standardize_comp x hx (emb a)).symm.trans
      ((hsim a b).trans (similar_standardize_comp x hx (emb b)))
  · rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩
    refine ⟨s, hs, emb, hdisj, fun a b ↦ ?_, hunion⟩
    exact (similar_standardize_comp x hx (emb a)).trans
      ((hsim a b).trans (similar_standardize_comp x hx (emb b)).symm)

/-! ### 3. Extremal Parameters and Asymptotic Probability -/

section Parameters

/-- The longest length $bt^{(r)}(\pi)$ of block $r$-twins in a permutation $\pi \in S_n$. -/
noncomputable def btPerm {n : ℕ} (r : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦
    @Decidable.decide (HasBlockRTwins π r k) (Classical.propDecidable _)).max.unbotD 0

/-- The longest length $tt^{(r)}(\pi)$ of tight $r$-twins in a permutation $\pi \in S_n$. -/
noncomputable def ttPerm {n : ℕ} (r : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦
    @Decidable.decide (HasTightRTwins π r k) (Classical.propDecidable _)).max.unbotD 0

/-- The longest length $btt^{(r)}(\pi)$ of block-tight $r$-twins in a permutation
$\pi \in S_n$. -/
noncomputable def bttPerm {n : ℕ} (r : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦
    @Decidable.decide (HasBlockTightRTwins π r k) (Classical.propDecidable _)).max.unbotD 0

private lemma mem_filter_range_of_hasRTwins {n r k : ℕ} (hr : 1 ≤ r)
    {π : Equiv.Perm (Fin n)} {P : ℕ → Prop} [DecidablePred P]
    (hP : P k) (hR : HasRTwins π r k) :
    k ∈ (Finset.range (n + 1)).filter P := by
  rw [Finset.mem_filter, Finset.mem_range]
  have hmul : k ≤ n := by
    have := hR.mul_le
    nlinarith
  exact ⟨Nat.lt_succ_of_le hmul, hP⟩

private lemma max_filter_ge_of_mem {N k : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hk : k ∈ (Finset.range N).filter P) :
    k ≤ ((Finset.range N).filter P).max.unbotD 0 := by
  have hle := Finset.le_max hk
  rcases hmax : ((Finset.range N).filter P).max with _ | m
  · rw [hmax] at hle; cases hle
  · rw [hmax] at hle
    exact WithBot.coe_le_coe.mp hle

private lemma exists_mem_of_le_max_filter {N k : ℕ} (hk : 1 ≤ k) {P : ℕ → Prop} [DecidablePred P]
    (hle : k ≤ ((Finset.range N).filter P).max.unbotD 0) :
    ∃ m ∈ (Finset.range N).filter P, k ≤ m := by
  rcases hmax : ((Finset.range N).filter P).max with _ | m
  · rw [hmax] at hle
    change k ≤ 0 at hle
    omega
  · rw [hmax] at hle
    change k ≤ m at hle
    exact ⟨m, Finset.mem_of_max hmax, hle⟩

/-- For `r ≥ 1` and `k ≥ 1`, `k ≤ btPerm r π ↔ HasBlockRTwins π r k`. -/
theorem le_btPerm_iff {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    k ≤ btPerm r π ↔ HasBlockRTwins π r k := by
  classical
  refine ⟨fun hle ↦ ?_, fun hblk ↦ ?_⟩
  · obtain ⟨m, hm, hkm⟩ := exists_mem_of_le_max_filter hk hle
    rw [Finset.mem_filter, decide_eq_true_eq] at hm
    exact hm.2.mono_length hkm
  · exact max_filter_ge_of_mem
      (mem_filter_range_of_hasRTwins hr (decide_eq_true_eq.mpr hblk) hblk.hasRTwins)

/-- For `r ≥ 1` and `k ≥ 1`, `btPerm r π < k ↔ ¬ HasBlockRTwins π r k`. -/
theorem btPerm_lt_iff {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    btPerm r π < k ↔ ¬ HasBlockRTwins π r k := by
  rw [← not_le, le_btPerm_iff hr hk]

/-- For `r ≥ 1` and `k ≥ 1`, `k ≤ ttPerm r π ↔ ∃ m ≥ k, HasTightRTwins π r m`. -/
theorem le_ttPerm_iff {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    k ≤ ttPerm r π ↔ ∃ m ≥ k, HasTightRTwins π r m := by
  classical
  refine ⟨fun hle ↦ ?_, ?_⟩
  · obtain ⟨m, hm, hkm⟩ := exists_mem_of_le_max_filter hk hle
    rw [Finset.mem_filter, decide_eq_true_eq] at hm
    exact ⟨m, hkm, hm.2⟩
  · rintro ⟨m, hkm, htight⟩
    exact hkm.trans (max_filter_ge_of_mem
      (mem_filter_range_of_hasRTwins hr (decide_eq_true_eq.mpr htight) htight.hasRTwins))

/-- For `r ≥ 1` and `k ≥ 1`, `ttPerm r π < k ↔ ∀ m ≥ k, ¬ HasTightRTwins π r m`. -/
theorem ttPerm_lt_iff {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    ttPerm r π < k ↔ ∀ m ≥ k, ¬ HasTightRTwins π r m := by
  rw [← not_le, le_ttPerm_iff hr hk]
  push Not
  rfl

/-- For `r ≥ 1` and `k ≥ 1`, `k ≤ bttPerm r π ↔ ∃ m ≥ k, HasBlockTightRTwins π r m`. -/
theorem le_bttPerm_iff {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    k ≤ bttPerm r π ↔ ∃ m ≥ k, HasBlockTightRTwins π r m := by
  classical
  refine ⟨fun hle ↦ ?_, ?_⟩
  · obtain ⟨m, hm, hkm⟩ := exists_mem_of_le_max_filter hk hle
    rw [Finset.mem_filter, decide_eq_true_eq] at hm
    exact ⟨m, hkm, hm.2⟩
  · rintro ⟨m, hkm, hbt⟩
    exact hkm.trans (max_filter_ge_of_mem
      (mem_filter_range_of_hasRTwins hr (decide_eq_true_eq.mpr hbt)
        hbt.hasTightRTwins.hasRTwins))

/-- For `r ≥ 1` and `k ≥ 1`, `bttPerm r π < k ↔ ∀ m ≥ k, ¬ HasBlockTightRTwins π r m`. -/
theorem bttPerm_lt_iff {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    bttPerm r π < k ↔ ∀ m ≥ k, ¬ HasBlockTightRTwins π r m := by
  rw [← not_le, le_bttPerm_iff hr hk]
  push Not
  rfl

/-- Every block-tight $r$-twin is a tight $r$-twin, so `bttPerm r π ≤ ttPerm r π`. -/
theorem bttPerm_le_ttPerm {n r : ℕ} (hr : 1 ≤ r) (π : Equiv.Perm (Fin n)) :
    bttPerm r π ≤ ttPerm r π := by
  rcases Nat.eq_zero_or_pos (bttPerm r π) with h0 | hpos
  · omega
  · obtain ⟨m, hkm, hbt⟩ := (le_bttPerm_iff hr hpos π).mp le_rfl
    exact (le_ttPerm_iff hr hpos π).mpr ⟨m, hkm, hbt.hasTightRTwins⟩

/-- The worst-case guaranteed length $bt^{(r)}(n) = \min_{\pi \in S_n} bt^{(r)}(\pi)$ of block
$r$-twins in permutations of length $n$. -/
noncomputable def bt (r n : ℕ) : ℕ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ btPerm r π).min.untopD 0

/-- The worst-case guaranteed length $tt^{(r)}(n) = \min_{\pi \in S_n} tt^{(r)}(\pi)$ of tight
$r$-twins in permutations of length $n$. -/
noncomputable def tt (r n : ℕ) : ℕ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ ttPerm r π).min.untopD 0

/-- The worst-case guaranteed length $btt^{(r)}(n) = \min_{\pi \in S_n} btt^{(r)}(\pi)$ of
block-tight $r$-twins in permutations of length $n$. -/
noncomputable def btt (r n : ℕ) : ℕ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ bttPerm r π).min.untopD 0

private lemma le_min_image_perm_iff {n k : ℕ} (f : Equiv.Perm (Fin n) → ℕ) :
    k ≤ (Finset.univ.image f).min.untopD 0 ↔ ∀ π : Equiv.Perm (Fin n), k ≤ f π := by
  have hne : (Finset.univ.image f).Nonempty := ⟨f 1, Finset.mem_image_of_mem f (Finset.mem_univ 1)⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  rw [hm, WithTop.untopD_coe]
  refine ⟨fun hkm π ↦ hkm.trans ?_, fun hall ↦ ?_⟩
  · have hle := Finset.min_le (Finset.mem_image_of_mem f (Finset.mem_univ π))
    rw [hm] at hle
    exact WithTop.coe_le_coe.mp hle
  · obtain ⟨π₀, _, hπ₀⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
    rw [← hπ₀]
    exact hall π₀

/-- `k ≤ bt r n ↔ ∀ π : Equiv.Perm (Fin n), k ≤ btPerm r π`. -/
theorem le_bt_iff (r n k : ℕ) : k ≤ bt r n ↔ ∀ π : Equiv.Perm (Fin n), k ≤ btPerm r π :=
  le_min_image_perm_iff (btPerm r)

/-- `bt r n < k ↔ ∃ π : Equiv.Perm (Fin n), btPerm r π < k`. -/
theorem bt_lt_iff (r n k : ℕ) : bt r n < k ↔ ∃ π : Equiv.Perm (Fin n), btPerm r π < k := by
  rw [← not_le, le_bt_iff]
  push Not
  rfl

/-- `k ≤ tt r n ↔ ∀ π : Equiv.Perm (Fin n), k ≤ ttPerm r π`. -/
theorem le_tt_iff (r n k : ℕ) : k ≤ tt r n ↔ ∀ π : Equiv.Perm (Fin n), k ≤ ttPerm r π :=
  le_min_image_perm_iff (ttPerm r)

/-- `tt r n < k ↔ ∃ π : Equiv.Perm (Fin n), ttPerm r π < k`. -/
theorem tt_lt_iff (r n k : ℕ) : tt r n < k ↔ ∃ π : Equiv.Perm (Fin n), ttPerm r π < k := by
  rw [← not_le, le_tt_iff]
  push Not
  rfl

/-- `k ≤ btt r n ↔ ∀ π : Equiv.Perm (Fin n), k ≤ bttPerm r π`. -/
theorem le_btt_iff (r n k : ℕ) : k ≤ btt r n ↔ ∀ π : Equiv.Perm (Fin n), k ≤ bttPerm r π :=
  le_min_image_perm_iff (bttPerm r)

/-- `btt r n ≤ tt r n` for `r ≥ 1`. -/
theorem btt_le_tt {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : btt r n ≤ tt r n :=
  (le_tt_iff r n (btt r n)).mpr fun π ↦
    ((le_btt_iff r n (btt r n)).mp le_rfl π).trans (bttPerm_le_ttPerm hr π)

/-- The threshold function $f(r, k) \in \mathbb{N} \cup \{\infty\}$, defined as the least
positive integer $n$ such that every permutation $\pi \in S_n$ contains tight $r$-twins of
length $k$ (and $\infty = \top$ when no such $n$ exists). -/
noncomputable def tightTwinThreshold (r k : ℕ) : ℕ∞ :=
  sInf {N : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ N = (n : ℕ∞) ∧
    ∀ π : Equiv.Perm (Fin n), HasTightRTwins π r k}

/-- If arbitrarily large $n \ge 1$ admit permutations avoiding tight $r$-twins of length $k$, then
`tightTwinThreshold r k = ⊤`. -/
theorem tightTwinThreshold_eq_top_of_forall {r k : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → ∃ π : Equiv.Perm (Fin n), ¬ HasTightRTwins π r k) :
    tightTwinThreshold r k = ⊤ := by
  rw [tightTwinThreshold, sInf_eq_top]
  rintro N ⟨n, hn1, rfl, hall⟩
  obtain ⟨π, hπ⟩ := h n hn1
  exact False.elim (hπ (hall π))

/-- Lower bound criterion: if every $1 \le n < M$ admits a permutation avoiding tight $r$-twins
of length $k$, then `(M : ℕ∞) ≤ tightTwinThreshold r k`. -/
theorem le_tightTwinThreshold_of_lt {r k M : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → n < M → ∃ π : Equiv.Perm (Fin n), ¬ HasTightRTwins π r k) :
    (M : ℕ∞) ≤ tightTwinThreshold r k := by
  rw [tightTwinThreshold, le_sInf_iff]
  rintro N ⟨n, hn1, rfl, hall⟩
  rw [Nat.cast_le]
  by_contra hlt
  obtain ⟨π, hπ⟩ := h n hn1 (not_le.mp hlt)
  exact hπ (hall π)

/-- The largest multiplicity $r_{bt}^{(k)}(\pi)$ such that $\pi \in S_n$ contains block $r$-twins
of length $k$. -/
noncomputable def maxBlockTwinMult {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun r ↦
    @Decidable.decide (HasBlockRTwins π r k) (Classical.propDecidable _)).max.unbotD 0

/-- The largest multiplicity $r_{tt}^{(k)}(\pi)$ such that $\pi \in S_n$ contains tight $r$-twins
of length $k$. -/
noncomputable def maxTightTwinMult {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun r ↦
    @Decidable.decide (HasTightRTwins π r k) (Classical.propDecidable _)).max.unbotD 0

/-- Worst-case guaranteed block-twin multiplicity $r_{bt}^{(k)}(n) = \min_{\pi \in S_n}
r_{bt}^{(k)}(\pi)$. -/
noncomputable def minMaxBlockTwinMult (k n : ℕ) : ℕ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ maxBlockTwinMult k π).min.untopD 0

/-- Worst-case guaranteed tight-twin multiplicity $r_{tt}^{(k)}(n) = \min_{\pi \in S_n}
r_{tt}^{(k)}(\pi)$. -/
noncomputable def minMaxTightTwinMult (k n : ℕ) : ℕ :=
  (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ maxTightTwinMult k π).min.untopD 0

/-- Definitional unfolding of `maxBlockTwinMult`. -/
theorem maxBlockTwinMult_def {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) :
    maxBlockTwinMult k π =
      ((Finset.range (n + 1)).filter fun r ↦
        @Decidable.decide (HasBlockRTwins π r k) (Classical.propDecidable _)).max.unbotD 0 :=
  rfl

/-- Definitional unfolding of `maxTightTwinMult`. -/
theorem maxTightTwinMult_def {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) :
    maxTightTwinMult k π =
      ((Finset.range (n + 1)).filter fun r ↦
        @Decidable.decide (HasTightRTwins π r k) (Classical.propDecidable _)).max.unbotD 0 :=
  rfl

/-- Definitional unfolding of `minMaxBlockTwinMult`. -/
theorem minMaxBlockTwinMult_def (k n : ℕ) :
    minMaxBlockTwinMult k n =
      (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ maxBlockTwinMult k π).min.untopD 0 :=
  rfl

/-- Definitional unfolding of `minMaxTightTwinMult`. -/
theorem minMaxTightTwinMult_def (k n : ℕ) :
    minMaxTightTwinMult k n =
      (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ maxTightTwinMult k π).min.untopD 0 :=
  rfl

/-- For `k ≥ 1` and `r ≥ 1`, `r ≤ maxBlockTwinMult k π ↔ HasBlockRTwins π r k`. -/
theorem le_maxBlockTwinMult_iff {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (π : Equiv.Perm (Fin n)) :
    r ≤ maxBlockTwinMult k π ↔ HasBlockRTwins π r k := by
  classical
  refine ⟨fun hle ↦ ?_, fun hblk ↦ ?_⟩
  · obtain ⟨m, hm, hrm⟩ := exists_mem_of_le_max_filter hr hle
    rw [Finset.mem_filter, decide_eq_true_eq] at hm
    exact hm.2.mono_mult hrm
  · refine max_filter_ge_of_mem ?_
    rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    have hmul : r ≤ n := by
      have := hblk.hasRTwins.mul_le
      nlinarith
    exact ⟨Nat.lt_succ_of_le hmul, hblk⟩

/-- Upper bound `maxTightTwinMult k π ≤ m` when `k ≥ 1` and `m * k ≥ n`. -/
theorem maxTightTwinMult_le_of_mul_ge {n k m : ℕ} (hk : 1 ≤ k) (hmk : n ≤ m * k)
    (π : Equiv.Perm (Fin n)) :
    maxTightTwinMult k π ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos (maxTightTwinMult k π) with h0 | hpos
  · omega
  · obtain ⟨r, hm, hrm⟩ := exists_mem_of_le_max_filter hpos le_rfl
    rw [Finset.mem_filter, decide_eq_true_eq] at hm
    have hmul := hm.2.hasRTwins.mul_le
    nlinarith

/-- Lower bound `1 ≤ maxTightTwinMult k π` whenever `1 ≤ k` and `k ≤ n`. -/
theorem one_le_maxTightTwinMult {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (π : Equiv.Perm (Fin n)) :
    1 ≤ maxTightTwinMult k π := by
  classical
  refine max_filter_ge_of_mem ?_
  rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  exact ⟨Nat.lt_succ_of_le (hk.trans hkn), (hasBlockTightRTwins_one_left hkn π).hasTightRTwins⟩

/-- A sequence of events `E n ⊆ Equiv.Perm (Fin n)` holds **asymptotically almost surely**
(**a.a.s.**) if `(Equiv.Perm.uniformMeasure (Fin n)).real (E n) → 1` as `n → ∞`. -/
def Aas (E : ∀ n : ℕ, Set (Equiv.Perm (Fin n))) : Prop :=
  Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real (E n)) atTop (𝓝 1)

/-- `Aas` is upward closed under event inclusion. -/
theorem Aas.mono {E₁ E₂ : ∀ n : ℕ, Set (Equiv.Perm (Fin n))} (h : ∀ n, E₁ n ⊆ E₂ n)
    (h1 : Aas E₁) : Aas E₂ := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
  · intro n; exact measureReal_mono (h n) (measure_ne_top _ _)
  · intro n
    have hle : (Equiv.Perm.uniformMeasure (Fin n)) (E₂ n) ≤ 1 := prob_le_one
    change (Equiv.Perm.uniformMeasure (Fin n)).real (E₂ n) ≤ 1
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- `Aas` holds when the complementary failure probabilities tend to `0`. -/
theorem aas_of_compl_tendsto_zero {E : ∀ n : ℕ, Set (Equiv.Perm (Fin n))}
    (h : Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real (E n)ᶜ) atTop (𝓝 0)) :
    Aas E := by
  have heq : (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real (E n)) =
      fun n : ℕ ↦ 1 - (Equiv.Perm.uniformMeasure (Fin n)).real (E n)ᶜ := by
    ext n
    rw [measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]
    ring
  rw [Aas, heq]
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin n)).real (E n)ᶜ)
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h
  simpa using hsub

/-- Finite intersection of two `Aas` event families is `Aas`. -/
theorem Aas.inter {E₁ E₂ : ∀ n : ℕ, Set (Equiv.Perm (Fin n))}
    (h1 : Aas E₁) (h2 : Aas E₂) : Aas (fun n ↦ E₁ n ∩ E₂ n) := by
  apply aas_of_compl_tendsto_zero
  have hcompl_eq : ∀ (F : ∀ n : ℕ, Set (Equiv.Perm (Fin n))) (n : ℕ),
      (Equiv.Perm.uniformMeasure (Fin n)).real (F n)ᶜ =
        1 - (Equiv.Perm.uniformMeasure (Fin n)).real (F n) := by
    intro F n
    rw [measureReal_compl MeasurableSpace.measurableSet_top, probReal_univ]
  have hcompl1 : Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real (E₁ n)ᶜ)
      atTop (𝓝 0) := by
    simp_rw [hcompl_eq E₁]
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin n)).real (E₁ n))
        atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub h1
    simpa using hsub
  have hcompl2 : Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real (E₂ n)ᶜ)
      atTop (𝓝 0) := by
    simp_rw [hcompl_eq E₂]
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (Equiv.Perm.uniformMeasure (Fin n)).real (E₂ n))
        atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub h2
    simpa using hsub
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hcompl1.add hcompl2)
  rw [Set.compl_inter]
  exact measureReal_union_le _ _

end Parameters

end Twins

end Papers.arxiv_2105_02591
