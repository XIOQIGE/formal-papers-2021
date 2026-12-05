module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.NearBalanced
public import PaperLib.Combinatorics.Young.RowLens

/-!
# Top-Row Splitting on Young Diagrams and Strictly Antitone Partition Encodings

Formalizes top-row prepending and peeling (`prependTopRows`, `dropTopRows`, `prependSplitEquiv`)
on `YoungDiagram`, even-part partitions (`evens`), and strictly antitone `Fin`-tuple
parameterizations of distinct and distinct-odd partitions used in the Wright and modified Wright
bijections under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02135.prependTopRows`, `Papers.arxiv_2103_02135.dropTopRows`,
  `Papers.arxiv_2103_02135.prependSplitEquiv`: bijection between weakly decreasing top prefixes
  with compatible tail `YoungDiagram`s and `YoungDiagram`, with row-length and cardinality laws.
- `Papers.arxiv_2103_02135.evens`, `Papers.arxiv_2103_02135.mem_evens`,
  `Papers.arxiv_2103_02135.even_of_mem_evens`: partitions into even parts.
- `Papers.arxiv_2103_02135.distinctsEquivStrictPos`,
  `Papers.arxiv_2103_02135.oddDistinctsEquivStrictAnti`,
  `Papers.arxiv_2103_02135.distinctsEquivStrictAnti`,
  `Papers.arxiv_2103_02135.boolProdDistinctsEquivStrictAnti`: strictly antitone `Fin`-tuple
  parameterizations of distinct and distinct-odd partitions.

## Source correspondence

Source file: `main.tex` (Section 5, lines 656–727 and 840):
- Setup for partitions into even parts (`\mathcal{P}_{2_{\{0\}}}`), distinct parts
  (`\mathcal{D}`), and distinct odd parts (`\mathcal{D}_{2_{\{1\}}}`), plus top-row
  decomposition of Ferrers graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

open scoped BigOperators

/-! ### Top-Row Prepending and Peeling on Young Diagrams -/

/-- Antitonicity of prepending `m` weakly decreasing row lengths `f : Fin m → ℕ` above `μ`. -/
theorem prependTopRows_anti {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (μ : YoungDiagram)
    (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) :
    Antitone (fun k : Fin (m + μ.colLen 0) ↦
      if hk : (k : ℕ) < m then f ⟨k, hk⟩ else μ.rowLen ((k : ℕ) - m)) := by
  intro i j hij; dsimp only
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp only [hi, hj, ↓reduceDIte]
  · exact hf (Fin.mk_le_mk.mpr hij)
  · exact (μ.rowLen_anti 0 _ (Nat.zero_le _)).trans (hfit ⟨i, hi⟩)
  · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
  · exact μ.rowLen_anti _ _ (Nat.sub_le_sub_right hij m)

/-- Prepends `m` weakly decreasing rows `f : Fin m → ℕ` above `μ` when `μ.rowLen 0 ≤ f i`. -/
def prependTopRows {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (μ : YoungDiagram)
    (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) : YoungDiagram :=
  YoungDiagram.ofRowLensFin _ (prependTopRows_anti f hf μ hfit)

/-- Definitional expansion of `prependTopRows` via `YoungDiagram.ofRowLensFin`. -/
theorem prependTopRows_def {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (μ : YoungDiagram)
    (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) :
    prependTopRows f hf μ hfit =
      YoungDiagram.ofRowLensFin _ (prependTopRows_anti f hf μ hfit) := by rfl

/-- Row length of `prependTopRows f hf μ hfit` at row index `i : Fin m`. -/
@[simp, grind =] theorem rowLen_prependTopRows_lt {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f)
    (μ : YoungDiagram) (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) (i : Fin m) :
    (prependTopRows f hf μ hfit).rowLen i.1 = f i := by
  rw [prependTopRows_def,
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i.1, Nat.lt_add_right (μ.colLen 0) i.isLt⟩]
  simp [i.isLt]

/-- Row length of `prependTopRows f hf μ hfit` at shifted row index `m + j`. -/
@[simp, grind =] theorem rowLen_prependTopRows_add {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f)
    (μ : YoungDiagram) (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) (j : ℕ) :
    (prependTopRows f hf μ hfit).rowLen (m + j) = μ.rowLen j := by
  rw [prependTopRows_def]; by_cases hj : j < μ.colLen 0
  · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨m + j, Nat.add_lt_add_left hj m⟩]
    simp [Nat.not_lt.mpr (Nat.le_add_right m j)]
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- Row lengths of `prependTopRows f hf μ hfit` at any row index `k`. -/
theorem rowLen_prependTopRows {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (μ : YoungDiagram)
    (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) (k : ℕ) :
    (prependTopRows f hf μ hfit).rowLen k =
      if hk : k < m then f ⟨k, hk⟩ else μ.rowLen (k - m) := by
  by_cases hk : k < m
  · simp [hk, rowLen_prependTopRows_lt f hf μ hfit ⟨k, hk⟩]
  · simp only [hk, ↓reduceDIte]; have hkm : m + (k - m) = k := by omega
    rw [← hkm, rowLen_prependTopRows_add, Nat.add_sub_cancel_left]

/-- Total cell count of `prependTopRows f hf μ hfit`. -/
@[simp] theorem card_prependTopRows {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) (μ : YoungDiagram)
    (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) :
    (prependTopRows f hf μ hfit).card = (∑ i : Fin m, f i) + μ.card := by
  rw [prependTopRows_def, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [i.isLt]
  · rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Nat.not_lt.mpr (Nat.le_add_right m j.1)]

/-- Antitonicity of the shifted row lengths `j ↦ γ.rowLen (m + j)` after dropping `m` rows. -/
theorem dropTopRows_anti (m : ℕ) (γ : YoungDiagram) :
    Antitone (fun j : Fin (γ.colLen 0 - m) ↦ γ.rowLen (m + j.1)) :=
  fun _ _ hij ↦ γ.rowLen_anti _ _ (Nat.add_le_add_left hij m)

/-- Drops the top `m` rows of a Young diagram `γ`. -/
def dropTopRows (m : ℕ) (γ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun j : Fin (γ.colLen 0 - m) ↦ γ.rowLen (m + j.1))
    (dropTopRows_anti m γ)

/-- Definitional expansion of `dropTopRows` via `YoungDiagram.ofRowLensFin`. -/
theorem dropTopRows_def (m : ℕ) (γ : YoungDiagram) : dropTopRows m γ =
    YoungDiagram.ofRowLensFin (fun j : Fin (γ.colLen 0 - m) ↦ γ.rowLen (m + j.1))
      (dropTopRows_anti m γ) := by rfl

/-- Row length of `dropTopRows m γ` at row index `j`. -/
@[simp, grind =] theorem rowLen_dropTopRows (m : ℕ) (γ : YoungDiagram) (j : ℕ) :
    (dropTopRows m γ).rowLen j = γ.rowLen (m + j) := by
  rw [dropTopRows_def]; by_cases hj : j < γ.colLen 0 - m
  · exact YoungDiagram.rowLen_ofRowLensFin _ (dropTopRows_anti m γ) ⟨j, hj⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hj),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- Column `0` length of `dropTopRows m γ`. -/
@[simp] theorem colLen_zero_dropTopRows (m : ℕ) (γ : YoungDiagram) :
    (dropTopRows m γ).colLen 0 = γ.colLen 0 - m := by
  refine le_antisymm
    (by rw [dropTopRows_def]; exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _) ?_
  by_cases hm : m < γ.colLen 0
  · have hpos : 0 < (dropTopRows m γ).rowLen (γ.colLen 0 - m - 1) := by
      rw [rowLen_dropTopRows]
      exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos); omega
  · omega

/-- Dropping `m` rows cancels prepending `m` rows. -/
@[simp] theorem dropTopRows_prependTopRows {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f)
    (μ : YoungDiagram) (hfit : ∀ i : Fin m, μ.rowLen 0 ≤ f i) :
    dropTopRows m (prependTopRows f hf μ hfit) = μ :=
  YoungDiagram.rowLen_injective
    (funext fun j ↦ by rw [rowLen_dropTopRows, rowLen_prependTopRows_add])

/-- Prepending the top `m` rows of `γ` back onto `dropTopRows m γ` recovers `γ`. -/
theorem prependTopRows_dropTopRows (m : ℕ) (γ : YoungDiagram) :
    let f : Fin m → ℕ := fun i ↦ γ.rowLen i.1
    let hf : Antitone f := fun _ _ hij ↦ γ.rowLen_anti _ _ hij
    prependTopRows f hf (dropTopRows m γ)
      (fun i ↦ by rw [rowLen_dropTopRows, add_zero]; exact γ.rowLen_anti _ _ i.isLt.le) = γ := by
  intro f hf; refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_); by_cases hk : k < m
  · exact rowLen_prependTopRows_lt f hf (dropTopRows m γ) _ ⟨k, hk⟩
  · have hkm : m + (k - m) = k := by omega
    rw [← hkm, rowLen_prependTopRows_add f hf (dropTopRows m γ), rowLen_dropTopRows, hkm]

/-- Equivalence peeling/prepending the top `m` rows of a Young diagram: `γ` corresponds to
a weakly decreasing prefix `f : Fin m → ℕ` and tail `μ` with `μ.rowLen 0 ≤ f i`. -/
def prependSplitEquiv (m : ℕ) : { x : (Fin m → ℕ) × YoungDiagram //
      Antitone x.1 ∧ ∀ i : Fin m, x.2.rowLen 0 ≤ x.1 i } ≃ YoungDiagram where
  toFun x := prependTopRows x.1.1 x.2.1 x.1.2 x.2.2
  invFun γ := ⟨(fun i : Fin m ↦ γ.rowLen i.1, dropTopRows m γ),
    fun _ _ hij ↦ γ.rowLen_anti _ _ hij,
    fun i ↦ by rw [rowLen_dropTopRows, add_zero]; exact γ.rowLen_anti _ _ i.isLt.le⟩
  left_inv x := Subtype.ext (Prod.ext
    (funext fun i ↦ rowLen_prependTopRows_lt x.1.1 x.2.1 x.1.2 x.2.2 i)
    (dropTopRows_prependTopRows x.1.1 x.2.1 x.1.2 x.2.2))
  right_inv γ := prependTopRows_dropTopRows m γ

/-- Forward evaluation of `prependSplitEquiv m`. -/
@[simp] theorem prependSplitEquiv_apply (m : ℕ) (x : { x : (Fin m → ℕ) × YoungDiagram //
      Antitone x.1 ∧ ∀ i : Fin m, x.2.rowLen 0 ≤ x.1 i }) :
    prependSplitEquiv m x = prependTopRows x.1.1 x.2.1 x.1.2 x.2.2 := by rfl

/-- First projection of `(prependSplitEquiv m).symm γ`. -/
@[simp] theorem prependSplitEquiv_symm_apply_fst (m : ℕ) (γ : YoungDiagram) (i : Fin m) :
    ((prependSplitEquiv m).symm γ).1.1 i = γ.rowLen i.1 := by rfl

/-- Second projection of `(prependSplitEquiv m).symm γ`. -/
@[simp] theorem prependSplitEquiv_symm_apply_snd (m : ℕ) (γ : YoungDiagram) :
    ((prependSplitEquiv m).symm γ).1.2 = dropTopRows m γ := by rfl

/-- Cell-count formula for `prependSplitEquiv m` in terms of the prefix sum and tail diagram. -/
theorem card_prependSplitEquiv (m : ℕ) (x : { x : (Fin m → ℕ) × YoungDiagram //
      Antitone x.1 ∧ ∀ i : Fin m, x.2.rowLen 0 ≤ x.1 i }) :
    (prependSplitEquiv m x).card = (∑ i : Fin m, x.1.1 i) + x.1.2.card :=
  card_prependTopRows x.1.1 x.2.1 x.1.2 x.2.2

/-- Cell-count decomposition of `γ` into its top `m` rows and `dropTopRows m γ`. -/
theorem card_prependSplitEquiv_symm (m : ℕ) (γ : YoungDiagram) :
    γ.card = (∑ i : Fin m, γ.rowLen i.1) + (dropTopRows m γ).card := by
  have h := card_prependSplitEquiv m ((prependSplitEquiv m).symm γ)
  rw [(prependSplitEquiv m).apply_symm_apply γ] at h; exact h

/-! ### Strictly Antitone Parameterizations of Distinct and Even Partitions -/

/-- The finset of partitions of `n` into even parts (`\mathcal{P}_{2_{\{0\}}}`). -/
@[expose] def evens (n : ℕ) : Finset n.Partition := Nat.Partition.restricted n Even

/-- Definitional expansion of `evens n` as `Nat.Partition.restricted n Even`. -/
theorem evens_def (n : ℕ) : evens n = Nat.Partition.restricted n Even := rfl

/-- Membership characterization for `evens n`. -/
@[simp, grind =] theorem mem_evens {n : ℕ} {π : n.Partition} :
    π ∈ evens n ↔ ∀ a ∈ π.parts, Even a := by
  simp [evens_def, Nat.Partition.restricted]

private theorem even_sum_of_forall_even {s : Multiset ℕ} (hs : ∀ a ∈ s, Even a) : Even s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact (hs a (Multiset.mem_cons_self a t)).add
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

/-- Any partition into even parts sums to an even integer. -/
theorem even_of_mem_evens {n : ℕ} {π : n.Partition} (hπ : π ∈ evens n) : Even n :=
  π.parts_sum ▸ even_sum_of_forall_even (mem_evens.mp hπ)

/-- A duplicate-free weakly decreasing list gives a strictly antitone function on `Fin`. -/
theorem strictAnti_of_nodup_pairwise_ge {s : List ℕ} (hn : s.Nodup) (hp : s.Pairwise (· ≥ ·)) :
    StrictAnti (fun i : Fin s.length ↦ s[i.1]) := by
  intro i j hij; have hge := (List.pairwise_iff_getElem.mp hp) i.1 j.1 i.isLt j.isLt hij
  have hne : s[i.1] ≠ s[j.1] := fun heq ↦ by
    have := (List.nodup_iff_injective_getElem.mp hn)
      (a₁ := ⟨i.1, i.isLt⟩) (a₂ := ⟨j.1, j.isLt⟩) heq
    exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hij)
  dsimp only; omega

/-- `List.ofFn f` of a strictly antitone tuple is weakly decreasing. -/
theorem pairwise_ge_ofFn_strictAnti {l : ℕ} {f : Fin l → ℕ} (hf : StrictAnti f) :
    (List.ofFn f).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  rw [List.getElem_ofFn, List.getElem_ofFn]; exact (hf (Fin.mk_lt_mk.mpr hij)).le

/-- `List.ofFn f` of a strictly antitone tuple is duplicate-free. -/
theorem nodup_ofFn_strictAnti {l : ℕ} {f : Fin l → ℕ} (hf : StrictAnti f) :
    (List.ofFn f).Nodup := by
  rw [List.nodup_iff_injective_getElem]; rintro ⟨i, hi⟩ ⟨j, hj⟩ heq; dsimp only at heq
  rw [List.getElem_ofFn, List.getElem_ofFn] at heq
  have hval : (⟨i, by simpa using hi⟩ : Fin l) = ⟨j, by simpa using hj⟩ := hf.injective heq
  exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) hval)

/-- Sorting a weakly decreasing list as a multiset recovers the list. -/
theorem sort_coe_of_pairwise_ge {s : List ℕ} (hs : s.Pairwise (· ≥ ·)) :
    (s : Multiset ℕ).sort (· ≥ ·) = s := by
  have hp := Multiset.coe_eq_coe.mp (Multiset.sort_eq (s : Multiset ℕ) (· ≥ ·))
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega) (Multiset.pairwise_sort _ _) hs hp

/-- Extensionality for `Σ l : ℕ, { f : Fin l → ℕ // P l f }`. -/
theorem sigma_fin_subtype_ext {P : ∀ l : ℕ, (Fin l → ℕ) → Prop}
    {x y : Σ l : ℕ, { f : Fin l → ℕ // P l f }} (hl : x.1 = y.1)
    (hf : ∀ i : Fin x.1, x.2.1 i = y.2.1 ⟨i.1, hl ▸ i.isLt⟩) : x = y := by
  rcases x with ⟨l₁, ⟨f₁, p₁⟩⟩; rcases y with ⟨l₂, ⟨f₂, p₂⟩⟩
  dsimp at hl hf; subst hl; exact congrArg (Sigma.mk l₁) (Subtype.ext (funext hf))

/-- Bijection between partitions of `n` into distinct parts and strictly decreasing positive
`Fin l → ℕ` tuples summing to `n`. -/
def distinctsEquivStrictPos (n : ℕ) :
    { d : Nat.Partition n // d ∈ Nat.Partition.distincts n } ≃
      Σ l : ℕ, { c : Fin l → ℕ // StrictAnti c ∧ (∀ i : Fin l, 0 < c i) ∧ ∑ i : Fin l, c i = n }
    where
  toFun d :=
    let s := d.1.parts.sort (· ≥ ·)
    have hnd : s.Nodup := (Multiset.sort_eq d.1.parts (· ≥ ·) ▸ by
      simpa [Nat.Partition.distincts] using d.2 : ((s : Multiset ℕ)).Nodup)
    ⟨s.length, ⟨fun i ↦ s[i.1],
      strictAnti_of_nodup_pairwise_ge hnd (Multiset.pairwise_sort d.1.parts (· ≥ ·)),
      fun i ↦ d.1.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem i.isLt)),
      by rw [← List.sum_ofFn, List.ofFn_getElem, Nat.Partition.sum_sort_parts]⟩⟩
  invFun x :=
    ⟨⟨List.ofFn x.2.1, fun hi ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hi); exact x.2.2.2.1 j,
      by rw [Multiset.sum_coe, List.sum_ofFn, x.2.2.2.2]⟩,
      by have hnd := nodup_ofFn_strictAnti x.2.2.1
         simpa [Nat.Partition.distincts, Multiset.coe_nodup] using hnd⟩
  left_inv d := Subtype.ext (Nat.Partition.ext (by
    change ((List.ofFn (fun i : Fin (d.1.parts.sort (· ≥ ·)).length ↦
      (d.1.parts.sort (· ≥ ·))[i.1]) : List ℕ) : Multiset ℕ) = d.1.parts
    rw [List.ofFn_getElem, Multiset.sort_eq]))
  right_inv x := by
    have hsort : (List.ofFn x.2.1 : Multiset ℕ).sort (· ≥ ·) = List.ofFn x.2.1 :=
      sort_coe_of_pairwise_ge (pairwise_ge_ofFn_strictAnti x.2.2.1)
    have hlen : ((List.ofFn x.2.1 : Multiset ℕ).sort (· ≥ ·)).length = x.1 := by
      rw [hsort, List.length_ofFn]
    refine sigma_fin_subtype_ext hlen fun i ↦ ?_
    change ((List.ofFn x.2.1 : Multiset ℕ).sort (· ≥ ·))[i.1] = x.2.1 ⟨i.1, _⟩
    simp_rw [hsort, List.getElem_ofFn]

/-- `d ∈ oddDistincts n` iff every entry of `distinctsEquivStrictPos n d` is odd. -/
theorem odd_mem_iff_strictPos {n : ℕ}
    (d : { d : Nat.Partition n // d ∈ Nat.Partition.distincts n }) :
    d.1 ∈ Nat.Partition.oddDistincts n ↔ ∀ i : Fin (distinctsEquivStrictPos n d).1,
      ¬ Even ((distinctsEquivStrictPos n d).2.1 i) := by
  have hd : d.1 ∈ Nat.Partition.distincts n := d.2
  simp only [Nat.Partition.oddDistincts, Finset.mem_inter, Nat.Partition.odds,
    Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, hd, and_true]
  refine ⟨fun h i ↦ h _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem i.isLt)),
    fun h p hp ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hp)
  exact h ⟨i, hi⟩

/-- Bijection between partitions of `n` into distinct odd parts (`oddDistincts n`) and pairs
`(l, a)` with `a : Fin l → ℕ` strictly antitone and `∑ i, (2 * a i + 1) = n`. -/
def oddDistinctsEquivStrictAnti (n : ℕ) :
    { d : Nat.Partition n // d ∈ Nat.Partition.oddDistincts n } ≃
      Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a ∧ ∑ i : Fin l, (2 * a i + 1) = n } :=
  (show { d : Nat.Partition n // d ∈ Nat.Partition.oddDistincts n } ≃
      { d : { d : Nat.Partition n // d ∈ Nat.Partition.distincts n } //
        ∀ i : Fin (distinctsEquivStrictPos n d).1, ¬ Even ((distinctsEquivStrictPos n d).2.1 i) }
    from { toFun := fun d ↦
             ⟨⟨d.1, (Finset.mem_inter.mp d.2).2⟩, (odd_mem_iff_strictPos _).mp d.2⟩
           invFun := fun p ↦ ⟨p.1.1, (odd_mem_iff_strictPos p.1).mpr p.2⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans
  ((Equiv.subtypeEquiv (distinctsEquivStrictPos n)
      (q := fun x ↦ ∀ i : Fin x.1, ¬ Even (x.2.1 i)) fun _ ↦ Iff.rfl).trans
  (show { x : Σ l : ℕ, { c : Fin l → ℕ //
        StrictAnti c ∧ (∀ i : Fin l, 0 < c i) ∧ ∑ i : Fin l, c i = n } //
      ∀ i : Fin x.1, ¬ Even (x.2.1 i) } ≃
    Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a ∧ ∑ i : Fin l, (2 * a i + 1) = n } from
  { toFun := fun ⟨⟨l, ⟨c, hc, _, hsum⟩⟩, hodd⟩ ↦
      ⟨l, ⟨fun i ↦ (c i - 1) / 2, fun i j hij ↦ by
        have hlt := hc hij; rcases Nat.not_even_iff_odd.mp (hodd i) with ⟨ki, hki⟩
        rcases Nat.not_even_iff_odd.mp (hodd j) with ⟨kj, hkj⟩
        dsimp only at hki hkj ⊢; rw [hki, hkj] at hlt ⊢; omega,
        by trans ∑ i : Fin l, c i
           · exact Finset.sum_congr rfl fun i _ ↦ by
               rcases Nat.not_even_iff_odd.mp (hodd i) with ⟨k, hk⟩
               dsimp only at hk ⊢; rw [hk]; omega
           · exact hsum⟩⟩
    invFun := fun ⟨l, ⟨a, ha, hsum⟩⟩ ↦
      ⟨⟨l, ⟨fun i ↦ 2 * a i + 1, fun _ _ hij ↦ by have := ha hij; dsimp only; omega,
        fun _ ↦ Nat.succ_pos _, hsum⟩⟩,
        fun i h ↦ by rcases h with ⟨k, hk⟩; dsimp only at hk; omega⟩
    left_inv := fun ⟨⟨l, ⟨c, hc, hpos, hsum⟩⟩, hodd⟩ ↦ by
      refine Subtype.ext (sigma_fin_subtype_ext rfl fun i ↦ ?_)
      rcases Nat.not_even_iff_odd.mp (hodd i) with ⟨k, hk⟩; dsimp only at hk ⊢; rw [hk]; omega
    right_inv := fun ⟨l, ⟨a, ha, hsum⟩⟩ ↦ by
      refine sigma_fin_subtype_ext rfl fun i ↦ ?_; dsimp; omega }))

/-- Parts multiset of `(oddDistinctsEquivStrictAnti n).symm` applied to a strictly antitone
tuple `a : Fin l → ℕ`. -/
@[simp] theorem oddDistinctsEquivStrictAnti_symm_parts {n l : ℕ} (a : Fin l → ℕ)
    (ha : StrictAnti a) (hsum : ∑ i : Fin l, (2 * a i + 1) = n) :
    ((oddDistinctsEquivStrictAnti n).symm ⟨l, ⟨a, ha, hsum⟩⟩).1.parts =
      (List.ofFn (fun i : Fin l ↦ 2 * a i + 1) : Multiset ℕ) := by
  dsimp [oddDistinctsEquivStrictAnti, distinctsEquivStrictPos]; rfl

/-- Bijection between partitions of `n` into distinct parts (`distincts n`) and pairs `(l, a)`
with `a : Fin l → ℕ` strictly antitone and `∑ i, (a i + 1) = n`. -/
def distinctsEquivStrictAnti (n : ℕ) :
    { d : Nat.Partition n // d ∈ Nat.Partition.distincts n } ≃
      Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a ∧ ∑ i : Fin l, (a i + 1) = n } :=
  (distinctsEquivStrictPos n).trans
    { toFun := fun x ↦ ⟨x.1, ⟨fun i ↦ x.2.1 i - 1,
        fun i j hij ↦ by
          have := x.2.2.1 hij; have := x.2.2.2.1 i; have := x.2.2.2.1 j; dsimp only; omega,
        by trans ∑ i : Fin x.1, x.2.1 i
           · exact Finset.sum_congr rfl fun i _ ↦ by have := x.2.2.2.1 i; dsimp only; omega
           · exact x.2.2.2.2⟩⟩
      invFun := fun y ↦ ⟨y.1, ⟨fun i ↦ y.2.1 i + 1,
        fun _ _ hij ↦ by have := y.2.2.1 hij; dsimp only; omega, fun _ ↦ Nat.succ_pos _, y.2.2.2⟩⟩
      left_inv := fun x ↦ sigma_fin_subtype_ext rfl fun i ↦ by
        have := x.2.2.2.1 i; dsimp; omega
      right_inv := fun y ↦ sigma_fin_subtype_ext rfl fun i ↦ by dsimp }

/-- Appending `0` to a strictly antitone positive tuple preserves strict antitonicity. -/
theorem strictAnti_snoc_zero {l : ℕ} {c : Fin l → ℕ} (hc : StrictAnti c)
    (hpos : ∀ i : Fin l, 0 < c i) : StrictAnti (Fin.snoc c 0) := by
  intro i j hij; cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases with
    | last => exact absurd hij (lt_irrefl _)
    | cast j => exact absurd (hij.trans (Fin.castSucc_lt_last j)) (lt_irrefl _)
  | cast i => cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hpos i
    | cast j => simp only [Fin.snoc_castSucc]; exact hc (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- If a strictly antitone `b : Fin l → ℕ` is not everywhere positive, `l > 0`, its last entry
is `0`, and all preceding entries are positive. -/
theorem zero_at_last_of_not_forall_pos {l : ℕ} {b : Fin l → ℕ} (hb : StrictAnti b)
    (hnot : ¬ ∀ i : Fin l, 0 < b i) : 0 < l ∧ (∀ j : Fin (l - 1), 0 < b ⟨j.1, by omega⟩) ∧
      b ⟨l - 1, by push Not at hnot; rcases hnot with ⟨i, _⟩
                   exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ = 0 := by
  push Not at hnot; rcases hnot with ⟨i₀, hi₀⟩; have hl : 0 < l := Nat.zero_lt_of_lt i₀.isLt
  have hlast : b ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ = 0 := by
    by_contra hne; rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i₀.isLt) with heq | hlt
    · have : i₀ = ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ := Fin.ext heq; subst this; omega
    · have := hb (show i₀ < ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ from Fin.mk_lt_mk.mpr hlt); omega
  refine ⟨hl, fun j ↦ ?_, hlast⟩
  have := hb (show (⟨j.1, by omega⟩ : Fin l) < ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ from
    Fin.mk_lt_mk.mpr j.isLt); omega

/-- Forward map for `boolProdDistinctsEquivStrictAnti`: leaves `false` unchanged and appends `0`
for `true`. -/
def boolSnocZero {n : ℕ} :
    Bool × (Σ l : ℕ, { c : Fin l → ℕ // StrictAnti c ∧ (∀ i : Fin l, 0 < c i) ∧ ∑ i, c i = n }) →
      Σ l : ℕ, { b : Fin l → ℕ // StrictAnti b ∧ ∑ i : Fin l, b i = n }
  | (false, ⟨l, ⟨c, hc, _, hsum⟩⟩) => ⟨l, ⟨c, hc, hsum⟩⟩
  | (true, ⟨l, ⟨c, hc, hpos, hsum⟩⟩) =>
    ⟨l + 1, ⟨Fin.snoc c 0, strictAnti_snoc_zero hc hpos, by
      rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hsum]⟩⟩

/-- Inverse map for `boolProdDistinctsEquivStrictAnti`: returns `false` when all entries are
positive and `true` after dropping the trailing `0` otherwise. -/
def strictAntiToBoolSnoc {n : ℕ}
    (x : Σ l : ℕ, { b : Fin l → ℕ // StrictAnti b ∧ ∑ i : Fin l, b i = n }) :
    Bool × (Σ l : ℕ, { c : Fin l → ℕ // StrictAnti c ∧ (∀ i : Fin l, 0 < c i) ∧ ∑ i, c i = n }) :=
  if hpos : ∀ i : Fin x.1, 0 < x.2.1 i then (false, ⟨x.1, ⟨x.2.1, x.2.2.1, hpos, x.2.2.2⟩⟩)
  else have hz := zero_at_last_of_not_forall_pos x.2.2.1 hpos
    (true, ⟨x.1 - 1, ⟨fun j ↦ x.2.1 ⟨j.1, by omega⟩, fun _ _ hij ↦ x.2.2.1 (Fin.mk_lt_mk.mpr hij),
      hz.2.1, by
        have hcast := Fin.sum_congr' x.2.1 (Nat.sub_add_cancel hz.1)
        rw [Fin.sum_univ_castSucc] at hcast
        have hlast : x.2.1 ((Fin.last (x.1 - 1)).cast (Nat.sub_add_cancel hz.1)) = 0 := hz.2.2
        have hsum1 : (∑ i : Fin (x.1 - 1), x.2.1 (i.castSucc.cast (Nat.sub_add_cancel hz.1))) =
            ∑ j : Fin (x.1 - 1), x.2.1 ⟨j.1, by omega⟩ := rfl
        rw [hlast, add_zero, hsum1] at hcast; exact hcast.trans x.2.2.2⟩⟩)

/-- Bijection between `Bool × { d // d ∈ distincts n }` and pairs `(l, b)` with
`b : Fin l → ℕ` strictly antitone and `∑ i, b i = n` (where `Bool.true` appends `0`). -/
def boolProdDistinctsEquivStrictAnti (n : ℕ) :
    Bool × { d : Nat.Partition n // d ∈ Nat.Partition.distincts n } ≃
      Σ l : ℕ, { b : Fin l → ℕ // StrictAnti b ∧ ∑ i : Fin l, b i = n } :=
  (Equiv.prodCongr (Equiv.refl Bool) (distinctsEquivStrictPos n)).trans
    { toFun := boolSnocZero, invFun := strictAntiToBoolSnoc
      left_inv := fun ⟨flag, ⟨l, ⟨c, hc, hpos, hsum⟩⟩⟩ ↦ by
        cases flag with
        | false => dsimp [boolSnocZero, strictAntiToBoolSnoc]; rw [dite_eq_left hpos]
        | true =>
          dsimp [boolSnocZero, strictAntiToBoolSnoc]
          have hnot : ¬ ∀ i : Fin (l + 1), 0 < Fin.snoc c 0 i := fun h ↦ by
            have := h (Fin.last l); rw [Fin.snoc_last] at this; exact lt_irrefl 0 this
          rw [dite_eq_right hnot]
          refine Prod.ext rfl (sigma_fin_subtype_ext (Nat.add_sub_cancel l 1) fun i ↦ ?_)
          have hi' : i.1 < l := i.isLt; dsimp only
          rw [show (⟨i.1, by omega⟩ : Fin (l + 1)) = (⟨i.1, hi'⟩ : Fin l).castSucc from rfl,
            Fin.snoc_castSucc]
      right_inv := fun ⟨l, ⟨b, hb, hsum⟩⟩ ↦ by
        dsimp [strictAntiToBoolSnoc]; by_cases hpos : ∀ i : Fin l, 0 < b i
        · rw [dite_eq_left hpos]; rfl
        · rw [dite_eq_right hpos]; dsimp [boolSnocZero]
          have hz := zero_at_last_of_not_forall_pos hb hpos
          refine sigma_fin_subtype_ext (Nat.sub_add_cancel hz.1) fun i ↦ ?_; dsimp only
          by_cases hi : i.1 < l - 1
          · rw [show i = (⟨i.1, hi⟩ : Fin (l - 1)).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
            rfl
          · have hi' : i.1 < l - 1 + 1 := i.isLt; change i.1 < l - 1 + 1 at hi'
            have hval : i.1 = (Fin.last (l - 1)).1 := by dsimp [Fin.last]; omega
            rw [Fin.ext hval, Fin.snoc_last]
            exact (hz.2.2).symm.trans (congrArg b (Fin.ext (by simp))) }

end Papers.arxiv_2103_02135
