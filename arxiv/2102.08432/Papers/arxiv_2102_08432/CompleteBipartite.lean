module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinya Fujita, Sergey Kitaev, Shizuka Sato,
   Li-Da Tong, "On properly ordered coloring of vertices in a vertex-weighted graph",
   arXiv:2102.08432, https://arxiv.org/abs/2102.08432, DOI:
   https://doi.org/10.1007/s11083-021-09554-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08432.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Bounded-Weight POC Chromatic Number of Complete Bipartite Graphs

This module formalizes Theorem `\ref{compl-bipart-theorem}` of Fujita–Kitaev–Sato–Tong
(`arXiv:2102.08432`) under standard Lean axioms, proving that for `1 ≤ m ≤ n` and `2 * m + 1 ≤ t`,
$$\chi_{POC}(K_{m,n}; t) = \min(m + n, 2m + 1).$$

## Main declarations

- `pocColorable_iso`, `chiPOC_iso`, `chiPOCBound_iso`: graph-isomorphism invariance of
  `POCColorable`, `chiPOC`, and `chiPOCBound`.
- `length_le_chiPOCBound_of_adj_chain`, `walk_support_length_le_chiPOCBound`: a simple path of
  order `k ≤ t` forces `k ≤ chiPOCBound G t` via a strictly increasing weight assignment along the
  path.
- `zigzagMap`, `zigzagVerts`, `exists_zigzagPath_completeBipartiteGraph`: explicit alternating
  simple path in `completeBipartiteGraph (Fin m) (Fin n)` of order `min (m + n) (2 * m + 1)`.
- `chiPOC_completeBipartiteGraph_le`: bipartite color-interleaving POC proving
  `chiPOC (completeBipartiteGraph A B) w ≤ 2 * Fintype.card A + 1` for every weighting `w`.
- `chiPOCBound_completeBipartiteGraph_fin`, `chiPOCBound_completeBipartiteGraph`,
  `chiPOCBound_completeBipartiteGraph_symm`: Theorem `\ref{compl-bipart-theorem}` for
  `completeBipartiteGraph (Fin m) (Fin n)` and general finite types `A`, `B`.

## Source correspondence

- `main.tex` (lines 185–202):
  - Section 3, Theorem `\ref{compl-bipart-theorem}` and its proof.
-/

public section

open Finset Function

namespace Papers.arxiv_2102_08432

section IsomorphismAndPathBounds

variable {V W α β : Type*}

/-- Graph isomorphisms preserve `POCColorable` along pulled-back weight functions. -/
theorem pocColorable_iso [LT α] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {w : W → α} {θ : ℕ} :
    POCColorable G (w ∘ φ) θ ↔ POCColorable H w θ := by
  rw [pocColorable_iff, pocColorable_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ φ.symm, isPOC_iff.mpr fun u v huv ↦ ?_⟩
    have h := isPOC_iff.mp hc (φ.symm.map_adj_iff.mpr huv)
    simpa only [Function.comp_apply, RelIso.apply_symm_apply] using h
  · rintro ⟨c, hc⟩
    exact ⟨c ∘ φ, hc.comp_hom φ.toHom⟩

/-- Graph isomorphisms preserve `chiPOC` along pulled-back weight functions. -/
theorem chiPOC_iso [LT α] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (w : W → α) :
    chiPOC G (w ∘ φ) = chiPOC H w := by
  simp only [chiPOC_def, pocColorable_iso φ]

/-- Graph isomorphisms preserve the bounded-weight POC chromatic invariant `chiPOCBound`. -/
theorem chiPOCBound_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (t : ℕ) :
    chiPOCBound G t = chiPOCBound H t := by
  rw [chiPOCBound_def, chiPOCBound_def]
  congr 1; ext k
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ φ.symm, ?_⟩
    have hw : (w ∘ φ.symm) ∘ φ = w := by ext x; simp
    conv_rhs => rw [← hw]
    exact (chiPOC_iso φ (w ∘ φ.symm)).symm
  · rintro ⟨w, rfl⟩
    exact ⟨w ∘ φ, chiPOC_iso φ w⟩

/-- Along a consecutively adjacent sequence of vertices with strictly increasing weights, any POC
assigns strictly increasing colors. -/
theorem IsPOC.strictMono_on_weight_chain [LT α] [Preorder β] {G : SimpleGraph V}
    {w : V → α} {c : V → β} (hc : IsPOC G w c) {k : ℕ} (v : Fin k → V)
    (hadj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, Nat.lt_of_succ_lt hi⟩) (v ⟨i + 1, hi⟩))
    (hw : ∀ i : ℕ, (hi : i + 1 < k) → w (v ⟨i, Nat.lt_of_succ_lt hi⟩) < w (v ⟨i + 1, hi⟩)) :
    StrictMono (c ∘ v) := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ hid : i.val + d < k, 0 < d →
      c (v i) < c (v ⟨i.val + d, hid⟩) := by
    intro d
    induction d with
    | zero => intro _ h0; omega
    | succ d ih =>
      intro hid _
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact hc.lt_of_adj (hadj i.val hid) (hw i.val hid)
      · exact (ih (Nat.lt_of_succ_lt hid) hd).trans
          (hc.lt_of_adj (hadj (i.val + d) hid) (hw (i.val + d) hid))
  have hdiff : i.val + (j.val - i.val) < k := by omega
  have hlt := hstep (j.val - i.val) hdiff (by omega)
  have hfin : (⟨i.val + (j.val - i.val), hdiff⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  simpa only [Function.comp_apply, hfin] using hlt

/-- Any consecutively adjacent injective sequence of `k` vertices with `k ≤ t` gives the lower
bound `k ≤ chiPOCBound G t` by assigning strictly increasing weights along the sequence. -/
theorem length_le_chiPOCBound_of_adj_chain [Finite V] {G : SimpleGraph V}
    {k t : ℕ} (v : Fin k → V) (hv : Injective v)
    (hadj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (v ⟨i, Nat.lt_of_succ_lt hi⟩) (v ⟨i + 1, hi⟩))
    (hkt : k ≤ t) : k ≤ chiPOCBound G t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · have htpos : 0 < t := Nat.lt_of_lt_of_le hk hkt
    classical
    let w : V → Fin t := fun x ↦
      if h : ∃ i : Fin k, v i = x then
        ⟨(Classical.choose h).val, Nat.lt_of_lt_of_le (Classical.choose h).isLt hkt⟩
      else ⟨0, htpos⟩
    have hw_apply : ∀ i : Fin k, (w (v i)).val = i.val := by
      intro i
      have h : ∃ j : Fin k, v j = v i := ⟨i, rfl⟩
      have hw_eq : w (v i) =
          ⟨(Classical.choose h).val, Nat.lt_of_lt_of_le (Classical.choose h).isLt hkt⟩ := by
        simp only [w, h, ↓reduceDIte]
      rw [hw_eq]
      exact congrArg Fin.val (hv (Classical.choose_spec h))
    have hw_lt : ∀ i : ℕ, (hi : i + 1 < k) →
        w (v ⟨i, Nat.lt_of_succ_lt hi⟩) < w (v ⟨i + 1, hi⟩) := by
      intro i hi
      change (w (v ⟨i, Nat.lt_of_succ_lt hi⟩)).val < (w (v ⟨i + 1, hi⟩)).val
      rw [hw_apply, hw_apply]
      exact Nat.lt_succ_self i
    obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC G w)
    have hstrict : StrictMono (c ∘ v) := hc.strictMono_on_weight_chain v hadj hw_lt
    have hle : k ≤ chiPOC G w := by
      have hcard := Fintype.card_le_of_injective (c ∘ v) hstrict.injective
      simpa only [Fintype.card_fin] using hcard
    exact hle.trans (chiPOC_le_chiPOCBound G w)

/-- Build a walk in `G` from a sequence `v : ℕ → V` of consecutively adjacent vertices. -/
def walkOfChain {G : SimpleGraph V} (v : ℕ → V) :
    ∀ d : ℕ, (∀ i < d, G.Adj (v i) (v (i + 1))) → G.Walk (v 0) (v d)
  | 0, _ => .nil
  | d + 1, h =>
    .cons (h 0 (Nat.zero_lt_succ d))
      (walkOfChain (fun i ↦ v (i + 1)) d fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))

/-- The support of `walkOfChain v d h` is the list `[v 0, v 1, ..., v d]`. -/
@[simp]
theorem walkOfChain_support {G : SimpleGraph V} (v : ℕ → V) (d : ℕ)
    (h : ∀ i < d, G.Adj (v i) (v (i + 1))) :
    (walkOfChain v d h).support = List.ofFn fun i : Fin (d + 1) ↦ v i.val := by
  induction d generalizing v with
  | zero => simp [walkOfChain]
  | succ d ih =>
    rw [walkOfChain, SimpleGraph.Walk.support_cons, ih]
    conv_rhs => rw [List.ofFn_succ]
    rfl

/-- Any simple path in `G` of order `p.support.length ≤ t` forces
`p.support.length ≤ chiPOCBound G t`. -/
theorem walk_support_length_le_chiPOCBound [Finite V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {t : ℕ} (ht : p.support.length ≤ t) :
    p.support.length ≤ chiPOCBound G t := by
  let f : Fin p.support.length → V := fun i ↦ p.support[i.val]
  have hf_inj : Injective f := List.nodup_iff_injective_getElem.mp hp.support_nodup
  have hf_adj : ∀ i : ℕ, (hi : i + 1 < p.support.length) →
      G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) :=
    fun i hi ↦ List.isChain_iff_getElem.mp p.isChain_adj_support i hi
  exact length_le_chiPOCBound_of_adj_chain f hf_inj hf_adj ht

end IsomorphismAndPathBounds

section ZigzagPath

/-- Explicit alternating map from `Fin (min (m + n) (2 * m + 1))` into `Fin m ⊕ Fin n` for
`m ≤ n`. When `n = m`, it alternates `(inl 0, inr 0, ..., inl (m-1), inr (m-1))` of length `2m`;
when `m < n`, it alternates `(inr 0, inl 0, ..., inl (m-1), inr m)` of length `2m + 1`. -/
def zigzagMap (m n : ℕ) (hmn : m ≤ n) (r : Fin (min (m + n) (2 * m + 1))) : Fin m ⊕ Fin n :=
  have hr : r.val < min (m + n) (2 * m + 1) := r.isLt
  if _ : n = m then
    if _ : r.val % 2 = 0 then Sum.inl ⟨r.val / 2, by omega⟩
    else Sum.inr ⟨r.val / 2, by omega⟩
  else
    if _ : r.val % 2 = 0 then Sum.inr ⟨r.val / 2, by omega⟩
    else Sum.inl ⟨r.val / 2, by omega⟩

/-- The alternating vertex list in `Fin m ⊕ Fin n` of length `min (m + n) (2 * m + 1)`. -/
def zigzagVerts (m n : ℕ) (hmn : m ≤ n) : List (Fin m ⊕ Fin n) :=
  List.ofFn (zigzagMap m n hmn)

/-- Definitional unfolding of `zigzagVerts`. -/
lemma zigzagVerts_def (m n : ℕ) (hmn : m ≤ n) :
    zigzagVerts m n hmn = List.ofFn (zigzagMap m n hmn) := by rfl

/-- The alternating list `zigzagVerts m n hmn` has length `min (m + n) (2 * m + 1)`. -/
@[simp]
theorem zigzagVerts_length (m n : ℕ) (hmn : m ≤ n) :
    (zigzagVerts m n hmn).length = min (m + n) (2 * m + 1) := by
  simp [zigzagVerts_def]

/-- `zigzagMap m n hmn` is injective. -/
theorem zigzagMap_injective (m n : ℕ) (hmn : m ≤ n) : Injective (zigzagMap m n hmn) := by
  intro r₁ r₂ hr
  by_cases heq : n = m <;> by_cases h1 : r₁.val % 2 = 0 <;> by_cases h2 : r₂.val % 2 = 0 <;>
    simp only [zigzagMap, heq, h1, h2, ↓reduceDIte] at hr
  all_goals first
    | exact Fin.ext (by simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at hr; omega)
    | cases hr

/-- The alternating vertex list `zigzagVerts m n hmn` has no duplicate vertices. -/
theorem zigzagVerts_nodup (m n : ℕ) (hmn : m ≤ n) : (zigzagVerts m n hmn).Nodup := by
  rw [zigzagVerts_def, List.nodup_ofFn]
  exact zigzagMap_injective m n hmn

/-- Consecutive images under `zigzagMap m n hmn` are adjacent in
`completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem zigzagMap_adj (m n : ℕ) (hmn : m ≤ n) (i : ℕ)
    (hi : i + 1 < min (m + n) (2 * m + 1)) :
    (completeBipartiteGraph (Fin m) (Fin n)).Adj
      (zigzagMap m n hmn ⟨i, Nat.lt_of_succ_lt hi⟩)
      (zigzagMap m n hmn ⟨i + 1, hi⟩) := by
  by_cases heq : n = m <;> by_cases hpar : i % 2 = 0
  all_goals
    have hpar1 : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
    simp [zigzagMap, heq, hpar, hpar1, completeBipartiteGraph_adj]

/-- Consecutive vertices of `zigzagVerts m n hmn` are adjacent in
`completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem zigzagVerts_isChain (m n : ℕ) (hmn : m ≤ n) :
    (zigzagVerts m n hmn).IsChain (completeBipartiteGraph (Fin m) (Fin n)).Adj := by
  rw [zigzagVerts_def, List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  exact zigzagMap_adj m n hmn i hi

/-- For `1 ≤ m ≤ n`, `completeBipartiteGraph (Fin m) (Fin n)` admits a simple path whose support
is `zigzagVerts m n hmn`, of length `min (m + n) (2 * m + 1)`. -/
theorem exists_zigzagPath_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ (u v : Fin m ⊕ Fin n) (p : (completeBipartiteGraph (Fin m) (Fin n)).Walk u v),
      p.IsPath ∧ p.support = zigzagVerts m n hmn := by
  let k := min (m + n) (2 * m + 1)
  have hkpos : 0 < k := by omega
  let d := k - 1
  have hdk : d + 1 = k := Nat.sub_add_cancel hkpos
  let v : ℕ → Fin m ⊕ Fin n := fun i ↦
    if hi : i < k then zigzagMap m n hmn ⟨i, hi⟩
    else zigzagMap m n hmn ⟨0, hkpos⟩
  have hadj : ∀ i < d, (completeBipartiteGraph (Fin m) (Fin n)).Adj (v i) (v (i + 1)) := by
    intro i hi
    have hi1 : i + 1 < k := by omega
    have hi0 : i < k := Nat.lt_of_succ_lt hi1
    simp only [v, hi0, hi1, ↓reduceDIte]
    exact zigzagMap_adj m n hmn i hi1
  let p := walkOfChain v d hadj
  have hsup : p.support = zigzagVerts m n hmn := by
    rw [walkOfChain_support, zigzagVerts_def]
    have hfun : (fun i : Fin (d + 1) ↦ v i.val) =
        fun i : Fin (d + 1) ↦ zigzagMap m n hmn (Fin.cast hdk i) := by
      ext i
      have hi : i.val < k := by omega
      simp only [v, hi, ↓reduceDIte]
      rfl
    rw [hfun]
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact hdk
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, Fin.cast_mk]
  refine ⟨v 0, v d, p, (SimpleGraph.Walk.isPath_def p).mpr ?_, hsup⟩
  rw [hsup]
  exact zigzagVerts_nodup m n hmn

end ZigzagPath

section UpperBound

variable {A B α : Type*}

/-- Number of left-side vertices with weight strictly smaller than `w (Sum.inl x)`. -/
def leftWeightRank [Fintype A] [LT α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) (x : A) : ℕ :=
  (Finset.univ.filter fun i : A ↦ w (.inl i) < w (.inl x)).card

/-- Number of left-side vertices with weight strictly smaller than `w (Sum.inr y)`. -/
def rightWeightRank [Fintype A] [LT α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) (y : B) : ℕ :=
  (Finset.univ.filter fun i : A ↦ w (.inl i) < w (.inr y)).card

/-- Definitional unfolding of `leftWeightRank`. -/
lemma leftWeightRank_def [Fintype A] [LT α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) (x : A) :
    leftWeightRank w x = (Finset.univ.filter fun i : A ↦ w (.inl i) < w (.inl x)).card := by rfl

/-- Definitional unfolding of `rightWeightRank`. -/
lemma rightWeightRank_def [Fintype A] [LT α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) (y : B) :
    rightWeightRank w y = (Finset.univ.filter fun i : A ↦ w (.inl i) < w (.inr y)).card := by rfl

/-- Every left-side vertex has `leftWeightRank w x < Fintype.card A`. -/
theorem leftWeightRank_lt [Fintype A] [Preorder α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) (x : A) :
    leftWeightRank w x < Fintype.card A := by
  rw [leftWeightRank_def, ← Finset.card_univ (α := A)]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
  intro hsub
  have hx := hsub (Finset.mem_univ x)
  simp at hx

/-- Every right-side vertex has `rightWeightRank w y ≤ Fintype.card A`. -/
theorem rightWeightRank_le [Fintype A] [LT α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) (y : B) :
    rightWeightRank w y ≤ Fintype.card A := by
  rw [rightWeightRank_def, ← Finset.card_univ (α := A)]
  exact Finset.card_filter_le _ _

/-- If `w (.inl x) < w (.inr y)`, then `leftWeightRank w x < rightWeightRank w y`. -/
theorem leftWeightRank_lt_rightWeightRank [Fintype A] [Preorder α]
    [DecidableRel (· < · : α → α → Prop)] {w : A ⊕ B → α} {x : A} {y : B}
    (hw : w (.inl x) < w (.inr y)) :
    leftWeightRank w x < rightWeightRank w y := by
  rw [leftWeightRank_def, rightWeightRank_def]
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hw
  · intro hsub
    have hx := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hw⟩)
    simp at hx

/-- If `w (.inr y) < w (.inl x)`, then `rightWeightRank w y ≤ leftWeightRank w x`. -/
theorem rightWeightRank_le_leftWeightRank [Fintype A] [Preorder α]
    [DecidableRel (· < · : α → α → Prop)] {w : A ⊕ B → α} {x : A} {y : B}
    (hw : w (.inr y) < w (.inl x)) :
    rightWeightRank w y ≤ leftWeightRank w x := by
  rw [leftWeightRank_def, rightWeightRank_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hw

/-- Bipartite color-interleaving assignment using at most `2 * |A| + 1` colors (`0, 2, ..., 2|A|`
on the right part `B` and `1, 3, ..., 2|A| - 1` on the left part `A`), realizing the paper's
interleaved partition `(Y₁, X₁, Y₂, ..., Xₘ, Yₘ₊₁)` for any weight function `w`. -/
def bipartiteInterleaveColor [Fintype A] [Preorder α] [DecidableRel (· < · : α → α → Prop)]
    (w : A ⊕ B → α) : A ⊕ B → Fin (2 * Fintype.card A + 1)
  | .inl x => ⟨2 * leftWeightRank w x + 1, by have := leftWeightRank_lt w x; omega⟩
  | .inr y => ⟨2 * rightWeightRank w y, by have := rightWeightRank_le w y; omega⟩

/-- Value of `bipartiteInterleaveColor w` on left-side vertices. -/
@[simp]
theorem bipartiteInterleaveColor_inl [Fintype A] [Preorder α]
    [DecidableRel (· < · : α → α → Prop)] (w : A ⊕ B → α) (x : A) :
    (bipartiteInterleaveColor w (.inl x)).val = 2 * leftWeightRank w x + 1 := by rfl

/-- Value of `bipartiteInterleaveColor w` on right-side vertices. -/
@[simp]
theorem bipartiteInterleaveColor_inr [Fintype A] [Preorder α]
    [DecidableRel (· < · : α → α → Prop)] (w : A ⊕ B → α) (y : B) :
    (bipartiteInterleaveColor w (.inr y)).val = 2 * rightWeightRank w y := by rfl

/-- `bipartiteInterleaveColor w` is always a valid POC on `(completeBipartiteGraph A B, w)`. -/
theorem isPOC_bipartiteInterleaveColor [Fintype A] [LinearOrder α] (w : A ⊕ B → α) :
    IsPOC (completeBipartiteGraph A B) w (bipartiteInterleaveColor w) := by
  rw [isPOC_iff_proper_and_lt]
  refine ⟨fun u v huv heq ↦ ?_, fun u v huv hw ↦ ?_⟩
  · rcases u with x | y <;> rcases v with x' | y'
    · simp at huv
    · have hval := congrArg Fin.val heq
      simp only [bipartiteInterleaveColor_inl, bipartiteInterleaveColor_inr] at hval
      omega
    · have hval := congrArg Fin.val heq
      simp only [bipartiteInterleaveColor_inl, bipartiteInterleaveColor_inr] at hval
      omega
    · simp at huv
  · rcases u with x | y <;> rcases v with x' | y'
    · simp at huv
    · change (bipartiteInterleaveColor w (.inl x)).val <
        (bipartiteInterleaveColor w (.inr y')).val
      simp only [bipartiteInterleaveColor_inl, bipartiteInterleaveColor_inr]
      have hlt := leftWeightRank_lt_rightWeightRank hw
      omega
    · change (bipartiteInterleaveColor w (.inr y)).val <
        (bipartiteInterleaveColor w (.inl x')).val
      simp only [bipartiteInterleaveColor_inl, bipartiteInterleaveColor_inr]
      have hle := rightWeightRank_le_leftWeightRank hw
      omega
    · simp at huv

/-- For every finite complete bipartite graph `completeBipartiteGraph A B` and any weight function
`w`, `chiPOC (completeBipartiteGraph A B) w ≤ 2 * Fintype.card A + 1`. -/
theorem chiPOC_completeBipartiteGraph_le [Fintype A] [LinearOrder α]
    (w : A ⊕ B → α) :
    chiPOC (completeBipartiteGraph A B) w ≤ 2 * Fintype.card A + 1 :=
  chiPOC_le (pocColorable_iff.mpr ⟨bipartiteInterleaveColor w, isPOC_bipartiteInterleaveColor w⟩)

/-- For every `t`, `chiPOCBound (completeBipartiteGraph A B) t ≤ 2 * Fintype.card A + 1`. -/
theorem chiPOCBound_completeBipartiteGraph_le [Fintype A] [Finite B] (t : ℕ) :
    chiPOCBound (completeBipartiteGraph A B) t ≤ 2 * Fintype.card A + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [chiPOCBound_eq_sSup_ncard_le _ 0]
    refine csSup_le' ?_
    rintro k ⟨w, _, rfl⟩
    exact chiPOC_completeBipartiteGraph_le w
  · obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound (completeBipartiteGraph A B) ht
    exact hw ▸ chiPOC_completeBipartiteGraph_le w

end UpperBound

section MainTheorem

/-- Swapping the two parts of a complete bipartite graph yields a graph isomorphism. -/
def completeBipartiteGraphSwap (A B : Type*) :
    completeBipartiteGraph A B ≃g completeBipartiteGraph B A where
  toEquiv := Equiv.sumComm A B
  map_rel_iff' := by
    intro u v
    rcases u with x | y <;> rcases v with x' | y' <;> simp [completeBipartiteGraph_adj]

/-- Exact formula for the bounded-weight POC chromatic number of `K_{m,n}` on `Fin m ⊕ Fin n`:
for `1 ≤ m ≤ n` and `t ≥ 2 * m + 1`,
`chiPOCBound (completeBipartiteGraph (Fin m) (Fin n)) t = min (m + n) (2 * m + 1)`. -/
theorem chiPOCBound_completeBipartiteGraph_fin {m n t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 2 * m + 1 ≤ t) :
    chiPOCBound (completeBipartiteGraph (Fin m) (Fin n)) t = min (m + n) (2 * m + 1) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have hcard := chiPOCBound_le_card (completeBipartiteGraph (Fin m) (Fin n)) t
      simpa only [Fintype.card_sum, Fintype.card_fin] using hcard
    · have hle := chiPOCBound_completeBipartiteGraph_le (A := Fin m) (B := Fin n) t
      simpa only [Fintype.card_fin] using hle
  · obtain ⟨u, v, p, hp, hsup⟩ := exists_zigzagPath_completeBipartiteGraph hm hmn
    have hlen : p.support.length = min (m + n) (2 * m + 1) := by
      rw [hsup, zigzagVerts_length]
    have hkt : p.support.length ≤ t := by
      rw [hlen]
      exact (min_le_right _ _).trans ht
    exact hlen ▸ walk_support_length_le_chiPOCBound hp hkt

/-- Exact formula for `chiPOCBound (completeBipartiteGraph A B) t` for arbitrary finite types
`A`, `B` with `1 ≤ |A| ≤ |B|` and `t ≥ 2 * |A| + 1`. -/
theorem chiPOCBound_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B] {t : ℕ}
    (hA : 1 ≤ Fintype.card A) (hAB : Fintype.card A ≤ Fintype.card B)
    (ht : 2 * Fintype.card A + 1 ≤ t) :
    chiPOCBound (completeBipartiteGraph A B) t =
      min (Fintype.card A + Fintype.card B) (2 * Fintype.card A + 1) := by
  let φ : completeBipartiteGraph A B ≃g
      completeBipartiteGraph (Fin (Fintype.card A)) (Fin (Fintype.card B)) :=
    SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFin A) (Fintype.equivFin B)
  rw [chiPOCBound_iso φ t]
  exact chiPOCBound_completeBipartiteGraph_fin hA hAB ht

/-- Symmetric formula for `chiPOCBound (completeBipartiteGraph A B) t` for arbitrary nonempty
finite types `A` and `B`, without ordering `|A| ≤ |B|`. -/
theorem chiPOCBound_completeBipartiteGraph_symm {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {t : ℕ}
    (ht : 2 * min (Fintype.card A) (Fintype.card B) + 1 ≤ t) :
    chiPOCBound (completeBipartiteGraph A B) t =
      min (Fintype.card A + Fintype.card B)
        (2 * min (Fintype.card A) (Fintype.card B) + 1) := by
  rcases le_total (Fintype.card A) (Fintype.card B) with hle | hle
  · rw [min_eq_left hle] at ht ⊢
    exact chiPOCBound_completeBipartiteGraph Fintype.card_pos hle ht
  · rw [min_eq_right hle] at ht ⊢
    rw [chiPOCBound_iso (completeBipartiteGraphSwap A B) t, Nat.add_comm]
    exact chiPOCBound_completeBipartiteGraph Fintype.card_pos hle ht

end MainTheorem

end Papers.arxiv_2102_08432
