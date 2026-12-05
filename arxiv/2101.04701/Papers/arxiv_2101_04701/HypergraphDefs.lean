module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, Meysam Alishahi,
   "Frequency-Constrained Edge Coloring of Hypergraphs", arXiv:2101.04701v2,
   https://arxiv.org/abs/2101.04701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EquitableDefect
public import Papers.arxiv_2101_04701.ZpVec

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hypergraph Chromatic Bounds, Alternation Numbers, and Complete Uniform Hypergraphs

This module develops singleton-edge chromaticity (`chromaticNumber_eq_top_of_singleton_edge`),
hypergraph alternation numbers `alt_r(H, σ)` and `alt_r(H)` on canonical `Hypergraph` carriers
(`PaperLib.Combinatorics.Hypergraph.Kneser` and `Defs`), and the exact evaluation
`alt_r(K_n^k) = r (k - 1)` for `Hypergraph.completeUniform (Fin n) k` from Shaebani and Alishahi,
*Frequency-Constrained Edge Coloring of Hypergraphs* (`arXiv:2101.04701v2`).

## Main declarations

- `chromaticNumber_eq_top_of_singleton_edge`: any hypergraph containing a singleton hyperedge `{v}`
  has `chromaticNumber = ⊤`.
- `altNumAt`, `altNum`, `altNumAt_le`, `alt_le_altNumAt_of_induce_empty`,
  `exists_alt_eq_altNumAt`, `altNum_le_altNumAt`, `altNum_le_order`,
  `exists_bijection_altNumAt_eq_altNum`, `altNum_eq_order_of_edgeSet_eq_empty`: ordering and
  hypergraph alternation numbers `alt_r(H, σ)` and `alt_r(H)`.
- `mem_completeUniform_fin_edgeSet_iff`, `completeUniform_fin_order`,
  `finite_completeUniform_fin_vertexSet`, `completeUniform_fin_edgeSet_nonempty_iff`,
  `altNum_completeUniform_le`, `altNum_completeUniform_eq`: finite complete `r`-uniform
  hypergraphs `Hypergraph.completeUniform (Fin n) r` and the exact evaluation
  `alt_r(K_n^k) = r (k - 1)` whenever `1 ≤ k`, `2 ≤ r`, and `r (k - 1) ≤ n`.

## Source correspondence

- Section 1 (`Frequency.tex`, lines 105–125):
  `chromaticNumber_eq_top_of_singleton_edge`, and canonical `Hypergraph.chromaticNumber`,
  `Hypergraph.kneserHypergraph`.
- Section 2 (`Frequency.tex`, lines 148–160):
  `altNumAt`, `altNum`.
- Section 3 (`Frequency.tex`, lines 247–248):
  `Hypergraph.completeUniform`, `altNum_completeUniform_le`, `altNum_completeUniform_eq`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section SingletonEdge

/-- If `H` has a singleton hyperedge `{v} ∈ E(H)`, then `H` is not `k`-colorable for any `k`, so
`H.chromaticNumber = ⊤`. -/
theorem chromaticNumber_eq_top_of_singleton_edge {V : Type*} {H : Hypergraph V}
    (hsing : ∃ v : V, ({v} : Set V) ∈ E(H)) :
    H.chromaticNumber = ⊤ := by
  obtain ⟨v, hv⟩ := hsing
  have hnot : ∀ k : ℕ, ¬ H.Colorable k := by
    intro k hc
    obtain ⟨c, hc⟩ := Hypergraph.colorable_iff.mp hc
    obtain ⟨u, hu, w, hw, hne⟩ := hc {v} hv
    exact hne (congrArg c (Subtype.ext
      ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hw).symm)))
  rw [Hypergraph.chromaticNumber_def]
  refine eq_top_iff.mpr (le_iInf fun k ↦ le_iInf fun hk ↦ ?_)
  rw [Set.mem_ofPred_eq] at hk
  exact (hnot k hk).elim

end SingletonEdge

section AlternationNumber

/-- The *alternation number* `alt_r(H, σ)` of `H` with respect to a vertex map `σ : Fin n → V`:
the supremum of `ZpVec.alt X` over all `X : ZpVec r n` for which no image `σ '' ZpVec.levelSet X ε`
contains a hyperedge of `H`. -/
@[expose] noncomputable def altNumAt {V : Type*} (r : ℕ) (H : Hypergraph V) {n : ℕ}
    (σ : Fin n → V) : ℕ :=
  sSup (ZpVec.alt '' {X : ZpVec r n |
    ∀ ε : Multiplicative (ZMod r), E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅})

lemma altNumAt_def {V : Type*} (r : ℕ) (H : Hypergraph V) {n : ℕ} (σ : Fin n → V) :
    altNumAt r H σ =
      sSup (ZpVec.alt '' {X : ZpVec r n |
        ∀ ε : Multiplicative (ZMod r), E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅}) := rfl

private lemma bddAbove_altNumAt_set {V : Type*} (r : ℕ) (H : Hypergraph V) {n : ℕ}
    (σ : Fin n → V) :
    BddAbove (ZpVec.alt '' {X : ZpVec r n |
      ∀ ε : Multiplicative (ZMod r), E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅}) :=
  ⟨n, by rintro _ ⟨X, -, rfl⟩; exact ZpVec.alt_le X⟩

/-- For any `σ : Fin n → V`, `altNumAt r H σ ≤ n`. -/
theorem altNumAt_le {V : Type*} (r : ℕ) (H : Hypergraph V) {n : ℕ} (σ : Fin n → V) :
    altNumAt r H σ ≤ n := by
  rw [altNumAt_def]
  rcases (ZpVec.alt '' {X : ZpVec r n | ∀ ε : Multiplicative (ZMod r),
      E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅}).eq_empty_or_nonempty
    with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le n
  · exact csSup_le hne fun _ ⟨X, _, hk⟩ ↦ hk ▸ ZpVec.alt_le X

/-- If every level-set image `σ '' ZpVec.levelSet X ε` induces an edgeless subhypergraph of `H`,
then `ZpVec.alt X ≤ altNumAt r H σ`. -/
theorem alt_le_altNumAt_of_induce_empty {V : Type*} {r : ℕ} {H : Hypergraph V} {n : ℕ}
    {σ : Fin n → V} {X : ZpVec r n}
    (hX : ∀ ε : Multiplicative (ZMod r), E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅) :
    ZpVec.alt X ≤ altNumAt r H σ :=
  le_csSup (bddAbove_altNumAt_set r H σ) ⟨X, hX, rfl⟩

/-- When `H` has nonempty hyperedges (`H.HasNonemptyEdges`), there exists `X : ZpVec r n` whose
level-set images induce edgeless subhypergraphs and whose alternation number attains
`altNumAt r H σ`. -/
theorem exists_alt_eq_altNumAt {V : Type*} (r : ℕ) {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {n : ℕ} (σ : Fin n → V) :
    ∃ X : ZpVec r n,
      (∀ ε : Multiplicative (ZMod r), E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅) ∧
        ZpVec.alt X = altNumAt r H σ := by
  have h0 : ∀ ε : Multiplicative (ZMod r),
      E(H.induce (σ '' ZpVec.levelSet (0 : ZpVec r n) ε)) = ∅ := by
    intro ε
    rw [ZpVec.levelSet_zero, Set.image_empty, Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_induce_edgeSet_iff, Set.subset_empty_iff] at he
    exact (hasNonemptyEdges_iff_empty_notMem.mp hne) (he.2 ▸ he.1)
  have hsne : (ZpVec.alt '' {X : ZpVec r n |
      ∀ ε : Multiplicative (ZMod r), E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅}).Nonempty :=
    ⟨0, 0, h0, ZpVec.alt_zero⟩
  obtain ⟨X, hX, halt⟩ := Nat.sSup_mem hsne (bddAbove_altNumAt_set r H σ)
  exact ⟨X, hX, halt⟩

/-- The *alternation number* `alt_r(H)` of a hypergraph `H`: the minimum of `altNumAt r H σ` over
all injective maps `σ : Fin H.order → V` with `Set.range σ ⊆ V(H)`. -/
@[expose] noncomputable def altNum {V : Type*} (r : ℕ) (H : Hypergraph V) : ℕ :=
  sInf ((fun σ : {σ : Fin H.order → V // Function.Injective σ ∧ Set.range σ ⊆ V(H)} ↦
    altNumAt r H σ.1) '' Set.univ)

lemma altNum_def {V : Type*} (r : ℕ) (H : Hypergraph V) :
    altNum r H =
      sInf ((fun σ : {σ : Fin H.order → V // Function.Injective σ ∧ Set.range σ ⊆ V(H)} ↦
        altNumAt r H σ.1) '' Set.univ) := rfl

private lemma nonempty_validOrderings {V : Type*} (H : Hypergraph V) :
    Nonempty {σ : Fin H.order → V // Function.Injective σ ∧ Set.range σ ⊆ V(H)} := by
  obtain hfin | hinf := V(H).finite_or_infinite
  · let _ : Fintype V(H) := hfin.fintype
    have hcard : Fintype.card V(H) = H.order := by
      rw [order_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    let e : Fin H.order ≃ V(H) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    exact (e i).2
  · have hord : H.order = 0 := by rw [order_def]; exact hinf.ncard
    refine ⟨⟨fun i ↦ (Nat.not_lt_zero i.1 (hord ▸ i.2)).elim,
      fun i ↦ (Nat.not_lt_zero i.1 (hord ▸ i.2)).elim, ?_⟩⟩
    rintro _ ⟨i, _⟩
    exact (Nat.not_lt_zero i.1 (hord ▸ i.2)).elim

/-- For every injective map `σ : Fin H.order → V` with `Set.range σ ⊆ V(H)`,
`altNum r H ≤ altNumAt r H σ`. -/
theorem altNum_le_altNumAt {V : Type*} (r : ℕ) {H : Hypergraph V} {σ : Fin H.order → V}
    (hinj : Function.Injective σ) (hrange : Set.range σ ⊆ V(H)) :
    altNum r H ≤ altNumAt r H σ :=
  Nat.sInf_le ⟨⟨σ, hinj, hrange⟩, Set.mem_univ _, rfl⟩

/-- The alternation number `altNum r H` of any hypergraph `H` is at most `H.order`. -/
theorem altNum_le_order {V : Type*} (r : ℕ) (H : Hypergraph V) :
    altNum r H ≤ H.order := by
  obtain ⟨⟨σ, hinj, hrange⟩⟩ := nonempty_validOrderings H
  exact (altNum_le_altNumAt r hinj hrange).trans (altNumAt_le r H σ)

/-- When `V(H)` is finite, there exists a bijection `σ : Fin H.order ≃ V(H)` attaining
`altNumAt r H (Subtype.val ∘ σ) = altNum r H`. -/
theorem exists_bijection_altNumAt_eq_altNum {V : Type*} (r : ℕ) {H : Hypergraph V}
    (hV : V(H).Finite) :
    ∃ σ : Fin H.order ≃ V(H), altNumAt r H (Subtype.val ∘ σ) = altNum r H := by
  obtain ⟨σ₀⟩ := nonempty_validOrderings H
  have hne : ((fun σ : {σ : Fin H.order → V // Function.Injective σ ∧ Set.range σ ⊆ V(H)} ↦
      altNumAt r H σ.1) '' Set.univ).Nonempty := ⟨altNumAt r H σ₀.1, σ₀, Set.mem_univ _, rfl⟩
  obtain ⟨⟨σ, hinj, hrange⟩, -, heq⟩ := Nat.sInf_mem hne
  have hrange_eq : Set.range σ = V(H) := by
    refine Set.eq_of_subset_of_ncard_le hrange ?_ hV
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin, ← order_def]
  let f : Fin H.order → V(H) := fun i ↦ ⟨σ i, hrange ⟨i, rfl⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
      obtain ⟨i, hi⟩ := hrange_eq.symm ▸ hv
      exact ⟨i, Subtype.ext hi⟩⟩
  let e : Fin H.order ≃ V(H) := Equiv.ofBijective f hf_bij
  have hcomp : Subtype.val ∘ e = σ := funext fun _ ↦ rfl
  exact ⟨e, hcomp.symm ▸ heq⟩

/-- When `2 ≤ r` and `E(H) = ∅`, the alternation number `altNum r H` equals `H.order`. -/
theorem altNum_eq_order_of_edgeSet_eq_empty {V : Type*} {r : ℕ} {H : Hypergraph V}
    (hr : 2 ≤ r) (hE : E(H) = ∅) : altNum r H = H.order := by
  refine le_antisymm (altNum_le_order r H) ?_
  rw [altNum_def]
  obtain ⟨σ₀⟩ := nonempty_validOrderings H
  refine le_csInf ⟨altNumAt r H σ₀.1, σ₀, Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨⟨σ, -, -⟩, -, rfl⟩
  have : NeZero r := ⟨by omega⟩
  have : Fact (1 < r) := ⟨by omega⟩
  let ε₀ : Multiplicative (ZMod r) := Multiplicative.ofAdd (0 : ZMod r)
  let ε₁ : Multiplicative (ZMod r) := Multiplicative.ofAdd (1 : ZMod r)
  have hε : ε₀ ≠ ε₁ := fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)
  let X : ZpVec r H.order := fun j ↦
    if Even j.1 then (ε₀ : WithZero (Multiplicative (ZMod r)))
    else (ε₁ : WithZero (Multiplicative (ZMod r)))
  have hX_ind : ∀ ε : Multiplicative (ZMod r),
      E(H.induce (σ '' ZpVec.levelSet X ε)) = ∅ := fun ε ↦
    Set.eq_empty_iff_forall_notMem.mpr fun _ he ↦ by
      rw [mem_induce_edgeSet_iff, hE] at he; exact he.1
  have halt : H.order ≤ ZpVec.alt X := by
    refine ZpVec.le_alt_of_isAlternatingSubseq (idx := id)
      ((ZpVec.isAlternatingSubseq_def _ _).mpr ⟨strictMono_id, ?_, ?_⟩)
    · intro i
      dsimp only [id, X]
      split_ifs <;> exact WithZero.coe_ne_zero
    · intro i hi
      dsimp only [id, X]
      by_cases hev : Even i.1
      · have hnot : ¬ Even (i.1 + 1) := by simpa [Nat.even_add_one] using hev
        simp [hev, hnot, WithZero.coe_inj, hε]
      · have hev' : Even (i.1 + 1) := by simpa [Nat.even_add_one] using hev
        simp [hev, hev', WithZero.coe_inj, hε.symm]
  exact halt.trans (alt_le_altNumAt_of_induce_empty hX_ind)

end AlternationNumber

section CompleteUniform

/-- On finite vertex type `Fin n`, hyperedges of `Hypergraph.completeUniform (Fin n) r` are
precisely the `r`-element subsets of `Fin n`. -/
@[grind =]
theorem mem_completeUniform_fin_edgeSet_iff {n r : ℕ} {e : Set (Fin n)} :
    e ∈ E(Hypergraph.completeUniform (Fin n) r) ↔ e.ncard = r :=
  Hypergraph.mem_completeUniform_edgeSet_iff.trans (and_iff_right (Set.toFinite e))

@[simp]
theorem completeUniform_fin_order (n r : ℕ) :
    (Hypergraph.completeUniform (Fin n) r).order = n := by
  rw [order_def, Hypergraph.completeUniform_vertexSet, Set.ncard_univ, Nat.card_fin]

/-- The vertex set of `Hypergraph.completeUniform (Fin n) r` is finite. -/
theorem finite_completeUniform_fin_vertexSet (n r : ℕ) :
    V(Hypergraph.completeUniform (Fin n) r).Finite :=
  Set.toFinite _

/-- The hyperedge set of `Hypergraph.completeUniform (Fin n) r` is nonempty if and only if
`r ≤ n`. -/
@[simp]
theorem completeUniform_fin_edgeSet_nonempty_iff {n r : ℕ} :
    E(Hypergraph.completeUniform (Fin n) r).Nonempty ↔ r ≤ n := by
  constructor
  · rintro ⟨e, he⟩
    rw [mem_completeUniform_fin_edgeSet_iff] at he
    calc
      r = e.ncard := he.symm
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ e) (Set.toFinite _)
      _ = n := by rw [Set.ncard_univ, Nat.card_fin]
  · intro hrn
    refine ⟨Set.range (Fin.castLE hrn), ?_⟩
    rw [mem_completeUniform_fin_edgeSet_iff,
      Set.ncard_range_of_injective (Fin.castLE_injective hrn), Nat.card_fin]

/-- **Upper bound on the alternation number of `K_n^k`.** For `1 ≤ k` and `2 ≤ r`,
`altNum r (Hypergraph.completeUniform (Fin n) k) ≤ r * (k - 1)`. -/
theorem altNum_completeUniform_le {n k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    altNum r (Hypergraph.completeUniform (Fin n) k) ≤ r * (k - 1) := by
  let σ₀ : Fin (Hypergraph.completeUniform (Fin n) k).order → Fin n :=
    Fin.cast (completeUniform_fin_order n k)
  have hσ₀_inj : Function.Injective σ₀ :=
    (Fin.castOrderIso (completeUniform_fin_order n k)).injective
  have hσ₀_range : Set.range σ₀ ⊆ V(Hypergraph.completeUniform (Fin n) k) :=
    fun _ _ ↦ Set.mem_univ _
  refine (altNum_le_altNumAt r hσ₀_inj hσ₀_range).trans ?_
  rw [altNumAt_def]
  have h0 : ∀ ε : Multiplicative (ZMod r),
      E((Hypergraph.completeUniform (Fin n) k).induce
        (σ₀ '' ZpVec.levelSet (0 : ZpVec r (Hypergraph.completeUniform (Fin n) k).order) ε)) =
        ∅ := by
    intro ε
    rw [ZpVec.levelSet_zero, Set.image_empty, Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_induce_edgeSet_iff, Set.subset_empty_iff] at he
    exact (hasNonemptyEdges_iff_empty_notMem.mp
      (Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk)) (he.2 ▸ he.1)
  have hsne : (ZpVec.alt '' {X : ZpVec r (Hypergraph.completeUniform (Fin n) k).order |
      ∀ ε : Multiplicative (ZMod r),
        E((Hypergraph.completeUniform (Fin n) k).induce
          (σ₀ '' ZpVec.levelSet X ε)) = ∅}).Nonempty :=
    ⟨0, 0, h0, ZpVec.alt_zero⟩
  refine csSup_le hsne ?_
  rintro _ ⟨X, hX, rfl⟩
  have : NeZero r := ⟨by omega⟩
  have hsupp_eq : {j : Fin (Hypergraph.completeUniform (Fin n) k).order | X j ≠ 0} =
      ⋃ c : ZMod r, ZpVec.levelSet X (Multiplicative.ofAdd c) := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ZpVec.mem_levelSet]
    exact ⟨fun hj ↦ ⟨Multiplicative.toAdd (WithZero.unzero hj),
        by simp [WithZero.coe_unzero hj]⟩,
      fun ⟨_, hj⟩ ↦ hj ▸ WithZero.coe_ne_zero⟩
  have hlevel_le : ∀ ε : Multiplicative (ZMod r), (ZpVec.levelSet X ε).ncard ≤ k - 1 := by
    intro ε
    by_contra hgt
    have hk_le : k ≤ (σ₀ '' ZpVec.levelSet X ε).ncard := by
      rw [Set.ncard_image_of_injective _ hσ₀_inj]; omega
    obtain ⟨e, he_sub, he_card⟩ := Set.exists_subset_card_eq hk_le
    have he_mem : e ∈ E((Hypergraph.completeUniform (Fin n) k).induce
        (σ₀ '' ZpVec.levelSet X ε)) :=
      mem_induce_edgeSet_iff.mpr ⟨mem_completeUniform_fin_edgeSet_iff.mpr he_card, he_sub⟩
    rw [hX ε] at he_mem
    exact he_mem
  calc
    ZpVec.alt X ≤ {j : Fin (Hypergraph.completeUniform (Fin n) k).order | X j ≠ 0}.ncard :=
      ZpVec.alt_le_ncard_support X
    _ = (⋃ c : ZMod r, ZpVec.levelSet X (Multiplicative.ofAdd c)).ncard := by rw [hsupp_eq]
    _ ≤ ∑ c : ZMod r, (ZpVec.levelSet X (Multiplicative.ofAdd c)).ncard :=
      Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : ZMod r, (k - 1) := Finset.sum_le_sum fun c _ ↦ hlevel_le (Multiplicative.ofAdd c)
    _ = r * (k - 1) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- **Exact alternation number of `K_n^k`.** For `1 ≤ k`, `2 ≤ r`, and `r * (k - 1) ≤ n`,
`altNum r (Hypergraph.completeUniform (Fin n) k) = r * (k - 1)`. -/
theorem altNum_completeUniform_eq {n k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * (k - 1) ≤ n) :
    altNum r (Hypergraph.completeUniform (Fin n) k) = r * (k - 1) := by
  refine le_antisymm (altNum_completeUniform_le hk hr) ?_
  rw [altNum_def]
  obtain ⟨σ₀⟩ := nonempty_validOrderings (Hypergraph.completeUniform (Fin n) k)
  refine le_csInf ⟨altNumAt r (Hypergraph.completeUniform (Fin n) k) σ₀.1, σ₀,
    Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨⟨σ, -, -⟩, -, rfl⟩
  have : NeZero r := ⟨by omega⟩
  have : Fact (1 < r) := ⟨by omega⟩
  have hm : r * (k - 1) ≤ (Hypergraph.completeUniform (Fin n) k).order := by simpa using hn
  let X : ZpVec r (Hypergraph.completeUniform (Fin n) k).order := fun j ↦
    if j.1 < r * (k - 1) then
      ((Multiplicative.ofAdd (j.1 : ZMod r) : Multiplicative (ZMod r)) :
        WithZero (Multiplicative (ZMod r)))
    else 0
  have hlevel_le : ∀ ε : Multiplicative (ZMod r), (ZpVec.levelSet X ε).ncard ≤ k - 1 := by
    intro ε
    let c : ZMod r := Multiplicative.toAdd ε
    let q : ZpVec.levelSet X ε → Fin (k - 1) := fun j ↦
      ⟨j.1.1 / r, by
        have hjmem := ZpVec.mem_levelSet.mp j.2
        dsimp only [X] at hjmem
        split_ifs at hjmem with hjlt
        · exact Nat.div_lt_of_lt_mul (by omega)
        · exact (WithZero.coe_ne_zero hjmem.symm).elim⟩
    have hq_inj : Function.Injective q := by
      intro j₁ j₂ hqeq
      have hdiv : j₁.1.1 / r = j₂.1.1 / r := congrArg Fin.val hqeq
      have hrem : ∀ j : ZpVec.levelSet X ε, j.1.1 % r = c.val := by
        intro j
        have hjmem := ZpVec.mem_levelSet.mp j.2
        dsimp only [X] at hjmem
        split_ifs at hjmem with hjlt
        · have hz : (j.1.1 : ZMod r) = c :=
            Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hjmem)
          simpa [ZMod.val_natCast] using congrArg ZMod.val hz
        · exact (WithZero.coe_ne_zero hjmem.symm).elim
      have hval : j₁.1.1 = j₂.1.1 := by
        calc
          j₁.1.1 = r * (j₁.1.1 / r) + j₁.1.1 % r := (Nat.div_add_mod j₁.1.1 r).symm
          _ = r * (j₂.1.1 / r) + j₂.1.1 % r := by rw [hdiv, hrem j₁, hrem j₂]
          _ = j₂.1.1 := Nat.div_add_mod j₂.1.1 r
      exact Subtype.ext (Fin.ext hval)
    rw [Set.ncard_def]
    exact (Nat.card_le_card_of_injective q hq_inj).trans_eq (Nat.card_fin (k - 1))
  have hX_ind : ∀ ε : Multiplicative (ZMod r),
      E((Hypergraph.completeUniform (Fin n) k).induce (σ '' ZpVec.levelSet X ε)) = ∅ := by
    intro ε
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_induce_edgeSet_iff, mem_completeUniform_fin_edgeSet_iff] at he
    have he_le : e.ncard ≤ (σ '' ZpVec.levelSet X ε).ncard :=
      Set.ncard_le_ncard he.2 (Set.toFinite _)
    have himg_le : (σ '' ZpVec.levelSet X ε).ncard ≤ k - 1 :=
      (Set.ncard_image_le (Set.toFinite _)).trans (hlevel_le ε)
    have hk_le : k ≤ k - 1 := he.1.symm.trans_le (he_le.trans himg_le)
    omega
  have halt : r * (k - 1) ≤ ZpVec.alt X := by
    refine ZpVec.le_alt_of_isAlternatingSubseq (idx := Fin.castLE hm)
      ((ZpVec.isAlternatingSubseq_def _ _).mpr ⟨?_, ?_, ?_⟩)
    · exact (Fin.castLEOrderEmb hm).strictMono
    · intro i
      simp [X, i.2]
    · intro i hi
      have hi1 : i.1 < r * (k - 1) := i.2
      simp only [X, Fin.val_castLE, hi1, hi, ↓reduceIte, ne_eq, WithZero.coe_inj]
      intro heq
      have hz : (i.1 : ZMod r) = ((i.1 + 1 : ℕ) : ZMod r) :=
        Multiplicative.ofAdd.injective heq
      rw [Nat.cast_add, Nat.cast_one] at hz
      have h01 : (0 : ZMod r) = 1 :=
        add_left_cancel (a := (i.1 : ZMod r)) (by rw [add_zero]; exact hz)
      exact zero_ne_one h01
  exact halt.trans (alt_le_altNumAt_of_induce_empty hX_ind)

end CompleteUniform

end Papers.arxiv_2101_04701

end
