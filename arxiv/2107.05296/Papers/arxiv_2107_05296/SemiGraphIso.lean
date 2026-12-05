module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05296.Extender
public import Papers.arxiv_2107_05296.PspStructures
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Graph Isomorphisms, Free and Bounded Nodes, and Strongly-Bounding Paths

This module formalizes the first part of Section 5
(`main-theorem.tex:1-106`, `arXiv:2107.05296`) of Dawar and
Ferreira Santos, *Separating LREC from LFP*: null-height of offset functions, partial and liftable
isomorphisms on semi-graphs over `TreeNode n × ZMod p`, Proposition `degree`, Lemma `isomorph`,
free and bounded frontier nodes, strongly-bounding paths, Proposition `ihestablish`, and Lemma
`final`.

## Main definitions

* `Papers.arxiv_2107_05296.SgVertex`, `treeVerts`, `applyOffset`: semi-graph tuples over
  `TreeNode n × ZMod p` and offset actions.
* `Papers.arxiv_2107_05296.nullHeight`: null-height `nh(X, ρ) ∈ ℤ`.
* `Papers.arxiv_2107_05296.IsLiftSeq`, `IsSemiGraphPartialIso`, `IsQuotPartialIso`,
  `IsLiftableSemiGraphIso`, `IsLiftableQuotIso`: partial and liftable isomorphisms on
  semi-graphs and their quotients.
* `Papers.arxiv_2107_05296.IsZeroBar`, `IsSpikeAt`, `IsFreeInClass`, `IsBoundedInClass`,
  `StronglyBoundsAt`, `IsStronglyBoundingPath`: free/bounded frontier nodes and
  strongly-bounding paths.

## Main results

* `Papers.arxiv_2107_05296.equiv_of_pow_equiv`: Proposition `degree` (`main-theorem.tex:22-28`).
* `Papers.arxiv_2107_05296.isQuotPartialIso_of_isLiftableSemiGraphIso`: Lemma `isomorph`
  (`main-theorem.tex:41-44`).
* `Papers.arxiv_2107_05296.exists_high_inDegree_of_not_mem_closure`: Proposition `ihestablish`
  (`main-theorem.tex:59-60`).
* `Papers.arxiv_2107_05296.card_high_inDegree_ge_of_nullHeight_drop`: Lemma `final`
  (`main-theorem.tex:71-73`).
-/

public section

namespace Papers.arxiv_2107_05296

open Cslib.Pebbling

/-! ### Semi-graph vertices over `TreeNode n × ZMod p` and offset actions -/

/-- Vertices of a `(ce, cn)`-ary semi-graph over `TreeNode n × ZMod p`. -/
abbrev SgVertex (n p ce cn : ℕ) :=
  (Fin ce → TreeNode n × ZMod p) × (Fin cn → Fin (Nat.card (TreeNode n × ZMod p) + 1))

/-- The set `V(ã)` of tree vertices occurring in a semi-graph tuple `a` (`main-theorem.tex:17`). -/
def treeVerts {n p ce cn : ℕ} (a : SgVertex n p ce cn) : Finset (TreeNode n) :=
  Finset.univ.image (fun i => (a.1 i).1)

theorem mem_treeVerts {n p ce cn : ℕ} (a : SgVertex n p ce cn) (i : Fin ce) :
    (a.1 i).1 ∈ treeVerts a :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem mem_treeVerts_iff {n p ce cn : ℕ} (a : SgVertex n p ce cn) (v : TreeNode n) :
    v ∈ treeVerts a ↔ ∃ i : Fin ce, (a.1 i).1 = v := by
  simp [treeVerts]

theorem image_fst_tupleSet_eq_treeVerts {n p ce cn : ℕ} (a : SgVertex n p ce cn) :
    (PartialInj.tupleSet a).image Prod.fst = treeVerts a := by
  ext w
  simp only [Finset.mem_image, PartialInj.mem_tupleSet_iff, mem_treeVerts_iff]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨a.1 i, ⟨i, rfl⟩, rfl⟩

theorem card_treeVerts_le {n p ce cn : ℕ} (a : SgVertex n p ce cn) :
    (treeVerts a).card ≤ ce := by
  calc (treeVerts a).card ≤ (Finset.univ : Finset (Fin ce)).card := Finset.card_image_le
    _ = ce := by simp

/-- Action of an offset function `ρ : TreeNode n → ZMod p` on a semi-graph tuple
(`bij(ρ)` on element coordinates, identity on number coordinates). -/
@[expose] def applyOffset {n p ce cn : ℕ} (ρ : TreeNode n → ZMod p)
    (a : SgVertex n p ce cn) : SgVertex n p ce cn :=
  (offsetBij ρ ∘ a.1, a.2)

theorem applyOffset_fst {n p ce cn : ℕ} (ρ : TreeNode n → ZMod p) (a : SgVertex n p ce cn) :
    (applyOffset ρ a).1 = offsetBij ρ ∘ a.1 := rfl

theorem treeVerts_applyOffset {n p ce cn : ℕ} (ρ : TreeNode n → ZMod p)
    (a : SgVertex n p ce cn) : treeVerts (applyOffset ρ a) = treeVerts a := by
  ext v; simp [treeVerts, applyOffset, offsetBij_fst]

theorem applyOffset_zero {n p ce cn : ℕ} (a : SgVertex n p ce cn) :
    applyOffset (0 : TreeNode n → ZMod p) a = a := by
  refine Prod.ext (funext fun i => ?_) rfl
  exact offsetBij_zero (a.1 i)

theorem applyOffset_add {n p ce cn : ℕ} (ρ₁ ρ₂ : TreeNode n → ZMod p)
    (a : SgVertex n p ce cn) :
    applyOffset (ρ₁ + ρ₂) a = applyOffset ρ₁ (applyOffset ρ₂ a) := by
  refine Prod.ext (funext fun i => ?_) rfl
  exact offsetBij_add ρ₁ ρ₂ (a.1 i)

theorem applyOffset_neg_applyOffset {n p ce cn : ℕ} (ρ : TreeNode n → ZMod p)
    (a : SgVertex n p ce cn) :
    applyOffset (-ρ) (applyOffset ρ a) = a := by
  rw [← applyOffset_add, neg_add_cancel, applyOffset_zero]

theorem applyOffset_congr {n p ce cn : ℕ} {ρ₁ ρ₂ : TreeNode n → ZMod p}
    {X : Finset (TreeNode n)} (heq : Set.EqOn ρ₁ ρ₂ X)
    {a : SgVertex n p ce cn} (ha : treeVerts a ⊆ X) :
    applyOffset ρ₁ a = applyOffset ρ₂ a := by
  refine Prod.ext (funext fun i => ?_) rfl
  change offsetBij ρ₁ (a.1 i) = offsetBij ρ₂ (a.1 i)
  simp only [offsetBij_apply]
  rw [heq (ha (mem_treeVerts a i))]

theorem applyOffset_eq_offsetPartialInj_applyTuple {n p ce cn : ℕ}
    (dom : Finset (TreeNode n × ZMod p)) (ρ : TreeNode n → ZMod p)
    (a : SgVertex n p ce cn) :
    (offsetPartialInj dom ρ).applyTuple a = applyOffset ρ a :=
  rfl

theorem applyOffset_injective {n p ce cn : ℕ} (ρ : TreeNode n → ZMod p) :
    Function.Injective (applyOffset (n := n) (p := p) (ce := ce) (cn := cn) ρ) := by
  intro a b h
  have := congrArg (applyOffset (-ρ)) h
  simpa only [applyOffset_neg_applyOffset] using this

/-! ### Null-height `nh(X, ρ)` (`main-theorem.tex:19`) -/

/-- Null-height `nh(X, ρ) = minHeight {v ∈ X | ρ v ≠ 0} - 1` in `ℤ` (`main-theorem.tex:19`).
Equals `n` when `ρ` vanishes on all of `X`, and `-1` when some leaf in `X` has `ρ v ≠ 0`. -/
def nullHeight {n p : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p) : ℤ := by
  classical
  exact (minHeight (X.filter (fun v => ρ v ≠ 0)) : ℤ) - 1

theorem nullHeight_zero {n p : ℕ} (X : Finset (TreeNode n)) :
    nullHeight X (0 : TreeNode n → ZMod p) = n := by
  classical
  have hemp : X.filter (fun v => (0 : TreeNode n → ZMod p) v ≠ 0) = ∅ := by simp
  simp only [nullHeight, hemp, minHeight_empty, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem nullHeight_lt_height_of_mem_ne_zero {n p : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} {v : TreeNode n} (hv : v ∈ X) (hnz : ρ v ≠ 0) :
    nullHeight X ρ + 1 ≤ height v := by
  classical
  simp only [nullHeight, sub_add_cancel]
  exact_mod_cast minHeight_le_of_mem ((Finset.mem_filter (p := fun v => ρ v ≠ 0)).mpr ⟨hv, hnz⟩)

theorem le_nullHeight_iff {n p : ℕ} {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p}
    {m : ℤ} (hm : m ≤ n) :
    m ≤ nullHeight X ρ ↔ ∀ v ∈ X, ρ v ≠ 0 → m + 1 ≤ height v := by
  classical
  simp only [nullHeight]
  constructor
  · intro h v hv hnz
    have hle := minHeight_le_of_mem ((Finset.mem_filter (p := fun v => ρ v ≠ 0)).mpr ⟨hv, hnz⟩)
    omega
  · intro hall
    by_cases hne : (X.filter (fun v => ρ v ≠ 0)).Nonempty
    · obtain ⟨v, hv, hveq⟩ := exists_mem_height_eq_minHeight hne
      rw [Finset.mem_filter] at hv
      have := hall v hv.1 hv.2
      omega
    · have hemp : X.filter (fun v => ρ v ≠ 0) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, minHeight_empty]
      omega

theorem nonneg_nullHeight_iff {n p : ℕ} {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p} :
    0 ≤ nullHeight X ρ ↔ ∀ v ∈ X, IsLeaf v → ρ v = 0 := by
  rw [le_nullHeight_iff (Int.natCast_nonneg n)]
  constructor
  · intro h v hv hleaf
    by_contra hnz
    have h1 := h v hv hnz
    have h0 : height v = 0 := by
      have hl : v.path.length = n := hleaf
      simp [height_eq_sub_length, hl]
    omega
  · intro h v hv hnz
    have hnotleaf : ¬ IsLeaf v := fun hl => hnz (h v hv hl)
    have hpos : 1 ≤ height v := by
      have := v.length_le
      rw [isLeaf_iff_length_eq] at hnotleaf
      rw [height_eq_sub_length]; omega
    omega

theorem nullHeight_le_n {n p : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p) :
    nullHeight X ρ ≤ n := by
  classical
  simp only [nullHeight]
  by_cases hne : (X.filter (fun v => ρ v ≠ 0)).Nonempty
  · obtain ⟨v, _, hveq⟩ := exists_mem_height_eq_minHeight hne
    have hle : height v ≤ n := height_le v
    omega
  · have hemp : X.filter (fun v => ρ v ≠ 0) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, minHeight_empty]
    omega

theorem nullHeight_mono_subset {n p : ℕ} {X Y : Finset (TreeNode n)} {ρ₁ ρ₂ : TreeNode n → ZMod p}
    (hXY : X ⊆ Y) (heq : Set.EqOn ρ₁ ρ₂ X) : nullHeight Y ρ₂ ≤ nullHeight X ρ₁ := by
  rw [le_nullHeight_iff (nullHeight_le_n Y ρ₂)]
  intro v hv hnz
  exact nullHeight_lt_height_of_mem_ne_zero (hXY hv) (by rwa [← heq hv])

theorem nullHeight_mono_support {n p : ℕ} {X : Finset (TreeNode n)} {ρ σ : TreeNode n → ZMod p}
    (hsupp : ∀ v ∈ X, σ v ≠ 0 → ρ v ≠ 0) : nullHeight X ρ ≤ nullHeight X σ := by
  rw [le_nullHeight_iff (nullHeight_le_n X ρ)]
  intro v hv hnz
  exact nullHeight_lt_height_of_mem_ne_zero hv (hsupp v hv hnz)

theorem nullHeight_neg {n p : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p) :
    nullHeight X (-ρ) = nullHeight X ρ := by
  exact le_antisymm
    (nullHeight_mono_support fun v _ h => by simpa using h)
    (nullHeight_mono_support fun v _ h => by simpa using h)

theorem nullHeight_smul_ge {n p : ℕ} (X : Finset (TreeNode n)) (d : ZMod p)
    (ρ : TreeNode n → ZMod p) : nullHeight X ρ ≤ nullHeight X (d • ρ) :=
  nullHeight_mono_support fun v _ h => fun h0 => h (by simp [h0])

theorem nullHeight_add_ge {n p : ℕ} (X : Finset (TreeNode n)) (ρ₁ ρ₂ : TreeNode n → ZMod p) :
    min (nullHeight X ρ₁) (nullHeight X ρ₂) ≤ nullHeight X (ρ₁ + ρ₂) := by
  rw [le_nullHeight_iff (le_trans (min_le_left _ _) (nullHeight_le_n X ρ₁))]
  intro v hv hnz
  have hor : ρ₁ v ≠ 0 ∨ ρ₂ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnz (by simp [hall.1, hall.2])
  rcases hor with h1 | h2
  · have := nullHeight_lt_height_of_mem_ne_zero hv h1; omega
  · have := nullHeight_lt_height_of_mem_ne_zero hv h2; omega

theorem nullHeight_extendClosure_ge {n p : ℕ} [Fact p.Prime] {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hρ : ConsistentOn X ρ) :
    nullHeight X ρ - X.card ≤ nullHeight (closure X) (extendClosure X ρ) := by
  rw [le_nullHeight_iff (by have := nullHeight_le_n X ρ; omega)]
  intro w hw hwnz
  obtain ⟨x, hxX, hxnz, hlt, _⟩ := exists_mem_ne_zero_height_lt_of_extendClosure hρ hw hwnz
  have h1 := nullHeight_lt_height_of_mem_ne_zero hxX hxnz
  omega

theorem exists_mem_height_eq_nullHeight_add_one {n p : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} (hlt : nullHeight X ρ < n) :
    ∃ v ∈ X, ρ v ≠ 0 ∧ (height v : ℤ) = nullHeight X ρ + 1 := by
  classical
  have hne : (X.filter (fun v => ρ v ≠ 0)).Nonempty := by
    by_contra hemp
    have he := Finset.not_nonempty_iff_eq_empty.mp hemp
    have : nullHeight X ρ = n := by
      simp only [nullHeight, he, minHeight_empty, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    omega
  obtain ⟨v, hv, hveq⟩ := exists_mem_height_eq_minHeight hne
  rw [Finset.mem_filter] at hv
  refine ⟨v, hv.1, hv.2, ?_⟩
  simp only [nullHeight, ← hveq]
  omega

/-! ### Lift sequences, partial isomorphisms,
  and liftable isomorphisms (`main-theorem.tex:19-48`) -/

/-- A sequence `σ : Fin r → TreeNode n → ZMod p` belongs to `lift_ρ(Y_0, ..., Y_{r-1})`
with size bound `s` (`main-theorem.tex:19`, Proposition `prop:sequence`). -/
@[expose] def IsLiftSeq {n p r : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p)
    (s : ℕ) (Y : Fin r → Finset (TreeNode n)) (σ : Fin r → TreeNode n → ZMod p) : Prop :=
  (∀ i, Set.EqOn (σ i) ρ X ∧ ConsistentOn (X ∪ Y i) (σ i)) ∧
  (∀ (i : Fin r) (hi : i.val + 1 < r),
    Set.EqOn (σ ⟨i.val + 1, hi⟩) (σ i) (Y i) ∧
    ConsistentOn (X ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (σ ⟨i.val + 1, hi⟩)) ∧
  (∀ i, ∀ y ∈ Y i, σ i y ≠ 0 →
    ∃ x ∈ X, ρ x ≠ 0 ∧ height x < height y + 2 * (X.card + s))

theorem isLiftSeq_nullHeight_ge {n p r s : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} {Y : Fin r → Finset (TreeNode n)}
    {σ : Fin r → TreeNode n → ZMod p} (hlift : IsLiftSeq X ρ s Y σ) (i : Fin r) :
    nullHeight X ρ - 2 * (X.card + s) ≤ nullHeight (X ∪ Y i) (σ i) := by
  rw [le_nullHeight_iff (by have := nullHeight_le_n X ρ; omega)]
  intro v hv hnz
  rcases Finset.mem_union.mp hv with hvX | hvY
  · have hnz' : ρ v ≠ 0 := by rwa [← (hlift.1 i).1 hvX]
    have h1 := nullHeight_lt_height_of_mem_ne_zero hvX hnz'
    omega
  · obtain ⟨x, hxX, hxnz, hlt⟩ := hlift.2.2 i v hvY hnz
    have h1 := nullHeight_lt_height_of_mem_ne_zero hxX hxnz
    omega

theorem isLiftSeq_nullHeight_pair_ge {n p r s : ℕ} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p} {Y : Fin r → Finset (TreeNode n)}
    {σ : Fin r → TreeNode n → ZMod p} (hlift : IsLiftSeq X ρ s Y σ)
    (i : Fin r) (hi : i.val + 1 < r) :
    nullHeight X ρ - 2 * (X.card + s) ≤
      nullHeight (X ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (σ ⟨i.val + 1, hi⟩) := by
  rw [le_nullHeight_iff (by have := nullHeight_le_n X ρ; omega)]
  intro v hv hnz
  rcases Finset.mem_union.mp hv with hvXY | hvY2
  · rcases Finset.mem_union.mp hvXY with hvX | hvY1
    · have hnz' : ρ v ≠ 0 := by rwa [← (hlift.1 ⟨i.val + 1, hi⟩).1 hvX]
      have h1 := nullHeight_lt_height_of_mem_ne_zero hvX hnz'
      omega
    · have hnz1 : σ i v ≠ 0 := by rwa [← (hlift.2.1 i hi).1 hvY1]
      obtain ⟨x, hxX, hxnz, hlt⟩ := hlift.2.2 i v hvY1 hnz1
      have h1 := nullHeight_lt_height_of_mem_ne_zero hxX hxnz
      omega
  · obtain ⟨x, hxX, hxnz, hlt⟩ := hlift.2.2 ⟨i.val + 1, hi⟩ v hvY2 hnz
    have h1 := nullHeight_lt_height_of_mem_ne_zero hxX hxnz
    omega

/-- `ρ` induces a partial isomorphism from semi-graph `G₁` to `G₂` on `X`. -/
@[expose] def IsSemiGraphPartialIso {n p ce cn : ℕ}
    (G₁ G₂ : SemiGraph (SgVertex n p ce cn)) (X : Finset (TreeNode n))
    (ρ : TreeNode n → ZMod p) : Prop :=
  ∀ u v : SgVertex n p ce cn, treeVerts u ⊆ X → treeVerts v ⊆ X →
    (G₁.edge u v ↔ G₂.edge (applyOffset ρ u) (applyOffset ρ v)) ∧
    (G₁.sim u v ↔ G₂.sim (applyOffset ρ u) (applyOffset ρ v))

/-- `ρ` induces a partial isomorphism from quotient graph `[G₁]` to `[G₂]` on `X`
(preserving both `[E]` and `≅`). -/
@[expose] def IsQuotPartialIso {n p ce cn : ℕ}
    (G₁ G₂ : SemiGraph (SgVertex n p ce cn)) (X : Finset (TreeNode n))
    (ρ : TreeNode n → ZMod p) : Prop :=
  ∀ u v : SgVertex n p ce cn, treeVerts u ⊆ X → treeVerts v ⊆ X →
    (G₁.quotEdge u v ↔ G₂.quotEdge (applyOffset ρ u) (applyOffset ρ v)) ∧
    (G₁.equivRel u v ↔ G₂.equivRel (applyOffset ρ u) (applyOffset ρ v))

theorem isQuotPartialIso_mono {n p ce cn : ℕ} {G₁ G₂ : SemiGraph (SgVertex n p ce cn)}
    {X Y : Finset (TreeNode n)} {ρ₁ ρ₂ : TreeNode n → ZMod p}
    (hXY : X ⊆ Y) (heq : Set.EqOn ρ₁ ρ₂ X) (hiso : IsQuotPartialIso G₁ G₂ Y ρ₂) :
    IsQuotPartialIso G₁ G₂ X ρ₁ := by
  intro u v hu hv
  rw [applyOffset_congr heq hu, applyOffset_congr heq hv]
  exact hiso u v (hu.trans hXY) (hv.trans hXY)

theorem isQuotPartialIso_symm {n p ce cn : ℕ} {G₁ G₂ : SemiGraph (SgVertex n p ce cn)}
    {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p}
    (hiso : IsQuotPartialIso G₁ G₂ X ρ) : IsQuotPartialIso G₂ G₁ X (-ρ) := by
  intro u v hu hv
  have hu' : treeVerts (applyOffset (-ρ) u) ⊆ X := by rwa [treeVerts_applyOffset]
  have hv' : treeVerts (applyOffset (-ρ) v) ⊆ X := by rwa [treeVerts_applyOffset]
  have h := hiso (applyOffset (-ρ) u) (applyOffset (-ρ) v) hu' hv'
  have hequ : applyOffset ρ (applyOffset (-ρ) u) = u := by
    rw [← applyOffset_add, add_neg_cancel, applyOffset_zero]
  have heqv : applyOffset ρ (applyOffset (-ρ) v) = v := by
    rw [← applyOffset_add, add_neg_cancel, applyOffset_zero]
  rw [hequ, heqv] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem isQuotPartialIso_trans {n p ce cn : ℕ} {G₁ G₂ G₃ : SemiGraph (SgVertex n p ce cn)}
    {X : Finset (TreeNode n)} {ρ₁ ρ₂ : TreeNode n → ZMod p}
    (h₁ : IsQuotPartialIso G₁ G₂ X ρ₁) (h₂ : IsQuotPartialIso G₂ G₃ X ρ₂) :
    IsQuotPartialIso G₁ G₃ X (ρ₂ + ρ₁) := by
  intro u v hu hv
  have h1 := h₁ u v hu hv
  have h2 := h₂ (applyOffset ρ₁ u) (applyOffset ρ₁ v)
    (by rwa [treeVerts_applyOffset]) (by rwa [treeVerts_applyOffset])
  rw [← applyOffset_add, ← applyOffset_add] at h2
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem isQuotPartialIso_refl {n p ce cn : ℕ} (G : SemiGraph (SgVertex n p ce cn))
    (X : Finset (TreeNode n)) : IsQuotPartialIso G G X 0 := by
  intro u v _ _
  simp [applyOffset_zero]

theorem isQuotPartialIso_smul {n p ce cn : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p}
    (hiso : IsQuotPartialIso G G X ρ) (d : ZMod p) :
    IsQuotPartialIso G G X (d • ρ) := by
  have hnat : ∀ k : ℕ, IsQuotPartialIso G G X ((k : ZMod p) • ρ) := by
    intro k
    induction k with
    | zero => simpa using isQuotPartialIso_refl G X
    | succ k ih =>
      have heq : ((k + 1 : ℕ) : ZMod p) • ρ = ρ + (k : ZMod p) • ρ := by
        ext v; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_succ]; ring
      rw [heq]
      exact isQuotPartialIso_trans ih hiso
  have hd : ((d.val : ℕ) : ZMod p) = d := ZMod.natCast_zmod_val d
  simpa only [hd] using hnat d.val

/-- **Proposition `degree`** (`main-theorem.tex:22-28`, with the implicit hypothesis `d₁ ≠ d₂`
explicitly stated as used at `main-theorem.tex:36`): if `ρ` induces a partial isomorphism over
`[G]` on `X` containing `treeVerts a`, and `f^{d₁}(a) ≅ f^{d₂}(a)` for distinct `d₁, d₂ : ZMod p`,
then `f(a) ≅ a`. -/
theorem equiv_of_pow_equiv {n p ce cn : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p}
    (hiso : IsQuotPartialIso G G X ρ) {a : SgVertex n p ce cn} (ha : treeVerts a ⊆ X)
    {d₁ d₂ : ZMod p} (hne : d₁ ≠ d₂)
    (heqv : G.equivRel (applyOffset (d₁ • ρ) a) (applyOffset (d₂ • ρ) a)) :
    G.equivRel (applyOffset ρ a) a := by
  let δ : ZMod p := d₁ - d₂
  have hδne : δ ≠ 0 := sub_ne_zero.mpr hne
  have hδ : G.equivRel (applyOffset (δ • ρ) a) a := by
    have hshift := (isQuotPartialIso_smul hiso (-d₂) (applyOffset (d₁ • ρ) a)
      (applyOffset (d₂ • ρ) a) (by rwa [treeVerts_applyOffset])
      (by rwa [treeVerts_applyOffset])).2.mp heqv
    rw [← applyOffset_add, ← applyOffset_add] at hshift
    have h1 : (-d₂) • ρ + d₁ • ρ = δ • ρ := by
      ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]; ring
    have h2 : (-d₂) • ρ + d₂ • ρ = 0 := by
      ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    rw [h1, h2, applyOffset_zero] at hshift
    exact hshift
  have hmult : ∀ m : ℕ, G.equivRel (applyOffset (((m : ZMod p) * δ) • ρ) a) a := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_smul, applyOffset_zero]
      exact Relation.EqvGen.refl a
    | succ m ih =>
      have hstep := (isQuotPartialIso_smul hiso δ (applyOffset (((m : ZMod p) * δ) • ρ) a) a
        (by rwa [treeVerts_applyOffset]) ha).2.mp ih
      rw [← applyOffset_add] at hstep
      have hsum : δ • ρ + ((m : ZMod p) * δ) • ρ = (((m + 1 : ℕ) : ZMod p) * δ) • ρ := by
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]; ring
      rw [hsum] at hstep
      exact Relation.EqvGen.trans _ _ _ hstep hδ
  have hinv := hmult (δ⁻¹).val
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hδne, one_smul] at hinv
  exact hinv

theorem equiv_pow_of_equiv {n p ce cn : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {X : Finset (TreeNode n)} {ρ : TreeNode n → ZMod p}
    (hiso : IsQuotPartialIso G G X ρ) {a : SgVertex n p ce cn} (ha : treeVerts a ⊆ X)
    (heqv : G.equivRel (applyOffset ρ a) a) (d : ZMod p) :
    G.equivRel (applyOffset (d • ρ) a) a := by
  have hnat : ∀ m : ℕ, G.equivRel (applyOffset ((m : ZMod p) • ρ) a) a := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_smul, applyOffset_zero]
      exact Relation.EqvGen.refl a
    | succ m ih =>
      have hstep := (hiso (applyOffset ((m : ZMod p) • ρ) a) a
        (by rwa [treeVerts_applyOffset]) ha).2.mp ih
      rw [← applyOffset_add] at hstep
      have hsum : ρ + (m : ZMod p) • ρ = ((m + 1 : ℕ) : ZMod p) • ρ := by
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]; ring
      rw [hsum] at hstep
      exact Relation.EqvGen.trans _ _ _ hstep heqv
  have hd : ((d.val : ℕ) : ZMod p) = d := ZMod.natCast_zmod_val d
  simpa only [hd] using hnat d.val

/-- `ρ` induces a liftable isomorphism from semi-graph `G₁` to `G₂` on `X`
(`main-theorem.tex:20`, one-sided forward form). -/
@[expose] def IsLiftableSemiGraphIso {n p ce cn : ℕ}
    (G₁ G₂ : SemiGraph (SgVertex n p ce cn)) (X : Finset (TreeNode n))
    (ρ : TreeNode n → ZMod p) : Prop :=
  ∀ (r : ℕ) (Y : Fin r → Finset (TreeNode n)), (∀ i, (Y i).card ≤ ce) →
    ∃ σ : Fin r → TreeNode n → ZMod p,
      IsLiftSeq X ρ ce Y σ ∧
      (∀ i, IsSemiGraphPartialIso G₁ G₂ (X ∪ Y i) (σ i)) ∧
      (∀ (i : Fin r) (hi : i.val + 1 < r),
        IsSemiGraphPartialIso G₁ G₂ (X ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (σ ⟨i.val + 1, hi⟩))

/-- `ρ` induces a liftable isomorphism from quotient graph `[G₁]` to `[G₂]` on `X`
(`main-theorem.tex:20`). -/
@[expose] def IsLiftableQuotIso {n p ce cn : ℕ}
    (G₁ G₂ : SemiGraph (SgVertex n p ce cn)) (X : Finset (TreeNode n))
    (ρ : TreeNode n → ZMod p) : Prop :=
  ∀ (r : ℕ) (Y : Fin r → Finset (TreeNode n)), (∀ i, (Y i).card ≤ ce) →
    ∃ σ : Fin r → TreeNode n → ZMod p,
      IsLiftSeq X ρ ce Y σ ∧
      (∀ i, IsQuotPartialIso G₁ G₂ (X ∪ Y i) (σ i)) ∧
      (∀ (i : Fin r) (hi : i.val + 1 < r),
        IsQuotPartialIso G₁ G₂ (X ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (σ ⟨i.val + 1, hi⟩))

private theorem equivRel_iff_exists_symm_path {V : Type*} (G : SemiGraph V) (u v : V) :
    G.equivRel u v ↔
      ∃ (r : ℕ) (hr : 0 < r) (d : Fin r → V),
        d ⟨0, hr⟩ = u ∧ d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = v ∧
        ∀ (i : Fin r) (hi : i.val + 1 < r),
          G.sim (d i) (d ⟨i.val + 1, hi⟩) ∨ G.sim (d ⟨i.val + 1, hi⟩) (d i) := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      refine ⟨2, by omega, ![a, b], rfl, rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact Or.inl hab
    | refl a =>
      exact ⟨1, by omega, fun _ => a, rfl, rfl, fun i hi => by omega⟩
    | symm a b _ ih =>
      obtain ⟨r, hr, d, hd0, hdl, hstep⟩ := ih
      refine ⟨r, hr, fun i => d ⟨r - 1 - i.val, by omega⟩, ?_, ?_, fun i hi => ?_⟩
      · simpa using hdl
      · convert hd0 using 2; ext; dsimp only; omega
      · have hidx : r - 1 - (i.val + 1) + 1 < r := by omega
        have hst := hstep ⟨r - 1 - (i.val + 1), by omega⟩ hidx
        have heq1 : (⟨r - 1 - (i.val + 1) + 1, hidx⟩ : Fin r) = ⟨r - 1 - i.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq1] at hst
        exact hst.symm
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨r₁, hr₁, d₁, hd₁0, hd₁l, hstep₁⟩ := ih1
      obtain ⟨r₂, hr₂, d₂, hd₂0, hd₂l, hstep₂⟩ := ih2
      refine ⟨r₁ + r₂ - 1, by omega,
        fun i => if h : i.val < r₁ then d₁ ⟨i.val, h⟩ else d₂ ⟨i.val - (r₁ - 1), by omega⟩,
        ?_, ?_, fun i hi => ?_⟩
      · simp [hr₁, hd₁0]
      · by_cases hlt : r₁ + r₂ - 1 - 1 < r₁
        · have hr₂1 : r₂ = 1 := by omega
          have heq : d₁ ⟨r₁ + r₂ - 1 - 1, hlt⟩ = d₁ ⟨r₁ - 1, Nat.sub_lt hr₁ Nat.one_pos⟩ := by
            congr 1; ext; dsimp only; omega
          have heq2 : d₂ ⟨0, hr₂⟩ = d₂ ⟨r₂ - 1, Nat.sub_lt hr₂ Nat.one_pos⟩ := by
            congr 1; ext; dsimp only; omega
          simp only [hlt, ↓reduceDIte, heq, hd₁l, ← hd₂0, heq2, hd₂l]
        · simp only [hlt, ↓reduceDIte]
          convert hd₂l using 2; ext; dsimp only; omega
      · by_cases h1 : i.val + 1 < r₁
        · have h0 : i.val < r₁ := by omega
          simp only [h0, h1, ↓reduceDIte]
          exact hstep₁ ⟨i.val, h0⟩ h1
        · by_cases h0 : i.val < r₁
          · have hi_eq : i.val = r₁ - 1 := by omega
            simp only [h0, h1, ↓reduceDIte]
            have hl1 : d₁ ⟨i.val, h0⟩ = b := by
              convert hd₁l using 2; ext; dsimp only; omega
            have hl2 : d₂ ⟨i.val + 1 - (r₁ - 1), by omega⟩ = d₂ ⟨1, by omega⟩ := by
              congr 1; ext; dsimp only; omega
            rw [hl1, hl2, ← hd₂0]
            exact hstep₂ ⟨0, hr₂⟩ (by dsimp only; omega)
          · simp only [h0, h1, ↓reduceDIte]
            have hidx : i.val - (r₁ - 1) + 1 < r₂ := by omega
            have hst := hstep₂ ⟨i.val - (r₁ - 1), by omega⟩ hidx
            have heq : (⟨i.val - (r₁ - 1) + 1, hidx⟩ : Fin r₂) =
                ⟨i.val + 1 - (r₁ - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [heq] at hst
  · rintro ⟨r, hr, d, rfl, rfl, hstep⟩
    have hgen : ∀ (k : ℕ) (hk : k < r), G.equivRel (d ⟨0, hr⟩) (d ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk
        have hk' : k < r := by omega
        refine Relation.EqvGen.trans _ _ _ (ih hk') ?_
        rcases hstep ⟨k, hk'⟩ hk with hs | hs
        · exact Relation.EqvGen.rel _ _ hs
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hs)
    exact hgen (r - 1) (Nat.sub_lt hr Nat.one_pos)

/-- Forward direction of Lemma `isomorph` (`main-theorem.tex:41-48`). -/
private theorem quot_preserve_of_isLiftableSemiGraphIso {n p ce cn : ℕ}
    {G₁ G₂ : SemiGraph (SgVertex n p ce cn)} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p}
    (hlift : IsLiftableSemiGraphIso G₁ G₂ X ρ) :
    ∀ u v : SgVertex n p ce cn, treeVerts u ⊆ X → treeVerts v ⊆ X →
      (G₁.equivRel u v → G₂.equivRel (applyOffset ρ u) (applyOffset ρ v)) ∧
      (G₁.quotEdge u v → G₂.quotEdge (applyOffset ρ u) (applyOffset ρ v)) := by
  have heqv_fwd : ∀ u v : SgVertex n p ce cn, treeVerts u ⊆ X → treeVerts v ⊆ X →
      G₁.equivRel u v → G₂.equivRel (applyOffset ρ u) (applyOffset ρ v) := by
    intro u v hu hv huv
    obtain ⟨r, hr, d, hd0, hdl, hstep⟩ := (equivRel_iff_exists_symm_path G₁ u v).mp huv
    let Y : Fin r → Finset (TreeNode n) := fun i => treeVerts (d i)
    obtain ⟨σ, hseq, _, hiso_pair⟩ := hlift r Y (fun i => card_treeVerts_le (d i))
    have hpath : ∀ (k : ℕ) (hk : k < r),
        G₂.equivRel (applyOffset (σ ⟨0, hr⟩) (d ⟨0, hr⟩)) (applyOffset (σ ⟨k, hk⟩) (d ⟨k,
          hk⟩)) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk
        have hk' : k < r := by omega
        refine Relation.EqvGen.trans _ _ _ (ih hk') ?_
        have heq_prev : applyOffset (σ ⟨k, hk'⟩) (d ⟨k, hk'⟩) =
            applyOffset (σ ⟨k + 1, hk⟩) (d ⟨k, hk'⟩) :=
          applyOffset_congr ((hseq.2.1 ⟨k, hk'⟩ hk).1.symm) Finset.Subset.rfl
        rw [heq_prev]
        have hiso := hiso_pair ⟨k, hk'⟩ hk
        have hsub1 : treeVerts (d ⟨k, hk'⟩) ⊆ X ∪ Y ⟨k, hk'⟩ ∪ Y ⟨k + 1, hk⟩ :=
          Finset.subset_union_left.trans' Finset.subset_union_right
        have hsub2 : treeVerts (d ⟨k + 1, hk⟩) ⊆ X ∪ Y ⟨k, hk'⟩ ∪ Y ⟨k + 1, hk⟩ :=
          Finset.subset_union_right
        rcases hstep ⟨k, hk'⟩ hk with hs | hs
        · exact Relation.EqvGen.rel _ _ ((hiso _ _ hsub1 hsub2).2.mp hs)
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((hiso _ _ hsub2 hsub1).2.mp hs))
    have hres := hpath (r - 1) (Nat.sub_lt hr Nat.one_pos)
    rw [hd0] at hres
    rw [hdl] at hres
    rw [applyOffset_congr (hseq.1 ⟨0, hr⟩).1 hu,
      applyOffset_congr (hseq.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).1 hv] at hres
    exact hres
  intro u v hu hv
  refine ⟨heqv_fwd u v hu hv, fun hedge => ?_⟩
  obtain ⟨a', b', ha', hb', he⟩ := hedge
  obtain ⟨r₁, hr₁, d₁, hd₁0, hd₁l, hstep₁⟩ := (equivRel_iff_exists_symm_path G₁ u a').mp ha'
  obtain ⟨r₂, hr₂, d₂, hd₂0, hd₂l, hstep₂⟩ :=
    (equivRel_iff_exists_symm_path G₁ b' v).mp (Relation.EqvGen.symm _ _ hb')
  let d : Fin (r₁ + r₂) → SgVertex n p ce cn := fun i =>
    if h : i.val < r₁ then d₁ ⟨i.val, h⟩ else d₂ ⟨i.val - r₁, by omega⟩
  let Y : Fin (r₁ + r₂) → Finset (TreeNode n) := fun i => treeVerts (d i)
  obtain ⟨σ, hseq, _, hiso_pair⟩ := hlift (r₁ + r₂) Y (fun i => card_treeVerts_le (d i))
  have hpath1 : ∀ (k : ℕ) (hk : k < r₁),
      G₂.equivRel (applyOffset (σ ⟨0, by omega⟩) (d ⟨0, by omega⟩))
        (applyOffset (σ ⟨k, by omega⟩) (d ⟨k, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hk' : k < r₁ := by omega
      refine Relation.EqvGen.trans _ _ _ (ih hk') ?_
      have heq_prev : applyOffset (σ ⟨k, by omega⟩) (d ⟨k, by omega⟩) =
          applyOffset (σ ⟨k + 1, by omega⟩) (d ⟨k, by omega⟩) :=
        applyOffset_congr ((hseq.2.1 ⟨k, by omega⟩ (by dsimp only; omega)).1.symm)
          Finset.Subset.rfl
      rw [heq_prev]
      have hiso := hiso_pair ⟨k, by omega⟩ (by dsimp only; omega)
      have hsub1 : treeVerts (d ⟨k, by omega⟩) ⊆ X ∪ Y ⟨k, by omega⟩ ∪ Y ⟨k + 1, by omega⟩ :=
        Finset.subset_union_left.trans' Finset.subset_union_right
      have hsub2 : treeVerts (d ⟨k + 1, by omega⟩) ⊆ X ∪ Y ⟨k, by omega⟩ ∪ Y ⟨k + 1, by omega⟩ :=
        Finset.subset_union_right
      have hdk : d ⟨k, by omega⟩ = d₁ ⟨k, hk'⟩ := by simp [d, hk']
      have hdk1 : d ⟨k + 1, by omega⟩ = d₁ ⟨k + 1, hk⟩ := by simp [d, hk]
      rcases hstep₁ ⟨k, hk'⟩ hk with hs | hs
      · rw [← hdk, ← hdk1] at hs
        exact Relation.EqvGen.rel _ _ ((hiso _ _ hsub1 hsub2).2.mp hs)
      · rw [← hdk, ← hdk1] at hs
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((hiso _ _ hsub2 hsub1).2.mp hs))
  have hpath2 : ∀ (k : ℕ) (hk : k < r₂),
      G₂.equivRel (applyOffset (σ ⟨r₁, by omega⟩) (d ⟨r₁, by omega⟩))
        (applyOffset (σ ⟨r₁ + k, by omega⟩) (d ⟨r₁ + k, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hk' : k < r₂ := by omega
      refine Relation.EqvGen.trans _ _ _ (ih hk') ?_
      have heq_prev : applyOffset (σ ⟨r₁ + k, by omega⟩) (d ⟨r₁ + k, by omega⟩) =
          applyOffset (σ ⟨r₁ + k + 1, by omega⟩) (d ⟨r₁ + k, by omega⟩) :=
        applyOffset_congr ((hseq.2.1 ⟨r₁ + k, by omega⟩ (by dsimp only; omega)).1.symm)
          Finset.Subset.rfl
      rw [heq_prev]
      have hiso := hiso_pair ⟨r₁ + k, by omega⟩ (by dsimp only; omega)
      have hsub1 : treeVerts (d ⟨r₁ + k, by omega⟩) ⊆
          X ∪ Y ⟨r₁ + k, by omega⟩ ∪ Y ⟨r₁ + k + 1, by omega⟩ :=
        Finset.subset_union_left.trans' Finset.subset_union_right
      have hsub2 : treeVerts (d ⟨r₁ + k + 1, by omega⟩) ⊆
          X ∪ Y ⟨r₁ + k, by omega⟩ ∪ Y ⟨r₁ + k + 1, by omega⟩ :=
        Finset.subset_union_right
      have hdk : d ⟨r₁ + k, by omega⟩ = d₂ ⟨k, hk'⟩ := by
        simp only [d, show ¬ r₁ + k < r₁ by omega, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      have hdk1 : d ⟨r₁ + k + 1, by omega⟩ = d₂ ⟨k + 1, hk⟩ := by
        simp only [d, show ¬ r₁ + k + 1 < r₁ by omega, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rcases hstep₂ ⟨k, hk'⟩ hk with hs | hs
      · rw [← hdk, ← hdk1] at hs
        exact Relation.EqvGen.rel _ _ ((hiso _ _ hsub1 hsub2).2.mp hs)
      · rw [← hdk, ← hdk1] at hs
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((hiso _ _ hsub2 hsub1).2.mp hs))
  have h1 := hpath1 (r₁ - 1) (Nat.sub_lt hr₁ Nat.one_pos)
  have h2 := hpath2 (r₂ - 1) (Nat.sub_lt hr₂ Nat.one_pos)
  have hd0_eq : d ⟨0, by omega⟩ = u := by simp [d, hr₁, hd₁0]
  have hda'_eq : d ⟨r₁ - 1, by omega⟩ = a' := by
    simp only [d, Nat.sub_lt hr₁ Nat.one_pos, ↓reduceDIte]; exact hd₁l
  have hdb'_eq : d ⟨r₁, by omega⟩ = b' := by
    simp only [d, lt_irrefl, ↓reduceDIte]
    convert hd₂0 using 2; ext; dsimp only; omega
  have hdv_eq : d ⟨r₁ + (r₂ - 1), by omega⟩ = v := by
    simp only [d, show ¬ r₁ + (r₂ - 1) < r₁ by omega, ↓reduceDIte]
    convert hd₂l using 2; ext; dsimp only; omega
  rw [hd0_eq, applyOffset_congr (hseq.1 ⟨0, by omega⟩).1 hu] at h1
  rw [hdv_eq, applyOffset_congr (hseq.1 ⟨r₁ + (r₂ - 1), by omega⟩).1 hv] at h2
  have hmid_hi : (⟨r₁ - 1, by omega⟩ : Fin (r₁ + r₂)).val + 1 < r₁ + r₂ := by dsimp only; omega
  have hmid_eq : (⟨(⟨r₁ - 1, by omega⟩ : Fin (r₁ + r₂)).val + 1, hmid_hi⟩ : Fin (r₁ + r₂)) =
      ⟨r₁, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hiso_mid := hiso_pair ⟨r₁ - 1, by omega⟩ hmid_hi
  have hbridge : applyOffset (σ ⟨r₁ - 1, by omega⟩) (d ⟨r₁ - 1, by omega⟩) =
      applyOffset (σ ⟨r₁, by omega⟩) (d ⟨r₁ - 1, by omega⟩) := by
    have hcon := (hseq.2.1 ⟨r₁ - 1, by omega⟩ hmid_hi).1
    rw [hmid_eq] at hcon
    exact applyOffset_congr hcon.symm Finset.Subset.rfl
  rw [hbridge] at h1
  have hsub_a : treeVerts (d ⟨r₁ - 1, by omega⟩) ⊆
      X ∪ Y ⟨r₁ - 1, by omega⟩ ∪ Y ⟨(⟨r₁ - 1, by omega⟩ : Fin (r₁ + r₂)).val + 1, hmid_hi⟩ :=
    Finset.subset_union_left.trans' Finset.subset_union_right
  have hsub_b : treeVerts (d ⟨r₁, by omega⟩) ⊆
      X ∪ Y ⟨r₁ - 1, by omega⟩ ∪ Y ⟨(⟨r₁ - 1, by omega⟩ : Fin (r₁ + r₂)).val + 1, hmid_hi⟩ := by
    rw [hmid_eq]; exact Finset.subset_union_right
  have hedge_mid : G₂.edge (applyOffset (σ ⟨r₁, by omega⟩) (d ⟨r₁ - 1, by omega⟩))
      (applyOffset (σ ⟨r₁, by omega⟩) (d ⟨r₁, by omega⟩)) := by
    have he' : G₁.edge (d ⟨r₁ - 1, by omega⟩) (d ⟨r₁, by omega⟩) := by rwa [hda'_eq, hdb'_eq]
    have htmp := (hiso_mid _ _ hsub_a hsub_b).1.mp he'
    rwa [hmid_eq] at htmp
  exact ⟨_, _, h1, Relation.EqvGen.symm _ _ h2, hedge_mid⟩

/-- **Lemma `isomorph`** (`main-theorem.tex:41-48`): if `ρ` induces a liftable isomorphism from
`G₁` to `G₂` on `X` and `-ρ` induces a liftable isomorphism from `G₂` to `G₁` on `X`, then `ρ`
induces a partial isomorphism from `[G₁]` to `[G₂]` on `X`. -/
theorem isQuotPartialIso_of_isLiftableSemiGraphIso {n p ce cn : ℕ}
    {G₁ G₂ : SemiGraph (SgVertex n p ce cn)} {X : Finset (TreeNode n)}
    {ρ : TreeNode n → ZMod p}
    (hfwd : IsLiftableSemiGraphIso G₁ G₂ X ρ)
    (hbwd : IsLiftableSemiGraphIso G₂ G₁ X (-ρ)) :
    IsQuotPartialIso G₁ G₂ X ρ := by
  intro u v hu hv
  have h1 := quot_preserve_of_isLiftableSemiGraphIso hfwd u v hu hv
  have h2 := quot_preserve_of_isLiftableSemiGraphIso hbwd (applyOffset ρ u) (applyOffset ρ v)
    (by rwa [treeVerts_applyOffset]) (by rwa [treeVerts_applyOffset])
  rw [applyOffset_neg_applyOffset, applyOffset_neg_applyOffset] at h2
  exact ⟨⟨h1.2, h2.2⟩, ⟨h1.1, h2.1⟩⟩

/-! ### Free and bounded nodes, strongly-bounding paths, and Proposition `ihestablish` -/

/-- `ρ` is *zero bar `u`* on `X` if `ρ x = 0` for all `x ∈ X \ {u}` (`main-theorem.tex:50`). -/
@[expose] def IsZeroBar {n p : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p)
    (u : TreeNode n) : Prop :=
  ∀ x ∈ X, x ≠ u → ρ x = 0

/-- `ρ` is a *spike at `u`* on `X` if `ρ` is zero bar `u` and `ρ u ≠ 0` (`main-theorem.tex:50`). -/
@[expose] def IsSpikeAt {n p : ℕ} (X : Finset (TreeNode n)) (ρ : TreeNode n → ZMod p)
    (u : TreeNode n) : Prop :=
  IsZeroBar X ρ u ∧ ρ u ≠ 0

/-- A frontier node `u ∈ frontier (closure (treeVerts a)) \ β` is *free in `[a]`*
(`main-theorem.tex:52`) if every zero-bar-`u` function `ρ` on `β ∪ frontier (closure (treeVerts a))`
is consistent and satisfies `bij(cl(ρ))(a) ≅ a`. -/
@[expose] def IsFreeInClass {n p ce cn : ℕ} (G : SemiGraph (SgVertex n p ce cn))
    (β : Finset (TreeNode n)) (a : SgVertex n p ce cn) (u : TreeNode n) : Prop :=
  let M := frontier (closure (treeVerts a))
  u ∈ M ∧ u ∉ β ∧
  ∀ ρ : TreeNode n → ZMod p, IsZeroBar (β ∪ M) ρ u →
    ConsistentOn (β ∪ M) ρ ∧
    G.equivRel (applyOffset (extendClosure (β ∪ M) ρ) a) a

/-- A frontier node `u ∈ frontier (closure (treeVerts a)) \ β` is *bounded in `[a]`* if it is not
free in `[a]` (`main-theorem.tex:52`). -/
@[expose] def IsBoundedInClass {n p ce cn : ℕ} (G : SemiGraph (SgVertex n p ce cn))
    (β : Finset (TreeNode n)) (a : SgVertex n p ce cn) (u : TreeNode n) : Prop :=
  let M := frontier (closure (treeVerts a))
  u ∈ M ∧ u ∉ β ∧ ¬ IsFreeInClass G β a u

/-- Characterization of bounded nodes (`main-theorem.tex:52`): if `u` is bounded in `[a]`, `ρ` is
a consistent spike at `u` on `β ∪ M`, and `extendClosure (β ∪ M) ρ` induces a partial isomorphism
over `[G]` on `treeVerts a`, then `bij(cl(ρ))(a) ≇ a`. -/
theorem not_equiv_of_isBoundedInClass_spike {n p ce cn : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {β : Finset (TreeNode n)}
    {a : SgVertex n p ce cn} {u : TreeNode n}
    (hb : IsBoundedInClass G β a u)
    {ρ : TreeNode n → ZMod p}
    (hspike : IsSpikeAt (β ∪ frontier (closure (treeVerts a))) ρ u)
    (hcons : ConsistentOn (β ∪ frontier (closure (treeVerts a))) ρ)
    (hiso : IsQuotPartialIso G G (treeVerts a)
      (extendClosure (β ∪ frontier (closure (treeVerts a))) ρ)) :
    ¬ G.equivRel (applyOffset (extendClosure (β ∪ frontier (closure (treeVerts a))) ρ) a) a := by
  intro heqv
  let M := frontier (closure (treeVerts a))
  apply hb.2.2
  refine ⟨hb.1, hb.2.1, fun σ hσzb => ?_⟩
  let d : ZMod p := σ u * (ρ u)⁻¹
  have hσeq : Set.EqOn σ (d • ρ) (↑(β ∪ M) : Set (TreeNode n)) := by
    intro v hv
    by_cases hvu : v = u
    · subst hvu
      simp only [Pi.smul_apply, smul_eq_mul, d, inv_mul_cancel_right₀ hspike.2]
    · simp only [Pi.smul_apply, smul_eq_mul, hσzb v hv hvu, hspike.1 v hv hvu, mul_zero]
  have hσcons : ConsistentOn (β ∪ M) σ :=
    consistentOn_congr hσeq.symm (consistentOn_smul d hcons)
  refine ⟨hσcons, ?_⟩
  have hcl_sub : treeVerts a ⊆ closure (β ∪ M) := by
    calc treeVerts a ⊆ closure (treeVerts a) := subset_closure _
      _ = closure M := (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
      _ ⊆ closure (β ∪ M) := closure_mono Finset.subset_union_right
  have hcl_eq : Set.EqOn (extendClosure (β ∪ M) σ) (d • extendClosure (β ∪ M) ρ)
      (closure (β ∪ M)) := by
    have hcl_smul : IsClosedConsistent (closure (β ∪ M)) (d • extendClosure (β ∪ M) ρ) := by
      intro v hv hvcl h0 h1
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [extendClosure_isClosedConsistent hcons v hv hvcl h0 h1, mul_add]
    refine eqOn_closure_of_isClosedConsistent (extendClosure_isClosedConsistent hσcons)
      hcl_smul fun v hv => ?_
    rw [extendClosure_eqOn hσcons hv, Pi.smul_apply, extendClosure_eqOn hcons hv]
    exact hσeq hv
  rw [applyOffset_congr (hcl_eq.mono hcl_sub) Finset.Subset.rfl]
  exact equiv_pow_of_equiv hiso Finset.Subset.rfl heqv d

/-- `a` *strongly bounds `u` at `i`* (`main-theorem.tex:54`) if for every `j > i` and every
consistent `ρ` on `β ∪ M_i ∪ treeVerts (a j)` that is zero bar `u` on `β ∪ M_i` and zero on
`treeVerts (a j)`, `ρ` induces a liftable isomorphism over `[G]` on `β ∪ M_i ∪ treeVerts (a j)`. -/
@[expose] def StronglyBoundsAt {n p ce cn t : ℕ} (G : SemiGraph (SgVertex n p ce cn))
    (β : Finset (TreeNode n)) (a : Fin t → SgVertex n p ce cn) (i : Fin t)
    (u : TreeNode n) : Prop :=
  let M := frontier (closure (treeVerts (a i)))
  ∀ (j : Fin t), i.val < j.val →
    ∀ ρ : TreeNode n → ZMod p,
      IsZeroBar (β ∪ M) ρ u →
      (∀ v ∈ treeVerts (a j), ρ v = 0) →
      ConsistentOn (β ∪ M ∪ treeVerts (a j)) ρ →
      IsLiftableQuotIso G G (β ∪ M ∪ treeVerts (a j)) ρ

/-- A sequence `a : Fin t → SgVertex n p ce cn` is a *strongly-bounding path*
(`main-theorem.tex:55-57`) if it is a directed path in `[G]` and strongly bounds every bounded
node at every step. -/
@[expose] def IsStronglyBoundingPath {n p ce cn t : ℕ} (G : SemiGraph (SgVertex n p ce cn))
    (β : Finset (TreeNode n)) (a : Fin t → SgVertex n p ce cn) : Prop :=
  (∀ (i : Fin t) (hi : i.val + 1 < t), G.quotEdge (a i) (a ⟨i.val + 1, hi⟩)) ∧
  (∀ (i : Fin t) (u : TreeNode n), IsBoundedInClass G β (a i) u → StronglyBoundsAt G β a i u)

/-- **Proposition `ihestablish`** (`main-theorem.tex:59-67`): along a directed path `a` starting at
`a i`, if `u` is bounded in `[a i]`, `a` strongly bounds `u` at `i`, and `u` does not lie in
`closure ((M_i.erase u) ∪ β ∪ treeVerts (a j))` for some `j > i`, then there is an index
`i < m ≤ j` with `p ≤ G.quotInDegree (a m)`. -/
theorem exists_high_inDegree_of_not_mem_closure {n p ce cn t : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {β : Finset (TreeNode n)}
    {a : Fin t → SgVertex n p ce cn}
    (hpath : ∀ (m : Fin t) (hm : m.val + 1 < t), G.quotEdge (a m) (a ⟨m.val + 1, hm⟩))
    {i j : Fin t} (hij : i.val < j.val)
    {u : TreeNode n} (hb : IsBoundedInClass G β (a i) u)
    (hsb : StronglyBoundsAt G β a i u)
    (hnotcl : u ∉ closure (((frontier (closure (treeVerts (a i)))).erase u) ∪ β ∪
      treeVerts (a j))) :
    ∃ m : Fin t, i.val < m.val ∧ m.val ≤ j.val ∧ p ≤ G.quotInDegree (a m) := by
  classical
  have : Finite (TreeNode n) := finite_treeNode n
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let M := frontier (closure (treeVerts (a i)))
  let D := β ∪ M ∪ treeVerts (a j)
  have hu_in_D : u ∈ D := Finset.mem_union_left _ (Finset.mem_union_right _ hb.1)
  have hD_erase : D.erase u = (M.erase u) ∪ β ∪ treeVerts (a j) := by
    ext v
    simp only [D, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, (hvβ | hvM) | hvj⟩
      · exact Or.inl (Or.inr hvβ)
      · exact Or.inl (Or.inl ⟨hne, hvM⟩)
      · exact Or.inr hvj
    · rintro ((⟨hne, hvM⟩ | hvβ) | hvj)
      · exact ⟨hne, Or.inl (Or.inr hvM)⟩
      · exact ⟨fun h => hb.2.1 (h ▸ hvβ), Or.inl (Or.inl hvβ)⟩
      · refine ⟨fun h => hnotcl ?_, Or.inr hvj⟩
        exact subset_closure _ (Finset.mem_union_right _ (h ▸ hvj))
  let ρ : TreeNode n → ZMod p := fun v => if v = u then 1 else 0
  have hconsD : ConsistentOn D ρ := by
    have hsp := consistentOn_spike_of_not_mem_closure (X := D) (u := u)
      (by rwa [hD_erase]) (1 : ZMod p)
    rwa [Finset.insert_eq_of_mem hu_in_D] at hsp
  have hzb : IsZeroBar (β ∪ M) ρ u := fun x _ hne => by simp [ρ, hne]
  have hzeroj : ∀ v ∈ treeVerts (a j), ρ v = 0 := fun v hv => by
    have hne : v ≠ u := fun h => hnotcl (subset_closure _ (Finset.mem_union_right _ (h ▸ hv)))
    simp [ρ, hne]
  have hlift := hsb j hij ρ hzb hzeroj hconsD
  let X := D
  let len := j.val - i.val + 1
  let idx (q : Fin len) : Fin t := ⟨i.val + q.val, by omega⟩
  let Y : Fin len → Finset (TreeNode n) := fun q => treeVerts (a (idx q))
  obtain ⟨σ, hseq, hiso_one, hiso_pair⟩ := hlift len Y (fun q => card_treeVerts_le (a (idx q)))
  have hex_eqv : ∃ q : ℕ, ∃ hq : q < len,
      G.equivRel (applyOffset (σ ⟨q, hq⟩) (a (idx ⟨q, hq⟩))) (a (idx ⟨q, hq⟩)) := by
    refine ⟨j.val - i.val, by omega, ?_⟩
    have hidx_last : idx ⟨j.val - i.val, by omega⟩ = j := Fin.ext (by simp [idx]; omega)
    rw [hidx_last]
    have hsub_j : treeVerts (a j) ⊆ X := Finset.subset_union_right
    have hzero_last : Set.EqOn (σ ⟨j.val - i.val, by omega⟩) 0 (treeVerts (a j)) := by
      intro v hv
      rw [(hseq.1 ⟨j.val - i.val, by omega⟩).1 (hsub_j hv)]
      exact hzeroj v hv
    rw [applyOffset_congr hzero_last Finset.Subset.rfl, applyOffset_zero]
    exact Relation.EqvGen.refl _
  let q₀ := Nat.find hex_eqv
  obtain ⟨hq₀, heqv_q₀⟩ := Nat.find_spec hex_eqv
  have hq₀_pos : 0 < q₀ := by
    by_contra h0
    have hq0_eq : q₀ = 0 := by omega
    have hidx0 : idx ⟨q₀, hq₀⟩ = i := Fin.ext (by simp [idx, hq0_eq])
    rw [hidx0] at heqv_q₀
    have hconsBM : ConsistentOn (β ∪ M) ρ :=
      consistentOn_subset Finset.subset_union_left hconsD
    have hsub_i_BM : treeVerts (a i) ⊆ closure (β ∪ M) := by
      calc treeVerts (a i) ⊆ closure (treeVerts (a i)) := subset_closure _
        _ = closure M := (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
        _ ⊆ closure (β ∪ M) := closure_mono Finset.subset_union_right
    have hcons_σ0 : ConsistentOn (X ∪ Y ⟨q₀, hq₀⟩) (σ ⟨q₀, hq₀⟩) := (hseq.1 ⟨q₀, hq₀⟩).2
    have hsub_BM_XY : β ∪ M ⊆ X ∪ Y ⟨q₀, hq₀⟩ :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hcl_BM_sub : closure (β ∪ M) ⊆ closure (X ∪ Y ⟨q₀, hq₀⟩) := closure_mono hsub_BM_XY
    have hcl_eq : Set.EqOn (extendClosure (X ∪ Y ⟨q₀, hq₀⟩) (σ ⟨q₀, hq₀⟩))
        (extendClosure (β ∪ M) ρ) (closure (β ∪ M)) := by
      refine eqOn_closure_of_isClosedConsistent
        (fun v hv hvcl h0 h1 => extendClosure_isClosedConsistent hcons_σ0 v hv
          (hcl_BM_sub hvcl) (hcl_BM_sub h0) (hcl_BM_sub h1))
        (extendClosure_isClosedConsistent hconsBM) fun v hv => ?_
      rw [extendClosure_eqOn hcons_σ0 (hsub_BM_XY hv),
        (hseq.1 ⟨q₀, hq₀⟩).1 (Finset.mem_union_left _ hv), extendClosure_eqOn hconsBM hv]
    have hsub_i_Y0 : treeVerts (a i) ⊆ Y ⟨q₀, hq₀⟩ := by
      simp only [Y, hidx0]; exact Finset.Subset.rfl
    have heq_σ0 : Set.EqOn (σ ⟨q₀, hq₀⟩) (extendClosure (β ∪ M) ρ) (treeVerts (a i)) := by
      intro v hv
      rw [← extendClosure_eqOn hcons_σ0 (Finset.mem_union_right _ (hsub_i_Y0 hv))]
      exact hcl_eq (hsub_i_BM hv)
    have hiso_i : IsQuotPartialIso G G (treeVerts (a i)) (extendClosure (β ∪ M) ρ) :=
      isQuotPartialIso_mono (hsub_i_Y0.trans Finset.subset_union_right) heq_σ0.symm
        (hiso_one ⟨q₀, hq₀⟩)
    rw [applyOffset_congr heq_σ0 Finset.Subset.rfl] at heqv_q₀
    exact not_equiv_of_isBoundedInClass_spike hb ⟨hzb, by simp [ρ]⟩ hconsBM hiso_i heqv_q₀
  let q_prev : Fin len := ⟨q₀ - 1, by omega⟩
  have hq_succ : q_prev.val + 1 < len := by dsimp only [q_prev]; omega
  have hq_eq : (⟨q_prev.val + 1, hq_succ⟩ : Fin len) = ⟨q₀, hq₀⟩ :=
    Fin.ext (by simp [q_prev]; omega)
  have hnot_eqv_prev : ¬ G.equivRel (applyOffset (σ q_prev) (a (idx q_prev))) (a (idx q_prev)) :=
    fun h => Nat.find_min hex_eqv (by dsimp only [q_prev]; omega) ⟨q_prev.isLt, h⟩
  let S := X ∪ Y q_prev ∪ Y ⟨q₀, hq₀⟩
  have hiso_step : IsQuotPartialIso G G S (σ ⟨q₀, hq₀⟩) := by
    have h := hiso_pair q_prev hq_succ
    simpa only [hq_eq] using h
  have heq_prev_off : Set.EqOn (σ ⟨q₀, hq₀⟩) (σ q_prev) (Y q_prev) := by
    have h := (hseq.2.1 q_prev hq_succ).1
    simpa only [hq_eq] using h
  have hsub_prev : treeVerts (a (idx q_prev)) ⊆ S :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hsub_cur : treeVerts (a (idx ⟨q₀, hq₀⟩)) ⊆ S := Finset.subset_union_right
  have hnot_eqv_σ : ¬ G.equivRel (applyOffset (σ ⟨q₀, hq₀⟩) (a (idx q_prev))) (a (idx q_prev)) := by
    rwa [applyOffset_congr heq_prev_off Finset.Subset.rfl]
  have hedge_step : G.quotEdge (a (idx q_prev)) (a (idx ⟨q₀, hq₀⟩)) := by
    have hm : (idx q_prev).val + 1 < t := by simp [idx, q_prev]; omega
    have hnext : (⟨(idx q_prev).val + 1, hm⟩ : Fin t) = idx ⟨q₀, hq₀⟩ :=
      Fin.ext (by simp [idx, q_prev]; omega)
    simpa only [hnext] using hpath (idx q_prev) hm
  let f : ZMod p → G.Quot := fun d =>
    Quotient.mk G.setoid (applyOffset (d • σ ⟨q₀, hq₀⟩) (a (idx q_prev)))
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ heq
    by_contra hne
    have hrel := (Quotient.eq (r := G.setoid)).mp heq
    exact hnot_eqv_σ (equiv_of_pow_equiv hiso_step hsub_prev hne hrel)
  have hf_mem : ∀ d : ZMod p,
      f d ∈ {c : G.Quot | G.quotGraph.edge c (Quotient.mk G.setoid (a (idx ⟨q₀, hq₀⟩)))} := by
    intro d
    rw [Set.mem_ofPred_eq, SemiGraph.quotGraph_edge_mk]
    have h1 := (isQuotPartialIso_smul hiso_step d _ _ hsub_prev hsub_cur).1.mp hedge_step
    have h2 := equiv_pow_of_equiv hiso_step hsub_cur heqv_q₀ d
    exact (G.quotEdge_congr (Relation.EqvGen.refl _) h2).mp h1
  refine ⟨idx ⟨q₀, hq₀⟩, by simp [idx]; omega, by simp [idx]; omega, ?_⟩
  have hsub_range : Set.range f ⊆
      {c : G.Quot | G.quotGraph.edge c (Quotient.mk G.setoid (a (idx ⟨q₀, hq₀⟩)))} := by
    rintro _ ⟨d, rfl⟩; exact hf_mem d
  calc p = Nat.card (ZMod p) := (Nat.card_zmod p).symm
    _ = Set.ncard (Set.range f) := (Set.ncard_range_of_injective hf_inj).symm
    _ ≤ G.quotInDegree (a (idx ⟨q₀, hq₀⟩)) := by
        exact Set.ncard_le_ncard hsub_range (Set.toFinite _)

/-! ### Lemma `final`: null-height drop and high in-degree (`main-theorem.tex:71-105`) -/

/-- No element of the frontier `M = frontier (closure Y)` belongs to `closure (M.erase w)`. -/
private theorem not_mem_closure_frontier_erase {n p : ℕ} [Fact p.Prime]
    (Y : Finset (TreeNode n)) {w : TreeNode n} (hw : w ∈ frontier (closure Y)) :
    w ∉ closure ((frontier (closure Y)).erase w) := by
  classical
  intro hmem
  let M := frontier (closure Y)
  have hw_not_er : w ∉ M.erase w := Finset.notMem_erase w M
  obtain ⟨r, F, hFmin, hrnotF, hsub, hw_in, _⟩ := exists_circuit_of_mem_closure hmem hw_not_er
  have hsub_M : insert r F ⊆ M := fun y hy => by
    rcases Finset.mem_insert.mp (hsub hy) with rfl | hy'
    · exact hw
    · exact (Finset.mem_erase.mp hy').2
  let c : TreeNode n → ZMod p := fun v =>
    if v = r then 1 else if v ∈ F then -1 else 0
  have hrel : ∑ v ∈ M, c v • leafIndicator p v = 0 := by
    have hsupp : ∀ v ∈ M, v ∉ insert r F → c v • leafIndicator p v = 0 := by
      intro v _ hv
      have h1 : v ≠ r := fun h => hv (h ▸ Finset.mem_insert_self r F)
      have h2 : v ∉ F := fun h => hv (Finset.mem_insert_of_mem h)
      simp [c, h1, h2]
    rw [← Finset.sum_subset hsub_M hsupp, Finset.sum_insert hrnotF]
    have hcr : c r = 1 := by simp [c]
    have hcF : ∑ v ∈ F, c v • leafIndicator p v = - ∑ v ∈ F, leafIndicator p v := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : v ≠ r := fun h => hrnotF (h ▸ hv)
      simp [c, hne, hv]
    rw [hcr, one_smul, hcF, leafIndicator_eq_sum_of_minimallyEncloses p hFmin, add_neg_cancel]
  have hr0 := frontier_linearRel_eq_zero (isClosed_closure Y) hrel r
    (hsub_M (Finset.mem_insert_self r F))
  simp [c] at hr0

/-- **Lemma `final`** (`main-theorem.tex:71-105`), proved under the sharp parameter bound
`β.card + 2 * ce ≤ k` (`k ≥ 2`) and requiring `StronglyBoundsAt` only at bounded nodes where
`σ i u ≠ 0` (matching the exact application in `lem:main-game`). -/
theorem card_high_inDegree_ge_of_nullHeight_drop {n p ce cn k t : ℕ} [Fact p.Prime]
    {G : SemiGraph (SgVertex n p ce cn)} {β : Finset (TreeNode n)}
    (hk : 2 ≤ k) (hbound : β.card + 2 * ce ≤ k)
    (ht : 0 < t)
    (a : Fin t → SgVertex n p ce cn)
    (hpath : ∀ (i : Fin t) (hi : i.val + 1 < t), G.quotEdge (a i) (a ⟨i.val + 1, hi⟩))
    (ρ σ : Fin t → TreeNode n → ZMod p)
    (hβ_agree : ∀ i, Set.EqOn (ρ i) (ρ ⟨0, ht⟩) β)
    (hσ_β : ∀ i, Set.EqOn (σ i) (ρ i) β)
    (hσ_M : ∀ i, ∀ u ∈ frontier (closure (treeVerts (a i))), u ∉ β →
      (IsFreeInClass G β (a i) u → σ i u = 0) ∧
      (IsBoundedInClass G β (a i) u → σ i u = ρ i u))
    (hstep : ∀ (i : Fin t) (hi : i.val + 1 < t),
      ∀ y ∈ frontier (closure (treeVerts (a ⟨i.val + 1, hi⟩))),
        ρ ⟨i.val + 1, hi⟩ y ≠ 0 →
        ∃ x ∈ β ∪ frontier (closure (treeVerts (a i))),
          σ i x ≠ 0 ∧ height x < height y + 2 * k)
    (hsb : ∀ (i : Fin t) (u : TreeNode n),
      IsBoundedInClass G β (a i) u → σ i u ≠ 0 → StronglyBoundsAt G β a i u) :
    ∀ (r : ℕ),
      nullHeight (β ∪ frontier (closure (treeVerts (a ⟨0, ht⟩)))) (ρ ⟨0, ht⟩) -
        nullHeight (β ∪ frontier (closure (treeVerts (a ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩))))
          (ρ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩) ≥ (k : ℤ) ^ 3 * r →
      r ≤ (Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ p ≤ G.quotInDegree (a i))).card := by
  classical
  let M (i : Fin t) : Finset (TreeNode n) := frontier (closure (treeVerts (a i)))
  let nh₀ : ℤ := nullHeight (β ∪ M ⟨0, ht⟩) (ρ ⟨0, ht⟩)
  let A (ℓ : Fin t) : Finset (Fin t) :=
    Finset.univ.filter (fun i : Fin t => 0 < i.val ∧ i.val ≤ ℓ.val ∧ p ≤ G.quotInDegree (a i))
  have hM_card : ∀ i, (M i).card ≤ ce := fun i =>
    (card_frontier_closure_le (treeVerts (a i))).trans (card_treeVerts_le (a i))
  have hmain : ∀ (r : ℕ), ∀ (ℓ : Fin t) (u : TreeNode n),
      u ∈ β ∪ M ℓ → ρ ℓ u ≠ 0 →
      (k : ℤ) ^ 3 * r ≤ nh₀ + 1 - height u →
      r ≤ (A ℓ).card := by
    intro r
    induction r with
    | zero => intro _ _ _ _ _; exact Nat.zero_le _
    | succ r ih =>
      intro ℓ u hu hnz hdrop
      have hdrop_pos : 2 ≤ nh₀ + 1 - height u := by
        have hk3 : (8 : ℤ) ≤ (k : ℤ) ^ 3 := by
          have h2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
          have h4 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
          nlinarith
        have : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 3 * (r + 1 : ℕ) := by
          have hr : (1 : ℤ) ≤ (r + 1 : ℕ) := by omega
          nlinarith
        omega
      have hunotβ : u ∉ β := by
        intro huβ
        have hnz0 : ρ ⟨0, ht⟩ u ≠ 0 := by rwa [← hβ_agree ℓ huβ]
        have hle := nullHeight_lt_height_of_mem_ne_zero (Finset.mem_union_left (M ⟨0, ht⟩) huβ) hnz0
        omega
      have huM : u ∈ M ℓ := (Finset.mem_union.mp hu).resolve_left hunotβ
      -- Backward chain from `(ℓ, u)` until hitting `β` or `0`.
      have hchain : ∀ (m : ℕ) (hm : m < t) (v : TreeNode n),
          v ∈ M ⟨m, hm⟩ → v ∉ β → ρ ⟨m, hm⟩ v ≠ 0 →
          ∃ (s : ℕ) (hs : s ≤ m) (w : ∀ q : ℕ, s ≤ q → q ≤ m → TreeNode n),
            w m hs le_rfl = v ∧
            nh₀ + 1 ≤ height (w s le_rfl hs) ∧
            (∀ q (hsq : s < q) (hqm : q < m),
              w q (le_of_lt hsq) (le_of_lt hqm) ∈ M ⟨q, by omega⟩ ∧
              w q (le_of_lt hsq) (le_of_lt hqm) ∉ β ∧
              IsBoundedInClass G β (a ⟨q, by omega⟩) (w q (le_of_lt hsq) (le_of_lt hqm)) ∧
              ρ ⟨q, by omega⟩ (w q (le_of_lt hsq) (le_of_lt hqm)) ≠ 0 ∧
              σ ⟨q, by omega⟩ (w q (le_of_lt hsq) (le_of_lt hqm)) ≠ 0) ∧
            (∀ q (hsq : s ≤ q) (hqm : q < m),
              height (w q hsq (le_of_lt hqm)) <
                height (w (q + 1) (by omega) (by omega)) + 2 * k) := by
        intro m
        induction m with
        | zero =>
          intro hm v hvM hvnotβ hvnz
          refine ⟨0, le_rfl, fun _ _ _ => v, rfl, ?_, fun _ h1 h2 => by omega,
            fun _ _ h2 => by omega⟩
          exact nullHeight_lt_height_of_mem_ne_zero (Finset.mem_union_right _ hvM) hvnz
        | succ m ihm =>
          intro hm v hvM hvnotβ hvnz
          obtain ⟨x, hxBM, hxσnz, hxlt⟩ := hstep ⟨m, by omega⟩ hm v hvM hvnz
          by_cases hxβ : x ∈ β
          · refine ⟨m, Nat.le_succ m,
              fun q hsq hqm => if q = m then x else v,
              by simp, ?_, fun _ h1 h2 => by omega, fun q hsq hqm => ?_⟩
            · simp only [↓reduceIte]
              have hnz0 : ρ ⟨0, ht⟩ x ≠ 0 := by
                rw [← hβ_agree ⟨m, by omega⟩ hxβ, ← hσ_β ⟨m, by omega⟩ hxβ]
                exact hxσnz
              exact nullHeight_lt_height_of_mem_ne_zero (Finset.mem_union_left _ hxβ) hnz0
            · have hqm_eq : q = m := by omega
              subst hqm_eq
              simpa using hxlt
          · have hxM : x ∈ M ⟨m, by omega⟩ := (Finset.mem_union.mp hxBM).resolve_left hxβ
            have hxbnd : IsBoundedInClass G β (a ⟨m, by omega⟩) x := by
              refine ⟨hxM, hxβ, fun hfree => hxσnz ((hσ_M ⟨m, by omega⟩ x hxM hxβ).1 hfree)⟩
            have hxρnz : ρ ⟨m, by omega⟩ x ≠ 0 := by
              rwa [← (hσ_M ⟨m, by omega⟩ x hxM hxβ).2 hxbnd]
            obtain ⟨s, hs, w', hw'end, hw'top, hw'mid, hw'step⟩ :=
              ihm (by omega) x hxM hxβ hxρnz
            refine ⟨s, Nat.le_succ_of_le hs,
              fun q hsq hqm => if h : q ≤ m then w' q hsq h else v,
              by simp, ?_, fun q hsq hqm => ?_, fun q hsq hqm => ?_⟩
            · simp only [hs, ↓reduceDIte]; exact hw'top
            · have hqm' : q ≤ m := by omega
              simp only [hqm', ↓reduceDIte]
              by_cases hqlt : q < m
              · exact hw'mid q hsq hqlt
              · have hqeq : q = m := by omega
                subst hqeq
                rw [hw'end]
                exact ⟨hxM, hxβ, hxbnd, hxρnz, hxσnz⟩
            · by_cases hqlt : q < m
              · have hq1 : q + 1 ≤ m := by omega
                have hq0 : q ≤ m := by omega
                simp only [hq0, hq1, ↓reduceDIte]
                exact hw'step q hsq hqlt
              · have hqeq : q = m := by omega
                subst hqeq
                simp only [le_refl, ↓reduceDIte, show ¬ q + 1 ≤ q by omega, hw'end]
                exact hxlt
      obtain ⟨s, hs, w, hwend, hwtop, hwmid, hwstep⟩ := hchain ℓ.val ℓ.isLt u huM hunotβ hnz
      have hs_lt_ℓ : s < ℓ.val := by
        by_contra hge
        have hseq : s = ℓ.val := le_antisymm hs (by omega)
        subst hseq
        rw [hwend] at hwtop
        omega
      let d : ℕ := (β ∪ treeVerts (a ℓ)).card
      have hd_le : d ≤ k - 1 := by
        have h1 : d ≤ β.card + (treeVerts (a ℓ)).card := Finset.card_union_le _ _
        have h2 : (treeVerts (a ℓ)).card ≤ ce := card_treeVerts_le (a ℓ)
        by_cases hce : ce = 0
        · -- If `ce = 0`, `treeVerts (a ℓ) = ∅`, so `M ℓ = ∅`, contradicting `u ∈ M ℓ`.
          have hemp : treeVerts (a ℓ) = ∅ :=
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hce ▸ h2))
          have hM_emp : M ℓ = ∅ := by
            simp only [M, hemp, closure_empty]
            exact Finset.subset_empty.mp (frontier_subset ∅)
          exact absurd (hM_emp ▸ huM) (Finset.notMem_empty u)
        · omega
      let Δ : ℕ := 4 * k - 5
      let T (idx : ℕ) : ℕ := height u + 1 + Δ * idx
      -- Total height span bound: `T d + 2 * k - 2 ≤ height u + k ^ 3 - 2`.
      have hspan : (T d : ℤ) + (2 * k - 2 : ℤ) ≤ height u + (k : ℤ) ^ 3 - 2 := by
        have hk3_bound : 1 + (4 * k - 5) * (k - 1) + (2 * k - 2) + 2 ≤ k ^ 3 := by
          rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
          · decide
          · decide
          · zify [show 1 ≤ k by omega, show 5 ≤ 4 * k by omega, show 2 ≤ 2 * k by omega]
            have hkz : (4 : ℤ) ≤ k := by exact_mod_cast hk4
            have hcube : (0 : ℤ) ≤ ((k : ℤ) - 4) * (k : ℤ) ^ 2 :=
              mul_nonneg (sub_nonneg.mpr hkz) (sq_nonneg (k : ℤ))
            nlinarith
        have hdΔ : Δ * d ≤ (4 * k - 5) * (k - 1) := Nat.mul_le_mul_left Δ hd_le
        have hnat : T d + (2 * k - 2) + 2 ≤ height u + k ^ 3 := by
          dsimp only [T]; omega
        have hcast : ((T d + (2 * k - 2) + 2 : ℕ) : ℤ) ≤ ((height u + k ^ 3 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        push_cast [show 2 ≤ 2 * k by omega] at hcast
        linarith
      -- Show `height (w (s + 1)) ≥ T d`, so every threshold `T a` (`a ≤ d`) is crossed strictly
      -- above `s`!
      have hs1_ge : T d ≤ height (w (s + 1) (by omega) (by omega)) := by
        have hstep0 := hwstep s le_rfl hs_lt_ℓ
        have hTd_le : (T d : ℤ) ≤ nh₀ + 1 - (2 * k : ℤ) := by
          have hk3r : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 3 * (r + 1 : ℕ) := by
            have hk3pos : (0 : ℤ) ≤ (k : ℤ) ^ 3 := by positivity
            have hr1 : (1 : ℤ) ≤ (r + 1 : ℕ) := by omega
            nlinarith
          linarith
        omega
      have hweq : ∀ (a b : ℕ) (hsa : s ≤ a) (haℓ : a ≤ ℓ.val) (hsb : s ≤ b) (hbℓ : b ≤ ℓ.val),
          a = b → w a hsa haℓ = w b hsb hbℓ := by
        rintro a _ hsa haℓ hsb hbℓ rfl; rfl
      -- For each `idx ≤ d`, let `m_of idx` be the largest index `q < ℓ.val` with `s < q` and
      -- `T idx ≤ height (w q)`.
      have hex_m : ∀ idx ≤ d, ∃ q : ℕ, ∃ hsq : s < q, ∃ hqℓ : q < ℓ.val,
          T idx ≤ height (w q (le_of_lt hsq) (le_of_lt hqℓ)) ∧
          height (w q (le_of_lt hsq) (le_of_lt hqℓ)) ≤ T idx + 2 * k - 2 := by
        intro idx hidx
        let Sset : Finset ℕ := (Finset.Ioo s ℓ.val).filter fun q =>
          if h : s < q ∧ q < ℓ.val then T idx ≤ height (w q (le_of_lt h.1) (le_of_lt h.2))
          else False
        have hs1_lt_ℓ : s + 1 < ℓ.val := by
          by_contra hge
          have heq : s + 1 = ℓ.val := by omega
          have hwend' : w (s + 1) (by omega) (by omega) = u :=
            (hweq (s + 1) ℓ.val (by omega) (by omega) hs le_rfl heq).trans hwend
          rw [hwend'] at hs1_ge
          dsimp only [T] at hs1_ge
          omega
        have hne_S : Sset.Nonempty := by
          refine ⟨s + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hs1_lt_ℓ⟩, ?_⟩⟩
          have hcond : s < s + 1 ∧ s + 1 < ℓ.val := ⟨by omega, hs1_lt_ℓ⟩
          simp only [hcond, and_self, ↓reduceDIte]
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left Δ hidx) _) hs1_ge
        let qmax := Sset.max' hne_S
        have hqmax_mem := Finset.mem_filter.mp (Finset.max'_mem Sset hne_S)
        have hqmax_ioo := Finset.mem_Ioo.mp hqmax_mem.1
        have hqmax_ge : T idx ≤ height (w qmax (le_of_lt hqmax_ioo.1) (le_of_lt hqmax_ioo.2)) := by
          simpa only [hqmax_ioo, and_self, ↓reduceDIte] using hqmax_mem.2
        have hnext_lt : height (w (qmax + 1) (by omega) (by omega)) < T idx := by
          by_cases hlast : qmax + 1 = ℓ.val
          · have hwend' : w (qmax + 1) (by omega) (by omega) = u :=
              (hweq (qmax + 1) ℓ.val (by omega) (by omega) hs le_rfl hlast).trans hwend
            rw [hwend']; dsimp only [T]; omega
          · by_contra hge
            push Not at hge
            have hmem1 : qmax + 1 ∈ Sset := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
              have hc : s < qmax + 1 ∧ qmax + 1 < ℓ.val := ⟨by omega, by omega⟩
              simp only [hc, and_self, ↓reduceDIte]
              exact hge
            have hle := Finset.le_max' Sset (qmax + 1) hmem1
            omega
        have hst := hwstep qmax (le_of_lt hqmax_ioo.1) hqmax_ioo.2
        refine ⟨qmax, hqmax_ioo.1, hqmax_ioo.2, hqmax_ge, by omega⟩
      -- Choose `q_of idx` and `v_of idx` for `idx : Fin (d + 1)`.
      let m_of (idx : Fin (d + 1)) : ℕ :=
        (hex_m idx.val (Nat.lt_succ_iff.mp idx.isLt)).choose
      have hm_spec (idx : Fin (d + 1)) :=
        (hex_m idx.val (Nat.lt_succ_iff.mp idx.isLt)).choose_spec
      have hm_s (idx : Fin (d + 1)) : s < m_of idx := (hm_spec idx).choose
      have hm_ℓ (idx : Fin (d + 1)) : m_of idx < ℓ.val := (hm_spec idx).choose_spec.choose
      have hm_bounds (idx : Fin (d + 1)) :
          T idx.val ≤ height (w (m_of idx) (le_of_lt (hm_s idx)) (le_of_lt (hm_ℓ idx))) ∧
          height (w (m_of idx) (le_of_lt (hm_s idx)) (le_of_lt (hm_ℓ idx))) ≤
            T idx.val + 2 * k - 2 :=
        (hm_spec idx).choose_spec.choose_spec
      let v_of (idx : Fin (d + 1)) : TreeNode n :=
        w (m_of idx) (le_of_lt (hm_s idx)) (le_of_lt (hm_ℓ idx))
      -- Let `m_min` be the minimum of `m_of idx` (achieving IH with `r`!).
      -- Actually, even simpler: take `idx_min : Fin (d + 1)` minimizing `m_of`!
      -- Every `m_of idx` has `height (v_of idx) ≤ T d + 2 * k - 2 ≤ height u + k^3`, so
      -- `nh₀ - height (v_of idx_min) ≥ k^3 * r`, giving `r ≤ (A ⟨m_of idx_min, _⟩).card`!
      have hfin_ne : (Finset.univ : Finset (Fin (d + 1))).Nonempty :=
        ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _⟩
      obtain ⟨idx_min, _, hidx_min⟩ := Finset.exists_min_image Finset.univ m_of hfin_ne
      let ℓ' : Fin t := ⟨m_of idx_min, lt_trans (hm_ℓ idx_min) ℓ.isLt⟩
      have hmid_min := hwmid (m_of idx_min) (hm_s idx_min) (hm_ℓ idx_min)
      have hdrop_min : (k : ℤ) ^ 3 * r ≤ nh₀ + 1 - height (v_of idx_min) := by
        have h1 : height (v_of idx_min) ≤ T d + 2 * k - 2 := by
          have h2 := (hm_bounds idx_min).2
          have h3 : T idx_min.val ≤ T d :=
            Nat.add_le_add_left (Nat.mul_le_mul_left Δ (Nat.lt_succ_iff.mp idx_min.isLt)) _
          dsimp only [v_of]
          omega
        have h1z : (height (v_of idx_min) : ℤ) ≤ (T d : ℤ) + (2 * k - 2 : ℤ) := by
          have hcast : ((height (v_of idx_min) : ℕ) : ℤ) ≤ ((T d + (2 * k - 2) : ℕ) : ℤ) := by
            exact_mod_cast (show height (v_of idx_min) ≤ T d + (2 * k - 2) by omega)
          push_cast [show 2 ≤ 2 * k by omega] at hcast
          exact hcast
        have hmul : (k : ℤ) ^ 3 * (r + 1 : ℕ) = (k : ℤ) ^ 3 * r + (k : ℤ) ^ 3 := by push_cast; ring
        linarith
      have hih : r ≤ (A ℓ').card :=
        ih ℓ' (v_of idx_min) (Finset.mem_union_right _ hmid_min.1) hmid_min.2.2.2.1 hdrop_min
      have hA_sub : A ℓ' ⊆ A ℓ := by
        intro q hq
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.1, le_trans hq.2.1 (le_of_lt (hm_ℓ idx_min)), hq.2.2⟩
      suffices hstrict : A ℓ' ≠ A ℓ by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, hstrict⟩)
        omega
      intro hA_eq
      -- If `A ℓ' = A ℓ`, no index in `(m_of idx_min, ℓ]` has in-degree `≥ p`.
      -- Hence for every `idx : Fin (d + 1)`, `v_of idx ∈ closure ((M_idx.erase v_of idx) ∪ β ∪
      -- Y_ℓ)`.
      have hpick : ∀ idx : Fin (d + 1),
          ∃ z ∈ β ∪ treeVerts (a ℓ),
            height (v_of idx) ≤ height z + (k - 2) ∧
            height z ≤ height (v_of idx) + (k - 2) := by
        intro idx
        let m_i : Fin t := ⟨m_of idx, lt_trans (hm_ℓ idx) ℓ.isLt⟩
        have hmid_i := hwmid (m_of idx) (hm_s idx) (hm_ℓ idx)
        have hcl_i : v_of idx ∈ closure (((M m_i).erase (v_of idx)) ∪ β ∪ treeVerts (a ℓ)) := by
          by_contra hnotcl
          obtain ⟨q, hq1, hq2, hqdeg⟩ := exists_high_inDegree_of_not_mem_closure hpath
            (i := m_i) (j := ℓ) (hm_ℓ idx) hmid_i.2.2.1
            (hsb m_i (v_of idx) hmid_i.2.2.1 hmid_i.2.2.2.2) hnotcl
          have hq_in_Aℓ : q ∈ A ℓ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hq2, hqdeg⟩
          rw [← hA_eq] at hq_in_Aℓ
          have hq_le := (Finset.mem_filter.mp hq_in_Aℓ).2.2.1
          have hmin_le : m_of idx_min ≤ m_of idx := hidx_min idx (Finset.mem_univ idx)
          change q.val ≤ m_of idx_min at hq_le
          change m_of idx < q.val at hq1
          omega
        let X_i := ((M m_i).erase (v_of idx)) ∪ β ∪ treeVerts (a ℓ)
        have hv_not_Xi : v_of idx ∉ X_i →
            ∃ z ∈ β ∪ treeVerts (a ℓ),
              height (v_of idx) ≤ height z + (k - 2) ∧
              height z ≤ height (v_of idx) + (k - 2) := by
          intro hvnot
          obtain ⟨r_c, F_c, hFmin, hrnotF, hsub_c, hv_in, hFcard⟩ :=
            exists_circuit_of_mem_closure hcl_i hvnot
          have hnot_sub_M : ¬ insert r_c F_c ⊆ M m_i := by
            intro hsubM
            have hv_in_cl_er : v_of idx ∈ closure ((M m_i).erase (v_of idx)) := by
              -- Use `consistentOn_spike_of_not_mem_closure` contrapositively? Even simpler:
              -- `r_c` and `F_c` are linearly dependent on `M m_i`, contradicting
              -- `frontier_linearRel_eq_zero`!
              exfalso
              let c : TreeNode n → ZMod p := fun v =>
                if v = r_c then 1 else if v ∈ F_c then -1 else 0
              have hrel : ∑ v ∈ M m_i, c v • leafIndicator p v = 0 := by
                have hsupp : ∀ v ∈ M m_i, v ∉ insert r_c F_c → c v • leafIndicator p v = 0 := by
                  intro v _ hv
                  have h1 : v ≠ r_c := fun h => hv (h ▸ Finset.mem_insert_self r_c F_c)
                  have h2 : v ∉ F_c := fun h => hv (Finset.mem_insert_of_mem h)
                  simp [c, h1, h2]
                rw [← Finset.sum_subset hsubM hsupp, Finset.sum_insert hrnotF]
                have hcr : c r_c = 1 := by simp [c]
                have hcF : ∑ v ∈ F_c, c v • leafIndicator p v = - ∑ v ∈ F_c, leafIndicator p v := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun v hv => ?_
                  have hne : v ≠ r_c := fun h => hrnotF (h ▸ hv)
                  simp [c, hne, hv]
                rw [hcr, one_smul, hcF, leafIndicator_eq_sum_of_minimallyEncloses p hFmin,
                  add_neg_cancel]
              have hr0 := frontier_linearRel_eq_zero (isClosed_closure (treeVerts (a m_i))) hrel r_c
                (hsubM (Finset.mem_insert_self r_c F_c))
              simp [c] at hr0
            exact not_mem_closure_frontier_erase (p := p) (treeVerts (a m_i)) hmid_i.1 hv_in_cl_er
          rw [Finset.subset_iff] at hnot_sub_M
          push Not at hnot_sub_M
          obtain ⟨z, hz_in, hz_notM⟩ := hnot_sub_M
          have hz_ne : z ≠ v_of idx := fun h => hz_notM (h ▸ hmid_i.1)
          have hz_Xi : z ∈ X_i := (Finset.mem_insert.mp (hsub_c hz_in)).resolve_left hz_ne
          have hz_βY : z ∈ β ∪ treeVerts (a ℓ) := by
            rcases Finset.mem_union.mp hz_Xi with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · exact absurd (Finset.mem_erase.mp h1a).2 hz_notM
              · exact Finset.mem_union_left _ h1b
            · exact Finset.mem_union_right _ h2
          have hcl_mem : ∀ y ∈ insert r_c F_c, y ∈ closure F_c := fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hyF
            · exact mem_closure_of_minimallyEncloses hFmin
            · exact subset_closure F_c hyF
          have hlt1 := height_lt_add_card_of_minimallyEncloses hFmin
            (hcl_mem (v_of idx) hv_in) (hcl_mem z hz_in)
          have hlt2 := height_lt_add_card_of_minimallyEncloses hFmin
            (hcl_mem z hz_in) (hcl_mem (v_of idx) hv_in)
          have hXicard : X_i.card ≤ k - 1 := by
            have h1 : X_i.card ≤
              ((M m_i).erase (v_of idx)).card + β.card + (treeVerts (a ℓ)).card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
            have h2 : ((M m_i).erase (v_of idx)).card = (M m_i).card - 1 :=
              Finset.card_erase_of_mem hmid_i.1
            have h3 : (M m_i).card ≤ ce := hM_card m_i
            have h4 : (treeVerts (a ℓ)).card ≤ ce := card_treeVerts_le (a ℓ)
            have h5 : 1 ≤ (M m_i).card := Finset.card_pos.mpr ⟨v_of idx, hmid_i.1⟩
            omega
          change F_c.card ≤ X_i.card at hFcard
          exact ⟨z, hz_βY, by omega, by omega⟩
        by_cases hv_in_Xi : v_of idx ∈ X_i
        · have hv_βY : v_of idx ∈ β ∪ treeVerts (a ℓ) := by
            rcases Finset.mem_union.mp hv_in_Xi with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · exact absurd rfl (Finset.mem_erase.mp h1a).1
              · exact Finset.mem_union_left _ h1b
            · exact Finset.mem_union_right _ h2
          exact ⟨v_of idx, hv_βY, by omega, by omega⟩
        · exact hv_not_Xi hv_in_Xi
      let z_of (idx : Fin (d + 1)) : TreeNode n := (hpick idx).choose
      have hz_mem (idx : Fin (d + 1)) : z_of idx ∈ β ∪ treeVerts (a ℓ) := (hpick idx).choose_spec.1
      have hz_lo (idx : Fin (d + 1)) : height (v_of idx) ≤ height (z_of idx) + (k - 2) :=
        (hpick idx).choose_spec.2.1
      have hz_hi (idx : Fin (d + 1)) : height (z_of idx) ≤ height (v_of idx) + (k - 2) :=
        (hpick idx).choose_spec.2.2
      have hz_inj : Function.Injective z_of := by
        intro i₁ i₂ heq
        by_contra hne
        have hlt_ord : ∀ a b : Fin (d + 1), a.val < b.val → height (z_of a) < height (z_of b) := by
          intro a b hab
          have ha_hi := hz_hi a
          have hb_lo := hz_lo b
          have hva_hi := (hm_bounds a).2
          have hvb_lo := (hm_bounds b).1
          have hTa_Tb : T a.val + Δ ≤ T b.val := by
            dsimp only [T]
            have : Δ * a.val + Δ ≤ Δ * b.val := by
              calc Δ * a.val + Δ = Δ * (a.val + 1) := by ring
                _ ≤ Δ * b.val := Nat.mul_le_mul_left Δ hab
            omega
          dsimp only [Δ] at hTa_Tb
          dsimp only [v_of] at ha_hi hb_lo
          omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact absurd (congrArg height heq) (ne_of_lt (hlt_ord i₁ i₂ hlt))
        · exact absurd (congrArg height heq).symm (ne_of_lt (hlt_ord i₂ i₁ hgt))
      have hcard_le : d + 1 ≤ d := by
        calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).card := by simp
          _ = (Finset.univ.image z_of).card := (Finset.card_image_of_injective _ hz_inj).symm
          _ ≤ (β ∪ treeVerts (a ℓ)).card :=
              Finset.card_le_card (Finset.image_subset_iff.mpr fun idx _ => hz_mem idx)
      omega
  intro r hdrop
  by_cases hr0 : r = 0
  · subst hr0; exact Nat.zero_le _
  let last : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
  have hlt_n : nullHeight (β ∪ M last) (ρ last) < n := by
    have h1 := nullHeight_le_n (β ∪ M ⟨0, ht⟩) (ρ ⟨0, ht⟩)
    have hk3 : (8 : ℤ) ≤ (k : ℤ) ^ 3 := by
      have h2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
      have h4 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 3 * r := by nlinarith
    change nullHeight (β ∪ M ⟨0, ht⟩) (ρ ⟨0, ht⟩) -
        nullHeight (β ∪ M last) (ρ last) ≥ (k : ℤ) ^ 3 * r at hdrop
    omega
  obtain ⟨u, hu, hnz, hht⟩ := exists_mem_height_eq_nullHeight_add_one hlt_n
  have hdrop_u : (k : ℤ) ^ 3 * r ≤ nh₀ + 1 - height u := by
    change (k : ℤ) ^ 3 * r ≤ nh₀ - nullHeight (β ∪ M last) (ρ last) at hdrop
    omega
  have hres := hmain r last u hu hnz hdrop_u
  refine le_trans hres (Finset.card_le_card fun q hq => ?_)
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨hq.1, hq.2.2⟩

end Papers.arxiv_2107_05296
