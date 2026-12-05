module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2101_00748.Defs
public import Papers.arxiv_2101_00748.TreePruning

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2101_00748.DotProductPaths
import Papers.arxiv_2101_00748.SphereFourier

/-!
# Leaf-Deletion Tree-Map Bounds and Repaired Tree-Homomorphism Lemma

Leaf-deletion tree-map and collision bounds, the inductive tree-homomorphism approximation
engine (`abs_treeMapSet_ind_le`), the repaired tree-homomorphism lemma,
and the asymptotic `n_T^* ≤ 2 * |E| ^ (r + 1) / |F| ^ r` corollary (`main.tex:894-900`) from
`arXiv:2101.00748v1`. All public declarations live in `namespace Papers.arxiv_2101_00748`
without `[DecidableEq F]` or `[DecidableEq V]` binders.

## Main declarations

- **Leaf-deletion & collision bounds**: `treeMapSet`, `ncard_treeMapSet_le`,
  `distTreeMapCount_sub_distTreeEmbeddingCount_le`,
  `prodTreeMapCount_sub_prodTreeEmbeddingCount_le`,
  `abs_treeMapSet_two_sub_le`, `abs_treeMapSet_ind_le`.
- **Repaired tree-homomorphism lemma & `n_T^* ≤ 2 |E|^{r+1}/q^r`**:
  `abs_distTreeMapCount_pruned_sub_le`, `abs_prodTreeMapCount_pruned_sub_le`,
  `distTreeMapCount_pruned_le_two_mul`, `prodTreeMapCount_pruned_le_two_mul`.

## Source correspondence (`main.tex`, `arXiv:2101.00748v1`)

- Section 4 (, `main.tex:836-900`): `abs_distTreeMapCount_pruned_sub_le`,
  `abs_prodTreeMapCount_pruned_sub_le`, `distTreeMapCount_pruned_le_two_mul`,
  `prodTreeMapCount_pruned_le_two_mul`.

## Formalization Notes

In `main.tex:840`, the display of  omits the main-term factor
`|E| ^ (r + 1) / q ^ r` on the right-hand side (refuted in `Errata.lean`); the proof in
`main.tex:890` derives the scaled estimate in `abs_distTreeMapCount_pruned_sub_le` and
`abs_prodTreeMapCount_pruned_sub_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Leaf-deletion tree-map and collision bounds -/

section LeafDeletionEngine

private lemma natCard_compl_add_one {V : Type*} [Finite V] (u : V) :
    Nat.card ↑({u}ᶜ : Set V) + 1 = Nat.card V := by
  let _ := Fintype.ofFinite V; classical
  let e : Option ↑({u}ᶜ : Set V) ≃ V :=
    { toFun := fun o ↦ o.elim u Subtype.val
      invFun := fun v ↦ if h : v = u then none else some ⟨v, Set.mem_compl_singleton_iff.mpr h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some x => simp [Set.mem_compl_singleton_iff.mp x.2]
      right_inv := fun v ↦ by by_cases h : v = u <;> simp [h] }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr e,
    Fintype.card_option]

private lemma ncard_eq_toFinset_card {α : Type*} {s : Set α} (hs : s.Finite) :
    s.ncard = hs.toFinset.card := by
  simpa only [Set.ncard_coe_finset] using congrArg Set.ncard hs.coe_toFinset.symm

/-- Set of edge-preserving maps `σ : V → E` with respect to a binary relation `R` and graph
`T`. -/
def treeMapSet {V α : Type*} (T : SimpleGraph V) (E : Finset α)
    (R : α → α → Prop) : Set (V → α) :=
  {σ : V → α | (∀ v, σ v ∈ E) ∧ ∀ u v, T.Adj u v → R (σ u) (σ v)}

theorem treeMapSet_def {V α : Type*} (T : SimpleGraph V) (E : Finset α)
    (R : α → α → Prop) :
    treeMapSet T E R = {σ : V → α | (∀ v, σ v ∈ E) ∧ ∀ u v, T.Adj u v → R (σ u) (σ v)} := by
  rfl

/-- Finiteness of `treeMapSet T E R` for finite vertex types. -/
theorem treeMapSet_finite {V α : Type*} [Finite V] (T : SimpleGraph V) (E : Finset α)
    (R : α → α → Prop) : (treeMapSet T E R).Finite :=
  (finite_fun_mem_finset E).subset fun _ h ↦ h.1

private lemma ncard_sep_le_of_leaf_deg {V α : Type*} [Finite V] {T : SimpleGraph V}
    (E : Finset α) (R : α → α → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x ∈ E, ({y : α | y ∈ E ∧ R x y}.ncard : ℝ) ≤ B)
    {u w : V} (hwu : T.Adj w u) (Q : (V → α) → Prop) (Q' : (↑({u}ᶜ : Set V) → α) → Prop)
    (hQ : ∀ σ, σ ∈ treeMapSet T E R → Q σ → Q' (fun v ↦ σ v.1)) :
    ({σ ∈ treeMapSet T E R | Q σ}.ncard : ℝ) ≤
      ({σ' ∈ treeMapSet (T.induce ({u}ᶜ : Set V)) E R | Q' σ'}.ncard : ℝ) * B := by
  classical
  have hfin : ({σ ∈ treeMapSet T E R | Q σ}).Finite :=
    (treeMapSet_finite T E R).subset fun _ h ↦ h.1
  have hfin' : ({σ' ∈ treeMapSet (T.induce ({u}ᶜ : Set V)) E R | Q' σ'}).Finite :=
    (treeMapSet_finite (T.induce ({u}ᶜ : Set V)) E R).subset fun _ h ↦ h.1
  let S := hfin.toFinset; let S' := hfin'.toFinset
  let res : (V → α) → (↑({u}ᶜ : Set V) → α) := fun σ v ↦ σ v.1
  have hw_mem : w ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hwu.ne
  have hres : ∀ σ ∈ S, res σ ∈ S' := fun σ hσ ↦ by
    have hm := hfin.mem_toFinset.mp hσ
    exact hfin'.mem_toFinset.mpr
      ⟨⟨fun v ↦ hm.1.1 v.1, fun _ _ hab ↦ hm.1.2 _ _ hab⟩, hQ σ hm.1 hm.2⟩
  have hfib : ∀ σ' ∈ S', ((S.filter fun σ ↦ res σ = σ').card : ℝ) ≤ B := fun σ' _ ↦ by
    rcases (S.filter fun σ ↦ res σ = σ').eq_empty_or_nonempty with hemp | ⟨σ0, hσ0⟩
    · simp [hemp, hB]
    · rw [Finset.mem_filter] at hσ0
      have hwE : σ' ⟨w, hw_mem⟩ ∈ E := by
        rw [← hσ0.2]; exact (hfin.mem_toFinset.mp hσ0.1).1.1 w
      let target := E.filter fun y ↦ R (σ' ⟨w, hw_mem⟩) y
      have hinj : (S.filter fun σ ↦ res σ = σ').card ≤ target.card :=
        Finset.card_le_card_of_injOn (fun σ ↦ σ u)
          (fun σ hσ ↦ by
            rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
            have hm := (hfin.mem_toFinset.mp hσ.1).1
            exact ⟨hm.1 u, by rw [← congrFun hσ.2 ⟨w, hw_mem⟩]; exact hm.2 w u hwu⟩)
          (fun σ₁ h₁ σ₂ h₂ hEq ↦ by
            rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
            ext v; by_cases hv : v = u
            · exact hv ▸ hEq
            · exact congrFun (h₁.2.trans h₂.2.symm) ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩)
      exact (Nat.cast_le.mpr hinj).trans (by
        rw [← Set.ncard_coe_finset, show (target : Set α) =
          {y : α | y ∈ E ∧ R (σ' ⟨w, hw_mem⟩) y} by ext y; simp [target]]
        exact hdeg _ hwE)
  rw [ncard_eq_toFinset_card hfin, ncard_eq_toFinset_card hfin',
    show (S.card : ℝ) = ∑ σ' ∈ S', ((S.filter fun σ ↦ res σ = σ').card : ℝ) from by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hres]
  exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma ncard_pinned_treeMapSet_le {α : Type*} {R : α → α → Prop}
    (E : Finset α) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x ∈ E, ({y : α | y ∈ E ∧ R x y}.ncard : ℝ) ≤ B)
    (m : ℕ) {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hV : Nat.card V = m + 1) (root : V) (x : α) :
    ({σ ∈ treeMapSet T E R | σ root = x}.ncard : ℝ) ≤ B ^ m := by
  induction m generalizing V with
  | zero =>
    have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hle : {σ ∈ treeMapSet T E R | σ root = x}.ncard ≤ 1 :=
      (Set.ncard_le_one ((treeMapSet_finite T E R).subset (Set.sep_subset _ _))).mpr
        fun _ ⟨_, h₁⟩ _ ⟨_, h₂⟩ ↦ funext fun v ↦ by rw [Subsingleton.elim v root, h₁, h₂]
    exact (Nat.cast_le.mpr hle).trans_eq (by simp)
  | succ m ih =>
    obtain ⟨u, hu_ne, hu_deg⟩ := exists_leaf_ne_of_isTree (by omega) hT root
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hu_deg
    have hwu : T.Adj w u := ((T.mem_neighborSet u w).mp (by rw [hw]; rfl)).symm
    have hT' := hT.induce_compl_singleton_of_ncard_neighborSet_eq_one hu_deg
    have hV' : Nat.card ↑({u}ᶜ : Set V) = m + 1 := by have := natCard_compl_add_one u; omega
    have hr_mem : root ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hu_ne.symm
    exact (ncard_sep_le_of_leaf_deg E R hB hdeg hwu (fun σ ↦ σ root = x)
      (fun σ' ↦ σ' ⟨root, hr_mem⟩ = x) fun _ _ h ↦ h).trans
      ((mul_le_mul_of_nonneg_right (ih hT' hV' ⟨root, hr_mem⟩) hB).trans_eq (pow_succ B m).symm)

/-- Upper bound `|treeMapSet T E R| ≤ |E| * B ^ m` for any tree `T` on `m + 1` vertices when
every vertex in `E` has `R`-degree at most `B`. -/
theorem ncard_treeMapSet_le {α : Type*} {R : α → α → Prop}
    (E : Finset α) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x ∈ E, ({y : α | y ∈ E ∧ R x y}.ncard : ℝ) ≤ B)
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    (hV : Nat.card V = m + 1) : ((treeMapSet T E R).ncard : ℝ) ≤ (E.card : ℝ) * B ^ m := by
  classical
  let root : V := hT.connected.nonempty.some; have hfin := treeMapSet_finite T E R
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun σ : V → α ↦ σ root)
    (s := hfin.toFinset) (t := E) fun σ hσ ↦ (hfin.mem_toFinset.mp hσ).1 root
  rw [ncard_eq_toFinset_card hfin, hpart, Nat.cast_sum,
    show (∑ x ∈ E, ((hfin.toFinset.filter fun σ ↦ σ root = x).card : ℝ)) =
      ∑ x ∈ E, ({σ ∈ treeMapSet T E R | σ root = x}.ncard : ℝ) from
      Finset.sum_congr rfl fun x _ ↦ congrArg Nat.cast (by
        rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext σ; simp [hfin.mem_toFinset]))]
  exact (Finset.sum_le_sum fun x _ ↦
    ncard_pinned_treeMapSet_le E hB hdeg m hT hV root x).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma ncard_colliding_of_leaf_eq {V α : Type*} [Finite V] {T : SimpleGraph V}
    (E : Finset α) (R : α → α → Prop) {u a b : V} (hua : u ≠ a) (hub : u = b) :
    ({σ ∈ treeMapSet T E R | σ a = σ b}.ncard : ℝ) ≤
      ((treeMapSet (T.induce ({u}ᶜ : Set V)) E R).ncard : ℝ) := by
  classical
  have hfin : ({σ ∈ treeMapSet T E R | σ a = σ b}).Finite :=
    (treeMapSet_finite T E R).subset fun _ h ↦ h.1
  have hfin' := treeMapSet_finite (T.induce ({u}ᶜ : Set V)) E R
  rw [ncard_eq_toFinset_card hfin, ncard_eq_toFinset_card hfin']
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun σ v ↦ σ v.1) (fun σ hσ ↦ ?_)
    fun σ₁ h₁ σ₂ h₂ hEq ↦ ?_)
  · have hm := hfin.mem_toFinset.mp (Finset.mem_coe.mp hσ)
    exact Finset.mem_coe.mpr (hfin'.mem_toFinset.mpr
      ⟨fun v ↦ hm.1.1 v.1, fun _ _ hxy ↦ hm.1.2 _ _ hxy⟩)
  · have hs₁ := hfin.mem_toFinset.mp (Finset.mem_coe.mp h₁)
    have hs₂ := hfin.mem_toFinset.mp (Finset.mem_coe.mp h₂)
    ext v; by_cases hv : v = u
    · rw [hv, hub, ← hs₁.2, ← hs₂.2]
      exact congrFun hEq ⟨a, Set.mem_compl_singleton_iff.mpr hua.symm⟩
    · exact congrFun hEq ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩

private lemma ncard_colliding_treeMapSet_le {α : Type*} {R : α → α → Prop}
    (E : Finset α) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x ∈ E, ({y : α | y ∈ E ∧ R x y}.ncard : ℝ) ≤ B)
    (n : ℕ) {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hV : Nat.card V = n + 2) (a b : V) (hab : a ≠ b) :
    ({σ ∈ treeMapSet T E R | σ a = σ b}.ncard : ℝ) ≤ (E.card : ℝ) * B ^ n := by
  induction n generalizing V with
  | zero =>
    obtain ⟨u, hu_a, hu_deg⟩ := exists_leaf_ne_of_isTree (by omega) hT a
    have hT' := hT.induce_compl_singleton_of_ncard_neighborSet_eq_one hu_deg
    have hV' : Nat.card ↑({u}ᶜ : Set V) = 1 := by have := natCard_compl_add_one u; omega
    have hu_b : u = b := by
      by_contra hne
      have : Subsingleton ↑({u}ᶜ : Set V) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact hab (congrArg Subtype.val (Subsingleton.elim
        (⟨a, Set.mem_compl_singleton_iff.mpr hu_a.symm⟩ : ↑({u}ᶜ : Set V))
        ⟨b, Set.mem_compl_singleton_iff.mpr (Ne.symm hne)⟩))
    exact (ncard_colliding_of_leaf_eq E R hu_a hu_b).trans (ncard_treeMapSet_le E hB hdeg hT' hV')
  | succ k ih =>
    obtain ⟨u, hu_a, hu_deg⟩ := exists_leaf_ne_of_isTree (by omega) hT a
    have hT' := hT.induce_compl_singleton_of_ncard_neighborSet_eq_one hu_deg
    have hV' : Nat.card ↑({u}ᶜ : Set V) = k + 2 := by have := natCard_compl_add_one u; omega
    by_cases hu_b : u = b
    · exact (ncard_colliding_of_leaf_eq E R hu_a hu_b).trans (ncard_treeMapSet_le E hB hdeg hT' hV')
    · obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hu_deg
      have hwu : T.Adj w u := ((T.mem_neighborSet u w).mp (by rw [hw]; rfl)).symm
      have ha' : a ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hu_a.symm
      have hb' : b ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr (Ne.symm hu_b)
      exact (ncard_sep_le_of_leaf_deg E R hB hdeg hwu (fun σ ↦ σ a = σ b)
        (fun σ' ↦ σ' ⟨a, ha'⟩ = σ' ⟨b, hb'⟩) fun _ _ h ↦ h).trans
        ((mul_le_mul_of_nonneg_right
          (ih hT' hV' ⟨a, ha'⟩ ⟨b, hb'⟩ fun h ↦ hab (congrArg Subtype.val h)) hB).trans_eq
          (by rw [mul_assoc, ← pow_succ]))

private lemma ncard_noninj_treeMapSet_le {α : Type*} {R : α → α → Prop}
    (E : Finset α) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x ∈ E, ({y : α | y ∈ E ∧ R x y}.ncard : ℝ) ≤ B)
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r)
    (hV : Nat.card V = r + 1) :
    ((treeMapSet T E R).ncard : ℝ) -
        ({σ ∈ treeMapSet T E R | Function.Injective σ}.ncard : ℝ) ≤
      ((r + 1).choose 2 : ℝ) * (E.card : ℝ) * B ^ (r - 1) := by
  let _ := Fintype.ofFinite V; classical
  have hfin := treeMapSet_finite T E R
  have hfin_inj : ({σ ∈ treeMapSet T E R | Function.Injective σ}).Finite :=
    hfin.subset fun _ h ↦ h.1
  let S := hfin.toFinset; let S_noninj := S.filter fun σ ↦ ¬Function.Injective σ
  have hsplit : S.card = hfin_inj.toFinset.card + S_noninj.card := by
    rw [show hfin_inj.toFinset = S.filter Function.Injective by
      ext σ; simp [S, hfin.mem_toFinset, hfin_inj.mem_toFinset]]
    exact (Finset.card_filter_add_card_filter_not Function.Injective).symm
  have hlhs : ((treeMapSet T E R).ncard : ℝ) -
      ({σ ∈ treeMapSet T E R | Function.Injective σ}.ncard : ℝ) = (S_noninj.card : ℝ) := by
    rw [ncard_eq_toFinset_card hfin, ncard_eq_toFinset_card hfin_inj]
    have : (S.card : ℝ) = (hfin_inj.toFinset.card : ℝ) + (S_noninj.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  let pairs := (⊤ : SimpleGraph V).edgeFinset; let p : Sym2 V → V × V := Quot.out
  have hp : ∀ e : Sym2 V, s((p e).1, (p e).2) = e := fun e ↦ Quot.out_eq e
  have hsub : S_noninj ⊆ pairs.biUnion fun e ↦ S.filter fun σ ↦ σ (p e).1 = σ (p e).2 := by
    intro σ hσ; rw [Finset.mem_filter] at hσ
    obtain ⟨a, b, hσab, hab⟩ : ∃ a b, σ a = σ b ∧ a ≠ b := by
      by_contra h; push Not at h; exact hσ.2 fun x y hxy ↦ h x y hxy
    refine Finset.mem_biUnion.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab,
      Finset.mem_filter.mpr ⟨hσ.1, ?_⟩⟩
    rcases Sym2.eq_iff.mp (hp s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2, hσab];
      rw [h1, h2, ← hσab]]
  have hV' : Nat.card V = (r - 1) + 2 := by omega
  have hcard_pairs : pairs.card = (r + 1).choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, ← Nat.card_eq_fintype_card, hV]
  rw [hlhs]
  calc (S_noninj.card : ℝ) ≤
        ((pairs.biUnion fun e ↦ S.filter fun σ ↦ σ (p e).1 = σ (p e).2).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ e ∈ pairs, ((S.filter fun σ ↦ σ (p e).1 = σ (p e).2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ pairs, (E.card : ℝ) * B ^ (r - 1) := Finset.sum_le_sum fun e he ↦ by
      have hne : (p e).1 ≠ (p e).2 := by
        have he_edge := SimpleGraph.mem_edgeFinset.mp he
        rwa [← hp e, SimpleGraph.mem_edgeSet] at he_edge
      have hfib : (S.filter fun σ ↦ σ (p e).1 = σ (p e).2).card =
          {σ ∈ treeMapSet T E R | σ (p e).1 = σ (p e).2}.ncard := by
        rw [← Set.ncard_coe_finset]
        exact congrArg Set.ncard (by ext σ; simp [S, hfin.mem_toFinset])
      rw [hfib]; exact ncard_colliding_treeMapSet_le E hB hdeg (r - 1) hT hV' _ _ hne
    _ = ((r + 1).choose 2 : ℝ) * (E.card : ℝ) * B ^ (r - 1) := by
      rw [Finset.sum_const, hcard_pairs, nsmul_eq_mul, mul_assoc]

private lemma treeMapCount_sub_emb_le_of_deg {V α : Type*} [Finite V] {T : SimpleGraph V}
    {r : ℕ} (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {E E' : Finset α}
    (hE' : E' ⊆ E) (R : α → α → Prop) {q lam : ℝ} (hlam : 0 ≤ lam) (hq : 0 ≤ q)
    (hdeg : ∀ x ∈ E', ({y : α | y ∈ E' ∧ R x y}.ncard : ℝ) ≤ lam * ((E.card : ℝ) / q)) :
    ((treeMapSet T E' R).ncard : ℝ) -
        ({σ ∈ treeMapSet T E' R | Function.Injective σ}.ncard : ℝ) ≤
      ((r + 1).choose 2 : ℝ) * lam ^ (r - 1) * ((E.card : ℝ) ^ r / q ^ (r - 1)) := by
  let B : ℝ := lam * ((E.card : ℝ) / q)
  have hB : 0 ≤ B := mul_nonneg hlam (div_nonneg (Nat.cast_nonneg _) hq)
  have hcard : (E'.card : ℝ) ≤ (E.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hE')
  have hpow : (E.card : ℝ) * (E.card : ℝ) ^ (r - 1) = (E.card : ℝ) ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  calc _ ≤ ((r + 1).choose 2 : ℝ) * (E'.card : ℝ) * B ^ (r - 1) :=
        ncard_noninj_treeMapSet_le E' hB hdeg hT hr hV
    _ ≤ ((r + 1).choose 2 : ℝ) * (E.card : ℝ) * B ^ (r - 1) := by gcongr
    _ = ((r + 1).choose 2 : ℝ) * lam ^ (r - 1) * ((E.card : ℝ) ^ r / q ^ (r - 1)) := by
        dsimp only [B]; rw [mul_pow, div_pow, ← hpow]; ring

/-- Collision bound on `prunedDistSet`: the number of non-injective distance-tree maps is at
most `((r + 1).choose 2) * lam ^ (r - 1) * (|E| ^ r / |F| ^ (r - 1))`. -/
theorem distTreeMapCount_sub_distTreeEmbeddingCount_le {V : Type*} [Finite V]
    {T : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree)
    {d : ℕ} {F : Type*} [Ring F] [Fintype F] (t : F) (E : Finset (Fin d → F))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (distTreeMapCount T (prunedDistSet E t lam) t : ℝ) -
        (distTreeEmbeddingCount T (prunedDistSet E t lam) t : ℝ) ≤
      ((r + 1).choose 2 : ℝ) * lam ^ (r - 1) *
        ((E.card : ℝ) ^ r / (Fintype.card F : ℝ) ^ (r - 1)) := by
  classical
  have hemb : distTreeEmbeddingCount T (prunedDistSet E t lam) t =
      {σ ∈ treeMapSet T (prunedDistSet E t lam) (fun x y ↦ sqDist x y = t) |
        Function.Injective σ}.ncard := by
    rw [distTreeEmbeddingCount_def]; congr 1; ext σ; simp [treeMapSet, and_assoc]
  rw [distTreeMapCount_def, hemb]
  exact treeMapCount_sub_emb_le_of_deg hr hV hT (prunedDistSet_subset E t lam)
    (fun x y ↦ sqDist x y = t) hlam (Nat.cast_nonneg _)
    (ncard_prunedDistSet_neighbor_le E t lam)

/-- Collision bound on `prunedProdSet`: the number of non-injective dot-product tree maps is at
most `((r + 1).choose 2) * lam ^ (r - 1) * (|E| ^ r / |F| ^ (r - 1))`. -/
theorem prodTreeMapCount_sub_prodTreeEmbeddingCount_le {V : Type*} [Finite V]
    {T : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree)
    {d : ℕ} {F : Type*} [Semiring F] [Fintype F] (t : F) (E : Finset (Fin d → F))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (prodTreeMapCount T (prunedProdSet E t lam) t : ℝ) -
        (prodTreeEmbeddingCount T (prunedProdSet E t lam) t : ℝ) ≤
      ((r + 1).choose 2 : ℝ) * lam ^ (r - 1) *
        ((E.card : ℝ) ^ r / (Fintype.card F : ℝ) ^ (r - 1)) := by
  classical
  have hemb : prodTreeEmbeddingCount T (prunedProdSet E t lam) t =
      {σ ∈ treeMapSet T (prunedProdSet E t lam) (fun x y ↦ x ⬝ᵥ y = t) |
        Function.Injective σ}.ncard := by
    rw [prodTreeEmbeddingCount_def]; congr 1; ext σ; simp [treeMapSet, and_assoc]
  rw [prodTreeMapCount_def, hemb]
  exact treeMapCount_sub_emb_le_of_deg hr hV hT (prunedProdSet_subset E t lam)
    (fun x y ↦ x ⬝ᵥ y = t) hlam (Nat.cast_nonneg _)
    (ncard_prunedProdSet_neighbor_le E t lam)

end LeafDeletionEngine

/-! ### 2. Inductive tree-map approximation engine and  -/

section TreeLemma

private lemma treeMapSet_leaf_decomp {α : Type*} [Fintype α] {R : α → α → Prop}
    (hR_symm : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    (E' : Finset α) {V : Type*} [Finite V] (hV2 : 2 ≤ Nat.card V)
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (v w : V) (hwv : w ∈ ({v}ᶜ : Set V)) (f : α → ℝ),
      (T.induce ({v}ᶜ : Set V)).IsTree ∧ Nat.card ↑({v}ᶜ : Set V) + 1 = Nat.card V ∧
      (∀ x, 0 ≤ f x) ∧
      (∀ x ∈ E', f x = ({σ' ∈ treeMapSet (T.induce ({v}ᶜ : Set V)) E' R |
        σ' ⟨w, hwv⟩ = x}.ncard : ℝ)) ∧
      (∀ x ∉ E', f x = 0) ∧ l1Norm f = ((treeMapSet (T.induce ({v}ᶜ : Set V)) E' R).ncard : ℝ) ∧
      ((treeMapSet T E' R).ncard : ℝ) = ∑ x : α, ∑ y : α, f x * setIndicator E' y * K x y := by
  classical
  obtain ⟨v, hv_deg⟩ := exists_leaf_of_isTree hV2 hT
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hv_deg
  have hvw : T.Adj v w := (T.mem_neighborSet v w).mp (by rw [hw]; rfl)
  have hwv : w ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hvw.ne.symm
  let T' := T.induce ({v}ᶜ : Set V)
  let f : α → ℝ := fun x ↦
    if x ∈ E' then ({σ' ∈ treeMapSet T' E' R | σ' ⟨w, hwv⟩ = x}.ncard : ℝ) else 0
  have hfin := treeMapSet_finite T E' R; have hfin' := treeMapSet_finite T' E' R
  let S := hfin.toFinset; let S' := hfin'.toFinset
  have hS'_fib : ∀ x, (S'.filter fun σ' ↦ σ' ⟨w, hwv⟩ = x).card =
      {σ' ∈ treeMapSet T' E' R | σ' ⟨w, hwv⟩ = x}.ncard := fun x ↦ by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext σ'; simp [S', hfin'.mem_toFinset])
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by by_cases hx : x ∈ E' <;> simp [f, hx]
  have hf_l1 : l1Norm f = ((treeMapSet T' E' R).ncard : ℝ) := by
    rw [l1Norm_of_nonneg hf_nn, ← Finset.sum_subset (Finset.subset_univ E') fun x _ hx ↦ by
      simp [f, hx]]
    rw [show (∑ x ∈ E', f x) = ∑ x ∈ E', ((S'.filter fun σ' ↦ σ' ⟨w, hwv⟩ = x).card : ℝ) from
      Finset.sum_congr rfl fun x hx ↦ by simp [f, hx, hS'_fib], ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise (f := fun σ' ↦ σ' ⟨w, hwv⟩) (s := S') (t := E')
        fun σ' hσ' ↦ (hfin'.mem_toFinset.mp hσ').1 ⟨w, hwv⟩,
      ← ncard_eq_toFinset_card hfin']
  have hsum_eq :
      ((treeMapSet T E' R).ncard : ℝ) = ∑ x ∈ E', ∑ y ∈ E', if R x y then f x else 0 := by
    rw [ncard_eq_toFinset_card hfin,
      Finset.card_eq_sum_card_fiberwise (f := fun σ : V → α ↦ (σ w, σ v))
        (s := S) (t := E' ×ˢ E') fun σ hσ ↦ Finset.mem_product.mpr
          ⟨(hfin.mem_toFinset.mp hσ).1 w, (hfin.mem_toFinset.mp hσ).1 v⟩,
      Finset.sum_product, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    by_cases hR : R x y
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hR).elim]
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ← hS'_fib x]
      refine congrArg Nat.cast (Finset.card_bij (fun σ _ u ↦ σ u.1)
        (fun σ hσ ↦ by
          rw [Finset.mem_filter] at hσ ⊢; have hm := hfin.mem_toFinset.mp hσ.1
          exact ⟨hfin'.mem_toFinset.mpr ⟨fun u ↦ hm.1 u.1, fun _ _ hab ↦ hm.2 _ _ hab⟩,
            congrArg Prod.fst hσ.2⟩)
        (fun σ₁ h₁ σ₂ h₂ hEq ↦ by
          rw [Finset.mem_filter] at h₁ h₂; ext u; by_cases hu : u = v
          · exact hu ▸ (Prod.ext_iff.mp h₁.2).2.trans (Prod.ext_iff.mp h₂.2).2.symm
          · exact congrFun hEq ⟨u, Set.mem_compl_singleton_iff.mpr hu⟩)
        (fun σ' hσ' ↦ by
          rw [Finset.mem_filter] at hσ'; have hm' := hfin'.mem_toFinset.mp hσ'.1
          let g : V → α := fun u ↦ if hu : u = v then y else
            σ' ⟨u, Set.mem_compl_singleton_iff.mpr hu⟩
          refine ⟨g, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨fun u ↦ ?_, ?_⟩, ?_⟩, ?_⟩
          · by_cases hu : u = v <;> [simp [g, hu, hy];
              simp [g, hu, hm'.1 ⟨u, Set.mem_compl_singleton_iff.mpr hu⟩]]
          · intro a b hab; by_cases ha : a = v
            · have hb : b = w := by
                have hm := (T.mem_neighborSet v b).mpr (ha ▸ hab); rwa [hw] at hm
              simpa [g, ha, hb, hwv, hσ'.2, hvw.ne.symm] using hR_symm x y hR
            · by_cases hb : b = v
              · have ha' : a = w := by
                  have hm := (T.mem_neighborSet v a).mpr (hb ▸ hab.symm); rwa [hw] at hm
                simpa [g, ha', hb, hwv, hσ'.2, hvw.ne.symm] using hR
              · simpa [g, ha, hb] using hm'.2 ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩
                  ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩ hab
          · exact Prod.ext (by simp [g, Set.mem_compl_singleton_iff.mp hwv, hσ'.2]) (by simp [g])
          · ext u; simp [g, Set.mem_compl_singleton_iff.mp u.2]))
    · rw [ite_eq_right_iff.mpr fun h ↦ (hR h).elim]
      have hemp : (S.filter fun σ ↦ (σ w, σ v) = (x, y)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun σ hσ hp ↦ by
          have hrel := (hfin.mem_toFinset.mp hσ).2 w v hvw.symm
          have hp' := Prod.ext_iff.mp hp; dsimp only at hp'
          rw [hp'.1, hp'.2] at hrel; exact hR hrel
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hrhs_eq : (∑ x : α, ∑ y : α, f x * setIndicator E' y * K x y) =
      ∑ x ∈ E', ∑ y ∈ E', if R x y then f x else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ E') fun x _ hx ↦
      Finset.sum_eq_zero fun y _ ↦ by simp [f, hx]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ E')
      fun y _ hy ↦ by simp [setIndicator_of_notMem hy]]
    exact Finset.sum_congr rfl fun y hy ↦ by
      by_cases hR : R x y <;> simp [hy, hR, setIndicator_of_mem, hK1, hK0]
  exact ⟨v, w, hwv, f, hT.induce_compl_singleton_of_ncard_neighborSet_eq_one hv_deg,
    natCard_compl_add_one v, hf_nn, fun x hx ↦ by simp [f, hx, T'],
    fun x hx ↦ by simp [f, hx], hf_l1, hsum_eq.trans hrhs_eq.symm⟩

private lemma treeMapSet_two_ncard_eq_sum {α : Type*} [Fintype α] {R : α → α → Prop}
    (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    (E' : Finset α) {V : Type*} [Finite V] (hV : Nat.card V = 2) {T : SimpleGraph V}
    (hT : T.IsTree) :
    ((treeMapSet T E' R).ncard : ℝ) =
      ∑ x : α, ∑ y : α, setIndicator E' x * setIndicator E' y * K x y := by
  classical
  obtain ⟨v, w, hwv, f, _, hV', _, hf_in, hf_out, _, hmain⟩ :=
    treeMapSet_leaf_decomp hR K hK1 hK0 E' (by omega) hT
  have : Subsingleton ↑({v}ᶜ : Set V) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hf_eq : f = setIndicator E' := by
    ext x; by_cases hx : x ∈ E'
    · rw [hf_in x hx, setIndicator_of_mem hx]
      have hsing : {σ' ∈ treeMapSet (T.induce ({v}ᶜ : Set V)) E' R | σ' ⟨w, hwv⟩ = x} =
          {fun _ ↦ x} := by
        ext σ'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ funext fun u ↦ by rw [Subsingleton.elim u ⟨w, hwv⟩, h.2],
          by rintro rfl; exact ⟨⟨fun _ ↦ hx,
            fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩, rfl⟩⟩
      rw [hsing, Set.ncard_singleton, Nat.cast_one]
    · rw [hf_out x hx, setIndicator_of_notMem hx]
  rw [hf_eq] at hmain; exact hmain

/-- Base `r = 1` tree-homomorphism error bound for general symmetric `{0, 1}` kernels `K`
satisfying a bilinear Sobolev/Fourier estimate. -/
theorem abs_treeMapSet_two_sub_le {α : Type*} [Fintype α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    {d : ℕ} {q c errDiff : ℝ} (hq : 0 < q) (hc2 : c ≤ 2)
    {E E' : Finset α} (hE'E : E' ⊆ E) (hE_pos : 0 < (E.card : ℝ))
    (hdiff : |(E'.card : ℝ) ^ 2 / q - (E.card : ℝ) ^ 2 / q| ≤ errDiff)
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) - q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (hV : Nat.card V = 2) :
    |((treeMapSet T E' R).ncard : ℝ) - (E.card : ℝ) ^ 2 / q| ≤
      2 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) + errDiff := by
  set M : ℝ := (E.card : ℝ); set M' : ℝ := (E'.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hM'_le : M' ≤ M := Nat.cast_le.mpr (Finset.card_le_card hE'E)
  have hbi := hbilin (setIndicator E') (setIndicator E')
    (setIndicator_nonneg E') (setIndicator_nonneg E')
  rw [← treeMapSet_two_ncard_eq_sum hR K hK1 hK0 E' hV hT, l1Norm_setIndicator,
    l2Norm_setIndicator, mul_assoc (c * _), Real.mul_self_sqrt (Nat.cast_nonneg _)] at hbi
  have h1 : |((treeMapSet T E' R).ncard : ℝ) - M' ^ 2 / q| ≤ 2 * (M ^ 2 / q) * (Q / M) :=
    (hbi.trans_eq' (congrArg abs (by ring))).trans <|
      (show c * q ^ (((d : ℝ) - 1) / 2) * M' ≤ 2 * q ^ (((d : ℝ) - 1) / 2) * M by gcongr).trans_eq
        (by
          dsimp only [Q]
          rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add hq,
            Real.rpow_one]
          field_simp [hE_pos.ne', hq.ne'])
  exact (abs_sub_le _ (M' ^ 2 / q) _).trans (add_le_add h1 hdiff)

/-- Inductive leaf-deletion tree-homomorphism error engine for general symmetric `{0, 1}` kernels
`K` and degree-bounded subsets `E' ⊆ E`. -/
theorem abs_treeMapSet_ind_le {α : Type*} [Fintype α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    {d : ℕ} {q c lam errDiff : ℝ} (hq : 0 < q) (hc2 : c ≤ 2) (hlam : 0 ≤ lam)
    {E E' : Finset α} (hE'E : E' ⊆ E) (hM_pos : 0 < (E.card : ℝ))
    (hdiff2 : |(E'.card : ℝ) ^ 2 / q - (E.card : ℝ) ^ 2 / q| ≤ errDiff)
    (hdeg : ∀ x ∈ E', ({y : α | y ∈ E' ∧ R x y}.ncard : ℝ) ≤ lam * ((E.card : ℝ) / q))
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) - q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    (err : ℕ → ℝ) (P : ℕ → Prop) (hP_mono : ∀ m, P (m + 2) → P (m + 1))
    (hbase_err :
      2 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) + errDiff ≤ err 1)
    (hstep : ∀ m, P (m + 2) →
      err (m + 1) ≤ (E.card : ℝ) ^ (m + 2) / q ^ (m + 1) ∧
      4 * ((E.card : ℝ) ^ (m + 3) / q ^ (m + 2)) *
          (lam ^ (((m + 1 : ℕ) : ℝ) / 2) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) +
        2 * ((E.card : ℝ) ^ (m + 2) / q ^ (m + 2)) * ((E.card : ℝ) - (E'.card : ℝ)) +
        ((E.card : ℝ) / q) * err (m + 1) ≤ err (m + 2))
    {r : ℕ} (hr : 1 ≤ r) : P r → ∀ {V : Type*} [Finite V] {T : SimpleGraph V},
    T.IsTree → Nat.card V = r + 1 →
    |((treeMapSet T E' R).ncard : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤ err r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr; induction m with
  | zero =>
    intro _ V _ T hT hV
    simpa only [Nat.zero_add, one_add_one_eq_two, pow_one] using
      (abs_treeMapSet_two_sub_le hR K hK1 hK0 hq hc2 hE'E hM_pos hdiff2 hbilin
        hT hV).trans hbase_err
  | succ m ih =>
    intro hP V _ T hT hV
    set M : ℝ := (E.card : ℝ); set M' : ℝ := (E'.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
    have hE'M : M' ≤ M := Nat.cast_le.mpr (Finset.card_le_card hE'E)
    obtain ⟨v, w, hwv, f, hT', hV', hf_nn, hf_in, hf_out, hf_l1, hmain⟩ :=
      treeMapSet_leaf_decomp hR K hK1 hK0 E' (by omega) hT
    have hV'2 : Nat.card ↑({v}ᶜ : Set V) = m + 1 + 1 := by omega
    have hih := ih (hP_mono m hP) hT' hV'2
    rw [← hf_l1] at hih
    obtain ⟨_, hcombine⟩ := hstep m hP
    have hl1_le : l1Norm f ≤ 2 * (M ^ (m + 2) / q ^ (m + 1)) := by
      have hhi := (abs_le.mp hih).2; linarith
    let B : ℝ := lam * (M / q); have hB : 0 ≤ B := mul_nonneg hlam (div_nonneg hM_pos.le hq.le)
    have hl2_sq : l2Norm f ^ 2 ≤ B ^ (m + 1) * l1Norm f := by
      rw [sq_l2Norm, l1Norm_of_nonneg hf_nn, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [sq, mul_comm (B ^ (m + 1))]
      refine mul_le_mul_of_nonneg_left ?_ (hf_nn x)
      by_cases hx : x ∈ E'
      · rw [hf_in x hx]; exact ncard_pinned_treeMapSet_le E' hB hdeg (m + 1) hT' hV'2 ⟨w, hwv⟩ x
      · rw [hf_out x hx]; exact pow_nonneg hB (m + 1)
    have hprod_le : l2Norm f * l2Norm (setIndicator E') ≤
        2 * lam ^ (((m + 1 : ℕ) : ℝ) / 2) * (M ^ (m + 2) / q ^ (m + 1)) := by
      have hprod_sq : (l2Norm f * l2Norm (setIndicator E')) ^ 2 ≤
          4 * lam ^ (m + 1) * (M ^ (m + 2) / q ^ (m + 1)) ^ 2 := by
        rw [mul_pow, l2Norm_setIndicator, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc l2Norm f ^ 2 * M' ≤ (B ^ (m + 1) * (2 * (M ^ (m + 2) / q ^ (m + 1)))) * M :=
              mul_le_mul (hl2_sq.trans (mul_le_mul_of_nonneg_left hl1_le (pow_nonneg hB (m + 1))))
                hE'M (Nat.cast_nonneg _) (by positivity)
          _ = 2 * lam ^ (m + 1) * (M ^ (m + 2) / q ^ (m + 1)) ^ 2 := by
              dsimp only [B]; rw [mul_pow, div_pow]; ring
          _ ≤ 4 * lam ^ (m + 1) * (M ^ (m + 2) / q ^ (m + 1)) ^ 2 := by gcongr; norm_num
      refine le_of_sq_le_sq (hprod_sq.trans_eq ?_) (by positivity)
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (lam ^ _) 2, ← Real.rpow_mul hlam,
        show (((m + 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]; norm_num
    have hrem : |(∑ x : α, ∑ y : α, f x * setIndicator E' y * K x y) - q⁻¹ * l1Norm f * M'| ≤
        4 * (M ^ (m + 3) / q ^ (m + 2)) * (lam ^ (((m + 1 : ℕ) : ℝ) / 2) * (Q / M)) := by
      have hbi := hbilin f (setIndicator E') hf_nn (setIndicator_nonneg E')
      rw [l1Norm_setIndicator] at hbi
      refine hbi.trans ?_
      have hprod_nn : 0 ≤ l2Norm f * l2Norm (setIndicator E') :=
        mul_nonneg (l2Norm_nonneg f) (l2Norm_nonneg (setIndicator E'))
      calc c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm (setIndicator E') ≤
            2 * q ^ (((d : ℝ) - 1) / 2) * (l2Norm f * l2Norm (setIndicator E')) := by
              rw [mul_assoc (c * _)]
              exact mul_le_mul_of_nonneg_right (by gcongr) hprod_nn
        _ ≤ 2 * q ^ (((d : ℝ) - 1) / 2) *
              (2 * lam ^ (((m + 1 : ℕ) : ℝ) / 2) * (M ^ (m + 2) / q ^ (m + 1))) := by gcongr
        _ = 4 * (M ^ (m + 3) / q ^ (m + 2)) * (lam ^ (((m + 1 : ℕ) : ℝ) / 2) * (Q / M)) := by
            dsimp only [Q]
            rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add hq,
              Real.rpow_one, pow_succ M (m + 2), pow_succ q (m + 1)]
            field_simp [hM_pos.ne', hq.ne']; ring
    have hspl : q⁻¹ * l1Norm f * M' - M ^ (m + 3) / q ^ (m + 2) =
        -(q⁻¹ * l1Norm f * (M - M')) + (M / q) * (l1Norm f - M ^ (m + 2) / q ^ (m + 1)) := by
      rw [pow_succ M (m + 2), pow_succ q (m + 1)]; field_simp [hq.ne']; ring
    have h1 : |-(q⁻¹ * l1Norm f * (M - M'))| ≤ 2 * (M ^ (m + 2) / q ^ (m + 2)) * (M - M') := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hq.le)
        (l1Norm_nonneg f)) (sub_nonneg.mpr hE'M))]
      calc q⁻¹ * l1Norm f * (M - M') ≤ q⁻¹ * (2 * (M ^ (m + 2) / q ^ (m + 1))) * (M - M') := by
            gcongr
        _ = 2 * (M ^ (m + 2) / q ^ (m + 2)) * (M - M') := by
            rw [pow_succ q (m + 1)]; field_simp [hq.ne']
    have h2 : |(M / q) * (l1Norm f - M ^ (m + 2) / q ^ (m + 1))| ≤ (M / q) * err (m + 1) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hM_pos.le hq.le)]
      exact mul_le_mul_of_nonneg_left hih (by positivity)
    rw [hmain]
    refine ((abs_sub_le _ (q⁻¹ * l1Norm f * M') _).trans (add_le_add hrem ?_)).trans
      ((add_assoc _ _ _).symm.trans_le hcombine)
    rw [hspl]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_treeMapSet_pruned_sub_le {α : Type*} [Fintype α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    {d : ℕ} {q c lam : ℝ} (hq : 0 < q) (hc2 : c ≤ 2) (hlam : 1 ≤ lam)
    {E E' : Finset α} (hE'E : E' ⊆ E) (hE_pos : 0 < (E.card : ℝ))
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤ 2 * (E.card : ℝ) / lam)
    (hdeg : ∀ x ∈ E', ({y : α | y ∈ E' ∧ R x y}.ncard : ℝ) ≤ lam * ((E.card : ℝ) / q))
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) - q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    {r : ℕ} (hr : 1 ≤ r)
    (hcond : 4 * ((r : ℝ) - 1) *
      (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) ≤ 1)
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (hV : Nat.card V = r + 1) :
    |((treeMapSet T E' R).ncard : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
      4 * (r : ℝ) * ((E.card : ℝ) ^ (r + 1) / q ^ r) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) := by
  set M : ℝ := (E.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hE'M : (E'.card : ℝ) ≤ M := Nat.cast_le.mpr (Finset.card_le_card hE'E)
  have hdiff2 : |(E'.card : ℝ) ^ 2 / q - M ^ 2 / q| ≤ 4 * (M ^ 2 / q) * lam⁻¹ := by
    rw [show (E'.card : ℝ) ^ 2 / q - M ^ 2 / q = -((M + (E'.card : ℝ)) * (M - E'.card) / q)
        by ring, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hE'M)) hq.le)]
    calc (M + (E'.card : ℝ)) * (M - E'.card) / q ≤ (2 * M) * (2 * M / lam) / q := by
          gcongr; linarith
      _ = 4 * (M ^ 2 / q) * lam⁻¹ := by ring
  let err : ℕ → ℝ := fun k ↦ 4 * (k : ℝ) * (M ^ (k + 1) / q ^ k) *
    (lam⁻¹ + lam ^ (((k : ℝ) - 1) / 2) * (Q / M))
  let P : ℕ → Prop := fun k ↦
    4 * ((k : ℝ) - 1) * (lam⁻¹ + lam ^ (((k : ℝ) - 2) / 2) * (Q / M)) ≤ 1
  refine abs_treeMapSet_ind_le hR K hK1 hK0 hq hc2 (by linarith) hE'E hE_pos hdiff2 hdeg hbilin
    err P (fun m hm ↦ ?_) ?_ (fun m hm ↦ ?_) hr hcond hT hV
  · rcases eq_or_ne m 0 with rfl | _
    · dsimp only [P]; norm_num
    · have hlam_le := Real.rpow_le_rpow_of_exponent_le hlam
        (by push_cast; linarith : (((m + 1 : ℕ) : ℝ) - 2) / 2 ≤ (((m + 2 : ℕ) : ℝ) - 2) / 2)
      have hm_le : 4 * (((m + 1 : ℕ) : ℝ) - 1) ≤ 4 * (((m + 2 : ℕ) : ℝ) - 1) := by
        push_cast; linarith
      exact (mul_le_mul hm_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam_le
        (by positivity))) (by positivity) (by push_cast; linarith)).trans hm
  · dsimp only [err]
    simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, one_mul, pow_one]
    linarith [show 0 ≤ (M ^ 2 / q) * (Q / M) by positivity]
  · have hcond_m : 4 * ((m + 1 : ℕ) : ℝ) *
        (lam⁻¹ + lam ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) * (Q / M)) ≤ 1 := by
      dsimp only [P] at hm
      rwa [show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        show ((m + 2 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) - 1 by push_cast; ring] at hm
    have herr_bd : err (m + 1) ≤ M ^ (m + 2) / q ^ (m + 1) := by
      dsimp only [err]
      exact (by ring : _ = (4 * ((m + 1 : ℕ) : ℝ) * (lam⁻¹ + _)) *
        (M ^ (m + 2) / q ^ (m + 1))).trans_le
        ((mul_le_mul_of_nonneg_right hcond_m (by positivity)).trans_eq (one_mul _))
    refine ⟨herr_bd, ?_⟩
    have h1_le : 2 * (M ^ (m + 2) / q ^ (m + 2)) * (M - (E'.card : ℝ)) ≤
        4 * (M ^ (m + 3) / q ^ (m + 2)) * lam⁻¹ :=
      (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq
        (by rw [pow_succ M (m + 2)]; field_simp [hq.ne', (by linarith : lam ≠ 0)]; ring)
    have h2_eq : (M / q) * err (m + 1) = 4 * ((m + 1 : ℕ) : ℝ) * (M ^ (m + 3) / q ^ (m + 2)) *
        (lam⁻¹ + lam ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) * (Q / M)) := by
      dsimp only [err]; rw [pow_succ M (m + 2), pow_succ q (m + 1)]; ring
    have hlam_mono : lam ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) ≤
        lam ^ ((((m + 2 : ℕ) : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hlam (by push_cast; linarith)
    refine (add_le_add (add_le_add le_rfl h1_le) h2_eq.le).trans ?_
    dsimp only [err]
    rw [show (((m + 1 : ℕ) : ℝ) / 2) = (((m + 2 : ℕ) : ℝ) - 1) / 2 by push_cast; ring]
    calc _ ≤ 4 * (M ^ (m + 3) / q ^ (m + 2)) *
            (lam ^ ((((m + 2 : ℕ) : ℝ) - 1) / 2) * (Q / M)) +
          4 * (M ^ (m + 3) / q ^ (m + 2)) * lam⁻¹ +
          4 * ((m + 1 : ℕ) : ℝ) * (M ^ (m + 3) / q ^ (m + 2)) *
            (lam⁻¹ + lam ^ ((((m + 2 : ℕ) : ℝ) - 1) / 2) * (Q / M)) := by gcongr
      _ = _ := by push_cast; ring

/-- Repaired Lemma  for the distance graph (`main.tex:890`): for a tree `T`
on `V` with `r ≥ 1` edges, `E^* = prunedDistSet E t lam`, and `lam ≥ 1` satisfying `hcond`,
`|distTreeMapCount T E^* t - |E|^(r+1)/|F|^r| ≤`
`4 * r * (|E|^(r+1)/|F|^r) * (lam⁻¹ + lam^((r-1)/2) * |F|^((d+1)/2)/|E|)`. -/
theorem abs_distTreeMapCount_pruned_sub_le {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F)) {lam : ℝ} (hlam : 1 ≤ lam)
    (hE : 2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    (hcond : 4 * ((r : ℝ) - 1) *
      (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) *
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) ≤ 1) :
    |(distTreeMapCount T (prunedDistSet E t lam) t : ℝ) -
        (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r| ≤
      4 * (r : ℝ) * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) *
          ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) := by
  classical
  rw [distTreeMapCount_def]
  exact abs_treeMapSet_pruned_sub_le (fun _ _ h ↦ by rwa [sqDist_comm]) (distKernel t)
    (fun _ _ h ↦ distKernel_of_eq h) (fun _ _ h ↦ distKernel_of_ne h)
    (Nat.cast_pos.mpr Fintype.card_pos) le_rfl hlam (prunedDistSet_subset E t lam)
    (lt_of_lt_of_le (by positivity) hE) (card_sub_prunedDistSet_le hchar hd ht E (by linarith) hE)
    (ncard_prunedDistSet_neighbor_le E t lam)
    (fun f g hf hg ↦ abs_sum_distKernel_sub_le hchar hd ht hf hg)
    hr hcond hT hV

/-- Repaired Lemma  for the dot-product graph (`main.tex:890`). -/
theorem abs_prodTreeMapCount_pruned_sub_le {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ}
    {F : Type*} [Field F] [Fintype F] {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F)) {lam : ℝ} (hlam : 1 ≤ lam)
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    (hcond : 4 * ((r : ℝ) - 1) *
      (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) *
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) ≤ 1) :
    |(prodTreeMapCount T (prunedProdSet E t lam) t : ℝ) -
        (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r| ≤
      4 * (r : ℝ) * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) *
          ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))) := by
  classical
  rw [prodTreeMapCount_def]
  exact abs_treeMapSet_pruned_sub_le (fun _ _ h ↦ by rwa [dotProduct_comm]) (prodKernel t)
    (fun _ _ h ↦ prodKernel_of_eq h) (fun _ _ h ↦ prodKernel_of_ne h)
    (Nat.cast_pos.mpr Fintype.card_pos) one_le_two hlam (prunedProdSet_subset E t lam)
    (lt_of_lt_of_le (by positivity) hE) (card_sub_prunedProdSet_le ht E (by linarith) hE)
    (ncard_prunedProdSet_neighbor_le E t lam)
    (fun f g hf hg ↦ (abs_sum_prodKernel_sub_le ht hf hg).trans_eq (by ring)) hr hcond hT hV

private lemma exists_nat_rpow_neg_le_of_pos {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → (q : ℝ) ^ (-a) ≤ B := by
  refine ⟨max 2 (Nat.ceil (Real.exp (Real.log (1 / B) / a))), le_max_left _ _, fun q hq ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hexp_le : Real.exp (Real.log (1 / B) / a) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have hlog_le : Real.log (1 / B) / a ≤ Real.log (q : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  have halog : Real.log (1 / B) ≤ a * Real.log (q : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp hlog_le
  have hneg : -(a * Real.log (q : ℝ)) ≤ Real.log B := by
    rw [one_div, Real.log_inv] at halog; linarith
  calc
    (q : ℝ) ^ (-a) = Real.exp (Real.log (q : ℝ) * (-a)) := Real.rpow_def_of_pos hq_pos (-a)
    _ = Real.exp (-(a * Real.log (q : ℝ))) := by ring_nf
    _ ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr hneg
    _ = B := Real.exp_log hB

private lemma tree_pruned_lam_params {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {d : ℕ} {q : ℕ}, Q₀ ≤ q → ∀ {M : ℝ},
      (q : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) ≤ M →
      let lam : ℝ := (q : ℝ) ^ (2 * ε / ((r : ℝ) + 1))
      1 ≤ lam ∧ 2 * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M ∧
      4 * ((r : ℝ) - 1) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) ≤ 1 ∧
      4 * (r : ℝ) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) ≤ 1 := by
  have ha : 0 < 2 * ε / ((r : ℝ) + 1) := by positivity
  obtain ⟨Q₁, hQ₁2, hQ₁⟩ := exists_nat_rpow_neg_le_of_pos hε (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Q₂, hQ₂2, hQ₂⟩ :=
    exists_nat_rpow_neg_le_of_pos ha (show (0 : ℝ) < 1 / (8 * (r : ℝ)) by positivity)
  refine ⟨max Q₁ Q₂, hQ₁2.trans (le_max_left _ _), fun {d} {q} hq {M} hM ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQ₁2.trans (le_max_left _ _)).trans hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set lam : ℝ := (q : ℝ) ^ (2 * ε / ((r : ℝ) + 1))
  have hlam : 1 ≤ lam := Real.one_le_rpow hq1 ha.le
  have hQ₁q := hQ₁ q ((le_max_left _ _).trans hq)
  have hQ₂q := hQ₂ q ((le_max_right _ _).trans hq)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hM
  have h2_le : 2 * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ M := by
    have hqε : 2 ≤ (q : ℝ) ^ ε := by
      have h1 := mul_le_mul_of_nonneg_left hQ₁q (Real.rpow_pos_of_pos hq_pos ε).le
      rw [← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero] at h1
      linarith
    calc 2 * (q : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (q : ℝ) ^ ε * (q : ℝ) ^ (((d : ℝ) + 1) / 2) := by
          gcongr
      _ = (q : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) := by rw [← Real.rpow_add hq_pos, add_comm]
      _ ≤ M := hM
  have hqm : (q : ℝ) ^ (((d : ℝ) + 1) / 2) / M ≤ (q : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hM_pos]
    calc (q : ℝ) ^ (((d : ℝ) + 1) / 2) = (q : ℝ) ^ (-ε) * (q : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
      _ ≤ (q : ℝ) ^ (-ε) * M := mul_le_mul_of_nonneg_left hM (by positivity)
  have hpow_eq : lam ^ (((r : ℝ) - 1) / 2) * (q : ℝ) ^ (-ε) = lam⁻¹ := by
    dsimp only [lam]
    rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]
    congr 1; field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity]; ring
  have hterm1 : lam ^ (((r : ℝ) - 1) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M) ≤ lam⁻¹ :=
    (mul_le_mul_of_nonneg_left hqm (by positivity)).trans_eq hpow_eq
  have hlam_inv : lam⁻¹ = (q : ℝ) ^ (-(2 * ε / ((r : ℝ) + 1))) :=
    (Real.rpow_neg hq_pos.le (2 * ε / ((r : ℝ) + 1))).symm
  have hmain : 4 * (r : ℝ) * (lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) *
      ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) ≤ 1 := by
    calc _ ≤ 4 * (r : ℝ) * (lam⁻¹ + lam⁻¹) := by gcongr
      _ = 8 * (r : ℝ) * (q : ℝ) ^ (-(2 * ε / ((r : ℝ) + 1))) := by rw [← hlam_inv]; ring
      _ ≤ 8 * (r : ℝ) * (1 / (8 * (r : ℝ))) := by gcongr
      _ = 1 := by field_simp [show (r : ℝ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0)]
  have hcond : 4 * ((r : ℝ) - 1) * (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) *
      ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) ≤ 1 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpow : lam ^ (((r : ℝ) - 2) / 2) ≤ lam ^ (((r : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
    have hstep1 : 4 * ((r : ℝ) - 1) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) ≤
        4 * (r : ℝ) *
          (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : 4 * (r : ℝ) *
        (lam⁻¹ + lam ^ (((r : ℝ) - 2) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) ≤
        4 * (r : ℝ) *
          (lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) * ((q : ℝ) ^ (((d : ℝ) + 1) / 2) / M)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow (by positivity))) (by positivity)
    exact (hstep1.trans hstep2).trans hmain
  exact ⟨hlam, h2_le, hcond, hmain⟩

/-- Corollary (`main.tex:894-900`) for distance graphs: for `r ≥ 1`, `ε > 0`, and sufficiently
large `|F|`, when `|F| ^ ((d + 1) / 2 + ε) ≤ |E|`, the tree-homomorphism count on
`prunedDistSet E t (|F| ^ (2 * ε / (r + 1)))` is at most `2 * |E| ^ (r + 1) / |F| ^ r`. -/
theorem distTreeMapCount_pruned_le_two_mul {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {d : ℕ}, 1 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ {V : Type*} [Finite V] {T : SimpleGraph V},
        Nat.card V = r + 1 → T.IsTree → ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) ≤ (E.card : ℝ) →
        (distTreeMapCount T
            (prunedDistSet E t ((Fintype.card F : ℝ) ^ (2 * ε / ((r : ℝ) + 1)))) t : ℝ) ≤
          2 * (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r := by
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := tree_pruned_lam_params hr hε
  refine ⟨Q₀, hQ₀2, fun {d} hd {F} _ _ hchar hq {t} ht {V} _ T hV hT E hE ↦ ?_⟩
  obtain ⟨hlam, h2_le, hcond, hmain⟩ := hQ₀ hq hE
  have hbd := abs_distTreeMapCount_pruned_sub_le hr hV hT hd hchar ht E hlam h2_le hcond
  have hhi := (abs_le.mp hbd).2
  set lam : ℝ := (Fintype.card F : ℝ) ^ (2 * ε / ((r : ℝ) + 1))
  set factor : ℝ := lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) *
    ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))
  have hmul : 4 * (r : ℝ) * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) * factor ≤
      (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r := by
    calc _ = (4 * (r : ℝ) * factor) * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by
          ring
      _ ≤ 1 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by gcongr
      _ = _ := one_mul _
  exact (sub_le_iff_le_add.mp (hhi.trans hmul)).trans_eq (by ring)

/-- Corollary (`main.tex:894-900`) for dot-product graphs: for `r ≥ 1`, `ε > 0`, and sufficiently
large `|F|`, when `|F| ^ ((d + 1) / 2 + ε) ≤ |E|`, the tree-homomorphism count on
`prunedProdSet E t (|F| ^ (2 * ε / (r + 1)))` is at most `2 * |E| ^ (r + 1) / |F| ^ r`. -/
theorem prodTreeMapCount_pruned_le_two_mul {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {d : ℕ}, ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ {V : Type*} [Finite V] {T : SimpleGraph V},
        Nat.card V = r + 1 → T.IsTree → ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) ≤ (E.card : ℝ) →
        (prodTreeMapCount T
            (prunedProdSet E t ((Fintype.card F : ℝ) ^ (2 * ε / ((r : ℝ) + 1)))) t : ℝ) ≤
          2 * (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r := by
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := tree_pruned_lam_params hr hε
  refine ⟨Q₀, hQ₀2, fun {d} {F} _ _ hq {t} ht {V} _ T hV hT E hE ↦ ?_⟩
  obtain ⟨hlam, h2_le, hcond, hmain⟩ := hQ₀ hq hE
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1_le : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    linarith [Real.rpow_pos_of_pos hq_pos (((d : ℝ) + 1) / 2)]
  have hbd := abs_prodTreeMapCount_pruned_sub_le hr hV hT ht E hlam h1_le hcond
  have hhi := (abs_le.mp hbd).2
  set lam : ℝ := (Fintype.card F : ℝ) ^ (2 * ε / ((r : ℝ) + 1))
  set factor : ℝ := lam⁻¹ + lam ^ (((r : ℝ) - 1) / 2) *
    ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ))
  have hmul : 4 * (r : ℝ) * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) * factor ≤
      (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r := by
    calc _ = (4 * (r : ℝ) * factor) * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by
          ring
      _ ≤ 1 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by gcongr
      _ = _ := one_mul _
  exact (sub_le_iff_le_add.mp (hhi.trans hmul)).trans_eq (by ring)

end TreeLemma

end Papers.arxiv_2101_00748
