module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proportional Bottlegraphs and Canonical Bottlegraph Reductions

This module formalizes the paper-specific `x`-bottlegraph theory, proportional ordered critical
chromatic number `χ_cr^*(x, H)`, and bottlegraph structure propositions from Andrea Freschi and
Andrew Treglown (*Dirac-type results for tilings and coverings in ordered graphs*,
`arXiv:2112.02909`, `main.tex`), proved under standard Lean axioms:

1. **`x`-bottlegraphs and proportional ordered critical chromatic number**: `IsXBottlegraph`
   (Definition 1.11 / `\label{defx}`), interval-labelling characterization
   `isXBottlegraph_iff_forall_intervalLabelling`, monotonicity and `x = 1` specialization lemmas,
   order-reversal invariance, and `orderedPropCriticalChromaticNumber` (`χ_cr^*(x, H)`) with
   general bounds `χ_<(H) - 1 ≤ χ_cr^*(x, H) ≤ h`.
2. **Strong lower bound on `χ_cr^*(H)`**: `orderedCriticalChromaticNumber_ge_add_div` and
   `intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber` (Proposition 2.6).
3. **Canonical bottlegraph reduction & `1`-bottlegraph equivalence**:
   `exists_bottlegraph_canonical_shape` (Proposition 5.1) and
   `orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one` (Proposition 5.2).

## Main declarations

* `IsXBottlegraph`, `isXBottlegraph_def`, `isXBottlegraph_iff`,
  `isXBottlegraph_iff_forall_intervalLabelling`, `IsXBottlegraph.mono_prop`,
  `IsXBottlegraph.isSimpleBottlegraph_of_one`, `IsXBottlegraph.isBottlegraph_of_one`,
  `isXBottlegraph_const_one`, `IsXBottlegraph.intervalChromaticNumber_le`,
  `isXBottlegraph_reverseOrderedGraph_iff`.
* `orderedPropCriticalChromaticNumber`, `orderedPropCriticalChromaticNumber_def`,
  `orderedPropCriticalChromaticNumber_le_card`,
  `intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber`,
  `orderedPropCriticalChromaticNumber_mono`,
  `orderedPropCriticalChromaticNumber_reverseOrderedGraph`.
* `orderedCriticalChromaticNumber_ge_add_div`,
  `intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber`.
* `exists_bottlegraph_canonical_shape`,
  `orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
* Definition 1.11 (`\label{defx}`, lines 401–409) and `χ_cr^*(x, H)` (lines 416–420):
  `IsXBottlegraph`, `orderedPropCriticalChromaticNumber`.
* Proposition 2.6 (`\label{stronglowerb}`, lines 631–639):
  `orderedCriticalChromaticNumber_ge_add_div`,
  `intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber`.
* Proposition 5.1 (`\label{propbottle}`, lines 882–904):
  `exists_bottlegraph_canonical_shape`.
* Proposition 5.2 (`\label{propeq}`, lines 914–927):
  `orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Local multipartite tiling and order-reversal helpers -/

section LocalHelpers

private lemma map_equiv_adj {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) (x y : W) :
    (G.map e).Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
  rw [SimpleGraph.map_adj']
  refine ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ by simpa [← ha, ← hb] using hab, fun h ↦
    ⟨fun hxy ↦ h.ne (by rw [hxy]), e.symm x, e.symm y, h, e.apply_symm_apply x,
      e.apply_symm_apply y⟩⟩

private lemma map_eq_of_orderIso {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) : G₁.map e.toEquiv = G₂ := by
  ext x y; rw [map_equiv_adj, hadj]; simp

private lemma orderedCompleteMultipartite_castOrderIso {k : ℕ} {s₁ s₂ : Fin k → ℕ} (h : s₁ = s₂) :
    ∀ u v, (orderedCompleteMultipartite s₁).Adj u v ↔
      (orderedCompleteMultipartite s₂).Adj
        (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) h) u)
        (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) h) v) := by
  subst h; intro u v; rfl

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_congr {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s₁ s₂ : Fin k → ℕ} (heq : ∀ i, s₁ i = s₂ i)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂) :=
  funext heq ▸ htil

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_zero {h k : ℕ}
    (H : SimpleGraph (Fin h)) {s : Fin k → ℕ} (hs : ∀ i, s i = 0) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s) :=
  ⟨∅, isOrderedTiling_empty H _, by ext v; have hv := v.isLt; simp [hs] at hv⟩

private lemma hasPerfectOrderedTilingOn_image_of_strictMono {h k : ℕ} {H : SimpleGraph (Fin h)}
    {s s' : Fin k → ℕ} (emb : Fin (∑ i, s' i) → Fin (∑ i, s i)) (hmono : StrictMono emb)
    (hpart : ∀ u, intervalPart s (emb u) = intervalPart s' u)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s')) :
    H.HasPerfectOrderedTilingOn (orderedCompleteMultipartite s) (Finset.univ.image emb) := by
  rcases hasPerfectOrderedTiling_iff.mp htil with ⟨ℳ, hℳ, hℳu⟩
  rcases isOrderedTiling_iff.mp hℳ with ⟨hℳ_disj, hℳ_copy⟩
  refine ⟨ℳ.image (Finset.image emb), isOrderedTiling_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro A hA B hB hne
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases mem_image.mp hw₁ with ⟨a, ha, rfl⟩; rcases mem_image.mp hw₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hℳ_disj hS hT fun hST ↦ hne (by subst hST; rfl))
      ha (hmono.injective hEq ▸ hb)
  · intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hℳ_copy S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨OrderedCopy.ofStrictMono (emb ∘ f)
      (hmono.comp f.strictMono) fun {u v} hadj ↦ ?_, ?_⟩
    · simp only [orderedCompleteMultipartite_adj, Function.comp_apply, hpart]
      exact (orderedCompleteMultipartite_adj s').mp (f.map_adj hadj)
    · ext w; simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u, Finset.mem_coe.mp (hf ▸ Set.mem_range_self u), hu⟩,
        fun ⟨x, hx, hxw⟩ ↦ let ⟨u, hu⟩ := hf.symm ▸ Finset.mem_coe.mpr hx
          ⟨u, by simpa [hu] using hxw⟩⟩
  · ext w; simp only [mem_biUnion, mem_image, id_eq, mem_univ, true_and]
    refine ⟨fun ⟨_, ⟨S, _, rfl⟩, hw⟩ ↦ let ⟨u, _, hu⟩ := mem_image.mp hw; ⟨u, hu⟩,
      fun ⟨u, hu⟩ ↦ ?_⟩
    rcases mem_biUnion.mp (hℳu.symm ▸ mem_univ u) with ⟨S, hS, huS⟩
    exact ⟨S.image emb, ⟨S, hS, rfl⟩, mem_image.mpr ⟨u, huS, hu⟩⟩

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_add {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s₁ s₂ : Fin k → ℕ}
    (h₁ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁))
    (h₂ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ s₁ i + s₂ i)) := by
  set s : Fin k → ℕ := fun i ↦ s₁ i + s₂ i
  let emb₁ : Fin (∑ i, s₁ i) → Fin (∑ i, s i) := fun u ↦
    let p := (intervalSigmaEquiv s₁).symm u
    intervalSigmaEquiv s ⟨p.1, ⟨p.2.1, lt_of_lt_of_le p.2.isLt (Nat.le_add_right _ _)⟩⟩
  let emb₂ : Fin (∑ i, s₂ i) → Fin (∑ i, s i) := fun u ↦
    let p := (intervalSigmaEquiv s₂).symm u
    intervalSigmaEquiv s ⟨p.1, ⟨s₁ p.1 + p.2.1, Nat.add_lt_add_left p.2.isLt _⟩⟩
  have hmono_aux : ∀ (s' : Fin k → ℕ) (off : Fin k → ℕ)
      (hbound : ∀ i a, a < s' i → off i + a < s i),
      StrictMono (fun u : Fin (∑ i, s' i) ↦
        let p := (intervalSigmaEquiv s').symm u
        intervalSigmaEquiv s ⟨p.1, ⟨off p.1 + p.2.1, hbound p.1 p.2.1 p.2.isLt⟩⟩) := by
    intro s' off hbound u v huv
    have hpu := (intervalPart_eq_iff s' u (intervalPart s' u)).mp rfl
    have hpv := (intervalPart_eq_iff s' v (intervalPart s' v)).mp rfl
    rcases eq_or_lt_of_le (monotone_intervalPart s' huv.le) with hpart | hpart
    · rw [Fin.lt_def]; simp only [intervalSigmaEquiv_apply_val, intervalSigmaEquiv_symm_fst]
      have hu' : (u : ℕ) < (v : ℕ) := huv
      change intervalPrefixSum s (intervalPart s' u) +
          (off (intervalPart s' u) + (u.1 - intervalPrefixSum s' (intervalPart s' u))) <
        intervalPrefixSum s (intervalPart s' v) +
          (off (intervalPart s' v) + (v.1 - intervalPrefixSum s' (intervalPart s' v)))
      rw [hpart] at hpu ⊢; omega
    · exact lt_of_mem_intervalBlock s hpart
        ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))
        ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))
  have hemb₁_mono : StrictMono emb₁ := by
    simpa only [emb₁, zero_add] using hmono_aux s₁ (fun _ ↦ 0) (fun i a ha ↦ by simp [s]; omega)
  have hemb₂_mono : StrictMono emb₂ := hmono_aux s₂ s₁ (fun i a ha ↦ Nat.add_lt_add_left ha _)
  have hdisj : Disjoint (Finset.univ.image emb₁) (Finset.univ.image emb₂) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_image.mp hw₁ with ⟨u, -, rfl⟩; rcases mem_image.mp hw₂ with ⟨v, -, hEq⟩
    have hsig := (intervalSigmaEquiv s).injective hEq
    have hfst : intervalPart s₂ v = intervalPart s₁ u := congrArg Sigma.fst hsig
    have hval := congrArg Fin.val hEq
    simp only [emb₁, emb₂, intervalSigmaEquiv_apply_val, intervalSigmaEquiv_symm_fst, hfst] at hval
    have hpu := (intervalPart_eq_iff s₁ u (intervalPart s₁ u)).mp rfl
    change intervalPrefixSum s (intervalPart s₁ u) +
        (s₁ (intervalPart s₁ u) + (v.1 - intervalPrefixSum s₂ (intervalPart s₂ v))) =
      intervalPrefixSum s (intervalPart s₁ u) + (u.1 - intervalPrefixSum s₁ (intervalPart s₁ u))
      at hval
    omega
  have hunion : Finset.univ.image emb₁ ∪ Finset.univ.image emb₂ = Finset.univ := by
    ext w; simp only [mem_union, mem_univ, iff_true, mem_image, true_and]
    set p := (intervalSigmaEquiv s).symm w
    by_cases hlt : p.2.1 < s₁ p.1
    · left; refine ⟨intervalSigmaEquiv s₁ ⟨p.1, ⟨p.2.1, hlt⟩⟩, ?_⟩
      dsimp only [emb₁]; rw [Equiv.symm_apply_apply]
      exact (intervalSigmaEquiv s).apply_symm_apply w
    · right
      have hsub : p.2.1 - s₁ p.1 < s₂ p.1 := by have hp := p.2.isLt; dsimp only [s] at hp; omega
      refine ⟨intervalSigmaEquiv s₂ ⟨p.1, ⟨p.2.1 - s₁ p.1, hsub⟩⟩, ?_⟩
      dsimp only [emb₂]; rw [Equiv.symm_apply_apply]
      have hge : s₁ p.1 ≤ p.2.1 := not_lt.mp hlt
      rw [show (⟨p.1, ⟨s₁ p.1 + (p.2.1 - s₁ p.1), Nat.add_lt_add_left hsub _⟩⟩ :
          Σ i, Fin (s i)) = p from
        Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_of_le hge)))]
      exact (intervalSigmaEquiv s).apply_symm_apply w
  rw [hasPerfectOrderedTiling_iff, ← hunion]
  exact (hasPerfectOrderedTilingOn_image_of_strictMono emb₁ hemb₁_mono
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₁).union
    (hasPerfectOrderedTilingOn_image_of_strictMono emb₂ hemb₂_mono
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₂) hdisj

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_mul {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s : Fin k → ℕ} (m : ℕ)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ m * s i)) := by
  induction m with
  | zero => exact hasPerfectOrderedTiling_orderedCompleteMultipartite_zero H (fun _ ↦ zero_mul _)
  | succ m ih =>
    exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun i ↦ by ring)
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_add ih htil)

private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_sum {h k : ℕ} {ι : Type*}
    {H : SimpleGraph (Fin h)} (I : Finset ι) (f : ι → Fin k → ℕ)
    (hf : ∀ a ∈ I, H.HasPerfectOrderedTiling (orderedCompleteMultipartite (f a))) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ ∑ a ∈ I, f a i)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact hasPerfectOrderedTiling_orderedCompleteMultipartite_zero H (fun _ ↦ Finset.sum_empty)
  | @insert a t ha ih =>
    exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
      (fun i ↦ (Finset.sum_insert ha).symm)
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_add (hf a (mem_insert_self a t))
        (ih fun b hb ↦ hf b (mem_insert_of_mem hb)))

private lemma hasPropOrderedTiling_of_orderIso {h n₁ n₂ : ℕ} {H : SimpleGraph (Fin h)}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) {x : ℝ}
    (htil : H.HasPropOrderedTiling G₁ x) : H.HasPropOrderedTiling G₂ x := by
  rcases hasPropOrderedTiling_iff.mp htil with ⟨ℳ, hℳ, hcov⟩
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ.image (Finset.map e.toEmbedding), ?_, ?_⟩
  · have hmap := isOrderedTiling_iff.mp (hℳ.mapOrderIso e)
    rw [← map_eq_of_orderIso e hadj]
    exact isOrderedTiling_iff.mpr hmap
  · have hbi : (ℳ.image (Finset.map e.toEmbedding)).biUnion id =
        (ℳ.biUnion id).map e.toEmbedding := by
      ext v; simp only [mem_biUnion, mem_image, id_eq, mem_map]
      exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨u, hu, hEq⟩ := mem_map.mp hv; ⟨u, ⟨S, hS, hu⟩, hEq⟩,
        fun ⟨u, ⟨S, hS, hu⟩, hEq⟩ ↦
          ⟨S.map e.toEmbedding, ⟨S, hS, rfl⟩, mem_map.mpr ⟨u, hu, hEq⟩⟩⟩
    rw [hbi, card_map, Fintype.card_fin]
    have hcard_eq : n₁ = n₂ := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at hcov
    exact hcard_eq ▸ hcov

private lemma hasPerfectOrderedTiling_of_prop_one {h n : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} (htil : H.HasPropOrderedTiling G 1) :
    H.HasPerfectOrderedTiling G := by
  rcases hasPropOrderedTiling_iff.mp htil with ⟨ℳ, hℳ, hcov⟩
  rw [one_mul, Fintype.card_fin] at hcov
  have hle : #(ℳ.biUnion id) ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcard : #(ℳ.biUnion id) = n := le_antisymm hle (by exact_mod_cast hcov)
  exact hasPerfectOrderedTiling_iff.mpr ⟨ℳ, hℳ, eq_univ_of_card _ (by rwa [Fintype.card_fin])⟩

private lemma reverseOrderedGraph_orderedCompleteMultipartite_orderIso {k : ℕ} (s : Fin k → ℕ) :
    ∃ e : Fin (∑ i : Fin k, s i) ≃o Fin (∑ i : Fin k, s i.rev),
      ∀ u v, (reverseOrderedGraph (orderedCompleteMultipartite s)).Adj u v ↔
        (orderedCompleteMultipartite (fun i : Fin k ↦ s i.rev)).Adj (e u) (e v) := by
  let V : Fin k → Finset (Fin (∑ i : Fin k, s i)) := fun j ↦
    (intervalBlock s j.rev).map Fin.revPerm.toEmbedding
  have hmemV : ∀ u j, u ∈ V j ↔ intervalPart s u.rev = j.rev := fun u j ↦ by
    simp only [V, mem_map, mem_intervalBlock, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ by simpa [← hEq] using ha, fun hu ↦ ⟨u.rev, hu, by simp⟩⟩
  have hcov : Finset.univ.biUnion V = Finset.univ := by
    ext u; simp only [mem_biUnion, mem_univ, true_and, iff_true, hmemV]
    exact ⟨(intervalPart s u.rev).rev, by simp⟩
  have hord : ∀ i j : Fin k, i < j → ∀ x ∈ V i, ∀ y ∈ V j, x < y := by
    intro i j hij x hx y hy; rw [hmemV] at hx hy
    exact Fin.rev_lt_rev.mp (lt_of_mem_intervalBlock s (Fin.rev_lt_rev.mpr hij)
      ((mem_intervalBlock s _ _).mpr hy) ((mem_intervalBlock s _ _).mpr hx))
  have hadj : ∀ u v, (reverseOrderedGraph (orderedCompleteMultipartite s)).Adj u v ↔
      ∀ j : Fin k, ¬ (u ∈ V j ∧ v ∈ V j) := fun u v ↦ by
    simp only [reverseOrderedGraph_adj, orderedCompleteMultipartite_adj, hmemV]
    exact ⟨fun h j ⟨hu, hv⟩ ↦ h (hu.trans hv.symm),
      fun h hEq ↦ h (intervalPart s u.rev).rev ⟨by simp, by simp [← hEq]⟩⟩
  obtain ⟨e₀, he₀⟩ := orderedCompleteMultipartite_orderIso_of_partition _ V hcov hord hadj
  have hfun : (fun j : Fin k ↦ #(V j)) = fun j : Fin k ↦ s j.rev := funext fun j ↦ by simp [V]
  exact ⟨e₀.trans (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) hfun)),
    fun u v ↦ (he₀ u v).trans (orderedCompleteMultipartite_castOrderIso hfun (e₀ u) (e₀ v))⟩

private lemma isOrderedTiling_reverse {h n : ℕ} {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)}
    {ℳ : Finset (Finset (Fin n))} (hℳ : H.IsOrderedTiling G ℳ) :
    (reverseOrderedGraph H).IsOrderedTiling (reverseOrderedGraph G)
      (ℳ.image (Finset.map Fin.revPerm.toEmbedding)) := by
  rcases isOrderedTiling_iff.mp hℳ with ⟨hℳ_disj, hℳ_copy⟩
  refine isOrderedTiling_iff.mpr ⟨?_, ?_⟩
  · intro A hA B hB hne
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_map.mp hv₁ with ⟨a, ha, rfl⟩; rcases mem_map.mp hv₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hℳ_disj hS hT fun hST ↦ hne (by subst hST; rfl))
      ha (Fin.revPerm.injective hEq ▸ hb)
  · intro A hA
    rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hℳ_copy S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨f.reverse, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.reverse_apply, Finset.coe_map,
      Equiv.coe_toEmbedding, Fin.revPerm_apply, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u.rev, Finset.mem_coe.mp (hf ▸ Set.mem_range_self _), hu⟩,
      fun ⟨x, hx, hxv⟩ ↦ let ⟨u, hu⟩ := hf.symm ▸ Finset.mem_coe.mpr hx; ⟨u.rev, by simp [hu, hxv]⟩⟩

private lemma biUnion_image_rev {n : ℕ} (ℳ : Finset (Finset (Fin n))) :
    (ℳ.image (Finset.map Fin.revPerm.toEmbedding)).biUnion id =
      (ℳ.biUnion id).map Fin.revPerm.toEmbedding := by
  ext v; simp only [mem_biUnion, mem_image, id_eq, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨u, hu, hEq⟩ := mem_map.mp hv; ⟨u, ⟨S, hS, hu⟩, hEq⟩,
    fun ⟨u, ⟨S, hS, hu⟩, hEq⟩ ↦ ⟨S.map Fin.revPerm.toEmbedding, ⟨S, hS, rfl⟩,
      mem_map.mpr ⟨u, hu, hEq⟩⟩⟩

private lemma hasPropOrderedTiling_reverseOrderedGraph_iff {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {x : ℝ} :
    (reverseOrderedGraph H).HasPropOrderedTiling (reverseOrderedGraph G) x ↔
      H.HasPropOrderedTiling G x := by
  have hfwd : ∀ {H' : SimpleGraph (Fin h)} {G' : SimpleGraph (Fin n)},
      H'.HasPropOrderedTiling G' x →
      (reverseOrderedGraph H').HasPropOrderedTiling (reverseOrderedGraph G') x := fun htil ↦ by
    rcases hasPropOrderedTiling_iff.mp htil with ⟨ℳ, hℳ, hcov⟩
    refine hasPropOrderedTiling_iff.mpr
      ⟨ℳ.image (Finset.map Fin.revPerm.toEmbedding), isOrderedTiling_reverse hℳ, ?_⟩
    rwa [biUnion_image_rev, card_map]
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hfwd h, hfwd⟩

private def canonicalIntervalLabelling {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i) :=
  let hsum : ∑ i : Fin k, sizes (σ.symm i) = ∑ i : Fin k, sizes i :=
    Fintype.sum_equiv σ.symm _ _ (fun _ ↦ rfl)
  { toFun := fun ⟨i, a⟩ ↦
      Fin.cast hsum (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))
        ⟨σ i, Fin.cast (congrArg sizes (σ.symm_apply_apply i).symm) a⟩)
    invFun := fun v ↦
      let p := (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))).symm (Fin.cast hsum.symm v)
      ⟨σ.symm p.1, p.2⟩
    left_inv := fun ⟨i, a⟩ ↦ by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      have h := (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))).symm_apply_apply
        ⟨σ i, Fin.cast (congrArg sizes (σ.symm_apply_apply i).symm) a⟩
      rw [h]
      exact Sigma.ext (σ.symm_apply_apply i)
        ((Fin.heq_ext_iff (congrArg sizes (σ.symm_apply_apply i))).mpr rfl)
    right_inv := fun v ↦ by
      set p := (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j))).symm (Fin.cast hsum.symm v)
      have hpair : (⟨σ (σ.symm p.1),
          Fin.cast (congrArg sizes (σ.symm_apply_apply (σ.symm p.1)).symm) p.2⟩ :
          Σ j, Fin (sizes (σ.symm j))) = p :=
        Sigma.ext (σ.apply_symm_apply p.1)
          ((Fin.heq_ext_iff (congrArg (fun j ↦ sizes (σ.symm j)) (σ.apply_symm_apply p.1))).mpr rfl)
      change Fin.cast hsum (intervalSigmaEquiv (fun j ↦ sizes (σ.symm j)) _) = v
      rw [hpair, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self] }

private lemma isIntervalLabelling_canonicalIntervalLabelling {k : ℕ} (sizes : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    IsIntervalLabelling sizes σ (canonicalIntervalLabelling sizes σ) :=
  isIntervalLabelling_iff.mpr fun _ _ hij _ _ ↦
    lt_of_mem_intervalBlock (fun l ↦ sizes (σ.symm l)) hij
      ((mem_intervalBlock _ _ _).mpr (intervalPart_intervalSigmaEquiv _ _))
      ((mem_intervalBlock _ _ _).mpr (intervalPart_intervalSigmaEquiv _ _))

private def completeMultipartiteGraph_blowup_iso {k : ℕ} (sizes : Fin k → ℕ) (t : ℕ) :
    completeMultipartiteGraph (fun i : Fin k ↦ Fin (t * sizes i)) ≃g
      PaperLib.SimpleGraph.uniformBlowup
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))) t where
  toEquiv :=
    { toFun := fun ⟨i, a⟩ ↦ (⟨i, (finProdFinEquiv.symm a).2⟩, (finProdFinEquiv.symm a).1)
      invFun := fun (⟨i, b⟩, r) ↦ ⟨i, finProdFinEquiv (r, b)⟩
      left_inv := fun ⟨i, a⟩ ↦ Sigma.ext rfl (heq_of_eq (finProdFinEquiv.apply_symm_apply a))
      right_inv := fun (⟨i, b⟩, r) ↦ by simp }
  map_rel_iff' {a b} := by
    rcases a with ⟨i, a⟩; rcases b with ⟨j, b⟩
    simp [PaperLib.SimpleGraph.uniformBlowup, completeMultipartiteGraph]

private lemma criticalChromaticNumber_completeMultipartite_const_one {h : ℕ} (hh : 2 ≤ h) :
    (completeMultipartiteGraph (fun _ : Fin h ↦ Fin 1)).criticalChromaticNumber = (h : ℝ) := by
  simpa using criticalChromaticNumber_completeMultipartite_bottlegraph hh (⟨0, by omega⟩ : Fin h)
    (fun _ : Fin h ↦ 1) Nat.zero_lt_one Nat.zero_lt_one le_rfl (fun _ _ ↦ rfl)

private lemma criticalChromaticNumber_ge_of_le_parts {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {sizes : Fin k → ℕ} (hpos : ∀ i : Fin k, 0 < sizes i) :
    (r : ℝ) - 1 <
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber := by
  have hχB := chromaticNumber_toNat_completeMultipartite sizes hpos
  have hlt := chromaticNumber_sub_one_lt_criticalChromaticNumber
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))) (by omega)
  rw [hχB] at hlt
  have hkr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  linarith

end LocalHelpers

/-! ### 2. `x`-bottlegraphs and proportional ordered critical chromatic number -/

section XBottlegraphs

/-- An unordered complete `k`-partite graph with part sizes `sizes : Fin k → ℕ` is an
*`x`-bottlegraph* of an ordered graph `H` on `Fin h` if `1 ≤ k`, every part is nonempty, all parts
have a common size `m` except at most one smaller part (`sizes i₀ ≤ m` and `sizes i = m` for
`i ≠ i₀`), and every interval ordering of its parts admits an `(x, H)`-tiling. -/
@[expose] def IsXBottlegraph {h k : ℕ} (H : SimpleGraph (Fin h)) (x : ℝ)
    (sizes : Fin k → ℕ) : Prop :=
  1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
    (∃ (m : ℕ) (i₀ : Fin k), sizes i₀ ≤ m ∧ ∀ i : Fin k, i ≠ i₀ → sizes i = m) ∧
    ∀ σ : Equiv.Perm (Fin k),
      H.HasPropOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i))) x

/-- Definitional expansion of `IsXBottlegraph`. -/
theorem isXBottlegraph_def {h k : ℕ} (H : SimpleGraph (Fin h)) (x : ℝ) (sizes : Fin k → ℕ) :
    IsXBottlegraph H x sizes =
      (1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        (∃ (m : ℕ) (i₀ : Fin k), sizes i₀ ≤ m ∧ ∀ i : Fin k, i ≠ i₀ → sizes i = m) ∧
        ∀ σ : Equiv.Perm (Fin k),
          H.HasPropOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i))) x) := rfl

/-- Characterization of `IsXBottlegraph`. -/
@[simp, grind =]
theorem isXBottlegraph_iff {h k : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ} {sizes : Fin k → ℕ} :
    IsXBottlegraph H x sizes ↔
      1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        (∃ (m : ℕ) (i₀ : Fin k), sizes i₀ ≤ m ∧ ∀ i : Fin k, i ≠ i₀ → sizes i = m) ∧
        ∀ σ : Equiv.Perm (Fin k),
          H.HasPropOrderedTiling (orderedCompleteMultipartite (fun i ↦ sizes (σ i))) x := Iff.rfl

/-- Graph-level equivalence for `IsXBottlegraph` in terms of all interval labellings. -/
theorem isXBottlegraph_iff_forall_intervalLabelling {h k : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    {sizes : Fin k → ℕ} :
    IsXBottlegraph H x sizes ↔
      1 ≤ k ∧ (∀ i : Fin k, 0 < sizes i) ∧
        (∃ (m : ℕ) (i₀ : Fin k), sizes i₀ ≤ m ∧ ∀ i : Fin k, i ≠ i₀ → sizes i = m) ∧
        ∀ (σ : Equiv.Perm (Fin k))
          (φ : (Σ i : Fin k, Fin (sizes i)) ≃ Fin (∑ i : Fin k, sizes i)),
          IsIntervalLabelling sizes σ φ →
          H.HasPropOrderedTiling
            ((completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).map φ) x := by
  constructor
  · intro hb
    rcases isXBottlegraph_iff.mp hb with ⟨hk, hpos, hshape, hbot⟩
    refine ⟨hk, hpos, hshape, fun σ φ hφ ↦ ?_⟩
    obtain ⟨e, he⟩ := isIntervalLabelling_orderIso sizes σ hφ
    exact hasPropOrderedTiling_of_orderIso e.symm
      (fun u v ↦ by simpa using (he (e.symm u) (e.symm v)).symm) (hbot σ.symm)
  · rintro ⟨hk, hpos, hshape, hlab⟩
    refine isXBottlegraph_iff.mpr ⟨hk, hpos, hshape, fun σ ↦ ?_⟩
    let φ := canonicalIntervalLabelling sizes σ.symm
    have hφ := isIntervalLabelling_canonicalIntervalLabelling sizes σ.symm
    obtain ⟨e, he⟩ := isIntervalLabelling_orderIso sizes σ.symm hφ
    simpa only [Equiv.symm_symm] using hasPropOrderedTiling_of_orderIso e he (hlab σ.symm φ hφ)

/-- Being an `x`-bottlegraph is antimonotone in the proportion `x`. -/
theorem IsXBottlegraph.mono_prop {h k : ℕ} {H : SimpleGraph (Fin h)} {x y : ℝ}
    {sizes : Fin k → ℕ} (hx : IsXBottlegraph H x sizes) (hyx : y ≤ x) :
    IsXBottlegraph H y sizes := by
  rcases isXBottlegraph_iff.mp hx with ⟨hk, hpos, hshape, hbot⟩
  exact isXBottlegraph_iff.mpr ⟨hk, hpos, hshape, fun σ ↦ (hbot σ).mono_prop hyx⟩

/-- Every `1`-bottlegraph is a simple bottlegraph. -/
theorem IsXBottlegraph.isSimpleBottlegraph_of_one {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (h1 : IsXBottlegraph H 1 sizes) : H.IsSimpleBottlegraph sizes := by
  rcases isXBottlegraph_iff.mp h1 with ⟨hk, hpos, -, hbot⟩
  exact isSimpleBottlegraph_iff.mpr ⟨hk, hpos, fun σ ↦ hasPerfectOrderedTiling_of_prop_one (hbot σ)⟩

/-- Every `1`-bottlegraph is a bottlegraph. -/
theorem IsXBottlegraph.isBottlegraph_of_one {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (h1 : IsXBottlegraph H 1 sizes) : H.IsBottlegraph sizes :=
  h1.isSimpleBottlegraph_of_one.isBottlegraph

/-- The complete graph `K_h` is an `x`-bottlegraph of any ordered graph `H` on `Fin h` (`1 ≤ h`)
for all `x ≤ 1`. -/
theorem isXBottlegraph_const_one {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) {x : ℝ}
    (hx : x ≤ 1) : IsXBottlegraph H x (fun _ : Fin h ↦ 1) := by
  refine isXBottlegraph_iff.mpr
    ⟨hh, fun _ ↦ Nat.zero_lt_one, ⟨1, ⟨0, hh⟩, le_rfl, fun _ _ ↦ rfl⟩, fun σ ↦ ?_⟩
  exact ((isSimpleBottlegraph_iff.mp (isSimpleBottlegraph_const_one hh H)).2.2
    σ).hasPropOrderedTiling_one.mono_prop hx

/-- Every `x`-bottlegraph (`0 < x`) of `H` has at least `H.intervalChromaticNumber` parts. -/
theorem IsXBottlegraph.intervalChromaticNumber_le {h k : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    {sizes : Fin k → ℕ} (hx : 0 < x) (hb : IsXBottlegraph H x sizes) :
    H.intervalChromaticNumber ≤ k := by
  rcases isXBottlegraph_iff.mp hb with ⟨hk, hpos, -, hbot⟩
  obtain ⟨ℳ, hℳ, hcov⟩ := hasPropOrderedTiling_iff.mp (hbot (Equiv.refl (Fin k)))
  let i₀ : Fin k := ⟨0, hk⟩
  have hsum_pos : 0 < ∑ i : Fin k, sizes ((Equiv.refl (Fin k)) i) :=
    lt_of_lt_of_le (hpos i₀)
      (Finset.single_le_sum (f := fun i : Fin k ↦ sizes ((Equiv.refl (Fin k)) i))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
  have hcard_pos : (0 : ℝ) < (#(ℳ.biUnion id) : ℝ) := by
    have h1 : (0 : ℝ) < x * (Fintype.card (Fin (∑ i : Fin k, sizes ((Equiv.refl (Fin k)) i))) : ℝ)
        := by rw [Fintype.card_fin]; exact mul_pos hx (by exact_mod_cast hsum_pos)
    linarith
  rcases Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos) with ⟨v, hv⟩
  rcases mem_biUnion.mp hv with ⟨S, hS, _⟩
  rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ).2 S hS) with ⟨f, _⟩
  have hle := intervalChromaticNumber_mono_of_isOrderedContained (⟨f⟩ : H ⊑ₒ _)
  rwa [intervalChromaticNumber_orderedCompleteMultipartite_of_pos (fun i ↦ hpos _)] at hle

/-- Order reversal preserves `IsXBottlegraph`. -/
theorem isXBottlegraph_reverseOrderedGraph_iff {h k : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    {sizes : Fin k → ℕ} :
    IsXBottlegraph (reverseOrderedGraph H) x sizes ↔ IsXBottlegraph H x sizes := by
  have hstep : ∀ {H' : SimpleGraph (Fin h)},
      IsXBottlegraph H' x sizes → IsXBottlegraph (reverseOrderedGraph H') x sizes := by
    intro H' hb
    rcases isXBottlegraph_iff.mp hb with ⟨hk, hpos, hshape, hbot⟩
    refine isXBottlegraph_iff.mpr ⟨hk, hpos, hshape, fun σ ↦ ?_⟩
    obtain ⟨e, he⟩ := reverseOrderedGraph_orderedCompleteMultipartite_orderIso
      (fun i ↦ sizes ((Fin.revPerm.trans σ) i))
    have htil' := hasPropOrderedTiling_of_orderIso e he
      (hasPropOrderedTiling_reverseOrderedGraph_iff.mpr (hbot (Fin.revPerm.trans σ)))
    have hfun : (fun i : Fin k ↦ sizes ((Fin.revPerm.trans σ) i.rev)) = fun i ↦ sizes (σ i) :=
      funext fun i ↦ by simp
    exact hfun ▸ htil'
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hstep h, hstep⟩

/-- The proportional ordered critical chromatic number `χ_cr^*(x, H)`: the infimum of `χ_cr(B)`
over all `x`-bottlegraphs `B` of `H`. -/
@[expose] noncomputable def orderedPropCriticalChromaticNumber {h : ℕ} (H : SimpleGraph (Fin h))
    (x : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), IsXBottlegraph H x sizes ∧
    c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber}

/-- Definitional expansion of `orderedPropCriticalChromaticNumber`. -/
theorem orderedPropCriticalChromaticNumber_def {h : ℕ} (H : SimpleGraph (Fin h)) (x : ℝ) :
    orderedPropCriticalChromaticNumber H x =
      sInf {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), IsXBottlegraph H x sizes ∧
        c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber} :=
  rfl

private lemma bddBelow_xBottlegraph_set {h : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hx : 0 < x) :
    BddBelow {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), IsXBottlegraph H x sizes ∧
      c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber} :=
  ⟨(H.intervalChromaticNumber : ℝ) - 1, fun _ ⟨_, _, hb, hEq⟩ ↦
    hEq ▸ (criticalChromaticNumber_ge_of_le_parts hχ (hb.intervalChromaticNumber_le hx)
      (isXBottlegraph_iff.mp hb).2.1).le⟩

/-- Upper bound `orderedPropCriticalChromaticNumber H x ≤ h` for `0 < x ≤ 1` and
`2 ≤ H.intervalChromaticNumber`. -/
theorem orderedPropCriticalChromaticNumber_le_card {h : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    orderedPropCriticalChromaticNumber H x ≤ (h : ℝ) := by
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  rw [orderedPropCriticalChromaticNumber_def,
    ← criticalChromaticNumber_completeMultipartite_const_one hh2]
  exact csInf_le (bddBelow_xBottlegraph_set hχ hx0)
    ⟨h, fun _ ↦ 1, isXBottlegraph_const_one (by omega) H hx1, rfl⟩

/-- Lower bound `χ_<(H) - 1 ≤ χ_cr^*(x, H)` for `0 < x ≤ 1` and
`2 ≤ H.intervalChromaticNumber`. -/
theorem intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber {h : ℕ}
    {H : SimpleGraph (Fin h)} {x : ℝ} (hχ : 2 ≤ H.intervalChromaticNumber)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (H.intervalChromaticNumber : ℝ) - 1 ≤ orderedPropCriticalChromaticNumber H x := by
  have hh1 : 1 ≤ h :=
    by have := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h)); omega
  rw [orderedPropCriticalChromaticNumber_def]
  exact le_csInf ⟨_, h, fun _ ↦ 1, isXBottlegraph_const_one hh1 H hx1, rfl⟩
    fun _ ⟨_, _, hb, hEq⟩ ↦ hEq ▸ (criticalChromaticNumber_ge_of_le_parts hχ
      (hb.intervalChromaticNumber_le hx0) (isXBottlegraph_iff.mp hb).2.1).le

/-- Monotonicity of `orderedPropCriticalChromaticNumber H x` for `0 < x ≤ y ≤ 1` when
`2 ≤ H.intervalChromaticNumber`. -/
theorem orderedPropCriticalChromaticNumber_mono {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    orderedPropCriticalChromaticNumber H x ≤ orderedPropCriticalChromaticNumber H y := by
  have hh1 : 1 ≤ h :=
    by have := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h)); omega
  rw [orderedPropCriticalChromaticNumber_def, orderedPropCriticalChromaticNumber_def]
  exact csInf_le_csInf (bddBelow_xBottlegraph_set hχ hx)
    ⟨_, h, fun _ ↦ 1, isXBottlegraph_const_one hh1 H hy, rfl⟩
    fun _ ⟨k, sizes, hb, hEq⟩ ↦ ⟨k, sizes, hb.mono_prop hxy, hEq⟩

/-- Order reversal preserves `orderedPropCriticalChromaticNumber`. -/
theorem orderedPropCriticalChromaticNumber_reverseOrderedGraph {h : ℕ}
    (H : SimpleGraph (Fin h)) (x : ℝ) :
    orderedPropCriticalChromaticNumber (reverseOrderedGraph H) x =
      orderedPropCriticalChromaticNumber H x := by
  simp only [orderedPropCriticalChromaticNumber_def, isXBottlegraph_reverseOrderedGraph_iff]

end XBottlegraphs

/-! ### 3. Strong lower bound on `χ_cr^*(H)` (Proposition 2.6) -/

section StrongLowerBound

/-- Strong lower bound on the ordered critical chromatic number: for every ordered graph `H`
on `Fin h` with `r := H.intervalChromaticNumber ≥ 2`,
`χ_cr^*(H) ≥ (r - 1) + (r - 1) / (h - 1)`. -/
theorem orderedCriticalChromaticNumber_ge_add_div {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    ((H.intervalChromaticNumber : ℝ) - 1) +
        ((H.intervalChromaticNumber : ℝ) - 1) / ((h : ℝ) - 1) ≤
      H.orderedCriticalChromaticNumber := by
  set r := H.intervalChromaticNumber
  have hrh : r ≤ h := (intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h)
  have hh2 : 2 ≤ h := hχ.trans hrh
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hχ
    linarith
  rw [orderedCriticalChromaticNumber_def]
  refine le_csInf ⟨_, h, fun _ ↦ 1, (isSimpleBottlegraph_const_one (by omega) H).isBottlegraph,
    rfl⟩ ?_
  rintro c ⟨k, sizes, hb, rfl⟩
  rcases eq_or_lt_of_le hb.intervalChromaticNumber_le with rfl | hlt
  · have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne sizes
    have hpos : ∀ i : Fin r, 0 < sizes i := (isBottlegraph_iff.mp hb).2.1
    obtain ⟨t, ht, ℳ, hℳ, hℳu⟩ := (isBottlegraph_iff.mp hb).2.2 (Equiv.refl (Fin r))
    rcases hasPerfectOrderedTiling_iff.mp ⟨ℳ, hℳ, hℳu⟩ with ⟨ℳ', hℳ'⟩
    clear ℳ' hℳ'
    have hhit : ∀ S ∈ ℳ,
        ∃ v ∈ S, intervalPart (fun i ↦ t * sizes ((Equiv.refl (Fin r)) i)) v = i₀ := by
      intro S hS; rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ).2 S hS) with ⟨f, hf⟩
      obtain ⟨w, hw⟩ := nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber
        ((isMonotoneIntervalColoring_intervalPart _).comp_orderedCopy f) i₀
      exact ⟨f w, Finset.mem_coe.mp (hf ▸ Set.mem_range_self w), (mem_filter.mp hw).2⟩
    choose pick hpick_mem hpick_part using hhit
    let pick' : Finset (Fin (∑ i, t * sizes ((Equiv.refl (Fin r)) i))) →
        Fin (∑ i, t * sizes ((Equiv.refl (Fin r)) i)) :=
      fun S ↦ if hS : S ∈ ℳ then pick S hS else
        intervalSigmaEquiv (fun i ↦ t * sizes ((Equiv.refl (Fin r)) i))
          ⟨i₀, ⟨0, Nat.mul_pos ht (hpos i₀)⟩⟩
    have hcard_le : #ℳ ≤ t * sizes i₀ := by
      have hinj : Set.InjOn pick' (ℳ : Set (Finset _)) := fun S hS T hT hEq ↦ by
        simp only [Finset.mem_coe] at hS hT
        dsimp only [pick'] at hEq
        rw [dite_eq_left hS, dite_eq_left hT] at hEq
        by_contra hneST
        exact Finset.disjoint_left.mp ((isOrderedTiling_iff.mp hℳ).1 hS hT hneST)
          (hpick_mem S hS) (hEq ▸ hpick_mem T hT)
      have hsub : ℳ.image pick' ⊆
          intervalBlock (fun i ↦ t * sizes ((Equiv.refl (Fin r)) i)) i₀ := fun v hv ↦ by
        rcases mem_image.mp hv with ⟨S, hS, rfl⟩
        dsimp only [pick']
        rw [dite_eq_left hS, mem_intervalBlock]
        exact hpick_part S hS
      calc #ℳ = #(ℳ.image pick') := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(intervalBlock (fun i ↦ t * sizes ((Equiv.refl (Fin r)) i)) i₀) :=
          Finset.card_le_card hsub
        _ = t * sizes i₀ := card_intervalBlock _ i₀
    have hcov_card : #ℳ * h = t * ∑ i : Fin r, sizes i := by
      have h1 := hℳ.card_biUnion
      rw [hℳu, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
      simp only [← Finset.mul_sum] at h1
      exact h1.symm
    have hbound_nat : ∑ i : Fin r, sizes i ≤ sizes i₀ * h :=
      Nat.le_of_mul_le_mul_left (by calc t * ∑ i : Fin r, sizes i = #ℳ * h := hcov_card.symm
        _ ≤ (t * sizes i₀) * h := Nat.mul_le_mul_right h hcard_le
        _ = t * (sizes i₀ * h) := by ring) ht
    rw [criticalChromaticNumber_completeMultipartite hχ sizes hpos, hi₀]
    set S : ℝ := ∑ i : Fin r, (sizes i : ℝ)
    set s₀ : ℝ := (sizes i₀ : ℝ)
    have hbound : S ≤ s₀ * (h : ℝ) := by
      rw [show S = ((∑ i : Fin r, sizes i : ℕ) : ℝ) by simp [S],
        show s₀ = ((sizes i₀ : ℕ) : ℝ) by rfl]
      exact_mod_cast hbound_nat
    have hdiff_pos : 0 < S - s₀ := by
      have hother : ∃ j : Fin r, j ≠ i₀ :=
        if h0 : (⟨0, by omega⟩ : Fin r) = i₀ then
          ⟨⟨1, by omega⟩, fun hEq ↦ by have := congrArg Fin.val (hEq.trans h0.symm); simp at this⟩
        else ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨j, hj⟩ := hother
      have hj_le : (sizes j : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_erase.mpr ⟨hj, mem_univ j⟩)
      have hsplit : S = s₀ + ∑ i ∈ Finset.univ.erase i₀, (sizes i : ℝ) :=
        (Finset.add_sum_erase _ _ (mem_univ i₀)).symm
      have hj_pos : (0 : ℝ) < (sizes j : ℝ) := by exact_mod_cast hpos j
      linarith
    rw [show ((r : ℝ) - 1) + ((r : ℝ) - 1) / ((h : ℝ) - 1) =
        ((r : ℝ) - 1) * (h : ℝ) / ((h : ℝ) - 1) by field_simp [hh1_pos.ne']; ring,
      div_le_div_iff₀ hh1_pos hdiff_pos]
    nlinarith
  · have hcr := criticalChromaticNumber_ge_of_le_parts (by omega : 2 ≤ r + 1) hlt
      (isBottlegraph_iff.mp hb).2.1
    have hfrac : ((r : ℝ) - 1) / ((h : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hh1_pos]
      have : (r : ℝ) ≤ (h : ℝ) := by exact_mod_cast hrh
      linarith
    push_cast at hcr; linarith

/-- Strict lower bound `χ_<(H) - 1 < χ_cr^*(H)` for `2 ≤ H.intervalChromaticNumber`. -/
theorem intervalChromaticNumber_sub_one_lt_orderedCriticalChromaticNumber {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) :
    (H.intervalChromaticNumber : ℝ) - 1 < H.orderedCriticalChromaticNumber := by
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hh : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
  have hpos : (0 : ℝ) < ((H.intervalChromaticNumber : ℝ) - 1) / ((h : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  linarith [orderedCriticalChromaticNumber_ge_add_div hχ]

end StrongLowerBound

/-! ### 4. Canonical bottlegraph reduction and `1`-bottlegraph equivalence (Propositions 5.1–5.2) -/

section CanonicalBottlegraphs

/-- Canonical bottlegraph shape reduction: for every bottlegraph `sizes : Fin k → ℕ` of `H`,
there exists a bottlegraph `sizes' : Fin k → ℕ` of `H` with the same critical chromatic number
such that some part has size at most `m` and all other `k - 1` parts have size `m` (`0 < m`). -/
theorem exists_bottlegraph_canonical_shape {h k : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (hb : H.IsBottlegraph sizes) :
    ∃ (sizes' : Fin k → ℕ) (m : ℕ) (i₀ : Fin k),
      H.IsBottlegraph sizes' ∧
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes' i))).criticalChromaticNumber =
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber ∧
      0 < m ∧ sizes' i₀ ≤ m ∧ ∀ i : Fin k, i ≠ i₀ → sizes' i = m := by
  classical
  rcases isBottlegraph_iff.mp hb with ⟨hk1, hpos, hbot⟩
  by_cases hk2 : k = 1
  · let i₀ : Fin k := ⟨0, hk1⟩
    exact ⟨sizes, sizes i₀, i₀, hb, rfl, hpos i₀, le_rfl,
      fun i hi ↦ absurd (Fin.ext (by omega : i.1 = i₀.1)) hi⟩
  · have hk_ge : 2 ≤ k := by omega
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne sizes
    set b₀ : ℕ := sizes i₀; set Bsum : ℕ := ∑ i : Fin k, sizes i; set m : ℕ := Bsum - b₀
    have hb₀_pos : 0 < b₀ := hpos i₀
    have hkb₀_le : k * b₀ ≤ Bsum := by
      calc k * b₀ = ∑ _i : Fin k, b₀ := by simp
        _ ≤ ∑ i : Fin k, sizes i :=
            Finset.sum_le_sum fun i _ ↦ hi₀ ▸ Finset.inf'_le sizes (mem_univ i)
    have hle_m : (k - 1) * b₀ ≤ m := by
      have : (k - 1) * b₀ + b₀ = k * b₀ := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
      omega
    have hm_pos : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < k - 1) hb₀_pos) hle_m
    let sizes' : Fin k → ℕ := fun i ↦ if i = i₀ then (k - 1) * b₀ else m
    have hpos' : ∀ i : Fin k, 0 < sizes' i := fun i ↦ by
      dsimp only [sizes']; split_ifs
      · exact Nat.mul_pos (by omega : 0 < k - 1) hb₀_pos
      · exact hm_pos
    have hm_cast : (m : ℝ) = (Bsum : ℝ) - (b₀ : ℝ) := Nat.cast_sub (by omega : b₀ ≤ Bsum)
    have hsum' : ∑ i : Fin k, (sizes' i : ℝ) = ((k : ℝ) - 1) * (Bsum : ℝ) := by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ (sizes' i : ℝ)) (mem_univ i₀)).symm
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, (sizes' i : ℝ) =
          ∑ _i ∈ Finset.univ.erase i₀, (m : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [sizes', (mem_erase.mp hi).1]
      have herase : ∑ i ∈ Finset.univ.erase i₀, (sizes' i : ℝ) = ((k : ℝ) - 1) * (m : ℝ) := by
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]
      have hi₀_val : (sizes' i₀ : ℝ) = ((k : ℝ) - 1) * (b₀ : ℝ) := by
        simp [sizes', Nat.cast_sub hk1]
      rw [hsplit, hi₀_val, herase, hm_cast]; ring
    have hcr_eq :
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes' i))).criticalChromaticNumber =
          (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber := by
      rw [criticalChromaticNumber_completeMultipartite_bottlegraph hk_ge i₀ sizes' hm_pos
            (hpos' i₀) (by simp [sizes', hle_m]) (fun i hi ↦ by simp [sizes', hi]),
          criticalChromaticNumber_completeMultipartite hk_ge sizes hpos, hi₀, hsum', hm_cast,
          show (∑ i : Fin k, (sizes i : ℝ)) = (Bsum : ℝ) by simp [Bsum]]
    have hcard_sub : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    let eSub : Fin (k - 1) ≃ {j : Fin k // j ≠ i₀} := (Fintype.equivFinOfCardEq hcard_sub).symm
    let rot (a : Fin (k - 1)) : Equiv.Perm (Fin (k - 1)) :=
      { toFun := fun x ↦ ⟨(x.1 + a.1) % (k - 1), Nat.mod_lt _ (by omega)⟩
        invFun := fun x ↦ ⟨(x.1 + (k - 1 - a.1)) % (k - 1), Nat.mod_lt _ (by omega)⟩
        left_inv := fun x ↦ Fin.ext <| by
          dsimp only; have hx := x.isLt; have ha := a.isLt
          rw [Nat.mod_add_mod, show x.1 + a.1 + (k - 1 - a.1) = x.1 + (k - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        right_inv := fun x ↦ Fin.ext <| by
          dsimp only; have hx := x.isLt; have ha := a.isLt
          rw [Nat.mod_add_mod, show x.1 + (k - 1 - a.1) + a.1 = x.1 + (k - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hx] }
    let τ (a : Fin (k - 1)) : Equiv.Perm (Fin k) :=
      { toFun := fun j ↦ if h : j = i₀ then i₀ else (eSub (rot a (eSub.symm ⟨j, h⟩))).1
        invFun := fun j ↦ if h : j = i₀ then i₀ else (eSub ((rot a).symm (eSub.symm ⟨j, h⟩))).1
        left_inv := fun j ↦ by
          by_cases h : j = i₀
          · simp [h]
          · simp [h, (eSub _).2]
        right_inv := fun j ↦ by
          by_cases h : j = i₀
          · simp [h]
          · simp [h, (eSub _).2] }
    have hτ_sum : ∀ j : Fin k, ∑ a : Fin (k - 1), sizes (τ a j) = sizes' j := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [τ, sizes', b₀]
      · simp only [sizes', hj, ↓reduceIte]
        set x := eSub.symm ⟨j, hj⟩
        have hbij : ∑ a : Fin (k - 1), sizes (τ a j) = ∑ y : Fin (k - 1), sizes (eSub y).1 :=
          Fintype.sum_equiv (rot x) _ _ fun a ↦ by
            change sizes (if h : j = i₀ then i₀ else (eSub (rot a (eSub.symm ⟨j, h⟩))).1) = _
            rw [dite_eq_right hj]
            exact congrArg (fun y ↦ sizes (eSub y).1)
              (Fin.ext (congrArg (· % (k - 1)) (Nat.add_comm x.1 a.1)))
        rw [hbij, Fintype.sum_equiv eSub (fun y ↦ sizes (eSub y).1)
          (fun p ↦ sizes p.1) (fun _ ↦ rfl)]
        have hsub : ∑ p : {l : Fin k // l ≠ i₀}, sizes p.1 = ∑ l ∈ Finset.univ.erase i₀, sizes l :=
          Finset.sum_nbij (fun p ↦ p.1) (fun p _ ↦ mem_erase.mpr ⟨p.2, mem_univ _⟩)
            (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
            (fun l hl ↦ ⟨⟨l, (mem_erase.mp hl).1⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [hsub]; have := Finset.add_sum_erase Finset.univ sizes (mem_univ i₀); omega
    have hb' : H.IsBottlegraph sizes' := by
      refine isBottlegraph_iff.mpr ⟨hk1, hpos', fun σ ↦ ?_⟩
      choose t_fn ht_pos ht_til using fun a : Fin (k - 1) ↦ hbot (σ.trans (τ a))
      set T : ℕ := ∏ a : Fin (k - 1), t_fn a
      refine ⟨T, Finset.one_le_prod fun a _ ↦ ht_pos a, ?_⟩
      refine hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
        (s₁ := fun i ↦ ∑ a : Fin (k - 1), T * sizes ((σ.trans (τ a)) i))
        (fun i ↦ by rw [← Finset.mul_sum, ← hτ_sum (σ i)]; rfl) ?_
      refine hasPerfectOrderedTiling_orderedCompleteMultipartite_sum Finset.univ
        (fun a i ↦ T * sizes ((σ.trans (τ a)) i)) fun a _ ↦ ?_
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t_fn (mem_univ a)
      exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
        (fun i ↦ by dsimp only [T]; rw [hq]; ring)
        (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul q (ht_til a))
    exact ⟨sizes', m, i₀, hb', hcr_eq, hm_pos, by simp [sizes', hle_m],
      fun i hi ↦ by simp [sizes', hi]⟩

/-- Equivalence at proportion `1`: the ordered critical chromatic number equals the
`1`-proportional ordered critical chromatic number, `χ_cr^*(H) = χ_cr^*(1, H)`. -/
theorem orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one {h : ℕ}
    (H : SimpleGraph (Fin h)) :
    H.orderedCriticalChromaticNumber = orderedPropCriticalChromaticNumber H 1 := by
  rw [orderedCriticalChromaticNumber_def, orderedPropCriticalChromaticNumber_def]
  congr 1; ext c
  refine ⟨fun ⟨k, sizes, hb, hEq⟩ ↦ ?_,
    fun ⟨k, sizes, h1, hEq⟩ ↦ ⟨k, sizes, h1.isBottlegraph_of_one, hEq⟩⟩
  obtain ⟨sizes', m, i₀, hb', hcr', _, hi₀_le, hrest⟩ := exists_bottlegraph_canonical_shape hb
  obtain ⟨T, hT, htil⟩ := hb'.exists_uniform_blowup
  have hpos' := (isBottlegraph_iff.mp hb').2.1
  have hk1' := (isBottlegraph_iff.mp hb').1
  refine ⟨k, fun i ↦ T * sizes' i,
    isXBottlegraph_iff.mpr ⟨hk1', fun i ↦ Nat.mul_pos hT (hpos' i),
      ⟨T * m, i₀, Nat.mul_le_mul_left T hi₀_le, fun i hi ↦ congrArg (T * ·) (hrest i hi)⟩,
      fun σ ↦ (htil σ).hasPropOrderedTiling_one⟩, ?_⟩
  rw [hEq, ← hcr', criticalChromaticNumber_congr (completeMultipartiteGraph_blowup_iso sizes' T),
    criticalChromaticNumber_uniformBlowup _ hT]

end CanonicalBottlegraphs

end Papers.arxiv_2112_02909
