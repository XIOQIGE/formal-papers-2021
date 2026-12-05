module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Bottlegraphs
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph
public import PaperLib.Combinatorics.OrderedGraph.Tiling

import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosTiling
import PaperLib.Combinatorics.OrderedGraph.IntervalColoring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered Komlós Theorem and Subset-Ordering Lemma (Section 1.4 & Section 12)

This module formalizes Section 1.4 (Theorem 1.12, lines 433–438) and
Section 12 (`\label{sec:ok}`, Lemma 12.1 `\label{ordertrick}` and proof of Theorem 1.12, lines
1954–2001) of Andrea Freschi and Andrew Treglown (*Dirac-type results for tilings and coverings
in ordered graphs*, `arXiv:2112.02909`, `main.tex`), all proved
under standard Lean axioms:

1. **Subset-ordering lemma** (`exists_ordered_subsets_disjoint`, Lemma 12.1 /
   `\label{ordertrick}`): from any `k ≥ 2` pairwise-disjoint subsets `A i ⊆ Fin n`, one can
   extract ordered subsets `S i ⊆ A i` of sizes `#(S i) ≥ #(A i) / k`.
2. **Proportional ordered tilings from `x`-bottlegraphs**
   (`exists_propOrderedTiling_of_isXBottlegraph`): given an `x`-bottlegraph `B` of `H`, applying
   `SimpleGraph.komlos_tiling` to a uniform blow-up `B(t)` and iterating Lemma 12.1 inside each
   copy of `B(t)` yields a `((y - η) * x)`-proportional ordered `H`-tiling whenever
   `δ(G) ≥ (1 - 1 / χ_cr(B)) * n`.
3. **Ordered Komlós tiling theorem** (`ordered_komlos_tiling`, `ordered_komlos_tiling_of_eq_bot`,
   Theorem 1.12 / `\label{OrderedKomlos}`): for `2 ≤ H.intervalChromaticNumber` and `x ∈ (0, 1)`,
   `δ(G) ≥ (1 - 1 / χ_cr^*(x, H) + η) * n` forces an `(x, H)`-tiling via greedy Pach–Tardos copy
   extraction (`SimpleGraph.exists_orderedCopy_of_minDegree_ge`) and bottlegraph tiling on the
   remaining subgraph, together with the unconditional edgeless case `H = ⊥`.

## Main declarations

* `exists_ordered_subsets_disjoint`
* `exists_propOrderedTiling_of_isXBottlegraph`
* `ordered_komlos_tiling`
* `ordered_komlos_tiling_of_eq_bot`

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
* Section 1.4, Theorem 1.12 (`\label{OrderedKomlos}`, lines 433–438):
  `ordered_komlos_tiling`, `ordered_komlos_tiling_of_eq_bot`.
* Section 12 (`\label{sec:ok}`, lines 1954–2001):
  Lemma 12.1 (`\label{ordertrick}`, lines 1957–1963) as `exists_ordered_subsets_disjoint`, and
  the proof of Theorem 1.12 via `exists_propOrderedTiling_of_isXBottlegraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_02909

open Finset Function SimpleGraph
open PaperLib.SimpleGraph (uniformBlowup uniformBlowup_adj chromaticNumber_uniformBlowup)

/-! ### 1. Ordered-tiling helpers and Lemma 12.1 -/

section OrderedTilingHelpers

private lemma isOrderedTiling_union {W V : Type*} [Preorder W] [Preorder V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} {ℳ₁ ℳ₂ : Finset (Finset V)}
    (h₁ : H.IsOrderedTiling G ℳ₁) (h₂ : H.IsOrderedTiling G ℳ₂)
    (hdisj : Disjoint (ℳ₁.biUnion id) (ℳ₂.biUnion id)) :
    H.IsOrderedTiling G (ℳ₁ ∪ ℳ₂) ∧
      #((ℳ₁ ∪ ℳ₂).biUnion id) = #(ℳ₁.biUnion id) + #(ℳ₂.biUnion id) := by
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun S hS ↦ ?_⟩, ?_⟩
  · rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_union.mp hB with hB₁ | hB₂
    · exact (isOrderedTiling_iff.mp h₁).1 hA₁ hB₁ hne
    · exact hdisj.mono (subset_biUnion_of_mem id hA₁) (subset_biUnion_of_mem id hB₂)
    · exact (hdisj.mono (subset_biUnion_of_mem id hB₁) (subset_biUnion_of_mem id hA₂)).symm
    · exact (isOrderedTiling_iff.mp h₂).1 hA₂ hB₂ hne
  · exact (mem_union.mp hS).elim
      ((isOrderedTiling_iff.mp h₁).2 S) ((isOrderedTiling_iff.mp h₂).2 S)
  · rw [Finset.union_biUnion, card_union_of_disjoint hdisj]

private lemma isOrderedTiling_biUnion {ι W V : Type*} [Preorder W] [Preorder V]
    [DecidableEq V] {H : SimpleGraph W} {G : SimpleGraph V} (I : Finset ι)
    (F : ι → Finset (Finset V)) (htil : ∀ a ∈ I, H.IsOrderedTiling G (F a))
    (hdisj : (I : Set ι).PairwiseDisjoint fun a ↦ (F a).biUnion id) :
    H.IsOrderedTiling G (I.biUnion F) ∧
      (I.biUnion F).biUnion id = I.biUnion (fun a ↦ (F a).biUnion id) ∧
      #((I.biUnion F).biUnion id) = ∑ a ∈ I, #((F a).biUnion id) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨isOrderedTiling_empty H G, by simp, by simp⟩
  | @insert a J ha ih =>
    obtain ⟨hJ_til, hJ_eq, hJ_card⟩ := ih (fun b hb ↦ htil b (mem_insert_of_mem hb))
      (hdisj.subset (coe_subset.mpr (subset_insert a J)))
    have ha_disj : Disjoint ((F a).biUnion id) ((J.biUnion F).biUnion id) := by
      rw [hJ_eq, disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (mem_insert_self a J) (mem_insert_of_mem hb) fun hEq ↦ ha (hEq ▸ hb)
    obtain ⟨hU_til, hU_card⟩ :=
      isOrderedTiling_union (htil a (mem_insert_self a J)) hJ_til ha_disj
    rw [biUnion_insert]
    exact ⟨hU_til, by rw [Finset.union_biUnion, hJ_eq, biUnion_insert],
      by rw [hU_card, hJ_card, sum_insert ha]⟩

private lemma isOrderedTiling_map_orderedCopy {W V₁ V₂ : Type*} [Preorder W] [Preorder V₁]
    [Preorder V₂] [DecidableEq V₁] [DecidableEq V₂] {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (g : OrderedCopy G₁ G₂) {ℳ : Finset (Finset V₁)}
    (hℳ : H.IsOrderedTiling G₁ ℳ) :
    H.IsOrderedTiling G₂ (ℳ.image (Finset.image g)) ∧
      (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g ∧
      #((ℳ.image (Finset.image g)).biUnion id) = #(ℳ.biUnion id) := by
  rcases isOrderedTiling_iff.mp hℳ with ⟨hdisj, hcopy⟩
  have hbi : (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g := by
    ext v; simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦
        let ⟨x, hx, hEq⟩ := mem_image.mp hv; ⟨x, ⟨S, hS, hx⟩, hEq⟩,
      fun ⟨x, ⟨S, hS, hx⟩, hEq⟩ ↦ ⟨S.image g, ⟨S, hS, rfl⟩, mem_image.mpr ⟨x, hx, hEq⟩⟩⟩
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩,
    hbi, by rw [hbi, card_image_of_injective _ g.injective]⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨x, hx, rfl⟩; rcases mem_image.mp hv₂ with ⟨y, hy, hEq⟩
    exact Finset.disjoint_left.mp
      (hdisj hS hT fun hST ↦ hne (hST ▸ rfl)) hx (g.injective hEq ▸ hy)
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hcopy S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨g.comp f, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.comp_apply, coe_image, Set.mem_image, mem_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨f w, mem_coe.mp (hf ▸ Set.mem_range_self w), hw⟩,
      fun ⟨x, hx, hgx⟩ ↦ let ⟨w, hw⟩ := hf.symm ▸ mem_coe.mpr hx; ⟨w, hw ▸ hgx⟩⟩

private def orderedCopyComapOrderEmb {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    OrderedCopy (G.comap (U.orderEmbOfFin rfl)) G :=
  OrderedCopy.ofStrictMono (U.orderEmbOfFin rfl) (U.orderEmbOfFin rfl).strictMono fun h ↦ h

private lemma image_univ_orderedCopyComapOrderEmb {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) :
    Finset.univ.image (orderedCopyComapOrderEmb G U) = U :=
  Finset.image_orderEmbOfFin_univ U rfl

private lemma minDegree_comap_orderEmbOfFin_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {U : Finset (Fin n)} (hU : U.Nonempty) :
    (G.minDegree : ℝ) - ((n : ℝ) - (#U : ℝ)) ≤
      ((G.comap (U.orderEmbOfFin rfl)).minDegree : ℝ) := by
  let emb := U.orderEmbOfFin rfl
  let G' : SimpleGraph (Fin #U) := G.comap emb
  have hne : Nonempty (Fin #U) := Fin.pos_iff_nonempty.mp hU.card_pos
  obtain ⟨i₀, hi₀⟩ := G'.exists_minimal_degree_vertex
  let v₀ : Fin n := emb i₀
  have hsub : G.neighborFinset v₀ ⊆ (G'.neighborFinset i₀).map emb.toEmbedding ∪ Uᶜ :=
    fun w hw ↦ by
      rw [mem_union, mem_compl]
      by_cases hwU : w ∈ U
      · have hw_rng : w ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
        rcases hw_rng with ⟨j, rfl⟩
        exact Or.inl (mem_map.mpr ⟨j, (G'.mem_neighborFinset i₀ j).mpr
          ((G.mem_neighborFinset v₀ (emb j)).mp hw), rfl⟩)
      · exact Or.inr hwU
  have hdeg_le : G.degree v₀ ≤ G'.degree i₀ + (n - #U) := by
    calc G.degree v₀ = #(G.neighborFinset v₀) := (G.card_neighborFinset_eq_degree v₀).symm
      _ ≤ #((G'.neighborFinset i₀).map emb.toEmbedding) + #Uᶜ :=
        (card_le_card hsub).trans (card_union_le _ _)
      _ = G'.degree i₀ + (n - #U) := by
        rw [card_map, G'.card_neighborFinset_eq_degree i₀, card_compl, Fintype.card_fin]
  have hmin_nat : G.minDegree ≤ G'.minDegree + (n - #U) :=
    hi₀ ▸ (G.minDegree_le_degree v₀).trans hdeg_le
  have hU_le : #U ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  have hcast : (G.minDegree : ℝ) ≤ (G'.minDegree : ℝ) + ((n : ℝ) - (#U : ℝ)) := by
    rw [← Nat.cast_sub hU_le, ← Nat.cast_add]; exact Nat.cast_le.mpr hmin_nat
  linarith

/-- Subset-ordering lemma of Balogh–Li–Treglown: for `2 ≤ k` and pairwise-disjoint subsets
`A : Fin k → Finset (Fin n)`, there exist pairwise-disjoint subsets `S i ⊆ A i` and a permutation
`σ : Equiv.Perm (Fin k)` with `#(A i) / k ≤ #(S i)` and `σ i < σ j → ∀ u ∈ S i, ∀ v ∈ S j, u < v`.
-/
theorem exists_ordered_subsets_disjoint {n k : ℕ} (hk : 2 ≤ k)
    {A : Fin k → Finset (Fin n)} (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    ∃ (S : Fin k → Finset (Fin n)) (σ : Equiv.Perm (Fin k)),
      (∀ i : Fin k, S i ⊆ A i) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin k, #(A i) / k ≤ #(S i)) ∧
      (∀ i j : Fin k, σ i < σ j → ∀ u ∈ S i, ∀ v ∈ S j, u < v) := by
  obtain ⟨S, σ, hsub, hcard, hord⟩ :=
    exists_ordered_subsets_of_finset_family (Nat.one_le_of_lt hk) A
  exact ⟨S, σ, hsub, fun i j hij ↦ (hdisj hij).mono (hsub i) (hsub j), hcard, hord⟩

end OrderedTilingHelpers

/-! ### 2. Proportional ordered tilings from `x`-bottlegraphs -/

section XBottlegraphTiling

private def blowupCongrIso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) (t : ℕ) : uniformBlowup G₁ t ≃g uniformBlowup G₂ t where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (Fin t))
  map_rel_iff' := by simp [uniformBlowup_adj, e.map_rel_iff]

private lemma orderedCopy_orderedCompleteMultipartite_of_sets {k n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin k → ℕ) (V : Fin k → Finset (Fin n)) (hcard : ∀ j : Fin k, #(V j) = s j)
    (hord : ∀ i j : Fin k, i < j → ∀ u ∈ V i, ∀ v ∈ V j, u < v)
    (hadj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, G.Adj u v) :
    ∃ f : OrderedCopy (orderedCompleteMultipartite s) G,
      Finset.univ.image f = Finset.univ.biUnion V := by
  let emb : Fin (∑ j : Fin k, s j) → Fin n := fun w ↦
    let p := (intervalSigmaEquiv s).symm w; (V p.1).orderEmbOfFin (hcard p.1) p.2
  have hemb_mem : ∀ w, emb w ∈ V (intervalPart s w) := fun w ↦
    Finset.orderEmbOfFin_mem (V (intervalPart s w)) (hcard _) _
  have hemb_mono : StrictMono emb := fun u v huv ↦ by
    rcases eq_or_lt_of_le (monotone_intervalPart s huv.le) with hEq | hlt
    · have hpu := (intervalPart_eq_iff s u (intervalPart s u)).mp rfl
      have hpv := (intervalPart_eq_iff s v (intervalPart s v)).mp rfl
      have hidx_lt :
          ((intervalSigmaEquiv s).symm u).2.1 < ((intervalSigmaEquiv s).symm v).2.1 := by
        change u.1 - intervalPrefixSum s (intervalPart s u) <
          v.1 - intervalPrefixSum s (intervalPart s v)
        have : u.1 < v.1 := huv; rw [hEq] at hpu ⊢; omega
      have hcast : ∀ {i j : Fin k} (hij : i = j) (a : Fin (s i)),
          (V i).orderEmbOfFin (hcard i) a =
            (V j).orderEmbOfFin (hcard j) ⟨a.1, hij ▸ a.isLt⟩ := by rintro i _ rfl _; rfl
      have hEq_fst : ((intervalSigmaEquiv s).symm u).1 = ((intervalSigmaEquiv s).symm v).1 := by
        simpa using hEq
      dsimp only [emb]; rw [hcast hEq_fst ((intervalSigmaEquiv s).symm u).2]
      exact ((V ((intervalSigmaEquiv s).symm v).1).orderEmbOfFin (hcard _)).strictMono
        (Fin.lt_def.mpr hidx_lt)
    · exact hord _ _ hlt (emb u) (hemb_mem u) (emb v) (hemb_mem v)
  let f : OrderedCopy (orderedCompleteMultipartite s) G :=
    OrderedCopy.ofStrictMono emb hemb_mono fun {u v} h ↦
      hadj _ _ ((orderedCompleteMultipartite_adj s).mp h)
        (emb u) (hemb_mem u) (emb v) (hemb_mem v)
  refine ⟨f, ?_⟩
  ext x; simp only [mem_image, mem_univ, true_and, mem_biUnion, f, OrderedCopy.ofStrictMono_apply]
  refine ⟨fun ⟨w, hwx⟩ ↦ hwx ▸ ⟨intervalPart s w, hemb_mem w⟩, fun ⟨j, hxj⟩ ↦ ?_⟩
  have hx_rng : x ∈ Set.range ((V j).orderEmbOfFin (hcard j)) := by
    rwa [Finset.range_orderEmbOfFin]
  rcases hx_rng with ⟨a, rfl⟩
  exact ⟨intervalSigmaEquiv s ⟨j, a⟩, by dsimp only [emb]; rw [Equiv.symm_apply_apply]⟩

private lemma extract_one_xBottlegraph_step {h k n : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    {sizes : Fin k → ℕ} (hk2 : 2 ≤ k) (hb : IsXBottlegraph H x sizes)
    {G : SimpleGraph (Fin n)} (A : Fin k → Finset (Fin n))
    (hadj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    (hcard : ∀ i : Fin k, k * sizes i ≤ #(A i)) :
    ∃ (S : Fin k → Finset (Fin n)) (ℳ : Finset (Finset (Fin n))),
      (∀ i : Fin k, S i ⊆ A i) ∧
      (∀ i : Fin k, #(S i) = sizes i) ∧
      H.IsOrderedTiling G ℳ ∧
      ℳ.biUnion id ⊆ Finset.univ.biUnion S ∧
      x * (∑ i : Fin k, (sizes i : ℝ)) ≤ (#(ℳ.biUnion id) : ℝ) := by
  classical
  rcases isXBottlegraph_iff.mp hb with ⟨hk1, _, _, hbot⟩
  have hA_disj : Pairwise fun i j : Fin k ↦ Disjoint (A i) (A j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦
      G.loopless.irrefl v (hadj i j hij v hvi v hvj)
  obtain ⟨S₀, σ, hS₀_sub, -, hS₀_card, hS₀_ord⟩ :=
    exists_ordered_subsets_disjoint hk2 hA_disj
  have hS₀_ge : ∀ i : Fin k, sizes i ≤ #(S₀ i) := fun i ↦ by
    have hdiv : sizes i ≤ #(A i) / k :=
      (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact hcard i)
    exact hdiv.trans (hS₀_card i)
  let S : Fin k → Finset (Fin n) := fun i ↦ (exists_subset_card_eq (hS₀_ge i)).choose
  have hS_sub_S₀ : ∀ i, S i ⊆ S₀ i := fun i ↦ (exists_subset_card_eq (hS₀_ge i)).choose_spec.1
  have hS_card : ∀ i, #(S i) = sizes i := fun i ↦ (exists_subset_card_eq (hS₀_ge i)).choose_spec.2
  have hS_sub : ∀ i : Fin k, S i ⊆ A i := fun i ↦ (hS_sub_S₀ i).trans (hS₀_sub i)
  let V : Fin k → Finset (Fin n) := fun j ↦ S (σ.symm j)
  obtain ⟨fB, hfB_img⟩ := orderedCopy_orderedCompleteMultipartite_of_sets G
    (fun j ↦ sizes (σ.symm j)) V (fun j ↦ hS_card (σ.symm j))
    (fun i j hij u hu v hv ↦ hS₀_ord (σ.symm i) (σ.symm j) (by simpa using hij)
      u (hS_sub_S₀ _ hu) v (hS_sub_S₀ _ hv))
    (fun i j hij u hu v hv ↦ hadj (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
      u (hS_sub _ hu) v (hS_sub _ hv))
  obtain ⟨ℳ₀, hℳ₀_til, hℳ₀_cov⟩ := hasPropOrderedTiling_iff.mp (hbot σ.symm)
  obtain ⟨hℳ_til, hℳ_bi, hℳ_card⟩ := isOrderedTiling_map_orderedCopy fB hℳ₀_til
  refine ⟨S, ℳ₀.image (Finset.image fB), hS_sub, hS_card, hℳ_til, ?_, ?_⟩
  · have hV_eq : Finset.univ.biUnion V = Finset.univ.biUnion S := by
      ext v; simp only [mem_biUnion, mem_univ, true_and, V]
      exact ⟨fun ⟨j, hv⟩ ↦ ⟨σ.symm j, hv⟩, fun ⟨i, hv⟩ ↦ ⟨σ i, by simpa using hv⟩⟩
    exact hℳ_bi.subset.trans
      ((image_subset_image (subset_univ _)).trans_eq (hfB_img.trans hV_eq))
  · rw [hℳ_card]; rw [Fintype.card_fin, Nat.cast_sum] at hℳ₀_cov
    rwa [Fintype.sum_equiv σ.symm (fun j ↦ (sizes (σ.symm j) : ℝ)) (fun i ↦ (sizes i : ℝ))
      fun _ ↦ rfl] at hℳ₀_cov

private lemma extract_many_xBottlegraph_steps {h k n : ℕ} {H : SimpleGraph (Fin h)} {x : ℝ}
    {sizes : Fin k → ℕ} (hk2 : 2 ≤ k) (hb : IsXBottlegraph H x sizes)
    {G : SimpleGraph (Fin n)} (q : ℕ) (A : Fin k → Finset (Fin n))
    (hadj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    (hcard : ∀ i : Fin k, (q + (k - 1)) * sizes i ≤ #(A i)) :
    ∃ ℳ : Finset (Finset (Fin n)), H.IsOrderedTiling G ℳ ∧
      ℳ.biUnion id ⊆ Finset.univ.biUnion A ∧
      (q : ℝ) * (x * ∑ i : Fin k, (sizes i : ℝ)) ≤ (#(ℳ.biUnion id) : ℝ) := by
  classical
  induction q generalizing A with
  | zero => exact ⟨∅, isOrderedTiling_empty H G, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨S, ℳ₁, hS_sub, hS_card, hℳ₁_til, hℳ₁_sub, hℳ₁_cov⟩ :=
      extract_one_xBottlegraph_step hk2 hb A hadj fun i ↦
        (Nat.mul_le_mul_right _ (by omega : k ≤ q + 1 + (k - 1))).trans (hcard i)
    let A' : Fin k → Finset (Fin n) := fun i ↦ A i \ S i
    have hA'_card : ∀ i : Fin k, (q + (k - 1)) * sizes i ≤ #(A' i) := fun i ↦ by
      dsimp only [A']; rw [card_sdiff_of_subset (hS_sub i), hS_card i]
      have h1 := hcard i
      rw [show q + 1 + (k - 1) = (q + (k - 1)) + 1 by omega, Nat.add_one_mul] at h1; omega
    obtain ⟨ℳ₂, hℳ₂_til, hℳ₂_sub, hℳ₂_cov⟩ := ih A'
      (fun i j hij u hu v hv ↦ hadj i j hij u (sdiff_subset hu) v (sdiff_subset hv)) hA'_card
    have hSA'_disj : Disjoint (Finset.univ.biUnion S) (Finset.univ.biUnion A') := by
      refine Finset.disjoint_left.mpr fun v hvS hvA' ↦ ?_
      rcases mem_biUnion.mp hvS with ⟨i, -, hvi⟩; rcases mem_biUnion.mp hvA' with ⟨j, -, hvj⟩
      by_cases hij : i = j
      · subst hij; exact (mem_sdiff.mp hvj).2 hvi
      · exact G.loopless.irrefl v (hadj i j hij v (hS_sub i hvi) v (sdiff_subset hvj))
    obtain ⟨hU_til, hU_card⟩ := isOrderedTiling_union hℳ₁_til hℳ₂_til
      (hSA'_disj.mono hℳ₁_sub hℳ₂_sub)
    refine ⟨ℳ₁ ∪ ℳ₂, hU_til, Finset.union_biUnion.subset.trans (union_subset
      (hℳ₁_sub.trans (biUnion_mono fun i _ ↦ hS_sub i))
      (hℳ₂_sub.trans (biUnion_mono fun i _ ↦ sdiff_subset))), ?_⟩
    rw [hU_card, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

/-- **Proportional ordered tilings from `x`-bottlegraphs.** Let `H` be an ordered graph on `Fin h`
with `2 ≤ H.intervalChromaticNumber`, let `0 < x`, and let `sizes : Fin k → ℕ` be an
`x`-bottlegraph of `H`. For any `y ∈ (0, 1)` and `η > 0`, every sufficiently large ordered graph
`G` on `Fin n` with minimum degree at least `(1 - 1 / χ_cr(B)) * n` admits a proportional ordered
`H`-tiling covering at least `((y - η) * x) * n` vertices. -/
theorem exists_propOrderedTiling_of_isXBottlegraph {h k : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ} (hx0 : 0 < x)
    {sizes : Fin k → ℕ} (hb : IsXBottlegraph H x sizes)
    {y η : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / (completeMultipartiteGraph
        (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber) * (n : ℝ) ≤
        (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G ((y - η) * x) := by
  classical
  by_cases hηy : y ≤ η
  · refine ⟨0, fun n _ G _ _ ↦ hasPropOrderedTiling_iff.mpr ⟨∅, isOrderedTiling_empty H G, ?_⟩⟩
    simp only [biUnion_empty, card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le)
      (Nat.cast_nonneg _)
  push Not at hηy
  rcases isXBottlegraph_iff.mp hb with ⟨hk1, hpos, -, -⟩
  have hk2 : 2 ≤ k := hχ.trans (hb.intervalChromaticNumber_le hx0)
  set b : ℕ := ∑ i : Fin k, sizes i; let i₀ : Fin k := ⟨0, hk1⟩
  have hb_pos : 1 ≤ b :=
    lt_of_lt_of_le (hpos i₀) (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
  set t : ℕ := max k (⌈2 * (k : ℝ) / η⌉₊ + 1)
  have ht_ge_k : k ≤ t := le_max_left _ _; have ht1 : 1 ≤ t := hk1.trans ht_ge_k
  have hkt_le : (k : ℝ) / (t : ℝ) ≤ η / 2 := by
    have hceil : 2 * (k : ℝ) / η ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ (by exact_mod_cast ht1 : (0 : ℝ) < (t : ℝ))]
    linarith [(div_le_iff₀ hη).mp hceil]
  let B := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))
  let Bt : SimpleGraph (Fin (b * t)) := orderedBlowup (orderedCompleteMultipartite sizes) t
  let eBt : Bt ≃g uniformBlowup B t :=
    (orderedBlowupIsoUniformBlowup (orderedCompleteMultipartite sizes) t).trans
      (blowupCongrIso (orderedCompleteMultipartiteIso sizes) t)
  have hBt_χ : 2 ≤ Bt.chromaticNumber.toNat := by
    rw [chromaticNumber_congr eBt, chromaticNumber_uniformBlowup B ht1,
      chromaticNumber_toNat_completeMultipartite sizes hpos]; exact hk2
  have hBt_cr : Bt.criticalChromaticNumber = B.criticalChromaticNumber := by
    rw [criticalChromaticNumber_congr eBt, criticalChromaticNumber_uniformBlowup B ht1]
  obtain ⟨n₀, hn₀⟩ := komlos_tiling (Nat.mul_pos hb_pos ht1) Bt hBt_χ hy0 hy1 (half_pos hη)
  refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
  have hthresh : Bt.komlosThreshold y ≤ 1 - 1 / B.criticalChromaticNumber :=
    hBt_cr ▸ Bt.komlosThreshold_le_one_sub_inv_criticalChromaticNumber hBt_χ hy1.le
  obtain ⟨ℬ, hℬ_disj, hℬ_copy, hℬ_cov⟩ :=
    hn₀ n hn G ((mul_le_mul_of_nonneg_right hthresh (Nat.cast_nonneg n)).trans hdeg)
  have hper_T : ∀ T ∈ ℬ, ∃ ℳ_T : Finset (Finset (Fin n)),
      H.IsOrderedTiling G ℳ_T ∧ ℳ_T.biUnion id ⊆ T ∧
      (1 - (k : ℝ) / (t : ℝ)) * x * (#T : ℝ) ≤ (#(ℳ_T.biUnion id) : ℝ) := fun T hT ↦ by
    obtain ⟨g₀, hg₀_rng⟩ := hℬ_copy T hT
    let g : (uniformBlowup B t).Copy G := g₀.comp eBt.symm.toCopy
    let A : Fin k → Finset (Fin n) := fun i ↦
      (Finset.univ : Finset (Fin (sizes i) × Fin t)).image fun p ↦ g (⟨i, p.1⟩, p.2)
    have hA_sub : Finset.univ.biUnion A ⊆ T := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨i, -, hvi⟩; rcases mem_image.mp hvi with ⟨p, -, rfl⟩
      exact mem_coe.mp (hg₀_rng ▸ Set.mem_range_self (eBt.symm _))
    have hA_adj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v :=
      fun i j hij u hu v hv ↦ by
        rcases mem_image.mp hu with ⟨p₁, -, rfl⟩; rcases mem_image.mp hv with ⟨p₂, -, rfl⟩
        exact g.toHom.map_adj (by simpa [uniformBlowup_adj, B] using hij)
    have hA_card : ∀ i : Fin k, ((t - k) + (k - 1)) * sizes i ≤ #(A i) := fun i ↦ by
      have hinj : Injective (fun p : Fin (sizes i) × Fin t ↦ g (⟨i, p.1⟩, p.2)) :=
        fun p₁ p₂ hEq ↦
          Prod.ext (eq_of_heq (Sigma.ext_iff.mp (Prod.mk.inj (g.injective hEq)).1).2)
            (Prod.mk.inj (g.injective hEq)).2
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm (sizes i) t]
      exact Nat.mul_le_mul_right (sizes i) (by omega)
    obtain ⟨ℳ_T, hℳ_T_til, hℳ_T_sub, hℳ_T_cov⟩ :=
      extract_many_xBottlegraph_steps hk2 hb (t - k) A hA_adj hA_card
    have hT_card : #T = b * t := (SpansCopy.card_eq ⟨g₀, hg₀_rng⟩).trans (Fintype.card_fin _)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hfactor : (1 - (k : ℝ) / (t : ℝ)) * x * (#T : ℝ) =
        ((t - k : ℕ) : ℝ) * (x * ∑ i : Fin k, (sizes i : ℝ)) := by
      rw [hT_card, Nat.cast_mul, Nat.cast_sub ht_ge_k,
        show (b : ℝ) = ∑ i : Fin k, (sizes i : ℝ) by simp [b]]
      field_simp [ht_pos.ne']
    exact ⟨ℳ_T, hℳ_T_til, hℳ_T_sub.trans hA_sub, hfactor ▸ hℳ_T_cov⟩
  choose F hF_til hF_sub hF_cov using fun T : {T // T ∈ ℬ} ↦ hper_T T.1 T.2
  let F' : Finset (Fin n) → Finset (Finset (Fin n)) :=
    fun T ↦ if hT : T ∈ ℬ then F ⟨T, hT⟩ else ∅
  have hF'_til : ∀ T ∈ ℬ, H.IsOrderedTiling G (F' T) := fun T hT ↦ by
    dsimp only [F']; rw [dite_eq_left hT]; exact hF_til ⟨T, hT⟩
  have hF'_sub : ∀ T ∈ ℬ, (F' T).biUnion id ⊆ T := fun T hT ↦ by
    dsimp only [F']; rw [dite_eq_left hT]; exact hF_sub ⟨T, hT⟩
  have hF'_disj : (ℬ : Set (Finset (Fin n))).PairwiseDisjoint fun T ↦ (F' T).biUnion id :=
    fun T₁ hT₁ T₂ hT₂ hne ↦ (hℬ_disj hT₁ hT₂ hne).mono (hF'_sub T₁ hT₁) (hF'_sub T₂ hT₂)
  obtain ⟨hM_til, -, hM_card⟩ := isOrderedTiling_biUnion ℬ F' hF'_til hF'_disj
  refine hasPropOrderedTiling_iff.mpr ⟨ℬ.biUnion F', hM_til, ?_⟩
  rw [Fintype.card_fin, hM_card, Nat.cast_sum]
  have hsum_ge : (1 - (k : ℝ) / (t : ℝ)) * x * (#(ℬ.biUnion id) : ℝ) ≤
      ∑ T ∈ ℬ, (#((F' T).biUnion id) : ℝ) := by
    rw [card_biUnion hℬ_disj, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun T hT ↦ ?_
    dsimp only [F']; rw [dite_eq_left hT]; exact hF_cov ⟨T, hT⟩
  have hstep1 : (1 - η / 2) * x * ((y - η / 2) * (n : ℝ)) ≤
      (1 - (k : ℝ) / (t : ℝ)) * x * (#(ℬ.biUnion id) : ℝ) :=
    (mul_le_mul_of_nonneg_left hℬ_cov (mul_nonneg (by linarith) hx0.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0.le)
        (Nat.cast_nonneg _))
  have hstep2 : (y - η) * x * (n : ℝ) ≤ (1 - η / 2) * x * ((y - η / 2) * (n : ℝ)) := by
    have hquad : y - η ≤ (1 - η / 2) * (y - η / 2) := by nlinarith
    calc (y - η) * x * (n : ℝ)
        ≤ ((1 - η / 2) * (y - η / 2)) * x * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hquad hx0.le) (Nat.cast_nonneg _)
      _ = (1 - η / 2) * x * ((y - η / 2) * (n : ℝ)) := by ring
  exact hstep2.trans (hstep1.trans hsum_ge)

end XBottlegraphTiling

/-! ### 3. Ordered Komlós tiling theorem (Theorem 1.12) -/

section OrderedKomlos

private lemma extract_greedy_ordered_copies {h n : ℕ} {H : SimpleGraph (Fin h)}
    {η : ℝ} {n_PT : ℕ}
    (hPT : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj],
      n_PT ≤ m → (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (m : ℝ) ≤
        (G'.minDegree : ℝ) → H ⊑ₒ G')
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (q : ℕ)
    (hdeg_rem : ∀ j < q, max n_PT 1 ≤ n - j * h ∧
      (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * ((n - j * h : ℕ) : ℝ) ≤
        (G.minDegree : ℝ) - ((j * h : ℕ) : ℝ)) :
    ∃ W : Finset (Fin n), #W = q * h ∧ H.HasPerfectOrderedTilingOn G W := by
  classical
  induction q with
  | zero => exact ⟨∅, by simp, HasPerfectOrderedTilingOn.empty H G⟩
  | succ q ih =>
    obtain ⟨W₀, hW₀_card, hW₀_til⟩ := ih fun j hj ↦ hdeg_rem j (Nat.lt_succ_of_lt hj)
    obtain ⟨hm_ge, hδ_ge⟩ := hdeg_rem q (Nat.lt_succ_self q)
    let U : Finset (Fin n) := Finset.univ \ W₀
    have hW₀_le : q * h ≤ n := by
      have hle := (card_le_univ W₀).trans_eq (Fintype.card_fin n)
      rwa [hW₀_card] at hle
    have hU_card : #U = n - q * h := by
      rw [card_sdiff_of_subset (subset_univ W₀), card_univ, Fintype.card_fin, hW₀_card]
    have hU_ne : U.Nonempty := card_pos.mp (hU_card ▸ (le_max_right n_PT 1).trans hm_ge)
    have hminU := minDegree_comap_orderEmbOfFin_ge G hU_ne
    have hdiff_eq : (n : ℝ) - (#U : ℝ) = ((q * h : ℕ) : ℝ) := by
      rw [hU_card, Nat.cast_sub hW₀_le]; ring
    have hmul_U : (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (#U : ℝ) =
        (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * ((n - q * h : ℕ) : ℝ) := by
      rw [hU_card]
    have hcont : H ⊑ₒ G.comap (U.orderEmbOfFin rfl) :=
      hPT #U (G.comap (U.orderEmbOfFin rfl))
        (by rw [hU_card]; exact (le_max_left n_PT 1).trans hm_ge) (by linarith)
    rcases isOrderedContained_iff.mp hcont with ⟨f₀⟩
    let f : OrderedCopy H G := (orderedCopyComapOrderEmb G U).comp f₀
    let S : Finset (Fin n) := Finset.univ.image f
    have hS_card : #S = h := by
      rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
    have hS_sub_U : S ⊆ U := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨w, -, rfl⟩; exact Finset.orderEmbOfFin_mem U rfl (f₀ w)
    have hdisj : Disjoint W₀ S :=
      Finset.disjoint_right.mpr fun v hvS hvW₀ ↦ (mem_sdiff.mp (hS_sub_U hvS)).2 hvW₀
    have hS_til : H.HasPerfectOrderedTilingOn G S :=
      HasPerfectOrderedTilingOn.of_spansOrderedCopy
        (spansOrderedCopy_iff.mpr ⟨f, by ext v; simp [S]⟩)
    exact ⟨W₀ ∪ S, by rw [card_union_of_disjoint hdisj, hW₀_card, hS_card, Nat.succ_mul],
      hW₀_til.union hS_til hdisj⟩

/-- **Ordered Komlós tiling theorem.** Let `H` be an ordered graph on `Fin h` with
`2 ≤ H.intervalChromaticNumber`, let `x ∈ (0, 1)`, and let `η > 0`. Then every sufficiently large
ordered graph `G` on `Fin n` with minimum degree at least
`(1 - 1 / orderedPropCriticalChromaticNumber H x + η) * n` admits an `(x, H)`-tiling. -/
theorem ordered_komlos_tiling {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {x η : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / orderedPropCriticalChromaticNumber H x + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G x := by
  classical
  set η₁ : ℝ := min η (1 / 2)
  have hη₁_pos : 0 < η₁ := lt_min hη (by norm_num)
  have hη₁_le_η : η₁ ≤ η := min_le_left η (1 / 2)
  have hη₁_le_half : η₁ ≤ 1 / 2 := min_le_right η (1 / 2)
  set r : ℕ := H.intervalChromaticNumber
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  set cx : ℝ := orderedPropCriticalChromaticNumber H x
  have hr1_le_cx : (r : ℝ) - 1 ≤ cx :=
    intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1.le
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hχ
  have hcx_ge1 : 1 ≤ cx := by linarith
  have hcx_pos : 0 < cx := by linarith
  have h1_sub_cx_nonneg : 0 ≤ 1 - 1 / cx := by rw [sub_nonneg, div_le_one hcx_pos]; exact hcx_ge1
  have hr1_thresh_le : 1 - 1 / ((r : ℝ) - 1) ≤ 1 - 1 / cx :=
    by linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (r : ℝ) - 1) hr1_le_cx]
  let S_set : Set ℝ := {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), IsXBottlegraph H x sizes ∧
    c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber}
  have hS_ne : S_set.Nonempty :=
    ⟨_, h, fun _ ↦ 1, isXBottlegraph_const_one (by omega) H hx1.le, rfl⟩
  have hcx_lt : sInf S_set < cx + η₁ / 8 := by
    rw [← orderedPropCriticalChromaticNumber_def H x]; linarith
  obtain ⟨cB, ⟨k, sizes, hb, rfl⟩, hcB_lt⟩ := exists_lt_of_csInf_lt hS_ne hcx_lt
  let B := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))
  have hk2 : 2 ≤ k := hχ.trans (hb.intervalChromaticNumber_le hx0)
  have hB_gt1 : 1 < B.criticalChromaticNumber := B.one_lt_criticalChromaticNumber (by
    rw [chromaticNumber_toNat_completeMultipartite sizes (isXBottlegraph_iff.mp hb).2.1]
    exact hk2)
  have hB_thresh_le : 1 - 1 / B.criticalChromaticNumber ≤ 1 - 1 / cx + η₁ / 8 := by
    have hprod_ge1 : 1 ≤ cx * B.criticalChromaticNumber := by nlinarith
    have hprod_pos : 0 < cx * B.criticalChromaticNumber := by positivity
    have hdiff_eq : (1 - 1 / B.criticalChromaticNumber) - (1 - 1 / cx) =
        (B.criticalChromaticNumber - cx) / (cx * B.criticalChromaticNumber) := by
      field_simp [hcx_pos.ne', (by linarith : B.criticalChromaticNumber ≠ 0)]; ring
    have hdiv_le : (B.criticalChromaticNumber - cx) / (cx * B.criticalChromaticNumber) ≤ η₁ / 8 :=
      (div_le_iff₀ hprod_pos).mpr (by nlinarith)
    linarith
  set ε : ℝ := (1 - x) * η₁ / 8
  have hε_pos : 0 < ε := by have := sub_pos.mpr hx1; positivity
  have hε_lt : ε < 1 / 16 := by dsimp only [ε]; nlinarith
  obtain ⟨n_PT, hn_PT⟩ := exists_orderedCopy_of_minDegree_ge H hχ (by positivity : 0 < η₁ / 4)
  obtain ⟨n_B, hn_B⟩ := exists_propOrderedTiling_of_isXBottlegraph hχ hx0 hb
    (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1) hε_pos
  set n₀ : ℕ := max (max (2 * max n_PT 1) (2 * n_B)) (⌈4 * (h : ℝ) / η₁⌉₊ + 2)
  refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
  have hdeg₁ : (1 - 1 / cx + η₁) * (n : ℝ) ≤ (G.minDegree : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hdeg
  set q_W : ℕ := ⌊η₁ * (n : ℝ) / (2 * (h : ℝ))⌋₊
  have hqW_le_ηn : ((q_W * h : ℕ) : ℝ) ≤ (η₁ / 2) * (n : ℝ) := by
    have hfl : (q_W : ℝ) ≤ η₁ * (n : ℝ) / (2 * (h : ℝ)) := Nat.floor_le (by positivity)
    calc ((q_W * h : ℕ) : ℝ) = (q_W : ℝ) * (h : ℝ) := Nat.cast_mul _ _
      _ ≤ (η₁ * (n : ℝ) / (2 * (h : ℝ))) * (h : ℝ) := mul_le_mul_of_nonneg_right hfl hh_pos.le
      _ = (η₁ / 2) * (n : ℝ) := by field_simp [hh_pos.ne']
  have hqW_le_quarter : ((q_W * h : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
  have hrem_half : ∀ j ≤ q_W, (n : ℝ) / 2 ≤ ((n - j * h : ℕ) : ℝ) := fun j hj ↦ by
    have hj_le : ((j * h : ℕ) : ℝ) ≤ ((q_W * h : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right h hj)
    have hj_nat : j * h ≤ n := by exact_mod_cast (show ((j * h : ℕ) : ℝ) ≤ (n : ℝ) by linarith)
    rw [Nat.cast_sub hj_nat]; linarith
  have hPT_cond : ∀ j < q_W, max n_PT 1 ≤ n - j * h ∧
      (1 - 1 / ((r : ℝ) - 1) + η₁ / 4) * ((n - j * h : ℕ) : ℝ) ≤
        (G.minDegree : ℝ) - ((j * h : ℕ) : ℝ) := fun j hj ↦ by
    have h2 : (2 : ℝ) * ((max n_PT 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have h1 : ((max n_PT 1 : ℕ) : ℝ) ≤ ((n - j * h : ℕ) : ℝ) := by linarith [hrem_half j hj.le]
    refine ⟨by exact_mod_cast h1, ?_⟩
    have hj_le : ((j * h : ℕ) : ℝ) ≤ (η₁ / 2) * (n : ℝ) :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_right h hj.le)).trans hqW_le_ηn
    have hrem_le_n : ((n - j * h : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n _)
    calc (1 - 1 / ((r : ℝ) - 1) + η₁ / 4) * ((n - j * h : ℕ) : ℝ)
        ≤ (1 - 1 / cx + η₁ / 2) * ((n - j * h : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ (1 - 1 / cx + η₁ / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hrem_le_n (by linarith)
      _ ≤ (G.minDegree : ℝ) - ((j * h : ℕ) : ℝ) := by linarith
  obtain ⟨W, hW_card, hW_til⟩ := extract_greedy_ordered_copies hn_PT q_W hPT_cond
  rcases hasPerfectOrderedTilingOn_iff.mp hW_til with ⟨𝒲, h𝒲_til, h𝒲_bi⟩
  let U : Finset (Fin n) := Finset.univ \ W
  have hW_le_n : #W ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n)
  have hU_card : #U = n - q_W * h := by
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW_card]
  have hn_ge2 : 2 ≤ n := (Nat.le_add_left 2 _).trans ((le_max_right _ _).trans hn)
  have hU_ge_nB : n_B ≤ #U := by
    have h2 : (2 : ℝ) * (n_B : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have h1 : (n_B : ℝ) ≤ (#U : ℝ) := by rw [hU_card]; linarith [hrem_half q_W le_rfl]
    exact_mod_cast h1
  have hU_ne : U.Nonempty := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    have h1 : (1 : ℝ) ≤ (#U : ℝ) := by rw [hU_card]; linarith [hrem_half q_W le_rfl]
    exact card_pos.mp (by exact_mod_cast h1)
  have hminU := minDegree_comap_orderEmbOfFin_ge G hU_ne
  have hU_deg_B : (1 - 1 / B.criticalChromaticNumber) * (#U : ℝ) ≤
      ((G.comap (U.orderEmbOfFin rfl)).minDegree : ℝ) := by
    have hU_le_n : (#U : ℝ) ≤ (n : ℝ) := by rw [hU_card]; exact Nat.cast_le.mpr (Nat.sub_le n _)
    have hW_eta : (#W : ℝ) ≤ (η₁ / 2) * (n : ℝ) := by rwa [hW_card]
    have hdiff_eq : (n : ℝ) - (#U : ℝ) = (#W : ℝ) := by
      rw [hU_card, ← hW_card, Nat.cast_sub hW_le_n]; ring
    calc (1 - 1 / B.criticalChromaticNumber) * (#U : ℝ)
        ≤ (1 - 1 / cx + η₁ / 2) * (#U : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ (1 - 1 / cx + η₁ / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hU_le_n (by linarith)
      _ ≤ (G.minDegree : ℝ) - ((n : ℝ) - (#U : ℝ)) := by linarith
      _ ≤ ((G.comap (U.orderEmbOfFin rfl)).minDegree : ℝ) := hminU
  obtain ⟨ℳ₀, hℳ₀_til, hℳ₀_cov⟩ :=
    hasPropOrderedTiling_iff.mp (hn_B #U hU_ge_nB (G.comap (U.orderEmbOfFin rfl)) hU_deg_B)
  obtain ⟨hℳ₁_til, hℳ₁_bi, hℳ₁_card⟩ :=
    isOrderedTiling_map_orderedCopy (orderedCopyComapOrderEmb G U) hℳ₀_til
  set ℳ₁ := ℳ₀.image (Finset.image (orderedCopyComapOrderEmb G U))
  have hℳ₁_sub_U : ℳ₁.biUnion id ⊆ U :=
    hℳ₁_bi.subset.trans ((image_subset_image (subset_univ _)).trans_eq
      (image_univ_orderedCopyComapOrderEmb G U))
  have hdisj_WM : Disjoint (𝒲.biUnion id) (ℳ₁.biUnion id) :=
    h𝒲_bi ▸ disjoint_sdiff_self_right.mono_right hℳ₁_sub_U
  obtain ⟨hU_til, hU_card_tot⟩ := isOrderedTiling_union h𝒲_til hℳ₁_til hdisj_WM
  refine hasPropOrderedTiling_iff.mpr ⟨𝒲 ∪ ℳ₁, hU_til, ?_⟩
  rw [Fintype.card_fin, hU_card_tot, h𝒲_bi, hℳ₁_card, Nat.cast_add]
  rw [Fintype.card_fin, show (1 - ε - ε) * x = (1 - 2 * ε) * x by ring] at hℳ₀_cov
  have hU_real : (#U : ℝ) = (n : ℝ) - (#W : ℝ) := by
    rw [hU_card, ← hW_card, Nat.cast_sub hW_le_n]
  rw [hU_real] at hℳ₀_cov
  have hW_lb : (η₁ / 4) * (n : ℝ) ≤ (#W : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      ((Nat.sub_one_lt_floor (η₁ * (n : ℝ) / (2 * (h : ℝ)))).le) hh_pos.le
    have hsimp : (η₁ * (n : ℝ) / (2 * (h : ℝ)) - 1) * (h : ℝ) =
        (η₁ / 2) * (n : ℝ) - (h : ℝ) := by field_simp [hh_pos.ne']
    have hn_ceil : 4 * (h : ℝ) / η₁ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans
        ((le_max_right _ _).trans hn)))
    have hh_le : (h : ℝ) ≤ (η₁ / 4) * (n : ℝ) := by linarith [(div_le_iff₀ hη₁_pos).mp hn_ceil]
    have hW_eq : (#W : ℝ) = (q_W : ℝ) * (h : ℝ) := by rw [hW_card, Nat.cast_mul]
    linarith
  have hcov_id : ((1 - 2 * ε) * x) * ((n : ℝ) - (#W : ℝ)) + (#W : ℝ) - x * (n : ℝ) =
      ((1 - x) * (#W : ℝ) - 2 * ε * (n : ℝ)) + 2 * ε * (1 - x) * (n : ℝ) +
        2 * ε * x * (#W : ℝ) := by ring
  have hterm1 : 2 * ε * (n : ℝ) ≤ (1 - x) * (#W : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hW_lb (sub_pos.mpr hx1).le
    dsimp only [ε]; linarith
  have h1x_nn : 0 ≤ 1 - x := (sub_pos.mpr hx1).le
  have hterm2 : 0 ≤ 2 * ε * (1 - x) * (n : ℝ) := by positivity
  have hterm3 : 0 ≤ 2 * ε * x * (#W : ℝ) := by positivity
  linarith

private lemma exists_isOrderedTiling_of_eq_bot {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    (hbot : H = ⊥) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ ℳ : Finset (Finset (Fin n)), H.IsOrderedTiling G ℳ ∧ #(ℳ.biUnion id) = (n / h) * h := by
  classical
  subst hbot; let q : ℕ := n / h; have hqh : q * h ≤ n := Nat.div_mul_le_self n h
  let f : Fin q → OrderedCopy (⊥ : SimpleGraph (Fin h)) G := fun k ↦
    OrderedCopy.ofStrictMono (fun i : Fin h ↦ ⟨k.1 * h + i.1, by
        have hk : (k.1 + 1) * h ≤ q * h := Nat.mul_le_mul_right h k.2
        have hi : i.1 < h := i.2
        have hadd : k.1 * h + h = (k.1 + 1) * h := by ring
        omega⟩)
      (fun i₁ i₂ hlt ↦ Fin.lt_def.mpr (by have : i₁.1 < i₂.1 := hlt; dsimp only; omega))
      (fun h ↦ h.elim)
  let blk : Fin q → Finset (Fin n) := fun k ↦ Finset.univ.image (f k)
  have hblk_disj : Pairwise fun k₁ k₂ : Fin q ↦ Disjoint (blk k₁) (blk k₂) := fun k₁ k₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨i₁, -, rfl⟩; rcases mem_image.mp hv₂ with ⟨i₂, -, hEq⟩
    have hval : k₂.1 * h + i₂.1 = k₁.1 * h + i₁.1 := congrArg Fin.val hEq
    have hdiv₁ : (h * k₁.1 + i₁.1) / h = k₁.1 := by
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt i₁.2, add_zero]
    have hdiv₂ : (h * k₂.1 + i₂.1) / h = k₂.1 := by
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt i₂.2, add_zero]
    rw [mul_comm k₂.1 h, mul_comm k₁.1 h] at hval
    exact hne (Fin.ext (by rw [← hdiv₁, ← hdiv₂, hval]))
  refine ⟨Finset.univ.image blk,
    isOrderedTiling_iff.mpr ⟨fun S hS T hT hST ↦ ?_, fun S hS ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp (mem_coe.mp hS) with ⟨k₁, -, rfl⟩
    rcases mem_image.mp (mem_coe.mp hT) with ⟨k₂, -, rfl⟩
    exact hblk_disj fun hEq ↦ hST (congrArg blk hEq)
  · rcases mem_image.mp hS with ⟨k, -, rfl⟩
    exact spansOrderedCopy_iff.mpr ⟨f k, by ext v; simp [blk]⟩
  · have hbi : (Finset.univ.image blk).biUnion id = Finset.univ.biUnion blk := by ext v; simp
    have hcard : ∀ k : Fin q, #(blk k) = h := fun k ↦ by
      rw [card_image_of_injective _ (f k).injective, card_univ, Fintype.card_fin]
    rw [hbi, card_biUnion (fun _ _ _ _ hne ↦ hblk_disj hne)]
    simp_rw [hcard]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Edgeless ordered Komlós tiling (`H = ⊥`).** For an edgeless ordered pattern `H = ⊥` on
`Fin h` (`1 ≤ h`) and any `x < 1`, every sufficiently large ordered graph `G` on `Fin n` admits an
`(x, H)`-tiling without any minimum-degree condition. -/
theorem ordered_komlos_tiling_of_eq_bot {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    (hbot : H = ⊥) {x : ℝ} (hx1 : x < 1) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
      H.HasPropOrderedTiling G x := by
  refine ⟨⌈(h : ℝ) / (1 - x)⌉₊, fun n hn G ↦ ?_⟩
  obtain ⟨ℳ, hℳ_til, hℳ_card⟩ := exists_isOrderedTiling_of_eq_bot hh H hbot n G
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ, hℳ_til, ?_⟩
  rw [Fintype.card_fin, hℳ_card]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hh_le : (h : ℝ) ≤ (1 - x) * (n : ℝ) := by
    have hceil : (h : ℝ) / (1 - x) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    linarith [(div_le_iff₀ h1x).mp hceil]
  have hrem_nat : n < (n / h) * h + h := by
    have := Nat.div_add_mod n h; have := Nat.mod_lt n hh; rw [mul_comm]; omega
  have hcast : (n : ℝ) ≤ (((n / h) * h : ℕ) : ℝ) + (h : ℝ) := by exact_mod_cast hrem_nat.le
  linarith

end OrderedKomlos

end Papers.arxiv_2112_02909
