module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Arbelo, Ashley Armbruster, Jieqi Di,
   Nicholas Hanson, Nathan Shank, "On proportional network connectivity", arXiv:2106.16242 (v1),
   https://arxiv.org/abs/2106.16242. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2106_16242.Defs
public import Papers.arxiv_2106_16242.GeneralClasses
public import Papers.arxiv_2106_16242.MinExtremal

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Extremal Proportional Network Connectivity over $G(n, m)$

Formalizes Sections 4.3.1–4.3.2 of José Arbelo, Ashley Armbruster, Jieqi Di, Nicholas Hanson, and
Nathan Shank, *On proportional network connectivity* (`arXiv:2106.16242v1`), establishing basic
properties and tail formulas for `covMax` and `coeMax` over $G(n, m)$ together with the
near-complete graph example $K_n - \{e_1, e_2\}$.

## Main declarations

- **Basic properties of `covMax` (Lemma 4.10)**:
  `Papers.arxiv_2106_16242.covMax_mono`,
  `Papers.arxiv_2106_16242.covMax_succ_le`,
  `Papers.arxiv_2106_16242.covMax_choose_two`,
  `Papers.arxiv_2106_16242.covMax_le_sub_floor`.
- **Tail formulas for `covMax`**:
  `Papers.arxiv_2106_16242.isFailureState_of_card_edgeSet_lt_floor`,
  `Papers.arxiv_2106_16242.covMax_eq_zero_of_lt_floor`,
  `Papers.arxiv_2106_16242.covMax_eq_sub_floor_of_sub_lt`.
- **Basic properties of `coeMax` (Lemma 4.11)**:
  `Papers.arxiv_2106_16242.coeMax_mono`,
  `Papers.arxiv_2106_16242.coeMax_succ_le`,
  `Papers.arxiv_2106_16242.coeMax_choose_two`,
  `Papers.arxiv_2106_16242.coeMax_le_sub`.
- **Tail formulas and near-complete example for `coeMax`**:
  `Papers.arxiv_2106_16242.coeMax_eq_zero_of_lt_floor`,
  `Papers.arxiv_2106_16242.coe_completeGraph_deleteEdges_disjoint_pair`,
  `Papers.arxiv_2106_16242.coeMax_choose_two_sub_two`,
  `Papers.arxiv_2106_16242.coeMax_three_fourths_four_four`.

## Source correspondence

- `NetworkConnectivity.tex` (`arXiv:2106.16242v1`),
  Sections 4.3.1–4.3.2 (lines 480–540).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_16242

open SimpleGraph

/-! ### 0. Shared Combinatorial and Graph Helpers -/

private lemma floor_lt_of_lt_one' {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hk : 1 ≤ Nat.floor (r * n)) :
    Nat.floor (r * n) < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_nat
  · simp at hk
  · have hle : (Nat.floor (r * n) : ℝ) ≤ r * n :=
      Nat.floor_le (mul_nonneg hr0.le (Nat.cast_nonneg n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat
    have hlt : (Nat.floor (r * n) : ℝ) < (n : ℝ) := by
      calc (Nat.floor (r * n) : ℝ) ≤ r * n := hle
        _ < 1 * n := mul_lt_mul_of_pos_right hr1 hn_pos
        _ = n := one_mul _
    exact Nat.cast_lt.mp hlt

private lemma card_connectedComponent_le_card_edgeSet_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) :
    Nat.card C.supp ≤ G.edgeSet.ncard + 1 := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hfinC : Fintype C := Fintype.ofFinite _
  obtain ⟨F, hFC, hF, hreach⟩ := C.toSimpleGraph.exists_isAcyclic_reachable_eq_le
  have hconn : F.Connected :=
    { preconnected := fun u v ↦ hreach.symm ▸ C.connected_toSimpleGraph.preconnected u v
      nonempty := C.connected_toSimpleGraph.nonempty }
  have htree : F.IsTree := ⟨hconn, hF⟩
  have hF_edges : F.edgeFinset.card + 1 = Fintype.card C := htree.card_edgeFinset
  have hC_card : Nat.card C.supp = Fintype.card C := by
    change C.supp.ncard = Fintype.card C
    rw [C.ncard_supp, Nat.card_eq_fintype_card]
  have hF_ncard : F.edgeSet.ncard = F.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset F, Set.ncard_coe_finset]
  have hle1 : F.edgeSet.ncard ≤ C.toSimpleGraph.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFC) (Set.toFinite _)
  let f : Sym2 C → Sym2 V := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ he
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [f, Sym2.map_mk, Sym2.eq_iff, Subtype.ext_iff] at he ⊢
        exact he
  have himg : f '' C.toSimpleGraph.edgeSet ⊆ G.edgeSet := by
    rintro e ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v => exact he'
  have hle2 : C.toSimpleGraph.edgeSet.ncard ≤ G.edgeSet.ncard := by
    calc C.toSimpleGraph.edgeSet.ncard
        = (f '' C.toSimpleGraph.edgeSet).ncard :=
          (Set.ncard_image_of_injective C.toSimpleGraph.edgeSet hf_inj).symm
      _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard himg (Set.toFinite _)
  omega

/-- Every graph on `Fin n` with strictly fewer than `Nat.floor (r * n)` edges is in a failure
state at proportion `r ≥ 0`. -/
theorem isFailureState_of_card_edgeSet_lt_floor {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hm : m < Nat.floor (r * n)) {G : SimpleGraph (Fin n)} (hG : G ∈ GraphClass n m) :
    IsFailureState r G := by
  rw [isFailureState_iff, Fintype.card_fin]
  have hrn : 0 ≤ r * n := mul_nonneg hr0 (Nat.cast_nonneg n)
  rw [hasComponentOrderBound_floor_iff G hrn, hasComponentOrderBound_nat_iff]
  intro C
  have hcomp := card_connectedComponent_le_card_edgeSet_add_one G C
  rw [mem_graphClass_iff_ncard] at hG
  omega

/-! ### 1. Basic Properties and Tail Formulas for `covMax` (Lemma 4.10) -/

/-- `covMax r n` is monotone nondecreasing in the edge count `m` for `m ≤ Nat.choose n 2`. -/
theorem covMax_mono (r : ℝ) {n m : ℕ} (hm : m + 1 ≤ Nat.choose n 2) :
    covMax r n m ≤ covMax r n (m + 1) := by
  obtain ⟨G, hG, hcov⟩ := exists_cov_eq_covMax r n m (by omega)
  obtain ⟨G', _, hG', _, hdel⟩ := exists_supergraph_add_edge G hG hm
  have hle : G ≤ G' := hdel ▸ SimpleGraph.deleteEdges_le _
  calc covMax r n m = cov r G := hcov.symm
    _ ≤ cov r G' := cov_mono_graph r hle
    _ ≤ covMax r n (m + 1) := le_covMax hG'

private lemma covMax_mono_of_le (r : ℝ) {n m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ Nat.choose n 2) :
    covMax r n m₁ ≤ covMax r n m₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := ⟨m₂ - m₁, by omega⟩
  clear hle
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega)).trans (covMax_mono r (by omega))

/-- Increasing `m` by `1` increases `covMax r n m` by at most `1`. -/
theorem covMax_succ_le (r : ℝ) {n m : ℕ} (hm : m + 1 ≤ Nat.choose n 2) :
    covMax r n (m + 1) ≤ covMax r n m + 1 := by
  classical
  obtain ⟨G', hG', hcov⟩ := exists_cov_eq_covMax r n (m + 1) hm
  rw [mem_graphClass_iff] at hG'
  have hpos : 0 < G'.edgeFinset.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  let G := G'.deleteEdges {e}
  have he_set : e ∈ G'.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hG : G ∈ GraphClass n m := by
    rw [mem_graphClass_iff_ncard]
    dsimp only [G]
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he_set,
      ← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, hG']
    omega
  calc covMax r n (m + 1) = cov r G' := hcov.symm
    _ ≤ cov r G + 1 := cov_deleteEdge_le r G' e
    _ ≤ covMax r n m + 1 := Nat.add_le_add_right (le_covMax hG) 1

/-- For `0 ≤ r`, `covMax r n (Nat.choose n 2) = n - Nat.floor (r * n)`. -/
theorem covMax_choose_two {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    covMax r n (Nat.choose n 2) = n - Nat.floor (r * n) := by
  classical
  have htop_mem : (⊤ : SimpleGraph (Fin n)) ∈ GraphClass n (Nat.choose n 2) := by
    rw [mem_graphClass_iff]
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  refine le_antisymm ?_ ?_
  · rw [covMax_le_iff]
    intro G hG
    rw [mem_graphClass_iff] at hG
    have htop_card : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have heq : G = ⊤ := by
      rw [← SimpleGraph.edgeFinset_inj]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq, cov_completeGraph hr0]
  · exact (cov_completeGraph hr0).symm.trans_le (le_covMax htop_mem)

/-- For `0 ≤ r` and `m ≤ Nat.choose n 2`, `covMax r n m ≤ n - Nat.floor (r * n)`. -/
theorem covMax_le_sub_floor {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hm : m ≤ Nat.choose n 2) :
    covMax r n m ≤ n - Nat.floor (r * n) :=
  (covMax_mono_of_le r hm le_rfl).trans_eq (covMax_choose_two hr0)

/-- Lower tail of `covMax`: for `0 ≤ r` and `m < Nat.floor (r * n)`, `covMax r n m = 0`. -/
theorem covMax_eq_zero_of_lt_floor {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hm : m < Nat.floor (r * n)) :
    covMax r n m = 0 := by
  have hrn : 0 ≤ r * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact mul_nonneg hr0 (Nat.cast_nonneg n)
  refine Nat.eq_zero_of_le_zero ((covMax_le_iff r n m 0).mpr fun G hG ↦ ?_)
  exact ((cov_eq_zero_iff_isFailureState r G hrn).mpr
    (isFailureState_of_card_edgeSet_lt_floor hr0 hm hG)).le

private lemma preconnected_of_card_sdiff_edgeFinset_lt {N : ℕ} (H : SimpleGraph (Fin N))
    [Fintype H.edgeSet] (hN : 1 ≤ N)
    (hmiss : ((⊤ : SimpleGraph (Fin N)).edgeFinset \ H.edgeFinset).card < N - 1) :
    H.Preconnected := by
  classical
  by_contra hnot
  rw [SimpleGraph.Preconnected] at hnot
  push Not at hnot
  obtain ⟨x, y, hxy⟩ := hnot
  let A : Finset (Fin N) := Finset.univ.filter fun w ↦ H.Reachable x w
  let B : Finset (Fin N) := Finset.univ \ A
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x⟩
  have hyB : y ∈ B := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun hyA ↦ hxy (Finset.mem_filter.mp hyA).2⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
  have hsum : A.card + B.card = N := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hsdiff : Finset.univ \ A = B := rfl
    rw [hsdiff, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := fun a ha b hb hadj ↦
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
  let E_miss := (⊤ : SimpleGraph (Fin N)).edgeFinset \ H.edgeFinset
  let φ : Fin N × Fin N → Sym2 (Fin N) := fun p ↦ s(p.1, p.2)
  have hmap : ∀ p ∈ A ×ˢ B, φ p ∈ E_miss := by
    rintro ⟨a, b⟩ hp
    rw [Finset.mem_product] at hp
    have hab_ne : a ≠ b := fun heq ↦ (Finset.mem_sdiff.mp hp.2).2 (heq ▸ hp.1)
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, top_adj]
    exact ⟨hab_ne, hno a hp.1 b hp.2⟩
  have hinj : Set.InjOn φ ↑(A ×ˢ B) := by
    rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · rfl
    · exact ((Finset.mem_sdiff.mp hp₂.2).2 (h1 ▸ hp₁.1)).elim
  have hprod_le : A.card * B.card ≤ E_miss.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn φ hmap hinj
  have hmul_ge : N - 1 ≤ A.card * B.card := by
    have hsumZ : (A.card : ℤ) + (B.card : ℤ) = (N : ℤ) := by exact_mod_cast hsum
    have hA1 : (1 : ℤ) ≤ A.card := by exact_mod_cast hA_pos
    have hB1 : (1 : ℤ) ≤ B.card := by exact_mod_cast hB_pos
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    zify [hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)]
  change E_miss.card < N - 1 at hmiss
  omega

/-- Upper tail of `covMax`: for `0 < r < 1`, if
`Nat.choose n 2 - Nat.floor (r * n) < m ≤ Nat.choose n 2`, then
`covMax r n m = n - Nat.floor (r * n)`. -/
theorem covMax_eq_sub_floor_of_sub_lt {n m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hm1 : Nat.choose n 2 - Nat.floor (r * n) < m) (hm2 : m ≤ Nat.choose n 2) :
    covMax r n m = n - Nat.floor (r * n) := by
  classical
  have hk : 1 ≤ Nat.floor (r * n) := by omega
  set K := Nat.floor (r * n)
  have hK_lt : K < n := floor_lt_of_lt_one' hr0 hr1 hk
  refine le_antisymm (covMax_le_sub_floor hr0.le hm2) ?_
  obtain ⟨G, hG⟩ := (graphClass_nonempty_iff n m).mpr hm2
  refine le_trans ?_ (le_covMax hG)
  rw [le_cov_iff]
  intro S hS
  by_contra hlt
  push Not at hlt
  have hdiff_le : (n - (K + 1)) - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  let S' := S ∪ T
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
  have hS'card : S'.card = n - (K + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  have hS' : IsVertexDisconnectingSet r G S' := hS.mono_set Finset.subset_union_left
  let U : Finset (Fin n) := Finset.univ \ S'
  have hU_card : U.card = K + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ, Fintype.card_fin,
      hS'card]
    omega
  have hU_set : (U : Set (Fin n)) = (S'ᶜ : Set (Fin n)) := by
    ext x
    simp [U]
  let eU : U ≃ Fin (K + 1) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU_card])).trans (Equiv.refl _)
  let H : SimpleGraph (Fin (K + 1)) := (G.induce (U : Set (Fin n))).map eU.toEmbedding
  let φ : G.induce (U : Set (Fin n)) ≃g H := SimpleGraph.Iso.map eU (G.induce (U : Set (Fin n)))
  have hrn : 0 ≤ r * n := mul_nonneg hr0.le (Nat.cast_nonneg n)
  rw [isVertexDisconnectingSet_iff, Fintype.card_fin, hasComponentOrderBound_floor_iff _ hrn,
    ← hU_set, hasComponentOrderBound_iso_iff φ, hasComponentOrderBound_nat_iff] at hS'
  have hmiss_G : ((⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset).card =
      Nat.choose n 2 - m := by
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [mem_graphClass_iff] at hG
    rw [Finset.card_sdiff_of_subset hsub, htop, hG]
  let E_miss_G := (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset
  let E_miss_H := (⊤ : SimpleGraph (Fin (K + 1))).edgeFinset \ H.edgeFinset
  let f : Sym2 (Fin (K + 1)) → Sym2 (Fin n) := Sym2.map (fun x ↦ (eU.symm x).1)
  have hf_inj : Function.Injective f := by
    intro a b hab
    induction a using Sym2.ind with
    | _ x₁ y₁ =>
      induction b using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [f, Sym2.map_mk, Sym2.eq_iff] at hab ⊢
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨eU.symm.injective (Subtype.ext h1), eU.symm.injective (Subtype.ext h2)⟩
        · exact Or.inr ⟨eU.symm.injective (Subtype.ext h1), eU.symm.injective (Subtype.ext h2)⟩
  have hf_map : ∀ e ∈ E_miss_H, f e ∈ E_miss_G := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, top_adj] at he
      have hne : (eU.symm x).1 ≠ (eU.symm y).1 := fun h ↦
        he.1 (eU.symm.injective (Subtype.ext h))
      have hnadj : ¬ G.Adj (eU.symm x).1 (eU.symm y).1 := by
        intro hadj
        apply he.2
        rw [← eU.apply_symm_apply x, ← eU.apply_symm_apply y]
        exact (φ.map_rel_iff.mpr hadj)
      dsimp only [f]
      rw [Sym2.map_mk, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, top_adj]
      exact ⟨hne, hnadj⟩
  have hmiss_H : E_miss_H.card < (K + 1) - 1 := by
    have hle : E_miss_H.card ≤ E_miss_G.card :=
      Finset.card_le_card_of_injOn f (fun e he ↦ hf_map e he) hf_inj.injOn
    change E_miss_G.card = Nat.choose n 2 - m at hmiss_G
    omega
  have hpre : H.Preconnected := preconnected_of_card_sdiff_edgeFinset_lt H (by omega) hmiss_H
  let x₀ : Fin (K + 1) := ⟨0, by omega⟩
  let C := H.connectedComponentMk x₀
  have hsupp : C.supp = Set.univ := by
    ext z
    simpa [C] using hpre z x₀
  have hC := hS' C
  rw [hsupp, Nat.card_univ, Nat.card_fin] at hC
  omega

/-! ### 2. Basic Properties and Tail Formulas for `coeMax` (Lemma 4.11) -/

/-- `coeMax r n` is monotone nondecreasing in the edge count `m` for `m ≤ Nat.choose n 2`
whenever `0 < r` and `1 ≤ Nat.floor (r * n)`. -/
theorem coeMax_mono {n m : ℕ} {r : ℝ} (hr : 0 < r) (hk : 1 ≤ Nat.floor (r * n))
    (hm : m + 1 ≤ Nat.choose n 2) :
    coeMax r n m ≤ coeMax r n (m + 1) := by
  obtain ⟨G, hG, hcoe⟩ := exists_coe_eq_coeMax r n m (by omega)
  obtain ⟨G', _, hG', _, hdel⟩ := exists_supergraph_add_edge G hG hm
  have hrn : 0 ≤ r * Fintype.card (Fin n) := mul_nonneg hr.le (Nat.cast_nonneg _)
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    refine le_trans ?_ (Nat.floor_le hrn)
    rw [Fintype.card_fin]
    exact_mod_cast hk
  have hle : G ≤ G' := hdel ▸ SimpleGraph.deleteEdges_le _
  calc coeMax r n m = coe r G := hcoe.symm
    _ ≤ coe r G' := coe_mono_graph r hr1 hle
    _ ≤ coeMax r n (m + 1) := le_coeMax hG'

private lemma coeMax_mono_of_le {n m₁ m₂ : ℕ} {r : ℝ} (hr : 0 < r)
    (hk : 1 ≤ Nat.floor (r * n)) (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ Nat.choose n 2) :
    coeMax r n m₁ ≤ coeMax r n m₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := ⟨m₂ - m₁, by omega⟩
  clear hle
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega)).trans (coeMax_mono hr hk (by omega))

/-- Increasing `m` by `1` increases `coeMax r n m` by at most `1` whenever `0 < r` and
`1 ≤ Nat.floor (r * n)`. -/
theorem coeMax_succ_le {n m : ℕ} {r : ℝ} (hr : 0 < r) (hk : 1 ≤ Nat.floor (r * n))
    (hm : m + 1 ≤ Nat.choose n 2) :
    coeMax r n (m + 1) ≤ coeMax r n m + 1 := by
  classical
  obtain ⟨G', hG', hcoe⟩ := exists_coe_eq_coeMax r n (m + 1) hm
  rw [mem_graphClass_iff] at hG'
  have hpos : 0 < G'.edgeFinset.card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  let G := G'.deleteEdges {e}
  have he_set : e ∈ G'.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hG : G ∈ GraphClass n m := by
    rw [mem_graphClass_iff_ncard]
    dsimp only [G]
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he_set,
      ← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset, hG']
    omega
  have hrn : 0 ≤ r * Fintype.card (Fin n) := mul_nonneg hr.le (Nat.cast_nonneg _)
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    refine le_trans ?_ (Nat.floor_le hrn)
    rw [Fintype.card_fin]
    exact_mod_cast hk
  calc coeMax r n (m + 1) = coe r G' := hcoe.symm
    _ ≤ coe r G + 1 := coe_deleteEdge_le r G' e hr1 he_set
    _ ≤ coeMax r n m + 1 := Nat.add_le_add_right (le_coeMax hG) 1

/-- Maximum value of `coeMax r n m` at `m = Nat.choose n 2`. -/
theorem coeMax_choose_two {n p q : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n)) :
    coeMax r n (Nat.choose n 2) =
      Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 - Nat.choose q 2 := by
  classical
  have htop_mem : (⊤ : SimpleGraph (Fin n)) ∈ GraphClass n (Nat.choose n 2) := by
    rw [mem_graphClass_iff]
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  refine le_antisymm ?_ ?_
  · rw [coeMax_le_iff]
    intro G hG
    rw [mem_graphClass_iff] at hG
    have htop_card : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have heq : G = ⊤ := by
      rw [← SimpleGraph.edgeFinset_inj]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq, coe_completeGraph hr0 hpq hq]
  · exact (coe_completeGraph hr0 hpq hq).symm.trans_le (le_coeMax htop_mem)

/-- Upper bound `coeMax r n m ≤ Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 -
Nat.choose q 2` for all `m ≤ Nat.choose n 2`. -/
theorem coeMax_le_sub {n m p q : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hpq : n = p * Nat.floor (r * n) + q) (hq : q < Nat.floor (r * n))
    (hm : m ≤ Nat.choose n 2) :
    coeMax r n m ≤ Nat.choose n 2 - p * Nat.choose (Nat.floor (r * n)) 2 - Nat.choose q 2 := by
  have hk : 1 ≤ Nat.floor (r * n) := by omega
  exact (coeMax_mono_of_le hr0 hk hm le_rfl).trans_eq (coeMax_choose_two hr0 hpq hq)

/-- Lower tail of `coeMax`: for `0 < r`, `1 ≤ Nat.floor (r * n)`, and `m < Nat.floor (r * n)`,
`coeMax r n m = 0`. -/
theorem coeMax_eq_zero_of_lt_floor {n m : ℕ} {r : ℝ} (hr : 0 < r)
    (hk : 1 ≤ Nat.floor (r * n)) (hm : m < Nat.floor (r * n)) :
    coeMax r n m = 0 := by
  have hrn : 0 ≤ r * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact mul_nonneg hr.le (Nat.cast_nonneg n)
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    refine le_trans ?_ (Nat.floor_le hrn)
    rw [Fintype.card_fin]
    exact_mod_cast hk
  refine Nat.eq_zero_of_le_zero ((coeMax_le_iff r n m 0).mpr fun G hG ↦ ?_)
  exact ((coe_eq_zero_iff_isFailureState r G hr1).mpr
    (isFailureState_of_card_edgeSet_lt_floor hr.le hm hG)).le

private lemma connected_completeGraph_deleteEdges_of_disjoint_pair {n : ℕ} (hn : 4 ≤ n)
    {e₁ e₂ : Sym2 (Fin n)} (hdisj : Disjoint e₁.toFinset e₂.toFinset)
    (E' : Finset (Sym2 (Fin n))) (hE' : E'.card ≤ n - 3) :
    ((⊤ : SimpleGraph (Fin n)).deleteEdges
      ((insert e₁ (insert e₂ E') : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Connected := by
  classical
  let F : Finset (Sym2 (Fin n)) := insert e₁ (insert e₂ E')
  let H := (⊤ : SimpleGraph (Fin n)).deleteEdges (F : Set (Sym2 (Fin n)))
  have hF_card : F.card ≤ n - 1 := by
    have h1 : F.card ≤ (insert e₂ E').card + 1 := Finset.card_insert_le e₁ (insert e₂ E')
    have h2 : (insert e₂ E').card ≤ E'.card + 1 := Finset.card_insert_le e₂ E'
    omega
  have hpre : H.Preconnected := by
    by_contra hnot
    rw [SimpleGraph.Preconnected] at hnot
    push Not at hnot
    obtain ⟨x, y, hxy⟩ := hnot
    let A : Finset (Fin n) := Finset.univ.filter fun w ↦ H.Reachable x w
    let B : Finset (Fin n) := Finset.univ \ A
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x⟩
    have hyB : y ∈ B := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hyA ↦ hxy (Finset.mem_filter.mp hyA).2⟩
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
    have hsum : A.card + B.card = n := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      have hsdiff : Finset.univ \ A = B := rfl
      rw [hsdiff, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := fun a ha b hb hadj ↦
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
    let φ : Fin n × Fin n → Sym2 (Fin n) := fun p ↦ s(p.1, p.2)
    have hmap : ∀ p ∈ A ×ˢ B, φ p ∈ F := by
      rintro ⟨a, b⟩ hp
      rw [Finset.mem_product] at hp
      have hab_ne : a ≠ b := fun heq ↦ (Finset.mem_sdiff.mp hp.2).2 (heq ▸ hp.1)
      have hnadj := hno a hp.1 b hp.2
      rw [SimpleGraph.deleteEdges_adj, top_adj, Finset.mem_coe] at hnadj
      by_contra hnotF
      exact hnadj ⟨hab_ne, hnotF⟩
    have hinj : Set.InjOn φ ↑(A ×ˢ B) := by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · rfl
      · exact ((Finset.mem_sdiff.mp hp₂.2).2 (h1 ▸ hp₁.1)).elim
    have hprod_le : A.card * B.card ≤ F.card := by
      rw [← Finset.card_product]
      exact Finset.card_le_card_of_injOn φ hmap hinj
    have hnot_ge2 : ¬ (2 ≤ A.card ∧ 2 ≤ B.card) := by
      rintro ⟨hA2, hB2⟩
      have hge : n ≤ A.card * B.card := by
        zify [hA2, hB2]
        nlinarith
      omega
    have hv_inc : ∃ v₀ : Fin n, ∀ e ∈ F, v₀ ∈ e := by
      rcases lt_or_ge A.card 2 with hA1 | hA2
      · have hA_eq1 : A.card = 1 := by omega
        obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hA_eq1
        have hB_eq : B = Finset.univ.erase a₀ := by
          ext w
          simp only [B, ha₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
            Finset.mem_erase, ne_eq, and_true]
        have himg_eq : (A ×ˢ B).image φ = F := by
          refine Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.mpr fun p hp ↦ hmap p hp) ?_
          rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA_eq1, one_mul, hB_eq,
            Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
          exact hF_card
        refine ⟨a₀, fun e he ↦ ?_⟩
        rw [← himg_eq, Finset.mem_image] at he
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
        rw [Finset.mem_product, ha₀, Finset.mem_singleton] at hab
        dsimp only [φ]
        have ha : a = a₀ := hab.1
        rw [ha]
        exact Sym2.mem_mk_left a₀ b
      · have hB_eq1 : B.card = 1 := by omega
        obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hB_eq1
        have hA_eq : A = Finset.univ.erase b₀ := by
          ext w
          have hw : w ∈ A ↔ w ∉ B := by
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
          rw [hw, hb₀, Finset.mem_singleton, Finset.mem_erase, ne_eq]
          simp only [Finset.mem_univ, and_true]
        have himg_eq : (A ×ˢ B).image φ = F := by
          refine Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.mpr fun p hp ↦ hmap p hp) ?_
          rw [Finset.card_image_of_injOn hinj, Finset.card_product, hB_eq1, mul_one, hA_eq,
            Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fin]
          exact hF_card
        refine ⟨b₀, fun e he ↦ ?_⟩
        rw [← himg_eq, Finset.mem_image] at he
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
        rw [Finset.mem_product, hb₀, Finset.mem_singleton] at hab
        dsimp only [φ]
        have hb : b = b₀ := hab.2
        rw [hb]
        exact Sym2.mem_mk_right a b₀
    obtain ⟨v₀, hv₀⟩ := hv_inc
    have hv1 : v₀ ∈ e₁.toFinset :=
      Sym2.mem_toFinset.mpr (hv₀ e₁ (Finset.mem_insert_self e₁ _))
    have hv2 : v₀ ∈ e₂.toFinset :=
      Sym2.mem_toFinset.mpr (hv₀ e₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self e₂ _)))
    exact Finset.disjoint_left.mp hdisj hv1 hv2
  exact { preconnected := hpre, nonempty := ⟨⟨0, by omega⟩⟩ }

private lemma coe_le_sub_two_of_nonadj {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (hk : Nat.floor (r * n) = n - 1) {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    coe r G ≤ n - 2 := by
  classical
  let E' : Finset (Sym2 (Fin n)) := G.incidenceFinset u
  have hsub : (E' : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at he
    exact he.1
  have hbound : HasComponentOrderBound (G.deleteEdges (E' : Set (Sym2 (Fin n))))
      (r * Fintype.card (Fin n)) := by
    have hrn : 0 ≤ r * Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact mul_nonneg hr.le (Nat.cast_nonneg n)
    rw [hasComponentOrderBound_floor_iff _ hrn, Fintype.card_fin, hk,
      hasComponentOrderBound_nat_iff]
    let H := G.deleteEdges (E' : Set (Sym2 (Fin n)))
    intro C
    obtain ⟨w, rfl⟩ := C.exists_rep
    by_cases hwu : w = u
    · subst hwu
      have hsupp : (H.connectedComponentMk w).supp = {w} := by
        ext z
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
        constructor
        · intro hreach
          obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hreach).symm
          cases p with
          | nil => rfl
          | @cons _ b _ hadj _ =>
            exfalso
            rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe,
              SimpleGraph.mem_incidenceFinset] at hadj
            exact hadj.2 ⟨hadj.1, Sym2.mem_mk_left w b⟩
        · rintro rfl
          rfl
      change (H.connectedComponentMk w).supp.ncard ≤ n - 1
      rw [hsupp, Set.ncard_singleton]
      omega
    · have hnot_u : u ∉ (H.connectedComponentMk w).supp := by
        intro hu
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hu
        cases p with
        | nil => exact hwu rfl
        | @cons _ b _ hadj _ =>
          rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe,
            SimpleGraph.mem_incidenceFinset] at hadj
          exact hadj.2 ⟨hadj.1, Sym2.mem_mk_left u b⟩
      have hsub_u : (H.connectedComponentMk w).supp ⊆ ({u}ᶜ : Set (Fin n)) := fun z hz heq ↦
        hnot_u (heq ▸ hz)
      have hle : Nat.card (H.connectedComponentMk w).supp ≤ Nat.card ({u}ᶜ : Set (Fin n)) :=
        Nat.card_mono (Set.toFinite _) hsub_u
      have hcompl : Nat.card ({u}ᶜ : Set (Fin n)) = n - 1 := by
        change ({u}ᶜ : Set (Fin n)).ncard = n - 1
        rw [Set.ncard_compl ({u} : Set (Fin n)), Set.ncard_singleton, Nat.card_fin]
      exact hle.trans_eq hcompl
  have hcard : E'.card ≤ n - 2 := by
    rw [SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub_nbr : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun hzv ↦ hnadj (hzv ▸ hz), hz.ne', Finset.mem_univ z⟩
    calc (G.neighborFinset u).card
        ≤ ((Finset.univ.erase u).erase v).card := Finset.card_le_card hsub_nbr
      _ = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          omega
  exact (coe_le_card ⟨hsub, hbound⟩).trans hcard

/-- For `n ≥ 4`, `0 < r`, and `Nat.floor (r * n) = n - 1`, deleting two vertex-disjoint edges
`e₁, e₂` from `K_n` produces a graph in `GraphClass n (Nat.choose n 2 - 2)` with
`coe r G = n - 2`. -/
theorem coe_completeGraph_deleteEdges_disjoint_pair {n : ℕ} {r : ℝ} (hn : 4 ≤ n) (hr : 0 < r)
    (hk : Nat.floor (r * n) = n - 1) {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : e₁ ∈ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (he₂ : e₂ ∈ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (hdisj : Disjoint e₁.toFinset e₂.toFinset) :
    let G := (⊤ : SimpleGraph (Fin n)).deleteEdges ({e₁, e₂} : Set (Sym2 (Fin n)))
    G ∈ GraphClass n (Nat.choose n 2 - 2) ∧ coe r G = n - 2 := by
  classical
  let G := (⊤ : SimpleGraph (Fin n)).deleteEdges ({e₁, e₂} : Set (Sym2 (Fin n)))
  have hne_e : e₁ ≠ e₂ := by
    rintro rfl
    induction e₁ using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.mp hdisj (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
  have hG_mem : G ∈ GraphClass n (Nat.choose n 2 - 2) := by
    rw [mem_graphClass_iff_ncard]
    dsimp only [G]
    rw [SimpleGraph.edgeSet_deleteEdges]
    have hsub : ({e₁, e₂} : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
      intro e he
      rcases he with rfl | rfl <;> assumption
    rw [Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_pair hne_e]
    have htop : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = Nat.choose n 2 := by
      rw [← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph (Fin n)), Set.ncard_coe_finset]
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [htop]
  refine ⟨hG_mem, le_antisymm ?_ ?_⟩
  · induction e₁ using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, top_adj] at he₁
      have hnadj : ¬ G.Adj u v := by
        intro hadj
        rw [SimpleGraph.deleteEdges_adj] at hadj
        exact hadj.2 (Set.mem_insert s(u, v) _)
      exact coe_le_sub_two_of_nonadj (by omega) hr hk he₁ hnadj
  · have hrn : 0 ≤ r * Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact mul_nonneg hr.le (Nat.cast_nonneg n)
    have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
      refine le_trans ?_ (Nat.floor_le hrn)
      rw [Fintype.card_fin, hk]
      exact_mod_cast (by omega : 1 ≤ n - 1)
    rw [le_coe_iff r G hr1]
    intro E' hE'
    by_contra hlt
    push Not at hlt
    have hE'_le : E'.card ≤ n - 3 := by omega
    have hconn := connected_completeGraph_deleteEdges_of_disjoint_pair hn hdisj E' hE'_le
    have hdel : G.deleteEdges (E' : Set (Sym2 (Fin n))) =
        (⊤ : SimpleGraph (Fin n)).deleteEdges
          ((insert e₁ (insert e₂ E') : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
      dsimp only [G]
      rw [SimpleGraph.deleteEdges_deleteEdges]
      congr 1
      ext e
      simp [Set.mem_insert_iff]
      tauto
    have hrn' : 0 ≤ r * n := mul_nonneg hr.le (Nat.cast_nonneg n)
    have hbound := hE'.2
    rw [Fintype.card_fin] at hbound
    rw [hdel, hasComponentOrderBound_floor_iff _ hrn', hk,
      hasComponentOrderBound_nat_iff] at hbound
    let H := (⊤ : SimpleGraph (Fin n)).deleteEdges
      ((insert e₁ (insert e₂ E') : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    let C := H.connectedComponentMk ⟨0, by omega⟩
    have hsupp : C.supp = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true, C, SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected z ⟨0, by omega⟩)
    have hC := hbound C
    rw [hsupp, Nat.card_univ, Nat.card_fin] at hC
    omega

/-- Near-complete extremal value: for `n ≥ 4`, `0 < r`, and
`Nat.floor (r * n) = n - 1`, `coeMax r n (Nat.choose n 2 - 2) = n - 2`, which is strictly
smaller than `coeMax r n (Nat.choose n 2) = n - 1`. -/
theorem coeMax_choose_two_sub_two {n : ℕ} {r : ℝ} (hn : 4 ≤ n) (hr : 0 < r)
    (hk : Nat.floor (r * n) = n - 1) :
    coeMax r n (Nat.choose n 2 - 2) = n - 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [coeMax_le_iff]
    intro G hG
    rw [mem_graphClass_iff] at hG
    have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have hchoose2 : 2 ≤ Nat.choose n 2 := by
      have h := Nat.choose_le_choose 2 hn
      exact (by decide : 2 ≤ Nat.choose 4 2).trans h
    have hsdiff_pos : 0 < ((⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset).card := by
      rw [Finset.card_sdiff_of_subset hsub, htop, hG]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hsdiff_pos
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, top_adj] at he
      exact coe_le_sub_two_of_nonadj (by omega) hr hk he.1 he.2
  · let e₁ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
    let e₂ : Sym2 (Fin n) := s(⟨2, by omega⟩, ⟨3, by omega⟩)
    have he₁ : e₁ ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by
      simp [e₁, Fin.ext_iff]
    have he₂ : e₂ ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by
      simp [e₂, Fin.ext_iff]
    have hdisj : Disjoint e₁.toFinset e₂.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [e₁, Sym2.mem_toFinset, Sym2.mem_iff, Fin.ext_iff] at hx1
      simp only [e₂, Sym2.mem_toFinset, Sym2.mem_iff, Fin.ext_iff] at hx2
      omega
    obtain ⟨hmem, hcoe⟩ :=
      coe_completeGraph_deleteEdges_disjoint_pair hn hr hk he₁ he₂ hdisj
    exact hcoe ▸ le_coeMax hmem

/-- Concrete instance of the near-complete example at `n = 4, r = 3 / 4`:
`coeMax (3 / 4 : ℝ) 4 4 = 2 < 3 = coeMax (3 / 4 : ℝ) 4 6`. -/
theorem coeMax_three_fourths_four_four :
    coeMax (3 / 4 : ℝ) 4 4 = 2 ∧ coeMax (3 / 4 : ℝ) 4 6 = 3 := by
  have hk : Nat.floor ((3 / 4 : ℝ) * ((4 : ℕ) : ℝ)) = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have h1 := coeMax_choose_two_sub_two (n := 4) (r := 3 / 4) (by omega) (by norm_num) hk
  have h2 := coeMax_choose_two (n := 4) (p := 1) (q := 1) (r := 3 / 4) (by norm_num)
    (by rw [hk]) (by rw [hk]; omega)
  have hc4 : Nat.choose 4 2 = 6 := by decide
  rw [hc4] at h1 h2
  rw [hk] at h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2106_16242
