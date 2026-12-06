module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.SignCrossing

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Two-Vertex Subdivision and Weight-$k$ Parallel Fan Gadgets

Proves that replacing an edge `s(u, v)` of a weighted graph `G` by `k` internally disjoint
length-3 paths `u — (i, 0) — (i, 1) — v` of weight `1` replaces the weight of `s(u, v)` by
`(k : R)` (`perfMatchWeighted_replaceEdgeWithFan`), with `k = 1` giving 2-vertex edge subdivision
(`perfMatchWeighted_subdivideEdge2`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 4. Two-Vertex Edge Subdivision and Weight-$k$ Parallel Fan Gadgets -/

section SubdivisionAndFan

variable {V : Type*}

/-- Replacing edge `s(u, v)` of `G` by `k` internally disjoint length-3 paths
`u — (i, 0) — (i, 1) — v` (`i : Fin k`). For `k = 0`, deletes edge `s(u, v)`; for `k = 1`,
this is 2-vertex edge subdivision (`u — a — b — v`). -/
@[expose]
def replaceEdgeWithFan (G : SimpleGraph V) (u v : V) (k : ℕ) :
    SimpleGraph (V ⊕ Fin k × Fin 2) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b ∧ s(a, b) ≠ s(u, v)
    | Sum.inl a, Sum.inr (i, b) => (a = u ∧ b = 0) ∨ (a = v ∧ b = 1)
    | Sum.inr (i, b), Sum.inl a => (a = u ∧ b = 0) ∨ (a = v ∧ b = 1)
    | Sum.inr (i, b), Sum.inr (j, c) => i = j ∧ b ≠ c
  symm := ⟨by
    rintro (a | ⟨i, b⟩) (c | ⟨j, d⟩) h
    · exact ⟨h.1.symm, fun h' ↦ h.2 (by rwa [Sym2.eq_swap] at h')⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, b⟩) h
    · exact G.loopless.irrefl a h.1
    · exact h.2 rfl⟩

/-- Weight function on `replaceEdgeWithFan G u v k`: keeps `w` on `G` and puts weight `1` on all
fan edges. -/
@[expose]
def replaceEdgeWithFanWeight {R : Type*} [Ring R] (w : Sym2 V → R) (k : ℕ) :
    Sym2 (V ⊕ Fin k × Fin 2) → R :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inl b => w s(a, b)
    | _, _ => 1, by
    rintro (a | _) (b | _)
    · exact congrArg w Sym2.eq_swap
    · rfl
    · rfl
    · rfl⟩

theorem replaceEdgeWithFan_adj_inl_inl (G : SimpleGraph V) (u v : V) (k : ℕ) (a b : V) :
    (replaceEdgeWithFan G u v k).Adj (Sum.inl a) (Sum.inl b) ↔
      G.Adj a b ∧ s(a, b) ≠ s(u, v) := Iff.rfl

theorem replaceEdgeWithFan_adj_inl_inr (G : SimpleGraph V) (u v : V) (k : ℕ) (a : V)
    (i : Fin k) (b : Fin 2) :
    (replaceEdgeWithFan G u v k).Adj (Sum.inl a) (Sum.inr (i, b)) ↔
      (a = u ∧ b = 0) ∨ (a = v ∧ b = 1) := Iff.rfl

theorem replaceEdgeWithFan_adj_inr_inl (G : SimpleGraph V) (u v : V) (k : ℕ) (a : V)
    (i : Fin k) (b : Fin 2) :
    (replaceEdgeWithFan G u v k).Adj (Sum.inr (i, b)) (Sum.inl a) ↔
      (a = u ∧ b = 0) ∨ (a = v ∧ b = 1) := Iff.rfl

theorem replaceEdgeWithFan_adj_inr_inr (G : SimpleGraph V) (u v : V) (k : ℕ)
    (i j : Fin k) (b c : Fin 2) :
    (replaceEdgeWithFan G u v k).Adj (Sum.inr (i, b)) (Sum.inr (j, c)) ↔
      i = j ∧ b ≠ c := Iff.rfl

/-- **Weight-$k$ Parallel Fan Evaluation Lemma**: replacing an edge `s(u, v)` of `G` by `k`
internally disjoint length-3 paths of weight `1` replaces the weight of `s(u, v)` by `(k : R)`. -/
theorem perfMatchWeighted_replaceEdgeWithFan {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) (u v : V) (huv : G.Adj u v) (k : ℕ) :
    perfMatchWeighted (replaceEdgeWithFan G u v k) (replaceEdgeWithFanWeight w k) =
      perfMatchWeighted G
        (let : DecidableEq V := Classical.decEq V; Function.update w s(u, v) (k : R)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (PerfectMatchingEdges (replaceEdgeWithFan G u v k)) := Fintype.ofFinite _
  have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
  rw [perfMatchWeighted_eq_sum_edges, perfMatchWeighted_eq_sum_edges]
  -- Partition perfect matchings of `replaceEdgeWithFan G u v k` into:
  -- (A) `0` fan paths used (every `(i, 0)` matches `(i, 1)`): bijection with `M ∈ PM(G)` not
  --     containing `s(u, v)` (1 matching per `M`);
  -- (B) `1` fan path `i₀ : Fin k` used (`u` matches `(i₀, 0)`, `v` matches `(i₀, 1)`, all other
  --     `i ≠ i₀` match `(i, 0) — (i, 1)`): bijection with `(M, i₀)` where `s(u, v) ∈ M` (`k` per
  -- `M`).
  let A_G := {M : PerfectMatchingEdges G // s(u, v) ∉ M.1}
  let B_G := {M : PerfectMatchingEdges G // s(u, v) ∈ M.1}
  let fanBridge : Fin k → Sym2 (V ⊕ Fin k × Fin 2) := fun i ↦
    s(Sum.inr (i, 0), Sum.inr (i, 1))
  let fanL : Fin k → Sym2 (V ⊕ Fin k × Fin 2) := fun i ↦ s(Sum.inl u, Sum.inr (i, 0))
  let fanR : Fin k → Sym2 (V ⊕ Fin k × Fin 2) := fun i ↦ s(Sum.inl v, Sum.inr (i, 1))
  let mkA : A_G → Finset (Sym2 (V ⊕ Fin k × Fin 2)) := fun M ↦
    M.1.1.image (Sym2.map Sum.inl) ∪ Finset.univ.image fanBridge
  let mkB : B_G × Fin k → Finset (Sym2 (V ⊕ Fin k × Fin 2)) := fun ⟨M, i₀⟩ ↦
    (M.1.1.erase s(u, v)).image (Sym2.map Sum.inl) ∪
      (Finset.univ.erase i₀).image fanBridge ∪ {fanL i₀, fanR i₀}
  have hbridge_inj : Function.Injective fanBridge := fun i j h ↦ by
    simp only [fanBridge, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.1
    · exact h1.1
  have hA_pm : ∀ M : A_G, (∀ e ∈ mkA M, e ∈ (replaceEdgeWithFan G u v k).edgeSet) ∧
      ∀ x : V ⊕ Fin k × Fin 2, ((mkA M).filter (fun e ↦ x ∈ e)).card = 1 := by
    intro M
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with hm | hm
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hm
        have hne : e0 ≠ s(u, v) := fun h ↦ M.2 (h ▸ he0)
        have hed := M.1.2.1 e0 he0
        induction e0 using Sym2.ind with | _ a b => exact ⟨hed, hne⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨rfl, by decide⟩
    · intro x
      have hdisj : Disjoint (M.1.1.image (Sym2.map Sum.inl)) (Finset.univ.image fanBridge) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
        induction e0 using Sym2.ind with | _ a b => simp [fanBridge] at hi
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      rcases x with a | ⟨i, b⟩
      · have h2 : ((Finset.univ.image fanBridge).filter (fun e ↦ Sum.inl a ∈ e)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; simp [fanBridge]
        have h1 : ((M.1.1.image (Sym2.map (Sum.inl : V → V ⊕ Fin k × Fin 2))).filter
            (fun e ↦ Sum.inl a ∈ e)).card = (M.1.1.filter (fun e ↦ a ∈ e)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _
            (Sym2.map.injective Sum.inl_injective)]
          congr 1; ext e; induction e using Sym2.ind with | _ c d => simp
        rw [h1, h2, add_zero]; exact M.1.2.2 a
      · have h1 : ((M.1.1.image (Sym2.map Sum.inl)).filter
            (fun e ↦ Sum.inr (i, b) ∈ e)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he; obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp he
          induction e0 using Sym2.ind with | _ c d => simp
        have h2 : ((Finset.univ.image fanBridge).filter
            (fun e ↦ Sum.inr (i, b) ∈ e)).card = 1 := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ hbridge_inj]
          have hfilt : (Finset.univ.filter fun j : Fin k ↦ Sum.inr (i, b) ∈ fanBridge j) = {i} := by
            ext j; fin_cases b <;> simp [fanBridge, eq_comm]
          rw [hfilt, Finset.card_singleton]
        rw [h1, h2, zero_add]
  have hB_pm : ∀ p : B_G × Fin k,
      (∀ e ∈ mkB p, e ∈ (replaceEdgeWithFan G u v k).edgeSet) ∧
      ∀ x : V ⊕ Fin k × Fin 2, ((mkB p).filter (fun e ↦ x ∈ e)).card = 1 := by
    rintro ⟨M, i₀⟩
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_union.mp he1 with hm | hm
        · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hne, heM⟩ := Finset.mem_erase.mp he0
          have hed := M.1.2.1 e0 heM
          induction e0 using Sym2.ind with | _ a b => exact ⟨hed, hne⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
          exact ⟨rfl, by decide⟩
      · rcases Finset.mem_insert.mp he2 with rfl | h2
        · exact Or.inl ⟨rfl, rfl⟩
        · rw [Finset.mem_singleton.mp h2]; exact Or.inr ⟨rfl, rfl⟩
    · intro x
      have hdisj1 : Disjoint ((M.1.1.erase s(u, v)).image (Sym2.map Sum.inl))
          ((Finset.univ.erase i₀).image fanBridge) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
        induction e0 using Sym2.ind with | _ a b => simp [fanBridge] at hi
      have hdisj2 : Disjoint (((M.1.1.erase s(u, v)).image (Sym2.map Sum.inl)) ∪
          ((Finset.univ.erase i₀).image fanBridge)) {fanL i₀, fanR i₀} := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_insert.mp h2 with rfl | h2
        · rcases Finset.mem_union.mp h1 with hm | hm
          · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
            induction e0 using Sym2.ind with | _ a b => simp [fanL] at he0
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanL] at hi
        · rw [Finset.mem_singleton.mp h2] at h1
          rcases Finset.mem_union.mp h1 with hm | hm
          · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
            induction e0 using Sym2.ind with | _ a b => simp [fanR] at he0
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanR] at hi
      rw [Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj2),
        Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1)]
      rcases x with a | ⟨i, b⟩
      · have h2 : (((Finset.univ.erase i₀).image fanBridge).filter
            (fun e ↦ Sum.inl a ∈ e)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; simp [fanBridge]
        have h1 : (((M.1.1.erase s(u, v)).image
            (Sym2.map (Sum.inl : V → V ⊕ Fin k × Fin 2))).filter
            (fun e ↦ Sum.inl a ∈ e)).card =
            ((M.1.1.erase s(u, v)).filter (fun e ↦ a ∈ e)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _
            (Sym2.map.injective Sum.inl_injective)]
          congr 1; ext e; induction e using Sym2.ind with | _ c d => simp
        rw [h1, h2, add_zero]
        have hMuv := M.2
        have hcardM := M.1.2.2 a
        have hsplit : M.1.1 = insert s(u, v) (M.1.1.erase s(u, v)) :=
          (Finset.insert_erase hMuv).symm
        by_cases hau : a = u
        · rw [hau] at hcardM ⊢
          have hne : u ≠ v := huv.ne
          have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
              (fun e ↦ Sum.inl u ∈ e)).card = 1 := by
            have : (({fanL i₀, fanR i₀} : Finset _).filter (fun e ↦ Sum.inl u ∈ e)) =
                {fanL i₀} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hm⟩
                · rfl
                · simp [fanR, hne] at hm
              · rintro rfl; exact ⟨Or.inl rfl, by simp [fanL]⟩
            rw [this, Finset.card_singleton]
          rw [hsplit, Finset.filter_insert] at hcardM
          have hnm : s(u, v) ∉ (M.1.1.erase s(u, v)).filter (fun e ↦ u ∈ e) := by simp
          simp only [Sym2.mem_mk_left, ↓reduceIte] at hcardM
          rw [Finset.card_insert_of_notMem hnm] at hcardM
          omega
        · by_cases hav : a = v
          · rw [hav] at hcardM ⊢
            have hne : v ≠ u := huv.ne.symm
            have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
                (fun e ↦ Sum.inl v ∈ e)).card = 1 := by
              have : (({fanL i₀, fanR i₀} : Finset _).filter (fun e ↦ Sum.inl v ∈ e)) =
                  {fanR i₀} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hm⟩
                  · simp [fanL, hne] at hm
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, by simp [fanR]⟩
              rw [this, Finset.card_singleton]
            rw [hsplit, Finset.filter_insert] at hcardM
            have hnm : s(u, v) ∉ (M.1.1.erase s(u, v)).filter (fun e ↦ v ∈ e) := by simp
            simp only [Sym2.mem_mk_right, ↓reduceIte] at hcardM
            rw [Finset.card_insert_of_notMem hnm] at hcardM
            omega
          · have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
                (fun e ↦ Sum.inl a ∈ e)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he
              rcases Finset.mem_insert.mp he with rfl | he
              · simp [fanL, hau]
              · rw [Finset.mem_singleton.mp he]; simp [fanR, hav]
            rw [hsplit, Finset.filter_insert] at hcardM
            have hnotmem : a ∉ s(u, v) := by simp [Sym2.mem_iff, hau, hav]
            simp only [hnotmem, ↓reduceIte] at hcardM
            omega
      · have h1 : (((M.1.1.erase s(u, v)).image (Sym2.map Sum.inl)).filter
            (fun e ↦ Sum.inr (i, b) ∈ e)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he; obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp he
          induction e0 using Sym2.ind with | _ c d => simp
        rw [h1, zero_add]
        by_cases hi : i = i₀
        · subst hi
          have h2 : (((Finset.univ.erase i).image fanBridge).filter
              (fun e ↦ Sum.inr (i, b) ∈ e)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
            have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
            fin_cases b <;> simp [fanBridge, Ne.symm hjne]
          have h3 : (({fanL i, fanR i} : Finset _).filter
              (fun e ↦ Sum.inr (i, b) ∈ e)).card = 1 := by
            fin_cases b
            · change (({fanL i, fanR i} : Finset _).filter
                (fun e ↦ Sum.inr (i, 0) ∈ e)).card = 1
              have : (({fanL i, fanR i} : Finset _).filter
                  (fun e ↦ Sum.inr (i, 0) ∈ e)) = {fanL i} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · rfl
                  · simp [fanR] at h
                · rintro rfl; exact ⟨Or.inl rfl, by simp [fanL]⟩
              rw [this, Finset.card_singleton]
            · change (({fanL i, fanR i} : Finset _).filter
                (fun e ↦ Sum.inr (i, 1) ∈ e)).card = 1
              have : (({fanL i, fanR i} : Finset _).filter
                  (fun e ↦ Sum.inr (i, 1) ∈ e)) = {fanR i} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · simp [fanL] at h
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, by simp [fanR]⟩
              rw [this, Finset.card_singleton]
          rw [h2, h3]
        · have h2 : (((Finset.univ.erase i₀).image fanBridge).filter
              (fun e ↦ Sum.inr (i, b) ∈ e)).card = 1 := by
            rw [Finset.filter_image, Finset.card_image_of_injective _ hbridge_inj]
            have : ((Finset.univ.erase i₀).filter
                fun j : Fin k ↦ Sum.inr (i, b) ∈ fanBridge j) = {i} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                Finset.mem_singleton, and_true]
              fin_cases b
              · change (j ≠ i₀ ∧ Sum.inr (i, 0) ∈ fanBridge j) ↔ j = i
                simp only [fanBridge, Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq,
                  Fin.reduceEq, and_false, or_false]
                exact ⟨fun h ↦ h.2.1.symm, fun h ↦ ⟨h ▸ hi, ⟨h.symm, trivial⟩⟩⟩
              · change (j ≠ i₀ ∧ Sum.inr (i, 1) ∈ fanBridge j) ↔ j = i
                simp only [fanBridge, Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq,
                  Fin.reduceEq, and_false, false_or]
                exact ⟨fun h ↦ h.2.1.symm, fun h ↦ ⟨h ▸ hi, ⟨h.symm, trivial⟩⟩⟩
            rw [this, Finset.card_singleton]
          have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
              (fun e ↦ Sum.inr (i, b) ∈ e)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he
            · simp [fanL, hi]
            · rw [Finset.mem_singleton.mp he]; simp [fanR, hi]
          rw [h2, h3]
  -- Now construct the explicit bijection `A_G ⊕ (B_G × Fin k) ≃ PerfectMatchingEdges
  -- (replaceEdgeWithFan G u v k)`.
  let toPM : A_G ⊕ (B_G × Fin k) → PerfectMatchingEdges (replaceEdgeWithFan G u v k)
    | Sum.inl M => ⟨mkA M, ⟨(hA_pm M).1, fun x ↦ by convert (hA_pm M).2 x⟩⟩
    | Sum.inr p => ⟨mkB p, ⟨(hB_pm p).1, fun x ↦ by convert (hB_pm p).2 x⟩⟩
  have hbij : Function.Bijective toPM := by
    constructor
    · intro x y hxy
      have hset : (toPM x).1 = (toPM y).1 := congrArg Subtype.val hxy
      rcases x with M₁ | ⟨M₁, i₁⟩ <;> rcases y with M₂ | ⟨M₂, i₂⟩
      · refine congrArg Sum.inl (Subtype.ext (Subtype.ext ?_))
        ext e
        have hm := Finset.ext_iff.mp hset (Sym2.map Sum.inl e)
        have hn : ∀ (S : Finset (Fin k)), Sym2.map Sum.inl e ∉ S.image fanBridge := fun S hm' ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm'
          induction e using Sym2.ind with | _ a b => simp [fanBridge] at hi
        simpa [toPM, mkA, hn, (Sym2.map.injective Sum.inl_injective).eq_iff] using hm
      · exfalso
        have hmem : fanL i₂ ∈ mkA M₁ := by
          change fanL i₂ ∈ (toPM (Sum.inl M₁)).1; rw [hset]; simp [toPM, mkB]
        rcases Finset.mem_union.mp hmem with hm | hm
        · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
          induction e0 using Sym2.ind with | _ a b => simp [fanL] at he0
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanL] at hi
      · exfalso
        have hmem : fanL i₁ ∈ mkA M₂ := by
          change fanL i₁ ∈ (toPM (Sum.inl M₂)).1; rw [← hset]; simp [toPM, mkB]
        rcases Finset.mem_union.mp hmem with hm | hm
        · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
          induction e0 using Sym2.ind with | _ a b => simp [fanL] at he0
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanL] at hi
      · have hi : i₁ = i₂ := by
          have hmem : fanL i₁ ∈ mkB (M₂, i₂) := by
            change fanL i₁ ∈ (toPM (Sum.inr (M₂, i₂))).1; rw [← hset]; simp [toPM, mkB]
          rcases Finset.mem_union.mp hmem with hm | hm
          · rcases Finset.mem_union.mp hm with hm | hm
            · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
              induction e0 using Sym2.ind with | _ a b => simp [fanL] at he0
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanL] at hi
          · rcases Finset.mem_insert.mp hm with h1 | h1
            · simp only [fanL, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq,
                reduceCtorEq, false_and, or_false] at h1
              exact h1.2.1
            · have h2 := Finset.mem_singleton.mp h1
              simp [fanL, fanR] at h2
        subst hi
        refine congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext ?_)) rfl)
        ext e
        by_cases he : e = s(u, v)
        · subst he; exact ⟨fun _ ↦ M₂.2, fun _ ↦ M₁.2⟩
        · have hm := Finset.ext_iff.mp hset (Sym2.map Sum.inl e)
          have hn1 : Sym2.map Sum.inl e ∉ (Finset.univ.erase i₁).image fanBridge := fun h ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
            induction e using Sym2.ind with | _ a b => simp [fanBridge] at hj
          have hn2L : Sym2.map Sum.inl e ≠ fanL i₁ := by
            induction e using Sym2.ind with | _ a b => simp [fanL]
          have hn2R : Sym2.map Sum.inl e ≠ fanR i₁ := by
            induction e using Sym2.ind with | _ a b => simp [fanR]
          simpa [toPM, mkB, hn1, hn2L, hn2R, he,
            (Sym2.map.injective Sum.inl_injective).eq_iff] using hm
    · intro E
      have hE22 : ∀ x : V ⊕ Fin k × Fin 2, (E.1.filter (fun e ↦ x ∈ e)).card = 1 :=
        fun x ↦ by convert E.2.2 x
      -- Check whether every `i : Fin k` has `fanBridge i ∈ E.1`, or some `i₀` has `fanL i₀ ∈ E.1`.
      have hfan_dichot : ∀ i : Fin k,
          (fanBridge i ∈ E.1 ∧ fanL i ∉ E.1 ∧ fanR i ∉ E.1) ∨
          (fanBridge i ∉ E.1 ∧ fanL i ∈ E.1 ∧ fanR i ∈ E.1) := by
        intro i
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp (hE22 (Sum.inr (i, 0)))
        have he0_mem : e0 ∈ E.1.filter (fun e ↦ Sum.inr (i, 0) ∈ e) := by
          rw [he0]; exact Finset.mem_singleton_self e0
        obtain ⟨he0E, h0in⟩ := Finset.mem_filter.mp he0_mem
        obtain ⟨w0, rfl⟩ := Sym2.mem_iff_exists.mp h0in
        have hadj0 : (replaceEdgeWithFan G u v k).Adj (Sum.inr (i, 0)) w0 :=
          (replaceEdgeWithFan G u v k).mem_edgeSet.mp (E.2.1 _ he0E)
        rcases w0 with a | ⟨j, b⟩
        · simp only [replaceEdgeWithFan] at hadj0
          rcases hadj0 with ⟨hau, _⟩ | ⟨_, h⟩
          · -- `fanL i ∈ E.1`
            have hL : fanL i ∈ E.1 := by
              rw [hau] at he0E; dsimp only [fanL]; rwa [Sym2.eq_swap] at he0E
            have hnoB : fanBridge i ∉ E.1 := by
              intro hB
              have h1 : fanBridge i ∈ E.1.filter (fun e ↦ Sum.inr (i, 0) ∈ e) :=
                Finset.mem_filter.mpr ⟨hB, Sym2.mem_mk_left _ _⟩
              rw [he0, Finset.mem_singleton] at h1
              simp [fanBridge] at h1
            obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp (hE22 (Sum.inr (i, 1)))
            have he1_mem : e1 ∈ E.1.filter (fun e ↦ Sum.inr (i, 1) ∈ e) := by
              rw [he1]; exact Finset.mem_singleton_self e1
            obtain ⟨he1E, h1in⟩ := Finset.mem_filter.mp he1_mem
            obtain ⟨w1, rfl⟩ := Sym2.mem_iff_exists.mp h1in
            have hadj1 : (replaceEdgeWithFan G u v k).Adj (Sum.inr (i, 1)) w1 :=
              (replaceEdgeWithFan G u v k).mem_edgeSet.mp (E.2.1 _ he1E)
            rcases w1 with a1 | ⟨j1, b1⟩
            · simp only [replaceEdgeWithFan] at hadj1
              rcases hadj1 with ⟨_, h⟩ | ⟨hav, _⟩
              · simp at h
              · exact Or.inr ⟨hnoB, hL, by
                  rw [hav] at he1E; dsimp only [fanR]; rwa [Sym2.eq_swap] at he1E⟩
            · simp only [replaceEdgeWithFan] at hadj1
              rcases hadj1 with ⟨rfl, hb1⟩
              have hb0 : b1 = 0 := by fin_cases b1 <;> simp_all
              subst hb0
              exact (hnoB (by dsimp only [fanBridge]; rwa [Sym2.eq_swap] at he1E)).elim
          · simp at h
        · simp only [replaceEdgeWithFan] at hadj0
          rcases hadj0 with ⟨rfl, hb⟩
          have hb1 : b = 1 := by fin_cases b <;> simp_all
          subst hb1
          have hB : fanBridge i ∈ E.1 := he0E
          have hnoL : fanL i ∉ E.1 := by
            intro hL
            have h1 : fanL i ∈ E.1.filter (fun e ↦ Sum.inr (i, 0) ∈ e) :=
              Finset.mem_filter.mpr ⟨hL, Sym2.mem_mk_right _ _⟩
            rw [he0, Finset.mem_singleton] at h1
            simp [fanL] at h1
          have hnoR : fanR i ∉ E.1 := by
            intro hR
            obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp (hE22 (Sum.inr (i, 1)))
            have h1 : fanR i ∈ E.1.filter (fun e ↦ Sum.inr (i, 1) ∈ e) :=
              Finset.mem_filter.mpr ⟨hR, Sym2.mem_mk_right _ _⟩
            have h2 : fanBridge i ∈ E.1.filter (fun e ↦ Sum.inr (i, 1) ∈ e) :=
              Finset.mem_filter.mpr ⟨hB, Sym2.mem_mk_right _ _⟩
            rw [he1, Finset.mem_singleton] at h1 h2
            have heq := h1.trans h2.symm
            simp [fanR, fanBridge] at heq
          exact Or.inl ⟨hB, hnoL, hnoR⟩
      by_cases hex : ∃ i₀ : Fin k, fanL i₀ ∈ E.1
      · obtain ⟨i₀, hi₀⟩ := hex
        have hi₀R : fanR i₀ ∈ E.1 := by
          rcases hfan_dichot i₀ with ⟨_, hno, _⟩ | ⟨_, _, hR⟩
          · exact (hno hi₀).elim
          · exact hR
        have hother : ∀ j : Fin k, j ≠ i₀ → fanBridge j ∈ E.1 ∧ fanL j ∉ E.1 ∧ fanR j ∉ E.1 := by
          intro j hj
          rcases hfan_dichot j with h | ⟨_, hLj, _⟩
          · exact h
          · exfalso
            obtain ⟨eu, heu⟩ := Finset.card_eq_one.mp (hE22 (Sum.inl u))
            have h1 : fanL i₀ ∈ E.1.filter (fun e ↦ Sum.inl u ∈ e) :=
              Finset.mem_filter.mpr ⟨hi₀, Sym2.mem_mk_left _ _⟩
            have h2 : fanL j ∈ E.1.filter (fun e ↦ Sum.inl u ∈ e) :=
              Finset.mem_filter.mpr ⟨hLj, Sym2.mem_mk_left _ _⟩
            rw [heu, Finset.mem_singleton] at h1 h2
            have heq := h2.trans h1.symm
            simp only [fanL, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq,
              reduceCtorEq, false_and, or_false] at heq
            exact hj heq.2.1
        let Eo : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ Sym2.map Sum.inl e ∈ E.1)
        have hnot_uv : s(u, v) ∉ Eo := fun hm ↦ by
          have h1 := E.2.1 _ (Finset.mem_filter.mp hm).2
          exact h1.2 rfl
        have hE_eq : E.1 = Eo.image (Sym2.map Sum.inl) ∪
            (Finset.univ.erase i₀).image fanBridge ∪ {fanL i₀, fanR i₀} := by
          ext x
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Eo]
          constructor
          · intro hx
            have hG := E.2.1 x hx
            induction x using Sym2.ind with
            | _ p q =>
              rcases p with p | ⟨ip, bp⟩ <;> rcases q with q | ⟨iq, bq⟩
              · exact Or.inl (Or.inl ⟨s(p, q), hx, rfl⟩)
              · simp only [SimpleGraph.mem_edgeSet, replaceEdgeWithFan] at hG
                rcases hG with ⟨hpu, rfl⟩ | ⟨hpv, rfl⟩
                · subst hpu
                  have : iq = i₀ := by by_contra hne; exact (hother iq hne).2.1 hx
                  subst this; exact Or.inr (Or.inl rfl)
                · subst hpv
                  have : iq = i₀ := by by_contra hne; exact (hother iq hne).2.2 hx
                  subst this; exact Or.inr (Or.inr rfl)
              · simp only [SimpleGraph.mem_edgeSet, replaceEdgeWithFan] at hG
                rcases hG with ⟨hqu, rfl⟩ | ⟨hqv, rfl⟩
                · subst hqu
                  have : ip = i₀ := by
                    by_contra hne
                    exact (hother ip hne).2.1 (by dsimp only [fanL]; rwa [Sym2.eq_swap])
                  subst this; exact Or.inr (Or.inl Sym2.eq_swap)
                · subst hqv
                  have : ip = i₀ := by
                    by_contra hne
                    exact (hother ip hne).2.2 (by dsimp only [fanR]; rwa [Sym2.eq_swap])
                  subst this; exact Or.inr (Or.inr Sym2.eq_swap)
              · simp only [SimpleGraph.mem_edgeSet, replaceEdgeWithFan] at hG
                rcases hG with ⟨rfl, hne⟩
                have hne0 : ip ≠ i₀ := by
                  intro heq; subst heq
                  rcases hfan_dichot ip with ⟨_, hno, _⟩ | ⟨hnoB, _, _⟩
                  · exact hno hi₀
                  · fin_cases bp <;> fin_cases bq
                    · exact hne rfl
                    · exact hnoB hx
                    · exact hnoB (by dsimp only [fanBridge]; rwa [Sym2.eq_swap] at hx)
                    · exact hne rfl
                refine Or.inl (Or.inr ⟨ip, ⟨hne0, trivial⟩, ?_⟩)
                fin_cases bp <;> fin_cases bq
                · exact (hne rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne rfl).elim
          · rintro ((⟨e0, he0, rfl⟩ | ⟨j, hj, rfl⟩) | (rfl | rfl))
            · exact he0
            · exact (hother j hj.1).1
            · exact hi₀
            · exact hi₀R
        have hM_pm : (∀ e ∈ insert s(u, v) Eo, e ∈ G.edgeSet) ∧
            ∀ a : V, ((insert s(u, v) Eo).filter (fun e ↦ a ∈ e)).card = 1 := by
          refine ⟨fun e he ↦ ?_, fun a ↦ ?_⟩
          · rcases Finset.mem_insert.mp he with rfl | he
            · exact G.mem_edgeSet.mpr huv
            · have h1 := E.2.1 _ (Finset.mem_filter.mp he).2
              induction e using Sym2.ind with | _ x y => exact h1.1
          · have hEa := hE22 (Sum.inl a)
            have hdisj1 : Disjoint (Eo.image (Sym2.map Sum.inl))
                ((Finset.univ.erase i₀).image fanBridge) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
              induction e0 using Sym2.ind with | _ c d => simp [fanBridge] at hj
            have hdisj2 : Disjoint ((Eo.image (Sym2.map Sum.inl)) ∪
                ((Finset.univ.erase i₀).image fanBridge)) {fanL i₀, fanR i₀} := by
              rw [Finset.disjoint_left]; intro e h1 h2
              rcases Finset.mem_insert.mp h2 with rfl | h2
              · rcases Finset.mem_union.mp h1 with hm | hm
                · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
                  induction e0 using Sym2.ind with | _ c d => simp [fanL] at he0
                · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanL] at hj
              · rw [Finset.mem_singleton.mp h2] at h1
                rcases Finset.mem_union.mp h1 with hm | hm
                · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
                  induction e0 using Sym2.ind with | _ c d => simp [fanR] at he0
                · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanR] at hj
            rw [hE_eq, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj2),
              Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1)] at hEa
            have h2 : (((Finset.univ.erase i₀).image fanBridge).filter
                (fun e ↦ Sum.inl a ∈ e)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; simp [fanBridge]
            have h1 : ((Eo.image (Sym2.map (Sum.inl : V → V ⊕ Fin k × Fin 2))).filter
                (fun e ↦ Sum.inl a ∈ e)).card = (Eo.filter (fun e ↦ a ∈ e)).card := by
              rw [Finset.filter_image, Finset.card_image_of_injective _
                (Sym2.map.injective Sum.inl_injective)]
              congr 1; ext e; induction e using Sym2.ind with | _ c d => simp
            rw [h1, h2, add_zero] at hEa
            rw [Finset.filter_insert]
            by_cases hau : a = u
            · rw [hau] at hEa ⊢
              have hne : u ≠ v := huv.ne
              have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
                  (fun e ↦ Sum.inl u ∈ e)).card = 1 := by
                have : (({fanL i₀, fanR i₀} : Finset _).filter (fun e ↦ Sum.inl u ∈ e)) =
                    {fanL i₀} := by
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, h⟩
                    · rfl
                    · simp [fanR, hne] at h
                  · rintro rfl; exact ⟨Or.inl rfl, by simp [fanL]⟩
                rw [this, Finset.card_singleton]
              have hnm : s(u, v) ∉ Eo.filter (fun e ↦ u ∈ e) := by simp [hnot_uv]
              simp only [Sym2.mem_mk_left, ↓reduceIte]
              rw [Finset.card_insert_of_notMem hnm]
              omega
            · by_cases hav : a = v
              · rw [hav] at hEa ⊢
                have hne : v ≠ u := huv.ne.symm
                have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
                    (fun e ↦ Sum.inl v ∈ e)).card = 1 := by
                  have : (({fanL i₀, fanR i₀} : Finset _).filter (fun e ↦ Sum.inl v ∈ e)) =
                      {fanR i₀} := by
                    ext e
                    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, h⟩
                      · simp [fanL, hne] at h
                      · rfl
                    · rintro rfl; exact ⟨Or.inr rfl, by simp [fanR]⟩
                  rw [this, Finset.card_singleton]
                have hnm : s(u, v) ∉ Eo.filter (fun e ↦ v ∈ e) := by simp [hnot_uv]
                simp only [Sym2.mem_mk_right, ↓reduceIte]
                rw [Finset.card_insert_of_notMem hnm]
                omega
              · have h3 : (({fanL i₀, fanR i₀} : Finset _).filter
                    (fun e ↦ Sum.inl a ∈ e)).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro e he
                  rcases Finset.mem_insert.mp he with rfl | he
                  · simp [fanL, hau]
                  · rw [Finset.mem_singleton.mp he]; simp [fanR, hav]
                have hnotmem : a ∉ s(u, v) := by simp [Sym2.mem_iff, hau, hav]
                simp only [hnotmem, ↓reduceIte]
                omega
        refine ⟨Sum.inr (⟨⟨insert s(u, v) Eo, hM_pm⟩, Finset.mem_insert_self _ _⟩, i₀), ?_⟩
        apply Subtype.ext
        simp only [toPM, mkB, Finset.erase_insert hnot_uv]
        exact hE_eq.symm
      · push Not at hex
        have hall : ∀ i : Fin k, fanBridge i ∈ E.1 ∧ fanL i ∉ E.1 ∧ fanR i ∉ E.1 := fun i ↦ by
          rcases hfan_dichot i with h | ⟨_, hL, _⟩
          · exact h
          · exact (hex i hL).elim
        let Eo : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ Sym2.map Sum.inl e ∈ E.1)
        have hE_eq : E.1 = Eo.image (Sym2.map Sum.inl) ∪ Finset.univ.image fanBridge := by
          ext x
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Eo]
          constructor
          · intro hx
            have hG := E.2.1 x hx
            induction x using Sym2.ind with
            | _ p q =>
              rcases p with p | ⟨ip, bp⟩ <;> rcases q with q | ⟨iq, bq⟩
              · exact Or.inl ⟨s(p, q), hx, rfl⟩
              · simp only [SimpleGraph.mem_edgeSet, replaceEdgeWithFan] at hG
                rcases hG with ⟨hpu, rfl⟩ | ⟨hpv, rfl⟩
                · subst hpu; exact ((hall iq).2.1 hx).elim
                · subst hpv; exact ((hall iq).2.2 hx).elim
              · simp only [SimpleGraph.mem_edgeSet, replaceEdgeWithFan] at hG
                rcases hG with ⟨hqu, rfl⟩ | ⟨hqv, rfl⟩
                · subst hqu
                  exact ((hall ip).2.1 (by dsimp only [fanL]; rwa [Sym2.eq_swap])).elim
                · subst hqv
                  exact ((hall ip).2.2 (by dsimp only [fanR]; rwa [Sym2.eq_swap])).elim
              · simp only [SimpleGraph.mem_edgeSet, replaceEdgeWithFan] at hG
                rcases hG with ⟨rfl, hne⟩
                refine Or.inr ⟨ip, ?_⟩
                fin_cases bp <;> fin_cases bq
                · exact (hne rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne rfl).elim
          · rintro (⟨e0, he0, rfl⟩ | ⟨j, rfl⟩)
            · exact he0
            · exact (hall j).1
        have hM_pm : (∀ e ∈ Eo, e ∈ G.edgeSet) ∧ ∀ a : V, (Eo.filter (fun e ↦ a ∈ e)).card = 1 := by
          refine ⟨fun e he ↦ ?_, fun a ↦ ?_⟩
          · have h1 := E.2.1 _ (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with | _ x y => exact h1.1
          · have hEa := hE22 (Sum.inl a)
            have hdisj : Disjoint (Eo.image (Sym2.map Sum.inl)) (Finset.univ.image fanBridge) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
              induction e0 using Sym2.ind with | _ c d => simp [fanBridge] at hj
            rw [hE_eq, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)] at hEa
            have h2 : ((Finset.univ.image fanBridge).filter (fun e ↦ Sum.inl a ∈ e)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; simp [fanBridge]
            have h1 : ((Eo.image (Sym2.map (Sum.inl : V → V ⊕ Fin k × Fin 2))).filter
                (fun e ↦ Sum.inl a ∈ e)).card = (Eo.filter (fun e ↦ a ∈ e)).card := by
              rw [Finset.filter_image, Finset.card_image_of_injective _
                (Sym2.map.injective Sum.inl_injective)]
              congr 1; ext e; induction e using Sym2.ind with | _ c d => simp
            rw [h1, h2, add_zero] at hEa; exact hEa
        have hnot_uv : s(u, v) ∉ Eo := fun hm ↦ (E.2.1 _ (Finset.mem_filter.mp hm).2).2 rfl
        exact ⟨Sum.inl ⟨⟨Eo, hM_pm⟩, hnot_uv⟩, Subtype.ext hE_eq.symm⟩
  -- Use `Equiv.ofBijective toPM hbij` to compute the sum!
  let ePM : A_G ⊕ (B_G × Fin k) ≃ PerfectMatchingEdges (replaceEdgeWithFan G u v k) :=
    Equiv.ofBijective toPM hbij
  have hlhs : (∑ E : PerfectMatchingEdges (replaceEdgeWithFan G u v k),
      ∏ e ∈ E.1, replaceEdgeWithFanWeight w k e) =
      (∑ M : A_G, ∏ e ∈ (ePM (Sum.inl M)).1, replaceEdgeWithFanWeight w k e) +
      (∑ M : B_G, ∑ i₀ : Fin k, ∏ e ∈ (ePM (Sum.inr (M, i₀))).1,
        replaceEdgeWithFanWeight w k e) := by
    calc (∑ E : PerfectMatchingEdges (replaceEdgeWithFan G u v k),
            ∏ e ∈ E.1, replaceEdgeWithFanWeight w k e)
        = ∑ x : A_G ⊕ (B_G × Fin k), ∏ e ∈ (ePM x).1, replaceEdgeWithFanWeight w k e :=
          (Fintype.sum_equiv ePM
            (fun x ↦ ∏ e ∈ (ePM x).1, replaceEdgeWithFanWeight w k e)
            (fun y ↦ ∏ e ∈ y.1, replaceEdgeWithFanWeight w k e)
            (fun _ ↦ rfl)).symm
      _ = (∑ M : A_G, ∏ e ∈ (ePM (Sum.inl M)).1, replaceEdgeWithFanWeight w k e) +
          (∑ p : B_G × Fin k, ∏ e ∈ (ePM (Sum.inr p)).1, replaceEdgeWithFanWeight w k e) :=
          Fintype.sum_sum_type _
      _ = _ := by rw [Fintype.sum_prod_type]
  have hsumA : (∑ M : A_G, ∏ e ∈ (ePM (Sum.inl M)).1, replaceEdgeWithFanWeight w k e) =
      ∑ M : A_G, ∏ e ∈ M.1.1, Function.update w s(u, v) (k : R) e := by
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    change (∏ e ∈ mkA M, replaceEdgeWithFanWeight w k e) = _
    have hdisj : Disjoint (M.1.1.image (Sym2.map Sum.inl)) (Finset.univ.image fanBridge) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      induction e0 using Sym2.ind with | _ c d => simp [fanBridge] at hj
    rw [Finset.prod_union hdisj,
      Finset.prod_image (fun x _ y _ h ↦ Sym2.map.injective Sum.inl_injective h)]
    have hprod2 : ∏ e ∈ Finset.univ.image fanBridge, replaceEdgeWithFanWeight w k e = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; rfl
    rw [hprod2, mul_one]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne : e ≠ s(u, v) := fun h ↦ M.2 (h ▸ he)
    rw [Function.update_of_ne hne]
    induction e using Sym2.ind with | _ a b => rfl
  have hsumB : (∑ M : B_G, ∑ i₀ : Fin k,
      ∏ e ∈ (ePM (Sum.inr (M, i₀))).1, replaceEdgeWithFanWeight w k e) =
      ∑ M : B_G, ∏ e ∈ M.1.1, Function.update w s(u, v) (k : R) e := by
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hterm : ∀ i₀ : Fin k,
        (∏ e ∈ (ePM (Sum.inr (M, i₀))).1, replaceEdgeWithFanWeight w k e) =
        ∏ e ∈ M.1.1.erase s(u, v), w e := fun i₀ ↦ by
      change (∏ e ∈ mkB (M, i₀), replaceEdgeWithFanWeight w k e) = _
      have hdisj1 : Disjoint ((M.1.1.erase s(u, v)).image (Sym2.map Sum.inl))
          ((Finset.univ.erase i₀).image fanBridge) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        induction e0 using Sym2.ind with | _ c d => simp [fanBridge] at hj
      have hdisj2 : Disjoint (((M.1.1.erase s(u, v)).image (Sym2.map Sum.inl)) ∪
          ((Finset.univ.erase i₀).image fanBridge)) {fanL i₀, fanR i₀} := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_insert.mp h2 with rfl | h2
        · rcases Finset.mem_union.mp h1 with hm | hm
          · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
            induction e0 using Sym2.ind with | _ c d => simp [fanL] at he0
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanL] at hj
        · rw [Finset.mem_singleton.mp h2] at h1
          rcases Finset.mem_union.mp h1 with hm | hm
          · obtain ⟨e0, _, he0⟩ := Finset.mem_image.mp hm
            induction e0 using Sym2.ind with | _ c d => simp [fanR] at he0
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; simp [fanBridge, fanR] at hj
      rw [Finset.prod_union hdisj2, Finset.prod_union hdisj1,
        Finset.prod_image (fun x _ y _ h ↦ Sym2.map.injective Sum.inl_injective h)]
      have hp2 : ∏ e ∈ (Finset.univ.erase i₀).image fanBridge,
          replaceEdgeWithFanWeight w k e = 1 :=
        Finset.prod_eq_one fun e he ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; rfl
      have hp3 : ∏ e ∈ ({fanL i₀, fanR i₀} : Finset _),
          replaceEdgeWithFanWeight w k e = 1 :=
        Finset.prod_eq_one fun e he ↦ by
          rcases Finset.mem_insert.mp he with rfl | he
          · rfl
          · rw [Finset.mem_singleton.mp he]; rfl
      rw [hp2, hp3, mul_one, mul_one]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_prod_erase M.1.1 (Function.update w s(u, v) (k : R)) M.2,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ ?_
    exact (Function.update_of_ne (Finset.mem_erase.mp he).1 (k : R) w).symm
  -- Recombine `A_G` (`s(u,v) ∉ M`) and `B_G` (`s(u,v) ∈ M`) into all `M : PerfectMatchingEdges G`.
  have hpart : (∑ M : PerfectMatchingEdges G, ∏ e ∈ M.1, Function.update w s(u, v) (k : R) e) =
      (∑ M ∈ Finset.univ.filter (fun M : PerfectMatchingEdges G ↦ s(u, v) ∉ M.1),
        ∏ e ∈ M.1, Function.update w s(u, v) (k : R) e) +
      (∑ M ∈ Finset.univ.filter (fun M : PerfectMatchingEdges G ↦ s(u, v) ∈ M.1),
        ∏ e ∈ M.1, Function.update w s(u, v) (k : R) e) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun M : PerfectMatchingEdges G ↦ s(u, v) ∈ M.1) _).symm
  have hcomb : (∑ E : PerfectMatchingEdges (replaceEdgeWithFan G u v k),
      ∏ e ∈ E.1, replaceEdgeWithFanWeight w k e) =
      ∑ M : PerfectMatchingEdges G, ∏ e ∈ M.1, Function.update w s(u, v) (k : R) e := by
    rw [hlhs, hsumA, hsumB, hpart]
    congr 1
    · exact (Finset.sum_subtype
        (Finset.univ.filter fun M : PerfectMatchingEdges G ↦ s(u, v) ∉ M.1)
        (p := fun M : PerfectMatchingEdges G ↦ s(u, v) ∉ M.1)
        (fun _ ↦ by simp)
        (fun M ↦ ∏ e ∈ M.1, Function.update w s(u, v) (k : R) e)).symm
    · exact (Finset.sum_subtype
        (Finset.univ.filter fun M : PerfectMatchingEdges G ↦ s(u, v) ∈ M.1)
        (p := fun M : PerfectMatchingEdges G ↦ s(u, v) ∈ M.1)
        (fun _ ↦ by simp)
        (fun M ↦ ∏ e ∈ M.1, Function.update w s(u, v) (k : R) e)).symm
  convert hcomb using 1 <;>
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **2-Vertex Edge Subdivision**: replacing a weight-`1` edge `s(u, v)` by a length-3 path
`u — a — b — v` of weight-`1` edges preserves `#PerfMatch` exactly. -/
theorem perfMatchWeighted_subdivideEdge2 {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) (u v : V) (huv : G.Adj u v) (hw : w s(u, v) = 1) :
    perfMatchWeighted (replaceEdgeWithFan G u v 1) (replaceEdgeWithFanWeight w 1) =
      perfMatchWeighted G w := by
  classical
  rw [perfMatchWeighted_replaceEdgeWithFan G w u v huv 1]
  have hupd : Function.update w s(u, v) ((1 : ℕ) : R) = w := by
    ext e; by_cases h : e = s(u, v) <;> simp [h, hw]
  rw [hupd]

end SubdivisionAndFan

end Papers.arxiv_2108_12879
