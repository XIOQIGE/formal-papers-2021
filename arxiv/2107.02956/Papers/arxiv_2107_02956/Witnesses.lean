module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.Applications
public import Papers.arxiv_2107_02956.AppendixA
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

Provides unconditional, non-degenerate finite witnesses demonstrating that the principal
definitions and hypotheses across `arXiv:2107.02956` are jointly satisfiable on genuine
intended-domain structures (and non-trivial on both positive and negative instances):

- `witness_noniso_wl1_graphs`: the 6-cycle `C_6` and `C_3 ⊔ C_3` are non-isomorphic, loop-free
  undirected graphs that are fractionally isomorphic, `1`-WL equivalent, and share a common
  equitable partition.
- `witness_csp_wl1_positive`: the 2-element linear order `B = (Fin 2, ≤)` is non-trivial and
  satisfies all four conditions of `csp_wl1_characterization`.
- `witness_csp_wl1_negative`: `K_3` and `K_2` witness that `SA^1(K_3, K_2)` and `BLP(K_3, K_2)`
  are feasible without a homomorphism `K_3 → K_2`, falsifying all four conditions of
  `csp_wl1_characterization K_2`.
- `witness_sa_polytope_and_treewidth`: `P_3` and `K_2` jointly witness `IsGraph`, `IsLoopFree`,
  `HasTreewidthLt P_3 2`, `SAFeasible 3 P_3 K_2`, and `SAPolytopeNonempty 2 P_3 K_2`.

## Main results

* `witness_noniso_wl1_graphs`
* `witness_csp_wl1_positive`
* `witness_csp_wl1_negative`
* `witness_sa_polytope_and_treewidth`
-/

public section

namespace Papers.arxiv_2107_02956

private def cycle6 : RelStruct graphSig (Fin 6) where
  rel := fun () ↦
    Finset.univ.filter fun t : Fin 2 → Fin 6 ↦
      t 1 = t 0 + 1 ∨ t 0 = t 1 + 1

private def twoTriangles : RelStruct graphSig (Fin 6) where
  rel := fun () ↦
    Finset.univ.filter fun t : Fin 2 → Fin 6 ↦
      t 0 ≠ t 1 ∧ ((t 0).val < 3 ↔ (t 1).val < 3)

private lemma mem_cycle6_iff (t : Fin 2 → Fin 6) :
    t ∈ cycle6.rel () ↔ t 1 = t 0 + 1 ∨ t 0 = t 1 + 1 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))

private lemma mem_twoTriangles_iff (t : Fin 2 → Fin 6) :
    t ∈ twoTriangles.rel () ↔ t 0 ≠ t 1 ∧ ((t 0).val < 3 ↔ (t 1).val < 3) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))

private lemma regular2_incidence_sums {G : RelStruct graphSig (Fin 6)}
    (hcard : (G.rel ()).card = 12) (hlf : IsLoopFree G)
    (hout : ∀ u : Fin 6, ((G.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 0 = u).card = 2)
    (hin : ∀ u : Fin 6, ((G.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 1 = u).card = 2) :
    Fintype.card (Constraint G) = 12 ∧
    (∀ (S : Finset (Fin 2)) (u : Fin 6),
      ∑ c : Constraint G, incidenceMatrix G ⟨(), S⟩ u c =
        if S = {0} then 2 else if S = {1} then 2 else if S = ∅ then 8 else 0) ∧
    (∀ (S : Finset (Fin 2)) (c : Constraint G),
      ∑ u : Fin 6, incidenceMatrix G ⟨(), S⟩ u c =
        if S = {0} then 1 else if S = {1} then 1 else if S = ∅ then 4 else 0) := by
  classical
  have hCcard : Fintype.card (Constraint G) = 12 := by
    let e : Constraint G ≃ {t // t ∈ G.rel ()} :=
      { toFun := fun ⟨(), t⟩ ↦ t
        invFun := fun t ↦ ⟨(), t⟩
        left_inv := fun ⟨(), _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, hcard]
  have hS_cases : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    intro S
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  have hneq : ∀ c : Constraint G, c.tuple (0 : Fin 2) ≠ c.tuple (1 : Fin 2) := fun c h ↦ by
    rcases c with ⟨⟨⟩, t, ht⟩
    have h01 : (0 : Fin 2) = (1 : Fin 2) := (isLoopFree_iff G).1 hlf () t ht h
    exact absurd h01 (by decide)
  let mkL (S : Finset (Fin 2)) : Label graphSig := ⟨(), S⟩
  have hmkL_inj : ∀ S₁ S₂ : Finset (Fin 2), mkL S₁ = mkL S₂ → S₁ = S₂ := fun S₁ S₂ h ↦
    eq_of_heq (Sigma.mk.inj h).2
  have hls : ∀ (u : Fin 6) (c : Constraint G),
      (labelMatrix G u c = mkL {0} ↔ c.tuple (0 : Fin 2) = u) ∧
      (labelMatrix G u c = mkL {1} ↔ c.tuple (1 : Fin 2) = u) ∧
      (labelMatrix G u c = mkL ∅ ↔ c.tuple (0 : Fin 2) ≠ u ∧ c.tuple (1 : Fin 2) ≠ u) ∧
      (labelMatrix G u c ≠ mkL {0, 1}) := by
    intro u c
    have hlm : ∀ S : Finset (Fin 2), labelMatrix G u c = mkL S ↔
        ∀ i : Fin 2, i ∈ S ↔ c.tuple i = u := fun S ↦ by
      rcases c with ⟨⟨⟩, t, ht⟩
      constructor
      · intro h i
        have hs : labelSet G u ⟨(), ⟨t, ht⟩⟩ = S := eq_of_heq (Sigma.mk.inj h).2
        rw [← hs]
        exact mem_labelSet_iff G u ⟨(), ⟨t, ht⟩⟩ i
      · intro hi
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext i
        exact (mem_labelSet_iff G u ⟨(), ⟨t, ht⟩⟩ i).trans (hi i).symm
    have hnotboth : ¬(c.tuple (0 : Fin 2) = u ∧ c.tuple (1 : Fin 2) = u) :=
      fun ⟨a, b⟩ ↦ hneq c (a.trans b.symm)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hlm {0}).trans ⟨fun h ↦ (h 0).1 (by decide), fun h i ↦ ?_⟩
      fin_cases i
      · simp [h]
      · have hne : c.tuple (1 : Fin 2) ≠ u := fun h' ↦ hnotboth ⟨h, h'⟩
        simp [hne]
    · refine (hlm {1}).trans ⟨fun h ↦ (h 1).1 (by decide), fun h i ↦ ?_⟩
      fin_cases i
      · have hne : c.tuple (0 : Fin 2) ≠ u := fun h' ↦ hnotboth ⟨h', h⟩
        simp [hne]
      · simp [h]
    · refine (hlm ∅).trans
        ⟨fun h ↦ ⟨fun h' ↦ Finset.notMem_empty (0 : Fin 2) ((h 0).2 h'),
                  fun h' ↦ Finset.notMem_empty (1 : Fin 2) ((h 1).2 h')⟩,
         fun ⟨ha, hb⟩ i ↦ ?_⟩
      fin_cases i
      · simp [ha]
      · simp [hb]
    · intro h
      have hi := (hlm {0, 1}).1 h
      exact hnotboth ⟨(hi 0).1 (by decide), (hi 1).1 (by decide)⟩
  have hsum_row_eq : ∀ (S : Finset (Fin 2)) (u : Fin 6),
      ∑ c : Constraint G, incidenceMatrix G ⟨(), S⟩ u c =
        ((Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL S).card : ℝ) := by
    intro S u
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [incidenceMatrix_apply]
    change (@ite ℝ (labelMatrix G u c = mkL S) (Classical.propDecidable _) 1 0) = _
    by_cases hm : labelMatrix G u c = mkL S <;> simp [hm]
  have hsum_col_eq : ∀ (S : Finset (Fin 2)) (c : Constraint G),
      ∑ u : Fin 6, incidenceMatrix G ⟨(), S⟩ u c =
        ((Finset.univ.filter fun u : Fin 6 ↦ labelMatrix G u c = mkL S).card : ℝ) := by
    intro S c
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [incidenceMatrix_apply]
    change (@ite ℝ (labelMatrix G u c = mkL S) (Classical.propDecidable _) 1 0) = _
    by_cases hm : labelMatrix G u c = mkL S <;> simp [hm]
  have hcout : ∀ u : Fin 6,
      (Finset.univ.filter fun c : Constraint G ↦ c.tuple (0 : Fin 2) = u).card = 2 := by
    intro u
    have hbij : (Finset.univ.filter fun c : Constraint G ↦ c.tuple (0 : Fin 2) = u).card =
        ((G.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 0 = u).card :=
      Finset.card_bij (fun c _ ↦ c.tuple)
        (fun c hc ↦ Finset.mem_filter.2 ⟨c.mem, (Finset.mem_filter.1 hc).2⟩)
        (fun c₁ _ c₂ _ h ↦ by
          rcases c₁ with ⟨⟨⟩, ⟨t₁, ht₁⟩⟩; rcases c₂ with ⟨⟨⟩, ⟨t₂, ht₂⟩⟩
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
        (fun t ht ↦ ⟨Constraint.mk () t (Finset.mem_filter.1 ht).1,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2⟩, rfl⟩)
    rw [hbij, hout u]
  have hcin : ∀ u : Fin 6,
      (Finset.univ.filter fun c : Constraint G ↦ c.tuple (1 : Fin 2) = u).card = 2 := by
    intro u
    have hbij : (Finset.univ.filter fun c : Constraint G ↦ c.tuple (1 : Fin 2) = u).card =
        ((G.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 1 = u).card :=
      Finset.card_bij (fun c _ ↦ c.tuple)
        (fun c hc ↦ Finset.mem_filter.2 ⟨c.mem, (Finset.mem_filter.1 hc).2⟩)
        (fun c₁ _ c₂ _ h ↦ by
          rcases c₁ with ⟨⟨⟩, ⟨t₁, ht₁⟩⟩; rcases c₂ with ⟨⟨⟩, ⟨t₂, ht₂⟩⟩
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
        (fun t ht ↦ ⟨Constraint.mk () t (Finset.mem_filter.1 ht).1,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2⟩, rfl⟩)
    rw [hbij, hin u]
  refine ⟨hCcard, fun S u ↦ ?_, fun S c ↦ ?_⟩
  · rw [hsum_row_eq]
    have h0 : (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {0}).card = 2 :=
      (congrArg Finset.card (Finset.filter_congr fun c _ ↦ (hls u c).1)).trans (hcout u)
    have h1 : (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {1}).card = 2 :=
      (congrArg Finset.card (Finset.filter_congr fun c _ ↦ (hls u c).2.1)).trans (hcin u)
    rcases hS_cases S with rfl | rfl | rfl | rfl
    · have hpart : (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL ∅) ∪
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {0}) ∪
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {1}) =
          Finset.univ := by
        ext c
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases c with ⟨⟨⟩, t, ht⟩
        rcases hS_cases (labelSet G u ⟨(), ⟨t, ht⟩⟩) with h | h | h | h
        · left; left; exact Sigma.ext rfl (heq_of_eq h)
        · left; right; exact Sigma.ext rfl (heq_of_eq h)
        · right; exact Sigma.ext rfl (heq_of_eq h)
        · exact ((hls u ⟨(), ⟨t, ht⟩⟩).2.2.2 (Sigma.ext rfl (heq_of_eq h))).elim
      have hd1 : Disjoint
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL ∅)
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {0}) :=
        Finset.disjoint_filter.2 fun _ _ ha hb ↦
          absurd (hmkL_inj _ _ (ha.symm.trans hb)) (by decide)
      have hd2 : Disjoint
          ((Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL ∅) ∪
           (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {0}))
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {1}) :=
        Finset.disjoint_left.2 fun c hc1 hc2 ↦ by
          have hb := (Finset.mem_filter.1 hc2).2
          rcases Finset.mem_union.1 hc1 with ha | ha
          · exact absurd (hmkL_inj _ _ ((Finset.mem_filter.1 ha).2.symm.trans hb)) (by decide)
          · exact absurd (hmkL_inj _ _ ((Finset.mem_filter.1 ha).2.symm.trans hb)) (by decide)
      have htot : (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL ∅).card +
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {0}).card +
          (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL {1}).card = 12 := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hpart,
          Finset.card_univ, hCcard]
      have h8 : (Finset.univ.filter fun c : Constraint G ↦ labelMatrix G u c = mkL ∅).card = 8 := by
        omega
      have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
      have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
      rw [h8]; simp [hne0, hne1]
    · rw [h0]; simp
    · have hne0 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      rw [h1]; simp [hne0]
    · have hne0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
      have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
      have hneE : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
      have h0' : (Finset.univ.filter fun c : Constraint G ↦
          labelMatrix G u c = mkL {0, 1}).card = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ ↦ (hls u c).2.2.2)
      rw [h0']; simp [hne0, hne1, hneE]
  · rw [hsum_col_eq]
    rcases hS_cases S with rfl | rfl | rfl | rfl
    · have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
      have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
      have hEq : (Finset.univ.filter fun u : Fin 6 ↦ labelMatrix G u c = mkL ∅) =
          Finset.univ \ {c.tuple (0 : Fin 2), c.tuple (1 : Fin 2)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or, (hls u c).2.2.1]
        exact ⟨fun h ↦ ⟨Ne.symm h.1, Ne.symm h.2⟩, fun h ↦ ⟨Ne.symm h.1, Ne.symm h.2⟩⟩
      have h4 : (Finset.univ.filter fun u : Fin 6 ↦ labelMatrix G u c = mkL ∅).card = 4 := by
        rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair (hneq c)]
      rw [h4]; simp [hne0, hne1]
    · have hEq : (Finset.univ.filter fun u : Fin 6 ↦ labelMatrix G u c = mkL {0}) =
          {c.tuple (0 : Fin 2)} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          (hls u c).1, eq_comm]
      rw [hEq, Finset.card_singleton]; simp
    · have hne0 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      have hEq : (Finset.univ.filter fun u : Fin 6 ↦ labelMatrix G u c = mkL {1}) =
          {c.tuple (1 : Fin 2)} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          (hls u c).2.1, eq_comm]
      rw [hEq, Finset.card_singleton]; simp [hne0]
    · have hne0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
      have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
      have hneE : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
      have h0' : (Finset.univ.filter fun u : Fin 6 ↦
          labelMatrix G u c = mkL {0, 1}).card = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ ↦ (hls u c).2.2.2)
      rw [h0']; simp [hne0, hne1, hneE]

/-- Non-vacuity witness for Theorems `le:digraph` and `wlEquiv_one_iff_fractionalIso`: the
6-cycle `C_6` and the disjoint union of two triangles `C_3 ⊔ C_3` are non-isomorphic, loop-free
undirected graphs that are fractionally isomorphic, `1`-WL equivalent, share a common equitable
partition, and have equal homomorphism counts from all finite trees. -/
theorem witness_noniso_wl1_graphs :
    ∃ (G₁ G₂ : RelStruct graphSig (Fin 6)),
      IsGraph G₁ ∧ IsGraph G₂ ∧ IsLoopFree G₁ ∧ IsLoopFree G₂ ∧
      FractionalIso G₁ G₂ ∧ WLEquiv 1 G₁ G₂ ∧ HasCommonEquitablePartition G₁ G₂ ∧
      ¬ Nonempty (RelIso G₁ G₂) := by
  classical
  have hG1 : IsGraph cycle6 := (isGraph_iff cycle6).2
    ⟨fun u v h ↦ (mem_cycle6_iff ![v, u]).2 ((mem_cycle6_iff ![u, v]).1 h).symm,
     fun u h ↦ by
       have h' := (mem_cycle6_iff ![u, u]).1 h
       fin_cases u <;> simp at h'⟩
  have hG2 : IsGraph twoTriangles := (isGraph_iff twoTriangles).2
    ⟨fun u v h ↦ by
       obtain ⟨hne, hiff⟩ := (mem_twoTriangles_iff ![u, v]).1 h
       exact (mem_twoTriangles_iff ![v, u]).2 ⟨Ne.symm hne, hiff.symm⟩,
     fun u h ↦ ((mem_twoTriangles_iff ![u, u]).1 h).1 rfl⟩
  have hlf1 : IsLoopFree cycle6 := (isLoopFree_iff cycle6).2 fun () t ht i j hij ↦ by
    have h' := (mem_cycle6_iff t).1 ht
    have htne : t (0 : Fin 2) ≠ t (1 : Fin 2) := fun heq ↦ by
      rw [heq] at h'; generalize t (1 : Fin 2) = u at h'; fin_cases u <;> simp at h'
    fin_cases i <;> fin_cases j
    · rfl
    · exact (htne hij).elim
    · exact (htne hij.symm).elim
    · rfl
  have hlf2 : IsLoopFree twoTriangles := (isLoopFree_iff twoTriangles).2 fun () t ht i j hij ↦ by
    have hne := ((mem_twoTriangles_iff t).1 ht).1
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  have hc1_card : (cycle6.rel ()).card = 12 := by decide
  have hc2_card : (twoTriangles.rel ()).card = 12 := by decide
  have hc1_out : ∀ u : Fin 6,
      ((cycle6.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 0 = u).card = 2 := by
    intro u; fin_cases u <;> decide
  have hc1_in : ∀ u : Fin 6,
      ((cycle6.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 1 = u).card = 2 := by
    intro u; fin_cases u <;> decide
  have hc2_out : ∀ u : Fin 6,
      ((twoTriangles.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 0 = u).card = 2 := by
    intro u; fin_cases u <;> decide
  have hc2_in : ∀ u : Fin 6,
      ((twoTriangles.rel ()).filter fun t : Fin 2 → Fin 6 ↦ t 1 = u).card = 2 := by
    intro u; fin_cases u <;> decide
  obtain ⟨hC1, hC1_row, hC1_col⟩ := regular2_incidence_sums hc1_card hlf1 hc1_out hc1_in
  obtain ⟨hC2, hC2_row, hC2_col⟩ := regular2_incidence_sums hc2_card hlf2 hc2_out hc2_in
  let X : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 6
  let Y : Matrix (Constraint twoTriangles) (Constraint cycle6) ℝ :=
    Matrix.of fun _ _ ↦ (1 : ℝ) / 12
  have hX : IsDoublyStochastic X := (isDoublyStochastic_iff X).2
    ⟨fun _ _ ↦ by norm_num [X], fun _ ↦ by simp [X], fun _ ↦ by simp [X]⟩
  have hY : IsDoublyStochastic Y := (isDoublyStochastic_iff Y).2
    ⟨fun _ _ ↦ by norm_num [Y],
     fun _ ↦ by simp [Y, Finset.sum_const, Finset.card_univ, hC1],
     fun _ ↦ by simp [Y, Finset.sum_const, Finset.card_univ, hC2]⟩
  have hfiso : FractionalIso cycle6 twoTriangles := (fractionalIso_iff cycle6 twoTriangles).2 <| by
    refine ⟨X, Y, hX, hY, fun ⟨(), S⟩ ↦ ⟨?_, ?_⟩⟩
    · ext b cA
      simp only [Matrix.mul_apply, X, Y, Matrix.of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hC1_col S cA, hC2_row S b]
      split_ifs <;> norm_num
    · ext a cB
      simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply,
        ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hC1_row S a, hC2_col S cB]
      split_ifs <;> norm_num
  have hnoiso : ¬ Nonempty (RelIso cycle6 twoTriangles) := by
    rintro ⟨e⟩
    let f := e.symm.toRelHom
    have hedge : ∀ x y : Fin 6, ![x, y] ∈ twoTriangles.rel () → ![f x, f y] ∈ cycle6.rel () := by
      intro x y hxy
      have hmap := f.map_rel hxy
      have heq : f ∘ ![x, y] = ![f x, f y] := by
        funext i; fin_cases i <;> rfl
      exact heq ▸ hmap
    have h1 := (mem_cycle6_iff ![f 0, f 1]).1 (hedge 0 1 ((mem_twoTriangles_iff _).2 (by decide)))
    have h2 := (mem_cycle6_iff ![f 1, f 2]).1 (hedge 1 2 ((mem_twoTriangles_iff _).2 (by decide)))
    have h3 := (mem_cycle6_iff ![f 2, f 0]).1 (hedge 2 0 ((mem_twoTriangles_iff _).2 (by decide)))
    have hnotri : ∀ a b c : Fin 6,
        ¬((b = a + 1 ∨ a = b + 1) ∧ (c = b + 1 ∨ b = c + 1) ∧ (a = c + 1 ∨ c = a + 1)) := by
      decide
    exact hnotri (f 0) (f 1) (f 2) ⟨h1, h2, h3⟩
  exact ⟨cycle6, twoTriangles, hG1, hG2, hlf1, hlf2, hfiso,
    (wlEquiv_one_iff_fractionalIso cycle6 twoTriangles).2 hfiso,
    (theorem_digraph cycle6 twoTriangles).2.1.1 hfiso,
    hnoiso⟩

/-- Positive non-vacuity witness for the Section 4 Application Lemma (`csp_wl1_characterization`):
the 2-element linear order `B = (Fin 2, ≤)` is non-trivial (`![0, 1] ∈ B`, `![1, 0] ∉ B`) and
satisfies all four equivalent conditions via `m`-ary conjunction polymorphisms. -/
theorem witness_csp_wl1_positive :
    ∃ B : RelStruct graphSig (Fin 2),
      ![(0 : Fin 2), 1] ∈ B.rel () ∧ ![(1 : Fin 2), 0] ∉ B.rel () ∧
      HasSymPolymorphisms B ∧ CSPClosedUnderWL1 B ∧ SA1DecidesCSP B ∧ BLPDecidesCSP B := by
  let B : RelStruct graphSig (Fin 2) :=
    { rel := fun () ↦ {![(0 : Fin 2), 0], ![0, 1], ![1, 1]} }
  have hB_mem : ∀ t : Fin 2 → Fin 2, t ∈ B.rel () ↔ t 0 ≤ t 1 := fun t ↦ by
    change t ∈ ({![(0 : Fin 2), 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → Fin 2)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      rcases ht with rfl | rfl | rfl <;> decide
    · intro hle
      have h0 : t 0 = 0 ∨ t 0 = 1 := by generalize t 0 = x; fin_cases x <;> simp
      have h1 : t 1 = 0 ∨ t 1 = 1 := by generalize t 1 = y; fin_cases y <;> simp
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · left; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
      · rw [h0, h1] at hle; exact absurd hle (by decide)
      · right; right; funext i; fin_cases i <;> assumption
  have hsym : HasSymPolymorphisms B := (hasSymPolymorphisms_iff B).2 fun m _ ↦ by
    classical
    let f : (Fin m → Fin 2) → Fin 2 := fun x ↦ if ∀ k : Fin m, x k = 1 then 1 else 0
    refine ⟨f, (isSymPolymorphism_iff B m f).2 ⟨fun () a ha ↦ ?_, fun τ x ↦ ?_⟩⟩
    · refine (hB_mem (fun i : Fin 2 ↦ f fun k ↦ a k i)).2 ?_
      dsimp only [f]
      by_cases h0 : ∀ k : Fin m, a k (0 : Fin 2) = 1
      · have h1 : ∀ k : Fin m, a k (1 : Fin 2) = 1 := fun k ↦ by
          have hle := (hB_mem (a k)).1 (ha k)
          rw [h0 k] at hle
          exact le_antisymm (Fin.le_last _) hle
        simp only [eq_true h0, eq_true h1, ↓reduceIte, le_rfl]
      · simp only [eq_false h0, ↓reduceIte]; exact Fin.zero_le _
    · dsimp only [f, Function.comp_apply]
      have hiff : (∀ k : Fin m, x (τ k) = 1) ↔ ∀ k : Fin m, x k = 1 :=
        ⟨fun h k ↦ by simpa using h (τ.symm k), fun h k ↦ h (τ k)⟩
      by_cases hx : ∀ k : Fin m, x k = 1
      · simp only [eq_true hx, eq_true (hiff.2 hx), ↓reduceIte]
      · simp only [eq_false hx, eq_false (fun h ↦ hx (hiff.1 h)), ↓reduceIte]
  have hchar := csp_wl1_characterization B
  have hBLP : BLPDecidesCSP B := hchar.2.2.2 hsym
  have hSA1 : SA1DecidesCSP B := hchar.2.1.2 hBLP
  have hWL1 : CSPClosedUnderWL1 B := hchar.1.2 hSA1
  exact ⟨B, (hB_mem _).2 (by decide), fun h ↦ absurd ((hB_mem _).1 h) (by decide),
    hsym, hWL1, hSA1, hBLP⟩

/-- Negative non-vacuity witness for `csp_wl1_characterization` (2-coloring `CSP(K_2)`): the
triangle `K_3` has feasible `SA^1(K_3, K_2)` and `BLP(K_3, K_2)` relaxations yet no homomorphism
`K_3 → K_2`, so all four conditions of `csp_wl1_characterization K_2` fail. -/
theorem witness_csp_wl1_negative :
    ∃ (K₃ : RelStruct graphSig (Fin 3)) (K₂ : RelStruct graphSig (Fin 2)),
      IsGraph K₃ ∧ IsGraph K₂ ∧ IsLoopFree K₃ ∧ IsLoopFree K₂ ∧
      SAFeasible 1 K₃ K₂ ∧ BLPFeasible K₃ K₂ ∧ ¬ Nonempty (RelHom K₃ K₂) ∧
      ¬ HasSymPolymorphisms K₂ ∧ ¬ CSPClosedUnderWL1 K₂ ∧
      ¬ SA1DecidesCSP K₂ ∧ ¬ BLPDecidesCSP K₂ := by
  classical
  let K₃ : RelStruct graphSig (Fin 3) :=
    { rel := fun () ↦ Finset.univ.filter fun t : Fin 2 → Fin 3 ↦ t 0 ≠ t 1 }
  let K₂ : RelStruct graphSig (Fin 2) :=
    { rel := fun () ↦ {![(0 : Fin 2), 1], ![1, 0]} }
  have hK3_mem : ∀ t : Fin 2 → Fin 3, t ∈ K₃.rel () ↔ t 0 ≠ t 1 := fun t ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
  have hK2_mem : ∀ t : Fin 2 → Fin 2, t ∈ K₂.rel () ↔ t = ![0, 1] ∨ t = ![1, 0] := fun t ↦ by
    change t ∈ ({![(0 : Fin 2), 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ↔ _; simp
  have hGK3 : IsGraph K₃ := (isGraph_iff K₃).2
    ⟨fun u v h ↦ (hK3_mem ![v, u]).2 (Ne.symm ((hK3_mem ![u, v]).1 h)),
     fun u h ↦ (hK3_mem ![u, u]).1 h rfl⟩
  have hGK2 : IsGraph K₂ := (isGraph_iff K₂).2 <| by
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · rw [hK2_mem] at h ⊢
      rcases h with h1 | h2
      · right; funext i; fin_cases i
        · exact congrFun h1 1
        · exact congrFun h1 0
      · left; funext i; fin_cases i
        · exact congrFun h2 1
        · exact congrFun h2 0
    · rw [hK2_mem] at h
      rcases h with h1 | h2
      · exact absurd ((congrFun h1 0).symm.trans (congrFun h1 1)) (by decide)
      · exact absurd ((congrFun h2 0).symm.trans (congrFun h2 1)) (by decide)
  have hlf3 : IsLoopFree K₃ := (isLoopFree_iff K₃).2 fun () t ht i j hij ↦ by
    have hne := (hK3_mem t).1 ht
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl
  have hlf2 : IsLoopFree K₂ := (isLoopFree_iff K₂).2 fun () t ht i j hij ↦ by
    rcases (hK2_mem t).1 ht with rfl | rfl <;>
      (fin_cases i <;> fin_cases j <;> (try rfl) <;> exact absurd hij (by decide))
  have hblp : BLPFeasible K₃ K₂ := (blpFeasible_iff K₃ K₂).2 ⟨{
    pVar := fun _ _ ↦ (1 : ℝ) / 2
    pConstr := fun _ _ ↦ (1 : ℝ) / 2
    pVar_nonneg := fun _ _ ↦ by norm_num
    pConstr_nonneg := fun _ _ ↦ by norm_num
    sum_pVar := fun _ ↦ by simp
    marginal := fun c i b ↦ by
      let e01 : {u : Fin (graphSig.arity c.sym) → Fin 2 // u ∈ K₂.rel c.sym} :=
        ⟨![0, 1], by cases c.sym; exact (hK2_mem _).2 (Or.inl rfl)⟩
      let e10 : {u : Fin (graphSig.arity c.sym) → Fin 2 // u ∈ K₂.rel c.sym} :=
        ⟨![1, 0], by cases c.sym; exact (hK2_mem _).2 (Or.inr rfl)⟩
      have he_ne : e01 ≠ e10 := fun h ↦ by
        have h0 : (0 : Fin 2) = 1 := congrFun (congrArg Subtype.val h) (0 : Fin 2)
        exact absurd h0 (by decide)
      let g : {u : Fin (graphSig.arity c.sym) → Fin 2 // u ∈ K₂.rel c.sym} → ℝ :=
        fun u ↦ @ite ℝ (u.1 i = b) (Classical.propDecidable _) ((1 : ℝ) / 2) 0
      have hsum : (∑ u, g u) = g e01 + g e10 := by
        rw [← Finset.sum_pair (f := g) he_ne]
        refine Finset.sum_congr (by
          ext ⟨u, hu⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hmem : u = ![0, 1] ∨ u = ![1, 0] := by
            cases c.sym; exact (hK2_mem u).1 hu
          rcases hmem with h1 | h2
          · left; exact Subtype.ext h1
          · right; exact Subtype.ext h2) (fun _ _ ↦ rfl)
      change (1 : ℝ) / 2 = ∑ u, g u
      rw [hsum]
      dsimp only [g, e01, e10]
      have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
        rcases i with ⟨n, hn⟩
        change n < 2 at hn
        rcases n with _ | _ | n
        · left; rfl
        · right; rfl
        · omega
      rcases hi with rfl | rfl <;> fin_cases b <;> simp
  }⟩
  have hsa : SAFeasible 1 K₃ K₂ := blp_imp_sa1_of_isLoopFree hlf3 hblp
  have hnohom : ¬ Nonempty (RelHom K₃ K₂) := by
    rintro ⟨h⟩
    have hne : ∀ u v : Fin 3, u ≠ v → h u ≠ h v := fun u v huv hEq ↦ by
      have hm : ![u, v] ∈ K₃.rel () := (hK3_mem ![u, v]).2 huv
      have hmap := h.map_rel hm
      rcases (hK2_mem (h ∘ ![u, v])).1 hmap with h1 | h2
      · exact absurd ((congrFun h1 (0 : Fin 2)).symm.trans (hEq.trans (congrFun h1 (1 : Fin 2))))
          (by decide)
      · exact absurd ((congrFun h2 (0 : Fin 2)).symm.trans (hEq.trans (congrFun h2 (1 : Fin 2))))
          (by decide)
    have h01 := hne 0 1 (by decide)
    have h12 := hne 1 2 (by decide)
    have h02 := hne 0 2 (by decide)
    generalize h 0 = a at h01 h02
    generalize h 1 = b at h01 h12
    generalize h 2 = c at h12 h02
    fin_cases a <;> fin_cases b <;> fin_cases c <;> contradiction
  have hnot_sa : ¬ SA1DecidesCSP K₂ := fun h ↦ hnohom (((sa1DecidesCSP_iff K₂).1 h K₃).1 hsa)
  have hchar := csp_wl1_characterization K₂
  have hnot_wl : ¬ CSPClosedUnderWL1 K₂ := fun h ↦ hnot_sa (hchar.1.1 h)
  have hnot_blp : ¬ BLPDecidesCSP K₂ := fun h ↦ hnot_sa (hchar.2.1.2 h)
  have hnot_sym : ¬ HasSymPolymorphisms K₂ := fun h ↦ hnot_blp (hchar.2.2.2 h)
  exact ⟨K₃, K₂, hGK3, hGK2, hlf3, hlf2, hsa, hblp, hnohom, hnot_sym, hnot_wl, hnot_sa, hnot_blp⟩

/-- Joint non-vacuity witness for `HasTreewidthLt`, `SAFeasible`, and `SAPolytopeNonempty`
(Lemma `le:SAkrPk`): the 3-vertex path `P_3` and `K_2` are loop-free undirected graphs with
`HasTreewidthLt 2 P_3`, `SAFeasible 3 P_3 K_2`, and `SAPolytopeNonempty 2 P_3 K_2`. -/
theorem witness_sa_polytope_and_treewidth :
    ∃ (P₃ : RelStruct graphSig (Fin 3)) (K₂ : RelStruct graphSig (Fin 2)),
      IsGraph P₃ ∧ IsGraph K₂ ∧ IsLoopFree P₃ ∧ IsLoopFree K₂ ∧
      HasTreewidthLt P₃ 2 ∧ SAFeasible 3 P₃ K₂ ∧ SAPolytopeNonempty 2 P₃ K₂ := by
  classical
  let P₃ : RelStruct graphSig (Fin 3) :=
    { rel := fun () ↦ {![(0 : Fin 3), 1], ![1, 0], ![1, 2], ![2, 1]} }
  let K₂ : RelStruct graphSig (Fin 2) :=
    { rel := fun () ↦ {![(0 : Fin 2), 1], ![1, 0]} }
  have hP3_mem : ∀ t : Fin 2 → Fin 3,
      t ∈ P₃.rel () ↔ t = ![0, 1] ∨ t = ![1, 0] ∨ t = ![1, 2] ∨ t = ![2, 1] := fun t ↦ by
    change t ∈ ({![(0 : Fin 3), 1], ![1, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → Fin 3)) ↔ _
    simp
  have hK2_mem : ∀ t : Fin 2 → Fin 2, t ∈ K₂.rel () ↔ t = ![0, 1] ∨ t = ![1, 0] := fun t ↦ by
    change t ∈ ({![(0 : Fin 2), 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ↔ _; simp
  have hGP3 : IsGraph P₃ := (isGraph_iff P₃).2 <| by
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · rw [hP3_mem] at h ⊢
      rcases h with h1 | h2 | h3 | h4
      · right; left; funext i; fin_cases i
        · exact congrFun h1 1
        · exact congrFun h1 0
      · left; funext i; fin_cases i
        · exact congrFun h2 1
        · exact congrFun h2 0
      · right; right; right; funext i; fin_cases i
        · exact congrFun h3 1
        · exact congrFun h3 0
      · right; right; left; funext i; fin_cases i
        · exact congrFun h4 1
        · exact congrFun h4 0
    · rw [hP3_mem] at h
      rcases h with h1 | h2 | h3 | h4
      · exact absurd ((congrFun h1 0).symm.trans (congrFun h1 1)) (by decide)
      · exact absurd ((congrFun h2 0).symm.trans (congrFun h2 1)) (by decide)
      · exact absurd ((congrFun h3 0).symm.trans (congrFun h3 1)) (by decide)
      · exact absurd ((congrFun h4 0).symm.trans (congrFun h4 1)) (by decide)
  have hGK2 : IsGraph K₂ := (isGraph_iff K₂).2 <| by
    refine ⟨fun u v h ↦ ?_, fun u h ↦ ?_⟩
    · rw [hK2_mem] at h ⊢
      rcases h with h1 | h2
      · right; funext i; fin_cases i
        · exact congrFun h1 1
        · exact congrFun h1 0
      · left; funext i; fin_cases i
        · exact congrFun h2 1
        · exact congrFun h2 0
    · rw [hK2_mem] at h
      rcases h with h1 | h2
      · exact absurd ((congrFun h1 0).symm.trans (congrFun h1 1)) (by decide)
      · exact absurd ((congrFun h2 0).symm.trans (congrFun h2 1)) (by decide)
  have hlfP3 : IsLoopFree P₃ := (isLoopFree_iff P₃).2 fun () t ht i j hij ↦ by
    rcases (hP3_mem t).1 ht with rfl | rfl | rfl | rfl <;>
      (fin_cases i <;> fin_cases j <;> (try rfl) <;> exact absurd hij (by decide))
  have hlfK2 : IsLoopFree K₂ := (isLoopFree_iff K₂).2 fun () t ht i j hij ↦ by
    rcases (hK2_mem t).1 ht with rfl | rfl <;>
      (fin_cases i <;> fin_cases j <;> (try rfl) <;> exact absurd hij (by decide))
  let hP3K2 : RelHom P₃ K₂ :=
    { toFun := ![0, 1, 0]
      map_rel' := fun () t ht ↦ (hK2_mem (fun i : Fin 2 ↦ ![0, 1, 0] (t i))).2 (by
        rcases (hP3_mem t).1 ht with h1 | h2 | h3 | h4
        · left; funext i; fin_cases i <;> simp [h1]
        · right; funext i; fin_cases i <;> simp [h2]
        · right; funext i; fin_cases i <;> simp [h3]
        · left; funext i; fin_cases i <;> simp [h4]) }
  have hSA3 : SAFeasible 3 P₃ K₂ := relHom_imp_saFeasible P₃ K₂ hP3K2
  have hPk : SAPolytopeNonempty 2 P₃ K₂ :=
    saFeasible_imp_saPolytope (σ := graphSig) (k := 2) (r := 2) (by omega) (by omega)
      (fun () ↦ le_rfl) hSA3
  let G : SimpleGraph (Fin 2) := ⊤
  have hG_tree : G.IsTree := by
    refine ⟨⟨fun u v ↦ ?_⟩, fun u p hp ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      · exact ⟨SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide : G.Adj 0 1) SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide : G.Adj 1 0) SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.nil⟩
    · have hlen := hp.three_le_length
      have hnd := hp.support_nodup
      have hcard : p.support.tail.length ≤ 2 := by
        have := List.Nodup.length_le_card hnd
        simpa using this
      have hsupp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
      have htail : p.support.tail.length = p.support.length - 1 := List.length_tail
      omega
  let bag : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have htw : HasTreewidthLt P₃ 2 := (hasTreewidthLt_iff P₃ 2).2 <| by
    refine ⟨2, G, bag, ⟨hG_tree, ?_, ?_, ?_⟩, fun v ↦ by fin_cases v <;> decide⟩
    · intro a; fin_cases a
      · exact ⟨0, by simp [bag]⟩
      · exact ⟨0, by simp [bag]⟩
      · exact ⟨1, by simp [bag]⟩
    · intro c
      have hmem : (c.tuple : Fin 2 → Fin 3) ∈ P₃.rel () := by cases c.sym; exact c.mem
      have hi_cases : ∀ i : Fin (graphSig.arity c.sym), i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
        rintro ⟨n, hn⟩
        change n < 2 at hn
        rcases n with _ | _ | n
        · left; rfl
        · right; rfl
        · omega
      rcases (hP3_mem c.tuple).1 hmem with h1 | h2 | h3 | h4
      · exact ⟨0, by rintro _ ⟨i, rfl⟩; rcases hi_cases i with rfl | rfl <;>
          simp [h1, bag]⟩
      · exact ⟨0, by rintro _ ⟨i, rfl⟩; rcases hi_cases i with rfl | rfl <;>
          simp [h2, bag]⟩
      · exact ⟨1, by rintro _ ⟨i, rfl⟩; rcases hi_cases i with rfl | rfl <;>
          simp [h3, bag]⟩
      · exact ⟨1, by rintro _ ⟨i, rfl⟩; rcases hi_cases i with rfl | rfl <;>
          simp [h4, bag]⟩
    · intro u v a hu hv p hp w hw
      by_cases hwu : w = u
      · subst hwu; exact hu
      · by_cases hwv : w = v
        · subst hwv; exact hv
        · exfalso
          have huv : u = v := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
          subst huv
          cases p with
          | nil => exact hwu (List.mem_singleton.1 hw)
          | cons _ p' =>
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (SimpleGraph.Walk.end_mem_support p')
  exact ⟨P₃, K₂, hGP3, hGK2, hlfP3, hlfK2, htw, hSA3, hPk⟩

end Papers.arxiv_2107_02956
