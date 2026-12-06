module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.MinMaxOutdegreeForward
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Correctness, Polynomial-Time Computability, and Treewidth Hardness of `MinMaxOutdegree`

This module combines the backward and forward correctness proofs (`MinMaxOutdegreeBackward`,
`MinMaxOutdegreeForward`) with the polynomial-time computability of `cliqueToMMO` and its treewidth
bound to prove `MinMaxOutdegree_wHard`:
* `cliqueToMMOMain_mem_iff`: combinatorial equivalence on the main gadget.
* `cliqueToMMO_mem_iff`, `cliqueToMMO_treewidth_le`, `computableInPolyTime_cliqueToMMO`: full
  FPT-reduction properties of `cliqueToMMO`.
* `MinMaxOutdegree_wHard`: `WHard 1 encMinMaxOutdegreeInstance (·.toSimpleGraph.treewidth)
  MinMaxOutdegree`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section ReductionAndHardness

theorem cliqueToMMOMain_mem_iff {H₀ : Cslib.Complexity.Graph} {m : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) :
    cliqueToMMOMain H₀ m ∈ MinMaxOutdegree ↔ (⟨H₀, m⟩ : CliqueInstance) ∈ Clique :=
  ⟨clique_of_cliqueToMMOMain_mem hm hE, clique_to_mmoMain_mem hm hE⟩

theorem cliqueToMMO_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToMMO x ∈ MinMaxOutdegree := by
  let N₀ := x.graph.distinctVertices.length
  let m := min (N₀ + 2) x.m
  have hm_eq : cliqueToMMO x =
      if decide (m = 0) then mmoYesInstance
      else if decide (N₀ < m) then mmoNoInstance
      else if decide (m = 1) then mmoYesInstance
      else if decide ((mmoOrdEdges x.graph).length = 0) then mmoNoInstance
      else cliqueToMMOMain x.graph m := rfl
  rw [hm_eq]
  split_ifs with h0 hN h1 hE
  · have hx0 : x.m = 0 := by simp only [decide_eq_true_eq] at h0; omega
    constructor
    · intro _; exact mmoYesInstance_mem
    · intro _; exact mem_Clique_iff.mpr ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
        by simp [hx0]⟩
  · have hNm : N₀ < x.m := by simp only [decide_eq_true_eq] at hN; omega
    constructor
    · intro hcl
      exfalso
      obtain ⟨S, hS_mem, hS_cl⟩ := mem_Clique_iff.mp hcl
      have hcard : S.card ≤ N₀ := by
        have hsub : S ⊆ x.graph.distinctVertices.toFinset := fun v hv =>
          List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr (hS_mem v hv))
        calc S.card ≤ x.graph.distinctVertices.toFinset.card := Finset.card_le_card hsub
          _ = x.graph.distinctVertices.length :=
            List.toFinset_card_of_nodup (Graph.nodup_distinctVertices _)
      rw [hS_cl.2] at hcard; omega
    · intro hno; exact absurd hno mmoNoInstance_not_mem
  · have hm1 : m = 1 := by simp only [decide_eq_true_eq] at h1; exact h1
    have hN0_ge : 1 ≤ N₀ := by simp only [decide_eq_true_eq, not_lt] at hN; omega
    have hx1 : x.m = 1 := by omega
    constructor
    · intro _; exact mmoYesInstance_mem
    · intro _
      have hne : x.graph.distinctVertices ≠ [] := by
        intro hnil; dsimp only [N₀] at hN0_ge; rw [hnil, List.length_nil] at hN0_ge; omega
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ hne
      exact mem_Clique_iff.mpr ⟨{v0}, fun v hv => by
        rw [Finset.mem_singleton.mp hv]; exact Graph.mem_distinctVertices.mp hv0,
        by simp [hx1]⟩
  · have hm2 : 2 ≤ m := by simp only [decide_eq_true_eq] at h0 h1; omega
    have hm_le : m ≤ N₀ := by simp only [decide_eq_true_eq, not_lt] at hN; omega
    have hxm : x.m = m := by omega
    have hE0 : (mmoOrdEdges x.graph).length = 0 := by simp only [decide_eq_true_eq] at hE; exact hE
    constructor
    · intro hcl
      exfalso
      obtain ⟨S, hS_mem, hS_cl⟩ := mem_Clique_iff.mp hcl
      have h2 : 2 ≤ S.card := by rw [hS_cl.2, hxm]; exact hm2
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hadj : x.graph.toSimpleGraph.Adj a b := hS_cl.1 ha hb hab
      have ha_d := Graph.mem_distinctVertices.mpr (hS_mem a ha)
      have hb_d := Graph.mem_distinctVertices.mpr (hS_mem b hb)
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_d
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb_d
      have hne_idx : ia ≠ ib := fun h => hab (by subst h; rfl)
      have hm_adj : mirrorAdjBool x.graph N₀ ia ib = true := by
        rw [mirrorAdjBool_def]
        have hc1 : decide (ia < N₀ ∧ ib < N₀) = true := decide_eq_true ⟨hia, hib⟩
        simp only [hc1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hne_idx, (Graph.adjBool_eq_true_iff _ _ _).mpr ?_⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia,
          List.getElem?_eq_getElem hib] using hadj
      have hmem := mem_mmoOrdEdges_iff.mpr hm_adj
      have hpos := List.length_pos_of_mem hmem
      omega
    · intro hno; exact absurd hno mmoNoInstance_not_mem
  · have hm2 : 2 ≤ m := by simp only [decide_eq_true_eq] at h0 h1; omega
    have hE_pos : 0 < (mmoOrdEdges x.graph).length := by
      simp only [decide_eq_true_eq] at hE; omega
    have hxm : x.m = m := by
      simp only [decide_eq_true_eq, not_lt] at hN; omega
    rw [cliqueToMMOMain_mem_iff hm2 hE_pos, ← hxm]

theorem cliqueToMMO_treewidth_le (x : CliqueInstance) :
    (cliqueToMMO x).toSimpleGraph.treewidth ≤ 3 * x.m ^ 2 + x.m + 4 := by
  let N₀ := x.graph.distinctVertices.length
  let m := min (N₀ + 2) x.m
  have hm_le_xm : m ≤ x.m := min_le_right _ _
  have hm_sq : 3 * m ^ 2 + m + 4 ≤ 3 * x.m ^ 2 + x.m + 4 := by nlinarith
  have hm_eq : cliqueToMMO x =
      if decide (m = 0) then mmoYesInstance
      else if decide (N₀ < m) then mmoNoInstance
      else if decide (m = 1) then mmoYesInstance
      else if decide ((mmoOrdEdges x.graph).length = 0) then mmoNoInstance
      else cliqueToMMOMain x.graph m := rfl
  rw [hm_eq]
  by_cases h0 : m = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h0))]
    exact mmoYesInstance_treewidth.trans (by omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h0]))]
    by_cases hN : N₀ < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hN))]
      exact mmoNoInstance_treewidth.trans (by omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hN]))]
      by_cases h1 : m = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h1))]
        exact mmoYesInstance_treewidth.trans (by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))]
        by_cases hE : (mmoOrdEdges x.graph).length = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hE))]
          exact mmoNoInstance_treewidth.trans (by omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hE]))]
          have hm2 : 2 ≤ m := by omega
          exact (cliqueToMMOMain_treewidth_le x.graph m hm2).trans hm_sq

private lemma poly_list2 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod (const []))))

private lemma poly_list4 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β}
    (h₁ : ComputableInPolyTime f₁ encA encB) (h₂ : ComputableInPolyTime f₂ encA encB)
    (h₃ : ComputableInPolyTime f₃ encA encB) (h₄ : ComputableInPolyTime f₄ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x, f₄ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod
    ((cons encB).comp (h₃.prod ((cons encB).comp (h₄.prod (const []))))))))

private lemma poly_list5 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ f₅ : α → β}
    (h₁ : ComputableInPolyTime f₁ encA encB) (h₂ : ComputableInPolyTime f₂ encA encB)
    (h₃ : ComputableInPolyTime f₃ encA encB) (h₄ : ComputableInPolyTime f₄ encA encB)
    (h₅ : ComputableInPolyTime f₅ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x, f₄ x, f₅ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod ((cons encB).comp (h₃.prod
    ((cons encB).comp (h₄.prod ((cons encB).comp (h₅.prod (const []))))))))))

private lemma unary_div2_polyTime :
    ComputableInPolyTime (fun k : ℕ => k / 2) encUnary encUnary := by
  have hspec : (fun k : ℕ => k / 2) = fun k =>
      ((List.range k).filter fun i => decide (2 * i + 1 < k)).length := by
    funext k
    symm
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hset : ((List.range k).filter fun i => decide (2 * i + 1 < k)).toFinset =
        (List.range (k / 2)).toFinset := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    rw [hset, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  rw [hspec]
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (2 * p.2 + 1 < p.1)) (encPair encUnary encUnary) encBool :=
    unary_lt' (unary_add' (unary_mul' (const 2) (snd encUnary encUnary)) (const 1))
      (fst encUnary encUnary)
  exact (length_list encUnary).comp (filterWithInput range htest)

private lemma mmoSB_eq_flatMap_length (H₀ : Cslib.Complexity.Graph) :
    mmoSB H₀ = ((mmoOrdEdges H₀).flatMap fun uv =>
      List.range (2 * H₀.distinctVertices.length - uv.1)).length := by
  rw [mmoSB_def]
  rw [foldl_add_eq_sum, Nat.zero_add, List.length_flatMap]
  congr 1
  simp only [List.length_range]

private lemma computableInPolyTime_mirrorAdjBool :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) =>
        mirrorAdjBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph encUnary) (encPair encUnary encUnary)) encBool := by
  simp only [mirrorAdjBool_def]
  fun_prop

private lemma computableInPolyTime_mmoOrdEdges :
    ComputableInPolyTime mmoOrdEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hmir := computableInPolyTime_mirrorAdjBool
  have hlen0 : ComputableInPolyTime (fun H₀ : Cslib.Complexity.Graph =>
      H₀.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have h2n0 : ComputableInPolyTime (fun H₀ : Cslib.Complexity.Graph =>
      2 * H₀.distinctVertices.length) encGraph encUnary :=
    unary_mul' (const 2) hlen0
  have hlen1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      p.1.distinctVertices.length) (encPair encGraph encUnary) encUnary :=
    hlen0.comp (fst encGraph encUnary)
  have h2n1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      2 * p.1.distinctVertices.length) (encPair encGraph encUnary) encUnary :=
    unary_mul' (const 2) hlen1
  rw [mmoOrdEdges_fun]
  refine flatMapWithInput (range.comp h2n0) ?_
  refine mapWithInput (filterWithInput (range.comp h2n1) ?_) ?_
  · have harg : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        ((q.1.1, q.1.1.distinctVertices.length), (q.1.2, q.2)))
        (encPair (encPair encGraph encUnary) encUnary)
        (encPair (encPair encGraph encUnary) (encPair encUnary encUnary)) :=
      (((fst encGraph encUnary).comp (fst _ _)).prod (hlen1.comp (fst _ _))).prod
        (((snd encGraph encUnary).comp (fst _ _)).prod (snd _ _))
    exact hmir.comp harg
  · exact ((snd encGraph encUnary).comp (fst _ _)).prod (snd _ _)

private lemma computableInPolyTime_mmoSB :
    ComputableInPolyTime mmoSB encGraph encUnary := by
  have heq : mmoSB = fun H₀ => ((mmoOrdEdges H₀).flatMap fun uv =>
      List.range (2 * H₀.distinctVertices.length - uv.1)).length :=
    funext mmoSB_eq_flatMap_length
  rw [heq]
  have hord := computableInPolyTime_mmoOrdEdges
  have hlen0 : ComputableInPolyTime (fun H₀ : Cslib.Complexity.Graph =>
      H₀.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hfm : ComputableInPolyTime (fun H₀ => (mmoOrdEdges H₀).flatMap fun uv =>
      List.range (2 * H₀.distinctVertices.length - uv.1)) encGraph (encList encUnary) := by
    refine flatMapWithInput hord ?_
    have h2n : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        2 * q.1.distinctVertices.length - q.2.1)
        (encPair encGraph (encPair encUnary encUnary)) encUnary :=
      unary_sub' (unary_mul' (const 2) (hlen0.comp (fst _ _)))
        ((fst encUnary encUnary).comp (snd encGraph (encPair encUnary encUnary)))
    exact range.comp h2n
  exact (length_list encUnary).comp hfm

private lemma computableInPolyTime_mmoParams :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => mmoParams p.1 p.2)
      (encPair encGraph encUnary)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) := by
  have hSB := computableInPolyTime_mmoSB.comp (fst encGraph encUnary)
  have hdiv := unary_div2_polyTime
  have hN0 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      p.1.distinctVertices.length) (encPair encGraph encUnary) encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
  have hn := unary_mul' (const 2) hN0
  have hn1 := unary_add' hn (const 1)
  have hm := snd encGraph encUnary
  have hWg := unary_mul' (unary_sub' hm (const 1)) hn1
  have hWh := unary_mul' (const 2) hn1
  have hhalf := hdiv.comp (unary_mul' hn hn1)
  have hKB := unary_sub' (unary_sub' (unary_add' hhalf hSB) hn) (const 1)
  have hr := unary_add'
    (unary_max.comp (hWg.prod (unary_max.comp (hWh.prod hKB)))) (const 1)
  simp only [mmoParams_def]
  exact hWg.prod (hWh.prod (hKB.prod hr))

private lemma computableInPolyTime_mmoCoreEnd :
    ComputableInPolyTime mmoCoreEnd encUnary encUnary :=
  unary_add' id' (unary_mul' (unary_mul' (const 3) id') id')

private lemma computableInPolyTime_mmoVS :
    ComputableInPolyTime mmoVS encUnary encUnary := id'

private lemma computableInPolyTime_mmoVB :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => mmoVB t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  let encP := encPair encUnary encUnary
  let hm := (fst encUnary encUnary).comp (fst encP encUnary)
  let hi := (snd encUnary encUnary).comp (fst encP encUnary)
  let hj := snd encP encUnary
  unary_add' hm (unary_add' (unary_mul' hi hm) hj)

private lemma computableInPolyTime_mmoVBbar :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => mmoVBbar t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  let encP := encPair encUnary encUnary
  let hm := (fst encUnary encUnary).comp (fst encP encUnary)
  let hi := (snd encUnary encUnary).comp (fst encP encUnary)
  let hj := snd encP encUnary
  unary_add' (unary_add' hm (unary_mul' hm hm)) (unary_add' (unary_mul' hi hm) hj)

private lemma computableInPolyTime_mmoVT :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => mmoVT t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  let encP := encPair encUnary encUnary
  let hm := (fst encUnary encUnary).comp (fst encP encUnary)
  let hi := (snd encUnary encUnary).comp (fst encP encUnary)
  let hj := snd encP encUnary
  unary_add' (unary_add' hm (unary_mul' (unary_mul' (const 2) hm) hm))
    (unary_add' (unary_mul' hi hm) hj)

private lemma computableInPolyTime_mmoVG :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × (ℕ × ℕ) => mmoVG t.1.1 t.1.2 t.2.1 t.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary :=
  let encP := encPair encUnary encUnary
  let hm := (fst encUnary encUnary).comp (fst encP encP)
  let hn := (snd encUnary encUnary).comp (fst encP encP)
  let hi := (fst encUnary encUnary).comp (snd encP encP)
  let hv := (snd encUnary encUnary).comp (snd encP encP)
  unary_add' (computableInPolyTime_mmoCoreEnd.comp hm) (unary_add' (unary_mul' hi hn) hv)

private lemma computableInPolyTime_mmoVH :
    ComputableInPolyTime
      (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => mmoVH t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encUnary (encPair encUnary encUnary)))
      encUnary :=
  let encU2 := encPair encUnary encUnary
  let encU3 := encPair encUnary encU2
  let h1 := fst encU3 encU3
  let h2 := snd encU3 encU3
  let hm := (fst encUnary encU2).comp h1
  let hn := (fst encUnary encUnary).comp ((snd encUnary encU2).comp h1)
  let hE := (snd encUnary encUnary).comp ((snd encUnary encU2).comp h1)
  let hi := (fst encUnary encU2).comp h2
  let hj := (fst encUnary encUnary).comp ((snd encUnary encU2).comp h2)
  let hk := (snd encUnary encUnary).comp ((snd encUnary encU2).comp h2)
  unary_add'
    (unary_add'
      (unary_add' (computableInPolyTime_mmoCoreEnd.comp hm) (unary_mul' hm hn))
      (unary_mul' (unary_add' (unary_mul' hi hm) hj) hE))
    hk

private lemma computableInPolyTime_mmoNBase :
    ComputableInPolyTime (fun t : ℕ × (ℕ × ℕ) => mmoNBase t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary :=
  let encU2 := encPair encUnary encUnary
  let hm := fst encUnary encU2
  let hn := (fst encUnary encUnary).comp (snd encUnary encU2)
  let hE := (snd encUnary encUnary).comp (snd encUnary encU2)
  unary_add' (unary_add' (computableInPolyTime_mmoCoreEnd.comp hm) (unary_mul' hm hn))
    (unary_mul' (unary_mul' hm hm) hE)

private lemma computableInPolyTime_mmoN0 :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      p.1.distinctVertices.length) (encPair encGraph encUnary) encUnary :=
  (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))

private lemma computableInPolyTime_mmoN :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      2 * p.1.distinctVertices.length) (encPair encGraph encUnary) encUnary :=
  unary_mul' (const 2) computableInPolyTime_mmoN0

private lemma computableInPolyTime_mmoE2 :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (mmoOrdEdges p.1).length) (encPair encGraph encUnary) encUnary :=
  (length_list (encPair encUnary encUnary)).comp
    (computableInPolyTime_mmoOrdEdges.comp (fst encGraph encUnary))

private lemma computableInPolyTime_mmoBaseWithCap :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => mmoBaseWithCap p.1 p.2)
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) := by
  let encP := encPair encGraph encUnary
  let encP1 := encPair encP encUnary
  let encP2 := encPair encP1 encUnary
  have hps := computableInPolyTime_mmoParams
  have hord := computableInPolyTime_mmoOrdEdges
  have hN0 := computableInPolyTime_mmoN0
  have hn := computableInPolyTime_mmoN
  have hE2 := computableInPolyTime_mmoE2
  have hWg := hps.fst'
  have hWh := hps.snd'.fst'
  have hKB := hps.snd'.snd'.fst'
  have hm := snd encGraph encUnary
  have hrm := range.comp hm
  have hrm1 := range.comp (hm.comp (fst encP encUnary))
  have hlS : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range p.2).map fun i => (mmoVS i, (mmoParams p.1 p.2).1))
      encP (encList (encPair encUnary encUnary)) :=
    mapWithInput hrm ((computableInPolyTime_mmoVS.comp (snd encP encUnary)).prod
      (hWg.comp (fst encP encUnary)))
  have hne : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      (List.range q.1.2).filter fun j => decide (q.2 ≠ j)) encP1 (encList encUnary) :=
    filterWithInput hrm1
      (decide_ne ((snd encP encUnary).comp (fst encP1 encUnary)) (snd encP1 encUnary))
  have hlt : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      (List.range q.1.2).filter fun j => decide (q.2 < j)) encP1 (encList encUnary) :=
    filterWithInput hrm1
      (unary_lt' ((snd encP encUnary).comp (fst encP1 encUnary)) (snd encP1 encUnary))
  let arg2_m := hm.comp ((fst encP encUnary).comp (fst encP1 encUnary))
  let arg2_i := (snd encP encUnary).comp (fst encP1 encUnary)
  let arg2_j := snd encP1 encUnary
  let arg2_p := (fst encP encUnary).comp (fst encP1 encUnary)
  have hlB : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i ≠ j)).map fun j =>
          (mmoVB p.2 i j, (mmoParams p.1 p.2).2.2.1))
      encP (encList (encPair encUnary encUnary)) :=
    flatMapWithInput hrm (mapWithInput hne
      ((computableInPolyTime_mmoVB.comp ((arg2_m.prod arg2_i).prod arg2_j)).prod
        (hKB.comp arg2_p)))
  have hlBbar : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i ≠ j)).map fun j =>
          (mmoVBbar p.2 i j, (mmoParams p.1 p.2).2.2.1))
      encP (encList (encPair encUnary encUnary)) :=
    flatMapWithInput hrm (mapWithInput hne
      ((computableInPolyTime_mmoVBbar.comp ((arg2_m.prod arg2_i).prod arg2_j)).prod
        (hKB.comp arg2_p)))
  have hlT : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i < j)).map fun j =>
          (mmoVT p.2 i j, (mmoParams p.1 p.2).2.1))
      encP (encList (encPair encUnary encUnary)) :=
    flatMapWithInput hrm (mapWithInput hlt
      ((computableInPolyTime_mmoVT.comp ((arg2_m.prod arg2_i).prod arg2_j)).prod
        (hWh.comp arg2_p)))
  have hlG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      (List.range p.2).flatMap fun i =>
        (List.range n).map fun v => (mmoVG p.2 n i v, (mmoParams p.1 p.2).1))
      encP (encList (encPair encUnary encUnary)) :=
    flatMapWithInput hrm (mapWithInput (range.comp (hn.comp (fst encP encUnary)))
      ((computableInPolyTime_mmoVG.comp
        ((arg2_m.prod (hn.comp arg2_p)).prod (arg2_i.prod arg2_j))).prod (hWg.comp arg2_p)))
  let arg3_p := (fst encP encUnary).comp ((fst encP1 encUnary).comp (fst encP2 encUnary))
  let arg3_m := hm.comp arg3_p
  let arg3_n := hn.comp arg3_p
  let arg3_E := hE2.comp arg3_p
  let arg3_i := (snd encP encUnary).comp ((fst encP1 encUnary).comp (fst encP2 encUnary))
  let arg3_j := (snd encP1 encUnary).comp (fst encP2 encUnary)
  let arg3_k := snd encP2 encUnary
  have hlH : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      let E₂ := (mmoOrdEdges p.1).length
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).map fun idx => (mmoVH p.2 n E₂ i j idx, (mmoParams p.1 p.2).2.1))
      encP (encList (encPair encUnary encUnary)) :=
    flatMapWithInput hrm (flatMapWithInput hlt (mapWithInput
      (range.comp (hE2.comp arg2_p))
      ((computableInPolyTime_mmoVH.comp
        ((arg3_m.prod (arg3_n.prod arg3_E)).prod (arg3_i.prod (arg3_j.prod arg3_k)))).prod
        (hWh.comp arg3_p))))
  simp only [mmoBaseWithCap_def]
  exact (listAppend _).comp (((listAppend _).comp (((listAppend _).comp
    ((listAppend _).comp (hlS.prod hlB) |>.prod hlBbar) |>.prod hlT))).prod
    ((listAppend _).comp (hlG.prod hlH)))

private lemma computableInPolyTime_mmoWeightedEdges :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => mmoWeightedEdges p.1 p.2)
      (encPair encGraph encUnary) (encList (encPair (encPair encUnary encUnary) encUnary)) := by
  let encP := encPair encGraph encUnary
  let encP1 := encPair encP encUnary
  let encP2 := encPair encP1 encUnary
  have hps := computableInPolyTime_mmoParams
  have hord := computableInPolyTime_mmoOrdEdges
  have hbase := computableInPolyTime_mmoBaseWithCap
  have hN0 := computableInPolyTime_mmoN0
  have hn := computableInPolyTime_mmoN
  have hE2 := computableInPolyTime_mmoE2
  have hWg := hps.fst'
  have hWh := hps.snd'.fst'
  have hr := hps.snd'.snd'.snd'
  have hm := snd encGraph encUnary
  have hrm := range.comp hm
  have hrm1 := range.comp (hm.comp (fst encP encUnary))
  have hne : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      (List.range q.1.2).filter fun j => decide (q.2 ≠ j)) encP1 (encList encUnary) :=
    filterWithInput hrm1
      (decide_ne ((snd encP encUnary).comp (fst encP1 encUnary)) (snd encP1 encUnary))
  have hlt : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      (List.range q.1.2).filter fun j => decide (q.2 < j)) encP1 (encList encUnary) :=
    filterWithInput hrm1
      (unary_lt' ((snd encP encUnary).comp (fst encP1 encUnary)) (snd encP1 encUnary))
  let arg2_p := (fst encP encUnary).comp (fst encP1 encUnary)
  let arg2_m := hm.comp arg2_p
  let arg2_i := (snd encP encUnary).comp (fst encP1 encUnary)
  let arg2_v := snd encP1 encUnary
  let arg3_p := (fst encP encUnary).comp ((fst encP1 encUnary).comp (fst encP2 encUnary))
  let arg3_m := hm.comp arg3_p
  let arg3_n := hn.comp arg3_p
  let arg3_E := hE2.comp arg3_p
  let arg3_i := (snd encP encUnary).comp ((fst encP1 encUnary).comp (fst encP2 encUnary))
  let arg3_j := (snd encP1 encUnary).comp (fst encP2 encUnary)
  let arg3_v := snd encP2 encUnary
  have he1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      (List.range p.2).flatMap fun i =>
        (List.range n).map fun v => ((mmoVS i, mmoVG p.2 n i v), (mmoParams p.1 p.2).1))
      encP (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    flatMapWithInput hrm (mapWithInput (range.comp (hn.comp (fst encP encUnary)))
      (((computableInPolyTime_mmoVS.comp arg2_i).prod
        (computableInPolyTime_mmoVG.comp
          ((arg2_m.prod (hn.comp arg2_p)).prod (arg2_i.prod arg2_v)))).prod (hWg.comp arg2_p)))
  have he2 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i ≠ j)).flatMap fun j =>
          (List.range n).flatMap fun v =>
            [((mmoVB p.2 i j, mmoVG p.2 n i v), v + 1),
             ((mmoVBbar p.2 i j, mmoVG p.2 n i v), n - v)])
      encP (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    flatMapWithInput hrm (flatMapWithInput hne (flatMapWithInput
      (range.comp (hn.comp arg2_p))
      (let hVG3 := computableInPolyTime_mmoVG.comp ((arg3_m.prod arg3_n).prod (arg3_i.prod arg3_v))
       let hVB3 := computableInPolyTime_mmoVB.comp ((arg3_m.prod arg3_i).prod arg3_j)
       let hVBbar3 := computableInPolyTime_mmoVBbar.comp ((arg3_m.prod arg3_i).prod arg3_j)
       poly_list2 ((hVB3.prod hVG3).prod (unary_add' arg3_v (const 1)))
         ((hVBbar3.prod hVG3).prod (unary_sub' arg3_n arg3_v)))))
  have he3 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      let E₂ := (mmoOrdEdges p.1).length
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).map fun idx =>
            ((mmoVT p.2 i j, mmoVH p.2 n E₂ i j idx), (mmoParams p.1 p.2).2.1))
      encP (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    flatMapWithInput hrm (flatMapWithInput hlt (mapWithInput
      (range.comp (hE2.comp arg2_p))
      (((computableInPolyTime_mmoVT.comp ((arg3_m.prod arg3_i).prod arg3_j)).prod
        (computableInPolyTime_mmoVH.comp
          ((arg3_m.prod (arg3_n.prod arg3_E)).prod (arg3_i.prod (arg3_j.prod arg3_v))))).prod
        (hWh.comp arg3_p))))
  have he4 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      let ordEdges := mmoOrdEdges p.1
      let E₂ := ordEdges.length
      (List.range p.2).flatMap fun i =>
        ((List.range p.2).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).flatMap fun idx =>
            let uv := ordEdges.getD idx (0, 0)
            [((mmoVB p.2 i j, mmoVH p.2 n E₂ i j idx), n - uv.1),
             ((mmoVBbar p.2 i j, mmoVH p.2 n E₂ i j idx), uv.1 + 1),
             ((mmoVB p.2 j i, mmoVH p.2 n E₂ i j idx), n - uv.2),
             ((mmoVBbar p.2 j i, mmoVH p.2 n E₂ i j idx), uv.2 + 1)])
      encP (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    flatMapWithInput hrm (flatMapWithInput hlt (flatMapWithInput
      (range.comp (hE2.comp arg2_p))
      (let huv := listGetDWithInput (hord.comp ((fst encGraph encUnary).comp arg3_p)) arg3_v (0, 0)
       let hu1 := huv.fst'
       let hu2 := huv.snd'
       let hVH3 := computableInPolyTime_mmoVH.comp
         ((arg3_m.prod (arg3_n.prod arg3_E)).prod (arg3_i.prod (arg3_j.prod arg3_v)))
       let hVBij := computableInPolyTime_mmoVB.comp ((arg3_m.prod arg3_i).prod arg3_j)
       let hVBbarij := computableInPolyTime_mmoVBbar.comp ((arg3_m.prod arg3_i).prod arg3_j)
       let hVBji := computableInPolyTime_mmoVB.comp ((arg3_m.prod arg3_j).prod arg3_i)
       let hVBbarji := computableInPolyTime_mmoVBbar.comp ((arg3_m.prod arg3_j).prod arg3_i)
       poly_list4
         ((hVBij.prod hVH3).prod (unary_sub' arg3_n hu1))
         ((hVBbarij.prod hVH3).prod (unary_add' hu1 (const 1)))
         ((hVBji.prod hVH3).prod (unary_sub' arg3_n hu2))
         ((hVBbarji.prod hVH3).prod (unary_add' hu2 (const 1))))))
  have he5 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let n := 2 * p.1.distinctVertices.length
      let E₂ := (mmoOrdEdges p.1).length
      let N_base := mmoNBase p.2 n E₂
      let r := (mmoParams p.1 p.2).2.2.2
      (mmoBaseWithCap p.1 p.2).flatMap fun zc =>
        let z := zc.1
        let cz := zc.2
        [((z, mmoVY N_base z), r - cz),
         ((mmoVY N_base z, mmoVU1 N_base z), r),
         ((mmoVU1 N_base z, mmoVU2 N_base z), r),
         ((mmoVU1 N_base z, mmoVU3 N_base z), r),
         ((mmoVU2 N_base z, mmoVU3 N_base z), r)])
      encP (encList (encPair (encPair encUnary encUnary) encUnary)) := by
    refine flatMapWithInput hbase ?_
    let encZc := encPair encUnary encUnary
    let hp := fst encP encZc
    let hzc := snd encP encZc
    let hz := hzc.fst'
    let hcz := hzc.snd'
    let hr' := hr.comp hp
    let hNB := computableInPolyTime_mmoNBase.comp
      ((hm.comp hp).prod ((hn.comp hp).prod (hE2.comp hp)))
    let h4z := unary_mul' (const 4) hz
    let hY := unary_add' hNB h4z
    let hU1 := unary_add' hY (const 1)
    let hU2 := unary_add' hY (const 2)
    let hU3 := unary_add' hY (const 3)
    exact poly_list5
      ((hz.prod hY).prod (unary_sub' hr' hcz))
      ((hY.prod hU1).prod hr')
      ((hU1.prod hU2).prod hr')
      ((hU1.prod hU3).prod hr')
      ((hU2.prod hU3).prod hr')
  simp only [mmoWeightedEdges_def]
  exact (listAppend _).comp
    (((listAppend _).comp
      (((listAppend _).comp ((listAppend _).comp (he1.prod he2) |>.prod he3)).prod he4)).prod
      he5)

private lemma list_unary_to_nat_polyTime :
    ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) := by
  simpa only [Function.comp_def, List.map_id'] using
    mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true)
      (id' (encIn := encList encUnary))

private lemma list_pair_unary_to_nat_polyTime :
    ComputableInPolyTime (fun l : List (ℕ × ℕ) => l)
      (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
  have hp : ComputableInPolyTime (fun q : Bool × (ℕ × ℕ) => (q.2.1, q.2.2))
      (encPair encBool (encPair encUnary encUnary)) (encPair encNat encNat) :=
    (unary_to_binary.comp ((fst encUnary encUnary).comp
      (snd encBool (encPair encUnary encUnary)))).prod
      (unary_to_binary.comp ((snd encUnary encUnary).comp
        (snd encBool (encPair encUnary encUnary))))
  simpa only [Prod.mk.eta, List.map_id'] using
    mapWith hp (const true) (id' (encIn := encList (encPair encUnary encUnary)))

private lemma computableInPolyTime_cliqueToMMOMain :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => cliqueToMMOMain p.1 p.2)
      (encPair encGraph encUnary) encMinMaxOutdegreeInstance := by
  let encP := encPair encGraph encUnary
  let encE := encPair (encPair encUnary encUnary) encUnary
  have hbase := computableInPolyTime_mmoBaseWithCap
  have hord := computableInPolyTime_mmoOrdEdges
  have hwes := computableInPolyTime_mmoWeightedEdges
  have hps := computableInPolyTime_mmoParams
  have hN0 := computableInPolyTime_mmoN0
  have hn := computableInPolyTime_mmoN
  have hE2 := computableInPolyTime_mmoE2
  have hm := snd encGraph encUnary
  have hbaseVerts : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (mmoBaseWithCap p.1 p.2).map (·.1)) encP (encList encUnary) :=
    mapWithInput hbase (snd encP (encPair encUnary encUnary)).fst'
  have hverts_unary : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      let N₀ := p.1.distinctVertices.length
      let n := 2 * N₀
      let E₂ := (mmoOrdEdges p.1).length
      let N_base := mmoNBase p.2 n E₂
      let baseVerts := (mmoBaseWithCap p.1 p.2).map (·.1)
      baseVerts ++ baseVerts.flatMap fun z =>
        [mmoVY N_base z, mmoVU1 N_base z, mmoVU2 N_base z, mmoVU3 N_base z])
      encP (encList encUnary) := by
    refine (listAppend encUnary).comp (hbaseVerts.prod (flatMapWithInput hbaseVerts ?_))
    let hp := fst encP encUnary
    let hz := snd encP encUnary
    let hNB := computableInPolyTime_mmoNBase.comp
      ((hm.comp hp).prod ((hn.comp hp).prod (hE2.comp hp)))
    let hY := unary_add' hNB (unary_mul' (const 4) hz)
    exact poly_list4 hY (unary_add' hY (const 1)) (unary_add' hY (const 2))
      (unary_add' hY (const 3))
  have hverts_nat := list_unary_to_nat_polyTime.comp hverts_unary
  have hedges_unary : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (mmoWeightedEdges p.1 p.2).map (·.1))
      encP (encList (encPair encUnary encUnary)) :=
    mapWithInput hwes (snd encP encE).fst'
  have hedges_nat := list_pair_unary_to_nat_polyTime.comp hedges_unary
  have hweights : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (mmoWeightedEdges p.1 p.2).map (·.2)) encP (encList encUnary) :=
    mapWithInput hwes (snd encP encE).snd'
  have hr : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (mmoParams p.1 p.2).2.2.2) encP encUnary := hps.snd'.snd'.snd'
  simp only [cliqueToMMOMain_def]
  exact encMinMaxOutdegreeInstance_mk_polyTime
    (encGraph_mk_polyTime hverts_nat hedges_nat) hweights hr

theorem computableInPolyTime_cliqueToMMO :
    ComputableInPolyTime cliqueToMMO encCliqueInstance encMinMaxOutdegreeInstance := by
  have hN0 : ComputableInPolyTime (fun x : CliqueInstance =>
      x.graph.distinctVertices.length) encCliqueInstance encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (encCliqueInstance_graph_polyTime id'))
  have hm : ComputableInPolyTime (fun x : CliqueInstance =>
      min (x.graph.distinctVertices.length + 2) x.m) encCliqueInstance encUnary :=
    binary_min_unary' (unary_add' hN0 (const 2)) (encCliqueInstance_m_polyTime id')
  have hmain := computableInPolyTime_cliqueToMMOMain.comp
    ((encCliqueInstance_graph_polyTime id').prod hm)
  have hord := computableInPolyTime_mmoOrdEdges.comp (encCliqueInstance_graph_polyTime id')
  have hElen := (length_list (encPair encUnary encUnary)).comp hord
  rw [cliqueToMMO_fun]
  exact ite' (decide_eq' hm (const 0)) (const mmoYesInstance)
    (ite' (unary_lt' hN0 hm) (const mmoNoInstance)
      (ite' (decide_eq' hm (const 1)) (const mmoYesInstance)
        (ite' (decide_eq' hElen (const 0)) (const mmoNoInstance) hmain)))

/-- **Minimum Maximum Outdegree** (with unary weights and unary bound `r`) is `W[1]`-hard
parameterized by the treewidth of the input graph (`main.tex:683–700`, Szeider/Fellows-et-al.
reduction). -/
theorem MinMaxOutdegree_wHard :
    WHard 1 encMinMaxOutdegreeInstance (fun x => x.toSimpleGraph.treewidth) MinMaxOutdegree := by
  refine Clique_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToMMO
    (h := fun k => 3 * k ^ 2 + k + 4) cliqueToMMO_treewidth_le cliqueToMMO_mem_iff

end ReductionAndHardness

end Papers.arxiv_2111_06267
