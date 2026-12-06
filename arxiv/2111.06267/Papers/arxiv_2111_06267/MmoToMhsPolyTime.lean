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

public import Papers.arxiv_2111_06267.TreewidthHardness
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Reduction and W[1]-Hardness for Treewidth (Section 4, Theorem 3)

This module proves polynomial-time computability of `mmoToMHS`
(`computableInPolyTime_mmoToMHS`) and deduces **Theorem 3** (`MajorityHarmlessSet_wHard`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section PolyTimeAndHardness

private lemma poly_list2 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod (const []))))

private lemma poly_list3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod ((cons encB).comp (h₃.prod (const []))))))

private lemma poly_list4 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB)
    (h₄ : ComputableInPolyTime f₄ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x, f₄ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod
    ((cons encB).comp (h₃.prod ((cons encB).comp (h₄.prod (const []))))))))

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

private lemma poly_append {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f g : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA))
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encA) :=
  (listAppend encA).comp (hf.prod hg)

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

private lemma computableInPolyTime_edgeWeight :
    ComputableInPolyTime
      (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) =>
        p.1.edgeWeight p.2.1 p.2.2)
      (encPair encMinMaxOutdegreeInstance (encPair encNat encNat)) encUnary := by
  have hspec : (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) => p.1.edgeWeight p.2.1 p.2.2) =
      fun p =>
        let idxs := (List.range p.1.graph.edges.length).filter fun idx =>
          let e := p.1.graph.edges.getD idx (0, 0)
          decide (e = (p.2.1, p.2.2)) || decide (e = (p.2.2, p.2.1))
        if idxs.isEmpty then 0 else p.1.weights.getD (idxs.headD 0) 0 := by
    funext p
    rw [MinMaxOutdegreeInstance.edgeWeight_def]
    have hfilt : ((List.range p.1.graph.edges.length).filter fun idx =>
          let e := p.1.graph.edges.getD idx (0, 0)
          decide (e = (p.2.1, p.2.2) ∨ e = (p.2.2, p.2.1))) =
        ((List.range p.1.graph.edges.length).filter fun idx =>
          let e := p.1.graph.edges.getD idx (0, 0)
          decide (e = (p.2.1, p.2.2)) || decide (e = (p.2.2, p.2.1))) := by
      refine congr_arg (fun f => List.filter f (List.range p.1.graph.edges.length))
        (funext fun idx => ?_)
      dsimp only
      simp
    rw [hfilt]
    cases h : ((List.range p.1.graph.edges.length).filter fun idx =>
        let e := p.1.graph.edges.getD idx (0, 0)
        decide (e = (p.2.1, p.2.2)) || decide (e = (p.2.2, p.2.1))) <;> simp
  rw [hspec]
  let encP := encPair encMinMaxOutdegreeInstance (encPair encNat encNat)
  have hx : ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) => p.1)
      encP encMinMaxOutdegreeInstance := fst _ _
  have hgraph : ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) => p.1.graph)
      encP encGraph := encMinMaxOutdegreeInstance_graph_polyTime hx
  have hedges : ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) => p.1.graph.edges)
      encP (encList (encPair encNat encNat)) := encGraph_edges_polyTime hgraph
  have hrng : ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) =>
      List.range p.1.graph.edges.length) encP (encList encUnary) :=
    range.comp ((length_list (encPair encNat encNat)).comp hedges)
  have hidxs : ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) =>
      (List.range p.1.graph.edges.length).filter fun idx =>
        let e := p.1.graph.edges.getD idx (0, 0)
        decide (e = (p.2.1, p.2.2)) || decide (e = (p.2.2, p.2.1)))
      encP (encList encUnary) := by
    refine filterWithInput hrng ?_
    have hp := fst encP encUnary
    have hidx := snd encP encUnary
    have he := listGetDWithInput (hedges.comp hp) hidx (0, 0)
    have huv := (snd encMinMaxOutdegreeInstance (encPair encNat encNat)).comp hp
    have hvu := huv.snd'.prod huv.fst'
    exact bool_or.comp ((decide_eq' he huv).prod (decide_eq' he hvu))
  have hweights : ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × (ℕ × ℕ) => p.1.weights)
      encP (encList encUnary) := encMinMaxOutdegreeInstance_weights_polyTime hx
  exact ite' ((listIsEmpty' encUnary).comp hidxs) (const 0)
    (listGetDWithInput hweights (listHeadDWithInput hidxs (const 0)) 0)

private lemma computableInPolyTime_validMMOBool :
    ComputableInPolyTime validMMOBool encMinMaxOutdegreeInstance encBool := by
  have hx : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x)
      encMinMaxOutdegreeInstance encMinMaxOutdegreeInstance := id'
  have hdv : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x.graph.distinctVertices)
      encMinMaxOutdegreeInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (encMinMaxOutdegreeInstance_graph_polyTime hx)
  have hr : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x.r)
      encMinMaxOutdegreeInstance encUnary := encMinMaxOutdegreeInstance_r_polyTime hx
  have hN :
      ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x.graph.distinctVertices.length)
        encMinMaxOutdegreeInstance encUnary := (length_list encNat).comp hdv
  have h1 : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => decide (1 ≤ x.r))
      encMinMaxOutdegreeInstance encBool := unary_le' (const 1) hr
  have hall : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (List.range x.graph.distinctVertices.length).all fun ia =>
        (List.range x.graph.distinctVertices.length).all fun ib =>
          let u := x.graph.distinctVertices.getD ia 0
          let v := x.graph.distinctVertices.getD ib 0
          !decide (ia ≠ ib && x.graph.adjBool u v) || decide (1 ≤ x.edgeWeight u v))
      encMinMaxOutdegreeInstance encBool := by
    refine allWithInput (range.comp hN) ?_
    let encQ := encPair encMinMaxOutdegreeInstance encUnary
    have hq_x : ComputableInPolyTime (fun q : MinMaxOutdegreeInstance × ℕ => q.1)
        encQ encMinMaxOutdegreeInstance := fst _ _
    have hq_ia : ComputableInPolyTime (fun q : MinMaxOutdegreeInstance × ℕ => q.2)
        encQ encUnary := snd _ _
    refine allWithInput (range.comp (hN.comp hq_x)) ?_
    have hrx := hq_x.comp (fst encQ encUnary)
    have hria := hq_ia.comp (fst encQ encUnary)
    have hrib := snd encQ encUnary
    have hdv' := hdv.comp hrx
    have hu := listGetDWithInput hdv' hria 0
    have hv := listGetDWithInput hdv' hrib 0
    have hne := decide_ne hria hrib
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (encMinMaxOutdegreeInstance_graph_polyTime hrx) hu hv
    have hw := computableInPolyTime_edgeWeight.comp (hrx.prod (hu.prod hv))
    exact bool_or.comp ((bool_not.comp (bool_and.comp (hne.prod hadj))).prod
      (unary_le' (const 1) hw))
  rw [validMMOBool_fun]
  exact bool_and.comp (h1.prod hall)

private lemma computableInPolyTime_mhsEdges :
    ComputableInPolyTime mhsEdges encMinMaxOutdegreeInstance
      (encList (encPair (encPair encUnary encUnary) encUnary)) := by
  have hx : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x)
      encMinMaxOutdegreeInstance encMinMaxOutdegreeInstance := id'
  have hdv : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x.graph.distinctVertices)
      encMinMaxOutdegreeInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (encMinMaxOutdegreeInstance_graph_polyTime hx)
  have hN :
      ComputableInPolyTime (fun x : MinMaxOutdegreeInstance => x.graph.distinctVertices.length)
        encMinMaxOutdegreeInstance encUnary := (length_list encNat).comp hdv
  rw [mhsEdges_fun]
  dsimp only
  refine flatMapWithInput (range.comp hN) ?_
  let encQ := encPair encMinMaxOutdegreeInstance encUnary
  have hq_x : ComputableInPolyTime (fun q : MinMaxOutdegreeInstance × ℕ => q.1)
      encQ encMinMaxOutdegreeInstance := fst _ _
  have hq_u : ComputableInPolyTime (fun q : MinMaxOutdegreeInstance × ℕ => q.2)
      encQ encUnary := snd _ _
  refine mapWithInput (filterWithInput (range.comp (hN.comp hq_x)) ?_) ?_
  · have hrx := hq_x.comp (fst encQ encUnary)
    have hru := hq_u.comp (fst encQ encUnary)
    have hrv := snd encQ encUnary
    have hdv' := hdv.comp hrx
    have hu := listGetDWithInput hdv' hru 0
    have hv := listGetDWithInput hdv' hrv 0
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (encMinMaxOutdegreeInstance_graph_polyTime hrx) hu hv
    exact bool_and.comp ((unary_lt' hru hrv).prod hadj)
  · have hrx := hq_x.comp (fst encQ encUnary)
    have hru := hq_u.comp (fst encQ encUnary)
    have hrv := snd encQ encUnary
    have hdv' := hdv.comp hrx
    have hu := listGetDWithInput hdv' hru 0
    have hv := listGetDWithInput hdv' hrv 0
    have hw := computableInPolyTime_edgeWeight.comp (hrx.prod (hu.prod hv))
    simpa only [Function.comp_def] using (hru.prod hrv).prod hw

private lemma mhsDw_eq_flatMap_length (x : MinMaxOutdegreeInstance) (u : ℕ) :
    mhsDw x u = ((mhsEdges x).flatMap fun p =>
      if decide (p.1.1 = u) || decide (p.1.2 = u) then List.range p.2 else []).length := by
  rw [mhsDw_def]
  rw [foldl_sum_eq_sum_pairs, Nat.zero_add, List.length_flatMap]
  congr 1; congr 1; funext p
  by_cases h : p.1.1 = u ∨ p.1.2 = u
  · have hb : (decide (p.1.1 = u) || decide (p.1.2 = u)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h
    simp [h, hb]
  · have hb : (decide (p.1.1 = u) || decide (p.1.2 = u)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp h
    simp [h, hb]

private lemma computableInPolyTime_mhsDw :
    ComputableInPolyTime (fun p : MinMaxOutdegreeInstance × ℕ => mhsDw p.1 p.2)
      (encPair encMinMaxOutdegreeInstance encUnary) encUnary := by
  have heq : (fun p : MinMaxOutdegreeInstance × ℕ => mhsDw p.1 p.2) =
      fun p => ((mhsEdges p.1).flatMap fun q =>
        if decide (q.1.1 = p.2) || decide (q.1.2 = p.2) then List.range q.2 else []).length :=
    funext fun p => mhsDw_eq_flatMap_length p.1 p.2
  rw [heq]
  have hed := computableInPolyTime_mhsEdges.comp (fst encMinMaxOutdegreeInstance encUnary)
  refine (length_list encUnary).comp (flatMapWithInput hed ?_)
  let hp := fst (encPair encMinMaxOutdegreeInstance encUnary)
    (encPair (encPair encUnary encUnary) encUnary)
  let hq := snd (encPair encMinMaxOutdegreeInstance encUnary)
    (encPair (encPair encUnary encUnary) encUnary)
  let hu := (snd encMinMaxOutdegreeInstance encUnary).comp hp
  let hq1 := hq.fst'.fst'
  let hq2 := hq.fst'.snd'
  let hqw := hq.snd'
  exact ite' (bool_or.comp ((decide_eq' hq1 hu).prod (decide_eq' hq2 hu)))
    (range.comp hqw) (const [])

private lemma mhsDMax_eq_flatMap_length (x : MinMaxOutdegreeInstance) :
    mhsDMax x = ((mhsEdges x).flatMap fun p => List.range p.2).length + 1 := by
  rw [mhsDMax_def]
  rw [foldl_sum_eq_sum_pairs, Nat.zero_add, List.length_flatMap]
  congr 1; simp [List.length_range]

private lemma mhsWMax_eq_filter_length (x : MinMaxOutdegreeInstance) :
    mhsWMax x =
      ((List.range (mhsDMax x)).filter fun m =>
        (mhsEdges x).any fun p => decide (m < p.2)).length + 1 := by
  rw [mhsWMax_def]
  congr 1
  set M := (mhsEdges x).foldl (fun acc p => max acc p.2) 0
  have hle_sum : ∀ l : List ((ℕ × ℕ) × ℕ), ∀ init : ℕ,
      l.foldl (fun acc p => max acc p.2) init ≤ l.foldl (fun acc p => acc + p.2) init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons a xs ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 : max init a.2 ≤ init + a.2 := by omega
      have hmono : ∀ ys : List ((ℕ × ℕ) × ℕ), ∀ a b, a ≤ b →
          ys.foldl (fun acc p => max acc p.2) a ≤ ys.foldl (fun acc p => max acc p.2) b := by
        intro ys
        induction ys with
        | nil => intro _ _ h; exact h
        | cons y ys' ih' =>
          intro _ _ h; simp only [List.foldl_cons]; exact ih' _ _ (max_le_max_right y.2 h)
      exact (hmono xs _ _ h1).trans (ih _)
  have hM_lt : M < mhsDMax x := by
    rw [mhsDMax_def]; exact Nat.lt_succ_of_le (hle_sum (mhsEdges x) 0)
  have hmem_M : ∀ m, m < M ↔ ∃ p ∈ mhsEdges x, m < p.2 := by
    suffices hgen : ∀ l : List ((ℕ × ℕ) × ℕ), ∀ init m,
        m < l.foldl (fun acc p => max acc p.2) init ↔ m < init ∨ ∃ p ∈ l, m < p.2 by
      intro m; simpa using hgen (mhsEdges x) 0 m
    intro l
    induction l with
    | nil => intro init m; simp
    | cons a xs ih =>
      intro init m
      simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp, ih]
      rw [lt_max_iff]
      tauto
  symm
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hset : ((List.range (mhsDMax x)).filter fun m =>
      (mhsEdges x).any fun p => decide (m < p.2)).toFinset = (List.range M).toFinset := by
    ext m
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
      decide_eq_true_eq]
    rw [← hmem_M]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.trans hM_lt, h⟩⟩
  rw [hset, List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private lemma computableInPolyTime_mhsDMax :
    ComputableInPolyTime mhsDMax encMinMaxOutdegreeInstance encUnary := by
  have heq : mhsDMax = fun x => ((mhsEdges x).flatMap fun p => List.range p.2).length + 1 :=
    funext mhsDMax_eq_flatMap_length
  rw [heq]
  have hed := computableInPolyTime_mhsEdges
  exact unary_add' ((length_list encUnary).comp
    (flatMapWithInput hed (range.comp (snd encMinMaxOutdegreeInstance
      (encPair (encPair encUnary encUnary) encUnary) |>.snd')))) (const 1)

private lemma computableInPolyTime_mhsWMax :
    ComputableInPolyTime mhsWMax encMinMaxOutdegreeInstance encUnary := by
  have heq : mhsWMax = fun x =>
      ((List.range (mhsDMax x)).filter fun m =>
        (mhsEdges x).any fun p => decide (m < p.2)).length + 1 :=
    funext mhsWMax_eq_filter_length
  rw [heq]
  refine unary_add' ((length_list encUnary).comp
    (filterWithInput (range.comp computableInPolyTime_mhsDMax) ?_)) (const 1)
  have hed := computableInPolyTime_mhsEdges.comp (fst encMinMaxOutdegreeInstance encUnary)
  refine anyWithInput hed ?_
  let hm := (snd encMinMaxOutdegreeInstance encUnary).comp
    (fst (encPair encMinMaxOutdegreeInstance encUnary)
      (encPair (encPair encUnary encUnary) encUnary))
  let hw := (snd (encPair encMinMaxOutdegreeInstance encUnary)
    (encPair (encPair encUnary encUnary) encUnary)).snd'
  exact unary_lt' hm hw

private lemma computableInPolyTime_mhsTriCap :
    ComputableInPolyTime mhsTriCap encMinMaxOutdegreeInstance encUnary := by
  rw [mhsTriCap_fun]
  have hr := encMinMaxOutdegreeInstance_r_polyTime id'
  exact unary_add'
    (unary_add' (unary_mul' (const 2) (unary_add' hr (const 1))) (unary_add' hr (const 2)))
    (const 6)

private lemma computableInPolyTime_mhsOffT1 :
    ComputableInPolyTime mhsOffT1 encMinMaxOutdegreeInstance encUnary :=
  (length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp
      (encMinMaxOutdegreeInstance_graph_polyTime id'))

private lemma computableInPolyTime_mhsOffT2 :
    ComputableInPolyTime mhsOffT2 encMinMaxOutdegreeInstance encUnary := by
  rw [mhsOffT2_fun]
  exact unary_add' computableInPolyTime_mhsOffT1
    (unary_mul' (unary_mul' (const 2) ((length_list _).comp computableInPolyTime_mhsEdges))
      computableInPolyTime_mhsWMax)

private lemma computableInPolyTime_mhsOffPend :
    ComputableInPolyTime mhsOffPend encMinMaxOutdegreeInstance encUnary := by
  rw [mhsOffPend_fun]
  exact unary_add' computableInPolyTime_mhsOffT2
    (unary_mul' (unary_mul' (const 3) ((length_list _).comp computableInPolyTime_mhsEdges))
      computableInPolyTime_mhsWMax)

private lemma computableInPolyTime_mhsOffTri :
    ComputableInPolyTime mhsOffTri encMinMaxOutdegreeInstance encUnary := by
  rw [mhsOffTri_fun]
  exact unary_add' computableInPolyTime_mhsOffPend
    (unary_mul' computableInPolyTime_mhsOffT1 computableInPolyTime_mhsDMax)

private lemma mhsVT1_code_eq (x : MinMaxOutdegreeInstance) (eIdx side i : ℕ) :
    mhsVT1 x eIdx side i = mhsOffT1 x + (eIdx * 2 + side) * mhsWMax x + i := rfl

private lemma mhsVT2_code_eq (x : MinMaxOutdegreeInstance) (eIdx kd i : ℕ) :
    mhsVT2 x eIdx kd i = mhsOffT2 x + (eIdx * 3 + kd) * mhsWMax x + i := rfl

private lemma mhsNT1_eq_ite (w i : ℕ) :
    mhsNT1 w i = (2 + if decide (i + 1 < w) then 1 else 0) +
      if decide (0 < i) then 1 else 0 := by
  rw [mhsNT1_def]; simp

private lemma computableInPolyTime_mhsCore_T1 :
    ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (List.range (mhsEdges x).length).flatMap fun eIdx =>
        let w := ((mhsEdges x).getD eIdx ((0, 0), 0)).2
        (List.range 2).flatMap fun side =>
          (List.range w).map fun i => (mhsVT1 x eIdx side i, mhsNT1 w i + 1))
      encMinMaxOutdegreeInstance (encList (encPair encUnary encUnary)) := by
  simp_rw [mhsVT1_code_eq, mhsNT1_eq_ite]
  have hes := computableInPolyTime_mhsEdges
  have hW := computableInPolyTime_mhsWMax
  have hT1 := computableInPolyTime_mhsOffT1
  refine flatMapWithInput (range.comp ((length_list _).comp hes)) ?_
  let hx1 := fst encMinMaxOutdegreeInstance encUnary
  let he1 := snd encMinMaxOutdegreeInstance encUnary
  refine flatMapWithInput (const (encIn := encPair encMinMaxOutdegreeInstance encUnary)
    (encOut := encList encUnary) (List.range 2)) ?_
  let hq1 := fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hx2 := hx1.comp hq1
  let he2 := he1.comp hq1
  let hs2 := snd (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hw2 := (listGetDWithInput (hes.comp hx2) he2 ((0, 0), 0)).snd'
  refine mapWithInput (range.comp hw2) ?_
  let hq2 := fst (encPair (encPair encMinMaxOutdegreeInstance encUnary) encUnary) encUnary
  let hx3 := hx2.comp hq2
  let he3 := he2.comp hq2
  let hs3 := hs2.comp hq2
  let hi3 := snd (encPair (encPair encMinMaxOutdegreeInstance encUnary) encUnary) encUnary
  let hw3 := hw2.comp hq2
  let hvt1 := unary_add'
    (unary_add' (hT1.comp hx3)
      (unary_mul' (unary_add' (unary_mul' he3 (const 2)) hs3) (hW.comp hx3))) hi3
  let hnt1 := unary_add'
    (unary_add' (const 2) (ite' (unary_lt' (unary_add' hi3 (const 1)) hw3) (const 1) (const 0)))
    (ite' (unary_lt' (const 0) hi3) (const 1) (const 0))
  exact hvt1.prod (unary_add' hnt1 (const 1))

private lemma computableInPolyTime_mhsCore_T2 :
    ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (List.range (mhsEdges x).length).flatMap fun eIdx =>
        let w := ((mhsEdges x).getD eIdx ((0, 0), 0)).2
        let k0 := (List.range w).map fun i => (mhsVT2 x eIdx 0 i, 1)
        let k1 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 1 i, 1)
        let k2 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 2 i, 1)
        k0 ++ k1 ++ k2)
      encMinMaxOutdegreeInstance (encList (encPair encUnary encUnary)) := by
  simp_rw [mhsVT2_code_eq]
  have hes := computableInPolyTime_mhsEdges
  have hW := computableInPolyTime_mhsWMax
  have hT2 := computableInPolyTime_mhsOffT2
  let encP := encPair encUnary encUnary
  refine flatMapWithInput (range.comp ((length_list _).comp hes)) ?_
  let hx1 := fst encMinMaxOutdegreeInstance encUnary
  let he1 := snd encMinMaxOutdegreeInstance encUnary
  let hw1 := (listGetDWithInput (hes.comp hx1) he1 ((0, 0), 0)).snd'
  let hq := fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hx2 := hx1.comp hq
  let he2 := he1.comp hq
  let hi2 := snd (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let fVT2 (kd : ℕ) (q : MinMaxOutdegreeInstance × ℕ) (i : ℕ) : ℕ × ℕ :=
    (mhsOffT2 q.1 + (q.2 * 3 + kd) * mhsWMax q.1 + i, 1)
  have mkVT2 (kd : ℕ) : ComputableInPolyTime
      (fun p : (MinMaxOutdegreeInstance × ℕ) × ℕ => fVT2 kd p.1 p.2)
      (encPair (encPair encMinMaxOutdegreeInstance encUnary) encUnary) encP := by
    let hvt2 := unary_add'
      (unary_add' (hT2.comp hx2)
        (unary_mul' (unary_add' (unary_mul' he2 (const 3)) (const kd)) (hW.comp hx2))) hi2
    exact hvt2.prod (const 1)
  have hk0 := mapWithInput (f := fVT2 0) (range.comp hw1) (mkVT2 0)
  have hk1 := mapWithInput (f := fVT2 1) (range.comp (unary_sub' hw1 (const 1))) (mkVT2 1)
  have hk2 := mapWithInput (f := fVT2 2) (range.comp (unary_sub' hw1 (const 1))) (mkVT2 2)
  exact poly_append (poly_append hk0 hk1) hk2

private lemma computableInPolyTime_mhsCoreWithTris :
    ComputableInPolyTime mhsCoreWithTris encMinMaxOutdegreeInstance
      (encList (encPair encUnary encUnary)) := by
  have hN := computableInPolyTime_mhsOffT1
  have hr := encMinMaxOutdegreeInstance_r_polyTime (id' (encIn := encMinMaxOutdegreeInstance))
  have hD := computableInPolyTime_mhsDMax
  have hTP := computableInPolyTime_mhsOffPend
  let encP := encPair encUnary encUnary
  have hlOrig : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (List.range x.graph.distinctVertices.length).map fun u =>
        let dw := mhsDw x u
        let tris := if decide (2 * (x.r + 1) < dw) then x.r + 2
          else 2 * ((x.r + 1) - (dw + 1) / 2)
        (mhsVOrig u, tris))
      encMinMaxOutdegreeInstance (encList encP) := by
    refine mapWithInput (range.comp hN) ?_
    let hx1 := fst encMinMaxOutdegreeInstance encUnary
    let hu1 := snd encMinMaxOutdegreeInstance encUnary
    let hdw := computableInPolyTime_mhsDw
    let hr1 := hr.comp hx1
    let hcond := unary_lt' (unary_mul' (const 2) (unary_add' hr1 (const 1))) hdw
    let hthen := unary_add' hr1 (const 2)
    let helse := unary_mul' (const 2)
      (unary_sub' (unary_add' hr1 (const 1)) (unary_div2_polyTime.comp (unary_add' hdw (const 1))))
    exact hu1.prod (ite' hcond hthen helse)
  have hlPend : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (List.range x.graph.distinctVertices.length).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then
          (List.range (dw - x.r)).map fun j => (mhsVPend x u j, 2)
        else [])
      encMinMaxOutdegreeInstance (encList encP) := by
    refine flatMapWithInput (range.comp hN) ?_
    let hx1 := fst encMinMaxOutdegreeInstance encUnary
    let hu1 := snd encMinMaxOutdegreeInstance encUnary
    let hdw := computableInPolyTime_mhsDw
    let hr1 := hr.comp hx1
    let hcond := unary_lt' (unary_mul' (const 2) (unary_add' hr1 (const 1))) hdw
    refine ite' hcond ?_ (const [])
    refine mapWithInput (range.comp (unary_sub' hdw hr1)) ?_
    let hx2 := hx1.comp (fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary)
    let hu2 := hu1.comp (fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary)
    let hj2 := snd (encPair encMinMaxOutdegreeInstance encUnary) encUnary
    let hv := unary_add' (unary_add' (hTP.comp hx2) (unary_mul' hu2 (hD.comp hx2))) hj2
    exact hv.prod (const 2)
  rw [mhsCoreWithTris_fun]
  dsimp only
  exact poly_append (poly_append (poly_append hlOrig hlPend) computableInPolyTime_mhsCore_T1)
    computableInPolyTime_mhsCore_T2

private def mhsMainEdgesOrigT1 (x : MinMaxOutdegreeInstance) : List (ℕ × ℕ) :=
  (List.range (mhsEdges x).length).flatMap fun eIdx =>
    let p := (mhsEdges x).getD eIdx ((0, 0), 0)
    (List.range p.2).flatMap fun i =>
      [(mhsVOrig p.1.1, mhsVT1 x eIdx 0 i), (mhsVOrig p.1.2, mhsVT1 x eIdx 1 i)]

private def mhsMainEdgesOrigPend (x : MinMaxOutdegreeInstance) : List (ℕ × ℕ) :=
  (List.range x.graph.distinctVertices.length).flatMap fun u =>
    let dw := mhsDw x u
    if decide (2 * (x.r + 1) < dw) then
      (List.range (dw - x.r)).map fun j => (mhsVOrig u, mhsVPend x u j)
    else []

private def mhsMainEdgesT1T2 (x : MinMaxOutdegreeInstance) : List (ℕ × ℕ) :=
  (List.range (mhsEdges x).length).flatMap fun eIdx =>
    let w := ((mhsEdges x).getD eIdx ((0, 0), 0)).2
    let e0 := (List.range w).flatMap fun i =>
      [(mhsVT1 x eIdx 0 i, mhsVT2 x eIdx 0 i), (mhsVT1 x eIdx 1 i, mhsVT2 x eIdx 0 i)]
    let e1 := (List.range (w - 1)).flatMap fun i =>
      [(mhsVT1 x eIdx 0 i, mhsVT2 x eIdx 1 i),
       (mhsVT1 x eIdx 1 (i + 1), mhsVT2 x eIdx 1 i)]
    let e2 := (List.range (w - 1)).flatMap fun i =>
      [(mhsVT1 x eIdx 0 (i + 1), mhsVT2 x eIdx 2 i),
       (mhsVT1 x eIdx 1 i, mhsVT2 x eIdx 2 i)]
    e0 ++ e1 ++ e2

private def mhsMainEdgesTris (x : MinMaxOutdegreeInstance) : List (ℕ × ℕ) :=
  (mhsCoreWithTris x).flatMap fun zc =>
    (List.range zc.2).flatMap fun tIdx =>
      let a := mhsVTriA x zc.1 tIdx
      let b := mhsVTriB x zc.1 tIdx
      let c := mhsVTriC x zc.1 tIdx
      [(zc.1, a), (a, b), (a, c), (b, c)]

private lemma mhsMainEdges_split (x : MinMaxOutdegreeInstance) :
    mhsMainEdges x =
      mhsMainEdgesOrigT1 x ++ mhsMainEdgesOrigPend x ++
        mhsMainEdgesT1T2 x ++ mhsMainEdgesTris x := rfl

private lemma computableInPolyTime_mhsMainEdges_eOrigT1 :
    ComputableInPolyTime mhsMainEdgesOrigT1
      encMinMaxOutdegreeInstance (encList (encPair encUnary encUnary)) := by
  unfold mhsMainEdgesOrigT1
  simp_rw [mhsVT1_code_eq]
  have hes := computableInPolyTime_mhsEdges
  have hW := computableInPolyTime_mhsWMax
  have hT1 := computableInPolyTime_mhsOffT1
  refine flatMapWithInput (range.comp ((length_list _).comp hes)) ?_
  let hx1 := fst encMinMaxOutdegreeInstance encUnary
  let he1 := snd encMinMaxOutdegreeInstance encUnary
  let hp1 := listGetDWithInput (hes.comp hx1) he1 ((0, 0), 0)
  refine flatMapWithInput (range.comp hp1.snd') ?_
  let hq := fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hx2 := hx1.comp hq
  let he2 := he1.comp hq
  let hp2 := hp1.comp hq
  let hi2 := snd (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hvt1_0 := unary_add'
    (unary_add' (hT1.comp hx2)
      (unary_mul' (unary_add' (unary_mul' he2 (const 2)) (const 0)) (hW.comp hx2))) hi2
  let hvt1_1 := unary_add'
    (unary_add' (hT1.comp hx2)
      (unary_mul' (unary_add' (unary_mul' he2 (const 2)) (const 1)) (hW.comp hx2))) hi2
  exact poly_list2 (hp2.fst'.fst'.prod hvt1_0) (hp2.fst'.snd'.prod hvt1_1)

private lemma computableInPolyTime_mhsMainEdges_eOrigPend :
    ComputableInPolyTime mhsMainEdgesOrigPend
      encMinMaxOutdegreeInstance (encList (encPair encUnary encUnary)) := by
  unfold mhsMainEdgesOrigPend
  dsimp only
  have hN := computableInPolyTime_mhsOffT1
  have hr := encMinMaxOutdegreeInstance_r_polyTime (id' (encIn := encMinMaxOutdegreeInstance))
  have hD := computableInPolyTime_mhsDMax
  have hTP := computableInPolyTime_mhsOffPend
  refine flatMapWithInput (range.comp hN) ?_
  let hx1 := fst encMinMaxOutdegreeInstance encUnary
  let hu1 := snd encMinMaxOutdegreeInstance encUnary
  let hdw := computableInPolyTime_mhsDw
  let hr1 := hr.comp hx1
  refine ite' (unary_lt' (unary_mul' (const 2) (unary_add' hr1 (const 1))) hdw) ?_ (const [])
  refine mapWithInput (range.comp (unary_sub' hdw hr1)) ?_
  let hq := fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hx2 := hx1.comp hq
  let hu2 := hu1.comp hq
  let hj2 := snd (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hv := unary_add' (unary_add' (hTP.comp hx2) (unary_mul' hu2 (hD.comp hx2))) hj2
  exact hu2.prod hv

private lemma computableInPolyTime_mhsMainEdges_eT1T2 :
    ComputableInPolyTime mhsMainEdgesT1T2
      encMinMaxOutdegreeInstance (encList (encPair encUnary encUnary)) := by
  unfold mhsMainEdgesT1T2
  simp_rw [mhsVT1_code_eq, mhsVT2_code_eq]
  have hes := computableInPolyTime_mhsEdges
  have hW := computableInPolyTime_mhsWMax
  have hT1 := computableInPolyTime_mhsOffT1
  have hT2 := computableInPolyTime_mhsOffT2
  let encQ := encPair (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  refine flatMapWithInput (range.comp ((length_list _).comp hes)) ?_
  let hx1 := fst encMinMaxOutdegreeInstance encUnary
  let he1 := snd encMinMaxOutdegreeInstance encUnary
  let hw1 := (listGetDWithInput (hes.comp hx1) he1 ((0, 0), 0)).snd'
  let hq := fst (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let hx2 := hx1.comp hq
  let he2 := he1.comp hq
  let hi2 := snd (encPair encMinMaxOutdegreeInstance encUnary) encUnary
  let mkT1 (s : ℕ) : ComputableInPolyTime
      (fun p : (MinMaxOutdegreeInstance × ℕ) × ℕ =>
        mhsOffT1 p.1.1 + (p.1.2 * 2 + s) * mhsWMax p.1.1 + p.2)
      encQ encUnary :=
    unary_add'
      (unary_add' (hT1.comp hx2)
        (unary_mul' (unary_add' (unary_mul' he2 (const 2)) (const s)) (hW.comp hx2)))
      hi2
  let mkT1s (s : ℕ) : ComputableInPolyTime
      (fun p : (MinMaxOutdegreeInstance × ℕ) × ℕ =>
        mhsOffT1 p.1.1 + (p.1.2 * 2 + s) * mhsWMax p.1.1 + (p.2 + 1))
      encQ encUnary :=
    unary_add'
      (unary_add' (hT1.comp hx2)
        (unary_mul' (unary_add' (unary_mul' he2 (const 2)) (const s)) (hW.comp hx2)))
      (unary_add' hi2 (const 1))
  let mkT2 (kd : ℕ) : ComputableInPolyTime
      (fun p : (MinMaxOutdegreeInstance × ℕ) × ℕ =>
        mhsOffT2 p.1.1 + (p.1.2 * 3 + kd) * mhsWMax p.1.1 + p.2)
      encQ encUnary :=
    unary_add'
      (unary_add' (hT2.comp hx2)
        (unary_mul' (unary_add' (unary_mul' he2 (const 3)) (const kd)) (hW.comp hx2)))
      hi2
  let f0 (q : MinMaxOutdegreeInstance × ℕ) (i : ℕ) : List (ℕ × ℕ) :=
    [(mhsOffT1 q.1 + (q.2 * 2 + 0) * mhsWMax q.1 + i,
      mhsOffT2 q.1 + (q.2 * 3 + 0) * mhsWMax q.1 + i),
     (mhsOffT1 q.1 + (q.2 * 2 + 1) * mhsWMax q.1 + i,
      mhsOffT2 q.1 + (q.2 * 3 + 0) * mhsWMax q.1 + i)]
  let f1 (q : MinMaxOutdegreeInstance × ℕ) (i : ℕ) : List (ℕ × ℕ) :=
    [(mhsOffT1 q.1 + (q.2 * 2 + 0) * mhsWMax q.1 + i,
      mhsOffT2 q.1 + (q.2 * 3 + 1) * mhsWMax q.1 + i),
     (mhsOffT1 q.1 + (q.2 * 2 + 1) * mhsWMax q.1 + (i + 1),
      mhsOffT2 q.1 + (q.2 * 3 + 1) * mhsWMax q.1 + i)]
  let f2 (q : MinMaxOutdegreeInstance × ℕ) (i : ℕ) : List (ℕ × ℕ) :=
    [(mhsOffT1 q.1 + (q.2 * 2 + 0) * mhsWMax q.1 + (i + 1),
      mhsOffT2 q.1 + (q.2 * 3 + 2) * mhsWMax q.1 + i),
     (mhsOffT1 q.1 + (q.2 * 2 + 1) * mhsWMax q.1 + i,
      mhsOffT2 q.1 + (q.2 * 3 + 2) * mhsWMax q.1 + i)]
  have hp0 := flatMapWithInput (f := f0) (range.comp hw1)
    (poly_list2 ((mkT1 0).prod (mkT2 0)) ((mkT1 1).prod (mkT2 0)))
  have hp1 := flatMapWithInput (f := f1) (range.comp (unary_sub' hw1 (const 1)))
    (poly_list2 ((mkT1 0).prod (mkT2 1)) ((mkT1s 1).prod (mkT2 1)))
  have hp2 := flatMapWithInput (f := f2) (range.comp (unary_sub' hw1 (const 1)))
    (poly_list2 ((mkT1s 0).prod (mkT2 2)) ((mkT1 1).prod (mkT2 2)))
  exact poly_append (poly_append hp0 hp1) hp2

private lemma computableInPolyTime_mhsMainEdges_eTris :
    ComputableInPolyTime mhsMainEdgesTris
      encMinMaxOutdegreeInstance (encList (encPair encUnary encUnary)) := by
  unfold mhsMainEdgesTris
  have hTT := computableInPolyTime_mhsOffTri
  have hTC := computableInPolyTime_mhsTriCap
  have hcore := computableInPolyTime_mhsCoreWithTris
  let encP := encPair encUnary encUnary
  refine flatMapWithInput hcore ?_
  let hx1 := fst encMinMaxOutdegreeInstance encP
  let hzc1 := snd encMinMaxOutdegreeInstance encP
  refine flatMapWithInput (range.comp hzc1.snd') ?_
  let hq := fst (encPair encMinMaxOutdegreeInstance encP) encUnary
  let hx2 := hx1.comp hq
  let hz2 := hzc1.fst'.comp hq
  let ht2 := snd (encPair encMinMaxOutdegreeInstance encP) encUnary
  let hbase := unary_add' (hTT.comp hx2)
    (unary_mul' (const 3) (unary_add' (unary_mul' hz2 (hTC.comp hx2)) ht2))
  let ha := hbase
  let hb := unary_add' hbase (const 1)
  let hc := unary_add' hbase (const 2)
  exact poly_list4 (hz2.prod ha) (ha.prod hb) (ha.prod hc) (hb.prod hc)

private lemma computableInPolyTime_mhsMainEdges :
    ComputableInPolyTime mhsMainEdges encMinMaxOutdegreeInstance
      (encList (encPair encUnary encUnary)) := by
  have heq : mhsMainEdges = fun x =>
      mhsMainEdgesOrigT1 x ++ mhsMainEdgesOrigPend x ++
        mhsMainEdgesT1T2 x ++ mhsMainEdgesTris x :=
    funext mhsMainEdges_split
  rw [heq]
  exact poly_append (poly_append (poly_append
    computableInPolyTime_mhsMainEdges_eOrigT1
    computableInPolyTime_mhsMainEdges_eOrigPend)
    computableInPolyTime_mhsMainEdges_eT1T2)
    computableInPolyTime_mhsMainEdges_eTris

private lemma mhsMainTarget_eq (x : MinMaxOutdegreeInstance) :
    mhsMainTarget x =
      x.graph.distinctVertices.length +
      ((mhsEdges x).flatMap fun p => List.range p.2).length +
      ((mhsEdges x).flatMap fun p => List.range (3 * p.2 - 2)).length +
      ((List.range x.graph.distinctVertices.length).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then List.range (dw - x.r) else []).length := by
  rw [mhsMainTarget_def]
  dsimp only
  have hw : (mhsEdges x).foldl (fun acc p => acc + p.2) 0 =
      ((mhsEdges x).flatMap fun p => List.range p.2).length := by
    rw [foldl_sum_eq_sum_pairs, Nat.zero_add, List.length_flatMap]
    congr 1; simp [List.length_range]
  have ht2 : (mhsEdges x).foldl (fun acc p => acc + (3 * p.2 - 2)) 0 =
      ((mhsEdges x).flatMap fun p => List.range (3 * p.2 - 2)).length := by
    rw [foldl_sum_eq_sum_pairs, Nat.zero_add, List.length_flatMap]
    congr 1; simp [List.length_range]
  have hpend : (List.range x.graph.distinctVertices.length).foldl (fun acc u =>
      let dw := mhsDw x u
      acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) 0 =
      ((List.range x.graph.distinctVertices.length).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then List.range (dw - x.r) else []).length := by
    rw [foldl_add_eq_sum, Nat.zero_add, List.length_flatMap]
    congr 1; congr 1; funext u
    dsimp only
    split_ifs <;> simp
  rw [hw, ht2, hpend]

private lemma computableInPolyTime_mhsMainTarget :
    ComputableInPolyTime mhsMainTarget encMinMaxOutdegreeInstance encUnary := by
  have heq : mhsMainTarget = fun x =>
      x.graph.distinctVertices.length +
      ((mhsEdges x).flatMap fun p => List.range p.2).length +
      ((mhsEdges x).flatMap fun p => List.range (3 * p.2 - 2)).length +
      ((List.range x.graph.distinctVertices.length).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then List.range (dw - x.r) else []).length :=
    funext mhsMainTarget_eq
  rw [heq]
  have hN := computableInPolyTime_mhsOffT1
  have hes := computableInPolyTime_mhsEdges
  have hr := encMinMaxOutdegreeInstance_r_polyTime (id' (encIn := encMinMaxOutdegreeInstance))
  let hW2 : ComputableInPolyTime (fun q : MinMaxOutdegreeInstance × ((ℕ × ℕ) × ℕ) => q.2.2)
      (encPair encMinMaxOutdegreeInstance (encPair (encPair encUnary encUnary) encUnary))
      encUnary :=
    (snd encMinMaxOutdegreeInstance (encPair (encPair encUnary encUnary) encUnary)).snd'
  have hw := (length_list encUnary).comp
    (flatMapWithInput (f := fun (_ : MinMaxOutdegreeInstance) (p : (ℕ × ℕ) × ℕ) =>
      List.range p.2) hes (range.comp hW2))
  have ht2 := (length_list encUnary).comp
    (flatMapWithInput (f := fun (_ : MinMaxOutdegreeInstance) (p : (ℕ × ℕ) × ℕ) =>
      List.range (3 * p.2 - 2)) hes
      (range.comp (unary_sub' (unary_mul' (const 3) hW2) (const 2))))
  have hpend : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      ((List.range x.graph.distinctVertices.length).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then List.range (dw - x.r) else []).length)
      encMinMaxOutdegreeInstance encUnary := by
    refine (length_list encUnary).comp (flatMapWithInput (range.comp hN) ?_)
    let hx1 := fst encMinMaxOutdegreeInstance encUnary
    let hdw := computableInPolyTime_mhsDw
    let hr1 := hr.comp hx1
    exact ite' (unary_lt' (unary_mul' (const 2) (unary_add' hr1 (const 1))) hdw)
      (range.comp (unary_sub' hdw hr1)) (const [])
  exact unary_add' (unary_add' (unary_add' hN hw) ht2) hpend

private lemma computableInPolyTime_mmoToMHSMain :
    ComputableInPolyTime mmoToMHSMain encMinMaxOutdegreeInstance
      encMajorityHarmlessSetInstance := by
  have hcore := computableInPolyTime_mhsCoreWithTris
  have hTT := computableInPolyTime_mhsOffTri
  have hTC := computableInPolyTime_mhsTriCap
  have hcoreVerts : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (mhsCoreWithTris x).map (·.1)) encMinMaxOutdegreeInstance (encList encUnary) :=
    mapWithInput hcore (snd encMinMaxOutdegreeInstance (encPair encUnary encUnary)).fst'
  have htriVerts : ComputableInPolyTime (fun x : MinMaxOutdegreeInstance =>
      (mhsCoreWithTris x).flatMap fun zc =>
        (List.range zc.2).flatMap fun tIdx =>
          [mhsVTriA x zc.1 tIdx, mhsVTriB x zc.1 tIdx, mhsVTriC x zc.1 tIdx])
      encMinMaxOutdegreeInstance (encList encUnary) := by
    refine flatMapWithInput hcore ?_
    let hx1 := fst encMinMaxOutdegreeInstance (encPair encUnary encUnary)
    let hzc1 := snd encMinMaxOutdegreeInstance (encPair encUnary encUnary)
    refine flatMapWithInput (range.comp hzc1.snd') ?_
    let hq := fst (encPair encMinMaxOutdegreeInstance (encPair encUnary encUnary)) encUnary
    let hx2 := hx1.comp hq
    let hz2 := hzc1.fst'.comp hq
    let ht2 := snd (encPair encMinMaxOutdegreeInstance (encPair encUnary encUnary)) encUnary
    let hbase := unary_add' (hTT.comp hx2)
      (unary_mul' (const 3) (unary_add' (unary_mul' hz2 (hTC.comp hx2)) ht2))
    exact poly_list3 hbase (unary_add' hbase (const 1)) (unary_add' hbase (const 2))
  have hverts := list_unary_to_nat_polyTime.comp
    ((listAppend encUnary).comp (hcoreVerts.prod htriVerts))
  have hedges := list_pair_unary_to_nat_polyTime.comp computableInPolyTime_mhsMainEdges
  rw [mmoToMHSMain_fun]
  exact encMajorityHarmlessSetInstance_mk_polyTime (encGraph_mk_polyTime hverts hedges)
    (unary_to_binary.comp computableInPolyTime_mhsMainTarget)

/-- Polynomial-time computability of the reduction `mmoToMHS`. -/
theorem computableInPolyTime_mmoToMHS :
    ComputableInPolyTime mmoToMHS encMinMaxOutdegreeInstance encMajorityHarmlessSetInstance := by
  rw [mmoToMHS_fun]
  exact ite' computableInPolyTime_validMMOBool computableInPolyTime_mmoToMHSMain
    (const mhsNoInstance)

/-- **Theorem 3** (`main.tex:702`): **Majority Harmless Set** is `W[1]`-hard parameterized by the
treewidth of the input graph. -/
theorem MajorityHarmlessSet_wHard :
    WHard 1 encMajorityHarmlessSetInstance (fun x => x.toSimpleGraph.treewidth)
      MajorityHarmlessSet := by
  refine MinMaxOutdegree_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime computableInPolyTime_mmoToMHS
    (h := fun k => k + 8) mmoToMHS_treewidth_le mmoToMHS_mem_iff

end PolyTimeAndHardness

end Papers.arxiv_2111_06267
