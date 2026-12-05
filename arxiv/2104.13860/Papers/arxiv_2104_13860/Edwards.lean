module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
public import Papers.arxiv_2104_13860.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Edwards' polynomial-time 2-list coloring algorithm and raw-instance primitives

This module formalizes Theorem `thm:edwards` (`main.tex:426-429`, Edwards 1986) by direct
polynomial-time reduction to `Cslib.Complexity.TwoSAT.solve`, together with the executable
polynomial-time primitives on `FinListGraph.RawInstance` (diameter checking, exhaustive R1
propagation, fixed-target 2-list solving, and non-edge contraction) used by Sections 3, 4, and
5.1.

## Main definitions

* `Papers.arxiv_2104_13860.RawValid`, `rawToFinListGraph`: invariant and decoding between
  flattened `FinListGraph.RawInstance` states and `FinListGraph q`.
* `Papers.arxiv_2104_13860.rawCheckDiamLe`, `rawCheckDiamEq`: polynomial-time checks for
  `ediam ≤ d` and `ediam = d` (`d ∈ {0, 1, 2, 3}`).
* `Papers.arxiv_2104_13860.rawReduceR1`: exhaustive polynomial-time R1 propagation.

## Main results

* `Papers.arxiv_2104_13860.thm_edwards`: `TwoListColoring ∈ P encListNatColoringInstance`
  (`thm:edwards`, `main.tex:426-429`).
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Part 1: Theorem `thm:edwards` (arbitrary-color 2-list coloring in `P`) -/

section EdwardsTheorem

private abbrev ListNatRaw : Type := Graph × List (ℕ × List ℕ)

private abbrev encListNatRaw : ListNatRaw ↪ List Bool :=
  encPair encGraph (encList (encPair encNat (encList encNat)))

private def listOfRaw (lists : List (ℕ × List ℕ)) (v : ℕ) : List ℕ :=
  (lists.find? (fun p => p.1 == v)).elim [] Prod.snd

private def firstNat (l : List ℕ) : ℕ := l.headD 0

private def restNat (l : List ℕ) : List ℕ := l.filter (fun c => c != firstNat l)

private def secondNat (l : List ℕ) : ℕ := (restNat l).headD 0

private def hasAtMostTwoDistinct (l : List ℕ) : Bool :=
  l.isEmpty || (restNat l).isEmpty || l.all (fun c => c == firstNat l || c == secondNat l)

private def edwardsColorOf (l : List ℕ) (b : Bool) : ℕ :=
  if b then secondNat l else firstNat l

private def edwardsVertexClauses (lists : List (ℕ × List ℕ)) (v : ℕ) : CNF ℕ :=
  let l := listOfRaw lists v
  if l.isEmpty then [[]]
  else if (restNat l).isEmpty then [[(v, false)]]
  else []

private def edwardsEdgeClauses (I : ListNatRaw) (e : ℕ × ℕ) : CNF ℕ :=
  let u := e.1
  let v := e.2
  if (u != v) && I.1.vertices.contains u && I.1.vertices.contains v then
    let lu := listOfRaw I.2 u
    let lv := listOfRaw I.2 v
    ([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool)).flatMap
      fun p =>
        if edwardsColorOf lu p.1 == edwardsColorOf lv p.2 then
          [[(u, !p.1), (v, !p.2)]]
        else []
  else []

private def edwardsCNF (I : ListNatRaw) : CNF ℕ :=
  I.1.vertices.flatMap (edwardsVertexClauses I.2) ++ I.1.edges.flatMap (edwardsEdgeClauses I)

private def edwardsDecideRaw (I : ListNatRaw) : Bool :=
  I.1.vertices.all (fun v => hasAtMostTwoDistinct (listOfRaw I.2 v)) &&
    TwoSAT.solve (edwardsCNF I)

private theorem hasAtMostTwoDistinct_iff (l : List ℕ) :
    hasAtMostTwoDistinct l = true ↔ l.toFinset.card ≤ 2 := by
  unfold hasAtMostTwoDistinct
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    have hfirst : firstNat (a :: t) = a := rfl
    rw [hfirst]
    by_cases hrest : restNat (a :: t) = []
    · simp only [hrest, true_or, true_iff]
      have hsub : (a :: t).toFinset ⊆ {a} := by
        intro c hc
        rw [Finset.mem_singleton]
        by_contra hne
        have hmem : c ∈ restNat (a :: t) := by
          simp only [restNat, firstNat, List.headD_cons, List.mem_filter, bne_iff_ne]
          exact ⟨List.mem_toFinset.mp hc, hne⟩
        rw [hrest] at hmem
        exact List.not_mem_nil hmem
      exact (Finset.card_le_card hsub).trans (by simp)
    · simp only [hrest, false_or]
      obtain ⟨b, t', hr⟩ := List.exists_cons_of_ne_nil hrest
      have hsec : secondNat (a :: t) = b := by simp [secondNat, hr]
      rw [hsec]
      have hb_mem : b ∈ restNat (a :: t) := by rw [hr]; exact List.mem_cons_self
      simp only [restNat, firstNat, List.headD_cons, List.mem_filter, bne_iff_ne] at hb_mem
      obtain ⟨hb_in, hba⟩ := hb_mem
      constructor
      · intro hall
        have hsub : (a :: t).toFinset ⊆ {a, b} := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hall c (List.mem_toFinset.mp hc)
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · intro hcard c hc
        by_contra hneither
        push Not at hneither
        have hsub : ({a, b, c} : Finset ℕ) ⊆ (a :: t).toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset]
          rcases hx with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact hb_in
          · exact hc
        have h3 : ({a, b, c} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hneither.2.symm]
          · simp [hba.symm, hneither.1.symm]
        have := Finset.card_le_card hsub
        omega

private theorem edwardsCNF_width_le_two (I : ListNatRaw) :
    ∀ c ∈ edwardsCNF I, c.length ≤ 2 := by
  intro c hc
  simp only [edwardsCNF, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨v, _, hc⟩ | ⟨e, _, hc⟩
  · unfold edwardsVertexClauses at hc
    dsimp only at hc
    split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · simp at hc
  · unfold edwardsEdgeClauses at hc
    dsimp only at hc
    split_ifs at hc
    · simp only [List.mem_flatMap] at hc
      obtain ⟨p, _, hc⟩ := hc
      split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc; simp
      · simp at hc
    · simp at hc

private theorem edwardsDecideRaw_eq_true_iff (I : ListNatColoringInstance) :
    edwardsDecideRaw (I.graph, I.lists) = true ↔ I ∈ TwoListColoring := by
  rw [mem_twoListColoring, hasListColoring_iff]
  unfold edwardsDecideRaw
  rw [Bool.and_eq_true, List.all_eq_true, TwoSAT.solve_eq_true_iff]
  have hlistEq : ∀ v, listOfRaw I.lists v = I.listOf v := fun v =>
    (ListNatColoringInstance.listOf_eq I v).symm
  have hcardIff :
      (∀ v ∈ I.graph.vertices, hasAtMostTwoDistinct (listOfRaw I.lists v) = true) ↔
        ∀ v ∈ I.graph.vertices, (I.listOf v).toFinset.card ≤ 2 := by
    refine forall₂_congr fun v _ => ?_
    rw [hlistEq, hasAtMostTwoDistinct_iff]
  rw [hcardIff]
  refine and_congr_right fun hcard => ?_
  rw [and_iff_right (edwardsCNF_width_le_two (I.graph, I.lists))]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have hnonempty : ∀ v ∈ I.graph.vertices, (I.listOf v).isEmpty = false := by
      intro v hv
      by_contra hempty
      have he : (listOfRaw I.lists v).isEmpty = true := by
        rw [hlistEq]; cases h : (I.listOf v).isEmpty <;> simp_all
      have hmem : [] ∈ edwardsCNF (I.graph, I.lists) := by
        simp only [edwardsCNF, List.mem_append, List.mem_flatMap]
        left
        refine ⟨v, hv, ?_⟩
        simp [edwardsVertexClauses, he]
      have := hσ [] hmem
      simp at this
    have hcol_mem : ∀ v ∈ I.graph.vertices, edwardsColorOf (I.listOf v) (σ v) ∈ I.listOf v := by
      intro v hv
      have hne := hnonempty v hv
      cases hlv : I.listOf v with
      | nil => simp [hlv] at hne
      | cons a t =>
        cases hσv : σ v with
        | false =>
          simp only [edwardsColorOf, Bool.false_eq_true, ite_false, firstNat, List.headD_cons]
          exact List.mem_cons_self
        | true =>
          by_cases hr : (restNat (a :: t)).isEmpty = true
          · exfalso
            have hmem : [(v, false)] ∈ edwardsCNF (I.graph, I.lists) := by
              simp only [edwardsCNF, List.mem_append, List.mem_flatMap]
              left
              refine ⟨v, hv, ?_⟩
              simp [edwardsVertexClauses, hlistEq, hlv, hr]
            have hcl := hσ [(v, false)] hmem
            simp [hσv] at hcl
          · have hne_r : restNat (a :: t) ≠ [] := by
              intro h; exact hr (by simp [h])
            obtain ⟨b, t', hrt⟩ := List.exists_cons_of_ne_nil hne_r
            simp only [edwardsColorOf, ite_true, secondNat, hrt, List.headD_cons]
            have hb : b ∈ restNat (a :: t) := by rw [hrt]; exact List.mem_cons_self
            exact (List.mem_filter.mp hb).1
    refine ⟨⟨fun v => edwardsColorOf (I.listOf v.1) (σ v.1), ?_⟩, ?_⟩
    · intro u v hadj
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
      obtain ⟨hne, hedge | hedge⟩ := hadj
      · intro heq
        have hmem : [(u.1, !(σ u.1)), (v.1, !(σ v.1))] ∈ edwardsCNF (I.graph, I.lists) := by
          simp only [edwardsCNF, List.mem_append, List.mem_flatMap]
          right
          refine ⟨(u.1, v.1), hedge, ?_⟩
          have hguard : ((u.1 != v.1) && I.graph.vertices.contains u.1 &&
              I.graph.vertices.contains v.1) = true := by
            simp [hne, u.2, v.2]
          simp only [edwardsEdgeClauses, hguard, ite_true, List.mem_flatMap]
          refine ⟨(σ u.1, σ v.1), by cases σ u.1 <;> cases σ v.1 <;> decide, ?_⟩
          simp [hlistEq, heq]
        have hcl := hσ _ hmem
        simp at hcl
      · intro heq
        have hmem : [(v.1, !(σ v.1)), (u.1, !(σ u.1))] ∈ edwardsCNF (I.graph, I.lists) := by
          simp only [edwardsCNF, List.mem_append, List.mem_flatMap]
          right
          refine ⟨(v.1, u.1), hedge, ?_⟩
          have hguard : ((v.1 != u.1) && I.graph.vertices.contains v.1 &&
              I.graph.vertices.contains u.1) = true := by
            simp [hne.symm, u.2, v.2]
          simp only [edwardsEdgeClauses, hguard, ite_true, List.mem_flatMap]
          refine ⟨(σ v.1, σ u.1), by cases σ v.1 <;> cases σ u.1 <;> decide, ?_⟩
          simp [hlistEq, heq]
        have hcl := hσ _ hmem
        simp at hcl
    · intro v
      exact List.mem_toFinset.mpr (hcol_mem v.1 v.2)
  · rintro ⟨φ, hφ⟩
    let σ : ℕ → Bool := fun v =>
      if hv : v ∈ I.graph.vertices then decide (φ ⟨v, hv⟩ ≠ firstNat (I.listOf v)) else false
    have hval : ∀ v (hv : v ∈ I.graph.vertices),
        edwardsColorOf (I.listOf v) (σ v) = φ ⟨v, hv⟩ := by
      intro v hv
      have hmem : φ ⟨v, hv⟩ ∈ I.listOf v := List.mem_toFinset.mp (hφ ⟨v, hv⟩)
      have hle2 := (hasAtMostTwoDistinct_iff (I.listOf v)).mpr (hcard v hv)
      by_cases h1 : φ ⟨v, hv⟩ = firstNat (I.listOf v)
      · simp [σ, hv, h1, edwardsColorOf]
      · simp only [σ, hv, dite_true, h1, ne_eq, not_false_eq_true, decide_true, edwardsColorOf,
          ite_true]
        unfold hasAtMostTwoDistinct at hle2
        cases hlv : I.listOf v with
        | nil => simp [hlv] at hmem
        | cons a t =>
          rw [hlv] at h1 hmem hle2
          have hrest_ne : restNat (a :: t) ≠ [] := by
            intro hr
            have hmem' : φ ⟨v, hv⟩ ∈ restNat (a :: t) := by
              simp only [restNat, List.mem_filter, bne_iff_ne]
              exact ⟨hmem, h1⟩
            rw [hr] at hmem'
            exact List.not_mem_nil hmem'
          simp only [List.isEmpty_cons, Bool.false_or, List.isEmpty_eq_false_iff.mpr hrest_ne,
            List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hle2
          rcases hle2 (φ ⟨v, hv⟩) hmem with hfirst | hsec
          · exact absurd hfirst h1
          · exact hsec.symm
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    simp only [edwardsCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨v, hv, hc⟩ | ⟨⟨u, v⟩, hedge, hc⟩
    · unfold edwardsVertexClauses at hc
      rw [hlistEq v] at hc
      have hmem : φ ⟨v, hv⟩ ∈ I.listOf v := List.mem_toFinset.mp (hφ ⟨v, hv⟩)
      have hne : (I.listOf v).isEmpty = false := by
        cases hlv : I.listOf v with
        | nil => simp [hlv] at hmem
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ite_false] at hc
      split_ifs at hc with hrest
      · simp only [List.mem_singleton] at hc
        subst hc
        have hEq : φ ⟨v, hv⟩ = firstNat (I.listOf v) := by
          by_contra hne1
          have hmr : φ ⟨v, hv⟩ ∈ restNat (I.listOf v) := by
            simp only [restNat, List.mem_filter, bne_iff_ne]
            exact ⟨hmem, hne1⟩
          rw [List.isEmpty_iff.mp hrest] at hmr
          exact List.not_mem_nil hmr
        simp [σ, hv, hEq]
      · simp at hc
    · unfold edwardsEdgeClauses at hc
      dsimp only at hc
      split_ifs at hc with hguard
      · simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hguard
        obtain ⟨⟨huv, hu⟩, hv⟩ := hguard
        simp only [List.mem_flatMap] at hc
        obtain ⟨⟨bu, bv⟩, _, hc⟩ := hc
        split_ifs at hc with hcol
        · simp only [List.mem_singleton] at hc
          subst hc
          simp only [hlistEq, beq_iff_eq] at hcol
          rw [Clause.eval_eq_true_iff]
          by_cases hbu : σ u = !bu
          · exact ⟨(u, !bu), by simp, hbu⟩
          · refine ⟨(v, !bv), by simp, ?_⟩
            have hsu : σ u = bu := by cases h : σ u <;> cases bu <;> simp_all
            by_contra hbv
            have hsv : σ v = bv := by cases h : σ v <;> cases bv <;> simp_all
            have hadj : I.graph.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
              rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
              exact ⟨huv, Or.inl hedge⟩
            have hne_c : φ ⟨u, hu⟩ ≠ φ ⟨v, hv⟩ := φ.valid hadj
            rw [← hval u hu, ← hval v hv, hsu, hsv] at hne_c
            exact hne_c hcol
        · simp at hc
      · simp at hc

private theorem computableInPolyTime_listOfRaw :
    ComputableInPolyTime (fun p : List (ℕ × List ℕ) × ℕ => listOfRaw p.1 p.2)
      (encPair (encList (encPair encNat (encList encNat))) encNat) (encList encNat) := by
  unfold listOfRaw
  exact ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst _ _) (by fun_prop))
    (ComputableInPolyTime.const [])
    (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_firstNat :
    ComputableInPolyTime firstNat (encList encNat) encNat := by
  unfold firstNat
  exact ComputableInPolyTime.headD 0

private theorem computableInPolyTime_restNat :
    ComputableInPolyTime restNat (encList encNat) (encList encNat) := by
  unfold restNat
  have hfn := computableInPolyTime_firstNat
  fun_prop

private theorem computableInPolyTime_secondNat :
    ComputableInPolyTime secondNat (encList encNat) encNat :=
  computableInPolyTime_firstNat.comp computableInPolyTime_restNat

private theorem computableInPolyTime_hasAtMostTwoDistinct :
    ComputableInPolyTime hasAtMostTwoDistinct (encList encNat) encBool := by
  unfold hasAtMostTwoDistinct
  have h1 := computableInPolyTime_firstNat
  have h2 := computableInPolyTime_restNat
  have h3 := computableInPolyTime_secondNat
  fun_prop

private theorem computableInPolyTime_edwardsVertexClauses :
    ComputableInPolyTime (fun p : List (ℕ × List ℕ) × ℕ => edwardsVertexClauses p.1 p.2)
      (encPair (encList (encPair encNat (encList encNat))) encNat) encCNF := by
  unfold edwardsVertexClauses
  have hlo := computableInPolyTime_listOfRaw
  have hr := computableInPolyTime_restNat
  fun_prop

private theorem computableInPolyTime_edwardsEdgeClauses :
    ComputableInPolyTime (fun p : ListNatRaw × (ℕ × ℕ) => edwardsEdgeClauses p.1 p.2)
      (encPair encListNatRaw (encPair encNat encNat)) encCNF := by
  unfold edwardsEdgeClauses edwardsColorOf
  have hlo := computableInPolyTime_listOfRaw
  have h1 := computableInPolyTime_firstNat
  have h2 := computableInPolyTime_secondNat
  fun_prop

private theorem computableInPolyTime_edwardsDecideRaw :
    ComputableInPolyTime edwardsDecideRaw encListNatRaw encBool := by
  unfold edwardsDecideRaw edwardsCNF
  have hlo := computableInPolyTime_listOfRaw
  have h2 := computableInPolyTime_hasAtMostTwoDistinct
  have hv := computableInPolyTime_edwardsVertexClauses
  have he := computableInPolyTime_edwardsEdgeClauses
  fun_prop

/-- **Theorem `thm:edwards` (`main.tex:426-429`, Edwards 1986)**: list coloring with lists of
size at most `2` (over arbitrary natural-number colors) is decidable in polynomial time. -/
theorem thm_edwards : TwoListColoring ∈ P encListNatColoringInstance :=
  ⟨fun I => edwardsDecideRaw (I.graph, I.lists),
    computableInPolyTime_of_encIn_eq computableInPolyTime_edwardsDecideRaw
      (fun I : ListNatColoringInstance => (I.graph, I.lists))
      (fun I => (encListNatColoringInstance_apply I).symm),
    fun I => (edwardsDecideRaw_eq_true_iff I).symm⟩

end EdwardsTheorem

/-! ### Part 2: `FinListGraph.RawInstance` polynomial-time primitives -/

section RawPrimitives

open FinListGraph

/-- Flat bit-vector lookup helper for `flatMap (List.range n) (map (List.range m) f)`. -/
theorem flatMap_range_map_range_length (n m : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range n).flatMap (fun u => (List.range m).map (fun v => f u v))).length = n * m := by
  rw [List.length_flatMap]
  have hmap : ((List.range n).map (fun u => ((List.range m).map (f u)).length)) =
      List.replicate n m := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Flat bit-vector indexing for `flatMap (List.range n) (map (List.range m) f)`. -/
theorem flatMap_range_map_range_getD (n m : ℕ) (f : ℕ → ℕ → Bool) {u v : ℕ}
    (hu : u < n) (hv : v < m) :
    ((List.range n).flatMap (fun i => (List.range m).map (fun j => f i j))).getD
      (u * m + v) false = f u v := by
  rw [List.getD_eq_getElem?_getD]
  have hsplit : List.range n = List.range u ++ (u :: (List.range n).drop (u + 1)) := by
    have h1 := List.take_append_drop u (List.range n)
    have h2 : (List.range n).take u = List.range u := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hu.le]
      · intro i hi _; simp
    have h3 : (List.range n).drop u = u :: (List.range n).drop (u + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hu])]; simp
    rw [h2, h3] at h1
    exact h1.symm
  have hlen : ((List.range u).flatMap (fun i => (List.range m).map (f i))).length = u * m :=
    flatMap_range_map_range_length u m f
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _)]
  rw [hlen, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hv])]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [hv])]
  simp

/-- Adjacency lookup in a `RawInstance`. -/
@[expose] def rawAdj (r : RawInstance) (u v : ℕ) : Bool :=
  r.2.1.getD (u * r.1 + v) false

/-- Bit-vector lookup formula for `rawAdj`. -/
theorem rawAdj_eq_getD (r : RawInstance) (u v : ℕ) :
    rawAdj r u v = r.2.1.getD (u * r.1 + v) false := rfl

/-- List-membership lookup in a `RawInstance` with `q` colors. -/
@[expose] def rawHasColor (q : ℕ) (r : RawInstance) (u c : ℕ) : Bool :=
  r.2.2.getD (u * q + c) false

/-- Bit-vector lookup formula for `rawHasColor`. -/
theorem rawHasColor_eq_getD (q : ℕ) (r : RawInstance) (u c : ℕ) :
    rawHasColor q r u c = r.2.2.getD (u * q + c) false := rfl

/-- List size `|L(u)|` in a `RawInstance` with `q` colors. -/
@[expose] def rawListSize (q : ℕ) (r : RawInstance) (u : ℕ) : ℕ :=
  (List.range q).countP (fun c => rawHasColor q r u c)

/-- Counting characterization of `rawListSize`. -/
theorem rawListSize_eq_countP (q : ℕ) (r : RawInstance) (u : ℕ) :
    rawListSize q r u = (List.range q).countP (fun c => rawHasColor q r u c) := rfl

/-- Test whether any vertex in a `RawInstance` has an empty color list. -/
@[expose] def rawHasEmptyList (q : ℕ) (r : RawInstance) : Bool :=
  (List.range r.1).any (fun u => rawListSize q r u == 0)

/-- Boolean scan characterization of `rawHasEmptyList`. -/
theorem rawHasEmptyList_eq_any (q : ℕ) (r : RawInstance) :
    rawHasEmptyList q r = (List.range r.1).any (fun u => rawListSize q r u == 0) := rfl

/-- `rawHasEmptyList` is `false` on empty-vertex raw instances. -/
theorem rawHasEmptyList_of_fst_zero (q : ℕ) {r : RawInstance} (h : r.1 = 0) :
    rawHasEmptyList q r = false := by
  simp [rawHasEmptyList, h]

/-- Validity invariant for a flattened `RawInstance` representing a `FinListGraph q`. -/
structure RawValid (q : ℕ) (r : RawInstance) : Prop where
  /-- Adjacency bit-vector length is `n * n`. -/
  adj_len : r.2.1.length = r.1 * r.1
  /-- List bit-vector length is `n * q`. -/
  list_len : r.2.2.length = r.1 * q
  /-- Adjacency matrix is symmetric on `Fin n`. -/
  adj_symm : ∀ u v : Fin r.1, rawAdj r u.val v.val = rawAdj r v.val u.val
  /-- Adjacency matrix is irreflexive on `Fin n`. -/
  adj_irrefl : ∀ u : Fin r.1, rawAdj r u.val u.val = false

/-- Decode a valid `RawInstance` back to a `FinListGraph q`. -/
@[expose] def rawToFinListGraph {q : ℕ} (r : RawInstance) (hr : RawValid q r) : FinListGraph q where
  n := r.1
  adj u v := rawAdj r u.val v.val
  adj_symm u v := hr.adj_symm u v
  adj_irrefl u := hr.adj_irrefl u
  list u c := rawHasColor q r u.val c.val

theorem rawValid_toRaw {q : ℕ} (I : FinListGraph q) : RawValid q I.toRaw where
  adj_len := I.toRaw_adj_length
  list_len := I.toRaw_list_length
  adj_symm u v := by
    change I.toRaw.2.1.getD (u.val * I.n + v.val) false =
      I.toRaw.2.1.getD (v.val * I.n + u.val) false
    rw [FinListGraph.toRaw_adj_getD I u v, FinListGraph.toRaw_adj_getD I v u]
    exact I.adj_symm u v
  adj_irrefl u := by
    change I.toRaw.2.1.getD (u.val * I.n + u.val) false = false
    rw [FinListGraph.toRaw_adj_getD I u u]
    exact I.adj_irrefl u

theorem rawToFinListGraph_toRaw {q : ℕ} (I : FinListGraph q) :
    rawToFinListGraph I.toRaw (rawValid_toRaw I) = I := by
  cases I with
  | mk n adj symm irrefl list =>
    refine FinListGraph.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · funext u v
      exact FinListGraph.toRaw_adj_getD ⟨n, adj, symm, irrefl, list⟩ u v
    · funext u c
      exact FinListGraph.toRaw_list_getD ⟨n, adj, symm, irrefl, list⟩ u c

theorem rawListSize_eq_card {q : ℕ} (r : RawInstance) (hr : RawValid q r) (u : Fin r.1) :
    rawListSize q r u.val = ((rawToFinListGraph r hr).listFinset u).card := by
  unfold rawListSize
  have h1 : (List.range q).countP (fun c => rawHasColor q r u.val c) =
      ((List.finRange q).filter (fun c => rawHasColor q r u.val c.val)).length := by
    rw [List.countP_eq_length_filter]
    have hmap : List.range q = (List.finRange q).map Fin.val := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp
    rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [h1]
  have hnd : ((List.finRange q).filter (fun c => rawHasColor q r u.val c.val)).Nodup :=
    (List.nodup_finRange q).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext c
  simp [rawToFinListGraph]

@[fun_prop]
theorem computableInPolyTime_rawAdj :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawAdj p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encBool := by
  unfold rawAdj
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rawAdj' {α : Type} {enc : α ↪ List Bool}
    {r : α → RawInstance} {u v : α → ℕ}
    (hr : ComputableInPolyTime r enc encRaw) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => rawAdj (r a) (u a) (v a)) enc encBool :=
  computableInPolyTime_rawAdj.comp ((hr.prod hu).prod hv)

@[fun_prop]
theorem computableInPolyTime_rawHasColor (q : ℕ) :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawHasColor q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encBool := by
  unfold rawHasColor
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rawHasColor' {α : Type} {enc : α ↪ List Bool} (q : ℕ)
    {r : α → RawInstance} {u c : α → ℕ}
    (hr : ComputableInPolyTime r enc encRaw) (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => rawHasColor q (r a) (u a) (c a)) enc encBool :=
  (computableInPolyTime_rawHasColor q).comp ((hr.prod hu).prod hc)

@[fun_prop]
theorem computableInPolyTime_rawListSize (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawListSize q p.1 p.2)
      (encPair encRaw encUnary) encUnary := by
  unfold rawListSize
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rawListSize' {α : Type} {enc : α ↪ List Bool} (q : ℕ)
    {r : α → RawInstance} {u : α → ℕ}
    (hr : ComputableInPolyTime r enc encRaw) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a => rawListSize q (r a) (u a)) enc encUnary :=
  (computableInPolyTime_rawListSize q).comp (hr.prod hu)

@[fun_prop]
theorem computableInPolyTime_rawHasEmptyList (q : ℕ) :
    ComputableInPolyTime (rawHasEmptyList q) encRaw encBool := by
  unfold rawHasEmptyList
  fun_prop

/-- Executable check for distance at most `1` in a `RawInstance`. -/
@[expose] def rawDistLe1 (r : RawInstance) (u v : ℕ) : Bool :=
  (u == v) || rawAdj r u v

/-- Executable check for distance at most `2` in a `RawInstance`. -/
@[expose] def rawDistLe2 (r : RawInstance) (u v : ℕ) : Bool :=
  rawDistLe1 r u v || (List.range r.1).any (fun w => rawAdj r u w && rawAdj r w v)

/-- Executable check for distance at most `3` in a `RawInstance`. -/
@[expose] def rawDistLe3 (r : RawInstance) (u v : ℕ) : Bool :=
  rawDistLe2 r u v || (List.range r.1).any (fun w => rawAdj r u w && rawDistLe2 r w v)

/-- Polynomial-time check for `ediam ≤ d` (`d ∈ {0, 1, 2, 3}`). -/
@[expose] def rawCheckDiamLe (d : ℕ) (r : RawInstance) : Bool :=
  match d with
  | 0 => decide (r.1 ≤ 1)
  | 1 => (List.range r.1).all (fun u => (List.range r.1).all (fun v => rawDistLe1 r u v))
  | 2 => (List.range r.1).all (fun u => (List.range r.1).all (fun v => rawDistLe2 r u v))
  | 3 => (List.range r.1).all (fun u => (List.range r.1).all (fun v => rawDistLe3 r u v))
  | _ => false

/-- Polynomial-time check for `ediam = d` (`d ∈ {1, 2, 3}`). -/
@[expose] def rawCheckDiamEq (d : ℕ) (r : RawInstance) : Bool :=
  rawCheckDiamLe d r && !rawCheckDiamLe (d - 1) r

@[fun_prop]
theorem computableInPolyTime_rawDistLe1 :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawDistLe1 p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encBool := by
  unfold rawDistLe1; fun_prop

@[fun_prop]
theorem computableInPolyTime_rawDistLe1' {α : Type} {enc : α ↪ List Bool}
    {r : α → RawInstance} {u v : α → ℕ}
    (hr : ComputableInPolyTime r enc encRaw) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => rawDistLe1 (r a) (u a) (v a)) enc encBool :=
  computableInPolyTime_rawDistLe1.comp ((hr.prod hu).prod hv)

@[fun_prop]
theorem computableInPolyTime_rawDistLe2 :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawDistLe2 p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encBool := by
  unfold rawDistLe2
  have hany : ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × ℕ =>
        (List.range p.1.1.1).any (fun w => rawAdj p.1.1 p.1.2 w && rawAdj p.1.1 w p.2))
      (encPair (encPair encRaw encUnary) encUnary) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rawDistLe2' {α : Type} {enc : α ↪ List Bool}
    {r : α → RawInstance} {u v : α → ℕ}
    (hr : ComputableInPolyTime r enc encRaw) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => rawDistLe2 (r a) (u a) (v a)) enc encBool :=
  computableInPolyTime_rawDistLe2.comp ((hr.prod hu).prod hv)

@[fun_prop]
theorem computableInPolyTime_rawDistLe3 :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawDistLe3 p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encBool := by
  unfold rawDistLe3
  have hany : ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × ℕ =>
        (List.range p.1.1.1).any (fun w => rawAdj p.1.1 p.1.2 w && rawDistLe2 p.1.1 w p.2))
      (encPair (encPair encRaw encUnary) encUnary) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rawDistLe3' {α : Type} {enc : α ↪ List Bool}
    {r : α → RawInstance} {u v : α → ℕ}
    (hr : ComputableInPolyTime r enc encRaw) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => rawDistLe3 (r a) (u a) (v a)) enc encBool :=
  computableInPolyTime_rawDistLe3.comp ((hr.prod hu).prod hv)

@[fun_prop]
theorem computableInPolyTime_rawCheckDiamLe (d : ℕ) :
    ComputableInPolyTime (rawCheckDiamLe d) encRaw encBool := by
  rcases d with _ | _ | _ | _ | d
  · change ComputableInPolyTime (fun r : RawInstance => decide (r.1 ≤ 1)) encRaw encBool
    fun_prop
  · change ComputableInPolyTime (fun r : RawInstance =>
      (List.range r.1).all (fun u => (List.range r.1).all (fun v => rawDistLe1 r u v)))
      encRaw encBool
    fun_prop
  · change ComputableInPolyTime (fun r : RawInstance =>
      (List.range r.1).all (fun u => (List.range r.1).all (fun v => rawDistLe2 r u v)))
      encRaw encBool
    fun_prop
  · change ComputableInPolyTime (fun r : RawInstance =>
      (List.range r.1).all (fun u => (List.range r.1).all (fun v => rawDistLe3 r u v)))
      encRaw encBool
    fun_prop
  · change ComputableInPolyTime (fun _ : RawInstance => false) encRaw encBool
    fun_prop

@[fun_prop]
theorem computableInPolyTime_rawCheckDiamEq (d : ℕ) :
    ComputableInPolyTime (rawCheckDiamEq d) encRaw encBool := by
  unfold rawCheckDiamEq; fun_prop

private theorem edist_le_one_iff_raw {q : ℕ} (I : FinListGraph q) (u v : Fin I.n) :
    I.toSimpleGraph.edist u v ≤ 1 ↔ rawDistLe1 I.toRaw u.val v.val = true := by
  simp only [rawDistLe1, rawAdj, toRaw_fst, toRaw_adj_getD, Bool.or_eq_true, beq_iff_eq,
    Fin.val_inj]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := I.toSimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (by decide) h)
    have hlen : w.length ≤ 1 := by exact_mod_cast (hw ▸ h : (w.length : ℕ∞) ≤ 1)
    cases w with
    | nil => exact Or.inl rfl
    | cons hadj rest =>
      cases rest with
      | nil => exact Or.inr hadj
      | cons _ _ => simp at hlen
  · rintro (rfl | hadj)
    · simp
    · have hadj' : I.toSimpleGraph.Adj u v := hadj
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj' .nil)).trans
        (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add,
          Nat.cast_one, le_refl])

private theorem edist_le_two_iff_raw {q : ℕ} (I : FinListGraph q) (u v : Fin I.n) :
    I.toSimpleGraph.edist u v ≤ 2 ↔ rawDistLe2 I.toRaw u.val v.val = true := by
  simp only [rawDistLe2, Bool.or_eq_true, ← edist_le_one_iff_raw, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, toRaw_fst]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := I.toSimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (by decide) h)
    have hlen : w.length ≤ 2 := by exact_mod_cast (hw ▸ h : (w.length : ℕ∞) ≤ 2)
    cases w with
    | nil => exact Or.inl (by simp)
    | @cons _ z _ h1 rest =>
      cases rest with
      | nil =>
        exact Or.inl ((SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 .nil)).trans
          (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add,
            Nat.cast_one, le_refl]))
      | cons h2 rest2 =>
        cases rest2 with
        | nil =>
          right
          refine ⟨z.val, z.isLt, ?_, ?_⟩
          · simp only [rawAdj, toRaw_fst, toRaw_adj_getD]; exact h1
          · simp only [rawAdj, toRaw_fst, toRaw_adj_getD]; exact h2
        | cons _ _ => simp at hlen
  · rintro (h1 | ⟨w, hw, h1, h2⟩)
    · exact h1.trans (by decide)
    · let w' : Fin I.n := ⟨w, hw⟩
      have ha1 : I.toSimpleGraph.Adj u w' := by
        change I.adj u w' = true
        rw [← FinListGraph.toRaw_adj_getD I u w']; exact h1
      have ha2 : I.toSimpleGraph.Adj w' v := by
        change I.adj w' v = true
        rw [← FinListGraph.toRaw_adj_getD I w' v]; exact h2
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons ha1 (.cons ha2 .nil))).trans
        (by simp [SimpleGraph.Walk.length_cons])

private theorem edist_le_three_iff_raw {q : ℕ} (I : FinListGraph q) (u v : Fin I.n) :
    I.toSimpleGraph.edist u v ≤ 3 ↔ rawDistLe3 I.toRaw u.val v.val = true := by
  simp only [rawDistLe3, Bool.or_eq_true, ← edist_le_two_iff_raw, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, toRaw_fst]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := I.toSimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (by decide) h)
    have hlen : w.length ≤ 3 := by exact_mod_cast (hw ▸ h : (w.length : ℕ∞) ≤ 3)
    cases w with
    | nil => exact Or.inl (by simp)
    | @cons _ z _ h1 rest =>
      cases rest with
      | nil =>
        exact Or.inl ((SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 .nil)).trans
          (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add,
            Nat.cast_one]; exact one_le_two))
      | cons h2 rest2 =>
        cases rest2 with
        | nil =>
          exact Or.inl ((SimpleGraph.edist_le
            (SimpleGraph.Walk.cons h1 (.cons h2 .nil))).trans
            (by simp [SimpleGraph.Walk.length_cons]))
        | cons h3 rest3 =>
          cases rest3 with
          | nil =>
            right
            refine ⟨z.val, z.isLt, ?_, ?_⟩
            · simp only [rawAdj, toRaw_fst, toRaw_adj_getD]; exact h1
            · rw [← edist_le_two_iff_raw]
              exact (SimpleGraph.edist_le
                (SimpleGraph.Walk.cons h2 (.cons h3 .nil))).trans
                (by simp [SimpleGraph.Walk.length_cons])
          | cons _ _ => simp at hlen; omega
  · rintro (h2 | ⟨w, hw, h1, h2⟩)
    · exact h2.trans (by decide)
    · let w' : Fin I.n := ⟨w, hw⟩
      have ha1 : I.toSimpleGraph.Adj u w' := by
        change I.adj u w' = true
        rw [← FinListGraph.toRaw_adj_getD I u w']; exact h1
      have hd2 : I.toSimpleGraph.edist w' v ≤ 2 := (edist_le_two_iff_raw I w' v).mpr h2
      have h1' : I.toSimpleGraph.edist u w' ≤ 1 :=
        (SimpleGraph.edist_le (SimpleGraph.Walk.cons ha1 .nil)).trans
          (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add,
            Nat.cast_one, le_refl])
      calc I.toSimpleGraph.edist u v
          ≤ I.toSimpleGraph.edist u w' + I.toSimpleGraph.edist w' v :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add h1' hd2
        _ = 3 := by decide

/-- Exact semantic correctness of `rawCheckDiamLe d` for `d ≤ 3`. -/
theorem rawCheckDiamLe_eq_true_iff {q : ℕ} (I : FinListGraph q) {d : ℕ} (hd : d ≤ 3) :
    rawCheckDiamLe d I.toRaw = true ↔ I.toSimpleGraph.ediam ≤ d := by
  rw [SimpleGraph.ediam_le_iff]
  rcases d with _ | _ | _ | _ | d
  · simp only [rawCheckDiamLe, toRaw_fst, decide_eq_true_eq, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff]
    constructor
    · intro h u v; exact Fin.ext (by omega)
    · intro h
      by_contra hgt
      have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩
      simp at h01
  · simp only [rawCheckDiamLe, toRaw_fst, List.all_eq_true, List.mem_range]
    exact ⟨fun h u v => (edist_le_one_iff_raw I u v).mpr (h u.val u.isLt v.val v.isLt),
      fun h u hu v hv => (edist_le_one_iff_raw I ⟨u, hu⟩ ⟨v, hv⟩).mp (h ⟨u, hu⟩ ⟨v, hv⟩)⟩
  · simp only [rawCheckDiamLe, toRaw_fst, List.all_eq_true, List.mem_range]
    exact ⟨fun h u v => (edist_le_two_iff_raw I u v).mpr (h u.val u.isLt v.val v.isLt),
      fun h u hu v hv => (edist_le_two_iff_raw I ⟨u, hu⟩ ⟨v, hv⟩).mp (h ⟨u, hu⟩ ⟨v, hv⟩)⟩
  · simp only [rawCheckDiamLe, toRaw_fst, List.all_eq_true, List.mem_range]
    exact ⟨fun h u v => (edist_le_three_iff_raw I u v).mpr (h u.val u.isLt v.val v.isLt),
      fun h u hu v hv => (edist_le_three_iff_raw I ⟨u, hu⟩ ⟨v, hv⟩).mp (h ⟨u, hu⟩ ⟨v, hv⟩)⟩
  · omega

/-- Exact semantic correctness of `rawCheckDiamEq d` for `1 ≤ d ≤ 3`. -/
theorem rawCheckDiamEq_eq_true_iff {q : ℕ} (I : FinListGraph q) {d : ℕ} (hd1 : 1 ≤ d)
    (hd3 : d ≤ 3) :
    rawCheckDiamEq d I.toRaw = true ↔ I.toSimpleGraph.ediam = d := by
  unfold rawCheckDiamEq
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    rawCheckDiamLe_eq_true_iff I hd3,
    show (rawCheckDiamLe (d - 1) I.toRaw ≠ true) ↔ ¬ I.toSimpleGraph.ediam ≤ ((d - 1 : ℕ) : ℕ∞)
      from not_congr (rawCheckDiamLe_eq_true_iff I (by omega))]
  cases h : I.toSimpleGraph.ediam with
  | top => simp
  | coe m =>
    simp only [Nat.cast_le, Nat.cast_inj]
    omega

/-- Executable adjacency oracle for a fixed target graph `H : LoopGraph (Fin q)`. -/
@[expose] def rawHAdj {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (a c : ℕ) : Bool :=
  (List.finRange q).any (fun x =>
    (a == x.val) && (List.finRange q).any (fun y => (c == y.val) && decide (H.Adj x y)))

theorem rawHAdj_eq_true_iff {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (a c : Fin q) :
    rawHAdj H a.val c.val = true ↔ H.Adj a c := by
  simp only [rawHAdj, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, hy, hadj⟩
    have hx' : a = x := Fin.ext hx
    have hy' : c = y := Fin.ext hy
    rw [hx', hy']; exact hadj
  · intro hadj
    exact ⟨a, rfl, c, rfl, hadj⟩

@[fun_prop]
theorem computableInPolyTime_rawHAdj {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawHAdj H p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  unfold rawHAdj
  refine ComputableInPolyTime.anyConst (List.finRange q) fun x _ => ?_
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.finRange q).any (fun y => (p.2 == y.val) && decide (H.Adj x y)))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.anyConst (List.finRange q) fun y _ => by fun_prop
  fun_prop

@[fun_prop]
theorem computableInPolyTime_rawHAdj' {α : Type} {enc : α ↪ List Bool}
    {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] {a c : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => rawHAdj H (a x) (c x)) enc encBool :=
  (computableInPolyTime_rawHAdj H).comp (ha.prod hc)

/-- Single-cell predicate for one parallel R1 pass. -/
@[expose] def rawR1Cell {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (par : ℕ × List Bool) (listBits : List Bool) (u c : ℕ) : Bool :=
  listBits.getD (u * q + c) false &&
    (List.range par.1).all fun v =>
      if par.2.getD (v * par.1 + u) false &&
          ((List.range q).countP (fun a => listBits.getD (v * q + a) false) == 1) then
        (List.range q).all fun a =>
          !(listBits.getD (v * q + a) false) || rawHAdj H a c
      else true

/-- One parallel pass of reduction rule R1 on the list bit vector `listBits`. -/
@[expose] def rawR1Step {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (par : ℕ × List Bool) (listBits : List Bool) : List Bool :=
  (List.range par.1).flatMap fun u =>
    (List.range q).map fun c => rawR1Cell H par listBits u c

/-- Exhaustive polynomial-time R1 propagation (`n * q` passes). -/
@[expose] def rawReduceR1 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) : RawInstance :=
  (r.1, r.2.1, (rawR1Step H (r.1, r.2.1))^[r.1 * q] r.2.2)

private theorem rawR1Step_length {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (par : ℕ × List Bool) (listBits : List Bool) :
    (rawR1Step H par listBits).length = par.1 * q :=
  flatMap_range_map_range_length par.1 q _

/-- Bit-vector lookup formula for one parallel R1 pass `rawR1Step`. -/
theorem rawR1Step_getD {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (par : ℕ × List Bool) (listBits : List Bool) {u c : ℕ} (hu : u < par.1) (hc : c < q) :
    (rawR1Step H par listBits).getD (u * q + c) false =
      (listBits.getD (u * q + c) false &&
        (List.range par.1).all fun v =>
          if par.2.getD (v * par.1 + u) false &&
              ((List.range q).countP (fun a => listBits.getD (v * q + a) false) == 1) then
            (List.range q).all fun a =>
              !(listBits.getD (v * q + a) false) || rawHAdj H a c
          else true) :=
  flatMap_range_map_range_getD par.1 q _ hu hc

private theorem computableInPolyTime_rawR1Step {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => rawR1Step H p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  unfold rawR1Step
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary) (by fun_prop) ?_
  refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range q)) ?_
  unfold rawR1Cell
  let e5 := encPair (encPair (encPair (encPair encUnary encBits) encBits) encUnary) encUnary
  let e6 := encPair e5 encUnary
  have hadj0 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × ℕ => p.1.1.2.getD (p.2 * p.1.1.1 + p.1.2) false)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool := by fun_prop
  have hcnt0 : ComputableInPolyTime
      (fun p : List Bool × ℕ => (List.range q).countP (fun a => p.1.getD (p.2 * q + a) false))
      (encPair encBits encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (encA := encUnary)
      (ComputableInPolyTime.const (List.range q)) (by fun_prop)
  have hall0 : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ =>
        (List.range q).all fun a => !(p.1.1.getD (p.2 * q + a) false) || rawHAdj H a p.1.2)
      (encPair (encPair encBits encUnary) encUnary) encBool :=
    ComputableInPolyTime.allWithInput (encA := encUnary)
      (ComputableInPolyTime.const (List.range q)) (by fun_prop)
  have hpar6 : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      e6 (encPair encUnary encBits) := by fun_prop
  have hlb6 : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      e6 encBits := by fun_prop
  have hu6 : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × ℕ => p.1.1.2)
      e6 encUnary := by fun_prop
  have hc6 : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × ℕ => p.1.2)
      e6 encUnary := by fun_prop
  have hv6 : ComputableInPolyTime
      (fun p : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × ℕ => p.2)
      e6 encUnary := by fun_prop
  have h1a := hadj0.comp ((hpar6.prod hu6).prod hv6)
  have h1b := ComputableInPolyTime.unary_beq (hcnt0.comp (hlb6.prod hv6))
    (ComputableInPolyTime.const 1)
  have h1 := ComputableInPolyTime.bool_and.comp (h1a.prod h1b)
  have h2 := hall0.comp ((hlb6.prod hc6).prod hv6)
  have hall : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ =>
        (List.range p.1.1.1.1).all fun v =>
          if p.1.1.1.2.getD (v * p.1.1.1.1 + p.1.2) false &&
              ((List.range q).countP (fun a => p.1.1.2.getD (v * q + a) false) == 1) then
            (List.range q).all fun a =>
              !(p.1.1.2.getD (v * q + a) false) || rawHAdj H a p.2
          else true) e5 encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.ite' h1 h2 (ComputableInPolyTime.const true))
  have hself : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ =>
        p.1.1.2.getD (p.1.2 * q + p.2) false) e5 encBool := by fun_prop
  exact ComputableInPolyTime.bool_and.comp (hself.prod hall)

@[fun_prop]
theorem computableInPolyTime_rawReduceR1 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] :
    ComputableInPolyTime (rawReduceR1 H) encRaw encRaw := by
  unfold rawReduceR1
  have hiter : ComputableInPolyTime
      (fun r : RawInstance => (rawR1Step H (r.1, r.2.1))^[r.1 * q] r.2.2) encRaw encBits := by
    refine ComputableInPolyTime.iterateWith (encPar := encPair encUnary encBits)
      (by fun_prop) (by fun_prop) (by fun_prop) (computableInPolyTime_rawR1Step H)
      (bound := fun r : RawInstance => r.2.2.length + r.1 * q)
      (by
        have h : ComputableInPolyTime (fun r : RawInstance => r.2.2.length + r.1 * q)
            encRaw encUnary := by fun_prop
        exact h.polyBounded) ?_
    intro r i _
    cases i with
    | zero => simp [encBits_apply]
    | succ i =>
      rw [Function.iterate_succ_apply', encBits_apply, rawR1Step_length]
      dsimp only
      omega
  fun_prop

/-- `rawReduceR1` preserves `RawValid q`, preserves the underlying graph, shrinks lists, preserves
`HasListHomomorphism`, and achieves `IsR1Closed`. -/
theorem rawReduceR1_spec {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (hr : RawValid q r) :
    ∃ hr' : RawValid q (rawReduceR1 H r),
      (rawToFinListGraph (rawReduceR1 H r) hr').toSimpleGraph =
        (rawToFinListGraph r hr).toSimpleGraph ∧
      (∀ u : Fin r.1, (rawToFinListGraph (rawReduceR1 H r) hr').listFinset u ⊆
        (rawToFinListGraph r hr).listFinset u) ∧
      (HasListHomomorphism (rawToFinListGraph (rawReduceR1 H r) hr').toSimpleGraph H
        (rawToFinListGraph (rawReduceR1 H r) hr').listFinset ↔
       HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset) ∧
      IsR1Closed (rawToFinListGraph (rawReduceR1 H r) hr').toSimpleGraph H
        (rawToFinListGraph (rawReduceR1 H r) hr').listFinset := by
  let step := rawR1Step H (r.1, r.2.1)
  have hlen : ∀ k, (step^[k] r.2.2).length = r.1 * q := by
    intro k
    cases k with
    | zero => exact hr.list_len
    | succ k => rw [Function.iterate_succ_apply']; exact rawR1Step_length H _ _
  have hvalid : ∀ k, RawValid q (r.1, r.2.1, step^[k] r.2.2) := fun k =>
    ⟨hr.adj_len, hlen k, hr.adj_symm, hr.adj_irrefl⟩
  have hmono_step : ∀ (lb : List Bool), lb.length = r.1 * q →
      ∀ u : Fin r.1, ∀ c : Fin q,
        (step lb).getD (u.val * q + c.val) false = true →
          lb.getD (u.val * q + c.val) false = true := by
    intro lb _ u c h
    rw [rawR1Step_getD H _ _ u.isLt c.isLt, Bool.and_eq_true] at h
    exact h.1
  have hhom_step : ∀ (lb : List Bool) (hlb : RawValid q (r.1, r.2.1, lb))
      (hlb' : RawValid q (r.1, r.2.1, step lb)),
      HasListHomomorphism (rawToFinListGraph (r.1, r.2.1, step lb) hlb').toSimpleGraph H
        (rawToFinListGraph (r.1, r.2.1, step lb) hlb').listFinset ↔
      HasListHomomorphism (rawToFinListGraph (r.1, r.2.1, lb) hlb).toSimpleGraph H
        (rawToFinListGraph (r.1, r.2.1, lb) hlb).listFinset := by
    intro lb hlb hlb'
    simp only [hasListHomomorphism_iff, isListHomomorphism_iff, FinListGraph.mem_listFinset]
    constructor
    · rintro ⟨φ, hφ1, hφ2⟩
      refine ⟨φ, hφ1, fun u => hmono_step lb hlb.list_len u (φ u) (hφ2 u)⟩
    · rintro ⟨φ, hφ1, hφ2⟩
      refine ⟨φ, hφ1, fun u => ?_⟩
      change (step lb).getD (u.val * q + (φ u).val) false = true
      rw [rawR1Step_getD H _ _ u.isLt (φ u).isLt, Bool.and_eq_true]
      refine ⟨hφ2 u, List.all_eq_true.mpr fun v hv => ?_⟩
      have hvl : v < r.1 := List.mem_range.mp hv
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        refine List.all_eq_true.mpr fun a ha => ?_
        have hal : a < q := List.mem_range.mp ha
        simp only [Bool.or_eq_true, Bool.not_eq_true']
        by_cases hmem : lb.getD (v * q + a) false = true
        · right
          let vf : Fin (rawToFinListGraph (r.1, r.2.1, lb) hlb).n := ⟨v, hvl⟩
          have hcard1 : ((rawToFinListGraph (r.1, r.2.1, lb) hlb).listFinset vf).card = 1 := by
            have hsz := rawListSize_eq_card (r.1, r.2.1, lb) hlb ⟨v, hvl⟩
            exact hsz.symm.trans hcond.2
          have hφv_mem : φ vf ∈ (rawToFinListGraph (r.1, r.2.1, lb) hlb).listFinset vf :=
            (FinListGraph.mem_listFinset _ _ _).mpr (hφ2 vf)
          have ha_mem : (⟨a, hal⟩ : Fin q) ∈
              (rawToFinListGraph (r.1, r.2.1, lb) hlb).listFinset vf :=
            (FinListGraph.mem_listFinset _ _ _).mpr hmem
          obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hcard1
          rw [hc0, Finset.mem_singleton] at hφv_mem ha_mem
          have heq : (⟨a, hal⟩ : Fin q) = φ vf := ha_mem.trans hφv_mem.symm
          rw [rawHAdj_eq_true_iff H ⟨a, hal⟩ (φ u), heq]
          exact hφ1 vf u hcond.1
        · left; cases h : lb.getD (v * q + a) false <;> simp_all
      · rfl
  have hmono_iter : ∀ k (u : Fin r.1) (c : Fin q),
      (step^[k] r.2.2).getD (u.val * q + c.val) false = true →
        r.2.2.getD (u.val * q + c.val) false = true := by
    intro k
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro u c h
      rw [Function.iterate_succ_apply'] at h
      exact ih u c (hmono_step _ (hlen k) u c h)
  have hhom_congr : ∀ {lb₁ lb₂ : List Bool} (h1 : RawValid q (r.1, r.2.1, lb₁))
      (h2 : RawValid q (r.1, r.2.1, lb₂)), lb₁ = lb₂ →
      (HasListHomomorphism (rawToFinListGraph (r.1, r.2.1, lb₁) h1).toSimpleGraph H
        (rawToFinListGraph (r.1, r.2.1, lb₁) h1).listFinset ↔
       HasListHomomorphism (rawToFinListGraph (r.1, r.2.1, lb₂) h2).toSimpleGraph H
        (rawToFinListGraph (r.1, r.2.1, lb₂) h2).listFinset) := by
    rintro lb₁ _ h1 h2 rfl; rfl
  have hhom_iter : ∀ k,
      HasListHomomorphism (rawToFinListGraph (r.1, r.2.1, step^[k] r.2.2) (hvalid k)).toSimpleGraph
        H (rawToFinListGraph (r.1, r.2.1, step^[k] r.2.2) (hvalid k)).listFinset ↔
      HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hsucc : step^[k + 1] r.2.2 = step (step^[k] r.2.2) := Function.iterate_succ_apply' _ _ _
      have hvk : RawValid q (r.1, r.2.1, step (step^[k] r.2.2)) := by
        rw [← hsucc]; exact hvalid (k + 1)
      exact (hhom_congr (hvalid (k + 1)) hvk hsucc).trans
        ((hhom_step (step^[k] r.2.2) (hvalid k) hvk).trans ih)
  -- Fixed-point argument: count of `true` entries strictly decreases until `step lb = lb`.
  have hcount_le : ∀ (lb : List Bool), lb.length = r.1 * q →
      step lb = lb ∨ (step lb).count true < lb.count true := by
    intro lb hlb_len
    by_cases heq : step lb = lb
    · exact Or.inl heq
    · right
      have hstep_len : (step lb).length = r.1 * q := rawR1Step_length H _ _
      have hle_i : ∀ i (hi : i < r.1 * q),
          ((step lb)[i]'(by omega) = true) → (lb[i]'(by omega) = true) := by
        intro i hi h
        have hqpos : 0 < q := by
          by_contra h0; have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hi; omega
        have hu : i / q < r.1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hc : i % q < q := Nat.mod_lt i hqpos
        have hid : (i / q) * q + i % q = i := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod i q
        have h1 := hmono_step lb hlb_len ⟨i / q, hu⟩ ⟨i % q, hc⟩
        have hs : (step lb).getD ((i / q) * q + i % q) false = (step lb)[i]'(by omega) := by
          rw [hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hl : lb.getD ((i / q) * q + i % q) false = lb[i]'(by omega) := by
          rw [hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [hs, hl] at h1
        exact h1 h
      have hex_drop : ∃ i, ∃ hi : i < r.1 * q,
          (step lb)[i]'(by omega) = false ∧ lb[i]'(by omega) = true := by
        by_contra hall
        push Not at hall
        apply heq
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have hi : i < r.1 * q := by omega
        cases hs : (step lb)[i]'hi1
        · cases hl : lb[i]'hi2
          · rfl
          · exact absurd hl (by intro h; have := hall i hi hs; simp [h] at this)
        · exact (hle_i i hi hs).symm
      obtain ⟨i₀, hi₀, hs0, hl0⟩ := hex_drop
      have hcnt (l : List Bool) (hl : l.length = r.1 * q) :
          l.count true =
            (Finset.univ.filter (fun i : Fin (r.1 * q) => l[i.val]'(by omega) = true)).card := by
        rw [List.count_eq_countP, List.countP_eq_length_filter]
        have heq_l : l = (List.finRange (r.1 * q)).map (fun i => l[i.val]'(by omega)) := by
          apply List.ext_getElem (by simp [hl])
          intro j hj1 hj2; simp
        conv_lhs => rw [heq_l]
        rw [List.filter_map, List.length_map]
        dsimp only [Function.comp_def]
        have hnd : ((List.finRange (r.1 * q)).filter
            (fun i => l[i.val]'(by omega) == true)).Nodup :=
          (List.nodup_finRange _).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext i; simp
      rw [hcnt (step lb) hstep_len, hcnt lb hlb_len]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hle_i i.val i.isLt hi
      · intro heqf
        have hmem : (⟨i₀, hi₀⟩ : Fin (r.1 * q)) ∈
            Finset.univ.filter (fun i : Fin (r.1 * q) => lb[i.val]'(by omega) = true) := by
          simp [hl0]
        rw [← heqf] at hmem
        simp [hs0] at hmem
  have hfix : step (step^[r.1 * q] r.2.2) = step^[r.1 * q] r.2.2 := by
    by_contra hne
    have hstrict : ∀ k ≤ r.1 * q, (step^[k] r.2.2).count true + k ≤ r.2.2.count true := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hne_k : step (step^[k] r.2.2) ≠ step^[k] r.2.2 := by
          intro hfix_k
          have hstay : ∀ m, step^[m] (step^[k] r.2.2) = step^[k] r.2.2 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix_k]
          have hbig : step^[r.1 * q] r.2.2 = step^[k] r.2.2 := by
            have := hstay (r.1 * q - k)
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
            exact this
          exact hne (by rw [hbig, hfix_k])
        rcases hcount_le (step^[k] r.2.2) (hlen k) with h | hlt
        · exact absurd h hne_k
        · have ih' := ih (by omega)
          rw [Function.iterate_succ_apply']
          omega
    have h0 := hstrict (r.1 * q) le_rfl
    have hle_max : r.2.2.count true ≤ r.1 * q := by
      rw [← hr.list_len]; exact List.count_le_length
    have hzero : (step^[r.1 * q] r.2.2).count true = 0 := by omega
    rcases hcount_le (step^[r.1 * q] r.2.2) (hlen (r.1 * q)) with h | hlt
    · exact hne h
    · omega
  refine ⟨hvalid (r.1 * q), rfl, ?_, hhom_iter (r.1 * q), ?_⟩
  · intro u c hc
    have hc' : (step^[r.1 * q] r.2.2).getD (u.val * q + c.val) false = true :=
      (FinListGraph.mem_listFinset _ _ _).mp hc
    exact (FinListGraph.mem_listFinset _ _ _).mpr (hmono_iter (r.1 * q) u c hc')
  · rw [isR1Closed_iff]
    intro v a hLv u hadj c hc
    have hc' : (step^[r.1 * q] r.2.2).getD (u.val * q + c.val) false = true :=
      (FinListGraph.mem_listFinset _ _ _).mp hc
    have hget : (step (step^[r.1 * q] r.2.2)).getD (u.val * q + c.val) false = true := by
      rw [hfix]; exact hc'
    rw [rawR1Step_getD H _ _ u.isLt c.isLt, Bool.and_eq_true] at hget
    have hall := List.all_eq_true.mp hget.2 v.val (List.mem_range.mpr v.isLt)
    have hcard1 : (List.range q).countP
        (fun x => (step^[r.1 * q] r.2.2).getD (v.val * q + x) false) = 1 := by
      have hsz := rawListSize_eq_card (rawReduceR1 H r) (hvalid (r.1 * q)) v
      rw [hLv, Finset.card_singleton] at hsz
      exact hsz
    have hadj' : r.2.1.getD (v.val * r.1 + u.val) false = true := hadj
    have hcond : (r.2.1.getD (v.val * r.1 + u.val) false &&
        ((List.range q).countP
          (fun x => (step^[r.1 * q] r.2.2).getD (v.val * q + x) false) == 1)) = true := by
      rw [hadj', hcard1]; rfl
    simp only [hcond, ite_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at hall
    have ha_mem : (step^[r.1 * q] r.2.2).getD (v.val * q + a.val) false = true := by
      have : a ∈ (rawToFinListGraph (rawReduceR1 H r) (hvalid (r.1 * q))).listFinset v := by
        rw [hLv]; exact Finset.mem_singleton_self a
      exact (FinListGraph.mem_listFinset _ _ _).mp this
    rcases hall a.val a.isLt with hno | hadjH
    · rw [ha_mem] at hno; exact absurd hno (by decide)
    · exact (rawHAdj_eq_true_iff H a c).mp hadjH

end RawPrimitives

end Papers.arxiv_2104_13860
