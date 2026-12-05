module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.CartesianDecomp
public import Papers.arxiv_2105_10828.CombinedDecomp

/-!
# Counterexamples for Unaligned Cartesian and Non-Isolated Combined Matrix Graphs

This module formalizes two compiling Lean 4 counterexamples on genuine `LabelledDigraph` and
`AlignedCartesianBlock` carriers for Section 5 (Theorem 4, and Theorem 5) of `arXiv:2105.10828`:
- `thm6_unaligned_counterexample`: on a 6-vertex, 5-arc acyclic weakly connected matrix graph with
  all rows pairwise isomorphic (`G[R_x] ≅ G[R_y]`) and all columns pairwise isomorphic (`G[C_0] ≅
  G[C_1]`), abstract isomorphism without coordinate alignment leaves `(0,0)→₁(1,0)` vs
  `(0,1)→₁(2,1)` misaligned, creating spurious `1`-arcs in `cartesianProd`, `vrspIn`, and `vrsp`;
- `thm7_non_isolated_counterexample`: on an 8-vertex acyclic weakly connected graph where a maximal
  Cartesian block `G_M = {0,1} × {1,2}` fails row isolation due to outside vertices `(0,0)` and
  `(1,0)` in the same rows, Claim 2 and Theorem 5 fail under `induce Z`,
  `vrspIn`, and `vrsp` (`≥ 3` vs `2` `1`-arcs).

Same-row bipartite and phantom-walk counterexamples for Claim 2 and Theorem 5 live in
`ErrataCombined.lean`.

## Main declarations

- `errUnalignedG`, `thm6_unaligned_counterexample`
- `errNonIsolG`, `errNonIsolBlock`, `errNonIsolBip`, `thm7_non_isolated_counterexample`

## Source correspondence

- `threenewgraphdecomposition.tex` (lines 2501–2529, 2561–2572,
  2906–2996).

## Formalization Notes

Corresponding entries are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Helpers

private lemma isAcyclic_of_rank_lt_mat {V L : Type*} (G : LabelledDigraph V L)
    (rank : V → ℕ) (h : ∀ u v l, G.Adj u v l → rank u < rank v) : G.IsAcyclic := by
  have hlt : ∀ u v, TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨l, hl⟩ := h1; exact h _ _ l hl
    | tail _ h2 ih => obtain ⟨l, hl⟩ := h2; exact lt_trans ih (h _ _ l hl)
  intro v hv
  exact Nat.lt_irrefl _ (hlt v v hv)

private lemma iso_arc_label_ncard_eq_mat {V₁ V₂ L : Type*} [Finite V₁] [Finite V₂]
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) (l₀ : L) :
    {e : G.arcSet | e.1.2.2 = l₀}.ncard = {e : H.arcSet | e.1.2.2 = l₀}.ncard := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  let sG : Set G.arcSet := {e | e.1.2.2 = l₀}
  let sH : Set H.arcSet := {e | e.1.2.2 = l₀}
  have himg : φ.arcEquiv '' sG = sH := by
    ext ⟨⟨a, b, l⟩, hab⟩
    constructor
    · rintro ⟨⟨⟨u, v, l'⟩, huv⟩, hl', heq⟩
      exact (congrArg (fun x ↦ x.1.2.2) heq : l' = l) ▸ hl'
    · intro hl
      refine ⟨⟨(φ.toEquiv.symm a, φ.toEquiv.symm b, l),
        (φ.symm.map_adj_iff a b l).mpr hab⟩, hl, Subtype.ext ?_⟩
      exact Prod.ext (φ.toEquiv.apply_symm_apply a)
        (Prod.ext (φ.toEquiv.apply_symm_apply b) rfl)
  change sG.ncard = sH.ncard
  rw [← himg, Set.ncard_image_of_injective sG φ.arcEquiv.injective]

private lemma reachable_of_adj {V L : Type*} {G : LabelledDigraph V L} {u v : V}
    (hne : u ≠ v) (h : G.HasEdge u v) :
    G.toDigraph.toSimpleGraphInclusive.Reachable u v :=
  SimpleGraph.Adj.reachable ⟨hne, Or.inl h⟩

end Helpers

section UnalignedCartesianErratum

/-- A 6-vertex acyclic weakly connected matrix graph on `Fin 3 × Fin 2` with unaligned column
isomorphisms `G[C₀] ≅ G[C₁]` (`(0,0) →₁ (1,0)` vs `(0,1) →₁ (2,1)`). -/
@[expose] def errUnalignedG : LabelledDigraph (Fin 3 × Fin 2) (Fin 2) where
  Adj u v l :=
    (u.1 = v.1 ∧ u.2 = 0 ∧ v.2 = 1 ∧ l = 0) ∨
    (u = (0, 0) ∧ v = (1, 0) ∧ l = 1) ∨
    (u = (0, 1) ∧ v = (2, 1) ∧ l = 1)

private def fin3Swap : Fin 3 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 1

private lemma fin3Swap_invol (x : Fin 3) : fin3Swap (fin3Swap x) = x := by
  fin_cases x <;> rfl

/-- On `errUnalignedG`, all rows are pairwise isomorphic, all columns are pairwise isomorphic, the
graph is acyclic, weakly connected, and free of isolated vertices, yet `cartesianProd`, `vrspIn`,
and `vrsp` all have `≥ 4` `1`-arcs compared to `2` in `errUnalignedG`. -/
theorem thm6_unaligned_counterexample :
    errUnalignedG.IsAcyclic ∧
    errUnalignedG.IsWeaklyConnected ∧
    (∀ v : Fin 3 × Fin 2, ¬ (v ∈ errUnalignedG.sources ∧ v ∈ errUnalignedG.sinks)) ∧
    (∀ x y : Fin 3, Nonempty (Iso (errUnalignedG.induce (matrixRow Prod.fst x))
      (errUnalignedG.induce (matrixRow Prod.fst y)))) ∧
    (∀ x y : Fin 2, Nonempty (Iso (errUnalignedG.induce (matrixCol Prod.snd x))
      (errUnalignedG.induce (matrixCol Prod.snd y)))) ∧
    IsEmpty (Iso errUnalignedG (cartesianProd
      (errUnalignedG.contractSeq ([0, 1, 2].map (matrixRow Prod.fst)))
      (errUnalignedG.contractSeq ([0, 1].map (matrixCol Prod.snd))))) ∧
    IsEmpty (Iso errUnalignedG (vrspIn
      (errUnalignedG.contractSeq ([0, 1, 2].map (matrixRow Prod.fst)))
      (errUnalignedG.contractSeq ([0, 1].map (matrixCol Prod.snd))))) ∧
    IsEmpty (Iso errUnalignedG (vrsp
      (errUnalignedG.contractSeq ([0, 1, 2].map (matrixRow Prod.fst)))
      (errUnalignedG.contractSeq ([0, 1].map (matrixCol Prod.snd))))) := by
  have hacyc : errUnalignedG.IsAcyclic := isAcyclic_of_rank_lt_mat errUnalignedG
    (fun p ↦ p.1.1 + p.2.1) fun u v l h ↦ by
      rcases h with ⟨h1, h2, h3, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rw [h1, h2, h3]; omega
      · decide
      · decide
  have hconn : errUnalignedG.IsWeaklyConnected := by
    have hreach : ∀ v : Fin 3 × Fin 2,
        errUnalignedG.toDigraph.toSimpleGraphInclusive.Reachable (0, 0) v := by
      rintro ⟨i, j⟩
      have h00_01 : errUnalignedG.toDigraph.toSimpleGraphInclusive.Reachable (0, 0) (0, 1) :=
        reachable_of_adj (by decide) ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      have h00_10 : errUnalignedG.toDigraph.toSimpleGraphInclusive.Reachable (0, 0) (1, 0) :=
        reachable_of_adj (by decide) ⟨1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      have h01_21 : errUnalignedG.toDigraph.toSimpleGraphInclusive.Reachable (0, 1) (2, 1) :=
        reachable_of_adj (by decide) ⟨1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
      fin_cases i <;> fin_cases j
      · exact SimpleGraph.Reachable.refl _
      · exact h00_01
      · exact h00_10
      · exact h00_10.trans (reachable_of_adj (by decide) ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
      · exact (h00_01.trans h01_21).trans
          (reachable_of_adj (by decide) ⟨0, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩).symm
      · exact h00_01.trans h01_21
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hno_iso : ∀ v : Fin 3 × Fin 2,
      ¬ (v ∈ errUnalignedG.sources ∧ v ∈ errUnalignedG.sinks) := by
    rintro ⟨i, j⟩ ⟨hs, hsn⟩
    fin_cases j
    · exact (errUnalignedG.mem_sinks_iff (i, 0)).mp hsn (i, 1) 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · exact (errUnalignedG.mem_sources_iff (i, 1)).mp hs (i, 0) 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have hrow_iso : ∀ x y : Fin 3, Nonempty (Iso (errUnalignedG.induce (matrixRow Prod.fst x))
      (errUnalignedG.induce (matrixRow Prod.fst y))) := fun x y ↦
    ⟨{ toEquiv :=
        { toFun := fun v ↦ ⟨(y, v.1.2), rfl⟩
          invFun := fun v ↦ ⟨(x, v.1.2), rfl⟩
          left_inv := fun v ↦ Subtype.ext (Prod.ext v.2.symm rfl)
          right_inv := fun v ↦ Subtype.ext (Prod.ext v.2.symm rfl) }
       map_adj_iff := fun ⟨⟨ur, uc⟩, hur⟩ ⟨⟨vr, vc⟩, hvr⟩ l ↦ by
        change ur = x at hur; change vr = x at hvr
        cases hur; cases hvr
        fin_cases x <;> fin_cases y <;> fin_cases uc <;> fin_cases vc <;> fin_cases l <;>
          simp [errUnalignedG] }⟩
  have hcol01 : Iso (errUnalignedG.induce (matrixCol Prod.snd 0))
      (errUnalignedG.induce (matrixCol Prod.snd 1)) :=
    { toEquiv :=
        { toFun := fun v ↦ ⟨(fin3Swap v.1.1, 1), rfl⟩
          invFun := fun v ↦ ⟨(fin3Swap v.1.1, 0), rfl⟩
          left_inv := fun v ↦ Subtype.ext (Prod.ext (fin3Swap_invol _) v.2.symm)
          right_inv := fun v ↦ Subtype.ext (Prod.ext (fin3Swap_invol _) v.2.symm) }
      map_adj_iff := fun ⟨⟨ur, uc⟩, hur⟩ ⟨⟨vr, vc⟩, hvr⟩ l ↦ by
        change uc = 0 at hur; change vc = 0 at hvr
        cases hur; cases hvr
        fin_cases ur <;> fin_cases vr <;> fin_cases l <;>
          simp [errUnalignedG, fin3Swap] }
  have hcol_iso : ∀ x y : Fin 2, Nonempty (Iso (errUnalignedG.induce (matrixCol Prod.snd x))
      (errUnalignedG.induce (matrixCol Prod.snd y))) := fun x y ↦ by
    fin_cases x <;> fin_cases y
    · exact ⟨Iso.refl _⟩
    · exact ⟨hcol01⟩
    · exact ⟨hcol01.symm⟩
    · exact ⟨Iso.refl _⟩
  let rowSlices := ([0, 1, 2] : List (Fin 3)).map (matrixRow (Prod.fst : Fin 3 × Fin 2 → Fin 3))
  let colSlices := ([0, 1] : List (Fin 2)).map (matrixCol (Prod.snd : Fin 3 × Fin 2 → Fin 2))
  let H := coordQuotient errUnalignedG Prod.fst
  let K := coordQuotient errUnalignedG Prod.snd
  have hrowIso : Iso (errUnalignedG.contractSeq rowSlices) H :=
    contractSeqIsoCoordQuotient errUnalignedG rowSlices Prod.fst
      (overlapRel_iff_coord_eq Prod.fst (matrixSlice_const Prod.fst [0, 1, 2])
        fun _ _ h ↦ matrixSlice_overlap Prod.fst [0, 1, 2]
          (fun v ↦ by rcases v with ⟨a, _⟩; fin_cases a <;> simp) h)
  have hcolIso : Iso (errUnalignedG.contractSeq colSlices) K :=
    contractSeqIsoCoordQuotient errUnalignedG colSlices Prod.snd
      (overlapRel_iff_coord_eq Prod.snd (matrixSlice_const Prod.snd [0, 1])
        fun _ _ h ↦ matrixSlice_overlap Prod.snd [0, 1]
          (fun v ↦ by rcases v with ⟨_, b⟩; fin_cases b <;> simp) h)
  have hdisj : Disjoint H.labels K.labels := by
    rw [Set.disjoint_left]
    rintro l ⟨a, b, hne₁, u₁, v₁, hu₁, hv₁, h₁⟩ ⟨c, d, hne₂, u₂, v₂, hu₂, hv₂, h₂⟩
    rcases h₂ with ⟨-, -, -, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases h₁ with ⟨hrow, -, -, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
      · exact hne₁ (Subtype.ext (hu₁.symm.trans (hrow.trans hv₁)))
      · cases h
      · cases h
    · exact hne₂ (Subtype.ext (hu₂.symm.trans hv₂))
    · exact hne₂ (Subtype.ext (hu₂.symm.trans hv₂))
  have hG_cnt1 : {e : errUnalignedG.arcSet | e.1.2.2 = 1}.ncard ≤ 2 := by
    let eA : errUnalignedG.arcSet := ⟨((0, 0), (1, 0), 1), Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    let eB : errUnalignedG.arcSet := ⟨((0, 1), (2, 1), 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    have hsub : {e : errUnalignedG.arcSet | e.1.2.2 = 1} ⊆ {eA, eB} := by
      rintro ⟨⟨u, v, l⟩, huv⟩ hl
      change l = 1 at hl
      subst hl
      rcases huv with ⟨-, -, -, h0⟩ | ⟨hu, hv, -⟩ | ⟨hu, hv, -⟩
      · cases h0
      · exact Or.inl (Subtype.ext (Prod.ext hu (Prod.ext hv rfl)))
      · exact Or.inr (Subtype.ext (Prod.ext hu (Prod.ext hv rfl)))
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hfour : 4 ≤ {e : (cartesianProd H K).arcSet | e.1.2.2 = 1}.ncard := by
    let r0 : Set.range (Prod.fst : Fin 3 × Fin 2 → Fin 3) := ⟨0, (0, 0), rfl⟩
    let r1 : Set.range (Prod.fst : Fin 3 × Fin 2 → Fin 3) := ⟨1, (1, 0), rfl⟩
    let r2 : Set.range (Prod.fst : Fin 3 × Fin 2 → Fin 3) := ⟨2, (2, 1), rfl⟩
    let c0 : Set.range (Prod.snd : Fin 3 × Fin 2 → Fin 2) := ⟨0, (0, 0), rfl⟩
    let c1 : Set.range (Prod.snd : Fin 3 × Fin 2 → Fin 2) := ⟨1, (0, 1), rfl⟩
    have hr01 : H.Adj r0 r1 1 := ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide),
      (0, 0), (1, 0), rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    have hr02 : H.Adj r0 r2 1 := ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide),
      (0, 1), (2, 1), rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    let f1 : (cartesianProd H K).arcSet := ⟨((r0, c0), (r1, c0), 1), Or.inl ⟨hr01, rfl⟩⟩
    let f2 : (cartesianProd H K).arcSet := ⟨((r0, c1), (r1, c1), 1), Or.inl ⟨hr01, rfl⟩⟩
    let f3 : (cartesianProd H K).arcSet := ⟨((r0, c0), (r2, c0), 1), Or.inl ⟨hr02, rfl⟩⟩
    let f4 : (cartesianProd H K).arcSet := ⟨((r0, c1), (r2, c1), 1), Or.inl ⟨hr02, rfl⟩⟩
    let S4 : Set (cartesianProd H K).arcSet := {f1, f2, f3, f4}
    have hsub : S4 ⊆ {e : (cartesianProd H K).arcSet | e.1.2.2 = 1} := by
      rintro e (rfl | rfl | rfl | rfl) <;> rfl
    have h12 : f1 ≠ f2 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.2.1) h; simp [f1, f2, c0, c1] at h'
    have h13 : f1 ≠ f3 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.2.1.1.1) h; simp [f1, f3, r1, r2] at h'
    have h14 : f1 ≠ f4 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.2.1) h; simp [f1, f4, c0, c1] at h'
    have h23 : f2 ≠ f3 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.2.1) h; simp [f2, f3, c0, c1] at h'
    have h24 : f2 ≠ f4 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.2.1.1.1) h; simp [f2, f4, r1, r2] at h'
    have h34 : f3 ≠ f4 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.2.1) h; simp [f3, f4, c0, c1] at h'
    have hc4 : S4.ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
        Set.ncard_insert_of_notMem (by simp [h23, h24]),
        Set.ncard_pair h34]
    exact hc4 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨hacyc, hconn, hno_iso, hrow_iso, hcol_iso, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · have hcnt := iso_arc_label_ncard_eq_mat (φ.trans (cartesianProdCongr hrowIso hcolIso)) 1
    omega
  · have ψ := φ.trans ((vrspInCongr hrowIso hcolIso).trans (vrspIn_of_disjoint_iso hdisj))
    have hcnt := iso_arc_label_ncard_eq_mat ψ 1
    omega
  · have ψ := φ.trans ((vrspCongr hrowIso hcolIso).trans (vrsp_of_disjoint_iso hdisj))
    have hcnt := iso_arc_label_ncard_eq_mat ψ 1
    omega

end UnalignedCartesianErratum

section NonIsolatedBlockErratum

/-- Matrix coordinates of the 8-vertex counterexample `errNonIsolG` (`{s=(2,3), t=(3,4),
(0,0), (1,0)} ∪ ({0,1} × {1,2})`). -/
@[expose] def errNonIsolCoord : Fin 8 → Fin 4 × Fin 5
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (0, 2)
  | 4 => (1, 1) | 5 => (1, 2) | 6 => (2, 3) | 7 => (3, 4)

/-- Matrix row projection for `errNonIsolG`. -/
@[expose] def errNonIsolRow (v : Fin 8) : Fin 4 := (errNonIsolCoord v).1

/-- Matrix column projection for `errNonIsolG`. -/
@[expose] def errNonIsolCol (v : Fin 8) : Fin 5 := (errNonIsolCoord v).2

/-- An 8-vertex acyclic weakly connected graph containing a maximal Cartesian block
`G_M = {0,1} × {1,2}` that fails row isolation because `(0,0)` and `(1,0)` share rows `0, 1`. -/
@[expose] def errNonIsolG : LabelledDigraph (Fin 8) (Fin 4) where
  Adj u v l :=
    (l = 0 ∧ ((u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5))) ∨
    (l = 1 ∧ ((u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5))) ∨
    (l = 2 ∧ u = 6 ∧ v.1 < 6) ∨
    (l = 3 ∧ u.1 < 6 ∧ v = 7)

private lemma errNonIsol_l0_char {u v : Fin 8} :
    errNonIsolG.Adj u v 0 ↔
      errNonIsolRow u ∈ ({0, 1} : Set (Fin 4)) ∧ errNonIsolRow v = errNonIsolRow u ∧
      errNonIsolCol u = 1 ∧ errNonIsolCol v = 2 := by
  constructor
  · rintro (⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
    all_goals cases h
  · rintro ⟨hu, hrv, hcu, hcv⟩
    have hu_case : u = 2 ∨ u = 4 := by
      fin_cases u <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord] at hu hcu ⊢
    rcases hu_case with rfl | rfl
    · have hv3 : v = 3 := by
        fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord] at hrv hcv ⊢
      subst hv3; exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hv5 : v = 5 := by
        fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord] at hrv hcv ⊢
      subst hv5; exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

private lemma errNonIsol_l1_char {u v : Fin 8} :
    errNonIsolG.Adj u v 1 ↔
      errNonIsolCol u ∈ ({1, 2} : Set (Fin 5)) ∧ errNonIsolCol v = errNonIsolCol u ∧
      errNonIsolRow u = 0 ∧ errNonIsolRow v = 1 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · cases h
    · exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
    all_goals cases h
  · rintro ⟨hu, hcv, hru, hrv⟩
    have hu_case : u = 2 ∨ u = 3 := by
      fin_cases u <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord] at hu hru ⊢
    rcases hu_case with rfl | rfl
    · have hv4 : v = 4 := by
        fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord] at hcv hrv ⊢
      subst hv4; exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    · have hv5 : v = 5 := by
        fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord] at hcv hrv ⊢
      subst hv5; exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)

/-- Maximal `AlignedCartesianBlock` on `{2, 3, 4, 5}` (`{0,1} × {1,2}`). -/
def errNonIsolBlock : AlignedCartesianBlock errNonIsolG errNonIsolRow errNonIsolCol where
  rowIndices := {0, 1}
  colIndices := {1, 2}
  rowIndices_nonempty := ⟨0, Or.inl rfl⟩
  colIndices_nonempty := ⟨1, Or.inl rfl⟩
  realizes i hi j hj := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩
  rowLabels := {0}
  colLabels := {1}
  labels_disjoint := by simp
  label_mem_iff u v l := by
    refine ⟨fun hl huv ↦ ?_, fun hl huv ↦ ?_⟩
    · subst hl
      rcases huv with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, rfl⟩
      all_goals cases h
    · subst hl
      rcases huv with ⟨h, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · cases h
      · exact ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr rfl, Or.inr rfl, rfl⟩
      all_goals cases h
  row_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hc₁ hc₂ := by
    cases hl
    rw [errNonIsol_l0_char, errNonIsol_l0_char, hv₁, hv₂, hc₁, hc₂]
    simp only [hu₁, hu₂, true_and]
  col_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hr₁ hr₂ := by
    cases hl
    rw [errNonIsol_l1_char, errNonIsol_l1_char, hv₁, hv₂, hr₁, hr₂]
    simp only [hu₁, hu₂, true_and]

lemma errNonIsolBlock_maximal : errNonIsolBlock.IsMaximal := by
  intro M' hV hA
  have h2 : (2 : Fin 8) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inl rfl⟩
  have h4 : (4 : Fin 8) ∈ M'.verts := hV ⟨Or.inr rfl, Or.inl rfl⟩
  have h3 : (3 : Fin 8) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inr rfl⟩
  have h1col : (1 : Fin 4) ∈ M'.colLabels := by
    have ha : ((2 : Fin 8), (4 : Fin 8), (1 : Fin 4)) ∈ M'.arcs :=
      hA ⟨Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), Or.inr rfl⟩
    rcases ha.2 with hr | hc
    · have hc' := ((M'.label_mem_iff 2 4 1).1 hr ha.1).2.2.2
      cases hc'
    · exact hc
  have hrows : M'.rowIndices = {0, 1} := by
    refine subset_antisymm ?_ fun i hi ↦ ?_
    · intro i hi
      obtain ⟨w, hwr, hwc⟩ := M'.realizes i hi 1 h2.2
      fin_cases w <;> simp_all [errNonIsolRow, errNonIsolCol, errNonIsolCoord]
    · rcases hi with rfl | rfl
      · exact h2.1
      · exact h4.1
  have hcols : M'.colIndices = {1, 2} := by
    refine subset_antisymm ?_ fun j hj ↦ ?_
    · intro j hj
      by_contra hnj
      obtain ⟨w, hwr, hwc⟩ := M'.realizes 0 h2.1 j hj
      have hw0 : w = 0 := by
        fin_cases w <;> simp_all [errNonIsolRow, errNonIsolCol, errNonIsolCoord]
      subst hw0
      have hj0 : j = 0 := hwc.symm
      subst hj0
      have halign := M'.col_aligned 0 1 2 4 1 h1col hj rfl h2.2 rfl rfl rfl
      simp [errNonIsolG] at halign
    · rcases hj with rfl | rfl
      · exact h2.2
      · exact h3.2
  have hverts : M'.verts = errNonIsolBlock.verts := by
    ext v
    change (errNonIsolRow v ∈ M'.rowIndices ∧ errNonIsolCol v ∈ M'.colIndices) ↔
      (errNonIsolRow v ∈ errNonIsolBlock.rowIndices ∧ errNonIsolCol v ∈ errNonIsolBlock.colIndices)
    rw [hrows, hcols]; rfl
  refine ⟨hverts, subset_antisymm ?_ hA⟩
  rintro ⟨u, v, l⟩ ⟨huv, hl⟩
  refine ⟨huv, ?_⟩
  rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, hlt⟩ | ⟨rfl, hlt, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have huv' : errNonIsolG.Adj 6 v 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlt⟩))
    rcases hl with hr | hc
    · have hm := ((M'.label_mem_iff 6 v 2).1 hr huv').1
      rw [hrows] at hm; rcases hm with h | h <;> cases h
    · have hm := ((M'.label_mem_iff 6 v 2).2 hc huv').1
      rw [hrows] at hm; rcases hm with h | h <;> cases h
  · exfalso
    have huv' : errNonIsolG.Adj u 7 3 := Or.inr (Or.inr (Or.inr ⟨rfl, hlt, rfl⟩))
    rcases hl with hr | hc
    · have hm := ((M'.label_mem_iff u 7 3).1 hr huv').2.2.2
      change errNonIsolRow u = errNonIsolRow 7 at hm
      clear huv' hr; revert u hlt hm; decide
    · have hm := ((M'.label_mem_iff u 7 3).2 hc huv').2.1
      rw [hrows] at hm; rcases hm with h | h <;> cases h

/-- The two bipartite grid subgraphs covering all remaining arcs (`l = 2, 3`) of `errNonIsolG`. -/
def errNonIsolBip (s : Fin 2) :
    BipartiteGridSubgraph errNonIsolG errNonIsolRow errNonIsolCol where
  label := match s with | 0 => 2 | 1 => 3
  tailSet := match s with | 0 => {6} | 1 => {v | v.1 < 6}
  headSet := match s with | 0 => {v | v.1 < 6} | 1 => {7}
  tail_isGrid := by
    fin_cases s
    · refine ⟨{2}, {3}, ⟨2, rfl⟩, ⟨3, rfl⟩,
        fun _ hi _ hj ↦ ⟨6, by cases hi; rfl, by cases hj; rfl⟩, ?_⟩
      ext v; fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord]
    · refine ⟨{0, 1}, {0, 1, 2}, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl | rfl)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
        · exact ⟨5, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord]
  head_isGrid := by
    fin_cases s
    · refine ⟨{0, 1}, {0, 1, 2}, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl | rfl)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
        · exact ⟨5, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord]
    · refine ⟨{3}, {4}, ⟨3, rfl⟩, ⟨4, rfl⟩,
        fun _ hi _ hj ↦ ⟨7, by cases hi; rfl, by cases hj; rfl⟩, ?_⟩
      ext v; fin_cases v <;> simp [errNonIsolRow, errNonIsolCol, errNonIsolCoord]
  disjoint := by
    rw [Set.disjoint_left]; fin_cases s <;> intro v hv1 hv2 <;>
      fin_cases v <;> simp_all
  adj_mem u v huv := by
    have hs : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    rcases hs s with rfl | rfl
    · rcases huv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, h2⟩ | ⟨h, -⟩
      · cases h
      · cases h
      · exact ⟨h1, h2⟩
      · cases h
    · rcases huv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, h2⟩
      · cases h
      · cases h
      · cases h
      · exact ⟨h1, h2⟩
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;> simp_all [errNonIsolG]

private def errNonIsolRank : Fin 8 → ℕ
  | 6 => 0 | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 7 => 4

private lemma errNonIsolRow_eq_two {y : Fin 8} (h : errNonIsolRow y = errNonIsolRow 6) :
    y = 6 := by
  revert y h; decide

private lemma errNonIsolCol_eq_three {y : Fin 8} (h : errNonIsolCol y = errNonIsolCol 6) :
    y = 6 := by
  revert y h; decide

private lemma errNonIsolRow_eq_three {x : Fin 8} (h : errNonIsolRow x = errNonIsolRow 7) :
    x = 7 := by
  revert x h; decide

private lemma errNonIsolCol_eq_four {x : Fin 8} (h : errNonIsolCol x = errNonIsolCol 7) :
    x = 7 := by
  revert x h; decide

private lemma errNonIsol_lt6_of_ne {v : Fin 8} (h6 : v ≠ 6) (h7 : v ≠ 7) : v.1 < 6 := by
  revert v h6 h7; decide

private lemma errNonIsol_ne_6 {v : Fin 8} (h : v.1 < 6) :
    errNonIsolRow 6 ≠ errNonIsolRow v ∧ errNonIsolCol 6 ≠ errNonIsolCol v := by
  revert v h; decide

private lemma errNonIsol_ne_7 {v : Fin 8} (h : v.1 < 6) :
    errNonIsolRow v ≠ errNonIsolRow 7 ∧ errNonIsolCol v ≠ errNonIsolCol 7 := by
  revert v h; decide

/-- Without row/column isolation of maximal Cartesian blocks, `errNonIsolG` satisfies acyclicity,
weak connectivity, no isolated vertices, maximal `AlignedCartesianBlock`, disjoint bipartite arcs,
and bipartite source/sink uniformity, yet `(0,0) →₁ (1,0)` appears spuriously in `induce Z`,
`vrspIn`, and `vrsp` (`≥ 3` vs `2` `1`-arcs). -/
theorem thm7_non_isolated_counterexample :
    errNonIsolG.IsAcyclic ∧
    errNonIsolG.IsWeaklyConnected ∧
    (∀ v : Fin 8, ¬ (v ∈ errNonIsolG.sources ∧ v ∈ errNonIsolG.sinks)) ∧
    errNonIsolBlock.IsMaximal ∧
    (∀ v ∈ errNonIsolG.sources, ∀ s : Fin 2, ∀ x y : Fin 8,
      errNonIsolG.Adj x y (errNonIsolBip s).label →
      errNonIsolRow y ≠ errNonIsolRow v ∧ errNonIsolCol y ≠ errNonIsolCol v) ∧
    (∀ v ∈ errNonIsolG.sinks, ∀ s : Fin 2, ∀ x y : Fin 8,
      errNonIsolG.Adj x y (errNonIsolBip s).label →
      errNonIsolRow x ≠ errNonIsolRow v ∧ errNonIsolCol x ≠ errNonIsolCol v) ∧
    IsEmpty (Iso errNonIsolG ((intermProd
      (errNonIsolG.contractSeq ([0, 1, 2, 3].map (matrixRow errNonIsolRow)))
      (errNonIsolG.contractSeq ([0, 1, 2, 3, 4].map (matrixCol errNonIsolCol)))).induce
        (Set.range fun v : Fin 8 ↦
          (Quotient.mk (overlapSetoid ([0, 1, 2, 3].map (matrixRow errNonIsolRow))) v,
           Quotient.mk (overlapSetoid ([0, 1, 2, 3, 4].map (matrixCol errNonIsolCol))) v)))) ∧
    IsEmpty (Iso errNonIsolG (vrspIn
      (errNonIsolG.contractSeq ([0, 1, 2, 3].map (matrixRow errNonIsolRow)))
      (errNonIsolG.contractSeq ([0, 1, 2, 3, 4].map (matrixCol errNonIsolCol))))) ∧
    IsEmpty (Iso errNonIsolG (vrsp
      (errNonIsolG.contractSeq ([0, 1, 2, 3].map (matrixRow errNonIsolRow)))
      (errNonIsolG.contractSeq ([0, 1, 2, 3, 4].map (matrixCol errNonIsolCol))))) := by
  have hacyc : errNonIsolG.IsAcyclic := isAcyclic_of_rank_lt_mat errNonIsolG errNonIsolRank
    fun u v l h ↦ by
      fin_cases u <;> fin_cases v <;> fin_cases l <;>
        simp [errNonIsolG] at h <;> decide
  have hconn : errNonIsolG.IsWeaklyConnected := by
    have h6 : ∀ v : Fin 8,
        errNonIsolG.toDigraph.toSimpleGraphInclusive.Reachable 6 v := by
      intro v
      have h60 : errNonIsolG.toDigraph.toSimpleGraphInclusive.Reachable 6 0 :=
        reachable_of_adj (by decide) ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))⟩
      fin_cases v
      · exact h60
      · exact reachable_of_adj (by decide) ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))⟩
      · exact reachable_of_adj (by decide) ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))⟩
      · exact reachable_of_adj (by decide) ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))⟩
      · exact reachable_of_adj (by decide) ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))⟩
      · exact reachable_of_adj (by decide) ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))⟩
      · exact SimpleGraph.Reachable.refl _
      · exact h60.trans (reachable_of_adj (by decide)
          ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩))⟩)
    exact ⟨fun u v ↦ (h6 u).symm.trans (h6 v)⟩
  have hno_iso : ∀ v : Fin 8, ¬ (v ∈ errNonIsolG.sources ∧ v ∈ errNonIsolG.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    all_goals first
      | exact (errNonIsolG.mem_sources_iff _).mp hs 6 2
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
      | exact (errNonIsolG.mem_sinks_iff _).mp hsn 0 2
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
      | exact (errNonIsolG.mem_sources_iff _).mp hs 0 3
          (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
  have hsrc_uniq : ∀ v ∈ errNonIsolG.sources, v = 6 := fun v hv ↦ by
    fin_cases v
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sources_iff 0).mp hv 6 2)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sources_iff 1).mp hv 6 2)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sources_iff 2).mp hv 6 2)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sources_iff 3).mp hv 6 2)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sources_iff 4).mp hv 6 2)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sources_iff 5).mp hv 6 2)
    · rfl
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sources_iff 7).mp hv 0 3)
  have hsnk_uniq : ∀ v ∈ errNonIsolG.sinks, v = 7 := fun v hv ↦ by
    fin_cases v
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sinks_iff 0).mp hv 7 3)
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sinks_iff 1).mp hv 7 3)
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sinks_iff 2).mp hv 7 3)
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sinks_iff 3).mp hv 7 3)
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sinks_iff 4).mp hv 7 3)
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩)))
        ((errNonIsolG.mem_sinks_iff 5).mp hv 7 3)
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)))
        ((errNonIsolG.mem_sinks_iff 6).mp hv 0 2)
    · rfl
  have hbip_src : ∀ v ∈ errNonIsolG.sources, ∀ s : Fin 2, ∀ x y : Fin 8,
      errNonIsolG.Adj x y (errNonIsolBip s).label →
      errNonIsolRow y ≠ errNonIsolRow v ∧ errNonIsolCol y ≠ errNonIsolCol v := by
    intro v hv s x y hxy
    obtain rfl := hsrc_uniq v hv
    have hy := (errNonIsolBip s).adj_mem x y hxy |>.2
    fin_cases s
    · have hy_lt : y.1 < 6 := hy
      have hbad : ∀ w : Fin 8, w.1 < 6 →
          errNonIsolRow w ≠ errNonIsolRow 6 ∧ errNonIsolCol w ≠ errNonIsolCol 6 := by decide
      exact hbad y hy_lt
    · have hy7 : y = 7 := hy
      subst hy7; decide
  have hbip_snk : ∀ v ∈ errNonIsolG.sinks, ∀ s : Fin 2, ∀ x y : Fin 8,
      errNonIsolG.Adj x y (errNonIsolBip s).label →
      errNonIsolRow x ≠ errNonIsolRow v ∧ errNonIsolCol x ≠ errNonIsolCol v := by
    intro v hv s x y hxy
    obtain rfl := hsnk_uniq v hv
    have hx := (errNonIsolBip s).adj_mem x y hxy |>.1
    fin_cases s
    · have hx6 : x = 6 := hx
      subst hx6; decide
    · have hx_lt : x.1 < 6 := hx
      have hbad : ∀ w : Fin 8, w.1 < 6 →
          errNonIsolRow w ≠ errNonIsolRow 7 ∧ errNonIsolCol w ≠ errNonIsolCol 7 := by decide
      exact hbad x hx_lt
  let rowSlices := ([0, 1, 2, 3] : List (Fin 4)).map (matrixRow errNonIsolRow)
  let colSlices := ([0, 1, 2, 3, 4] : List (Fin 5)).map (matrixCol errNonIsolCol)
  let H := coordQuotient errNonIsolG errNonIsolRow
  let K := coordQuotient errNonIsolG errNonIsolCol
  let hrowIso : Iso (errNonIsolG.contractSeq rowSlices) H :=
    contractSeqIsoCoordQuotient errNonIsolG rowSlices errNonIsolRow
      (overlapRel_iff_coord_eq errNonIsolRow (matrixSlice_const errNonIsolRow [0, 1, 2, 3])
        fun _ _ h ↦ matrixSlice_overlap errNonIsolRow [0, 1, 2, 3]
          (fun v ↦ by fin_cases v <;> simp [errNonIsolRow, errNonIsolCoord]) h)
  let hcolIso : Iso (errNonIsolG.contractSeq colSlices) K :=
    contractSeqIsoCoordQuotient errNonIsolG colSlices errNonIsolCol
      (overlapRel_iff_coord_eq errNonIsolCol (matrixSlice_const errNonIsolCol [0, 1, 2, 3, 4])
        fun _ _ h ↦ matrixSlice_overlap errNonIsolCol [0, 1, 2, 3, 4]
          (fun v ↦ by fin_cases v <;> simp [errNonIsolCol, errNonIsolCoord]) h)
  let pair : Fin 8 → Set.range errNonIsolRow × Set.range errNonIsolCol := fun v ↦
    (⟨errNonIsolRow v, v, rfl⟩, ⟨errNonIsolCol v, v, rfl⟩)
  let Z : Set (Set.range errNonIsolRow × Set.range errNonIsolCol) := Set.range pair
  have h1nK : 1 ∉ K.labels := by
    rintro ⟨a, b, hne, u, v, hu, hv, huv⟩
    rcases huv with ⟨h, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · cases h
    · exact hne (Subtype.ext (hu.symm.trans
        ((by decide : errNonIsolCol 2 = errNonIsolCol 4).trans hv)))
    · exact hne (Subtype.ext (hu.symm.trans
        ((by decide : errNonIsolCol 3 = errNonIsolCol 5).trans hv)))
    · cases h
    · cases h
  have h01_H : H.Adj (pair 2).1 (pair 4).1 1 :=
    ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 2, 4, rfl, rfl,
      Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hadj1_01 : (intermProd H K).Adj (pair 0) (pair 1) 1 := Or.inl ⟨h01_H, h1nK, rfl⟩
  have hadj1_24 : (intermProd H K).Adj (pair 2) (pair 4) 1 := Or.inl ⟨h01_H, h1nK, rfl⟩
  have hadj1_35 : (intermProd H K).Adj (pair 3) (pair 5) 1 := Or.inl ⟨h01_H, h1nK, rfl⟩
  have hZ_vrsp : Z ⊆ vrspSet H K := by
    refine subset_vrspSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
    · by_cases hv6 : v = 6
      · subst hv6; exfalso
        obtain ⟨q, hbox⟩ := hbox
        rw [cartesianProd_hasEdge_iff] at hbox
        rcases hbox with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩
        · have hy6 : y = 6 := errNonIsolRow_eq_two hy
          subst hy6
          rcases hxy with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
            simp at h
        · have hy6 : y = 6 := errNonIsolCol_eq_three hy
          subst hy6
          rcases hxy with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
            simp at h
      · by_cases hv7 : v = 7
        · subst hv7
          have h07 : errNonIsolG.Adj 0 7 3 := Or.inr (Or.inr (Or.inr ⟨rfl, by decide, rfl⟩))
          exact ⟨pair 0, ⟨0, rfl⟩, 3, Or.inr (Or.inr
            ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 7, rfl, rfl, h07⟩,
             ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 7, rfl, rfl, h07⟩⟩)⟩
        · have hv_lt : v.1 < 6 := errNonIsol_lt6_of_ne hv6 hv7
          obtain ⟨hne_r, hne_c⟩ := errNonIsol_ne_6 hv_lt
          have h6v : errNonIsolG.Adj 6 v 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv_lt⟩))
          exact ⟨pair 6, ⟨6, rfl⟩, 2, Or.inr (Or.inr
            ⟨⟨fun h ↦ hne_r (congrArg Subtype.val h), 6, v, rfl, rfl, h6v⟩,
             ⟨fun h ↦ hne_c (congrArg Subtype.val h), 6, v, rfl, rfl, h6v⟩⟩)⟩
    · by_cases hv7 : v = 7
      · subst hv7; exfalso
        obtain ⟨q, hbox⟩ := hbox
        rw [cartesianProd_hasEdge_iff] at hbox
        rcases hbox with ⟨⟨l, -, x, y, hx, -, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, hx, -, hxy⟩⟩
        · have hx7 : x = 7 := errNonIsolRow_eq_three hx
          subst hx7
          rcases hxy with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
            simp at h
        · have hx7 : x = 7 := errNonIsolCol_eq_four hx
          subst hx7
          rcases hxy with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
            simp at h
      · by_cases hv6 : v = 6
        · subst hv6
          have h60 : errNonIsolG.Adj 6 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩))
          exact ⟨pair 0, ⟨0, rfl⟩, 2, Or.inr (Or.inr
            ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 6, 0, rfl, rfl, h60⟩,
             ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 6, 0, rfl, rfl, h60⟩⟩)⟩
        · have hv_lt : v.1 < 6 := errNonIsol_lt6_of_ne hv6 hv7
          obtain ⟨hne_r, hne_c⟩ := errNonIsol_ne_7 hv_lt
          have hv7_adj : errNonIsolG.Adj v 7 3 := Or.inr (Or.inr (Or.inr ⟨rfl, hv_lt, rfl⟩))
          exact ⟨pair 7, ⟨7, rfl⟩, 3, Or.inr (Or.inr
            ⟨⟨fun h ↦ hne_r (congrArg Subtype.val h), v, 7, rfl, rfl, hv7_adj⟩,
             ⟨fun h ↦ hne_c (congrArg Subtype.val h), v, 7, rfl, rfl, hv7_adj⟩⟩)⟩
  have hG_cnt1 : {e : errNonIsolG.arcSet | e.1.2.2 = 1}.ncard ≤ 2 := by
    let eA : errNonIsolG.arcSet := ⟨(2, 4, 1), Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
    let eB : errNonIsolG.arcSet := ⟨(3, 5, 1), Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩
    have hsub : {e : errNonIsolG.arcSet | e.1.2.2 = 1} ⊆ {eA, eB} := by
      rintro ⟨⟨u, v, l⟩, huv⟩ hl
      change l = 1 at hl
      subst hl
      rcases huv with ⟨h, -⟩ | ⟨-, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · cases h
      · exact Or.inl (Subtype.ext (Prod.ext hu (Prod.ext hv rfl)))
      · exact Or.inr (Subtype.ext (Prod.ext hu (Prod.ext hv rfl)))
      all_goals cases h
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hthree : ∀ (S : Set (Set.range errNonIsolRow × Set.range errNonIsolCol)),
      Z ⊆ S → 3 ≤ {e : ((intermProd H K).induce S).arcSet | e.1.2.2 = 1}.ncard := by
    intro S hZS
    let f1 : ((intermProd H K).induce S).arcSet :=
      ⟨(⟨pair 0, hZS ⟨0, rfl⟩⟩, ⟨pair 1, hZS ⟨1, rfl⟩⟩, 1), hadj1_01⟩
    let f2 : ((intermProd H K).induce S).arcSet :=
      ⟨(⟨pair 2, hZS ⟨2, rfl⟩⟩, ⟨pair 4, hZS ⟨4, rfl⟩⟩, 1), hadj1_24⟩
    let f3 : ((intermProd H K).induce S).arcSet :=
      ⟨(⟨pair 3, hZS ⟨3, rfl⟩⟩, ⟨pair 5, hZS ⟨5, rfl⟩⟩, 1), hadj1_35⟩
    have h12 : f1 ≠ f2 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.1.2.1) h
      simp [f1, f2, pair, errNonIsolCol, errNonIsolCoord] at h'
    have h13 : f1 ≠ f3 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.1.2.1) h
      simp [f1, f3, pair, errNonIsolCol, errNonIsolCoord] at h'
    have h23 : f2 ≠ f3 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.1.2.1) h
      simp [f2, f3, pair, errNonIsolCol, errNonIsolCoord] at h'
    have hsub : ({f1, f2, f3} : Set ((intermProd H K).induce S).arcSet) ⊆
        {e | e.1.2.2 = 1} := by
      rintro e (rfl | rfl | rfl) <;> rfl
    have : Finite S := Subtype.finite
    have hc3 : ({f1, f2, f3} : Set ((intermProd H K).induce S).arcSet).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
    exact hc3.symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  refine ⟨hacyc, hconn, hno_iso, errNonIsolBlock_maximal, hbip_src, hbip_snk,
    ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · let ψ := intermProdCongr hrowIso hcolIso
    let Zs := Set.range fun v : Fin 8 ↦
      (Quotient.mk (overlapSetoid rowSlices) v, Quotient.mk (overlapSetoid colSlices) v)
    have hpair : ∀ v : Fin 8,
        ψ.toEquiv (Quotient.mk (overlapSetoid rowSlices) v,
          Quotient.mk (overlapSetoid colSlices) v) = pair v := fun v ↦ by
      simp only [ψ, intermProdCongr_apply, hrowIso, hcolIso, contractSeqIsoCoordQuotient_apply]
      rfl
    have himg : ψ.toEquiv '' Zs = Z := by
      ext p
      simp only [Set.mem_image, Zs, Z, Set.mem_range]
      constructor
      · rintro ⟨q, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (hpair v).symm⟩
      · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, hpair v⟩
    let eZ : Zs ≃ Z :=
      { toFun := fun p ↦ ⟨ψ.toEquiv p.1, himg ▸ ⟨p.1, p.2, rfl⟩⟩
        invFun := fun q ↦ ⟨ψ.toEquiv.symm q.1, by
          have hq : q.1 ∈ ψ.toEquiv '' Zs := himg.symm ▸ q.2
          obtain ⟨x, hx, hxeq⟩ := hq
          exact (ψ.toEquiv.symm_apply_eq.mpr hxeq.symm) ▸ hx⟩
        left_inv := fun p ↦ Subtype.ext (ψ.toEquiv.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (ψ.toEquiv.apply_symm_apply q.1) }
    let φZ : Iso ((intermProd (errNonIsolG.contractSeq rowSlices)
        (errNonIsolG.contractSeq colSlices)).induce Zs) ((intermProd H K).induce Z) :=
      { toEquiv := eZ
        map_adj_iff := fun u v l ↦ by
          simp only [LabelledDigraph.induce_adj, eZ]
          exact ψ.map_adj_iff u.1 v.1 l }
    have hcnt := iso_arc_label_ncard_eq_mat (φ.trans φZ) 1
    have h3 := hthree Z Subset.rfl
    exact absurd ((h3.trans_eq hcnt.symm).trans hG_cnt1) (by decide)
  · have hcnt := iso_arc_label_ncard_eq_mat (φ.trans (vrspInCongr hrowIso hcolIso)) 1
    have h3 := hthree (vrspInSet H K) (hZ_vrsp.trans (vrspSet_subset_vrspInSet H K))
    exact absurd ((h3.trans_eq hcnt.symm).trans hG_cnt1) (by decide)
  · have hcnt := iso_arc_label_ncard_eq_mat (φ.trans (vrspCongr hrowIso hcolIso)) 1
    have h3 := hthree (vrspSet H K) hZ_vrsp
    exact absurd ((h3.trans_eq hcnt.symm).trans hG_cnt1) (by decide)

end NonIsolatedBlockErratum

end Papers.arxiv_2105_10828
