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

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.HalfPlane
public import Papers.arxiv_2108_12879.RingBlowupCount
public import Papers.arxiv_2108_12879.RingBlowupDrawing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith

/-!
# Outer-Face Planarity and Full Ring-Blowup Reduction (Lemma 9)

This module completes **Lemma 9** (`lem: ringblow` in `per-hadw.tex`):

1. `rbReductGraph_isOuterPlane`: proves `IsOuterPlaneGraph (rbReductGraph A) (rbBoundaryVerts ...)`
   from `rbReductGraph_isPlanarDrawing` and `rbReductGraph_boundary_adj` via
   `isOuterPlaneGraph_of_halfPlane_drawing`.
2. `isSignedRingBlowup_ringBlowupTable`: embeds `ringBlowupTable A` into the blowup of
   `rbReductGraph A` along `rbBoundaryVerts A hne` with no `-1` edge incident to any blowup vertex.
3. `lemma_ringBlowup_general` and `lemma_ringBlowup`: packages **Lemma 9** both for arbitrary
   unweighted graphs and as a polynomial-time metric reduction from `3`-regular graphs to
   `±1`-weighted ring blowups.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Complex Set Cslib.Complexity Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Outer-Face Planarity and Blowup Embedding of `ringBlowupTable` -/

section BlowupEmbedding

/-- The reduct graph `rbReductGraph A` is an outer-face plane graph with boundary
`rbBoundaryVerts A hne`. -/
theorem rbReductGraph_isOuterPlane (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false) :
    IsOuterPlaneGraph (rbReductGraph A) (rbBoundaryVerts A hne) :=
  isOuterPlaneGraph_of_halfPlane_drawing Subtype.val
    (rbReductGraph_isPlanarDrawing A hne)
    (fun _ hw ↦ rbBoundaryVerts_im A hne hw)
    (rbBoundaryVerts_mono A hne)
    (rbIntVert_im_neg A hne)
    (fun _ _ hadj hw₁ hw₂ ↦ rbReductGraph_boundary_adj A hne hw₁ hw₂ hadj)

/-- Predicate identifying the leg-top twin vertices (`isLegTop = true`) among vertices of
`replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)`. -/
private def rbIsLegTopVert (A : UnweightedGraph)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) : Bool :=
  match v with
  | Sum.inl a =>
    if h : a.1 < A.length then false
    else
      ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'(by
        have := a.2; simp only [rbVertCount_eq] at this; omega)).2
  | Sum.inr _ => false

/-- Every leg-top vertex maps under `rbPt A` into `rbBoundaryVerts A hne`. -/
private theorem rbPt_mem_boundary_of_isLegTop (A : UnweightedGraph)
    (hne : (edgeListRaw A).isEmpty = false)
    {v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6}
    (h : rbIsLegTopVert A v = true) :
    (⟨rbPt A v, ⟨v, rfl⟩⟩ : Set.range (rbPt A)) ∈ rbBoundaryVerts A hne := by
  rw [mem_rbBoundaryVerts_iff, ← rbPt_im_eq_zero_iff_mem_boundary A hne v]
  cases v with
  | inr _ => simp [rbIsLegTopVert] at h
  | inl a =>
    by_cases ha : a.1 < A.length
    · simp [rbIsLegTopVert, ha] at h
    · have hidx : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
        have := a.2; simp only [rbVertCount_eq] at this; omega
      have htop : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'hidx).2 = true := by
        simpa [rbIsLegTopVert, ha] using h
      have hd0 := rbAllInternals_d_eq_zero_of_isLegTop A (List.getElem_mem hidx) htop
      simp only [rbPt_inl, ha, ↓reduceDIte, hd0, Nat.cast_zero, neg_zero]

/-- Explicit subgraph embedding of `replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)`
into `blowupGraph (rbReductGraph A) {w | w ∈ rbBoundaryVerts A hne}`: leg-top vertices map to the
second clone `Sum.inr`, all other vertices map to `Sum.inl`. -/
private noncomputable def rbEmbedFun (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) :
    BlowupVert {w : Set.range (rbPt A) | w ∈ rbBoundaryVerts A hne} :=
  if h : rbIsLegTopVert A v = true then
    Sum.inr ⟨⟨rbPt A v, ⟨v, rfl⟩⟩, rbPt_mem_boundary_of_isLegTop A hne h⟩
  else
    Sum.inl ⟨rbPt A v, ⟨v, rfl⟩⟩

private theorem blowupProj_rbEmbedFun (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false)
    (v : Fin (rbVertCount A) ⊕ Fin (rbCrossingsFin A).length × Fin 6) :
    blowupProj (rbEmbedFun A hne v) = ⟨rbPt A v, ⟨v, rfl⟩⟩ := by
  unfold rbEmbedFun
  split_ifs <;> rfl

private theorem rbEmbedFun_injective (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false) :
    Function.Injective (rbEmbedFun A hne) := by
  intro u v huv
  have hpt : rbPt A u = rbPt A v := by
    have := congrArg (fun x ↦ (blowupProj x).1) huv
    simpa only [blowupProj_rbEmbedFun] using this
  have hlt_top : rbIsLegTopVert A u = rbIsLegTopVert A v := by
    unfold rbEmbedFun at huv
    split_ifs at huv with hu hv hv
    · rw [hu, hv]
    · simp only [Bool.eq_false_iff.mpr hu, Bool.eq_false_iff.mpr hv]
  rcases (rbPt_im_eq_zero_iff A hne u).2 with him0 | him96
  · -- Both lie on `im = 0`, so both are `Sum.inl` internal waypoints with identical `RBTag`!
    have him0_v : (rbPt A v).im = 0 := hpt ▸ him0
    have hE_pos : 0 < (edgeListRaw A).length := by
      cases h : edgeListRaw A with
      | nil => simp [h] at hne
      | cons _ _ => simp
    cases u with
    | inr ip => exact absurd him0 (ne_of_lt (rbPt_inr_im_neg A hne ip.1 ip.2))
    | inl a =>
      cases v with
      | inr jq => exact absurd him0_v (ne_of_lt (rbPt_inr_im_neg A hne jq.1 jq.2))
      | inl b =>
        have ha_not : ¬ a.1 < A.length := by
          intro ha; simp only [rbPt_inl, ha, ↓reduceDIte] at him0
          have : (0 : ℝ) < (rbDBot (edgeListRaw A).length : ℝ) := by
            exact_mod_cast (by simp only [rbDBot_eq]; omega : 0 < rbDBot (edgeListRaw A).length)
          linarith
        have hb_not : ¬ b.1 < A.length := by
          intro hb; simp only [rbPt_inl, hb, ↓reduceDIte] at him0_v
          have : (0 : ℝ) < (rbDBot (edgeListRaw A).length : ℝ) := by
            exact_mod_cast (by simp only [rbDBot_eq]; omega : 0 < rbDBot (edgeListRaw A).length)
          linarith
        have ha_idx : a.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
          have := a.2; simp only [rbVertCount_eq] at this; omega
        have hb_idx : b.1 - A.length < (rbAllInternals A.length (edgeListRaw A)).length := by
          have := b.2; simp only [rbVertCount_eq] at this; omega
        simp only [rbPt_inl, ha_not, hb_not, ↓reduceDIte] at hpt
        simp only [rbIsLegTopVert, ha_not, hb_not, ↓reduceDIte] at hlt_top
        have hx_eq : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'ha_idx).1.1 =
            ((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hb_idx).1.1 := by
          have hre := congrArg Complex.re hpt; dsimp only at hre; exact_mod_cast hre
        have hd_eq : ((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'ha_idx).1.2 =
            ((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hb_idx).1.2 := by
          have him := congrArg Complex.im hpt; dsimp only at him
          exact_mod_cast (by linarith :
            (((rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'ha_idx).1.2 : ℝ) =
              (((rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hb_idx).1.2 : ℝ))
        have htag : (rbAllInternals A.length (edgeListRaw A))[a.1 - A.length]'ha_idx =
            (rbAllInternals A.length (edgeListRaw A))[b.1 - A.length]'hb_idx :=
          Prod.ext (Prod.ext hx_eq hd_eq) hlt_top
        have hsub_eq : a.1 - A.length = b.1 - A.length :=
          (List.Nodup.getElem_inj_iff (rbAllInternals_nodup A)).mp htag
        exact congrArg Sum.inl (Fin.ext (by omega))
  · exact rbPt_inj_of_im_neg A hne (by linarith) hpt

private noncomputable def rbEmbed (A : UnweightedGraph) (hne : (edgeListRaw A).isEmpty = false) :
    (replaceCrossingsGraph (rbSubdivGraph A) (rbCrossingsFin A)).Copy
      (blowupGraph (rbReductGraph A) {w | w ∈ rbBoundaryVerts A hne}) where
  toHom :=
    { toFun := rbEmbedFun A hne
      map_rel' := by
        intro u v hadj
        rw [blowupGraph_adj, blowupProj_rbEmbedFun, blowupProj_rbEmbedFun]
        refine ⟨fun h ↦ hadj.ne (rbEmbedFun_injective A hne h), ?_⟩
        by_cases hpt : rbPt A u = rbPt A v
        · exact Or.inl (Subtype.ext hpt)
        · exact Or.inr ⟨fun h ↦ hpt (congrArg Subtype.val h), u, v, hadj, rfl, rfl⟩ }
  injective' := rbEmbedFun_injective A hne

/-- **Ring-Blowup Structure (Lemma 9, Structural Half)**: for every unweighted graph `A`,
`ringBlowupTable A` is a `±1`-weighted ring blowup with no `-1` edge incident to any blowup
vertex. -/
theorem isSignedRingBlowup_ringBlowupTable (A : UnweightedGraph) :
    IsSignedRingBlowup (ringBlowupTable A) := by
  simp only [ringBlowupTable_eq]
  by_cases hem : (edgeListRaw A).isEmpty = true
  · -- Empty edge list: `ringBlowupTable A` is the all-zero `n × n` table, an edgeless graph.
    simp only [hem, ↓reduceIte]
    let Z : SignedGraph :=
      (List.range A.length).map fun _ ↦ (List.range A.length).map fun _ ↦ (0 : ℤ)
    have hZlen : Z.length = A.length := by simp [Z]
    have hZentry : ∀ i j : Fin Z.length, signedEntry Z i j = 0 := by
      intro i j
      simp only [signedEntry_eq]
      have hi : i.1 < A.length := by omega
      have hj : j.1 < A.length := by omega
      simp [Z, hi, hj]
    refine ⟨fun i j ↦ Or.inl (hZentry i j), Fin Z.length, inferInstance, ⊥, [],
      ⟨⟨Sum.inl, fun {a b} hadj ↦ ?_⟩, Sum.inl_injective⟩, ?_, fun i j hij ↦ ?_⟩
    · exfalso; exact hadj.2 (hZentry a b)
    · -- `IsOuterPlaneGraph (⊥ : SimpleGraph (Fin Z.length)) []`
      refine isOuterPlaneGraph_of_halfPlane_drawing (G := (⊥ : SimpleGraph (Fin Z.length)))
        (B := []) (fun i : Fin Z.length ↦ ⟨(i.1 : ℝ), -1⟩)
        ((SimpleGraph.isPlanarDrawing_iff).mpr
          ⟨fun i j h ↦ Fin.ext (by
              have hre := congrArg Complex.re h; dsimp only at hre; exact_mod_cast hre),
           fun {u v} h ↦ False.elim h,
           fun {u v} h ↦ False.elim h,
           fun {u v} h ↦ False.elim h,
           fun {u v _ _} h ↦ False.elim h⟩)
        (fun _ h ↦ by simp at h)
        (fun i _ ↦ Fin.elim0 (i.cast (by simp)))
        (fun _ _ ↦ by norm_num)
        (fun _ _ h ↦ False.elim h)
    · rw [hZentry i j] at hij; omega
  · have hne : (edgeListRaw A).isEmpty = false := Bool.eq_false_iff.mpr hem
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine isSignedRingBlowup_buildSignedTable
      (H := rbSubdivGraph A) (C := rbCrossingsFin A)
      (rbSubdivGraph_adj_iff A)
      (rbCrossingsFin_length A)
      (fun i ↦ rbCrossingsFin_coords A hne i)
      (rbReductGraph_isOuterPlane A hne)
      (rbEmbed A hne)
      (fun i ↦ ⟨?_, ?_⟩)
    · intro hmem
      simp only [isBlowupVert_iff] at hmem
      change blowupProj (rbEmbedFun A hne (Sum.inr (i, 4))) ∈ rbBoundaryVerts A hne at hmem
      rw [blowupProj_rbEmbedFun] at hmem
      have him0 := rbBoundaryVerts_im A hne hmem
      have him_neg := rbPt_inr_im_neg A hne i 4
      linarith
    · intro hmem
      simp only [isBlowupVert_iff] at hmem
      change blowupProj (rbEmbedFun A hne (Sum.inr (i, 5))) ∈ rbBoundaryVerts A hne at hmem
      rw [blowupProj_rbEmbedFun] at hmem
      have him0 := rbBoundaryVerts_im A hne hmem
      have him_neg := rbPt_inr_im_neg A hne i 5
      linarith

end BlowupEmbedding

/-! ### 2. Lemma 9 (`lem: ringblow`): Reduction to `±1`-Weighted Ring Blowups -/

section LemmaNine

/-- **Lemma 9** (`lem: ringblow`, general-graph form): `ringBlowupTable` maps every unweighted
graph `A` in polynomial time (`computableInPolyTime_ringBlowupTable`) to a `±1`-weighted ring
blowup with no `-1` edge incident to any blowup vertex and with identical `#PerfMatch`. -/
theorem lemma_ringBlowup_general (A : UnweightedGraph) :
    IsSignedRingBlowup (ringBlowupTable A) ∧
      perfMatchSignedTable (ringBlowupTable A) = (perfMatchTable A : ℤ) :=
  ⟨isSignedRingBlowup_ringBlowupTable A, perfMatchSignedTable_ringBlowupTable A⟩

/-- Restriction of `ringBlowupTable` from `3`-regular graphs to `SignedRingBlowupGraph`. -/
@[expose]
def ringBlowupOfThreeRegular (G : ThreeRegularGraph) : SignedRingBlowupGraph :=
  ⟨ringBlowupTable G.1, isSignedRingBlowup_ringBlowupTable G.1⟩

/-- Polynomial-time computability of `ringBlowupOfThreeRegular`. -/
theorem computableInPolyTime_ringBlowupOfThreeRegular :
    ComputableInPolyTime ringBlowupOfThreeRegular
      encThreeRegularGraph encSignedRingBlowupGraph :=
  (computableInPolyTime_ringBlowupTable.comp
    ((ComputableInPolyTime.id' (encIn := encThreeRegularGraph)).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl

/-- **Lemma 9** (`lem: ringblow`, metric-reduction form): counting perfect matchings in unweighted
`3`-regular graphs reduces by a polynomial-time metric reduction (in fact, parsimoniously) to
counting perfect matchings in `±1`-weighted ring blowups with no `-1` edges incident to blowup
vertices. -/
theorem lemma_ringBlowup :
    MetricReducible encThreeRegularGraph encSignedRingBlowupGraph encNat encNat
      (fun G ↦ perfMatchTable G.1) (fun A ↦ (perfMatchSignedTable A.1).toNat) :=
  ⟨ringBlowupOfThreeRegular, Prod.snd,
    computableInPolyTime_ringBlowupOfThreeRegular,
    ComputableInPolyTime.snd encThreeRegularGraph encNat,
    fun G ↦ by
      simp only [ringBlowupOfThreeRegular, perfMatchSignedTable_ringBlowupTable G.1,
        Int.toNat_natCast]⟩

end LemmaNine

end Papers.arxiv_2108_12879
