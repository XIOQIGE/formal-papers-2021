module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Alberto Ravagnani, "The
   Curious Case of the Diamond Network", arXiv:2107.02144 (v1),
   https://arxiv.org/abs/2107.02144. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02144.DiamondNetwork
public import Papers.arxiv_2107_02144.TwoLevelAchievability

/-!
# The Mirrored Diamond Network and Two-Level Converse Failure

This module formalizes Section V of Allison Beemer and Alberto Ravagnani,
*"The Curious Case of the Diamond Network"* (`arXiv:2107.02144v1`), together with the Section VI
comparison of damming vertices in the Diamond and Mirrored Diamond Networks and a concrete
non-damming two-level network witness, on canonical `InformationTheory.AdversarialNetwork` and
`InformationTheory.RestrictedAdversary` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_02144.three_le_hammingDist_of_isUnambiguous_diamondNetwork`:
  minimum Hamming distance at least `3` for unambiguous outer codes on `(D, A_D)`.
- `Papers.arxiv_2107_02144.mirroredDiamondNetwork`,
  `Papers.arxiv_2107_02144.mirroredDiamondNetwork_isSingleSource`,
  `Papers.arxiv_2107_02144.mirroredDiamondAdversary`:
  the 4-vertex, 6-edge Mirrored Diamond Network `(S, A_S)` with adversary `A_S` corrupting at
  most `1` of `{0, 1, 2, 3}` (`{e₁, e₂, e₃, e₄}`).
- `Papers.arxiv_2107_02144.mirroredDiamondForwardCut`,
  `Papers.arxiv_2107_02144.mirroredDiamondCut`,
  `Papers.arxiv_2107_02144.oneShotCapacity_mirroredDiamondNetwork_le_one`:
  the forward vertex cut `W = {S, V₁}` with antichain cut-set `{2, 3, 4}` (`{e₃, e₄, e₅}`) of
  Singleton cut value `1`, giving `C₁(S, A_S) ≤ 1`.
- `Papers.arxiv_2107_02144.mirroredDiamondAchievNetCode`,
  `Papers.arxiv_2107_02144.mirroredDiamondAchievOuterCode`,
  `Papers.arxiv_2107_02144.mirroredDiamondAchievDecode`,
  `Papers.arxiv_2107_02144.mirroredDiamondAchievOuterCode_isUnambiguous`,
  `Papers.arxiv_2107_02144.maxCodeCard_mirroredDiamondNetwork`,
  `Papers.arxiv_2107_02144.oneShotCapacity_mirroredDiamondNetwork`:
  the four-times repetition achievability scheme with alarm symbol `star : A`, establishing
  `C₁(S, A_S) = 1` (Proposition V.1, ``).
- `Papers.arxiv_2107_02144.diamondNetwork_isTwoLevelNetwork`,
  `Papers.arxiv_2107_02144.diamondNetwork_isDamming_V2`,
  `Papers.arxiv_2107_02144.mirroredDiamondNetwork_isTwoLevelNetwork`,
  `Papers.arxiv_2107_02144.mirroredDiamondNetwork_isDamming`,
  `Papers.arxiv_2107_02144.mirroredDiamondNetwork_forall_intermediate_isDamming`,
  `Papers.arxiv_2107_02144.mirroredDiamondNetwork_twoLevelCutSetBound`,
  `Papers.arxiv_2107_02144.mirroredDiamondNetwork_achieves_cutSetBound_with_all_damming`:
  damming vertices in the Diamond and Mirrored Diamond Networks and failure of the converse of
  Theorem VI.4.
- `Papers.arxiv_2107_02144.nonDammingExampleNetwork`,
  `Papers.arxiv_2107_02144.nonDammingExampleAdversary`,
  `Papers.arxiv_2107_02144.oneShotCapacity_nonDammingExampleNetwork_zmod5`:
  a concrete non-damming two-level network instantiating Theorem VI.4 over `ZMod 5`.

## Source correspondence

- Section IV (``, `BR.tex` line 430): minimum Hamming distance `3` on `D`.
- Section V (``, `BR.tex` lines 506–562): Figure 3
  (``) and Proposition V.1 (``).
- Section VI (``, `BR.tex` lines 651, 673–674): damming vertices of the
  Diamond and Mirrored Diamond Networks and failure of the converse of Theorem VI.4.
-/

public section

namespace Papers.arxiv_2107_02144

open InformationTheory DirectedMultigraph
open scoped BigOperators

/-! ### Minimum Hamming Distance 3 on the Diamond Network -/

/-- Any unambiguous outer code `C` on `(diamondNetwork, diamondAdversary, F)` has minimum Hamming
distance at least `3`: for all `x, y ∈ C` with `x ≠ y`, `3 ≤ hammingDist x y`. -/
theorem three_le_hammingDist_of_isUnambiguous_diamondNetwork
    {A : Type*} [Nonempty A] [DecidableEq A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _))
    {x y : diamondNetwork.graph.outEdges diamondNetwork.source → A}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    3 ≤ hammingDist x y := by
  rw [hammingDist_eq_three_of_isUnambiguous_diamondNetwork hC hx hy hne]

/-! ### Section V: The Mirrored Diamond Network and Singleton Cut-Set Bound -/

/-- Source vertex map for the 6 edges of the Mirrored Diamond Network `S`:
`e₁ = 0 : S → V₁`, `e₂ = 1 : S → V₁`, `e₃ = 2 : S → V₂`, `e₄ = 3 : S → V₂`,
`e₅ = 4 : V₁ → T`, `e₆ = 5 : V₂ → T`. -/
def mirroredDiamondSrc : Fin 6 → Node4
  | 0 => .S | 1 => .S | 2 => .S | 3 => .S | 4 => .V1 | 5 => .V2

/-- Destination vertex map for the 6 edges of the Mirrored Diamond Network `S`. -/
def mirroredDiamondDst : Fin 6 → Node4
  | 0 => .V1 | 1 => .V1 | 2 => .V2 | 3 => .V2 | 4 => .T | 5 => .T

/-- The 4-vertex, 6-edge Mirrored Diamond Network `S = (G, S, {T})` (Figure 3). -/
def mirroredDiamondNetwork : AdversarialNetwork Node4 (Fin 6) where
  graph := ⟨mirroredDiamondSrc, mirroredDiamondDst⟩
  source := .S
  terminals := {.T}

theorem mirroredDiamondNetwork_isAcyclic : mirroredDiamondNetwork.graph.IsAcyclic :=
  isAcyclic_of_level Node4.level (by decide)

theorem mirroredDiamondNetwork_isSingleSource : IsSingleSourceNetwork mirroredDiamondNetwork := by
  rw [isSingleSourceNetwork_def]
  refine ⟨mirroredDiamondNetwork_isAcyclic, ⟨.T, by decide⟩, by decide, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact (ReachesIn.single (Finset.mem_univ (0 : Fin 6))).trans
      (ReachesIn.single (Finset.mem_univ (4 : Fin 6)))
  · intro v hvS hvT
    cases v with
    | S => exact (hvS rfl).elim
    | V1 => exact ⟨ReachesIn.single (Finset.mem_univ (0 : Fin 6)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (4 : Fin 6))⟩⟩
    | V2 => exact ⟨ReachesIn.single (Finset.mem_univ (2 : Fin 6)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (5 : Fin 6))⟩⟩
    | T => exact (hvT (by decide)).elim

/-- The Mirrored Diamond Network adversary `A_S`, capable of corrupting at most `1` of the `4`
dashed outgoing edges `{0, 1, 2, 3}` (`{e₁, e₂, e₃, e₄}`) of the source `S`. -/
def mirroredDiamondAdversary : RestrictedAdversary (Fin 6) :=
  { vulnerable := {0, 1, 2, 3}, budget := 1 }

/-- Forward vertex cut `W = {S, V₁}` separating `S` from `T` in `mirroredDiamondNetwork`, with
cut edge set `∂⁺W = {2, 3, 4}` (`{e₃, e₄, e₅}`). -/
def mirroredDiamondForwardCut : Finset Node4 := {.S, .V1}

theorem mirroredDiamondForwardCut_isForwardCut :
    mirroredDiamondNetwork.graph.IsForwardCut mirroredDiamondNetwork.source .T
      mirroredDiamondForwardCut := by
  rw [isForwardCut_iff]
  refine ⟨by decide, by decide, ?_⟩
  intro e he
  fin_cases e <;> revert he <;> decide

@[simp] theorem mirroredDiamondForwardCut_edges :
    mirroredDiamondNetwork.graph.forwardCutEdges mirroredDiamondForwardCut = {2, 3, 4} := by
  ext e
  rw [mirroredDiamondNetwork.graph.mem_forwardCutEdges]
  fin_cases e <;> decide

/-- The antichain edge-cut `E' = {2, 3, 4}` (`{e₃, e₄, e₅}`) of `mirroredDiamondNetwork`. -/
def mirroredDiamondCut : Finset (Fin 6) := {2, 3, 4}

theorem mirroredDiamondCut_isEdgeCut :
    IsEdgeCut mirroredDiamondNetwork .T mirroredDiamondCut := by
  have h : mirroredDiamondCut =
      mirroredDiamondNetwork.graph.forwardCutEdges mirroredDiamondForwardCut := by
    rw [mirroredDiamondForwardCut_edges]; rfl
  rw [h]
  exact isEdgeCut_of_isForwardCut mirroredDiamondForwardCut_isForwardCut

@[simp] theorem singletonCutValue_mirroredDiamondCut :
    singletonCutValue mirroredDiamondAdversary mirroredDiamondCut = 1 := by
  rw [singletonCutValue_def]
  decide

/-- Any unambiguous outer code `C` on `(mirroredDiamondNetwork, mirroredDiamondAdversary, F)` has
cardinality at most `|A|`. -/
theorem card_le_card_of_isUnambiguous_mirroredDiamondNetwork {A : Type*} [Fintype A] [Nonempty A]
    {F : mirroredDiamondNetwork.NetworkCode A}
    {C : Finset (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A)}
    (hC : mirroredDiamondNetwork.IsUnambiguousCode mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic F (C : Set _)) :
    C.card ≤ Fintype.card A := by
  have hle := mirroredDiamondNetwork.card_le_pow_forwardCut mirroredDiamondAdversary A
    mirroredDiamondNetwork_isAcyclic (by decide) mirroredDiamondForwardCut_isForwardCut hC
  rw [mirroredDiamondForwardCut_edges] at hle
  have h1 : (({2, 3, 4} : Finset (Fin 6)) \ mirroredDiamondAdversary.vulnerable).card = 1 := by
    decide
  have h2 : (({2, 3, 4} : Finset (Fin 6)) ∩ mirroredDiamondAdversary.vulnerable).card = 2 := by
    decide
  have hb : mirroredDiamondAdversary.budget = 1 := rfl
  rw [h1, h2, hb] at hle
  simpa using hle

/-- For any finite alphabet `A` with `|A| ≥ 2`, `maxCodeCard ≤ |A|` for the Mirrored Diamond
Network `(S, A_S)`. -/
theorem maxCodeCard_mirroredDiamondNetwork_le_card (A : Type*) [Fintype A] [Nonempty A] :
    mirroredDiamondNetwork.maxCodeCard mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic ≤ Fintype.card A := by
  rcases mirroredDiamondNetwork.exists_isUnambiguousCode_card_eq_maxCodeCard
    mirroredDiamondAdversary A mirroredDiamondNetwork_isAcyclic with ⟨F, C, _, hcard, hC⟩
  rw [← hcard]
  exact card_le_card_of_isUnambiguous_mirroredDiamondNetwork hC

/-- **Singleton Cut-Set Bound for the Mirrored Diamond Network**:
for any finite alphabet `A` with `|A| ≥ 2`, `C₁(S, A_S) ≤ 1`. -/
theorem oneShotCapacity_mirroredDiamondNetwork_le_one (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    mirroredDiamondNetwork.oneShotCapacity mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic ≤ 1 := by
  have hle := mirroredDiamondNetwork.singleton_cut_set_bound mirroredDiamondAdversary A
    mirroredDiamondNetwork_isAcyclic hA (T := .T) (by decide)
    mirroredDiamondForwardCut_isForwardCut
  rw [mirroredDiamondForwardCut_edges] at hle
  have h1 : (({2, 3, 4} : Finset (Fin 6)) \ mirroredDiamondAdversary.vulnerable).card = 1 := by
    decide
  have h2 : (({2, 3, 4} : Finset (Fin 6)) ∩ mirroredDiamondAdversary.vulnerable).card = 2 := by
    decide
  have hb : mirroredDiamondAdversary.budget = 1 := rfl
  rw [h1, h2, hb] at hle
  norm_num at hle
  exact hle

/-! ### Explicit evaluation of `mirroredDiamondNetwork` on edges and at terminal `T` -/

/-- The processing function `F_{V₁} : A → A → A` at intermediate vertex `V₁` (`in(V₁) = {0, 1}`,
`out(V₁) = {4}`) induced by a network code `F` on `mirroredDiamondNetwork`. -/
def mirroredDiamondFV1 {A : Type*} (F : mirroredDiamondNetwork.NetworkCode A) (a₁ a₂ : A) : A :=
  F .V1 (by decide) (by decide) (fun e ↦ if e.1 = 0 then a₁ else a₂) ⟨4, by decide⟩

/-- The processing function `F_{V₂} : A → A → A` at intermediate vertex `V₂` (`in(V₂) = {2, 3}`,
`out(V₂) = {5}`) induced by a network code `F` on `mirroredDiamondNetwork`. -/
def mirroredDiamondFV2 {A : Type*} (F : mirroredDiamondNetwork.NetworkCode A) (a₁ a₂ : A) : A :=
  F .V2 (by decide) (by decide) (fun e ↦ if e.1 = 2 then a₁ else a₂) ⟨5, by decide⟩

private def mdE0 : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source :=
  ⟨0, by decide⟩
private def mdE1 : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source :=
  ⟨1, by decide⟩
private def mdE2 : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source :=
  ⟨2, by decide⟩
private def mdE3 : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source :=
  ⟨3, by decide⟩
private def mdE4 : mirroredDiamondNetwork.graph.inEdges .T := ⟨4, by decide⟩
private def mdE5 : mirroredDiamondNetwork.graph.inEdges .T := ⟨5, by decide⟩

private theorem evalOut_md_outS {A : Type*} [Nonempty A] (F : mirroredDiamondNetwork.NetworkCode A)
    (x : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A)
    (err : Fin 6 → Option A)
    {i : Fin 6} (hi : i ∈ mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) :
    mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic F
      (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) x err i =
      match err i with | some a => a | none => x ⟨i, hi⟩ := by
  cases h : err i with
  | some a => simp [h]
  | none =>
    rw [mirroredDiamondNetwork.evalEdgeOut_none A mirroredDiamondNetwork_isAcyclic F _ x err h,
      mirroredDiamondNetwork.evalEdgeIn_mem A mirroredDiamondNetwork_isAcyclic F _ x err hi]

private theorem evalOut_md_four {A : Type*} [Nonempty A] (F : mirroredDiamondNetwork.NetworkCode A)
    (x : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A)
    {err : Fin 6 → Option A} (h4 : err 4 = none) :
    mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic F
      (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) x err 4 =
      mirroredDiamondFV1 F
        (match err 0 with | some a => a | none => x mdE0)
        (match err 1 with | some a => a | none => x mdE1) := by
  rw [mirroredDiamondNetwork.evalEdgeOut_none A mirroredDiamondNetwork_isAcyclic F _ x err h4,
    mirroredDiamondNetwork.evalEdgeIn_intermediate A mirroredDiamondNetwork_isAcyclic F _ x err
      (by decide) (by decide) (by decide)]
  dsimp only [mirroredDiamondFV1]
  have hfn :
      (fun e' : mirroredDiamondNetwork.graph.inEdges (mirroredDiamondNetwork.graph.src 4) ↦
        mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic F
          (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) x err e'.1) =
      (fun e' ↦ if e'.1 = 0 then (match err 0 with | some a => a | none => x mdE0)
        else (match err 1 with | some a => a | none => x mdE1)) := by
    ext ⟨e', he'⟩
    have he01 : e' = 0 ∨ e' = 1 := by revert e' he'; decide
    rcases he01 with rfl | rfl
    · simp only [↓reduceIte]
      exact evalOut_md_outS F x err mdE0.2
    · have hne : (1 : Fin 6) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      exact evalOut_md_outS F x err mdE1.2
  exact congrArg (fun g ↦ F .V1 (by decide) (by decide) g ⟨4, by decide⟩) hfn

private theorem evalOut_md_five {A : Type*} [Nonempty A] (F : mirroredDiamondNetwork.NetworkCode A)
    (x : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A)
    {err : Fin 6 → Option A} (h5 : err 5 = none) :
    mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic F
      (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) x err 5 =
      mirroredDiamondFV2 F
        (match err 2 with | some a => a | none => x mdE2)
        (match err 3 with | some a => a | none => x mdE3) := by
  rw [mirroredDiamondNetwork.evalEdgeOut_none A mirroredDiamondNetwork_isAcyclic F _ x err h5,
    mirroredDiamondNetwork.evalEdgeIn_intermediate A mirroredDiamondNetwork_isAcyclic F _ x err
      (by decide) (by decide) (by decide)]
  dsimp only [mirroredDiamondFV2]
  have hfn :
      (fun e' : mirroredDiamondNetwork.graph.inEdges (mirroredDiamondNetwork.graph.src 5) ↦
        mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic F
          (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) x err e'.1) =
      (fun e' ↦ if e'.1 = 2 then (match err 2 with | some a => a | none => x mdE2)
        else (match err 3 with | some a => a | none => x mdE3)) := by
    ext ⟨e', he'⟩
    have he23 : e' = 2 ∨ e' = 3 := by revert e' he'; decide
    rcases he23 with rfl | rfl
    · simp only [↓reduceIte]
      exact evalOut_md_outS F x err mdE2.2
    · have hne : (3 : Fin 6) ≠ 2 := by decide
      simp only [hne, ↓reduceIte]
      exact evalOut_md_outS F x err mdE3.2
  exact congrArg (fun g ↦ F .V2 (by decide) (by decide) g ⟨5, by decide⟩) hfn

private theorem md_inEdges_T_mem (e' : Fin 6)
    (he' : e' ∈ mirroredDiamondNetwork.graph.inEdges .T) : e' = 4 ∨ e' = 5 := by
  revert e' he'; decide

private theorem md_adm_not_four {A : Type*} {err : Fin 6 → Option A}
    (hadm : mirroredDiamondAdversary.IsAdmissible err) : err 4 = none := by
  rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
  by_contra hne
  have hmem : (4 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) :=
    hadm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
  revert hmem; decide

private theorem md_adm_not_five {A : Type*} {err : Fin 6 → Option A}
    (hadm : mirroredDiamondAdversary.IsAdmissible err) : err 5 = none := by
  rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
  by_contra hne
  have hmem : (5 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) :=
    hadm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
  revert hmem; decide

private theorem md_adm_card_le_one {A : Type*} {err : Fin 6 → Option A}
    (hadm : mirroredDiamondAdversary.IsAdmissible err) :
    (Finset.univ.filter (fun e : Fin 6 ↦ (err e).isSome)).card ≤ 1 :=
  ((RestrictedAdversary.isAdmissible_iff_filter _ _).mp hadm).2

private def mirroredDiamondPairVec {A : Type*} (a b : A) :
    mirroredDiamondNetwork.graph.inEdges .T → A :=
  fun e ↦ if e.1 = 4 then a else b

private theorem evalTransfer_mirroredDiamondNetwork_eq {A : Type*} [Nonempty A]
    (F : mirroredDiamondNetwork.NetworkCode A)
    (x : mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A)
    {err : Fin 6 → Option A} (hadm : mirroredDiamondAdversary.IsAdmissible err) :
    (fun e' : mirroredDiamondNetwork.graph.inEdges .T ↦
      mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic F
        (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source) x err e'.1) =
      mirroredDiamondPairVec
        (mirroredDiamondFV1 F
          (match err 0 with | some a => a | none => x mdE0)
          (match err 1 with | some a => a | none => x mdE1))
        (mirroredDiamondFV2 F
          (match err 2 with | some a => a | none => x mdE2)
          (match err 3 with | some a => a | none => x mdE3)) := by
  ext ⟨e', he'⟩
  rcases md_inEdges_T_mem e' he' with rfl | rfl
  · exact evalOut_md_four F x (md_adm_not_four hadm)
  · exact evalOut_md_five F x (md_adm_not_five hadm)

/-! ### Proposition V.1: Four-times repetition achievability scheme and exact capacity `1` -/

/-- Network code for the Mirrored Diamond Network achievability scheme with alarm symbol
`star : A`: at both intermediate vertices `V₁` and `V₂`, if the two incoming symbols agree,
forward that symbol; otherwise transmit `star`. -/
def mirroredDiamondAchievNetCode {A : Type*} [DecidableEq A] (star : A) :
    mirroredDiamondNetwork.NetworkCode A :=
  fun v _ _ inp _ ↦
    match v with
    | .V1 => if inp ⟨0, by decide⟩ = inp ⟨1, by decide⟩ then inp ⟨0, by decide⟩ else star
    | .V2 => if inp ⟨2, by decide⟩ = inp ⟨3, by decide⟩ then inp ⟨2, by decide⟩ else star
    | _ => star

@[simp] private theorem mirroredDiamondFV1_achiev {A : Type*} [DecidableEq A] (star a₁ a₂ : A) :
    mirroredDiamondFV1 (mirroredDiamondAchievNetCode star) a₁ a₂ =
      if a₁ = a₂ then a₁ else star := rfl

@[simp] private theorem mirroredDiamondFV2_achiev {A : Type*} [DecidableEq A] (star a₁ a₂ : A) :
    mirroredDiamondFV2 (mirroredDiamondAchievNetCode star) a₁ a₂ =
      if a₁ = a₂ then a₁ else star := rfl

/-- Four-times repetition encoder `a ↦ (a, a, a, a)` on `out(S) = {0, 1, 2, 3}` for the
Mirrored Diamond Network. -/
def mirroredDiamondAchievEncode {A : Type*} (a : A) :
    mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A :=
  fun _ ↦ a

private theorem mirroredDiamondAchievEncode_injective {A : Type*} :
    Function.Injective (mirroredDiamondAchievEncode (A := A)) :=
  fun _ _ h ↦ congr_fun h mdE0

/-- The full-alphabet four-times repetition outer code `C = {(a, a, a, a) | a ∈ A}` of cardinality
`|A|` for the Mirrored Diamond Network (including `(star, star, star, star)`). -/
def mirroredDiamondAchievOuterCode {A : Type*} [Fintype A] [DecidableEq A] :
    Finset (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source → A) :=
  Finset.univ.image mirroredDiamondAchievEncode

@[simp] theorem card_mirroredDiamondAchievOuterCode (A : Type*) [Fintype A] [DecidableEq A] :
    (mirroredDiamondAchievOuterCode (A := A)).card = Fintype.card A := by
  rw [mirroredDiamondAchievOuterCode,
    Finset.card_image_of_injective _ mirroredDiamondAchievEncode_injective, Finset.card_univ]

/-- Terminal decoder at `T` (`in(T) = {4, 5}`) for the Mirrored Diamond Network achievability
scheme: if the two received symbols match, output that symbol; otherwise output the symbol that is
not equal to `star`. -/
def mirroredDiamondAchievDecode {A : Type*} [DecidableEq A] (star : A)
    (y : mirroredDiamondNetwork.graph.inEdges .T → A) : A :=
  if y mdE4 = y mdE5 then y mdE4 else if y mdE4 = star then y mdE5 else y mdE4

private theorem err_not_two_of_zero {A : Type*} {err : Fin 6 → Option A}
    (hcard : (Finset.univ.filter (fun e : Fin 6 ↦ (err e).isSome)).card ≤ 1)
    {i j : Fin 6} (hne : i ≠ j) (hi : (err i).isSome) : err j = none := by
  by_contra hj
  have hj_some : (err j).isSome := Option.isSome_iff_ne_none.mpr hj
  have hpair : ({i, j} : Finset (Fin 6)) ⊆
      Finset.univ.filter (fun e : Fin 6 ↦ (err e).isSome) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · rcases Finset.mem_singleton.mp he with rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_some⟩
  have h2 : 2 ≤ (Finset.univ.filter (fun e : Fin 6 ↦ (err e).isSome)).card := by
    calc 2 = ({i, j} : Finset (Fin 6)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hpair
  omega

private theorem md_decode_left_star_or_eq {A : Type*} [DecidableEq A] {star a y₀ y₁ : A}
    (hy₀ : y₀ = a ∨ y₀ = star) (hy₁ : y₁ = a) :
    (if y₀ = y₁ then y₀ else if y₀ = star then y₁ else y₀) = a := by
  subst hy₁
  rcases hy₀ with rfl | rfl <;> split_ifs <;> first | rfl | exact ‹_› | contradiction

private theorem md_decode_right_star_or_eq {A : Type*} [DecidableEq A] {star a y₀ y₁ : A}
    (hy₀ : y₀ = a) (hy₁ : y₁ = a ∨ y₁ = star) :
    (if y₀ = y₁ then y₀ else if y₀ = star then y₁ else y₀) = a := by
  subst hy₀
  rcases hy₁ with rfl | rfl <;> split_ifs <;> rfl

/-- For every source symbol `a : A` (including `a = star`) and every admissible error pattern of
`mirroredDiamondAdversary`, `mirroredDiamondAchievDecode` uniquely recovers `a`. -/
theorem mirroredDiamondAchievDecode_evalOut {A : Type*} [Nonempty A] [DecidableEq A] (star a : A)
    {err : Fin 6 → Option A} (hadm : mirroredDiamondAdversary.IsAdmissible err) :
    mirroredDiamondAchievDecode star
      (fun e' : mirroredDiamondNetwork.graph.inEdges .T ↦
        mirroredDiamondNetwork.evalEdgeOut A mirroredDiamondNetwork_isAcyclic
          (mirroredDiamondAchievNetCode star)
          (mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source)
          (mirroredDiamondAchievEncode a) err e'.1) = a := by
  rw [evalTransfer_mirroredDiamondNetwork_eq (mirroredDiamondAchievNetCode star) _ hadm]
  dsimp only [mirroredDiamondAchievDecode, mirroredDiamondAchievEncode, mirroredDiamondPairVec]
  simp only [mdE4, mdE5, (by decide : (5 : Fin 6) ≠ 4), ↓reduceIte]
  rw [mirroredDiamondFV1_achiev, mirroredDiamondFV2_achiev]
  have hcard := md_adm_card_le_one hadm
  by_cases h01 : (err 0).isSome ∨ (err 1).isSome
  · have h2 : err 2 = none := by
      rcases h01 with h0 | h1
      · exact err_not_two_of_zero hcard (by decide : (0 : Fin 6) ≠ 2) h0
      · exact err_not_two_of_zero hcard (by decide : (1 : Fin 6) ≠ 2) h1
    have h3 : err 3 = none := by
      rcases h01 with h0 | h1
      · exact err_not_two_of_zero hcard (by decide : (0 : Fin 6) ≠ 3) h0
      · exact err_not_two_of_zero hcard (by decide : (1 : Fin 6) ≠ 3) h1
    have hy₁ : (if (match err 2 with | some a => a | none => a) =
        (match err 3 with | some a => a | none => a) then
        (match err 2 with | some a => a | none => a) else star) = a := by
      simp only [h2, h3, ↓reduceIte]
    have hy₀ : (if (match err 0 with | some a => a | none => a) =
        (match err 1 with | some a => a | none => a) then
        (match err 0 with | some a => a | none => a) else star) = a ∨
        (if (match err 0 with | some a => a | none => a) =
        (match err 1 with | some a => a | none => a) then
        (match err 0 with | some a => a | none => a) else star) = star := by
      rcases h01 with h0 | h1
      · have h1 := err_not_two_of_zero hcard (by decide : (0 : Fin 6) ≠ 1) h0
        simp only [h1]
        split_ifs with heq
        · exact Or.inl heq
        · exact Or.inr rfl
      · have h0 := err_not_two_of_zero hcard (by decide : (1 : Fin 6) ≠ 0) h1
        simp only [h0]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
    exact md_decode_left_star_or_eq hy₀ hy₁
  · push Not at h01
    have h0 : err 0 = none := Option.not_isSome_iff_eq_none.mp h01.1
    have h1 : err 1 = none := Option.not_isSome_iff_eq_none.mp h01.2
    have hy₀ : (if (match err 0 with | some a => a | none => a) =
        (match err 1 with | some a => a | none => a) then
        (match err 0 with | some a => a | none => a) else star) = a := by
      simp only [h0, h1, ↓reduceIte]
    have hy₁ : (if (match err 2 with | some a => a | none => a) =
        (match err 3 with | some a => a | none => a) then
        (match err 2 with | some a => a | none => a) else star) = a ∨
        (if (match err 2 with | some a => a | none => a) =
        (match err 3 with | some a => a | none => a) then
        (match err 2 with | some a => a | none => a) else star) = star := by
      by_cases h2 : (err 2).isSome
      · have h3 := err_not_two_of_zero hcard (by decide : (2 : Fin 6) ≠ 3) h2
        simp only [h3]
        split_ifs with heq
        · exact Or.inl heq
        · exact Or.inr rfl
      · have h2n : err 2 = none := Option.not_isSome_iff_eq_none.mp h2
        simp only [h2n]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
    exact md_decode_right_star_or_eq hy₀ hy₁

/-- For any nonempty finite alphabet `A` and any alarm symbol `star : A`,
`mirroredDiamondAchievOuterCode` is an unambiguous outer code of cardinality `|A|` for
`(mirroredDiamondNetwork, mirroredDiamondAdversary, mirroredDiamondAchievNetCode star)`. -/
theorem mirroredDiamondAchievOuterCode_isUnambiguous {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (star : A) :
    mirroredDiamondNetwork.IsUnambiguousCode mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic (mirroredDiamondAchievNetCode star)
      (mirroredDiamondAchievOuterCode (A := A) : Set _) := by
  rw [AdversarialNetwork.isUnambiguousCode_iff]
  intro t ht
  rcases Finset.mem_singleton.mp ht with rfl
  rw [AdversarialChannel.isUnambiguous_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨a₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨a₂, _, rfl⟩
  rw [Set.disjoint_left]
  rintro y hy₁ hy₂
  rw [AdversarialNetwork.mem_transferChannel_iff] at hy₁ hy₂
  rcases hy₁ with ⟨err₁, hadm₁, rfl⟩
  rcases hy₂ with ⟨err₂, hadm₂, hEq⟩
  have hd₁ := mirroredDiamondAchievDecode_evalOut star a₁ hadm₁
  have hd₂ := mirroredDiamondAchievDecode_evalOut star a₂ hadm₂
  rw [← hEq] at hd₂
  exact hne (by rw [← hd₁, hd₂])

/-- For any finite alphabet `A` with `|A| ≥ 2`, the maximum size of an unambiguous outer code on
the Mirrored Diamond Network `(S, A_S)` is `|A|`. -/
theorem maxCodeCard_mirroredDiamondNetwork (A : Type*) [Fintype A] [Nonempty A] :
    mirroredDiamondNetwork.maxCodeCard mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic = Fintype.card A := by
  classical
  let star : A := Classical.arbitrary A
  apply le_antisymm
  · exact maxCodeCard_mirroredDiamondNetwork_le_card A
  · rw [← card_mirroredDiamondAchievOuterCode A]
    exact mirroredDiamondNetwork.card_le_maxCodeCard mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic (mirroredDiamondAchievNetCode star)
      (Finset.univ_nonempty.image mirroredDiamondAchievEncode)
      (mirroredDiamondAchievOuterCode_isUnambiguous star)

/-- **Proposition V.1 (``, Exact One-Shot Capacity of the Mirrored Diamond
Network)**: for any finite alphabet `A` with `|A| ≥ 2`, `C₁(S, A_S) = 1`. -/
theorem oneShotCapacity_mirroredDiamondNetwork (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    mirroredDiamondNetwork.oneShotCapacity mirroredDiamondAdversary A
      mirroredDiamondNetwork_isAcyclic = 1 := by
  rw [mirroredDiamondNetwork.oneShotCapacity_def, maxCodeCard_mirroredDiamondNetwork A]
  have hb : (1 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card A)
  rw [Real.logb, div_self (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (ne_of_gt hb))]

/-! ### Counterexample to the Converse of Theorem VI.4 and Non-Damming Witness -/

private theorem isTwoLevelNetwork_node4 {E : Type*} [Fintype E]
    (N : AdversarialNetwork Node4 E) (hS : N.source = .S) (hT : N.terminals = {.T})
    (hsrc_tgt : ∀ e : E,
      (N.graph.src e = .S ∧ (N.graph.tgt e = .V1 ∨ N.graph.tgt e = .V2)) ∨
        ((N.graph.src e = .V1 ∨ N.graph.src e = .V2) ∧ N.graph.tgt e = .T)) :
    IsTwoLevelNetwork N .T := by
  rw [isTwoLevelNetwork_def]
  refine ⟨hT, fun p ↦ ?_⟩
  have hwalk : ∀ u : Node4, u = .S →
      ∀ q : N.graph.DirectedWalk Finset.univ u .T, q.length = 2 := by
    rintro u rfl q
    cases q with
    | cons e₁ _ hs₁ ht₁ q₁ =>
      cases q₁ with
      | nil =>
        rcases hsrc_tgt e₁ with ⟨_, ht | ht⟩ | ⟨hs | hs, _⟩ <;>
          first
          | exact absurd (ht₁.symm.trans ht) (by decide)
          | exact absurd (hs₁.symm.trans hs) (by decide)
      | cons e₂ _ hs₂ ht₂ q₂ =>
        cases q₂ with
        | nil => simp only [DirectedWalk.length_cons, DirectedWalk.length_nil]
        | cons e₃ _ hs₃ _ _ =>
          have hdst₁ : N.graph.tgt e₁ = .V1 ∨ N.graph.tgt e₁ = .V2 := by
            rcases hsrc_tgt e₁ with ⟨_, h⟩ | ⟨hs | hs, _⟩
            · exact h
            · exact absurd (hs₁.symm.trans hs) (by decide)
            · exact absurd (hs₁.symm.trans hs) (by decide)
          have hsrc₂ : N.graph.src e₂ = .V1 ∨ N.graph.src e₂ = .V2 :=
            hdst₁.imp (fun h ↦ hs₂.trans (ht₁.symm.trans h))
              (fun h ↦ hs₂.trans (ht₁.symm.trans h))
          have hdst₂ : N.graph.tgt e₂ = .T := by
            rcases hsrc_tgt e₂ with ⟨hs, _⟩ | ⟨_, h⟩
            · rcases hsrc₂ with h' | h' <;> exact absurd (h'.symm.trans hs) (by decide)
            · exact h
          have hsrc₃ : N.graph.src e₃ = .T := hs₃.trans (ht₂.symm.trans hdst₂)
          rcases hsrc_tgt e₃ with ⟨hs, _⟩ | ⟨hs | hs, _⟩ <;>
            exact absurd (hsrc₃.symm.trans hs) (by decide)
  exact hwalk N.source hS p

/-- The Diamond Network `D` is a two-level network with terminal `.T`. -/
theorem diamondNetwork_isTwoLevelNetwork : IsTwoLevelNetwork diamondNetwork .T :=
  isTwoLevelNetwork_node4 diamondNetwork diamondNetwork_source diamondNetwork_terminals
    fun e ↦ by rw [diamondNetwork_src, diamondNetwork_tgt]; fin_cases e <;> decide

/-- Intermediate vertex `.V2` of the Diamond Network (`deg⁻(.V2) = 2`, `deg⁺(.V2) = 1`) is
damming for `t = 1` (`BR.tex` line 651). -/
theorem diamondNetwork_isDamming_V2 : IsDamming diamondNetwork 1 .V2 := by
  rw [isDamming_one_iff, DirectedMultigraph.indeg_def, DirectedMultigraph.outdeg_def,
    DirectedMultigraph.inEdges_def, DirectedMultigraph.outEdges_def,
    diamondNetwork_src, diamondNetwork_tgt]
  decide

/-- The Mirrored Diamond Network `S` is a two-level network with terminal `.T`. -/
theorem mirroredDiamondNetwork_isTwoLevelNetwork : IsTwoLevelNetwork mirroredDiamondNetwork .T :=
  isTwoLevelNetwork_node4 mirroredDiamondNetwork rfl rfl fun e ↦ by fin_cases e <;> decide

private theorem mirroredDiamondNetwork_intermediateVertices :
    intermediateVertices mirroredDiamondNetwork = {.V1, .V2} := by
  ext v
  rw [mem_intermediateVertices]
  cases v <;> decide

/-- Both intermediate vertices `.V1` and `.V2` of the Mirrored Diamond Network (`deg⁻ = 2`,
`deg⁺ = 1`) are damming for `t = 1`. -/
theorem mirroredDiamondNetwork_isDamming :
    IsDamming mirroredDiamondNetwork 1 .V1 ∧ IsDamming mirroredDiamondNetwork 1 .V2 := by
  rw [isDamming_one_iff, isDamming_one_iff]
  decide

/-- Every intermediate vertex of `mirroredDiamondNetwork` is damming for
`mirroredDiamondAdversary.budget = 1`. -/
theorem mirroredDiamondNetwork_forall_intermediate_isDamming :
    ∀ v ∈ intermediateVertices mirroredDiamondNetwork,
      IsDamming mirroredDiamondNetwork mirroredDiamondAdversary.budget v := by
  intro v hv
  rw [mem_intermediateVertices] at hv
  cases v with
  | S => exact (hv.1 rfl).elim
  | V1 => exact mirroredDiamondNetwork_isDamming.1
  | V2 => exact mirroredDiamondNetwork_isDamming.2
  | T => exact (hv.2 (by decide)).elim

/-- The two-level Singleton Cut-Set Bound for `mirroredDiamondNetwork` under
`mirroredDiamondAdversary.budget = 1` equals `1`. -/
@[simp] theorem mirroredDiamondNetwork_twoLevelCutSetBound :
    twoLevelCutSetBound mirroredDiamondNetwork mirroredDiamondAdversary.budget = 1 := by
  apply le_antisymm
  · have hV₁ : ({.V1} : Finset Node4) ⊆ intermediateVertices mirroredDiamondNetwork := by
      rw [mirroredDiamondNetwork_intermediateVertices]; decide
    have hle := twoLevelCutSetBound_le_twoLevelPartitionValue mirroredDiamondNetwork
      mirroredDiamondAdversary.budget hV₁
    rw [twoLevelPartitionValue_def, mirroredDiamondNetwork_intermediateVertices] at hle
    have hval : (∑ v ∈ ({.V1} : Finset Node4), mirroredDiamondNetwork.graph.outdeg v) +
        ((∑ v ∈ ({.V1, .V2} : Finset Node4) \ {.V1}, mirroredDiamondNetwork.graph.indeg v) -
          2 * mirroredDiamondAdversary.budget) = 1 := by
      decide
    omega
  · rcases exists_twoLevelPartitionValue_eq_twoLevelCutSetBound mirroredDiamondNetwork
      mirroredDiamondAdversary.budget with ⟨V₁, hV₁, hEq⟩
    rw [← hEq, twoLevelPartitionValue_def, mirroredDiamondNetwork_intermediateVertices]
    rw [mirroredDiamondNetwork_intermediateVertices] at hV₁
    have hmin : ∀ W ∈ ({.V1, .V2} : Finset Node4).powerset,
        1 ≤ (∑ v ∈ W, mirroredDiamondNetwork.graph.outdeg v) +
          ((∑ v ∈ ({.V1, .V2} : Finset Node4) \ W, mirroredDiamondNetwork.graph.indeg v) -
            2 * mirroredDiamondAdversary.budget) := by
      decide
    exact hmin V₁ (Finset.mem_powerset.mpr hV₁)

/-- The Mirrored Diamond Network shows that the converse of Theorem VI.4 (``)
does not hold: `mirroredDiamondNetwork` is a two-level network with first-level adversarial noise
in which every intermediate vertex is damming, yet for every finite alphabet `A` with `|A| ≥ 2`
its one-shot capacity achieves the two-level Singleton Cut-Set Bound `1`. -/
theorem mirroredDiamondNetwork_achieves_cutSetBound_with_all_damming
    (A : Type*) [Fintype A] [Nonempty A] (hA : 2 ≤ Fintype.card A) :
    IsTwoLevelNetwork mirroredDiamondNetwork .T ∧
      mirroredDiamondAdversary.vulnerable =
        mirroredDiamondNetwork.graph.outEdges mirroredDiamondNetwork.source ∧
      (∀ v ∈ intermediateVertices mirroredDiamondNetwork,
        IsDamming mirroredDiamondNetwork mirroredDiamondAdversary.budget v) ∧
      mirroredDiamondNetwork.oneShotCapacity mirroredDiamondAdversary A
          mirroredDiamondNetwork_isAcyclic =
        (twoLevelCutSetBound mirroredDiamondNetwork mirroredDiamondAdversary.budget : ℝ) := by
  refine ⟨mirroredDiamondNetwork_isTwoLevelNetwork, by decide,
    mirroredDiamondNetwork_forall_intermediate_isDamming, ?_⟩
  rw [oneShotCapacity_mirroredDiamondNetwork A hA, mirroredDiamondNetwork_twoLevelCutSetBound,
    Nat.cast_one]

/-- Source vertex map for the 6 edges of the non-damming two-level network
`nonDammingExampleNetwork`: `0, 1, 2 : S → V₁`, `3 : S → V₂`, `4 : V₁ → T`, `5 : V₂ → T`. -/
def nonDammingExampleSrc : Fin 6 → Node4
  | 0 => .S | 1 => .S | 2 => .S | 3 => .S | 4 => .V1 | 5 => .V2

/-- Destination vertex map for the 6 edges of `nonDammingExampleNetwork`:
`0, 1, 2 : S → V₁` (`deg⁻(V₁) = 3`), `3 : S → V₂` (`deg⁻(V₂) = 1`),
`4 : V₁ → T` (`deg⁺(V₁) = 1`), `5 : V₂ → T` (`deg⁺(V₂) = 1`). -/
def nonDammingExampleDst : Fin 6 → Node4
  | 0 => .V1 | 1 => .V1 | 2 => .V1 | 3 => .V2 | 4 => .T | 5 => .T

/-- A concrete 4-vertex, 6-edge non-damming two-level network with `deg⁻(V₁) = 3`,
`deg⁻(V₂) = 1`, `deg⁺(V₁) = 1`, and `deg⁺(V₂) = 1`. -/
def nonDammingExampleNetwork : AdversarialNetwork Node4 (Fin 6) where
  graph := ⟨nonDammingExampleSrc, nonDammingExampleDst⟩
  source := .S
  terminals := {.T}

theorem nonDammingExampleNetwork_isAcyclic : nonDammingExampleNetwork.graph.IsAcyclic :=
  isAcyclic_of_level Node4.level (by decide)

theorem nonDammingExampleNetwork_isSingleSource :
    IsSingleSourceNetwork nonDammingExampleNetwork := by
  rw [isSingleSourceNetwork_def]
  refine ⟨nonDammingExampleNetwork_isAcyclic, ⟨.T, by decide⟩, by decide, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact (ReachesIn.single (Finset.mem_univ (0 : Fin 6))).trans
      (ReachesIn.single (Finset.mem_univ (4 : Fin 6)))
  · intro v hvS hvT
    cases v with
    | S => exact (hvS rfl).elim
    | V1 => exact ⟨ReachesIn.single (Finset.mem_univ (0 : Fin 6)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (4 : Fin 6))⟩⟩
    | V2 => exact ⟨ReachesIn.single (Finset.mem_univ (3 : Fin 6)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (5 : Fin 6))⟩⟩
    | T => exact (hvT (by decide)).elim

/-- First-level adversary for `nonDammingExampleNetwork`, corrupting at most `1` of the `4`
outgoing edges `{0, 1, 2, 3}` of `S`. -/
def nonDammingExampleAdversary : RestrictedAdversary (Fin 6) :=
  { vulnerable := {0, 1, 2, 3}, budget := 1 }

/-- `nonDammingExampleNetwork` is a two-level network with terminal `.T`. -/
theorem nonDammingExampleNetwork_isTwoLevelNetwork :
    IsTwoLevelNetwork nonDammingExampleNetwork .T :=
  isTwoLevelNetwork_node4 nonDammingExampleNetwork rfl rfl fun e ↦ by fin_cases e <;> decide

private theorem nonDammingExampleNetwork_intermediateVertices :
    intermediateVertices nonDammingExampleNetwork = {.V1, .V2} := by
  ext v
  rw [mem_intermediateVertices]
  cases v <;> decide

/-- No intermediate vertex of `nonDammingExampleNetwork` is damming for
`nonDammingExampleAdversary.budget = 1` (since `deg⁻(V₁) = 3 = deg⁺(V₁) + 2` and
`deg⁻(V₂) = 1 = deg⁺(V₂)`). -/
theorem nonDammingExampleNetwork_no_damming :
    ∀ v ∈ intermediateVertices nonDammingExampleNetwork,
      ¬ IsDamming nonDammingExampleNetwork nonDammingExampleAdversary.budget v := by
  intro v hv
  rw [mem_intermediateVertices] at hv
  rw [not_isDamming_iff]
  cases v with
  | S => exact (hv.1 rfl).elim
  | V1 => decide
  | V2 => decide
  | T => exact (hv.2 (by decide)).elim

/-- The two-level Singleton Cut-Set Bound for `nonDammingExampleNetwork` under
`nonDammingExampleAdversary.budget = 1` equals `1`. -/
@[simp] theorem nonDammingExampleNetwork_twoLevelCutSetBound :
    twoLevelCutSetBound nonDammingExampleNetwork nonDammingExampleAdversary.budget = 1 := by
  rw [twoLevelCutSetBound_eq_of_no_damming _ nonDammingExampleNetwork_no_damming,
    twoLevelPartitionValue_def]
  have hV₁ : nonDammingHighVertices nonDammingExampleNetwork
      nonDammingExampleAdversary.budget = {.V1} := by
    ext v
    rw [mem_nonDammingHighVertices, mem_intermediateVertices]
    cases v <;> decide
  rw [hV₁, nonDammingExampleNetwork_intermediateVertices]
  decide

/-- Over the finite field `ZMod 5` (`deg⁺(S) = 4 ≤ 5`), `nonDammingExampleNetwork` has exact
one-shot capacity `1`, achieving its two-level Singleton Cut-Set Bound via Theorem VI.4 and
Reed–Solomon MDS network coding. -/
theorem oneShotCapacity_nonDammingExampleNetwork_zmod5 :
    nonDammingExampleNetwork.oneShotCapacity nonDammingExampleAdversary (ZMod 5)
      nonDammingExampleNetwork_isAcyclic = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := nonDammingExampleNetwork_isTwoLevelNetwork.oneShotCapacity_twoLevel_of_no_damming
    nonDammingExampleNetwork_isSingleSource (ZMod 5) (by decide) (by decide)
    nonDammingExampleNetwork_no_damming
  rw [nonDammingExampleNetwork_twoLevelCutSetBound, Nat.cast_one] at h
  exact h

end Papers.arxiv_2107_02144
