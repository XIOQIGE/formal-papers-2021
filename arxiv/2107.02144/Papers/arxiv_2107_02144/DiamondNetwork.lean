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

public import Papers.arxiv_2107_02144.Preliminaries

/-!
# The Diamond Network: Achievability and Converse

This module formalizes Sections III and IV of Allison Beemer and Alberto Ravagnani,
*"The Curious Case of the Diamond Network"* (`arXiv:2107.02144v1`), on canonical
`InformationTheory.AdversarialNetwork` and `InformationTheory.RestrictedAdversary` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_02144.diamondNetwork`,
  `Papers.arxiv_2107_02144.diamondAdversary`:
  the 4-vertex, 5-edge Diamond Network `(D, A_D)` with source `S`, intermediate vertices `V₁, V₂`,
  terminal `T`, and adversary `A_D` corrupting at most `1` of `{0, 1, 2}` (`{e₁, e₂, e₃}`).
- `Papers.arxiv_2107_02144.oneShotCapacity_diamondNetwork_le_one`:
  the Singleton Cut-Set Bound `C₁(D, A_D) ≤ 1` (Corollary III.2, ``) via
  `AdversarialNetwork.singleton_cut_set_bound` on `W = {.S, .V2}`.
- `Papers.arxiv_2107_02144.diamondAchievNetCode`,
  `Papers.arxiv_2107_02144.diamondAchievOuterCode`,
  `Papers.arxiv_2107_02144.diamondAchievOuterCode_isUnambiguous`,
  `Papers.arxiv_2107_02144.logb_card_sub_one_le_oneShotCapacity_diamondNetwork`:
  the reserved-symbol achievability scheme proving `C₁(D, A_D) ≥ log_{|A|}(|A| - 1)`
  (Proposition III.3, ``).
- `Papers.arxiv_2107_02144.hammingDist_eq_three_of_isUnambiguous_diamondNetwork`,
  `Papers.arxiv_2107_02144.claimA_card_proj_eq_card`,
  `Papers.arxiv_2107_02144.claimB_injOn_fV1_proj`,
  `Papers.arxiv_2107_02144.claimC_at_most_one_lowerTransfer_card_le_one`:
  minimum Hamming distance `3` and Claims A–C (``, ``, ``).
- `Papers.arxiv_2107_02144.diamondNetwork_quadratic_converse`,
  `Papers.arxiv_2107_02144.card_le_card_sub_one_of_isUnambiguous_diamondNetwork`:
  the quadratic converse `|C|² + |C| - 1 - |A|² ≤ 0` and `|C| ≤ |A| - 1` (Proposition IV.1,
  ``).
- `Papers.arxiv_2107_02144.maxCodeCard_diamondNetwork`,
  `Papers.arxiv_2107_02144.oneShotCapacity_diamondNetwork`,
  `Papers.arxiv_2107_02144.oneShotCapacity_diamondNetwork_lt_one`:
  the exact one-shot capacity `C₁(D, A_D) = log_{|A|}(|A| - 1) < 1` (Theorem IV.2).

## Source correspondence

- Section III (``, `BR.tex` lines 319–400): Example III.1 (``,
  Figure 2 ``), Corollary III.2 (``), and Proposition III.3
  (``).
- Section IV (``, `BR.tex` lines 411–503): Proposition IV.1
  (``), Claims A–C (``, ``, ``), and Theorem IV.2.
-/

public section

namespace Papers.arxiv_2107_02144

open InformationTheory DirectedMultigraph
open scoped BigOperators

/-! ### Section III: The Diamond Network and Singleton Cut-Set Bound -/

/-- Source vertex map for the 5 edges of the Diamond Network `D`:
`e₁ = 0 : S → V₁`, `e₂ = 1 : S → V₂`, `e₃ = 2 : S → V₂`, `e₄ = 3 : V₁ → T`, `e₅ = 4 : V₂ → T`. -/
def diamondSrc : Fin 5 → Node4
  | 0 => .S | 1 => .S | 2 => .S | 3 => .V1 | 4 => .V2

/-- Destination vertex map for the 5 edges of the Diamond Network `D`. -/
def diamondDst : Fin 5 → Node4
  | 0 => .V1 | 1 => .V2 | 2 => .V2 | 3 => .T | 4 => .T

/-- The 4-vertex, 5-edge Diamond Network `D = (G, S, {T})` (Example III.1, Figure 2). -/
def diamondNetwork : AdversarialNetwork Node4 (Fin 5) where
  graph := ⟨diamondSrc, diamondDst⟩
  source := .S
  terminals := {.T}

theorem diamondNetwork_isAcyclic : diamondNetwork.graph.IsAcyclic :=
  isAcyclic_of_level Node4.level (by decide)

theorem diamondNetwork_isSingleSource : IsSingleSourceNetwork diamondNetwork := by
  rw [isSingleSourceNetwork_def]
  refine ⟨diamondNetwork_isAcyclic, ⟨.T, by decide⟩, by decide, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact (ReachesIn.single (Finset.mem_univ (0 : Fin 5))).trans
      (ReachesIn.single (Finset.mem_univ (3 : Fin 5)))
  · intro v hvS hvT
    cases v with
    | S => exact (hvS rfl).elim
    | V1 => exact ⟨ReachesIn.single (Finset.mem_univ (0 : Fin 5)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (3 : Fin 5))⟩⟩
    | V2 => exact ⟨ReachesIn.single (Finset.mem_univ (1 : Fin 5)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (4 : Fin 5))⟩⟩
    | T => exact (hvT (by decide)).elim

theorem diamondNetwork_source : diamondNetwork.source = .S := by rfl

theorem diamondNetwork_terminals : diamondNetwork.terminals = {.T} := by rfl

theorem diamondNetwork_src :
    diamondNetwork.graph.src = fun | 0 => .S | 1 => .S | 2 => .S | 3 => .V1 | 4 => .V2 := by
  rfl

theorem diamondNetwork_tgt :
    diamondNetwork.graph.tgt = fun | 0 => .V1 | 1 => .V2 | 2 => .V2 | 3 => .T | 4 => .T := by
  rfl

/-- The Diamond Network adversary `A_D`, capable of corrupting at most `1` of the dashed outgoing
edges `{0, 1, 2}` (`{e₁, e₂, e₃}`) of the source `S`. -/
def diamondAdversary : RestrictedAdversary (Fin 5) :=
  { vulnerable := {0, 1, 2}, budget := 1 }

/-- Forward vertex cut `W = {S, V₂}` separating `S` from `T` in `diamondNetwork`, with cut edge
set `∂⁺W = {0, 4}` (`{e₁, e₅}`). -/
def diamondForwardCutV2 : Finset Node4 := {.S, .V2}

theorem diamondForwardCutV2_isForwardCut :
    diamondNetwork.graph.IsForwardCut diamondNetwork.source .T diamondForwardCutV2 := by
  rw [isForwardCut_iff]
  refine ⟨by decide, by decide, ?_⟩
  intro e he
  fin_cases e <;> revert he <;> decide

@[simp] theorem diamondForwardCutV2_edges :
    diamondNetwork.graph.forwardCutEdges diamondForwardCutV2 = {0, 4} := by
  ext e
  rw [diamondNetwork.graph.mem_forwardCutEdges]
  fin_cases e <;> decide

/-- **Corollary III.2 (``)**:
For any finite alphabet `A` with `|A| ≥ 2`, `C₁(D, A_D) ≤ 1`. -/
theorem oneShotCapacity_diamondNetwork_le_one (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    diamondNetwork.oneShotCapacity diamondAdversary A diamondNetwork_isAcyclic ≤ 1 := by
  have hle := diamondNetwork.singleton_cut_set_bound diamondAdversary A diamondNetwork_isAcyclic hA
    (T := .T) (by decide) diamondForwardCutV2_isForwardCut
  rw [diamondForwardCutV2_edges] at hle
  have h1 : (({0, 4} : Finset (Fin 5)) \ diamondAdversary.vulnerable).card = 1 := by decide
  have h2 : (({0, 4} : Finset (Fin 5)) ∩ diamondAdversary.vulnerable).card = 1 := by decide
  have hb : diamondAdversary.budget = 1 := rfl
  rw [h1, h2, hb] at hle
  norm_num at hle
  exact hle

/-! ### Explicit evaluation of `diamondNetwork` on edges and at terminal `T` -/

/-- The processing function `F_{V₁} : A → A` at intermediate vertex `V₁` (`in(V₁) = {0}`,
`out(V₁) = {3}`) induced by a network code `F` on `diamondNetwork`. -/
def diamondFV1 {A : Type*} (F : diamondNetwork.NetworkCode A) (a : A) : A :=
  F .V1 (by decide) (by decide) (fun _ ↦ a) ⟨3, by decide⟩

/-- The processing function `F_{V₂} : A → A → A` at intermediate vertex `V₂` (`in(V₂) = {1, 2}`,
`out(V₂) = {4}`) induced by a network code `F` on `diamondNetwork`. -/
def diamondFV2 {A : Type*} (F : diamondNetwork.NetworkCode A) (a₁ a₂ : A) : A :=
  F .V2 (by decide) (by decide) (fun e ↦ if e.1 = 1 then a₁ else a₂) ⟨4, by decide⟩

private def dmE0 : diamondNetwork.graph.outEdges diamondNetwork.source := ⟨0, by decide⟩
private def dmE1 : diamondNetwork.graph.outEdges diamondNetwork.source := ⟨1, by decide⟩
private def dmE2 : diamondNetwork.graph.outEdges diamondNetwork.source := ⟨2, by decide⟩
private def dmE3 : diamondNetwork.graph.inEdges .T := ⟨3, by decide⟩
private def dmE4 : diamondNetwork.graph.inEdges .T := ⟨4, by decide⟩

private theorem evalOut_dm_outS {A : Type*} [Nonempty A] (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A) (err : Fin 5 → Option A)
    {i : Fin 5} (hi : i ∈ diamondNetwork.graph.outEdges diamondNetwork.source) :
    diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
      (diamondNetwork.graph.outEdges diamondNetwork.source) x err i =
      match err i with | some a => a | none => x ⟨i, hi⟩ := by
  cases h : err i with
  | some a => simp [h]
  | none =>
    rw [diamondNetwork.evalEdgeOut_none A diamondNetwork_isAcyclic F _ x err h,
      diamondNetwork.evalEdgeIn_mem A diamondNetwork_isAcyclic F _ x err hi]

private theorem evalOut_dm_three {A : Type*} [Nonempty A] (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A)
    {err : Fin 5 → Option A} (h3 : err 3 = none) :
    diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
      (diamondNetwork.graph.outEdges diamondNetwork.source) x err 3 =
      diamondFV1 F (match err 0 with | some a => a | none => x dmE0) := by
  rw [diamondNetwork.evalEdgeOut_none A diamondNetwork_isAcyclic F _ x err h3,
    diamondNetwork.evalEdgeIn_intermediate A diamondNetwork_isAcyclic F _ x err
      (by decide) (by decide) (by decide)]
  dsimp only [diamondFV1]
  have hfn : (fun e' : diamondNetwork.graph.inEdges (diamondNetwork.graph.src 3) ↦
      diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
        (diamondNetwork.graph.outEdges diamondNetwork.source) x err e'.1) =
      (fun _ ↦ match err 0 with | some a => a | none => x dmE0) := by
    ext ⟨e', he'⟩
    have he0 : e' = 0 := by revert e' he'; decide
    subst he0
    exact evalOut_dm_outS F x err dmE0.2
  exact congrArg (fun g ↦ F .V1 (by decide) (by decide) g ⟨3, by decide⟩) hfn

private theorem evalOut_dm_four {A : Type*} [Nonempty A] (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A)
    {err : Fin 5 → Option A} (h4 : err 4 = none) :
    diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
      (diamondNetwork.graph.outEdges diamondNetwork.source) x err 4 =
      diamondFV2 F (match err 1 with | some a => a | none => x dmE1)
        (match err 2 with | some a => a | none => x dmE2) := by
  rw [diamondNetwork.evalEdgeOut_none A diamondNetwork_isAcyclic F _ x err h4,
    diamondNetwork.evalEdgeIn_intermediate A diamondNetwork_isAcyclic F _ x err
      (by decide) (by decide) (by decide)]
  dsimp only [diamondFV2]
  have hfn : (fun e' : diamondNetwork.graph.inEdges (diamondNetwork.graph.src 4) ↦
      diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
        (diamondNetwork.graph.outEdges diamondNetwork.source) x err e'.1) =
      (fun e' ↦ if e'.1 = 1 then (match err 1 with | some a => a | none => x dmE1)
        else (match err 2 with | some a => a | none => x dmE2)) := by
    ext ⟨e', he'⟩
    have he12 : e' = 1 ∨ e' = 2 := by revert e' he'; decide
    rcases he12 with rfl | rfl
    · simp only [↓reduceIte]
      exact evalOut_dm_outS F x err dmE1.2
    · have hne : (2 : Fin 5) ≠ 1 := by decide
      simp only [hne, ↓reduceIte]
      exact evalOut_dm_outS F x err dmE2.2
  exact congrArg (fun g ↦ F .V2 (by decide) (by decide) g ⟨4, by decide⟩) hfn

private theorem dm_inEdges_T_mem (e' : Fin 5) (he' : e' ∈ diamondNetwork.graph.inEdges .T) :
    e' = 3 ∨ e' = 4 := by
  revert e' he'; decide

private theorem dm_adm_not_three {A : Type*} {err : Fin 5 → Option A}
    (hadm : diamondAdversary.IsAdmissible err) : err 3 = none := by
  rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
  by_contra hne
  have hmem : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) :=
    hadm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
  revert hmem; decide

private theorem dm_adm_not_four {A : Type*} {err : Fin 5 → Option A}
    (hadm : diamondAdversary.IsAdmissible err) : err 4 = none := by
  rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
  by_contra hne
  have hmem : (4 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) :=
    hadm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
  revert hmem; decide

private theorem dm_adm_card_le_one {A : Type*} {err : Fin 5 → Option A}
    (hadm : diamondAdversary.IsAdmissible err) :
    (Finset.univ.filter (fun e : Fin 5 ↦ (err e).isSome)).card ≤ 1 :=
  ((RestrictedAdversary.isAdmissible_iff_filter _ _).mp hadm).2

private theorem dm_adm_singleton {A : Type*} (e : Fin 5) (he : e ∈ ({0, 1, 2} : Finset (Fin 5)))
    (a : A) :
    diamondAdversary.IsAdmissible (fun e' : Fin 5 ↦ if e' = e then some a else none) := by
  rw [RestrictedAdversary.isAdmissible_iff_filter]
  refine ⟨fun e' he' ↦ ?_, ?_⟩
  · have hmem : e' = e := by
      by_contra hne
      have hs := (Finset.mem_filter.mp he').2
      simp [hne] at hs
    exact hmem ▸ he
  · have hsub : (Finset.univ.filter (fun e' : Fin 5 ↦
        (if e' = e then some a else none).isSome)) ⊆ {e} := by
      intro e' he'
      by_contra hne
      have hne' : e' ≠ e := fun h ↦ hne (Finset.mem_singleton.mpr h)
      have hs := (Finset.mem_filter.mp he').2
      simp [hne'] at hs
    have hcard_le : (Finset.univ.filter (fun e' : Fin 5 ↦
        (if e' = e then some a else none).isSome)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact hcard_le

private theorem dm_adm_empty_eq_none {A : Type*} :
    diamondAdversary.IsAdmissible (fun _ : Fin 5 ↦ (none : Option A)) :=
  diamondAdversary.isAdmissible_none

private def diamondPairVec {A : Type*} (a b : A) : diamondNetwork.graph.inEdges .T → A :=
  fun e ↦ if e.1 = 3 then a else b

private theorem diamondPairVec_inj_left {A : Type*} {a₁ a₂ b : A}
    (h : diamondPairVec a₁ b = diamondPairVec a₂ b) : a₁ = a₂ :=
  congr_fun h dmE3

private theorem diamondPairVec_inj_right {A : Type*} {a b₁ b₂ : A}
    (h : diamondPairVec a b₁ = diamondPairVec a b₂) : b₁ = b₂ :=
  congr_fun h dmE4

private theorem evalTransfer_diamondNetwork_eq {A : Type*} [Nonempty A]
    (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A)
    {err : Fin 5 → Option A} (hadm : diamondAdversary.IsAdmissible err) :
    (fun e' : diamondNetwork.graph.inEdges .T ↦
      diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
        (diamondNetwork.graph.outEdges diamondNetwork.source) x err e'.1) =
      diamondPairVec
        (diamondFV1 F (match err 0 with | some a => a | none => x dmE0))
        (diamondFV2 F (match err 1 with | some a => a | none => x dmE1)
          (match err 2 with | some a => a | none => x dmE2)) := by
  ext ⟨e', he'⟩
  rcases dm_inEdges_T_mem e' he' with rfl | rfl
  · exact evalOut_dm_three F x (dm_adm_not_three hadm)
  · exact evalOut_dm_four F x (dm_adm_not_four hadm)

/-! ### Proposition III.3: Reserved-symbol achievability scheme -/

/-- The reserved-symbol network code for `diamondNetwork`:
`V₁` forwards its incoming symbol (`e₀`), while `V₂` forwards `a` if its two incoming symbols
(`e₁, e₂`) agree and equal `a ≠ star`, and transmits the reserved symbol `star` otherwise. -/
def diamondAchievNetCode {A : Type*} [DecidableEq A] (star : A) :
    diamondNetwork.NetworkCode A :=
  fun v _ _ inp _ ↦
    match v with
    | .V1 => inp ⟨0, by decide⟩
    | .V2 =>
      let b₁ := inp ⟨1, by decide⟩
      let b₂ := inp ⟨2, by decide⟩
      if b₁ = b₂ ∧ b₁ ≠ star then b₁ else star
    | _ => star

@[simp] private theorem diamondFV1_achiev {A : Type*} [DecidableEq A] (star a : A) :
    diamondFV1 (diamondAchievNetCode star) a = a := rfl

@[simp] private theorem diamondFV2_achiev {A : Type*} [DecidableEq A] (star a₁ a₂ : A) :
    diamondFV2 (diamondAchievNetCode star) a₁ a₂ =
      if a₁ = a₂ ∧ a₁ ≠ star then a₁ else star := rfl

/-- Three-times repetition encoder `a ↦ (a, a, a)` on `out(S) = {0, 1, 2}`. -/
def diamondAchievEncode {A : Type*} (a : A) :
    diamondNetwork.graph.outEdges diamondNetwork.source → A :=
  fun _ ↦ a

private theorem diamondAchievEncode_injective {A : Type*} :
    Function.Injective (diamondAchievEncode (A := A)) :=
  fun _ _ h ↦ congr_fun h dmE0

/-- The unambiguous outer code `C = {(a, a, a) | a ∈ A \ {star}}` of cardinality `|A| - 1` for
the Diamond Network. -/
def diamondAchievOuterCode {A : Type*} [Fintype A] [DecidableEq A] (star : A) :
    Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A) :=
  (Finset.univ.erase star).image diamondAchievEncode

@[simp] theorem card_diamondAchievOuterCode {A : Type*} [Fintype A] [DecidableEq A] (star : A) :
    (diamondAchievOuterCode star).card = Fintype.card A - 1 := by
  rw [diamondAchievOuterCode, Finset.card_image_of_injective _ diamondAchievEncode_injective,
    Finset.card_erase_of_mem (Finset.mem_univ star), Finset.card_univ]

/-- Terminal decoder for the reserved-symbol scheme on `diamondNetwork`: if edge `e₅ = 4` carries
`star`, output the symbol on `e₄ = 3`; otherwise output the symbol on `e₅ = 4`. -/
def diamondAchievDecode {A : Type*} [DecidableEq A] (star : A)
    (y : diamondNetwork.graph.inEdges .T → A) : A :=
  if y dmE4 = star then y dmE3 else y dmE4

private theorem err_not_two_of_zero {A : Type*} {err : Fin 5 → Option A}
    (hcard : (Finset.univ.filter (fun e : Fin 5 ↦ (err e).isSome)).card ≤ 1)
    {i j : Fin 5} (hne : i ≠ j) (hi : (err i).isSome) : err j = none := by
  by_contra hj
  have hj_some : (err j).isSome := Option.isSome_iff_ne_none.mpr hj
  have hpair : ({i, j} : Finset (Fin 5)) ⊆
      Finset.univ.filter (fun e : Fin 5 ↦ (err e).isSome) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · rcases Finset.mem_singleton.mp he with rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_some⟩
  have h2 : 2 ≤ (Finset.univ.filter (fun e : Fin 5 ↦ (err e).isSome)).card := by
    calc 2 = ({i, j} : Finset (Fin 5)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hpair
  omega

/-- For every message symbol `a ≠ star` and every admissible error pattern `err` of
`diamondAdversary`, `diamondAchievDecode` uniquely recovers `a`. -/
theorem diamondAchievDecode_evalOut {A : Type*} [Nonempty A] [DecidableEq A] (star a : A)
    (ha : a ≠ star) {err : Fin 5 → Option A} (hadm : diamondAdversary.IsAdmissible err) :
    diamondAchievDecode star
      (fun e' : diamondNetwork.graph.inEdges .T ↦
        diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic (diamondAchievNetCode star)
          (diamondNetwork.graph.outEdges diamondNetwork.source)
          (diamondAchievEncode a) err e'.1) = a := by
  rw [evalTransfer_diamondNetwork_eq (diamondAchievNetCode star) _ hadm]
  dsimp only [diamondAchievDecode, diamondAchievEncode, diamondPairVec]
  simp only [dmE3, dmE4, (by decide : (4 : Fin 5) ≠ 3), ↓reduceIte]
  rw [diamondFV1_achiev, diamondFV2_achiev]
  have hcard := dm_adm_card_le_one hadm
  cases h0 : err 0 with
  | some a₀ =>
    have h0_some : (err 0).isSome := by simp [h0]
    have h1 := err_not_two_of_zero hcard (by decide : (0 : Fin 5) ≠ 1) h0_some
    have h2 := err_not_two_of_zero hcard (by decide : (0 : Fin 5) ≠ 2) h0_some
    simp [h1, h2, ha]
  | none =>
    cases h1 : err 1 with
    | some a₁ =>
      have h1_some : (err 1).isSome := by simp [h1]
      have h2 := err_not_two_of_zero hcard (by decide : (1 : Fin 5) ≠ 2) h1_some
      simp only [h2]
      split_ifs <;> simp_all
    | none =>
      cases h2 : err 2 with
      | some a₂ =>
        dsimp only
        split_ifs <;> simp_all
      | none => simp [ha]

/-- `diamondAchievOuterCode star` is an unambiguous outer code of cardinality `|A| - 1` for
`(diamondNetwork, diamondAdversary, diamondAchievNetCode star)`. -/
theorem diamondAchievOuterCode_isUnambiguous {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (star : A) :
    diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic
      (diamondAchievNetCode star) (diamondAchievOuterCode star : Set _) := by
  rw [AdversarialNetwork.isUnambiguousCode_iff]
  intro t ht
  rcases Finset.mem_singleton.mp ht with rfl
  rw [AdversarialChannel.isUnambiguous_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨a₂, ha₂, rfl⟩
  have ha₁_ne : a₁ ≠ star := (Finset.mem_erase.mp ha₁).1
  have ha₂_ne : a₂ ≠ star := (Finset.mem_erase.mp ha₂).1
  rw [Set.disjoint_left]
  rintro y hy₁ hy₂
  rw [AdversarialNetwork.mem_transferChannel_iff] at hy₁ hy₂
  rcases hy₁ with ⟨err₁, hadm₁, rfl⟩
  rcases hy₂ with ⟨err₂, hadm₂, hEq⟩
  have hd₁ := diamondAchievDecode_evalOut star a₁ ha₁_ne hadm₁
  have hd₂ := diamondAchievDecode_evalOut star a₂ ha₂_ne hadm₂
  rw [← hEq] at hd₂
  exact hne (by rw [← hd₁, hd₂])

/-- For any finite alphabet `A` with `|A| ≥ 2`, `|A| - 1 ≤ maxCodeCard` for the Diamond
Network. -/
theorem card_sub_one_le_maxCodeCard_diamondNetwork (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    Fintype.card A - 1 ≤
      diamondNetwork.maxCodeCard diamondAdversary A diamondNetwork_isAcyclic := by
  classical
  let star : A := Classical.arbitrary A
  have hne : (diamondAchievOuterCode star).Nonempty := by
    rw [← Finset.card_pos, card_diamondAchievOuterCode]
    omega
  rw [← card_diamondAchievOuterCode star]
  exact diamondNetwork.card_le_maxCodeCard diamondAdversary A diamondNetwork_isAcyclic
    (diamondAchievNetCode star) hne (diamondAchievOuterCode_isUnambiguous star)

/-- **Proposition III.3 (``)**:
For any finite alphabet `A` with `|A| ≥ 2`, `log_{|A|}(|A| - 1) ≤ C₁(D, A_D)`. -/
theorem logb_card_sub_one_le_oneShotCapacity_diamondNetwork (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    Real.logb (Fintype.card A) (Fintype.card A - 1 : ℕ) ≤
      diamondNetwork.oneShotCapacity diamondAdversary A diamondNetwork_isAcyclic := by
  classical
  let star : A := Classical.arbitrary A
  have hne : (diamondAchievOuterCode star).Nonempty := by
    rw [← Finset.card_pos, card_diamondAchievOuterCode]
    omega
  have hle := diamondNetwork.logb_card_le_oneShotCapacity diamondAdversary A
    diamondNetwork_isAcyclic hA (diamondAchievNetCode star) hne
    (diamondAchievOuterCode_isUnambiguous star)
  simpa [card_diamondAchievOuterCode] using hle

/-! ### Section IV: Converse (Distance 3, Claims A–C, Proposition IV.1, and Theorem IV.2) -/

/-- Projection `\pi : A^{out(S)} → A` of a source codeword onto the first outgoing edge `e₁ = 0`. -/
def diamondProjFirst {A : Type*}
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A) : A :=
  x dmE0

private theorem eq_of_transfer_eq {A : Type*} [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _))
    {x y : diamondNetwork.graph.outEdges diamondNetwork.source → A} (hx : x ∈ C) (hy : y ∈ C)
    {err₁ err₂ : Fin 5 → Option A}
    (hadm₁ : diamondAdversary.IsAdmissible err₁) (hadm₂ : diamondAdversary.IsAdmissible err₂)
    (hEq :
      (fun e' : diamondNetwork.graph.inEdges .T ↦
        diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
          (diamondNetwork.graph.outEdges diamondNetwork.source) x err₁ e'.1) =
      (fun e' : diamondNetwork.graph.inEdges .T ↦
        diamondNetwork.evalEdgeOut A diamondNetwork_isAcyclic F
          (diamondNetwork.graph.outEdges diamondNetwork.source) y err₂ e'.1)) :
    x = y := by
  by_contra hne
  have hdisj := (AdversarialNetwork.isUnambiguousCode_iff _ _ _ _ _ _).mp hC .T (by decide)
  rw [AdversarialChannel.isUnambiguous_iff] at hdisj
  have hd := hdisj x hx y hy hne
  rw [Set.disjoint_left] at hd
  exact hd
    ((diamondNetwork.mem_transferChannel_iff diamondAdversary A diamondNetwork_isAcyclic F
      _ _ _ _).mpr ⟨err₁, hadm₁, rfl⟩)
    ((diamondNetwork.mem_transferChannel_iff diamondAdversary A diamondNetwork_isAcyclic F
      _ _ _ _).mpr ⟨err₂, hadm₂, hEq⟩)

/-- For any unambiguous outer code `C` on `(diamondNetwork, diamondAdversary, F)`,
`x ↦ F_{V₁}(\pi(x))` is injective on `C`. -/
theorem fV1_comp_proj_injective_on_code {A : Type*} [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _))
    {x y : diamondNetwork.graph.outEdges diamondNetwork.source → A} (hx : x ∈ C) (hy : y ∈ C)
    (hF : diamondFV1 F (diamondProjFirst x) = diamondFV1 F (diamondProjFirst y)) :
    x = y := by
  let err₁ : Fin 5 → Option A := fun e ↦ if e = 2 then some (y dmE2) else none
  let err₂ : Fin 5 → Option A := fun e ↦ if e = 1 then some (x dmE1) else none
  refine eq_of_transfer_eq hC hx hy (dm_adm_singleton 2 (by decide) (y dmE2))
    (dm_adm_singleton 1 (by decide) (x dmE1)) ?_
  rw [evalTransfer_diamondNetwork_eq F x (dm_adm_singleton 2 (by decide) (y dmE2)),
    evalTransfer_diamondNetwork_eq F y (dm_adm_singleton 1 (by decide) (x dmE1))]
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h21 : (2 : Fin 5) ≠ 1 := by decide
  change diamondPairVec (diamondFV1 F (diamondProjFirst x)) (diamondFV2 F (x dmE1) (y dmE2)) =
    diamondPairVec (diamondFV1 F (diamondProjFirst y)) (diamondFV2 F (x dmE1) (y dmE2))
  · rw [hF]

/-- Any two distinct codewords `x, y` in an unambiguous outer code `C` on
`(diamondNetwork, diamondAdversary, F)` differ on every outgoing edge of `S`. -/
theorem coord_ne_of_isUnambiguous_diamondNetwork {A : Type*} [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _))
    {x y : diamondNetwork.graph.outEdges diamondNetwork.source → A}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (e : diamondNetwork.graph.outEdges diamondNetwork.source) :
    x e ≠ y e := by
  intro hEq
  have he : e = dmE0 ∨ e = dmE1 ∨ e = dmE2 := by
    rcases e with ⟨e, he⟩
    have h012 : e = 0 ∨ e = 1 ∨ e = 2 := by
      clear hEq; revert e he; decide
    rcases h012 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases he with rfl | rfl | rfl
  · exact hne (fV1_comp_proj_injective_on_code hC hx hy (congr_arg (diamondFV1 F) hEq))
  · apply hne
    refine eq_of_transfer_eq hC hx hy (dm_adm_singleton 2 (by decide) (y dmE2))
      (dm_adm_singleton 0 (by decide) (x dmE0)) ?_
    rw [evalTransfer_diamondNetwork_eq F x (dm_adm_singleton 2 (by decide) (y dmE2)),
      evalTransfer_diamondNetwork_eq F y (dm_adm_singleton 0 (by decide) (x dmE0))]
    simp [hEq]
  · apply hne
    refine eq_of_transfer_eq hC hx hy (dm_adm_singleton 1 (by decide) (y dmE1))
      (dm_adm_singleton 0 (by decide) (x dmE0)) ?_
    rw [evalTransfer_diamondNetwork_eq F x (dm_adm_singleton 1 (by decide) (y dmE1)),
      evalTransfer_diamondNetwork_eq F y (dm_adm_singleton 0 (by decide) (x dmE0))]
    simp [hEq]

/-- Any two distinct codewords `x, y` in an unambiguous outer code `C` on
`(diamondNetwork, diamondAdversary, F)` have Hamming distance equal to `3`. -/
theorem hammingDist_eq_three_of_isUnambiguous_diamondNetwork
    {A : Type*} [Nonempty A] [DecidableEq A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _))
    {x y : diamondNetwork.graph.outEdges diamondNetwork.source → A}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    hammingDist x y = 3 := by
  rw [hammingDist]
  have hfilter :
      Finset.univ.filter (fun i : diamondNetwork.graph.outEdges diamondNetwork.source ↦
        x i ≠ y i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ coord_ne_of_isUnambiguous_diamondNetwork hC hx hy hne i
  rw [hfilter, Finset.card_univ]
  decide

/-- **Claim A (``)**:
for any unambiguous outer code `C` on `(diamondNetwork, diamondAdversary, F)`, `|\pi(C)| = |C|`. -/
theorem claimA_card_proj_eq_card {A : Type*} [Nonempty A] [DecidableEq A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _)) :
    (C.image diamondProjFirst).card = C.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
  by_contra hne
  exact coord_ne_of_isUnambiguous_diamondNetwork hC hx hy hne dmE0 hxy

/-- **Claim B (``)**:
for any unambiguous outer code `C` on `(diamondNetwork, diamondAdversary, F)`, the restriction of
`F_{V₁}` to `\pi(C)` is injective. -/
theorem claimB_injOn_fV1_proj {A : Type*} [Nonempty A] [DecidableEq A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _)) :
    Set.InjOn (diamondFV1 F) (C.image diamondProjFirst) := by
  intro a₁ ha₁ a₂ ha₂ hF
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₁) with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₂) with ⟨y, hy, rfl⟩
  exact congr_arg diamondProjFirst (fV1_comp_proj_injective_on_code hC hx hy hF)

/-- Precedence witness confirming `Ω[D, A_D, F, {e₁, e₂, e₃} → {e₅}]` (`BR.tex` line 449) is
well-defined: `out(S)` precedes `{4}`. -/
theorem isEdgeSetPreceding_diamond_outS_e5 :
    IsEdgeSetPreceding diamondNetwork
      (diamondNetwork.graph.outEdges diamondNetwork.source) {4} := by
  rw [isEdgeSetPreceding_def, edgeSetPrecedes_iff]
  refine ⟨⟨0, by decide⟩, ⟨4, by decide⟩, fun e' he' ↦ ?_⟩
  rcases Finset.mem_singleton.mp he' with rfl
  right
  intro hreach
  rw [reachesAvoiding_def] at hreach
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨_, ⟨e₀, he₀, hs₀, _⟩, _⟩
  · revert heq; decide
  · exact he₀ (Finset.mem_coe.mpr ((diamondNetwork.graph.mem_outEdges .S e₀).mpr hs₀))

/-- The transfer channel `Ω := Ω[D, A_D, F, out(S) → {e₅}]` from the source outgoing edges to
edge `e₅ = 4`. -/
noncomputable def diamondLowerChannel {A : Type*} [Nonempty A]
    (F : diamondNetwork.NetworkCode A) :
    AdversarialChannel (diamondNetwork.graph.outEdges diamondNetwork.source → A)
      (({4} : Finset (Fin 5)) → A) :=
  diamondNetwork.transferChannel diamondAdversary A diamondNetwork_isAcyclic F
    (diamondNetwork.graph.outEdges diamondNetwork.source) {4}

private def dmSubE4 : ({4} : Finset (Fin 5)) := ⟨4, by decide⟩

private theorem mem_diamondLowerChannel_iff {A : Type*} [Nonempty A]
    (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A)
    (w : ({4} : Finset (Fin 5)) → A) :
    w ∈ diamondLowerChannel F x ↔
      ∃ err : Fin 5 → Option A, diamondAdversary.IsAdmissible err ∧
        w = fun _ ↦ diamondFV2 F
          (match err 1 with | some a => a | none => x dmE1)
          (match err 2 with | some a => a | none => x dmE2) := by
  rw [diamondLowerChannel, diamondNetwork.mem_transferChannel_iff]
  constructor <;> rintro ⟨err, hadm, rfl⟩ <;> refine ⟨err, hadm, ?_⟩ <;> ext ⟨e', he'⟩ <;>
    rcases Finset.mem_singleton.mp he' with rfl
  · exact evalOut_dm_four F x (dm_adm_not_four hadm)
  · exact (evalOut_dm_four F x (dm_adm_not_four hadm)).symm

/-- Finite set `Ω(x)` of possible outputs exiting edge `e₅ = 4` on input `x`. -/
noncomputable def diamondLowerTransferFinset {A : Type*} [Fintype A] [Nonempty A]
    (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A) :
    Finset (({4} : Finset (Fin 5)) → A) :=
  (Set.toFinite (diamondLowerChannel F x)).toFinset

private theorem mem_diamondLowerTransferFinset_iff {A : Type*} [Fintype A] [Nonempty A]
    (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A)
    (w : ({4} : Finset (Fin 5)) → A) :
    w ∈ diamondLowerTransferFinset F x ↔ w ∈ diamondLowerChannel F x :=
  Set.Finite.mem_toFinset _

private theorem diamondLowerTransferFinset_eq {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (F : diamondNetwork.NetworkCode A)
    (x : diamondNetwork.graph.outEdges diamondNetwork.source → A) :
    diamondLowerTransferFinset F x =
      (Finset.univ.image (fun a : A ↦ (fun _ : ({4} : Finset (Fin 5)) ↦
          diamondFV2 F a (x dmE2))) ∪
        Finset.univ.image (fun a : A ↦ (fun _ : ({4} : Finset (Fin 5)) ↦
          diamondFV2 F (x dmE1) a))) := by
  ext w
  rw [mem_diamondLowerTransferFinset_iff, mem_diamondLowerChannel_iff, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨err, hadm, rfl⟩
    have hcard := dm_adm_card_le_one hadm
    cases h1 : err 1 with
    | some a₁ =>
      have h2 := err_not_two_of_zero hcard (by decide : (1 : Fin 5) ≠ 2) (by simp [h1])
      left; exact ⟨a₁, Finset.mem_univ _, by simp [h2]⟩
    | none =>
      cases h2 : err 2 with
      | some a₂ => right; exact ⟨a₂, Finset.mem_univ _, rfl⟩
      | none => left; exact ⟨x dmE1, Finset.mem_univ _, rfl⟩
  · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩)
    · refine ⟨fun e ↦ if e = 1 then some a else none,
        dm_adm_singleton 1 (by decide) a, ?_⟩
      ext ⟨e', he'⟩; rcases Finset.mem_singleton.mp he' with rfl; rfl
    · refine ⟨fun e ↦ if e = 2 then some a else none,
        dm_adm_singleton 2 (by decide) a, ?_⟩
      ext ⟨e', he'⟩; rcases Finset.mem_singleton.mp he' with rfl; rfl

/-- **Claim C (``)**:
there exists at most one codeword `x ∈ C` for which `|Ω(x)| ≤ 1` (equivalently `|Ω(x)| = 1`). -/
theorem claimC_at_most_one_lowerTransfer_card_le_one {A : Type*} [Fintype A] [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _))
    {x y : diamondNetwork.graph.outEdges diamondNetwork.source → A} (hx : x ∈ C) (hy : y ∈ C)
    (hcard_x : (diamondLowerTransferFinset F x).card ≤ 1)
    (hcard_y : (diamondLowerTransferFinset F y).card ≤ 1) :
    x = y := by
  classical
  have hx₁_mem : (fun _ : ({4} : Finset (Fin 5)) ↦ diamondFV2 F (x dmE1) (x dmE2)) ∈
      diamondLowerTransferFinset F x := by
    rw [diamondLowerTransferFinset_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x dmE2, Finset.mem_univ _, rfl⟩)
  have hx₂_mem : (fun _ : ({4} : Finset (Fin 5)) ↦ diamondFV2 F (x dmE1) (y dmE2)) ∈
      diamondLowerTransferFinset F x := by
    rw [diamondLowerTransferFinset_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y dmE2, Finset.mem_univ _, rfl⟩)
  have hy₁_mem : (fun _ : ({4} : Finset (Fin 5)) ↦ diamondFV2 F (x dmE1) (y dmE2)) ∈
      diamondLowerTransferFinset F y := by
    rw [diamondLowerTransferFinset_eq]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x dmE1, Finset.mem_univ _, rfl⟩)
  have hy₂_mem : (fun _ : ({4} : Finset (Fin 5)) ↦ diamondFV2 F (y dmE1) (y dmE2)) ∈
      diamondLowerTransferFinset F y := by
    rw [diamondLowerTransferFinset_eq]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y dmE1, Finset.mem_univ _, rfl⟩)
  have hx_eq : diamondFV2 F (x dmE1) (x dmE2) = diamondFV2 F (x dmE1) (y dmE2) :=
    congr_fun (Finset.card_le_one.mp hcard_x _ hx₁_mem _ hx₂_mem) dmSubE4
  have hy_eq : diamondFV2 F (x dmE1) (y dmE2) = diamondFV2 F (y dmE1) (y dmE2) :=
    congr_fun (Finset.card_le_one.mp hcard_y _ hy₁_mem _ hy₂_mem) dmSubE4
  refine eq_of_transfer_eq hC hx hy dm_adm_empty_eq_none
    (dm_adm_singleton 0 (by decide) (x dmE0)) ?_
  rw [evalTransfer_diamondNetwork_eq F x dm_adm_empty_eq_none,
    evalTransfer_diamondNetwork_eq F y (dm_adm_singleton 0 (by decide) (x dmE0))]
  change diamondPairVec (diamondFV1 F (x dmE0)) (diamondFV2 F (x dmE1) (x dmE2)) =
    diamondPairVec (diamondFV1 F (x dmE0)) (diamondFV2 F (y dmE1) (y dmE2))
  rw [hx_eq.trans hy_eq]

private theorem two_mul_card_le_sum_lowerTransfer_add_one {A : Type*} [Fintype A] [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _)) :
    2 * C.card ≤ (∑ x ∈ C, (diamondLowerTransferFinset F x).card) + 1 := by
  classical
  by_cases hex : ∃ x₀ ∈ C, (diamondLowerTransferFinset F x₀).card ≤ 1
  · rcases hex with ⟨x₀, hx₀, hle₀⟩
    have hpos₀ : 1 ≤ (diamondLowerTransferFinset F x₀).card := by
      refine Finset.card_pos.mpr ?_
      rw [diamondLowerTransferFinset_eq]
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x₀ dmE1, Finset.mem_univ _, rfl⟩)⟩
    have hgt : ∀ x ∈ C.erase x₀, 2 ≤ (diamondLowerTransferFinset F x).card := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxC⟩
      by_contra hlt; push Not at hlt
      exact hne (claimC_at_most_one_lowerTransfer_card_le_one hC hxC hx₀ (by omega) hle₀)
    have hsum_erase : 2 * (C.erase x₀).card ≤
        ∑ x ∈ C.erase x₀, (diamondLowerTransferFinset F x).card := by
      calc 2 * (C.erase x₀).card
        _ = ∑ _x ∈ C.erase x₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ C.erase x₀, (diamondLowerTransferFinset F x).card := Finset.sum_le_sum hgt
    have hsplit : (∑ x ∈ C, (diamondLowerTransferFinset F x).card) =
        (diamondLowerTransferFinset F x₀).card +
          ∑ x ∈ C.erase x₀, (diamondLowerTransferFinset F x).card :=
      (Finset.add_sum_erase C _ hx₀).symm
    have hcard_erase : (C.erase x₀).card + 1 = C.card := Finset.card_erase_add_one hx₀
    omega
  · push Not at hex
    have hsum : 2 * C.card ≤ ∑ x ∈ C, (diamondLowerTransferFinset F x).card := by
      calc 2 * C.card
        _ = ∑ _x ∈ C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ C, (diamondLowerTransferFinset F x).card :=
            Finset.sum_le_sum fun x hx ↦ hex x hx
    omega

/-- **The Diamond Network Quadratic Converse (Natural-Number Form)**:
for any finite alphabet `A`, any network code `F`, and any unambiguous outer code `C` for
`(diamondNetwork, diamondAdversary, F)`, `|C|² + |C| ≤ |A|² + 1`. -/
theorem card_sq_add_card_le_card_sq_add_one_of_isUnambiguous_diamondNetwork
    {A : Type*} [Fintype A] [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _)) :
    C.card ^ 2 + C.card ≤ (Fintype.card A) ^ 2 + 1 := by
  classical
  let Ω'' : (diamondNetwork.graph.outEdges diamondNetwork.source → A) →
      Finset (diamondNetwork.graph.inEdges .T → A) :=
    fun x ↦ (diamondNetwork.transferChannel diamondAdversary A diamondNetwork_isAcyclic F
      (diamondNetwork.graph.outEdges diamondNetwork.source)
      (diamondNetwork.graph.inEdges .T) x).toFinset
  have hpointwise : ∀ x ∈ C,
      (diamondLowerTransferFinset F x).card + C.card ≤ (Ω'' x).card + 1 := by
    intro x hx
    let Ω₁'' : Finset (diamondNetwork.graph.inEdges .T → A) :=
      (Ω'' x).filter fun z ↦ z dmE3 = diamondFV1 F (x dmE0)
    let Ω₂'' : Finset (diamondNetwork.graph.inEdges .T → A) :=
      (Ω'' x).filter fun z ↦ z dmE4 = diamondFV2 F (x dmE1) (x dmE2)
    have hΩ₁_card : (diamondLowerTransferFinset F x).card ≤ Ω₁''.card := by
      let φ : (({4} : Finset (Fin 5)) → A) → (diamondNetwork.graph.inEdges .T → A) :=
        fun w ↦ diamondPairVec (diamondFV1 F (x dmE0)) (w dmSubE4)
      have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦ by
        ext ⟨e', he'⟩; rcases Finset.mem_singleton.mp he' with rfl
        exact diamondPairVec_inj_right h
      have himg_sub : (diamondLowerTransferFinset F x).image φ ⊆ Ω₁'' := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rw [diamondLowerTransferFinset_eq, Finset.mem_union,
          Finset.mem_image, Finset.mem_image] at hw
        refine Finset.mem_filter.mpr ⟨?_, by simp [φ, diamondPairVec, dmE3]⟩
        rw [Set.mem_toFinset, diamondNetwork.mem_transferChannel_iff]
        rcases hw with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
        · refine ⟨fun e ↦ if e = 1 then some a else none,
            dm_adm_singleton 1 (by decide) a, ?_⟩
          rw [evalTransfer_diamondNetwork_eq F x (dm_adm_singleton 1 (by decide) a)]
          rfl
        · refine ⟨fun e ↦ if e = 2 then some a else none,
            dm_adm_singleton 2 (by decide) a, ?_⟩
          rw [evalTransfer_diamondNetwork_eq F x (dm_adm_singleton 2 (by decide) a)]
          rfl
      calc (diamondLowerTransferFinset F x).card
        _ = ((diamondLowerTransferFinset F x).image φ).card :=
            (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ Ω₁''.card := Finset.card_le_card himg_sub
    have hΩ₂_card : C.card ≤ Ω₂''.card := by
      let ψ : (diamondNetwork.graph.outEdges diamondNetwork.source → A) →
          (diamondNetwork.graph.inEdges .T → A) :=
        fun x' ↦ diamondPairVec (diamondFV1 F (x' dmE0)) (diamondFV2 F (x dmE1) (x dmE2))
      have hψ_inj : Set.InjOn ψ C := fun x₁ hx₁ x₂ hx₂ h ↦
        fV1_comp_proj_injective_on_code hC hx₁ hx₂ (diamondPairVec_inj_left h)
      have himg_sub : C.image ψ ⊆ Ω₂'' := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x', _, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, by simp [ψ, diamondPairVec, dmE4]⟩
        rw [Set.mem_toFinset, diamondNetwork.mem_transferChannel_iff]
        refine ⟨fun e ↦ if e = 0 then some (x' dmE0) else none,
          dm_adm_singleton 0 (by decide) (x' dmE0), ?_⟩
        rw [evalTransfer_diamondNetwork_eq F x (dm_adm_singleton 0 (by decide) (x' dmE0))]
        rfl
      calc C.card = (C.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
        _ ≤ Ω₂''.card := Finset.card_le_card himg_sub
    have hinter_sub : Ω₁'' ∩ Ω₂'' ⊆
        {diamondPairVec (diamondFV1 F (x dmE0)) (diamondFV2 F (x dmE1) (x dmE2))} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hz₁, hz₂⟩
      have h3 : z dmE3 = diamondFV1 F (x dmE0) := (Finset.mem_filter.mp hz₁).2
      have h4 : z dmE4 = diamondFV2 F (x dmE1) (x dmE2) := (Finset.mem_filter.mp hz₂).2
      rw [Finset.mem_singleton]
      ext ⟨e', he'⟩
      rcases dm_inEdges_T_mem e' he' with rfl | rfl
      · simpa [diamondPairVec, dmE3] using h3
      · simpa [diamondPairVec, dmE4] using h4
    have hinter_card : (Ω₁'' ∩ Ω₂'').card ≤ 1 :=
      (Finset.card_le_card hinter_sub).trans (by simp)
    have hunion_card : (Ω₁'' ∪ Ω₂'').card ≤ (Ω'' x).card :=
      Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hadd := Finset.card_union_add_card_inter Ω₁'' Ω₂''
    omega
  have hsum_pointwise :
      (∑ x ∈ C, (diamondLowerTransferFinset F x).card) + C.card ^ 2 ≤
        (∑ x ∈ C, (Ω'' x).card) + C.card := by
    have h1 := Finset.sum_le_sum hpointwise
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, sq] at h1 ⊢
    omega
  have hdisj_Ω'' :
      (C : Set (diamondNetwork.graph.outEdges diamondNetwork.source → A)).PairwiseDisjoint Ω'' := by
    intro x hx y hy hne
    change Disjoint (Ω'' x) (Ω'' y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rw [Set.mem_toFinset] at hzx hzy
    have hdisj := (AdversarialNetwork.isUnambiguousCode_iff _ _ _ _ _ _).mp hC .T (by decide)
    rw [AdversarialChannel.isUnambiguous_iff] at hdisj
    exact Set.disjoint_left.mp (hdisj x hx y hy hne) hzx hzy
  have hsum_Ω'' : (∑ x ∈ C, (Ω'' x).card) ≤ (Fintype.card A) ^ 2 := by
    calc ∑ x ∈ C, (Ω'' x).card
      _ = (C.biUnion Ω'').card := (Finset.card_biUnion hdisj_Ω'').symm
      _ ≤ Fintype.card (diamondNetwork.graph.inEdges .T → A) := Finset.card_le_univ _
      _ = (Fintype.card A) ^ 2 := by
          rw [Fintype.card_fun, Fintype.card_coe]; rfl
  have h2C := two_mul_card_le_sum_lowerTransfer_add_one hC
  omega

/-- **Proposition IV.1 (``, quadratic inequality)**:
for any finite alphabet `A`, any network code `F`, and any unambiguous outer code `C` for
`(diamondNetwork, diamondAdversary, F)`, `|C|² + |C| - 1 - |A|² ≤ 0`. -/
theorem diamondNetwork_quadratic_converse {A : Type*} [Fintype A] [Nonempty A]
    {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _)) :
    (C.card : ℤ) ^ 2 + (C.card : ℤ) - 1 - (Fintype.card A : ℤ) ^ 2 ≤ 0 := by
  have hnat := card_sq_add_card_le_card_sq_add_one_of_isUnambiguous_diamondNetwork hC
  have hint : (C.card : ℤ) ^ 2 + (C.card : ℤ) ≤ (Fintype.card A : ℤ) ^ 2 + 1 := by
    exact_mod_cast hnat
  linarith

/-- **Proposition IV.1 (``, cardinality bound)**:
for any finite alphabet `A`, any network code `F`, and any unambiguous outer code `C` for
`(diamondNetwork, diamondAdversary, F)`, `|C| ≤ |A| - 1`. -/
theorem card_le_card_sub_one_of_isUnambiguous_diamondNetwork {A : Type*} [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {F : diamondNetwork.NetworkCode A}
    {C : Finset (diamondNetwork.graph.outEdges diamondNetwork.source → A)}
    (hC : diamondNetwork.IsUnambiguousCode diamondAdversary A diamondNetwork_isAcyclic F
      (C : Set _)) :
    C.card ≤ Fintype.card A - 1 := by
  have hnat := card_sq_add_card_le_card_sq_add_one_of_isUnambiguous_diamondNetwork hC
  by_contra hgt; push Not at hgt
  have hge : Fintype.card A ≤ C.card := by omega
  have hsq : (Fintype.card A) ^ 2 ≤ C.card ^ 2 := Nat.pow_le_pow_left hge 2
  omega

/-- Maximum cardinality of an unambiguous outer code on `(diamondNetwork, diamondAdversary)` is
`|A| - 1`. -/
theorem maxCodeCard_diamondNetwork (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    diamondNetwork.maxCodeCard diamondAdversary A diamondNetwork_isAcyclic =
      Fintype.card A - 1 := by
  apply le_antisymm
  · rcases diamondNetwork.exists_isUnambiguousCode_card_eq_maxCodeCard
      diamondAdversary A diamondNetwork_isAcyclic with ⟨F, C, _, hcard, hC⟩
    rw [← hcard]
    exact card_le_card_sub_one_of_isUnambiguous_diamondNetwork hA hC
  · exact card_sub_one_le_maxCodeCard_diamondNetwork A hA

/-- **Theorem IV.2 (Exact One-Shot Capacity of the Diamond Network)**:
for any finite alphabet `A` with `|A| ≥ 2`, `C₁(D, A_D) = log_{|A|}(|A| - 1)`. -/
theorem oneShotCapacity_diamondNetwork (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    diamondNetwork.oneShotCapacity diamondAdversary A diamondNetwork_isAcyclic =
      Real.logb (Fintype.card A) (Fintype.card A - 1 : ℕ) := by
  rw [diamondNetwork.oneShotCapacity_def, maxCodeCard_diamondNetwork A hA]

/-- The one-shot capacity `C₁(D, A_D) = log_{|A|}(|A| - 1)` of the Diamond Network is strictly
less than the Singleton Cut-Set Bound `1` for every finite alphabet `A` with `|A| ≥ 2`. -/
theorem oneShotCapacity_diamondNetwork_lt_one (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) :
    diamondNetwork.oneShotCapacity diamondAdversary A diamondNetwork_isAcyclic < 1 := by
  rw [oneShotCapacity_diamondNetwork A hA]
  have hb : (1 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hpos : (0 : ℝ) < ((Fintype.card A - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card A - 1)
  have hlt : ((Fintype.card A - 1 : ℕ) : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast (by omega : Fintype.card A - 1 < Fintype.card A)
  calc Real.logb (Fintype.card A) (Fintype.card A - 1 : ℕ)
    _ < Real.logb (Fintype.card A) (Fintype.card A) :=
        (Real.logb_lt_logb_iff hb hpos (by linarith)).mpr hlt
    _ = 1 := by
        rw [Real.logb, div_self (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (ne_of_gt hb))]

end Papers.arxiv_2107_02144
