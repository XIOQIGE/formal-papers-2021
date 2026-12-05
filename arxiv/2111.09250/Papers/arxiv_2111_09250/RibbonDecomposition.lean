module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.RibbonSplitting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Approximate PSD Ribbon Decomposition (`lem:fullribbondecomposition`)

Exact algebraic formalization of Section 6.2 (`psdness.tex:386-465`) and Appendix C
(`appendix-decomposition.tex:1-197`) of `arXiv:2111.09250`:

- `properRibbonsLe`, `validRibbons`, `validLeftRibbons`, `validMiddleRibbons`,
  `renormalizedMomentMatrix_eq_sum_validRibbons`.
- `chainRibbon`, `chainCoeff`, `IsValidMidIntChain`, `validMidIntChains`,
  `validMidIntChains_eq_empty_of_gt`.
- `leftSumMatrix`, `decompF`, `decompI`, `decompTVert`, `decompTEdgeStep`, `decompTVertInit`,
  `decompTEdgeInitAll`.
- `decomp_base`, `decomp_step`, `decompI_eq_zero_of_gt`, and `full_ribbon_decomposition`
  (`lem:fullribbondecomposition`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Exact ribbon decomposition of `renormalizedMomentMatrix` (`lem:fullribbondecomposition`) -/

/-- Canonical proper ribbon constructed from a vertex-edge pair `(V, H)` and boundaries `I, J`. -/
@[expose]
def ribbonOfPair {n : ℕ} (I J V : Finset (Fin n)) (H : Finset (NonDiagEdge n))
    (hI : I ⊆ V) (hJ : J ⊆ V) (hH : H ⊆ edgesInside V) : Ribbon n :=
  ⟨V, H.val, I, J, hI, hJ,
    fun _e he v hv ↦ (mem_edgesInside.mp (hH (Finset.mem_def.mpr he))) v hv⟩

/-- Finite set of all proper ribbons on `Fin n` with `|A| ≤ d`, `|B| ≤ d`, `|V| ≤ D_V`. -/
noncomputable def properRibbonsLe (n d D_V : ℕ) : Finset (Ribbon n) := by
  classical
  let allPairs :=
    ((Finset.univ : Finset (SubsetsLe n d)) ×ˢ (Finset.univ : Finset (SubsetsLe n d))) ×ˢ
      ((Finset.univ : Finset (Finset (Fin n))) ×ˢ
        (Finset.univ : Finset (Finset (NonDiagEdge n))))
  let valid := allPairs.filter fun p ↦
    p.1.1.1 ⊆ p.2.1 ∧ p.1.2.1 ⊆ p.2.1 ∧ p.2.1.card ≤ D_V ∧ p.2.2 ⊆ edgesInside p.2.1
  exact valid.attach.image fun ⟨p, hp⟩ ↦
    have h := (Finset.mem_filter.mp hp).2
    ribbonOfPair p.1.1.1 p.1.2.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2.2

/-- Membership characterization of `properRibbonsLe`. -/
theorem mem_properRibbonsLe {n d D_V : ℕ} {R : Ribbon n} :
    R ∈ properRibbonsLe n d D_V ↔
      R.IsProper ∧ R.A.card ≤ d ∧ R.B.card ≤ d ∧ R.V.card ≤ D_V := by
  classical
  unfold properRibbonsLe
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := (Finset.mem_filter.mp hp).2
    refine ⟨Ribbon.isProper_iff.mpr p.2.2.nodup, p.1.1.2, p.1.2.2, h.2.2.1⟩
  · rintro ⟨hprop, hAd, hBd, hDV⟩
    let p : (SubsetsLe n d × SubsetsLe n d) × (Finset (Fin n) × Finset (NonDiagEdge n)) :=
      ((⟨R.A, hAd⟩, ⟨R.B, hBd⟩), (R.V, R.edgeSupport))
    refine ⟨p, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨by simp, R.hA, R.hB, hDV, fun e he ↦ ?_⟩
      exact mem_edgesInside.mpr fun v hv ↦ R.hE e (Multiset.mem_toFinset.mp he) v hv
    · refine Ribbon.ext rfl ?_ rfl rfl
      simp only [ribbonOfPair, p, Ribbon.edgeSupport_eq]
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hprop)]

/-- Finite set `𝒮` of connected-truncated valid proper ribbons (`def:moment-matrix`). -/
@[expose] noncomputable def validRibbons (n d D_V : ℕ) : Finset (Ribbon n) := by
  classical
  exact (properRibbonsLe n d D_V).filter fun R ↦
    ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.simpleGraph.Reachable v u

/-- Finite set `ℒ` of valid left ribbons (`|A|, |B| ≤ d`, `|V| ≤ D_V`, `L.IsLeft`). -/
@[expose] noncomputable def validLeftRibbons (n d D_V : ℕ) : Finset (Ribbon n) := by
  classical
  exact (properRibbonsLe n d D_V).filter fun L ↦ L.IsLeft

/-- Membership characterization for `validLeftRibbons`. -/
theorem mem_validLeftRibbons {n d D_V : ℕ} {L : Ribbon n} :
    L ∈ validLeftRibbons n d D_V ↔ L ∈ properRibbonsLe n d D_V ∧ L.IsLeft := by
  classical simp [validLeftRibbons]

/-- Finite set `ℳ` of valid middle ribbons (`|A|, |B| ≤ d`, `|V| ≤ D_V`, `T.IsMiddle`, connected
to `T.A ∪ T.B`). -/
@[expose] noncomputable def validMiddleRibbons (n d D_V : ℕ) : Finset (Ribbon n) := by
  classical
  exact (validRibbons n d D_V).filter fun T ↦ T.IsMiddle

/-- **Identity (`psdness.tex:426`)**:
`renormalizedMomentMatrix` equals the sum of `λ_R • M_R` over all valid ribbons `R ∈ 𝒮`. -/
theorem renormalizedMomentMatrix_eq_sum_validRibbons (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    renormalizedMomentMatrix n d D_V k p ω =
      ∑ R ∈ validRibbons n d D_V, ribbonCoeff k p R • R.subMatrix d p ω := by
  classical
  ext I J
  simp only [renormalizedMomentMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Ribbon.subMatrix_apply]
  have hfilt : ∑ R ∈ validRibbons n d D_V,
        ribbonCoeff k p R * (if I.1 = R.A ∧ J.1 = R.B then pBiasedCharMultiset p R.E ω else 0) =
      ∑ R ∈ (validRibbons n d D_V).filter (fun R ↦ R.A = I.1 ∧ R.B = J.1),
        ribbonCoeff k p R * pBiasedCharMultiset p R.E ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    by_cases h : R.A = I.1 ∧ R.B = J.1
    · simp [h.1, h.2]
    · have h' : ¬ (I.1 = R.A ∧ J.1 = R.B) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      simp [h, h']
  rw [hfilt]
  refine Finset.sum_bij (fun pair hp ↦
    have h := (Finset.mem_filter.mp hp).2
    ribbonOfPair I.1 J.1 pair.1 pair.2
      (Finset.subset_union_left.trans h.1) (Finset.subset_union_right.trans h.1) h.2.2.1)
    ?_ ?_ ?_ ?_
  · intro ⟨V, H⟩ hp
    have h := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨Ribbon.isProper_iff.mpr H.nodup, I.2, J.2, h.2.1⟩, ?_⟩, rfl, rfl⟩
    intro v hv
    obtain ⟨u, hu, hvu⟩ := h.2.2.2 v hv
    refine ⟨u, hu, ?_⟩
    have hG_eq : (ribbonOfPair I.1 J.1 V H
        (Finset.subset_union_left.trans h.1) (Finset.subset_union_right.trans h.1)
        h.2.2.1).simpleGraph = simpleGraphOfEdges H := by
      ext a b; simp [Ribbon.simpleGraph_adj, ribbonOfPair]
    rwa [hG_eq]
  · intro ⟨V₁, H₁⟩ _ ⟨V₂, H₂⟩ _ hEq
    have hV : V₁ = V₂ := congrArg Ribbon.V hEq
    have hE : H₁.val = H₂.val := congrArg Ribbon.E hEq
    exact Prod.ext hV (Finset.val_injective hE)
  · intro R hR
    obtain ⟨hRval, hRA, hRB⟩ := Finset.mem_filter.mp hR
    obtain ⟨hRprop, hRconn⟩ := Finset.mem_filter.mp hRval
    obtain ⟨hprop, _, _, hDV⟩ := mem_properRibbonsLe.mp hRprop
    have hp : (R.V, R.edgeSupport) ∈ validVertexEdgePairs n D_V (I.1 ∪ J.1) := by
      refine Finset.mem_filter.mpr ⟨by simp, ?_, hDV, ?_, ?_⟩
      · rw [← hRA, ← hRB]; exact Finset.union_subset R.hA R.hB
      · intro e he; exact mem_edgesInside.mpr fun v hv ↦ R.hE e (Multiset.mem_toFinset.mp he) v hv
      · intro v hv
        obtain ⟨u, hu, hvu⟩ := hRconn v hv
        refine ⟨u, by rwa [hRA, hRB] at hu, ?_⟩
        have hG_eq : simpleGraphOfEdges R.edgeSupport = R.simpleGraph := by
          ext a b; simp [Ribbon.simpleGraph_adj, Ribbon.edgeSupport_eq]
        rwa [hG_eq]
    refine ⟨(R.V, R.edgeSupport), hp, ?_⟩
    ext x
    · rfl
    · simp only [ribbonOfPair, Ribbon.edgeSupport_eq]
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hprop)]
    · simp [ribbonOfPair, hRA]
    · simp [ribbonOfPair, hRB]
  · intro ⟨V, H⟩ hp
    simp only [ribbonCoeff_eq, ribbonOfPair]
    congr 1
    have hchar : ∀ S : Finset (NonDiagEdge n),
        pBiasedCharSet p S ω = pBiasedCharMultiset p S.val ω := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [pBiasedCharSet_eq_prod, pBiasedCharMultiset_zero]
      | @insert e S' he ih =>
        rw [Finset.insert_val_of_notMem he, pBiasedCharMultiset_cons, pBiasedCharSet_eq_prod,
          Finset.prod_insert he, ← pBiasedCharSet_eq_prod, ih]
    exact hchar H

/-- Proper-composition vertex count of a left ribbon `L` followed by a list of left ribbons `Gs`:
`|V(L ⊙ G_k ⊙ ⋯ ⊙ G_1)|` (`appendix-decomposition.tex:94`). -/
@[expose]
def properVertsWith {n : ℕ} (L : Ribbon n) : List (Ribbon n) → ℕ
  | [] => L.V.card
  | G :: rest => (L.V.card - L.B.card) + properVertsWith G rest

/-- Base equation for `properVertsWith`. -/
@[simp] theorem properVertsWith_nil {n : ℕ} (L : Ribbon n) :
    properVertsWith L [] = L.V.card := rfl

/-- Step equation for `properVertsWith`. -/
@[simp] theorem properVertsWith_cons {n : ℕ} (L G : Ribbon n) (rest : List (Ribbon n)) :
    properVertsWith L (G :: rest) = (L.V.card - L.B.card) + properVertsWith G rest := rfl

/-- Proper-composition vertex count of a list of left ribbons `G_k ⊙ ⋯ ⊙ G_1` (`0` when empty). -/
@[expose]
def properVertsList {n : ℕ} : List (Ribbon n) → ℕ
  | [] => 0
  | G :: rest => properVertsWith G rest

/-- Base equation for `properVertsList`. -/
@[simp] theorem properVertsList_nil {n : ℕ} : properVertsList ([] : List (Ribbon n)) = 0 := rfl

/-- Step equation for `properVertsList`. -/
@[simp] theorem properVertsList_cons {n : ℕ} (G : Ribbon n) (rest : List (Ribbon n)) :
    properVertsList (G :: rest) = properVertsWith G rest := rfl

/-- Exact invariance of `properVertsWith` under splitting `L = L₂ ∘ G` properly. -/
theorem properVertsWith_comp {n : ℕ} {L₂ G : Ribbon n} (hcomp : L₂.ProperlyComposable G)
    (rest : List (Ribbon n)) :
    properVertsWith (L₂.comp G hcomp.1) rest = properVertsWith L₂ (G :: rest) := by
  have hV : (L₂.V ∪ G.V).card + L₂.B.card = L₂.V.card + G.V.card := by
    have h := Finset.card_union_add_card_inter L₂.V G.V
    rw [hcomp.2] at h; exact h
  have hL₂B : L₂.B.card ≤ L₂.V.card := Finset.card_le_card L₂.hB
  have hGB : G.B.card ≤ G.V.card := Finset.card_le_card G.hB
  cases rest with
  | nil =>
    simp only [properVertsWith, Ribbon.comp_V]
    omega
  | cons G' rs =>
    simp only [properVertsWith, Ribbon.comp_V, Ribbon.comp_B]
    omega

/-- `properVertsList` is bounded by `properVertsWith`. -/
theorem properVertsList_le_properVertsWith {n : ℕ} (L : Ribbon n) (Gs : List (Ribbon n)) :
    properVertsList Gs ≤ properVertsWith L Gs := by
  cases Gs with
  | nil => simp [properVertsList]
  | cons G rest => simp [properVertsList, properVertsWith]

/-- Composition ribbon `G_j ∘ ⋯ ∘ G_1 ∘ T ∘ G'_1ᵀ ∘ ⋯ ∘ G'_jᵀ` for a valid middle-intersection
chain `((G_j, G'_j) :: ⋯ :: (G_1, G'_1), T)`. -/
@[expose] def chainRibbon {n : ℕ} : List (Ribbon n × Ribbon n) → Ribbon n → Ribbon n
  | [], T => T
  | (G, G') :: rest, T =>
    let Tprev := chainRibbon rest T
    { V := G.V ∪ Tprev.V ∪ G'.V
      E := G.E + Tprev.E + G'.E
      A := G.A
      B := G'.A
      hA := G.hA.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      hB := G'.hA.trans Finset.subset_union_right
      hE := fun e he v hv ↦ by
        simp only [Multiset.mem_add] at he
        rcases he with (hG | hT) | hG'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (G.hE e hG v hv))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Tprev.hE e hT v hv))
        · exact Finset.mem_union_right _ (G'.hE e hG' v hv) }

/-- Base equation for `chainRibbon`. -/
@[simp] theorem chainRibbon_nil {n : ℕ} (T : Ribbon n) : chainRibbon [] T = T := rfl

/-- Vertex set of a cons `chainRibbon`. -/
@[simp] theorem chainRibbon_cons_V {n : ℕ} (G G' : Ribbon n) (rest : List (Ribbon n × Ribbon n))
    (T : Ribbon n) : (chainRibbon ((G, G') :: rest) T).V = G.V ∪ (chainRibbon rest T).V ∪ G'.V :=
  rfl

/-- Edge multiset of a cons `chainRibbon`. -/
@[simp] theorem chainRibbon_cons_E {n : ℕ} (G G' : Ribbon n) (rest : List (Ribbon n × Ribbon n))
    (T : Ribbon n) : (chainRibbon ((G, G') :: rest) T).E = G.E + (chainRibbon rest T).E + G'.E :=
  rfl

/-- Left boundary of a cons `chainRibbon`. -/
@[simp] theorem chainRibbon_cons_A {n : ℕ} (G G' : Ribbon n) (rest : List (Ribbon n × Ribbon n))
    (T : Ribbon n) : (chainRibbon ((G, G') :: rest) T).A = G.A := rfl

/-- Right boundary of a cons `chainRibbon`. -/
@[simp] theorem chainRibbon_cons_B {n : ℕ} (G G' : Ribbon n) (rest : List (Ribbon n × Ribbon n))
    (T : Ribbon n) : (chainRibbon ((G, G') :: rest) T).B = G'.A := rfl

/-- Product of individual ribbon coefficients along a chain `λ_{G_j ⊙ ⋯ ⊙ T ⊙ ⋯ ⊙ G'_jᵀ}`. -/
@[expose] noncomputable def chainCoeff {n : ℕ} (k p : ℝ) : List (Ribbon n × Ribbon n) → Ribbon n → ℝ
  | [], T => ribbonCoeff k p T
  | (G, G') :: rest, T => ribbonCoeff k p G * chainCoeff k p rest T * ribbonCoeff k p G'

/-- Base equation for `chainCoeff`. -/
@[simp] theorem chainCoeff_nil {n : ℕ} (k p : ℝ) (T : Ribbon n) :
    chainCoeff k p [] T = ribbonCoeff k p T := rfl

/-- Step equation for `chainCoeff`. -/
@[simp] theorem chainCoeff_cons {n : ℕ} (k p : ℝ) (G G' : Ribbon n)
    (rest : List (Ribbon n × Ribbon n)) (T : Ribbon n) :
    chainCoeff k p ((G, G') :: rest) T =
      ribbonCoeff k p G * chainCoeff k p rest T * ribbonCoeff k p G' := rfl

/-- Predicate characterizing valid depth-`j` middle-intersection chains (`midint^{(j)}_T` in
`appendix-decomposition.tex:88-91`) satisfying the vertex and edge bounds. -/
@[expose] def IsValidMidIntChain {n : ℕ} (d D_V C : ℕ) :
    ℕ → List (Ribbon n × Ribbon n) → Ribbon n → Prop
  | 0, pairs, T =>
      pairs = [] ∧ T ∈ validMiddleRibbons n d D_V ∧ T.midEdges.card ≤ T.V.card + C * d
  | j + 1, pairs, T =>
      ∃ G G' rest, pairs = (G, G') :: rest ∧
        IsValidMidIntChain d D_V C j rest T ∧
        G ∈ validLeftRibbons n d D_V ∧ G' ∈ validLeftRibbons n d D_V ∧
        IsMiddleIntersectionRibbon G (chainRibbon rest T) G' ∧
        properVertsList (G :: rest.map Prod.fst) ≤ D_V ∧
        properVertsList (G' :: rest.map Prod.snd) ≤ D_V ∧
        G.midEdges.card ≤ G.V.card + C * d ∧ G'.midEdges.card ≤ G'.V.card + C * d

/-- Every valid depth-`j` middle-intersection chain yields a `MiddleIntChain` witness. -/
theorem validMidIntChain_to_chain {n d D_V C j : ℕ} {pairs : List (Ribbon n × Ribbon n)}
    {T : Ribbon n} (h : IsValidMidIntChain d D_V C j pairs T) :
    Nonempty (MiddleIntChain T j (chainRibbon pairs T)) := by
  induction j generalizing pairs with
  | zero =>
    obtain ⟨rfl, _, _⟩ := h
    exact ⟨MiddleIntChain.base⟩
  | succ j' ih =>
    obtain ⟨G, G', rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ := h
    obtain ⟨cprev⟩ := ih hrest
    exact ⟨MiddleIntChain.step cprev G G' hmid⟩

/-- Boundary sizes of `chainRibbon` on a valid chain are at most `d`. -/
theorem validMidIntChain_bd_le {n d D_V C j : ℕ} {pairs : List (Ribbon n × Ribbon n)}
    {T : Ribbon n} (h : IsValidMidIntChain d D_V C j pairs T) :
    (chainRibbon pairs T).A.card ≤ d ∧ (chainRibbon pairs T).B.card ≤ d := by
  classical
  cases j with
  | zero =>
    obtain ⟨rfl, hT, _⟩ := h
    have hTp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
    exact ⟨hTp.2.1, hTp.2.2.1⟩
  | succ j' =>
    obtain ⟨G, G', rest, rfl, _, hG, hG', _, _, _, _, _⟩ := h
    have hGp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hG).1
    have hG'p := mem_properRibbonsLe.mp (Finset.mem_filter.mp hG').1
    exact ⟨hGp.2.1, hG'p.2.1⟩

/-- Termination (`appendix-decomposition.tex:189-196`): no valid chain exists of depth `> 2 * d`. -/
theorem not_validMidIntChain_of_gt {n d D_V C j : ℕ} (hgt : 2 * d < j)
    (pairs : List (Ribbon n × Ribbon n)) (T : Ribbon n) :
    ¬ IsValidMidIntChain d D_V C j pairs T := by
  intro h
  obtain ⟨c⟩ := validMidIntChain_to_chain h
  obtain ⟨hA, hB⟩ := validMidIntChain_bd_le h
  have hle := middleIntChain_depth_le c hA hB
  omega

/-- Finite set of all valid depth-`j` middle-intersection chains. -/
noncomputable def validMidIntChains (n d D_V C : ℕ) :
    ℕ → Finset (List (Ribbon n × Ribbon n) × Ribbon n)
  | 0 => by
      classical
      exact ((validMiddleRibbons n d D_V).filter fun T ↦
        T.midEdges.card ≤ T.V.card + C * d).image fun T ↦ ([], T)
  | j + 1 => by
      classical
      let prev := validMidIntChains n d D_V C j
      let lefts := validLeftRibbons n d D_V
      let cands := (lefts ×ˢ lefts) ×ˢ prev
      let good := cands.filter fun x ↦
        let G := x.1.1; let G' := x.1.2; let rest := x.2.1; let T := x.2.2
        IsMiddleIntersectionRibbon G (chainRibbon rest T) G' ∧
          properVertsList (G :: rest.map Prod.fst) ≤ D_V ∧
          properVertsList (G' :: rest.map Prod.snd) ≤ D_V ∧
          G.midEdges.card ≤ G.V.card + C * d ∧ G'.midEdges.card ≤ G'.V.card + C * d
      exact good.image fun x ↦ ((x.1.1, x.1.2) :: x.2.1, x.2.2)

/-- Membership characterization of `validMidIntChains`. -/
theorem mem_validMidIntChains {n d D_V C j : ℕ} {c : List (Ribbon n × Ribbon n) × Ribbon n} :
    c ∈ validMidIntChains n d D_V C j ↔ IsValidMidIntChain d D_V C j c.1 c.2 := by
  classical
  induction j generalizing c with
  | zero =>
    rcases c with ⟨pairs, T⟩
    simp only [validMidIntChains, IsValidMidIntChain, Finset.mem_image, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨T', ⟨hT', hedge⟩, rfl, rfl⟩; exact ⟨rfl, hT', hedge⟩
    · rintro ⟨rfl, hT, hedge⟩; exact ⟨T, ⟨hT, hedge⟩, rfl, rfl⟩
  | succ j' ih =>
    rcases c with ⟨pairs, T⟩
    simp only [validMidIntChains, IsValidMidIntChain, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨G, G'⟩, ⟨rest, T'⟩⟩, ⟨⟨⟨hG, hG'⟩, hprev⟩, hmid, hV1, hV2, hE1, hE2⟩, rfl, rfl⟩
      exact ⟨G, G', rest, rfl, ih.mp hprev, hG, hG', hmid, hV1, hV2, hE1, hE2⟩
    · rintro ⟨G, G', rest, rfl, hrest, hG, hG', hmid, hV1, hV2, hE1, hE2⟩
      exact ⟨⟨⟨G, G'⟩, ⟨rest, T⟩⟩, ⟨⟨⟨hG, hG'⟩, ih.mpr hrest⟩, hmid, hV1, hV2, hE1, hE2⟩, rfl, rfl⟩

/-- `validMidIntChains` is empty for `j > 2 * d`. -/
theorem validMidIntChains_eq_empty_of_gt {n d D_V C j : ℕ} (hgt : 2 * d < j) :
    validMidIntChains n d D_V C j = ∅ := by
  ext c
  simp only [mem_validMidIntChains, Finset.notMem_empty, iff_false]
  exact not_validMidIntChain_of_gt hgt c.1 c.2

/-- Left-ribbon matrix `L_mat = ∑_{L ∈ ℒ} λ_L M_L`. -/
@[expose] noncomputable def leftSumMatrix (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ L ∈ validLeftRibbons n d D_V, ribbonCoeff k p L • L.subMatrix d p ω

/-- Sum formula for `leftSumMatrix`. -/
theorem leftSumMatrix_eq (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    leftSumMatrix n d D_V k p ω =
      ∑ L ∈ validLeftRibbons n d D_V, ribbonCoeff k p L • L.subMatrix d p ω := rfl

/-- Factored middle-intersection matrix `F_j` (`appendix-decomposition.tex:105-108`). -/
@[expose] noncomputable def decompF (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ c ∈ validMidIntChains n d D_V C j,
    chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω

/-- Sum formula for `decompF`. -/
theorem decompF_eq (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    decompF n d D_V C j k p ω = ∑ c ∈ validMidIntChains n d D_V C j,
      chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω := rfl

/-- Clean non-dependent characterization of properly composable triple `(L, T, L'ᵀ)`. -/
@[expose]
def IsProperlyComposableTriple {n : ℕ} (L T L' : Ribbon n) : Prop :=
  L.B = T.A ∧ T.B = L'.B ∧
    leftIntersectVerts L T L' = ∅ ∧ rightIntersectVerts L T L' = ∅

/-- Characterization of `IsProperlyComposableTriple`. -/
theorem isProperlyComposableTriple_eq {n : ℕ} (L T L' : Ribbon n) :
    IsProperlyComposableTriple L T L' ↔ L.B = T.A ∧ T.B = L'.B ∧
      leftIntersectVerts L T L' = ∅ ∧ rightIntersectVerts L T L' = ∅ := Iff.rfl

/-- `IsProperlyComposableTriple` matches `properlyComposable_triple_iff`. -/
theorem isProperlyComposableTriple_iff {n : ℕ} {L T L' : Ribbon n}
    (h1 : L.B = T.A) (h2 : T.B = L'.B) :
    IsProperlyComposableTriple L T L' ↔
      L.ProperlyComposable T ∧ (L.comp T h1).ProperlyComposable L'.transpose := by
  rw [IsProperlyComposableTriple, properlyComposable_triple_iff L T L' h1 h2]
  simp [h1, h2]

/-- Residual intersection matrix `I_j` at level `j` (`appendix-decomposition.tex:93-97`). -/
noncomputable def decompI (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ @Finset.filter _ (fun x ↦
      IsProperlyComposableTriple x.1.1 (chainRibbon x.1.2.1 x.1.2.2) x.2 ∧
      properVertsWith x.1.1 (x.1.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x.2 (x.1.2.1.map Prod.snd) ≤ D_V) (Classical.decPred _)
      ((validLeftRibbons n d D_V ×ˢ validMidIntChains n d D_V C j) ×ˢ validLeftRibbons n d D_V),
    (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
      (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
        (x.2.subMatrix d p ω)ᵀ)

/-- Too-many-vertices truncation error `T^{vert}_j` at level `j`
(`appendix-decomposition.tex:113-119`). -/
@[expose] noncomputable def decompTVert (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ @Finset.filter _ (fun x ↦ x.1.1.B = (chainRibbon x.1.2.1 x.1.2.2).A ∧
      (chainRibbon x.1.2.1 x.1.2.2).B = x.2.B ∧
      (D_V < properVertsWith x.1.1 (x.1.2.1.map Prod.fst) ∨
        D_V < properVertsWith x.2 (x.1.2.1.map Prod.snd))) (Classical.decPred _)
      ((validLeftRibbons n d D_V ×ˢ validMidIntChains n d D_V C j) ×ˢ validLeftRibbons n d D_V),
    (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
      (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
        (x.2.subMatrix d p ω)ᵀ)

/-- Too-many-edges-in-one-part truncation error `T^{edge}_{j+1}` arising at step `j`
(`appendix-decomposition.tex:178-185`). -/
@[expose] noncomputable def decompTEdgeStep (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ @Finset.filter _ (fun x ↦
      IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ∧
      IsProperlyComposableTriple x.1.1.1
        (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2) x.1.1.2 ∧
      properVertsWith x.1.1.1 (x.1.2.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x.1.1.2 (x.1.2.2 :: x.2.1.map Prod.snd) ≤ D_V ∧
      (x.1.2.1.V.card + C * d < x.1.2.1.midEdges.card ∨
        x.1.2.2.V.card + C * d < x.1.2.2.midEdges.card)) (Classical.decPred _)
      (((validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V) ×ˢ
        (validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V)) ×ˢ
        validMidIntChains n d D_V C j),
    (ribbonCoeff k p x.1.1.1 * chainCoeff k p ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2 *
        ribbonCoeff k p x.1.1.2) •
      (x.1.1.1.subMatrix d p ω *
        (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2).subMatrix d p ω *
        (x.1.1.2.subMatrix d p ω)ᵀ)

/-- Initial too-many-vertices truncation error (`appendix-decomposition.tex:56-58`). -/
@[expose] noncomputable def decompTVertInit (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ @Finset.filter _ (fun x ↦ IsProperlyComposableTriple x.1.1 x.1.2 x.2 ∧
      D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card) (Classical.decPred _)
      ((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ validLeftRibbons n d D_V),
    (ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)

/-- Initial too-many-edges error inside `I_0` (terms with `|L ∪ T ∪ L'| > D_V` already split out,
so `I_0 + T_0 - T_vert_init = ∑_{R ∈ 𝒮} λ_R M_R`!). -/
@[expose] noncomputable def decompTEdgeInitAll (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ @Finset.filter _ (fun x ↦ IsProperlyComposableTriple x.1.1 x.1.2 x.2 ∧
      x.1.2.V.card + C * d < x.1.2.midEdges.card) (Classical.decPred _)
      ((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ validLeftRibbons n d D_V),
    (ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)

/-- Sum formula for `decompTVert`. -/
theorem decompTVert_eq (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    decompTVert n d D_V C j k p ω =
      ∑ x ∈ @Finset.filter _ (fun x ↦ x.1.1.B = (chainRibbon x.1.2.1 x.1.2.2).A ∧
          (chainRibbon x.1.2.1 x.1.2.2).B = x.2.B ∧
          (D_V < properVertsWith x.1.1 (x.1.2.1.map Prod.fst) ∨
            D_V < properVertsWith x.2 (x.1.2.1.map Prod.snd))) (Classical.decPred _)
          ((validLeftRibbons n d D_V ×ˢ validMidIntChains n d D_V C j) ×ˢ
            validLeftRibbons n d D_V),
        (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ) := rfl

/-- Sum formula for `decompTEdgeStep`. -/
theorem decompTEdgeStep_eq (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    decompTEdgeStep n d D_V C j k p ω =
      ∑ x ∈ @Finset.filter _ (fun x ↦
          IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ∧
          IsProperlyComposableTriple x.1.1.1
            (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2) x.1.1.2 ∧
          properVertsWith x.1.1.1 (x.1.2.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
          properVertsWith x.1.1.2 (x.1.2.2 :: x.2.1.map Prod.snd) ≤ D_V ∧
          (x.1.2.1.V.card + C * d < x.1.2.1.midEdges.card ∨
            x.1.2.2.V.card + C * d < x.1.2.2.midEdges.card)) (Classical.decPred _)
          (((validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V) ×ˢ
            (validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V)) ×ˢ
            validMidIntChains n d D_V C j),
        (ribbonCoeff k p x.1.1.1 * chainCoeff k p ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2 *
            ribbonCoeff k p x.1.1.2) •
          (x.1.1.1.subMatrix d p ω *
            (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2).subMatrix d p ω *
            (x.1.1.2.subMatrix d p ω)ᵀ) := rfl

/-- Sum formula for `decompTVertInit`. -/
theorem decompTVertInit_eq (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    decompTVertInit n d D_V k p ω =
      ∑ x ∈ @Finset.filter _ (fun x ↦ IsProperlyComposableTriple x.1.1 x.1.2 x.2 ∧
          D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card) (Classical.decPred _)
          ((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ
            validLeftRibbons n d D_V),
        (ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) := rfl

/-- Sum formula for `decompTEdgeInitAll`. -/
theorem decompTEdgeInitAll_eq (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    decompTEdgeInitAll n d D_V C k p ω =
      ∑ x ∈ @Finset.filter _ (fun x ↦ IsProperlyComposableTriple x.1.1 x.1.2 x.2 ∧
          x.1.2.V.card + C * d < x.1.2.midEdges.card) (Classical.decPred _)
          ((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ
            validLeftRibbons n d D_V),
        (ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) := rfl

/-- Helper: every vertex of a left ribbon `L` can reach `L.A` in `L.simpleGraph`. -/
private lemma left_ribbon_reach_A {n : ℕ} {L : Ribbon n} (hL : L.IsLeft) :
    ∀ x ∈ L.V, ∃ a ∈ L.A, L.simpleGraph.Reachable x a := by
  classical
  intro x hx
  by_cases hxB : x ∈ L.B
  · obtain ⟨a, b, P, ha, hb, _, _, hdisj⟩ := mvsCard_eq_menger L.simpleGraph L.A L.B
    have hmvs : mvsCard L.simpleGraph L.A L.B = L.B.card := ((hL.2.1 L.B L.hB).mpr rfl).2.symm
    have hbinj : Function.Injective b := fun i j hij ↦ by
      by_contra hne
      have hmem : b i ∈ (P j).support := by rw [hij]; exact (P j).end_mem_support
      exact List.disjoint_left.mp (hdisj hne) (P i).end_mem_support hmem
    have himg : Finset.univ.image b = L.B :=
      Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hb i)
        (by rw [Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin, hmvs])
    rw [← himg] at hxB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
    exact ⟨a i, ha i, ⟨(P i).reverse⟩⟩
  · obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp (hL.2.2.2 x hx hxB)
    exact ⟨a, ha, ⟨w.reverse⟩⟩

/-- Helper: `|R.V| ≤ properVertsWith R Gs` along any boundary-matching ribbon list `Gs`. -/
private lemma card_V_le_properVertsWith {n : ℕ} (Gs : List (Ribbon n)) (R : Ribbon n)
    (hRB : match Gs with | [] => True | G₀ :: _ => R.B = G₀.A)
    (hcard : ∀ idx : Fin Gs.length, (Gs.get idx).B.card ≤ (Gs.get idx).V.card)
    (hchain : ∀ idx : ℕ, (h1 : idx + 1 < Gs.length) →
      (Gs.get ⟨idx, by omega⟩).B = (Gs.get ⟨idx + 1, h1⟩).A) :
    R.V.card ≤ properVertsWith R Gs := by
  induction Gs generalizing R with
  | nil => simp [properVertsWith]
  | cons G₀ rest ih =>
    have hG₀_le : G₀.V.card ≤ properVertsWith G₀ rest := by
      refine ih G₀ ?_ (fun i ↦ hcard ⟨i.1 + 1, by simp⟩)
        (fun i hi ↦ hchain (i + 1) (by simpa using hi))
      cases rest with
      | nil => trivial
      | cons G₁ rs => exact hchain 0 (by simp)
    have hRB_le : R.B.card ≤ G₀.V.card := by rw [hRB]; exact Finset.card_le_card G₀.hA
    have hRB_R : R.B.card ≤ R.V.card := Finset.card_le_card R.hB
    simp only [properVertsWith]
    omega

/-- Base identity (`appendix-decomposition.tex:44-85`):
`renormalizedMomentMatrix = I_0 + T^{edge}_{init,all} - T^{vert}_{init}`. -/
theorem decomp_base {n d D_V C : ℕ} {k p : ℝ} (hkn : 0 < k / n) (ω : NonDiagEdge n → Bool) :
    renormalizedMomentMatrix n d D_V k p ω =
      decompI n d D_V C 0 k p ω + decompTEdgeInitAll n d D_V C k p ω -
        decompTVertInit n d D_V k p ω := by
  classical
  rw [renormalizedMomentMatrix_eq_sum_validRibbons]
  -- First express `∑_{R ∈ 𝒮} λ_R M_R` via the canonical factoring bijection `R ↔ (L, T, L')`
  let lefts := validLeftRibbons n d D_V
  let mids := validMiddleRibbons n d D_V
  let allGood := ((lefts ×ˢ mids) ×ˢ lefts).filter fun x ↦
    IsProperlyComposableTriple x.1.1 x.1.2 x.2
  let smallGood := allGood.filter fun x ↦ (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card ≤ D_V
  let bigGood := allGood.filter fun x ↦ D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card
  let f : ((Ribbon n × Ribbon n) × Ribbon n) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
    fun x ↦
      (ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
        (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)
  have hbij : ∑ R ∈ validRibbons n d D_V, ribbonCoeff k p R • R.subMatrix d p ω =
      ∑ x ∈ smallGood, f x := by
    refine Finset.sum_bij (fun R _ ↦ ((R.leftPart, R.middlePart), R.rightPart)) ?_ ?_ ?_ ?_
    · intro R hR
      obtain ⟨hRprop, hRconn⟩ := Finset.mem_filter.mp hR
      obtain ⟨hprop, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hRprop
      have hdecomp := Ribbon.ribbon_decomposition_eq R
      have hpc := Ribbon.ribbon_decomposition_properlyComposable R
      have hL := Ribbon.leftPart_isLeft hprop
      have hR' := Ribbon.rightPart_isLeft hprop
      have hT := Ribbon.middlePart_isMiddle R
      have hTconn := Ribbon.middlePart_connected R hRconn
      have hV_eq : R.leftPart.V ∪ R.middlePart.V ∪ R.rightPart.V = R.V := congrArg Ribbon.V hdecomp
      have hL_V : R.leftPart.V.card ≤ D_V :=
        (Finset.card_le_card (Finset.subset_union_left.trans (Finset.subset_union_left.trans
          hV_eq.subset))).trans hDV
      have hT_V : R.middlePart.V.card ≤ D_V :=
        (Finset.card_le_card (Finset.subset_union_right.trans (Finset.subset_union_left.trans
          hV_eq.subset))).trans hDV
      have hR'_V : R.rightPart.V.card ≤ D_V :=
        (Finset.card_le_card (Finset.subset_union_right.trans hV_eq.subset)).trans hDV
      have hlmvs_le : R.lmvs.card ≤ d :=
        ((isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1.2.trans_le (mvsCard_le_left _ _ _)).trans hAd
      have hrmvs_le : R.rmvs.card ≤ d :=
        ((isRightmostMVS_rmvs R.simpleGraph R.A R.B).1.2.trans_le (mvsCard_le_left _ _ _)).trans hBd
      have hL_mem : R.leftPart ∈ lefts := Finset.mem_filter.mpr
        ⟨mem_properRibbonsLe.mpr ⟨hL.1, by simpa using hAd, by simpa using hlmvs_le, hL_V⟩, hL⟩
      have hR'_mem : R.rightPart ∈ lefts := Finset.mem_filter.mpr
        ⟨mem_properRibbonsLe.mpr ⟨hR'.1, by simpa [Ribbon.rightPart_eq] using hBd,
          by simpa [Ribbon.rightPart_eq, Ribbon.transpose_lmvs] using hrmvs_le, hR'_V⟩, hR'⟩
      have hT_prop : R.middlePart.IsProper := by
        have hE : R.leftPart.E + R.middlePart.E + R.rightPart.E = R.E := congrArg Ribbon.E hdecomp
        have hnd := Ribbon.isProper_iff.mp hprop
        rw [← hE, Multiset.nodup_add, Multiset.nodup_add] at hnd
        exact Ribbon.isProper_iff.mpr hnd.1.2.1
      have hT_mem : R.middlePart ∈ mids := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_properRibbonsLe.mpr ⟨hT_prop, by simpa using hlmvs_le, by simpa using hrmvs_le, hT_V⟩,
          fun v hv ↦ let ⟨⟨u, hu, hvu⟩, _⟩ := hTconn v hv
            ⟨u, Finset.mem_union_left _ (by simpa using hu), hvu⟩⟩, hT⟩
      have hpc_t : IsProperlyComposableTriple R.leftPart R.middlePart R.rightPart :=
        (isProperlyComposableTriple_iff (Ribbon.leftPart_B_eq_middlePart_A R)
          (Ribbon.middlePart_B_eq_rightPart_transpose_A R)).mpr hpc
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL_mem, hT_mem⟩, hR'_mem⟩, hpc_t⟩,
        hV_eq.symm ▸ hDV⟩
    · intro R₁ _ R₂ _ hEq
      have hL : R₁.leftPart = R₂.leftPart := congrArg (fun x ↦ x.1.1) hEq
      have hT : R₁.middlePart = R₂.middlePart := congrArg (fun x ↦ x.1.2) hEq
      have hR' : R₁.rightPart = R₂.rightPart := congrArg Prod.snd hEq
      rw [← Ribbon.ribbon_decomposition_eq R₁, ← Ribbon.ribbon_decomposition_eq R₂]
      exact Ribbon.ext
        (show R₁.leftPart.V ∪ R₁.middlePart.V ∪ R₁.rightPart.V =
          R₂.leftPart.V ∪ R₂.middlePart.V ∪ R₂.rightPart.V by rw [hL, hT, hR'])
        (show R₁.leftPart.E + R₁.middlePart.E + R₁.rightPart.E =
          R₂.leftPart.E + R₂.middlePart.E + R₂.rightPart.E by rw [hL, hT, hR'])
        (show R₁.leftPart.A = R₂.leftPart.A by rw [hL])
        (show R₁.rightPart.A = R₂.rightPart.A by rw [hR'])
    · intro ⟨⟨L, T⟩, L'⟩ hx
      obtain ⟨hxall, hVle⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxprod, hpc⟩ := Finset.mem_filter.mp hxall
      obtain ⟨hxLT, hL'm⟩ := Finset.mem_product.mp hxprod
      obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hxLT
      have hL := (Finset.mem_filter.mp hLm).2; have hL' := (Finset.mem_filter.mp hL'm).2
      have hT := (Finset.mem_filter.mp hTm).2
      have hTconn := (Finset.mem_filter.mp (Finset.mem_filter.mp hTm).1).2
      have hLp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hLm).1
      have hTp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hTm).1).1
      have hL'p := mem_properRibbonsLe.mp (Finset.mem_filter.mp hL'm).1
      have hpc2 := (isProperlyComposableTriple_iff hpc.1 hpc.2.1).mp hpc
      let R := (L.comp T hpc.1).comp L'.transpose hpc.2.1
      have hRprop : R.IsProper := by
        have hLTprop := Ribbon.isProper_iff.mp
          (Ribbon.comp_isProper_of_properlyComposable hL.1 hTp.1 hpc2.1 hL.2.2.1)
        rw [Ribbon.isProper_iff]
        change ((L.comp T hpc.1).E + L'.E).Nodup
        rw [Multiset.nodup_add]
        refine ⟨hLTprop, Ribbon.isProper_iff.mp hL'.1,
          Multiset.disjoint_left.mpr fun {e} h1 h2 ↦ ?_⟩
        exact hL'.2.2.1 e h2 fun v hv ↦ hpc.2.1 ▸ hpc2.2.2 ▸
          Finset.mem_inter.mpr ⟨(L.comp T hpc.1).hE e h1 v hv, L'.hE e h2 v hv⟩
      have hRconn : ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.simpleGraph.Reachable v u := by
        intro v hv
        have hL_le : ∀ {x y : Fin n}, L.simpleGraph.Adj x y → R.simpleGraph.Adj x y := fun h ↦ by
          rw [Ribbon.simpleGraph_adj] at h ⊢
          exact ⟨h.1, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h.2)))⟩
        have hT_le : ∀ {x y : Fin n}, T.simpleGraph.Adj x y → R.simpleGraph.Adj x y := fun h ↦ by
          rw [Ribbon.simpleGraph_adj] at h ⊢
          exact ⟨h.1, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr h.2)))⟩
        have hL'_le : ∀ {x y : Fin n}, L'.simpleGraph.Adj x y → R.simpleGraph.Adj x y := fun h ↦ by
          rw [Ribbon.simpleGraph_adj] at h ⊢; exact ⟨h.1, Multiset.mem_add.mpr (Or.inr h.2)⟩
        have hLA_reach := left_ribbon_reach_A hL; have hL'A_reach := left_ribbon_reach_A hL'
        change v ∈ L.V ∪ T.V ∪ L'.V at hv
        change ∃ u ∈ L.A ∪ L'.A, R.simpleGraph.Reachable v u
        simp only [Finset.mem_union] at hv ⊢
        rcases hv with (hvL | hvT) | hvL'
        · obtain ⟨a, ha, hxa⟩ := hLA_reach v hvL
          exact ⟨a, Or.inl ha, hxa.mono fun _ _ h ↦ hL_le h⟩
        · obtain ⟨u, hu, hvu⟩ := hTconn v hvT
          rcases Finset.mem_union.mp hu with huA | huB
          · obtain ⟨a, ha, hua⟩ := hLA_reach u (L.hB (hpc.1.symm ▸ huA))
            exact ⟨a, Or.inl ha,
              (hvu.mono fun _ _ h ↦ hT_le h).trans (hua.mono fun _ _ h ↦ hL_le h)⟩
          · obtain ⟨b, hb, hub⟩ := hL'A_reach u (L'.hB (hpc.2.1 ▸ huB))
            exact ⟨b, Or.inr hb,
              (hvu.mono fun _ _ h ↦ hT_le h).trans (hub.mono fun _ _ h ↦ hL'_le h)⟩
        · obtain ⟨b, hb, hvb⟩ := hL'A_reach v hvL'
          exact ⟨b, Or.inr hb, hvb.mono fun _ _ h ↦ hL'_le h⟩
      have hRval : R ∈ validRibbons n d D_V :=
        Finset.mem_filter.mpr ⟨mem_properRibbonsLe.mpr ⟨hRprop, hLp.2.1, hL'p.2.1, hVle⟩, hRconn⟩
      obtain ⟨hEqL, hEqT, hEqL'⟩ := Ribbon.ribbon_decomposition_unique hL hT hL' hpc2.1 hpc2.2 rfl
      exact ⟨R, hRval, Prod.ext (Prod.ext hEqL.symm hEqT.symm) hEqL'.symm⟩
    · intro R hR
      have hRprop := mem_properRibbonsLe.mp (Finset.mem_filter.mp hR).1
      have hdecomp := Ribbon.ribbon_decomposition_eq R
      have hpc := Ribbon.ribbon_decomposition_properlyComposable R
      have hlmvs_le : R.lmvs.card ≤ d :=
        ((isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1.2.trans_le (mvsCard_le_left _ _ _)).trans
          hRprop.2.1
      have hrmvs_le : R.rmvs.card ≤ d :=
        ((isRightmostMVS_rmvs R.simpleGraph R.A R.B).1.2.trans_le (mvsCard_le_left _ _ _)).trans
          hRprop.2.2.1
      have hc : ribbonCoeff k p R = ribbonCoeff k p R.leftPart * ribbonCoeff k p R.middlePart *
          ribbonCoeff k p R.rightPart := by
        conv_lhs => rw [← hdecomp]
        rw [ribbonCoeff_proper_comp hkn hpc.2, ribbonCoeff_proper_comp hkn hpc.1,
          ribbonCoeff_transpose]
      have hm : R.subMatrix d p ω =
          R.leftPart.subMatrix d p ω * R.middlePart.subMatrix d p ω *
            (R.rightPart.subMatrix d p ω)ᵀ := by
        rw [← Ribbon.subMatrix_transpose,
          Ribbon.subMatrix_mul_eq_comp p R.leftPart R.middlePart
            (Ribbon.leftPart_B_eq_middlePart_A R) (by simpa using hlmvs_le),
          Ribbon.subMatrix_mul_eq_comp p
            (R.leftPart.comp R.middlePart (Ribbon.leftPart_B_eq_middlePart_A R))
            R.rightPart.transpose
            (Ribbon.middlePart_B_eq_rightPart_transpose_A R) (by simpa using hrmvs_le), hdecomp]
      dsimp only [f]; rw [hc, hm]
  have hpart_le : ∀ (P : ((Ribbon n × Ribbon n) × Ribbon n) → ℕ)
      (Q : ((Ribbon n × Ribbon n) × Ribbon n) → ℕ),
      ∑ x ∈ allGood, f x = (∑ x ∈ allGood.filter (fun x ↦ P x ≤ Q x), f x) +
        ∑ x ∈ allGood.filter (fun x ↦ Q x < P x), f x := fun P Q ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ if h : P x ≤ Q x then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, by omega⟩,
      fun hx ↦ hx.elim And.left And.left⟩
  have hall_split : ∑ x ∈ allGood, f x = (∑ x ∈ smallGood, f x) + ∑ x ∈ bigGood, f x :=
    hpart_le (fun x ↦ (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card) (fun _ ↦ D_V)
  have hTVert_eq : decompTVertInit n d D_V k p ω = ∑ x ∈ bigGood, f x := by
    unfold decompTVertInit; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [bigGood, allGood, lefts, mids, Finset.mem_filter]; exact and_assoc.symm
  have hall_edge_split : ∑ x ∈ allGood, f x =
      decompI n d D_V C 0 k p ω + decompTEdgeInitAll n d D_V C k p ω := by
    rw [hpart_le (fun x ↦ x.1.2.midEdges.card) (fun x ↦ x.1.2.V.card + C * d)]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold decompI
      refine Finset.sum_bij (fun x _ ↦ ((x.1.1, ([], x.1.2)), x.2)) ?_ ?_ ?_ ?_
      · intro ⟨⟨L, T⟩, L'⟩ hx
        obtain ⟨hxall, hedge⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxprod, hpc⟩ := Finset.mem_filter.mp hxall
        obtain ⟨hxLT, hL'm⟩ := Finset.mem_product.mp hxprod
        obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hxLT
        have hLV : L.V.card ≤ D_V := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hLm).1).2.2.2
        have hL'V : L'.V.card ≤ D_V := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hL'm).1).2.2.2
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨hLm, mem_validMidIntChains.mpr ⟨rfl, hTm, hedge⟩⟩, hL'm⟩,
            hpc, by simpa [properVertsWith] using hLV, by simpa [properVertsWith] using hL'V⟩
      · intro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext (Prod.ext hEq.1.1 hEq.1.2.2) hEq.2
      · intro ⟨⟨L, ⟨pairs, T⟩⟩, L'⟩ hy
        obtain ⟨hyprod, hpc, _, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
        obtain ⟨hyLc, hL'm⟩ := Finset.mem_product.mp hyprod
        obtain ⟨hLm, hcm⟩ := Finset.mem_product.mp hyLc
        obtain ⟨rfl, hTm, hedge⟩ := mem_validMidIntChains.mp hcm
        exact ⟨((L, T), L'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hLm, hTm⟩, hL'm⟩, hpc⟩, hedge⟩, rfl⟩
      · intro ⟨⟨_, _⟩, _⟩ _; simp only [f, chainCoeff, chainRibbon]
    · unfold decompTEdgeInitAll; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [allGood, lefts, mids, Finset.mem_filter]; exact and_assoc
  rw [hbij, show ∑ x ∈ smallGood, f x = ∑ x ∈ allGood, f x - ∑ x ∈ bigGood, f x by
    rw [hall_split, add_sub_cancel_right], hall_edge_split, hTVert_eq]

/-- Helper: bijection on intersecting triples at step `j` (`appendix-decomposition.tex:125-177`). -/
private lemma decomp_step_inter_bij {n d D_V C : ℕ} (j : ℕ) {k p : ℝ} (hkn : 0 < k / n)
    (ω : NonDiagEdge n → Bool) :
    let lefts := validLeftRibbons n d D_V
    let chains := validMidIntChains n d D_V C j
    let okInter := @Finset.filter _ (fun x : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) ×
        Ribbon n ↦
      x.1.1.B = (chainRibbon x.1.2.1 x.1.2.2).A ∧ (chainRibbon x.1.2.1 x.1.2.2).B = x.2.B ∧
        properVertsWith x.1.1 (x.1.2.1.map Prod.fst) ≤ D_V ∧
        properVertsWith x.2 (x.1.2.1.map Prod.snd) ≤ D_V ∧
        ¬ IsProperlyComposableTriple x.1.1 (chainRibbon x.1.2.1 x.1.2.2) x.2)
      (Classical.decPred _) ((lefts ×ˢ chains) ×ˢ lefts)
    let splitAll := @Finset.filter _ (fun x : ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
        (List (Ribbon n × Ribbon n) × Ribbon n) ↦
      let L₂ := x.1.1.1; let L'₂ := x.1.1.2
      let G := x.1.2.1; let G' := x.1.2.2
      let c := x.2
      let Tnext := chainRibbon ((G, G') :: c.1) c.2
      IsMiddleIntersectionRibbon G (chainRibbon c.1 c.2) G' ∧
        IsProperlyComposableTriple L₂ Tnext L'₂ ∧
        properVertsWith L₂ (G :: c.1.map Prod.fst) ≤ D_V ∧
        properVertsWith L'₂ (G' :: c.1.map Prod.snd) ≤ D_V)
      (Classical.decPred _) (((lefts ×ˢ lefts) ×ˢ (lefts ×ˢ lefts)) ×ˢ chains)
    ∑ x ∈ okInter,
        (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ) =
      ∑ x ∈ splitAll,
        (ribbonCoeff k p x.1.1.1 *
            chainCoeff k p ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2 *
            ribbonCoeff k p x.1.1.2) •
          (x.1.1.1.subMatrix d p ω *
            (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2).subMatrix d p ω *
            (x.1.1.2.subMatrix d p ω)ᵀ) := by
  classical
  intro lefts chains okInter splitAll
  refine Finset.sum_bij (fun x _ ↦
      let L := x.1.1; let c := x.1.2; let L' := x.2
      let Tk := chainRibbon c.1 c.2
      let IL := leftIntersectVerts L Tk L'
      let IR := rightIntersectVerts L Tk L'
      (((L.splitLeft IL, L'.splitLeft IR), (L.splitRight IL, L'.splitRight IR)), c))
      ?_ ?_ ?_ ?_
  · -- Forward map lands in `splitAll`
    intro ⟨⟨L, c⟩, L'⟩ hx
    obtain ⟨hxprod, h1, h2, hVL, hVL', hnotpc⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx
    obtain ⟨hxLc, hL'm⟩ := Finset.mem_product.mp hxprod
    obtain ⟨hLm, hcm⟩ := Finset.mem_product.mp hxLc
    set Tk := chainRibbon c.1 c.2
    set IL := leftIntersectVerts L Tk L'
    set IR := rightIntersectVerts L Tk L'
    set L₂ := L.splitLeft IL
    set G := L.splitRight IL
    set L'₂ := L'.splitLeft IR
    set G' := L'.splitRight IR
    have hsplit_mem : ∀ (R : Ribbon n) (I : Finset (Fin n)), R ∈ lefts →
        R.splitLeft I ∈ lefts ∧ R.splitRight I ∈ lefts ∧
          (R.splitLeft I).V ⊆ R.V ∧ (R.splitRight I).V ⊆ R.V := fun R I hRm ↦ by
      have hR := (Finset.mem_filter.mp hRm).2
      have hRp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hRm).1
      obtain ⟨h1, h2⟩ := Ribbon.splitByIntersect_isLeft hR I
      have hcomp := Ribbon.splitByIntersect_comp R I
      have hB' : (R.augRight I).lmvs.card ≤ d := by
        rw [Ribbon.augRight_lmvs]
        exact ((isLeftmostMVS_lmvs R.simpleGraph R.A (R.B ∪ (I ∩ R.V))).1.2.trans_le
          (mvsCard_le_left _ _ _)).trans hRp.2.1
      have hsubL : (R.splitLeft I).V ⊆ R.V :=
        Finset.subset_union_left.trans (congrArg Ribbon.V hcomp).subset
      have hsubR : (R.splitRight I).V ⊆ R.V :=
        Finset.subset_union_right.trans (congrArg Ribbon.V hcomp).subset
      exact ⟨Finset.mem_filter.mpr ⟨mem_properRibbonsLe.mpr ⟨h1.1,
          by rw [Ribbon.splitLeft_A]; exact hRp.2.1,
          by rw [Ribbon.splitLeft_B]; exact hB',
          (Finset.card_le_card hsubL).trans hRp.2.2.2⟩, h1⟩,
        Finset.mem_filter.mpr ⟨mem_properRibbonsLe.mpr ⟨h2.1,
          by rw [Ribbon.splitRight_A]; exact hB',
          by rw [Ribbon.splitRight_B]; exact hRp.2.2.1,
          (Finset.card_le_card hsubR).trans hRp.2.2.2⟩, h2⟩,
        hsubL, hsubR⟩
    obtain ⟨hL₂_m, hG_m, hL₂V, hGV⟩ := hsplit_mem L IL hLm
    obtain ⟨hL'₂_m, hG'_m, hL'₂V, hG'V⟩ := hsplit_mem L' IR hL'm
    have hL := (Finset.mem_filter.mp hLm).2; have hL' := (Finset.mem_filter.mp hL'm).2
    obtain ⟨hL₂, hG⟩ := Ribbon.splitByIntersect_isLeft hL IL
    obtain ⟨hL'₂, hG'⟩ := Ribbon.splitByIntersect_isLeft hL' IR
    have hpcL := Ribbon.splitByIntersect_properlyComposable L IL
    have hpcL' := Ribbon.splitByIntersect_properlyComposable L' IR
    have hcompL := Ribbon.splitByIntersect_comp L IL
    have hcompL' := Ribbon.splitByIntersect_comp L' IR
    have hI_in_splitRight : ∀ (R : Ribbon n) (I : Finset (Fin n)),
        I ∩ R.V ⊆ (R.splitRight I).V := fun R I v hv ↦ by
      obtain ⟨_, hvV⟩ := Finset.mem_inter.mp hv; rw [Ribbon.splitRight_V]
      by_cases hvB' : v ∈ (R.augRight I).lmvs
      · exact Finset.mem_union_right _ hvB'
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvV, ?_⟩)
        rw [Ribbon.augRight_lmvs]
        exact Finset.disjoint_left.mp (disjoint_reachableAvoiding_of_isVertexSep
          (isLeftmostMVS_lmvs R.simpleGraph R.A (R.B ∪ (I ∩ R.V))).1.1).symm
          (Finset.mem_union_right _ hv)
    have hIL_in_G : IL ⊆ G.V := fun v hv ↦ hI_in_splitRight L IL
      (Finset.mem_inter.mpr ⟨hv, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1⟩)
    have hIR_in_G' : IR ⊆ G'.V := fun v hv ↦ hI_in_splitRight L' IR
      (Finset.mem_inter.mpr ⟨hv, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1⟩)
    have hIL_eq : leftIntersectVerts G Tk G' = IL := by
      ext v
      simp only [IL, G, leftIntersectVerts_eq, Ribbon.splitRight_B, Finset.mem_inter,
        Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨hvG, hvnotB⟩, hvT | hvG'⟩
        · exact ⟨⟨hGV hvG, hvnotB⟩, Or.inl hvT⟩
        · exact ⟨⟨hGV hvG, hvnotB⟩, Or.inr (hG'V hvG')⟩
      · intro hvIL
        refine ⟨⟨hIL_in_G (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr hvIL.1, Finset.mem_union.mpr hvIL.2⟩), hvIL.1.2⟩, ?_⟩
        rcases hvIL.2 with hvT | hvL'
        · exact Or.inl hvT
        · by_cases hvB' : v ∈ L'.B
          · exact Or.inr (G'.hB (Ribbon.splitRight_B L' IR ▸ hvB'))
          · exact Or.inr (hIR_in_G' (Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hvL', hvB'⟩, Finset.mem_union_left _ hvIL.1.1⟩))
    have hIR_eq : rightIntersectVerts G Tk G' = IR := by
      ext v
      simp only [IR, G', rightIntersectVerts_eq, Ribbon.splitRight_B, Finset.mem_inter,
        Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨hvG', hvnotB⟩, hvG | hvT⟩
        · exact ⟨⟨hG'V hvG', hvnotB⟩, Or.inl (hGV hvG)⟩
        · exact ⟨⟨hG'V hvG', hvnotB⟩, Or.inr hvT⟩
      · intro hvIR
        refine ⟨⟨hIR_in_G' (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr hvIR.1, Finset.mem_union.mpr hvIR.2⟩), hvIR.1.2⟩, ?_⟩
        rcases hvIR.2 with hvL | hvT
        · by_cases hvB : v ∈ L.B
          · exact Or.inl (G.hB (Ribbon.splitRight_B L IL ▸ hvB))
          · exact Or.inl (hIL_in_G (Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hvL, hvB⟩, Finset.mem_union_right _ hvIR.1.1⟩))
        · exact Or.inr hvT
    have hne_I : IL.Nonempty ∨ IR.Nonempty := by
      by_contra hboth; push Not at hboth
      exact hnotpc ⟨h1, h2, hboth.1, hboth.2⟩
    have hmid : IsMiddleIntersectionRibbon G Tk G' :=
      ⟨hG, hG', by rw [Ribbon.splitRight_B]; exact h1, by rw [Ribbon.splitRight_B]; exact h2,
       hIL_eq ▸ Ribbon.splitByIntersect_mvs L IL, hIR_eq ▸ Ribbon.splitByIntersect_mvs L' IR,
       hIL_eq ▸ hIR_eq ▸ hne_I⟩
    set Tnext := chainRibbon ((G, G') :: c.1) c.2
    have hpc_next : IsProperlyComposableTriple L₂ Tnext L'₂ := by
      refine ⟨Ribbon.splitLeft_B_eq_splitRight_A L IL,
        (Ribbon.splitLeft_B_eq_splitRight_A L' IR).symm, ?_, ?_⟩
      · ext v
        simp only [leftIntersectVerts_eq, Tnext, chainRibbon, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_union, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hvL₂, hvnotB⟩ hmem
        have hnotG : v ∉ G.V := fun hvG ↦ hvnotB (hpcL.2 ▸ Finset.mem_inter.mpr ⟨hvL₂, hvG⟩)
        have hnotLB : v ∉ L.B := fun hvLB ↦ hnotG (G.hB (Ribbon.splitRight_B L IL ▸ hvLB))
        have hvTL' : v ∈ Tk.V ∪ L'.V := by
          rcases hmem with ((hvG | hvT) | hvG') | hvL'₂
          · exact (hnotG hvG).elim
          · exact Finset.mem_union_left _ hvT
          · exact Finset.mem_union_right _ (hG'V hvG')
          · exact Finset.mem_union_right _ (hL'₂V hvL'₂)
        exact hnotG (hIL_in_G (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hL₂V hvL₂, hnotLB⟩, hvTL'⟩))
      · ext v
        simp only [rightIntersectVerts_eq, Tnext, chainRibbon, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_union, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hvL'₂, hvnotB⟩ hmem
        have hnotG' : v ∉ G'.V := fun hvG' ↦ hvnotB (hpcL'.2 ▸ Finset.mem_inter.mpr ⟨hvL'₂, hvG'⟩)
        have hnotL'B : v ∉ L'.B := fun hvLB ↦ hnotG' (G'.hB (Ribbon.splitRight_B L' IR ▸ hvLB))
        have hvLT : v ∈ L.V ∪ Tk.V := by
          rcases hmem with hvL₂ | ((hvG | hvT) | hvG')
          · exact Finset.mem_union_left _ (hL₂V hvL₂)
          · exact Finset.mem_union_left _ (hGV hvG)
          · exact Finset.mem_union_right _ hvT
          · exact (hnotG' hvG').elim
        exact hnotG' (hIR_in_G' (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hL'₂V hvL'₂, hnotL'B⟩, hvLT⟩))
    have hVL₂ : properVertsWith L₂ (G :: c.1.map Prod.fst) ≤ D_V := by
      rw [← properVertsWith_comp hpcL, hcompL]; exact hVL
    have hVL'₂ : properVertsWith L'₂ (G' :: c.1.map Prod.snd) ≤ D_V := by
      rw [← properVertsWith_comp hpcL', hcompL']; exact hVL'
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hL₂_m, hL'₂_m⟩, Finset.mem_product.mpr ⟨hG_m, hG'_m⟩⟩, hcm⟩,
       hmid, hpc_next, hVL₂, hVL'₂⟩
  · -- Injectivity: `L₂ ∘ G = L` and `L'₂ ∘ G' = L'`!
    intro ⟨⟨L₁, c₁⟩, L'₁⟩ _ ⟨⟨L₂, c₂⟩, L'₂⟩ _ hEq
    have hc : c₁ = c₂ := congrArg Prod.snd hEq
    have hL₂eq := congrArg (fun x ↦ x.1.1.1) hEq
    have hGeq := congrArg (fun x ↦ x.1.2.1) hEq
    have hL'₂eq := congrArg (fun x ↦ x.1.1.2) hEq
    have hG'eq := congrArg (fun x ↦ x.1.2.2) hEq
    dsimp only at hL₂eq hGeq hL'₂eq hG'eq
    have hL : L₁ = L₂ := by
      rw [← Ribbon.splitByIntersect_comp L₁ (leftIntersectVerts L₁ (chainRibbon c₁.1 c₁.2) L'₁),
        ← Ribbon.splitByIntersect_comp L₂ (leftIntersectVerts L₂ (chainRibbon c₂.1 c₂.2) L'₂)]
      ext x <;> simp [hL₂eq, hGeq]
    have hL' : L'₁ = L'₂ := by
      rw [← Ribbon.splitByIntersect_comp L'₁ (rightIntersectVerts L₁ (chainRibbon c₁.1 c₁.2) L'₁),
        ← Ribbon.splitByIntersect_comp L'₂ (rightIntersectVerts L₂ (chainRibbon c₂.1 c₂.2) L'₂)]
      ext x <;> simp [hL'₂eq, hG'eq]
    exact Prod.ext (Prod.ext hL hc) hL'
  · -- Surjectivity: form `L = L₂ ∘ G` and `L' = L'₂ ∘ G'` from `(L₂, L'₂, G, G', c)`!
    intro ⟨⟨⟨L₂, L'₂⟩, ⟨G, G'⟩⟩, c⟩ hy
    obtain ⟨hyprod, hmid, hpc_next, hVL₂, hVL'₂⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
    obtain ⟨hyL, hcm⟩ := Finset.mem_product.mp hyprod
    obtain ⟨hyL2, hyG⟩ := Finset.mem_product.mp hyL
    obtain ⟨hL₂m, hL'₂m⟩ := Finset.mem_product.mp hyL2
    obtain ⟨hGm, hG'm⟩ := Finset.mem_product.mp hyG
    set Tk := chainRibbon c.1 c.2
    have hL₂ := (Finset.mem_filter.mp hL₂m).2
    have hL'₂ := (Finset.mem_filter.mp hL'₂m).2
    have hG := (Finset.mem_filter.mp hGm).2
    have hG' := (Finset.mem_filter.mp hG'm).2
    have hL₂p := mem_properRibbonsLe.mp (Finset.mem_filter.mp hL₂m).1
    have hL'₂p := mem_properRibbonsLe.mp (Finset.mem_filter.mp hL'₂m).1
    have hGp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hGm).1
    have hG'p := mem_properRibbonsLe.mp (Finset.mem_filter.mp hG'm).1
    have hpcL : L₂.ProperlyComposable G := by
      refine ⟨hpc_next.1, ?_⟩
      ext v; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hvL₂, hvG⟩
        by_contra hvnotB
        have : v ∈ leftIntersectVerts L₂ (chainRibbon ((G, G') :: c.1) c.2) L'₂ :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvL₂, hvnotB⟩,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvG))⟩
        rw [hpc_next.2.2.1] at this; exact Finset.notMem_empty v this
      · intro hvB; exact ⟨L₂.hB hvB, G.hA (hpc_next.1 ▸ hvB)⟩
    have hpcL' : L'₂.ProperlyComposable G' := by
      have hB_eq : L'₂.B = G'.A := hpc_next.2.1.symm
      refine ⟨hB_eq, ?_⟩
      ext v; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hvL'₂, hvG'⟩
        by_contra hvnotB
        have : v ∈ rightIntersectVerts L₂ (chainRibbon ((G, G') :: c.1) c.2) L'₂ :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvL'₂, hvnotB⟩,
            Finset.mem_union_right _ (Finset.mem_union_right _ hvG')⟩
        rw [hpc_next.2.2.2] at this; exact Finset.notMem_empty v this
      · intro hvB; exact ⟨L'₂.hB hvB, G'.hA (hB_eq ▸ hvB)⟩
    let L := L₂.comp G hpcL.1
    let L' := L'₂.comp G' hpcL'.1
    have hL := Ribbon.comp_isLeft_of_properlyComposable hL₂ hG hpcL
    have hL' := Ribbon.comp_isLeft_of_properlyComposable hL'₂ hG' hpcL'
    have hVL : properVertsWith L (c.1.map Prod.fst) ≤ D_V := by
      rw [properVertsWith_comp hpcL]; exact hVL₂
    have hVL' : properVertsWith L' (c.1.map Prod.snd) ≤ D_V := by
      rw [properVertsWith_comp hpcL']; exact hVL'₂
    have hchain_side : ∀ (isLeft : Bool) {j' : ℕ} {ps : List (Ribbon n × Ribbon n)} {T' : Ribbon n},
        IsValidMidIntChain d D_V C j' ps T' →
        let proj : Ribbon n × Ribbon n → Ribbon n := if isLeft then Prod.fst else Prod.snd
        let bd : Ribbon n → Finset (Fin n) := if isLeft then Ribbon.A else Ribbon.B
        (match ps.map proj with | [] => True | G₀ :: _ => bd (chainRibbon ps T') = G₀.A) ∧
        (∀ idx : ℕ, (h1 : idx + 1 < (ps.map proj).length) →
          ((ps.map proj).get ⟨idx, by omega⟩).B = ((ps.map proj).get ⟨idx + 1, h1⟩).A) := by
      intro isLeft
      cases isLeft <;>
      · simp only [↓reduceIte, Bool.false_eq_true]
        intro j'
        induction j' with
        | zero => intro ps T' h; obtain ⟨rfl, _, _⟩ := h; exact ⟨trivial, by simp⟩
        | succ j'' ih' =>
          intro ps T' h
          obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid₀, _, _, _, _⟩ := h
          obtain ⟨hc2, hc3⟩ := ih' hrest
          refine ⟨rfl, fun idx hidx ↦ ?_⟩
          cases idx with
          | zero =>
            cases rest with
            | nil => simp at hidx
            | cons p₁ rs =>
              simp only [List.map_cons, List.get_eq_getElem, List.getElem_cons_zero,
                List.getElem_cons_succ, ↓reduceIte, Bool.false_eq_true]
              first | exact hmid₀.2.2.1.trans (by simpa using hc2) |
                exact hmid₀.2.2.2.1.symm.trans (by simpa using hc2)
          | succ k' => simpa [List.map_cons] using hc3 k' (by simpa using hidx)
    have hLV_le : L.V.card ≤ D_V := by
      obtain ⟨hc2, hc3⟩ := hchain_side true (mem_validMidIntChains.mp hcm)
      have hL_match : match c.1.map Prod.fst with | [] => True | G₀ :: _ => L.B = G₀.A := by
        cases hrm : c.1.map Prod.fst with
        | nil => trivial
        | cons G₀ rs => change G.B = G₀.A; rw [hmid.2.2.1]; simpa [hrm] using hc2
      exact (card_V_le_properVertsWith (c.1.map Prod.fst) L hL_match
        (fun i ↦ Finset.card_le_card ((c.1.map Prod.fst).get i).hB) hc3).trans hVL
    have hL'V_le : L'.V.card ≤ D_V := by
      obtain ⟨hc2, hc3⟩ := hchain_side false (mem_validMidIntChains.mp hcm)
      have hL'_match : match c.1.map Prod.snd with | [] => True | G₀ :: _ => L'.B = G₀.A := by
        cases hrm : c.1.map Prod.snd with
        | nil => trivial
        | cons G₀ rs => change G'.B = G₀.A; rw [← hmid.2.2.2.1]; simpa [hrm] using hc2
      exact (card_V_le_properVertsWith (c.1.map Prod.snd) L' hL'_match
        (fun i ↦ Finset.card_le_card ((c.1.map Prod.snd).get i).hB) hc3).trans hVL'
    have hLm : L ∈ lefts := Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨hL.1, hL₂p.2.1, hGp.2.2.1, hLV_le⟩, hL⟩
    have hL'm : L' ∈ lefts := Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨hL'.1, hL'₂p.2.1, hG'p.2.2.1, hL'V_le⟩, hL'⟩
    -- Show `leftIntersectVerts L Tk L' = leftIntersectVerts G Tk G'` and similarly for right!
    have hL₂_disj_all : Disjoint (L₂.V \ L₂.B) (Tk.V ∪ L'.V) := by
      rw [Finset.disjoint_left]
      intro v hvL₂ hvTL'
      have hvTnext : v ∈ (chainRibbon ((G, G') :: c.1) c.2).V ∪ L'₂.V := by
        simp only [chainRibbon, L', Ribbon.comp_V, Finset.mem_union] at hvTL' ⊢
        rcases hvTL' with hvT | (hvL'₂ | hvG')
        · exact Or.inl (Or.inl (Or.inr hvT))
        · exact Or.inr hvL'₂
        · exact Or.inl (Or.inr hvG')
      have : v ∈ leftIntersectVerts L₂ (chainRibbon ((G, G') :: c.1) c.2) L'₂ :=
        Finset.mem_inter.mpr ⟨hvL₂, hvTnext⟩
      rw [hpc_next.2.2.1] at this; exact Finset.notMem_empty v this
    have hL'₂_disj_all : Disjoint (L'₂.V \ L'₂.B) (L.V ∪ Tk.V) := by
      rw [Finset.disjoint_left]
      intro v hvL'₂ hvLT
      have hvTnext : v ∈ L₂.V ∪ (chainRibbon ((G, G') :: c.1) c.2).V := by
        simp only [chainRibbon, L, Ribbon.comp_V, Finset.mem_union] at hvLT ⊢
        rcases hvLT with (hvL₂ | hvG) | hvT
        · exact Or.inl hvL₂
        · exact Or.inr (Or.inl (Or.inl hvG))
        · exact Or.inr (Or.inl (Or.inr hvT))
      have : v ∈ rightIntersectVerts L₂ (chainRibbon ((G, G') :: c.1) c.2) L'₂ :=
        Finset.mem_inter.mpr ⟨hvL'₂, hvTnext⟩
      rw [hpc_next.2.2.2] at this; exact Finset.notMem_empty v this
    have hIL_eq : leftIntersectVerts L Tk L' = leftIntersectVerts G Tk G' := by
      have hside : ∀ {v : Fin n}, v ∈ G.V → v ∈ Tk.V ∪ L'.V → v ∈ Tk.V ∪ G'.V :=
        fun {v} hvG hvTL' ↦ by
        rcases Finset.mem_union.mp hvTL' with hvT | hvL'
        · exact Finset.mem_union_left _ hvT
        · rcases Finset.mem_union.mp hvL' with hvL'₂ | hvG'
          · by_cases hvB'₂ : v ∈ L'₂.B
            · exact Finset.mem_union_right _ (G'.hA (hpcL'.1 ▸ hvB'₂))
            · exact (Finset.disjoint_left.mp hL'₂_disj_all (Finset.mem_sdiff.mpr ⟨hvL'₂, hvB'₂⟩)
                (Finset.mem_union_left _ (Finset.mem_union_right _ hvG))).elim
          · exact Finset.mem_union_right _ hvG'
      ext v
      simp only [leftIntersectVerts_eq, L, L', Ribbon.comp_V, Ribbon.comp_B, Finset.mem_inter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hvL, hvnotGB⟩, hvTL'⟩
        rcases Finset.mem_union.mp hvL with hvL₂ | hvG
        · by_cases hvB₂ : v ∈ L₂.B
          · have hvG := G.hA (hpcL.1 ▸ hvB₂); exact ⟨⟨hvG, hvnotGB⟩, hside hvG hvTL'⟩
          · exact (Finset.disjoint_left.mp hL₂_disj_all (Finset.mem_sdiff.mpr ⟨hvL₂, hvB₂⟩)
              hvTL').elim
        · exact ⟨⟨hvG, hvnotGB⟩, hside hvG hvTL'⟩
      · rintro ⟨⟨hvG, hvnotGB⟩, hvTG'⟩
        exact ⟨⟨Finset.mem_union_right _ hvG, hvnotGB⟩,
          (Finset.mem_union.mp hvTG').elim (Finset.mem_union_left _)
            fun h ↦ Finset.mem_union_right _ (Finset.mem_union_right _ h)⟩
    have hIR_eq : rightIntersectVerts L Tk L' = rightIntersectVerts G Tk G' := by
      have hside : ∀ {v : Fin n}, v ∈ G'.V → v ∈ L.V ∪ Tk.V → v ∈ G.V ∪ Tk.V :=
        fun {v} hvG' hvLT ↦ by
        rcases Finset.mem_union.mp hvLT with hvL | hvT
        · rcases Finset.mem_union.mp hvL with hvL₂ | hvG
          · by_cases hvB₂ : v ∈ L₂.B
            · exact Finset.mem_union_left _ (G.hA (hpcL.1 ▸ hvB₂))
            · exact (Finset.disjoint_left.mp hL₂_disj_all (Finset.mem_sdiff.mpr ⟨hvL₂, hvB₂⟩)
                (Finset.mem_union_right _ (Finset.mem_union_right _ hvG'))).elim
          · exact Finset.mem_union_left _ hvG
        · exact Finset.mem_union_right _ hvT
      ext v
      simp only [rightIntersectVerts_eq, L, L', Ribbon.comp_V, Ribbon.comp_B, Finset.mem_inter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hvL', hvnotG'B⟩, hvLT⟩
        rcases Finset.mem_union.mp hvL' with hvL'₂ | hvG'
        · by_cases hvB'₂ : v ∈ L'₂.B
          · have hvG' := G'.hA (hpcL'.1 ▸ hvB'₂); exact ⟨⟨hvG', hvnotG'B⟩, hside hvG' hvLT⟩
          · exact (Finset.disjoint_left.mp hL'₂_disj_all (Finset.mem_sdiff.mpr ⟨hvL'₂, hvB'₂⟩)
              hvLT).elim
        · exact ⟨⟨hvG', hvnotG'B⟩, hside hvG' hvLT⟩
      · rintro ⟨⟨hvG', hvnotG'B⟩, hvGT⟩
        exact ⟨⟨Finset.mem_union_right _ hvG', hvnotG'B⟩,
          (Finset.mem_union.mp hvGT).elim
            (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h))
            (Finset.mem_union_right _)⟩
    have hnotpc : ¬ IsProperlyComposableTriple L Tk L' := fun hpc ↦ by
      rcases hmid.2.2.2.2.2.2 with h1 | h2
      · rw [← hIL_eq, hpc.2.2.1] at h1; exact Finset.not_nonempty_empty h1
      · rw [← hIR_eq, hpc.2.2.2] at h2; exact Finset.not_nonempty_empty h2
    have hdisj_IL : Disjoint (L₂.V \ L₂.B) (leftIntersectVerts L Tk L') :=
      hL₂_disj_all.mono_right Finset.inter_subset_right
    have hdisj_IR : Disjoint (L'₂.V \ L'₂.B) (rightIntersectVerts L Tk L') :=
      hL'₂_disj_all.mono_right Finset.inter_subset_right
    obtain ⟨hEqL₂, hEqG⟩ := Ribbon.splitByIntersect_unique hL₂ hG hpcL rfl
      (hIL_eq.symm ▸ hmid.2.2.2.2.1) hdisj_IL
    obtain ⟨hEqL'₂, hEqG'⟩ := Ribbon.splitByIntersect_unique hL'₂ hG' hpcL' rfl
      (hIR_eq.symm ▸ hmid.2.2.2.2.2.1) hdisj_IR
    refine ⟨((L, c), L'), (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hLm, hcm⟩, hL'm⟩,
        hmid.2.2.1, hmid.2.2.2.1, hVL, hVL', hnotpc⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext hEqL₂.symm hEqL'₂.symm)
      (Prod.ext hEqG.symm hEqG'.symm)) rfl
  · -- Term equality: `f ((L, c), L') = g (((L₂, L'₂), (G, G')), c)`!
    intro ⟨⟨L, c⟩, L'⟩ hx
    obtain ⟨hxprod, h1, h2, _, _, _⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx
    obtain ⟨hxLc, hL'm⟩ := Finset.mem_product.mp hxprod
    obtain ⟨hLm, _⟩ := Finset.mem_product.mp hxLc
    set Tk := chainRibbon c.1 c.2
    set IL := leftIntersectVerts L Tk L'; set IR := rightIntersectVerts L Tk L'
    set L₂ := L.splitLeft IL; set G := L.splitRight IL
    set L'₂ := L'.splitLeft IR; set G' := L'.splitRight IR
    have hpcL := Ribbon.splitByIntersect_properlyComposable L IL
    have hpcL' := Ribbon.splitByIntersect_properlyComposable L' IR
    have hcompL := Ribbon.splitByIntersect_comp L IL
    have hcompL' := Ribbon.splitByIntersect_comp L' IR
    have hLp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hLm).1
    have hL'p := mem_properRibbonsLe.mp (Finset.mem_filter.mp hL'm).1
    have hB'L_le : L₂.B.card ≤ d := by
      rw [Ribbon.splitLeft_B, Ribbon.augRight_lmvs]
      exact ((isLeftmostMVS_lmvs L.simpleGraph L.A (L.B ∪ (IL ∩ L.V))).1.2.trans_le
        (mvsCard_le_left _ _ _)).trans hLp.2.1
    have hB'R_le : L'₂.B.card ≤ d := by
      rw [Ribbon.splitLeft_B, Ribbon.augRight_lmvs]
      exact ((isLeftmostMVS_lmvs L'.simpleGraph L'.A (L'.B ∪ (IR ∩ L'.V))).1.2.trans_le
        (mvsCard_le_left _ _ _)).trans hL'p.2.1
    have hcL : ribbonCoeff k p L = ribbonCoeff k p L₂ * ribbonCoeff k p G := by
      rw [← hcompL, ribbonCoeff_proper_comp hkn hpcL]
    have hcL' : ribbonCoeff k p L' = ribbonCoeff k p L'₂ * ribbonCoeff k p G' := by
      rw [← hcompL', ribbonCoeff_proper_comp hkn hpcL']
    have hmL : L.subMatrix d p ω = L₂.subMatrix d p ω * G.subMatrix d p ω := by
      rw [← hcompL, Ribbon.subMatrix_mul_eq_comp p L₂ G hpcL.1 hB'L_le ω]
    have hmL' : (L'.subMatrix d p ω)ᵀ = (G'.subMatrix d p ω)ᵀ * (L'₂.subMatrix d p ω)ᵀ := by
      rw [← hcompL', ← Ribbon.subMatrix_mul_eq_comp p L'₂ G' hpcL'.1 hB'R_le ω,
        Matrix.transpose_mul]
    have hmMid : G.subMatrix d p ω * Tk.subMatrix d p ω * (G'.subMatrix d p ω)ᵀ =
        (chainRibbon ((G, G') :: c.1) c.2).subMatrix d p ω := by
      have hG_Tk : G.B = Tk.A := by rw [Ribbon.splitRight_B]; exact h1
      rw [← Ribbon.subMatrix_transpose,
        Ribbon.subMatrix_mul_eq_comp p G Tk hG_Tk (by rw [Ribbon.splitRight_B]; exact hLp.2.2.1) ω,
        Ribbon.subMatrix_mul_eq_comp p (G.comp Tk hG_Tk) G'.transpose
          (by simp [h2, G', Ribbon.splitRight_B]) (by simpa [h2] using hL'p.2.2.1) ω]; rfl
    dsimp only [chainCoeff]; rw [hcL, hcL', hmL, hmL']
    rw [show ribbonCoeff k p L₂ * ribbonCoeff k p G * chainCoeff k p c.1 c.2 *
          (ribbonCoeff k p L'₂ * ribbonCoeff k p G') =
        ribbonCoeff k p L₂ * (ribbonCoeff k p G * chainCoeff k p c.1 c.2 * ribbonCoeff k p G') *
          ribbonCoeff k p L'₂ by ring,
      show L₂.subMatrix d p ω * G.subMatrix d p ω * Tk.subMatrix d p ω *
          ((G'.subMatrix d p ω)ᵀ * (L'₂.subMatrix d p ω)ᵀ) =
        L₂.subMatrix d p ω * (chainRibbon ((G, G') :: c.1) c.2).subMatrix d p ω *
          (L'₂.subMatrix d p ω)ᵀ by rw [← hmMid]; simp only [Matrix.mul_assoc]]

/-- Helper: expand `L_mat * F_j * L_matᵀ` into composable triples. -/
private lemma decomp_step_prod_eq {n d D_V C : ℕ} (j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    let lefts := validLeftRibbons n d D_V
    let chains := validMidIntChains n d D_V C j
    let compTriples := ((lefts ×ˢ chains) ×ˢ lefts).filter fun x ↦
      x.1.1.B = (chainRibbon x.1.2.1 x.1.2.2).A ∧ (chainRibbon x.1.2.1 x.1.2.2).B = x.2.B
    leftSumMatrix n d D_V k p ω * decompF n d D_V C j k p ω *
        (leftSumMatrix n d D_V k p ω)ᵀ =
      ∑ x ∈ compTriples,
        (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ) := by
  intro lefts chains compTriples
  have hAB : leftSumMatrix n d D_V k p ω * decompF n d D_V C j k p ω =
      ∑ q ∈ lefts ×ˢ chains, (ribbonCoeff k p q.1 * chainCoeff k p q.2.1 q.2.2) •
        (q.1.subMatrix d p ω * (chainRibbon q.2.1 q.2.2).subMatrix d p ω) := by
    unfold leftSumMatrix decompF; rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Finset.sum_product']
  have hABC : leftSumMatrix n d D_V k p ω * decompF n d D_V C j k p ω *
        (leftSumMatrix n d D_V k p ω)ᵀ =
      ∑ x ∈ (lefts ×ˢ chains) ×ˢ lefts,
        (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ) := by
    rw [hAB]; unfold leftSumMatrix; rw [Matrix.transpose_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Finset.sum_product']
  refine hABC.trans
    (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨⟨L, c⟩, L'⟩ hx hnot ↦ ?_).symm
  have hbad : L.B ≠ (chainRibbon c.1 c.2).A ∨ (chainRibbon c.1 c.2).B ≠ L'.B := by
    simp only [Finset.mem_filter, hx, true_and, not_and_or] at hnot; exact hnot
  rcases hbad with h1 | h2
  · rw [Ribbon.subMatrix_mul_eq_zero_of_ne p L (chainRibbon c.1 c.2) h1 ω, Matrix.zero_mul,
      smul_zero]
  · rw [← Ribbon.subMatrix_transpose, Matrix.mul_assoc,
      Ribbon.subMatrix_mul_eq_zero_of_ne p (chainRibbon c.1 c.2) L'.transpose h2 ω,
      Matrix.mul_zero, smul_zero]

/-- Helper: split a finite sum over a disjoint covering pair of filtered subsets. -/
private lemma finset_sum_filter_split {α β : Type*} [AddCommMonoid β]
    (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : α → β)
    (hPQ : ∀ x ∈ S, (P x → ¬ Q x) ∧ (P x ∨ Q x)) :
    ∑ x ∈ S, h x = (∑ x ∈ S.filter P, h x) + ∑ x ∈ S.filter Q, h x := by
  classical
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun x hx h1 h2 ↦ (hPQ x hx).1 h1 h2)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun hx ↦ (hPQ x hx).2.elim (fun h1 ↦ Or.inl ⟨hx, h1⟩) fun h2 ↦ Or.inr ⟨hx, h2⟩,
    fun hx ↦ hx.elim And.left And.left⟩

/-- **Inductive step (`appendix-decomposition.tex:65, 99-187`)**:
`I_j = L_mat * F_j * L_matᵀ - T^{vert}_j - T^{edge}_{j+1} - I_{j+1}`. -/
theorem decomp_step {n d D_V C : ℕ} (j : ℕ) {k p : ℝ} (hkn : 0 < k / n)
    (ω : NonDiagEdge n → Bool) :
    decompI n d D_V C j k p ω =
      leftSumMatrix n d D_V k p ω * decompF n d D_V C j k p ω *
          (leftSumMatrix n d D_V k p ω)ᵀ -
        decompTVert n d D_V C j k p ω -
        decompTEdgeStep n d D_V C j k p ω -
        decompI n d D_V C (j + 1) k p ω := by
  let lefts := validLeftRibbons n d D_V
  let chains := validMidIntChains n d D_V C j
  let f : ((Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n) →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun x ↦
    (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
      (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
        (x.2.subMatrix d p ω)ᵀ)
  let compTriples := ((lefts ×ˢ chains) ×ˢ lefts).filter fun x ↦
    x.1.1.B = (chainRibbon x.1.2.1 x.1.2.2).A ∧ (chainRibbon x.1.2.1 x.1.2.2).B = x.2.B
  have hprod_eq : leftSumMatrix n d D_V k p ω * decompF n d D_V C j k p ω *
        (leftSumMatrix n d D_V k p ω)ᵀ = ∑ x ∈ compTriples, f x :=
    decomp_step_prod_eq j k p ω
  let Pbad : ((Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n) → Prop := fun x ↦
    D_V < properVertsWith x.1.1 (x.1.2.1.map Prod.fst) ∨
      D_V < properVertsWith x.2 (x.1.2.1.map Prod.snd)
  let Pok : ((Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n) → Prop := fun x ↦
    properVertsWith x.1.1 (x.1.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x.2 (x.1.2.1.map Prod.snd) ≤ D_V
  let Ppc : ((Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n) → Prop := fun x ↦
    IsProperlyComposableTriple x.1.1 (chainRibbon x.1.2.1 x.1.2.2) x.2
  let badVert := compTriples.filter Pbad
  let okVert := compTriples.filter Pok
  let okProp := @Finset.filter _ Ppc (Classical.decPred _) okVert
  let okInter := @Finset.filter _ (fun x ↦ ¬ Ppc x) (Classical.decPred _) okVert
  have hpart1 : ∑ x ∈ compTriples, f x = (∑ x ∈ badVert, f x) + ∑ x ∈ okVert, f x :=
    finset_sum_filter_split compTriples Pbad Pok f fun _ _ ↦ ⟨by dsimp [Pbad, Pok]; omega,
      by dsimp [Pbad, Pok]; omega⟩
  have hpart2 : ∑ x ∈ okVert, f x = (∑ x ∈ okProp, f x) + ∑ x ∈ okInter, f x :=
    @finset_sum_filter_split _ _ _ okVert Ppc (fun x ↦ ¬ Ppc x) (Classical.decPred _)
      (Classical.decPred _) f fun _ _ ↦ ⟨fun h1 h2 ↦ h2 h1, Classical.em _⟩
  have hbadVert_eq : ∑ x ∈ badVert, f x = decompTVert n d D_V C j k p ω := by
    unfold decompTVert; refine congrArg (fun s ↦ ∑ x ∈ s, f x) ?_
    ext x; simp only [badVert, Pbad, compTriples, lefts, chains, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩
  have hokProp_eq : ∑ x ∈ okProp, f x = decompI n d D_V C j k p ω := by
    unfold decompI; refine congrArg (fun s ↦ ∑ x ∈ s, f x) ?_
    ext x; simp only [okProp, Ppc, okVert, Pok, compTriples, lefts, chains, Finset.mem_filter]
    exact ⟨fun ⟨⟨⟨h1, _⟩, h3, h4⟩, hpc⟩ ↦ ⟨h1, hpc, h3, h4⟩,
      fun ⟨h1, hpc, h3, h4⟩ ↦ ⟨⟨⟨h1, hpc.1, hpc.2.1⟩, h3, h4⟩, hpc⟩⟩
  let splitAll := @Finset.filter _ (fun x ↦
    IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ∧
      IsProperlyComposableTriple x.1.1.1 (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2)
        x.1.1.2 ∧
      properVertsWith x.1.1.1 (x.1.2.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x.1.1.2 (x.1.2.2 :: x.2.1.map Prod.snd) ≤ D_V) (Classical.decPred _)
    (((lefts ×ˢ lefts) ×ˢ (lefts ×ˢ lefts)) ×ˢ chains)
  let g : (((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
        (List (Ribbon n × Ribbon n) × Ribbon n)) →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun x ↦
    (ribbonCoeff k p x.1.1.1 * chainCoeff k p ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2 *
        ribbonCoeff k p x.1.1.2) •
      (x.1.1.1.subMatrix d p ω *
        (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2).subMatrix d p ω *
        (x.1.1.2.subMatrix d p ω)ᵀ)
  have hokInter_eq : ∑ x ∈ okInter, f x = ∑ y ∈ splitAll, g y := by
    have hbij := decomp_step_inter_bij (n := n) (d := d) (D_V := D_V) (C := C) j (k := k) (p := p)
      hkn ω
    refine (congrArg (fun s ↦ ∑ x ∈ s, f x) ?_).trans
      (hbij.trans (congrArg (fun s ↦ ∑ y ∈ s, g y) ?_))
    · ext x; simp only [okInter, Ppc, okVert, Pok, compTriples, lefts, chains, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
        fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩⟩
    · ext y; simp only [splitAll, lefts, chains, Finset.mem_filter]
  let PspOk : (((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
      (List (Ribbon n × Ribbon n) × Ribbon n)) → Prop := fun x ↦
    x.1.2.1.midEdges.card ≤ x.1.2.1.V.card + C * d ∧
      x.1.2.2.midEdges.card ≤ x.1.2.2.V.card + C * d
  let PspBad : (((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
      (List (Ribbon n × Ribbon n) × Ribbon n)) → Prop := fun x ↦
    x.1.2.1.V.card + C * d < x.1.2.1.midEdges.card ∨
      x.1.2.2.V.card + C * d < x.1.2.2.midEdges.card
  let splitOk := splitAll.filter PspOk
  let splitBad := splitAll.filter PspBad
  have hsplit_union : ∑ y ∈ splitAll, g y = (∑ y ∈ splitOk, g y) + ∑ y ∈ splitBad, g y :=
    finset_sum_filter_split splitAll PspOk PspBad g fun _ _ ↦ ⟨by dsimp [PspOk, PspBad]; omega,
      by dsimp [PspOk, PspBad]; omega⟩
  have hsplitBad_eq : ∑ y ∈ splitBad, g y = decompTEdgeStep n d D_V C j k p ω := by
    unfold decompTEdgeStep; refine congrArg (fun s ↦ ∑ y ∈ s, g y) ?_
    ext y; simp only [splitBad, PspBad, splitAll, lefts, chains, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩⟩
  have hsplitOk_eq : ∑ y ∈ splitOk, g y = decompI n d D_V C (j + 1) k p ω := by
    unfold decompI
    refine Finset.sum_bij (fun y _ ↦ ((y.1.1.1, ((y.1.2.1, y.1.2.2) :: y.2.1, y.2.2)), y.1.1.2))
      ?_ ?_ ?_ ?_
    · intro ⟨⟨⟨L₂, L'₂⟩, ⟨G, G'⟩⟩, c⟩ hy
      obtain ⟨hyall, hE1, hE2⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyprod, hmid, hpc_next, hVL₂, hVL'₂⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hyall
      obtain ⟨hyL, hcm⟩ := Finset.mem_product.mp hyprod
      obtain ⟨hyL2, hyG⟩ := Finset.mem_product.mp hyL
      obtain ⟨hL₂m, hL'₂m⟩ := Finset.mem_product.mp hyL2
      obtain ⟨hGm, hG'm⟩ := Finset.mem_product.mp hyG
      have hV1 : properVertsList (G :: c.1.map Prod.fst) ≤ D_V :=
        (properVertsList_le_properVertsWith L₂ _).trans hVL₂
      have hV2 : properVertsList (G' :: c.1.map Prod.snd) ≤ D_V :=
        (properVertsList_le_properVertsWith L'₂ _).trans hVL'₂
      have hcnext : ((G, G') :: c.1, c.2) ∈ validMidIntChains n d D_V C (j + 1) :=
        mem_validMidIntChains.mpr
          ⟨G, G', c.1, rfl, mem_validMidIntChains.mp hcm, hGm, hG'm, hmid, hV1, hV2, hE1, hE2⟩
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL₂m, hcnext⟩, hL'₂m⟩,
          hpc_next, hVL₂, hVL'₂⟩
    · intro ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, ⟨a5, a6⟩⟩ _ ⟨⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩, ⟨b5, b6⟩⟩ _ hEq
      simp only [Prod.mk.injEq, List.cons.injEq] at hEq
      rcases hEq with ⟨⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rfl
    · intro ⟨⟨L₂, ⟨pairs, T⟩⟩, L'₂⟩ hz
      obtain ⟨hzprod, hpc_next, hVL₂, hVL'₂⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz
      obtain ⟨hzLc, hL'₂m⟩ := Finset.mem_product.mp hzprod
      obtain ⟨hL₂m, hcm⟩ := Finset.mem_product.mp hzLc
      obtain ⟨G, G', rest, rfl, hrest, hGm, hG'm, hmid, _, _, hE1, hE2⟩ :=
        mem_validMidIntChains.mp hcm
      have hy_all : (((L₂, L'₂), (G, G')), (rest, T)) ∈ splitAll :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hL₂m, hL'₂m⟩, Finset.mem_product.mpr ⟨hGm, hG'm⟩⟩,
            mem_validMidIntChains.mpr hrest⟩, hmid, hpc_next, hVL₂, hVL'₂⟩
      exact ⟨(((L₂, L'₂), (G, G')), (rest, T)), Finset.mem_filter.mpr ⟨hy_all, hE1, hE2⟩, rfl⟩
    · intro _ _; rfl
  rw [hprod_eq, hpart1, hpart2, hbadVert_eq, hokProp_eq, hokInter_eq, hsplit_union,
    hsplitOk_eq, hsplitBad_eq]
  abel

/-- Termination of `decompI`: `decompI j = 0` for all `j > 2 * d`
(`appendix-decomposition.tex:189-196`). -/
theorem decompI_eq_zero_of_gt {n d D_V C j : ℕ} (hgt : 2 * d < j) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : decompI n d D_V C j k p ω = 0 := by
  unfold decompI; rw [validMidIntChains_eq_empty_of_gt hgt]; simp

/-- Total too-many-vertices truncation error (`psdness.tex:433-438`). -/
@[expose] noncomputable def truncErrorVerts (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  -decompTVertInit n d D_V k p ω +
    ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • decompTVert n d D_V C j k p ω

/-- Formula for `truncErrorVerts`. -/
theorem truncErrorVerts_eq (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    truncErrorVerts n d D_V C k p ω = -decompTVertInit n d D_V k p ω +
      ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • decompTVert n d D_V C j k p ω := rfl

/-- Total too-many-edges-in-one-part truncation error (`psdness.tex:439-449`). -/
@[expose] noncomputable def truncErrorEdges (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  decompTEdgeInitAll n d D_V C k p ω +
    ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • decompTEdgeStep n d D_V C j k p ω

/-- Formula for `truncErrorEdges`. -/
theorem truncErrorEdges_eq (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    truncErrorEdges n d D_V C k p ω = decompTEdgeInitAll n d D_V C k p ω +
      ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • decompTEdgeStep n d D_V C j k p ω :=
  rfl

/-- **Lemma (`lem:fullribbondecomposition`, `psdness.tex:423-465`, `appendix-decomposition.tex`)**:
exact approximate PSD decomposition of `renormalizedMomentMatrix` into
`L_mat * (∑_{j=0}^{2 d} (-1)^j F_j) * L_matᵀ + truncErrorVerts + truncErrorEdges`. -/
theorem full_ribbon_decomposition {n d D_V C : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    (ω : NonDiagEdge n → Bool) :
    renormalizedMomentMatrix n d D_V k p ω =
      leftSumMatrix n d D_V k p ω *
          (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • decompF n d D_V C j k p ω) *
          (leftSumMatrix n d D_V k p ω)ᵀ +
        truncErrorVerts n d D_V C k p ω + truncErrorEdges n d D_V C k p ω := by
  -- Telescope `I_0 = ∑_{j=0}^{m-1} (-1)^j (L F_j Lᵀ - T^{vert}_j - T^{edge}_{j+1}) + (-1)^m I_m`
  have htelescope : ∀ m : ℕ,
      decompI n d D_V C 0 k p ω =
        leftSumMatrix n d D_V k p ω *
            (∑ j ∈ Finset.range m, ((-1 : ℝ) ^ j) • decompF n d D_V C j k p ω) *
            (leftSumMatrix n d D_V k p ω)ᵀ +
          (∑ j ∈ Finset.range m, ((-1 : ℝ) ^ (j + 1)) • decompTVert n d D_V C j k p ω) +
          (∑ j ∈ Finset.range m, ((-1 : ℝ) ^ (j + 1)) • decompTEdgeStep n d D_V C j k p ω) +
          ((-1 : ℝ) ^ m) • decompI n d D_V C m k p ω := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        decomp_step (n := n) (d := d) (D_V := D_V) (C := C) m (k := k) (p := p) hkn ω,
        smul_sub, smul_sub, smul_sub]
      have hsign : ∀ M : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ,
          ((-1 : ℝ) ^ (m + 1)) • M = -(((-1 : ℝ) ^ m) • M) :=
        fun M ↦ by rw [pow_succ, mul_neg_one, neg_smul]
      rw [hsign (decompTVert n d D_V C m k p ω), hsign (decompTEdgeStep n d D_V C m k p ω),
        hsign (decompI n d D_V C (m + 1) k p ω)]; abel
  have hterm := htelescope (2 * d + 1)
  rw [decompI_eq_zero_of_gt (by omega : 2 * d < 2 * d + 1), smul_zero, add_zero] at hterm
  rw [decomp_base (C := C) hkn ω, hterm]; unfold truncErrorVerts truncErrorEdges; abel

end Papers.arxiv_2111_09250
