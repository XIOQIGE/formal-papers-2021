module

/- Source paper attribution (adapted work):
Authors: Nolan Faught, Mark Kempton, Adam Knudson.
Title: A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges.
Source: arXiv:2108.01061v1 (dated 2021-08-02), https://arxiv.org/abs/2108.01061v1.
Copyright (c) 2021 Nolan Faught, Mark Kempton, Adam Knudson.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty
  (CC BY 4.0 Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated adapted work modified from the
  original preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.ElectricalNetwork.OneSum

/-!
# The 1-Separation Formula for Kemeny's Constant

Formalization of the notation, 1-sum preliminaries, vertex moment formulas, and 1-separation
identities for Kemeny's constant from Faught, Kempton, and Knudson, *A 1-Separation Formula for
the Graph Kemeny Constant and Braess Edges* (`arXiv:2108.01061v1`, dated 2021-08-02).

## Main declarations

- **Section 1.1 bridges & 1-sum symmetry**:
  `Papers.arxiv_2108_01061.kemenyConstant_eq_sum_degree_mul_effectiveResistance_of_pos`,
  `Papers.arxiv_2108_01061.four_mul_card_edgeFinset_mul_kemenyConstant`,
  `Papers.arxiv_2108_01061.effectiveResistance_oneSum_inl_inr_unit`,
  `Papers.arxiv_2108_01061.oneSumIsoComm`.
- **1-sum vertex moments and binary 1-separation formula**:
  `Papers.arxiv_2108_01061.moment_oneSum_inl`, `Papers.arxiv_2108_01061.moment_oneSum_cut`,
  `Papers.arxiv_2108_01061.moment_oneSum_inr`,
  `Papers.arxiv_2108_01061.add_card_edgeFinset_mul_kemenyConstant_oneSum`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum`.
- **Left-associative multi-1-sum chains**:
  `Papers.arxiv_2108_01061.OneSumChainVertex`,
  `Papers.arxiv_2108_01061.instFintypeOneSumChainVertex`,
  `Papers.arxiv_2108_01061.chainRightVertex`, `Papers.arxiv_2108_01061.oneSumChainGraph`,
  `Papers.arxiv_2108_01061.instFintypeEdgeSetOneSumChainGraph`,
  `Papers.arxiv_2108_01061.chainIncl`, `Papers.arxiv_2108_01061.chainInclEmb`,
  `Papers.arxiv_2108_01061.connected_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.card_edgeFinset_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.chainIncl_attachR_eq_chainIncl_attachL`,
  `Papers.arxiv_2108_01061.effectiveResistance_oneSumChainGraph_same`,
  `Papers.arxiv_2108_01061.effectiveResistance_oneSumChainGraph_cross`,
  `Papers.arxiv_2108_01061.effectiveResistance_oneSumChainGraph_cut`,
  `Papers.arxiv_2108_01061.effectiveResistance_oneSumChainGraph_ends`.
- **Multi-1-sum moments, Kemeny constant, and bouquet corollary**:
  `Papers.arxiv_2108_01061.moment_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.moment_oneSumChainGraph_ambient`,
  `Papers.arxiv_2108_01061.moment_oneSumChainGraph_right`,
  `Papers.arxiv_2108_01061.sum_card_edgeFinset_mul_kemenyConstant_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSumChainGraph`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSumChainGraph_eq_sum_resistance`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSumBouquet`.
- **Concrete verification witnesses**:
  `Papers.arxiv_2108_01061.pathGraph_four_oneSum_witness`,
  `Papers.arxiv_2108_01061.pathGraph_four_chain_witness`,
  `Papers.arxiv_2108_01061.starGraph_four_bouquet_witness`,
  `Papers.arxiv_2108_01061.lollipop_oneSum_witness`,
  `Papers.arxiv_2108_01061.subsingleton_oneSum_witness`.

## Source correspondence

* `main.tex` (lines 130–461):
  - §1.1 (`130–194`): `thm:kemeny`
    (`SimpleGraph.kemenyConstant_eq_sum_degree_mul_effectiveResistance`,
    `Papers.arxiv_2108_01061.kemenyConstant_eq_sum_degree_mul_effectiveResistance_of_pos`), moment
    definition (`SimpleGraph.moment`), 1-sum definition (`SimpleGraph.oneSum`), `prop:1sepres`
    (`SimpleGraph.effectiveResistance_oneSum_inl_inr`,
    `Papers.arxiv_2108_01061.effectiveResistance_oneSum_inl_inr_unit`).
  - §2 (`248–461`):
    - `thm:kem1sepformula` (`257–321`) — `Papers.arxiv_2108_01061.kemenyConstant_oneSum` (via
      `Papers.arxiv_2108_01061.moment_oneSum_inl` and `Papers.arxiv_2108_01061.moment_oneSum_inr`).
    - `thm:momentmany1seps` (`326–351`) — `Papers.arxiv_2108_01061.moment_oneSumChainGraph` (and
      right-end dual `Papers.arxiv_2108_01061.moment_oneSumChainGraph_right`).
    - `thm:kemenymany1seps` (`378–449`) — `Papers.arxiv_2108_01061.kemenyConstant_oneSumChainGraph`.
    - `cor:kemenymanyG1v` (`452–460`) — `Papers.arxiv_2108_01061.kemenyConstant_oneSumBouquet`.
-/

@[expose] public section

namespace Papers.arxiv_2108_01061

open SimpleGraph ElectricalNetwork

/-! ### 1. Section 1.1 Preliminaries and 1-Sum Symmetry -/

section PrelimHelpers

private lemma card_edgeFinset_eq_ncard {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]

private lemma edgeSet_ncard_oneSum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  have h := card_edgeFinset_oneSum G₁ G₂ v₁ v₂
  rwa [card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard] at h

private lemma card_edgeFinset_oneSum_general {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] [Fintype (G₁.oneSum G₂ v₁ v₂).edgeSet] :
    (G₁.oneSum G₂ v₁ v₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
  rw [card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard,
    edgeSet_ncard_oneSum]

private lemma sum_degrees_eq_twice_card_edges_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  have h : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges using 2
    rw [card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard]
  exact_mod_cast h

private lemma degree_oneSum_inl_of_ne' {V₁ V₂ : Type*} [Fintype V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] [DecidableRel (G₁.oneSum G₂ v₁ v₂).Adj]
    [DecidableRel G₁.Adj] {a : V₁} (ha : a ≠ v₁) :
    (G₁.oneSum G₂ v₁ v₂).degree (.inl a) = G₁.degree a := by
  classical
  let _ := Fintype.ofFinite V₂
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have h := degree_oneSum_inl_of_ne G₁ G₂ v₁ v₂ ha
  rwa [← ncard_neighborSet, ← ncard_neighborSet] at h

private lemma degree_oneSum_inl_self' {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] [DecidableRel (G₁.oneSum G₂ v₁ v₂).Adj]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁.oneSum G₂ v₁ v₂).degree (.inl v₁) = G₁.degree v₁ + G₂.degree v₂ := by
  classical
  rw [← ncard_neighborSet, ← ncard_neighborSet, ← ncard_neighborSet]
  have h := degree_oneSum_inl_self G₁ G₂ v₁ v₂
  rwa [← ncard_neighborSet, ← ncard_neighborSet, ← ncard_neighborSet] at h

private lemma degree_oneSum_inr' {V₁ V₂ : Type*} [Finite V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] [DecidableRel (G₁.oneSum G₂ v₁ v₂).Adj]
    [DecidableRel G₂.Adj] (b : {b : V₂ // b ≠ v₂}) :
    (G₁.oneSum G₂ v₁ v₂).degree (.inr b) = G₂.degree b.1 := by
  classical
  let _ := Fintype.ofFinite V₁
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have h := degree_oneSum_inr G₁ G₂ v₁ v₂ b
  rwa [← ncard_neighborSet, ← ncard_neighborSet] at h

private lemma effectiveResistance_self_one {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.effectiveResistance 1 v v = 0 := by
  rw [effectiveResistance_def, (G.resistorNetwork 1).effectiveResistance_self]

private lemma effectiveResistance_symm_one {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.effectiveResistance 1 u v = G.effectiveResistance 1 v u := by
  rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_symm, ← effectiveResistance_def]

private lemma nontrivial_of_card_edgeFinset_pos {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (hm : 0 < G.edgeFinset.card) : Nontrivial V := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with
  | _ x y => exact ⟨⟨x, y, G.ne_of_adj (G.mem_edgeFinset.mp he)⟩⟩

private lemma sum_oneSumVertex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    {v₂ : V₂} (instOS : Fintype (OneSumVertex V₁ V₂ v₂)) (f : OneSumVertex V₁ V₂ v₂ → ℝ) :
    @Finset.sum _ _ _ (@Finset.univ _ instOS) f =
      (∑ a : V₁, f (.inl a)) + ∑ b : {b : V₂ // b ≠ v₂}, f (.inr b) := by
  let instSum : Fintype (OneSumVertex V₁ V₂ v₂) :=
    @instFintypeSum V₁ {b : V₂ // b ≠ v₂} _ (Subtype.fintype _)
  rw [Subsingleton.elim instOS instSum]
  exact Fintype.sum_sum_type f

end PrelimHelpers

section Section1Bridges

/-- Palacios–Renom effective-resistance formula for Kemeny's constant of a finite connected simple
graph with at least one edge (`0 < |E(G)|`). -/
theorem kemenyConstant_eq_sum_degree_mul_effectiveResistance_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected)
    (hm : 0 < G.edgeFinset.card) :
    G.kemenyConstant =
      (1 / (4 * (G.edgeFinset.card : ℝ))) *
        ∑ i : V, ∑ j : V,
          (G.degree i : ℝ) * (G.degree j : ℝ) * G.effectiveResistance 1 i j := by
  have hnt : Nontrivial V := nontrivial_of_card_edgeFinset_pos hm
  exact kemenyConstant_eq_sum_degree_mul_effectiveResistance hG

/-- Unconditional cleared-denominator moment identity `4 |E(G)| K(G) = ∑ j, deg(j) μ(G, j)` on
any connected finite simple graph, including one-vertex graphs where both sides vanish. -/
theorem four_mul_card_edgeFinset_mul_kemenyConstant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (hG : G.Connected) :
    4 * (G.edgeFinset.card : ℝ) * G.kemenyConstant =
      ∑ j : V, (G.degree j : ℝ) * G.moment j := by
  by_cases hnt : Nontrivial V
  · rw [kemenyConstant_eq_sum_degree_mul_moment hG]
    have hm_pos : 0 < G.edgeFinset.card := by
      by_contra h0
      have hcard0 : G.edgeFinset.card = 0 := by omega
      have hdeg0 : ∑ v : V, G.degree v = 0 := by
        have hs := sum_degrees_eq_twice_card_edges_real G
        rw [hcard0, Nat.cast_zero, mul_zero] at hs
        exact_mod_cast hs
      obtain ⟨u, v, huv⟩ := hnt
      obtain ⟨p⟩ := hG.preconnected u v
      cases p with
      | nil => exact huv rfl
      | @cons _ w _ hadj _ =>
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
        have hle : G.degree u ≤ ∑ x : V, G.degree x :=
          Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.degree x)) (Finset.mem_univ u)
        omega
    have hm_ne : (4 * (G.edgeFinset.card : ℝ)) ≠ 0 := by positivity
    field_simp [hm_ne]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hcard0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ x y => exact G.ne_of_adj (G.mem_edgeFinset.mp he) (Subsingleton.elim x y)
    have hdeg0 : ∀ j : V, G.degree j = 0 := fun j ↦ by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact G.ne_of_adj ((G.mem_neighborFinset j y).mp hy) (Subsingleton.elim j y)
    simp_rw [hdeg0]
    simp [hcard0]

/-- Unit-resistance cut-vertex resistance additivity on a 1-sum of two connected finite simple
graphs: `R_eff(G₁ ⊕ G₂; i, j) = R_eff(G₁; i, v₁) + R_eff(G₂; v₂, j)`. -/
theorem effectiveResistance_oneSum_inl_inr_unit {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (i : V₁) (j : V₂) :
    (G₁.oneSum G₂ v₁ v₂).effectiveResistance 1 (.inl i) (oneSumInr v₁ v₂ j) =
      G₁.effectiveResistance 1 i v₁ + G₂.effectiveResistance 1 v₂ j :=
  effectiveResistance_oneSum_inl_inr G₁ G₂ v₁ v₂ one_pos (hG₁.preconnected i v₁)
    (hG₂.preconnected v₂ j)

/-- Canonical graph isomorphism `G₁.oneSum G₂ v₁ v₂ ≃g G₂.oneSum G₁ v₂ v₁` swapping the two
summands of a 1-sum while identifying their cut vertices. -/
noncomputable def oneSumIsoComm {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) : G₁.oneSum G₂ v₁ v₂ ≃g G₂.oneSum G₁ v₂ v₁ where
  toFun | .inl a => oneSumInr v₂ v₁ a | .inr b => .inl b.1
  invFun | .inl b => oneSumInr v₁ v₂ b | .inr a => .inl a.1
  left_inv
    | .inl a => by
        by_cases ha : a = v₁
        · subst ha; simp
        · simp [ha]
    | .inr ⟨b, hb⟩ => by simp [hb]
  right_inv
    | .inl b => by
        by_cases hb : b = v₂
        · subst hb; simp
        · simp [hb]
    | .inr ⟨a, ha⟩ => by simp [ha]
  map_rel_iff' {x y} := by
    have hcross : ∀ (a : V₁) (b : {x : V₂ // x ≠ v₂}),
        (G₂.oneSum G₁ v₂ v₁).Adj (oneSumInr v₂ v₁ a) (.inl b.1) ↔ a = v₁ ∧ G₂.Adj v₂ b.1 := by
      intro a b
      by_cases ha : a = v₁
      · subst ha; simp
      · simp [ha, b.2]
    rcases x with a₁ | ⟨b₁, hb₁⟩ <;> rcases y with a₂ | ⟨b₂, hb₂⟩
    · exact oneSumInr_adj_iff G₂ G₁ v₂ v₁ a₁ a₂
    · exact hcross a₁ ⟨b₂, hb₂⟩
    · rw [(G₂.oneSum G₁ v₂ v₁).adj_comm, (G₁.oneSum G₂ v₁ v₂).adj_comm]
      exact hcross a₂ ⟨b₁, hb₁⟩
    · exact oneSum_adj_inl_inl G₂ G₁ v₂ v₁ b₁ b₂

@[scoped simp]
theorem oneSumIsoComm_apply_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a : V₁) :
    oneSumIsoComm G₁ G₂ v₁ v₂ (.inl a) = oneSumInr v₂ v₁ a := rfl

@[scoped simp]
theorem oneSumIsoComm_apply_oneSumInr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    oneSumIsoComm G₁ G₂ v₁ v₂ (oneSumInr v₁ v₂ b) = .inl b := by
  by_cases hb : b = v₂
  · subst hb; simp [oneSumIsoComm]
  · simp [hb, oneSumIsoComm]

@[scoped simp]
theorem oneSumIsoComm_symm_apply_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    (oneSumIsoComm G₁ G₂ v₁ v₂).symm (.inl b) = oneSumInr v₁ v₂ b := rfl

@[scoped simp]
theorem oneSumIsoComm_symm_apply_oneSumInr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) (a : V₁) :
    (oneSumIsoComm G₁ G₂ v₁ v₂).symm (oneSumInr v₂ v₁ a) = .inl a := by
  by_cases ha : a = v₁
  · subst ha; simp [oneSumIsoComm]
  · simp [ha, oneSumIsoComm]

end Section1Bridges

/-! ### 2. Vertex Moments of a 1-Sum and Theorem 2.1 -/

section BinaryOneSeparation

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Vertex moment at a left-summand vertex `.inl u` in `G₁.oneSum G₂ v₁ v₂`. -/
theorem moment_oneSum_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [instOS : Fintype (OneSumVertex V₁ V₂ v₂)] [Fintype G₂.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (u : V₁) :
    (G₁.oneSum G₂ v₁ v₂).moment (.inl u) =
      G₁.moment u + G₂.moment v₂ +
        2 * (G₂.edgeFinset.card : ℝ) * G₁.effectiveResistance 1 u v₁ := by
  classical
  let G := G₁.oneSum G₂ v₁ v₂
  rw [moment_eq_sum_degree G (.inl u), sum_oneSumVertex instOS]
  have hres_left : ∀ a : V₁, G.effectiveResistance 1 (.inl a) (.inl u) =
      G₁.effectiveResistance 1 a u := fun a ↦
    effectiveResistance_oneSum_inl G₁ G₂ v₁ v₂ one_pos (hG₁.preconnected a u)
  have hres_right : ∀ b : {b : V₂ // b ≠ v₂}, G.effectiveResistance 1 (.inr b) (.inl u) =
      G₁.effectiveResistance 1 u v₁ + G₂.effectiveResistance 1 v₂ b.1 := fun b ↦ by
    rw [effectiveResistance_symm_one, ← oneSumInr_of_ne v₁ b.2]
    exact effectiveResistance_oneSum_inl_inr_unit G₁ G₂ v₁ v₂ hG₁ hG₂ u b.1
  have hL : ∑ a : V₁, (G.degree (.inl a) : ℝ) * G.effectiveResistance 1 (.inl a) (.inl u) =
      G₁.moment u + (G₂.degree v₂ : ℝ) * G₁.effectiveResistance 1 u v₁ := by
    simp_rw [hres_left]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁),
      degree_oneSum_inl_self' G₁ G₂ v₁ v₂]
    have her : ∑ a ∈ Finset.univ.erase v₁,
        (G.degree (.inl a) : ℝ) * G₁.effectiveResistance 1 a u =
        ∑ a ∈ Finset.univ.erase v₁, (G₁.degree a : ℝ) * G₁.effectiveResistance 1 a u :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [degree_oneSum_inl_of_ne' G₁ G₂ v₁ v₂ (Finset.ne_of_mem_erase ha)]
    rw [her, Nat.cast_add, add_mul, add_assoc]
    have hback := Finset.add_sum_erase Finset.univ
      (fun a : V₁ ↦ (G₁.degree a : ℝ) * G₁.effectiveResistance 1 a u) (Finset.mem_univ v₁)
    rw [← moment_eq_sum_degree] at hback
    rw [effectiveResistance_symm_one G₁ v₁ u] at hback
    rw [effectiveResistance_symm_one G₁ v₁ u]
    linarith [hback]
  have hR : ∑ b : {b : V₂ // b ≠ v₂},
      (G.degree (.inr b) : ℝ) * G.effectiveResistance 1 (.inr b) (.inl u) =
      ((∑ b ∈ Finset.univ.erase v₂, (G₂.degree b : ℝ)) * G₁.effectiveResistance 1 u v₁) +
        G₂.moment v₂ := by
    have hterm : ∀ b : {b : V₂ // b ≠ v₂},
        (G.degree (.inr b) : ℝ) * G.effectiveResistance 1 (.inr b) (.inl u) =
        (G₂.degree b.1 : ℝ) * G₁.effectiveResistance 1 u v₁ +
          (G₂.degree b.1 : ℝ) * G₂.effectiveResistance 1 b.1 v₂ := fun b ↦ by
      rw [hres_right b, degree_oneSum_inr' G₁ G₂ v₁ v₂ b, effectiveResistance_symm_one G₂ v₂ b.1]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ b : {b : V₂ // b ≠ v₂}, (G₂.degree b.1 : ℝ) * G₁.effectiveResistance 1 u v₁) =
        (∑ b ∈ Finset.univ.erase v₂, (G₂.degree b : ℝ)) * G₁.effectiveResistance 1 u v₁ := by
      rw [Finset.sum_mul]
      exact (Finset.sum_subtype (Finset.univ.erase v₂) (fun _ ↦ by simp)
        (fun b ↦ (G₂.degree b : ℝ) * G₁.effectiveResistance 1 u v₁)).symm
    have h2 : (∑ b : {b : V₂ // b ≠ v₂}, (G₂.degree b.1 : ℝ) * G₂.effectiveResistance 1 b.1 v₂) =
        G₂.moment v₂ := by
      have hsub : (∑ b : {b : V₂ // b ≠ v₂},
          (G₂.degree b.1 : ℝ) * G₂.effectiveResistance 1 b.1 v₂) =
          ∑ b ∈ Finset.univ.erase v₂, (G₂.degree b : ℝ) * G₂.effectiveResistance 1 b v₂ :=
        (Finset.sum_subtype (Finset.univ.erase v₂) (fun _ ↦ by simp)
          (fun b ↦ (G₂.degree b : ℝ) * G₂.effectiveResistance 1 b v₂)).symm
      rw [hsub, moment_eq_sum_degree,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₂),
        effectiveResistance_self_one, mul_zero, zero_add]
    rw [h1, h2]
  have hdeg2 : (G₂.degree v₂ : ℝ) + ∑ b ∈ Finset.univ.erase v₂, (G₂.degree b : ℝ) =
      2 * (G₂.edgeFinset.card : ℝ) := by
    rw [Finset.add_sum_erase Finset.univ (fun b : V₂ ↦ (G₂.degree b : ℝ)) (Finset.mem_univ v₂)]
    exact sum_degrees_eq_twice_card_edges_real G₂
  rw [hL, hR]
  linear_combination G₁.effectiveResistance 1 u v₁ * hdeg2

/-- Vertex moment at the cut vertex `.inl v₁` of `G₁.oneSum G₂ v₁ v₂`. -/
theorem moment_oneSum_cut (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    (G₁.oneSum G₂ v₁ v₂).moment (.inl v₁) = G₁.moment v₁ + G₂.moment v₂ := by
  classical
  rw [moment_oneSum_inl G₁ G₂ v₁ v₂ hG₁ hG₂ v₁, effectiveResistance_self_one, mul_zero, add_zero]

/-- Vertex moment at a right-summand vertex `oneSumInr v₁ v₂ w` in `G₁.oneSum G₂ v₁ v₂`. -/
theorem moment_oneSum_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (w : V₂) :
    (G₁.oneSum G₂ v₁ v₂).moment (oneSumInr v₁ v₂ w) =
      G₂.moment w + G₁.moment v₁ +
        2 * (G₁.edgeFinset.card : ℝ) * G₂.effectiveResistance 1 w v₂ := by
  classical
  let e := oneSumIsoComm G₁ G₂ v₁ v₂
  rw [← Iso.moment_eq e, oneSumIsoComm_apply_oneSumInr,
    moment_oneSum_inl G₂ G₁ v₂ v₁ hG₂ hG₁ w, card_edgeFinset_eq_ncard]

/-- Cleared-denominator 1-separation formula for Kemeny's constant: holds for all connected finite
simple graphs `G₁, G₂`, including pairs with zero edges. -/
theorem add_card_edgeFinset_mul_kemenyConstant_oneSum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) [instOS : Fintype (OneSumVertex V₁ V₂ v₂)]
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
        (G₁.oneSum G₂ v₁ v₂).kemenyConstant =
      (G₁.edgeFinset.card : ℝ) * (G₁.kemenyConstant + G₂.moment v₂) +
        (G₂.edgeFinset.card : ℝ) * (G₂.kemenyConstant + G₁.moment v₁) := by
  classical
  let G := G₁.oneSum G₂ v₁ v₂
  have hconn : G.Connected := (connected_oneSum_iff G₁ G₂ v₁ v₂).mpr ⟨hG₁, hG₂⟩
  have hmG : (G.edgeFinset.card : ℝ) = (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) := by
    exact_mod_cast card_edgeFinset_oneSum_general G₁ G₂ v₁ v₂
  have h4G : 4 * (G.edgeFinset.card : ℝ) * G.kemenyConstant =
      ∑ x : OneSumVertex V₁ V₂ v₂, (G.degree x : ℝ) * G.moment x :=
    four_mul_card_edgeFinset_mul_kemenyConstant G hconn
  have h4_1 : 4 * (G₁.edgeFinset.card : ℝ) * G₁.kemenyConstant =
      ∑ a : V₁, (G₁.degree a : ℝ) * G₁.moment a :=
    four_mul_card_edgeFinset_mul_kemenyConstant G₁ hG₁
  have h4_2 : 4 * (G₂.edgeFinset.card : ℝ) * G₂.kemenyConstant =
      ∑ b : V₂, (G₂.degree b : ℝ) * G₂.moment b :=
    four_mul_card_edgeFinset_mul_kemenyConstant G₂ hG₂
  have hsum_deg1 : ∑ a : V₁, (G₁.degree a : ℝ) = 2 * (G₁.edgeFinset.card : ℝ) :=
    sum_degrees_eq_twice_card_edges_real G₁
  have hsum_deg2 : ∑ b : V₂, (G₂.degree b : ℝ) = 2 * (G₂.edgeFinset.card : ℝ) :=
    sum_degrees_eq_twice_card_edges_real G₂
  rw [sum_oneSumVertex instOS] at h4G
  have hL : ∑ a : V₁, (G.degree (.inl a) : ℝ) * G.moment (.inl a) =
      4 * (G₁.edgeFinset.card : ℝ) * G₁.kemenyConstant +
        2 * (G₁.edgeFinset.card : ℝ) * G₂.moment v₂ +
        2 * (G₂.edgeFinset.card : ℝ) * G₁.moment v₁ +
        (G₂.degree v₂ : ℝ) * (G₁.moment v₁ + G₂.moment v₂) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁),
      degree_oneSum_inl_self' G₁ G₂ v₁ v₂, Nat.cast_add, add_mul,
      moment_oneSum_cut G₁ G₂ v₁ v₂ hG₁ hG₂]
    have her : ∑ a ∈ Finset.univ.erase v₁, (G.degree (.inl a) : ℝ) * G.moment (.inl a) =
        ∑ a ∈ Finset.univ.erase v₁, (G₁.degree a : ℝ) * G.moment (.inl a) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [degree_oneSum_inl_of_ne' G₁ G₂ v₁ v₂ (Finset.ne_of_mem_erase ha)]
    rw [her]
    have hadd : (G₁.degree v₁ : ℝ) * (G₁.moment v₁ + G₂.moment v₂) +
        ∑ a ∈ Finset.univ.erase v₁, (G₁.degree a : ℝ) * G.moment (.inl a) =
        ∑ a : V₁, (G₁.degree a : ℝ) * G.moment (.inl a) := by
      have hcut : G.moment (.inl v₁) = G₁.moment v₁ + G₂.moment v₂ :=
        moment_oneSum_cut G₁ G₂ v₁ v₂ hG₁ hG₂
      rw [← hcut, Finset.add_sum_erase Finset.univ
        (fun a : V₁ ↦ (G₁.degree a : ℝ) * G.moment (.inl a)) (Finset.mem_univ v₁)]
    have hfull : ∑ a : V₁, (G₁.degree a : ℝ) * G.moment (.inl a) =
        4 * (G₁.edgeFinset.card : ℝ) * G₁.kemenyConstant +
          2 * (G₁.edgeFinset.card : ℝ) * G₂.moment v₂ +
          2 * (G₂.edgeFinset.card : ℝ) * G₁.moment v₁ := by
      have hterm : ∀ a : V₁, (G₁.degree a : ℝ) * G.moment (.inl a) =
          (G₁.degree a : ℝ) * G₁.moment a + (G₁.degree a : ℝ) * G₂.moment v₂ +
            2 * (G₂.edgeFinset.card : ℝ) *
              ((G₁.degree a : ℝ) * G₁.effectiveResistance 1 a v₁) := fun a ↦ by
        rw [moment_oneSum_inl G₁ G₂ v₁ v₂ hG₁ hG₂ a]; simp_rw [card_edgeFinset_eq_ncard]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← moment_eq_sum_degree, h4_1, hsum_deg1]
    linarith [hadd, hfull]
  have hR : (G₂.degree v₂ : ℝ) * (G₁.moment v₁ + G₂.moment v₂) +
      ∑ b : {b : V₂ // b ≠ v₂}, (G.degree (.inr b) : ℝ) * G.moment (.inr b) =
      4 * (G₂.edgeFinset.card : ℝ) * G₂.kemenyConstant +
        2 * (G₂.edgeFinset.card : ℝ) * G₁.moment v₁ +
        2 * (G₁.edgeFinset.card : ℝ) * G₂.moment v₂ := by
    have hsub : ∑ b : {b : V₂ // b ≠ v₂}, (G.degree (.inr b) : ℝ) * G.moment (.inr b) =
        ∑ b ∈ Finset.univ.erase v₂, (G₂.degree b : ℝ) * G.moment (oneSumInr v₁ v₂ b) := by
      have hcon : ∀ b : {b : V₂ // b ≠ v₂},
          (G.degree (.inr b) : ℝ) * G.moment (.inr b) =
          (G₂.degree b.1 : ℝ) * G.moment (oneSumInr v₁ v₂ b.1) := fun b ↦ by
        rw [degree_oneSum_inr' G₁ G₂ v₁ v₂ b, oneSumInr_of_ne v₁ b.2]
      simp_rw [hcon]
      exact (Finset.sum_subtype (Finset.univ.erase v₂) (fun _ ↦ by simp)
        (fun b ↦ (G₂.degree b : ℝ) * G.moment (oneSumInr v₁ v₂ b))).symm
    have hv₂ : G.moment (oneSumInr v₁ v₂ v₂) = G₁.moment v₁ + G₂.moment v₂ := by
      rw [oneSumInr_self, moment_oneSum_cut G₁ G₂ v₁ v₂ hG₁ hG₂]
    rw [hsub, ← hv₂, Finset.add_sum_erase Finset.univ
      (fun b : V₂ ↦ (G₂.degree b : ℝ) * G.moment (oneSumInr v₁ v₂ b)) (Finset.mem_univ v₂)]
    have hterm : ∀ b : V₂, (G₂.degree b : ℝ) * G.moment (oneSumInr v₁ v₂ b) =
        (G₂.degree b : ℝ) * G₂.moment b + (G₂.degree b : ℝ) * G₁.moment v₁ +
          2 * (G₁.edgeFinset.card : ℝ) *
            ((G₂.degree b : ℝ) * G₂.effectiveResistance 1 b v₂) := fun b ↦ by
      rw [moment_oneSum_inr G₁ G₂ v₁ v₂ hG₁ hG₂ b]; simp_rw [card_edgeFinset_eq_ncard]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← moment_eq_sum_degree, h4_2, hsum_deg2]
  rw [hmG] at h4G
  linarith [h4G, hL, hR]

/-- **1-separation formula for Kemeny's constant**: for connected finite simple graphs `G₁` and
`G₂` with `0 < |E(G₁)| + |E(G₂)|`,
`K(G₁ ⊕ G₂) = (m₁ (K(G₁) + μ(G₂, v₂)) + m₂ (K(G₂) + μ(G₁, v₁))) / (m₁ + m₂)`. -/
theorem kemenyConstant_oneSum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    [Fintype (OneSumVertex V₁ V₂ v₂)] [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hm : 0 < G₁.edgeFinset.card + G₂.edgeFinset.card) :
    (G₁.oneSum G₂ v₁ v₂).kemenyConstant =
      ((G₁.edgeFinset.card : ℝ) * (G₁.kemenyConstant + G₂.moment v₂) +
        (G₂.edgeFinset.card : ℝ) * (G₂.kemenyConstant + G₁.moment v₁)) /
      ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) := by
    exact_mod_cast hm
  exact eq_div_of_mul_eq hm_pos.ne' (by
    rw [mul_comm]
    exact add_card_edgeFinset_mul_kemenyConstant_oneSum G₁ G₂ v₁ v₂ hG₁ hG₂)

end BinaryOneSeparation

/-! ### 3. Left-Associative Multi-1-Sum Chains -/

section OneSumChainDefs

/-- Vertex type of the left-associative 1-sum chain `G₀ ⊕ ⋯ ⊕ Gₙ`, inductively extending by
`OneSumVertex` at each left attachment point `attachL (n + 1)`. -/
abbrev OneSumChainVertex (V : ℕ → Type*) (attachL : ∀ i, V i) : ℕ → Type _
  | 0 => V 0
  | n + 1 => OneSumVertex (OneSumChainVertex V attachL n) (V (n + 1)) (attachL (n + 1))

/-- Canonical `Fintype` instance on `OneSumChainVertex V attachL n` when every summand `V i` is
finite. -/
noncomputable scoped instance instFintypeOneSumChainVertex (V : ℕ → Type*) (attachL : ∀ i, V i)
    [∀ i, Fintype (V i)] : (n : ℕ) → Fintype (OneSumChainVertex V attachL n)
  | 0 => (inferInstance : Fintype (V 0))
  | n + 1 => by
      classical
      let _ := instFintypeOneSumChainVertex V attachL n
      exact (inferInstance : Fintype (OneSumVertex (OneSumChainVertex V attachL n)
        (V (n + 1)) (attachL (n + 1))))

/-- The right attachment vertex of the `n`-th prefix chain `G₀ ⊕ ⋯ ⊕ Gₙ`, i.e., the image of
`attachR n : V n` inside `OneSumChainVertex V attachL n`. -/
noncomputable def chainRightVertex (V : ℕ → Type*) (attachL attachR : ∀ i, V i) :
    (n : ℕ) → OneSumChainVertex V attachL n
  | 0 => attachR 0
  | n + 1 => oneSumInr (chainRightVertex V attachL attachR n) (attachL (n + 1)) (attachR (n + 1))

@[scoped simp]
theorem chainRightVertex_zero (V : ℕ → Type*) (attachL attachR : ∀ i, V i) :
    chainRightVertex V attachL attachR 0 = attachR 0 := rfl

@[scoped simp]
theorem chainRightVertex_succ (V : ℕ → Type*) (attachL attachR : ∀ i, V i) (n : ℕ) :
    chainRightVertex V attachL attachR (n + 1) =
      oneSumInr (chainRightVertex V attachL attachR n) (attachL (n + 1)) (attachR (n + 1)) := rfl

/-- Left-associative 1-sum chain graph `G₀ ⊕ ⋯ ⊕ Gₙ`, identifying `attachR k ∈ V k` with
`attachL (k + 1) ∈ V (k + 1)` at each step `k + 1`. -/
noncomputable def oneSumChainGraph (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) : (n : ℕ) → SimpleGraph (OneSumChainVertex V attachL n)
  | 0 => G 0
  | n + 1 =>
      (oneSumChainGraph V G attachL attachR n).oneSum (G (n + 1))
        (chainRightVertex V attachL attachR n) (attachL (n + 1))

@[scoped simp]
theorem oneSumChainGraph_zero (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) :
    oneSumChainGraph V G attachL attachR 0 = G 0 := rfl

/-- Step-unfolding identity for `oneSumChainGraph` at `n + 1`. -/
theorem oneSumChainGraph_succ (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) (n : ℕ) :
    oneSumChainGraph V G attachL attachR (n + 1) =
      (oneSumChainGraph V G attachL attachR n).oneSum (G (n + 1))
        (chainRightVertex V attachL attachR n) (attachL (n + 1)) := rfl

/-- Canonical `Fintype` instance on the edge set of `oneSumChainGraph V G attachL attachR n`. -/
noncomputable scoped instance instFintypeEdgeSetOneSumChainGraph (V : ℕ → Type*)
    (G : ∀ i, SimpleGraph (V i)) (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] (n : ℕ) :
    Fintype (oneSumChainGraph V G attachL attachR n).edgeSet := by
  classical
  exact inferInstance

/-- Canonical vertex inclusion `V i → OneSumChainVertex V attachL n` for `i ≤ n`. -/
noncomputable def chainIncl (V : ℕ → Type*) (attachL attachR : ∀ i, V i) :
    ∀ {i n : ℕ}, i ≤ n → V i → OneSumChainVertex V attachL n
  | 0, 0, _, x => x
  | _ + 1, 0, h, _ => absurd h (by omega)
  | i, n + 1, h, x =>
      if hin : i = n + 1 then
        by subst hin; exact oneSumInr (chainRightVertex V attachL attachR n) (attachL (n + 1)) x
      else
        oneSumInl (chainIncl V attachL attachR (by omega : i ≤ n) x)

@[scoped simp]
theorem chainIncl_zero_zero (V : ℕ → Type*) (attachL attachR : ∀ i, V i)
    (h : 0 ≤ 0) (x : V 0) : chainIncl V attachL attachR h x = x := rfl

@[scoped simp]
theorem chainIncl_succ_self (V : ℕ → Type*) (attachL attachR : ∀ i, V i) (n : ℕ)
    (h : n + 1 ≤ n + 1) (x : V (n + 1)) :
    chainIncl V attachL attachR h x =
      oneSumInr (chainRightVertex V attachL attachR n) (attachL (n + 1)) x := by
  rw [chainIncl, dite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]

@[scoped simp]
theorem chainIncl_succ_of_lt (V : ℕ → Type*) (attachL attachR : ∀ i, V i) {i n : ℕ}
    (h : i ≤ n + 1) (hlt : i < n + 1) (x : V i) :
    chainIncl V attachL attachR h x =
      oneSumInl (chainIncl V attachL attachR (Nat.lt_succ_iff.mp hlt) x) := by
  rw [chainIncl]
  split_ifs with heq
  · omega
  · rfl

/-- Inclusion of `V i` into the `(n + 1)`-st prefix chain factors through `oneSumInl` for
`i ≤ n`. -/
theorem chainIncl_succ_of_le (V : ℕ → Type*) (attachL attachR : ∀ i, V i) {i n : ℕ}
    (hin : i ≤ n) (x : V i) :
    chainIncl V attachL attachR (Nat.le_succ_of_le hin) x =
      oneSumInl (chainIncl V attachL attachR hin x) :=
  chainIncl_succ_of_lt V attachL attachR _ (Nat.lt_succ_of_le hin) x

/-- Proof-irrelevance for `chainIncl` with respect to the index bound `i ≤ n`. -/
theorem chainIncl_proof_irrel (V : ℕ → Type*) (attachL attachR : ∀ i, V i) {i n : ℕ}
    (h₁ h₂ : i ≤ n) (x : V i) :
    chainIncl V attachL attachR h₁ x = chainIncl V attachL attachR h₂ x := rfl

/-- `chainIncl` maps `attachR n` in `V n` to `chainRightVertex ... n`. -/
theorem chainIncl_self_attachR (V : ℕ → Type*) (attachL attachR : ∀ i, V i) (n : ℕ) :
    chainIncl V attachL attachR (le_refl n) (attachR n) =
      chainRightVertex V attachL attachR n := by
  cases n with
  | zero => rfl
  | succ n => rw [chainIncl_succ_self, chainRightVertex_succ]

/-- Cut-vertex coincidence: in `OneSumChainVertex V attachL n`, the image of `attachR k : V k`
coincides with the image of `attachL (k + 1) : V (k + 1)` whenever `k + 1 ≤ n`. -/
theorem chainIncl_attachR_eq_chainIncl_attachL (V : ℕ → Type*) (attachL attachR : ∀ i, V i)
    {k n : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) :
    chainIncl V attachL attachR hk (attachR k) =
      chainIncl V attachL attachR hk1 (attachL (k + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hk1 with heq | hlt
    · have hk_eq : k = n := by omega
      subst hk_eq
      rw [chainIncl_succ_of_lt V attachL attachR hk (Nat.lt_succ_self k),
        chainIncl_proof_irrel V attachL attachR (Nat.lt_succ_iff.mp (Nat.lt_succ_self k))
          (le_refl k),
        chainIncl_self_attachR,
        chainIncl_proof_irrel V attachL attachR hk1 (le_refl (k + 1)),
        chainIncl_succ_self, oneSumInr_self, oneSumInl_def]
    · rw [chainIncl_succ_of_lt V attachL attachR hk (by omega),
        chainIncl_succ_of_lt V attachL attachR hk1 hlt, ih (by omega) (by omega)]

/-- In a bouquet (`attachL = attachR = attach`), every component's attachment vertex maps to the
same vertex in `OneSumChainVertex V attach n`. -/
theorem chainIncl_attach_const (V : ℕ → Type*) (attach : ∀ i, V i) {i j n : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    chainIncl V attach attach hi (attach i) = chainIncl V attach attach hj (attach j) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact chainIncl_proof_irrel V attach attach hi hj (attach 0)
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact chainIncl_proof_irrel V attach attach hi hj _
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      exact (ih (by omega) hij').trans
        (chainIncl_attachR_eq_chainIncl_attachL V attach attach (by omega : j ≤ n) hj)

/-- Injectivity of the chain vertex inclusion `chainIncl`. -/
theorem chainIncl_injective (V : ℕ → Type*) (attachL attachR : ∀ i, V i) {i n : ℕ}
    (hin : i ≤ n) : Function.Injective (chainIncl V attachL attachR hin) := by
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; intro x y h; simpa [chainIncl_zero_zero] using h
  | succ n ih =>
    rcases eq_or_lt_of_le hin with rfl | hlt
    · intro x y h; rw [chainIncl_succ_self, chainIncl_succ_self, oneSumInr_inj] at h; exact h
    · intro x y h
      rw [chainIncl_succ_of_lt V attachL attachR hin hlt,
        chainIncl_succ_of_lt V attachL attachR hin hlt, oneSumInl_inj] at h
      exact ih (Nat.lt_succ_iff.mp hlt) h

@[scoped simp]
theorem chainIncl_inj (V : ℕ → Type*) (attachL attachR : ∀ i, V i) {i n : ℕ}
    (hin : i ≤ n) {x y : V i} :
    chainIncl V attachL attachR hin x = chainIncl V attachL attachR hin y ↔ x = y :=
  (chainIncl_injective V attachL attachR hin).eq_iff

/-- Adjacency preservation along the chain vertex inclusion `chainIncl`. -/
theorem chainIncl_adj_iff (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) {i n : ℕ} (hin : i ≤ n) (x y : V i) :
    (oneSumChainGraph V G attachL attachR n).Adj
        (chainIncl V attachL attachR hin x) (chainIncl V attachL attachR hin y) ↔
      (G i).Adj x y := by
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rw [chainIncl_zero_zero, chainIncl_zero_zero, oneSumChainGraph_zero]
  | succ n ih =>
    rcases eq_or_lt_of_le hin with rfl | hlt
    · rw [chainIncl_succ_self, chainIncl_succ_self, oneSumChainGraph_succ, oneSumInr_adj_iff]
    · rw [chainIncl_succ_of_lt V attachL attachR hin hlt,
        chainIncl_succ_of_lt V attachL attachR hin hlt, oneSumChainGraph_succ,
        oneSumInl_adj_iff]
      exact ih (Nat.lt_succ_iff.mp hlt)

/-- Canonical induced graph embedding `G i ↪g oneSumChainGraph V G attachL attachR n` for
`i ≤ n`. -/
noncomputable def chainInclEmb (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) {i n : ℕ} (hin : i ≤ n) :
    G i ↪g oneSumChainGraph V G attachL attachR n :=
  ⟨⟨chainIncl V attachL attachR hin, chainIncl_injective V attachL attachR hin⟩,
    chainIncl_adj_iff V G attachL attachR hin _ _⟩

@[scoped simp]
theorem chainInclEmb_apply (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) {i n : ℕ} (hin : i ≤ n) (x : V i) :
    chainInclEmb V G attachL attachR hin x = chainIncl V attachL attachR hin x := rfl

end OneSumChainDefs

section OneSumChainProps

/-- The 1-sum chain `oneSumChainGraph V G attachL attachR n` is connected iff every summand
`G i` (`i ≤ n`) is connected. -/
theorem connected_oneSumChainGraph (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) (n : ℕ) :
    (oneSumChainGraph V G attachL attachR n).Connected ↔ ∀ i ≤ n, (G i).Connected := by
  induction n with
  | zero =>
    refine ⟨fun h i hi ↦ ?_, fun h ↦ h 0 (le_refl 0)⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact h
  | succ n ih =>
    rw [oneSumChainGraph_succ, connected_oneSum_iff, ih]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ h i (by omega), h (n + 1) (le_refl _)⟩⟩
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact h2
    · exact h1 i (by omega)

/-- Edge cardinality of the 1-sum chain:
`|E(G₀ ⊕ ⋯ ⊕ Gₙ)| = ∑ i ∈ range (n + 1), |E(Gᵢ)|`. -/
theorem card_edgeFinset_oneSumChainGraph (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] (n : ℕ) :
    (oneSumChainGraph V G attachL attachR n).edgeFinset.card =
      ∑ i ∈ Finset.range (n + 1), (G i).edgeFinset.card := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, card_edgeFinset_eq_ncard, oneSumChainGraph_zero,
      ← card_edgeFinset_eq_ncard]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, card_edgeFinset_eq_ncard, oneSumChainGraph_succ,
      edgeSet_ncard_oneSum, ← card_edgeFinset_eq_ncard, ← card_edgeFinset_eq_ncard]

/-- Same-component effective resistance in `oneSumChainGraph`: for `i ≤ n` and `x, y : V i`,
`R_eff(G₀ ⊕ ⋯ ⊕ Gₙ; incl x, incl y) = R_eff(Gᵢ; x, y)`. -/
theorem effectiveResistance_oneSumChainGraph_same (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] {n : ℕ}
    [instC : Fintype (OneSumChainVertex V attachL n)]
    (hG : ∀ k ≤ n, (G k).Connected) {i : ℕ} (hin : i ≤ n) (x y : V i) :
    (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
        (chainIncl V attachL attachR hin x) (chainIncl V attachL attachR hin y) =
      (G i).effectiveResistance 1 x y := by
  rw [Subsingleton.elim instC (instFintypeOneSumChainVertex V attachL n)]
  classical
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rw [chainIncl_zero_zero, chainIncl_zero_zero, oneSumChainGraph_zero]
  | succ n ih =>
    rcases eq_or_lt_of_le hin with rfl | hlt
    · rw [chainIncl_succ_self, chainIncl_succ_self, oneSumChainGraph_succ]
      exact effectiveResistance_oneSum_inr (oneSumChainGraph V G attachL attachR n) (G (n + 1))
        (chainRightVertex V attachL attachR n) (attachL (n + 1)) one_pos
        ((hG (n + 1) (le_refl _)).preconnected x y)
    · have hconn : (oneSumChainGraph V G attachL attachR n).Connected :=
        (connected_oneSumChainGraph V G attachL attachR n).mpr fun k hk ↦ hG k (by omega)
      rw [chainIncl_succ_of_lt V attachL attachR hin hlt,
        chainIncl_succ_of_lt V attachL attachR hin hlt, oneSumChainGraph_succ,
        oneSumInl_def, oneSumInl_def,
        effectiveResistance_oneSum_inl (oneSumChainGraph V G attachL attachR n) (G (n + 1))
          (chainRightVertex V attachL attachR n) (attachL (n + 1)) one_pos
          (hconn.preconnected _ _)]
      exact ih (fun k hk ↦ hG k (by omega)) (Nat.lt_succ_iff.mp hlt)

/-- Cross-component effective resistance in `oneSumChainGraph`: for `i < j ≤ n`, `x : V i`, and
`y : V j`, `R_eff` splits additively through every intermediate cut vertex. -/
theorem effectiveResistance_oneSumChainGraph_cross (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] {n : ℕ}
    [instC : Fintype (OneSumChainVertex V attachL n)]
    (hG : ∀ k ≤ n, (G k).Connected) {i j : ℕ} (hij : i < j) (hj : j ≤ n) (x : V i) (y : V j) :
    (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
        (chainIncl V attachL attachR (by omega : i ≤ n) x)
        (chainIncl V attachL attachR hj y) =
      (G i).effectiveResistance 1 x (attachR i) +
        (∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k)) +
        (G j).effectiveResistance 1 (attachL j) y := by
  rw [Subsingleton.elim instC (instFintypeOneSumChainVertex V attachL n)]
  classical
  induction n generalizing j y with
  | zero => omega
  | succ n ih =>
    have hconn_n : (oneSumChainGraph V G attachL attachR n).Connected :=
      (connected_oneSumChainGraph V G attachL attachR n).mpr fun k hk ↦ hG k (by omega)
    rcases eq_or_lt_of_le hj with rfl | hjn
    · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hij
      rw [chainIncl_succ_of_lt V attachL attachR _ hij, chainIncl_succ_self,
        oneSumChainGraph_succ, oneSumInl_def, effectiveResistance_oneSum_inl_inr_unit
          (oneSumChainGraph V G attachL attachR n) (G (n + 1))
          (chainRightVertex V attachL attachR n) (attachL (n + 1))
          hconn_n (hG (n + 1) (le_refl _)) _ y,
        ← chainIncl_self_attachR]
      rcases eq_or_lt_of_le hi_le with rfl | hin
      · have hIoo0 : Finset.Ioo i (i + 1) = ∅ := by
          ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
        rw [effectiveResistance_oneSumChainGraph_same V G attachL attachR
            (fun k hk ↦ hG k (by omega)) (le_refl i) x (attachR i),
          hIoo0, Finset.sum_empty, add_zero]
      · rw [ih (fun k hk ↦ hG k (by omega)) hin (le_refl n) (attachR n)]
        have hIoo : Finset.Ioo i (n + 1) = insert n (Finset.Ioo i n) := by
          ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        rw [hIoo, Finset.sum_insert (by simp)]
        ring
    · rw [chainIncl_succ_of_lt V attachL attachR _ (by omega : i < n + 1),
        chainIncl_succ_of_lt V attachL attachR hj hjn, oneSumChainGraph_succ,
        oneSumInl_def, oneSumInl_def,
        effectiveResistance_oneSum_inl (oneSumChainGraph V G attachL attachR n) (G (n + 1))
          (chainRightVertex V attachL attachR n) (attachL (n + 1)) one_pos
          (hconn_n.preconnected _ _)]
      exact ih (fun k hk ↦ hG k (by omega)) hij (Nat.lt_succ_iff.mp hjn) y

/-- Resistance between cut vertices `attachR i` and `attachL j` (`i < j ≤ n`) in
`oneSumChainGraph`. -/
theorem effectiveResistance_oneSumChainGraph_cut (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] {n : ℕ}
    [Fintype (OneSumChainVertex V attachL n)]
    (hG : ∀ k ≤ n, (G k).Connected) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
        (chainIncl V attachL attachR (by omega : i ≤ n) (attachR i))
        (chainIncl V attachL attachR hj (attachL j)) =
      ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k) := by
  rw [effectiveResistance_oneSumChainGraph_cross V G attachL attachR hG hij hj,
    effectiveResistance_self_one, effectiveResistance_self_one, zero_add, add_zero]

/-- End-to-end effective resistance across `oneSumChainGraph` from `attachL 0` to
`chainRightVertex ... n`. -/
theorem effectiveResistance_oneSumChainGraph_ends (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] {n : ℕ}
    [Fintype (OneSumChainVertex V attachL n)] (hG : ∀ k ≤ n, (G k).Connected) :
    (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
        (chainIncl V attachL attachR (Nat.zero_le n) (attachL 0))
        (chainRightVertex V attachL attachR n) =
      ∑ k ∈ Finset.range (n + 1), (G k).effectiveResistance 1 (attachL k) (attachR k) := by
  cases n with
  | zero =>
    rw [Finset.sum_range_one, ← chainIncl_self_attachR]
    exact effectiveResistance_oneSumChainGraph_same V G attachL attachR hG (le_refl 0) _ _
  | succ n =>
    rw [← chainIncl_self_attachR,
      effectiveResistance_oneSumChainGraph_cross V G attachL attachR hG (Nat.zero_lt_succ n)
        (le_refl (n + 1)) (attachL 0) (attachR (n + 1))]
    have hsplit : Finset.range (n + 2) =
        insert 0 (insert (n + 1) (Finset.Ioo 0 (n + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring

end OneSumChainProps

/-! ### 4. Multi-1-Sum Moments, Kemeny Constant, and Bouquet Corollary -/

section OneSumChainFormulas

/-- **Multi-1-sum vertex moment formula** at the left end `attachL 0` of `G₀ ⊕ ⋯ ⊕ Gₙ`. -/
theorem moment_oneSumChainGraph (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] (n : ℕ)
    [instC : Fintype (OneSumChainVertex V attachL n)] (hG : ∀ i ≤ n, (G i).Connected) :
    (oneSumChainGraph V G attachL attachR n).moment
        (chainIncl V attachL attachR (Nat.zero_le n) (attachL 0)) =
      (∑ i ∈ Finset.range (n + 1), (G i).moment (attachL i)) +
        2 * ∑ k ∈ Finset.range n,
          (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ j ∈ Finset.Icc (k + 1) n, ((G j).edgeFinset.card : ℝ) := by
  rw [Subsingleton.elim instC (instFintypeOneSumChainVertex V attachL n)]
  classical
  induction n with
  | zero =>
    rw [oneSumChainGraph_zero, chainIncl_zero_zero, Finset.sum_range_one,
      Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
  | succ n ih =>
    have hconn_n : (oneSumChainGraph V G attachL attachR n).Connected :=
      (connected_oneSumChainGraph V G attachL attachR n).mpr fun k hk ↦ hG k (by omega)
    rw [chainIncl_succ_of_lt V attachL attachR _ (Nat.zero_lt_succ n), oneSumChainGraph_succ,
      oneSumInl_def, moment_oneSum_inl (oneSumChainGraph V G attachL attachR n) (G (n + 1))
        (chainRightVertex V attachL attachR n) (attachL (n + 1))
        hconn_n (hG (n + 1) (le_refl _)),
      ih (fun k hk ↦ hG k (by omega)),
      effectiveResistance_oneSumChainGraph_ends V G attachL attachR fun k hk ↦ hG k (by omega)]
    have hmom_split : ∑ i ∈ Finset.range (n + 2), (G i).moment (attachL i) =
        (∑ i ∈ Finset.range (n + 1), (G i).moment (attachL i)) +
          (G (n + 1)).moment (attachL (n + 1)) := Finset.sum_range_succ _ (n + 1)
    have hR_split :
        ∑ k ∈ Finset.range (n + 1), (G k).effectiveResistance 1 (attachL k) (attachR k) =
          (∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k)) +
            (G n).effectiveResistance 1 (attachL n) (attachR n) := Finset.sum_range_succ _ n
    have hIcc_step : ∀ k ∈ Finset.range n,
        ∑ j ∈ Finset.Icc (k + 1) (n + 1), ((G j).edgeFinset.card : ℝ) =
        (∑ j ∈ Finset.Icc (k + 1) n, ((G j).edgeFinset.card : ℝ)) +
          ((G (n + 1)).edgeFinset.card : ℝ) := fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : Finset.Icc (k + 1) (n + 1) = insert (n + 1) (Finset.Icc (k + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]; ring
    have hsum_step : ∑ k ∈ Finset.range (n + 1),
          (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ j ∈ Finset.Icc (k + 1) (n + 1), ((G j).edgeFinset.card : ℝ) =
        (∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k) *
          ∑ j ∈ Finset.Icc (k + 1) n, ((G j).edgeFinset.card : ℝ)) +
        ((∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k)) +
          (G n).effectiveResistance 1 (attachL n) (attachR n)) *
            ((G (n + 1)).edgeFinset.card : ℝ) := by
      rw [Finset.sum_range_succ _ n, Finset.Icc_self (n + 1), Finset.sum_singleton]
      have hs : ∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ j ∈ Finset.Icc (k + 1) (n + 1), ((G j).edgeFinset.card : ℝ) =
          (∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ j ∈ Finset.Icc (k + 1) n, ((G j).edgeFinset.card : ℝ)) +
          (∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k)) *
            ((G (n + 1)).edgeFinset.card : ℝ) := by
        calc ∑ k ∈ Finset.range n, (G k).effectiveResistance 1 (attachL k) (attachR k) *
              ∑ j ∈ Finset.Icc (k + 1) (n + 1), ((G j).edgeFinset.card : ℝ)
            = ∑ k ∈ Finset.range n, ((G k).effectiveResistance 1 (attachL k) (attachR k) *
                ∑ j ∈ Finset.Icc (k + 1) n, ((G j).edgeFinset.card : ℝ) +
                (G k).effectiveResistance 1 (attachL k) (attachR k) *
                  ((G (n + 1)).edgeFinset.card : ℝ)) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hIcc_step k hk, mul_add]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
      rw [hs]; ring
    rw [hmom_split, hR_split, hsum_step]
    simp_rw [card_edgeFinset_eq_ncard]
    ring

/-- Ambient-resistance form of `moment_oneSumChainGraph` expressing each summand resistance
inside the full chain `oneSumChainGraph V G attachL attachR n`. -/
theorem moment_oneSumChainGraph_ambient (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] (n : ℕ)
    [Fintype (OneSumChainVertex V attachL n)] (hG : ∀ i ≤ n, (G i).Connected) :
    (oneSumChainGraph V G attachL attachR n).moment
        (chainIncl V attachL attachR (Nat.zero_le n) (attachL 0)) =
      (∑ i ∈ Finset.range (n + 1), (G i).moment (attachL i)) +
        2 * ∑ k ∈ Finset.range n,
          if hk : k < n then
            (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
              (chainIncl V attachL attachR hk.le (attachL k))
              (chainIncl V attachL attachR hk.le (attachR k)) *
              ∑ j ∈ Finset.Icc (k + 1) n, ((G j).edgeFinset.card : ℝ)
          else 0 := by
  rw [moment_oneSumChainGraph V G attachL attachR n hG]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < n := Finset.mem_range.mp hk
  split_ifs
  rw [effectiveResistance_oneSumChainGraph_same V G attachL attachR hG hk'.le]

/-- Dual right-end vertex moment formula at `chainRightVertex V attachL attachR n` of
`G₀ ⊕ ⋯ ⊕ Gₙ`. -/
theorem moment_oneSumChainGraph_right (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] (n : ℕ)
    [instC : Fintype (OneSumChainVertex V attachL n)] (hG : ∀ i ≤ n, (G i).Connected) :
    (oneSumChainGraph V G attachL attachR n).moment (chainRightVertex V attachL attachR n) =
      (∑ j ∈ Finset.range (n + 1), (G j).moment (attachR j)) +
        2 * ∑ k ∈ Finset.Icc 1 n,
          (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ i ∈ Finset.range k, ((G i).edgeFinset.card : ℝ) := by
  rw [Subsingleton.elim instC (instFintypeOneSumChainVertex V attachL n)]
  classical
  induction n with
  | zero =>
    rw [oneSumChainGraph_zero, chainRightVertex_zero, Finset.sum_range_one]
    have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h0, Finset.sum_empty, mul_zero, add_zero]
  | succ n ih =>
    have hconn_n : (oneSumChainGraph V G attachL attachR n).Connected :=
      (connected_oneSumChainGraph V G attachL attachR n).mpr fun k hk ↦ hG k (by omega)
    rw [chainRightVertex_succ, oneSumChainGraph_succ,
      moment_oneSum_inr (oneSumChainGraph V G attachL attachR n) (G (n + 1))
        (chainRightVertex V attachL attachR n) (attachL (n + 1))
        hconn_n (hG (n + 1) (le_refl _)),
      ih (fun k hk ↦ hG k (by omega)),
      card_edgeFinset_oneSumChainGraph V G attachL attachR n, Nat.cast_sum,
      effectiveResistance_symm_one (G (n + 1)) (attachR (n + 1)) (attachL (n + 1)),
      Finset.sum_range_succ (fun j ↦ (G j).moment (attachR j)) (n + 1)]
    have hIcc_step : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_step, Finset.sum_insert (by simp)]
    simp_rw [card_edgeFinset_eq_ncard]
    ring

/-- Cleared-denominator multi-1-sum formula for Kemeny's constant of `G₀ ⊕ ⋯ ⊕ Gₙ`, stated with
explicit component-wise effective resistances. -/
theorem sum_card_edgeFinset_mul_kemenyConstant_oneSumChainGraph (V : ℕ → Type*)
    (G : ∀ i, SimpleGraph (V i)) (attachL attachR : ∀ i, V i)
    [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] (n : ℕ)
    [instC : Fintype (OneSumChainVertex V attachL n)] (hG : ∀ i ≤ n, (G i).Connected) :
    (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) *
        (oneSumChainGraph V G attachL attachR n).kemenyConstant =
      (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) *
        ((G i).kemenyConstant +
          ∑ j ∈ (Finset.range (n + 1)).erase i,
            (G j).moment (if i < j then attachL j else attachR j))) +
        2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 2) (n + 1),
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k) := by
  rw [Subsingleton.elim instC (instFintypeOneSumChainVertex V attachL n)]
  classical
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      oneSumChainGraph_zero, Finset.erase_singleton, Finset.sum_empty, add_zero,
      Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ n ih =>
    have hm_split : (∑ i ∈ Finset.range (n + 2), ((G i).edgeFinset.card : ℝ)) =
        (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) +
          ((G (n + 1)).edgeFinset.card : ℝ) := Finset.sum_range_succ _ (n + 1)
    have hstep_mul : (∑ i ∈ Finset.range (n + 2), ((G i).edgeFinset.card : ℝ)) *
          (oneSumChainGraph V G attachL attachR (n + 1)).kemenyConstant =
        (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) *
          ((oneSumChainGraph V G attachL attachR n).kemenyConstant +
            (G (n + 1)).moment (attachL (n + 1))) +
          ((G (n + 1)).edgeFinset.card : ℝ) *
            ((G (n + 1)).kemenyConstant +
              (oneSumChainGraph V G attachL attachR n).moment
                (chainRightVertex V attachL attachR n)) := by
      have hconn_n : (oneSumChainGraph V G attachL attachR n).Connected :=
        (connected_oneSumChainGraph V G attachL attachR n).mpr fun k hk ↦ hG k (by omega)
      have hbin := add_card_edgeFinset_mul_kemenyConstant_oneSum
        (oneSumChainGraph V G attachL attachR n) (G (n + 1))
        (chainRightVertex V attachL attachR n) (attachL (n + 1))
        hconn_n (hG (n + 1) (le_refl _))
      rw [card_edgeFinset_oneSumChainGraph V G attachL attachR n, Nat.cast_sum] at hbin
      rw [hm_split, oneSumChainGraph_succ]; exact hbin
    rw [hstep_mul, mul_add, ih (fun k hk ↦ hG k (by omega)),
      moment_oneSumChainGraph_right V G attachL attachR n fun k hk ↦ hG k (by omega)]
    have hq_prev : ∀ i ∈ Finset.range (n + 1),
        (G i).edgeFinset.card * ((G i).kemenyConstant +
          ∑ j ∈ (Finset.range (n + 2)).erase i,
            (G j).moment (if i < j then attachL j else attachR j)) =
        (G i).edgeFinset.card * ((G i).kemenyConstant +
          ∑ j ∈ (Finset.range (n + 1)).erase i,
            (G j).moment (if i < j then attachL j else attachR j)) +
        (G i).edgeFinset.card * (G (n + 1)).moment (attachL (n + 1)) := fun i hi ↦ by
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
      have hmem : n + 1 ∈ (Finset.range (n + 2)).erase i :=
        Finset.mem_erase.mpr ⟨hi_lt.ne', Finset.mem_range.mpr (by omega)⟩
      have her : ((Finset.range (n + 2)).erase i).erase (n + 1) =
          (Finset.range (n + 1)).erase i := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [← Finset.add_sum_erase _ _ hmem, her, ite_eq_left_iff.mpr (fun h ↦ absurd hi_lt h)]
      ring
    have hq_last : ((G (n + 1)).edgeFinset.card : ℝ) * ((G (n + 1)).kemenyConstant +
          ∑ j ∈ (Finset.range (n + 2)).erase (n + 1),
            (G j).moment (if n + 1 < j then attachL j else attachR j)) =
        ((G (n + 1)).edgeFinset.card : ℝ) * ((G (n + 1)).kemenyConstant +
          ∑ j ∈ Finset.range (n + 1), (G j).moment (attachR j)) := by
      have her : (Finset.range (n + 2)).erase (n + 1) = Finset.range (n + 1) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [her]; congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n + 1 := Finset.mem_range.mp hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hfirst_rhs : ∑ i ∈ Finset.range (n + 2), ((G i).edgeFinset.card : ℝ) *
          ((G i).kemenyConstant +
            ∑ j ∈ (Finset.range (n + 2)).erase i,
              (G j).moment (if i < j then attachL j else attachR j)) =
        (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) *
          ((G i).kemenyConstant +
            ∑ j ∈ (Finset.range (n + 1)).erase i,
              (G j).moment (if i < j then attachL j else attachR j))) +
        (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) *
          (G (n + 1)).moment (attachL (n + 1)) +
        ((G (n + 1)).edgeFinset.card : ℝ) * ((G (n + 1)).kemenyConstant +
          ∑ j ∈ Finset.range (n + 1), (G j).moment (attachR j)) := by
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_congr rfl hq_prev,
        Finset.sum_add_distrib, Finset.sum_mul, hq_last]
    have hsec_rhs : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.Ico (i + 2) (n + 2),
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k) =
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 2) (n + 1),
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k)) +
        ∑ i ∈ Finset.range n, ((G i).edgeFinset.card : ℝ) *
          ((G (n + 1)).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i (n + 1), (G k).effectiveResistance 1 (attachL k) (attachR k) := by
      rw [Finset.sum_range_succ _ (n + 1), Finset.Ico_eq_empty (by omega), Finset.sum_empty,
        add_zero, Finset.sum_range_succ _ n, Finset.Ico_eq_empty (by omega), Finset.sum_empty,
        add_zero]
      conv_rhs =>
        rw [Finset.sum_range_succ _ n, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      have hterm : ∀ i ∈ Finset.range n,
          ∑ j ∈ Finset.Ico (i + 2) (n + 2),
            ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
              ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k) =
          (∑ j ∈ Finset.Ico (i + 2) (n + 1),
            ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
              ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k)) +
          ((G i).edgeFinset.card : ℝ) * ((G (n + 1)).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i (n + 1),
              (G k).effectiveResistance 1 (attachL k) (attachR k) := fun i hi ↦ by
        have hi_lt : i < n := Finset.mem_range.mp hi
        exact Finset.sum_Ico_succ_top (by omega : i + 2 ≤ n + 1) _
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hswap : ((G (n + 1)).edgeFinset.card : ℝ) *
          (2 * ∑ k ∈ Finset.Icc 1 n, (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ i ∈ Finset.range k, ((G i).edgeFinset.card : ℝ)) =
        2 * ∑ i ∈ Finset.range n, ((G i).edgeFinset.card : ℝ) *
          ((G (n + 1)).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i (n + 1), (G k).effectiveResistance 1 (attachL k) (attachR k) := by
      have h1 : ∑ k ∈ Finset.Icc 1 n, (G k).effectiveResistance 1 (attachL k) (attachR k) *
            ∑ i ∈ Finset.range k, ((G i).edgeFinset.card : ℝ) =
          ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range n,
            if i < k then ((G i).edgeFinset.card : ℝ) *
              (G k).effectiveResistance 1 (attachL k) (attachR k) else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.range n).filter (· < k) = Finset.range k := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h2 : ∑ i ∈ Finset.range n, ((G i).edgeFinset.card : ℝ) *
            ((G (n + 1)).edgeFinset.card : ℝ) *
              ∑ k ∈ Finset.Ioo i (n + 1),
                (G k).effectiveResistance 1 (attachL k) (attachR k) =
          ((G (n + 1)).edgeFinset.card : ℝ) *
            ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 n,
              if i < k then ((G i).edgeFinset.card : ℝ) *
                (G k).effectiveResistance 1 (attachL k) (attachR k) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 n).filter (i < ·) = Finset.Ioo i (n + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega
        rw [hfilt]; simp_rw [← Finset.mul_sum]; ring
      rw [h1, Finset.sum_comm, ← mul_left_comm, ← h2]
    rw [hfirst_rhs, hsec_rhs]
    linear_combination hswap

/-- **Multi-1-separation formula for Kemeny's constant** on the chain `G₀ ⊕ ⋯ ⊕ Gₙ`, with
ambient effective resistances `r_G(v_{i, i+1}, v_{j-1, j})` across separated cut vertices. -/
theorem kemenyConstant_oneSumChainGraph (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attachL attachR : ∀ i, V i) [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] {n : ℕ}
    [Fintype (OneSumChainVertex V attachL n)] (hG : ∀ i ≤ n, (G i).Connected)
    (hm : 0 < ∑ i ∈ Finset.range (n + 1), (G i).edgeFinset.card) :
    (oneSumChainGraph V G attachL attachR n).kemenyConstant =
      ((∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) *
          ((G i).kemenyConstant +
            ∑ j ∈ (Finset.range (n + 1)).erase i,
              (G j).moment (if i < j then attachL j else attachR j))) +
        2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if hij : i + 2 ≤ j ∧ j ≤ n then
            ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
              (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
                (chainIncl V attachL attachR (by omega : i ≤ n) (attachR i))
                (chainIncl V attachL attachR hij.2 (attachL j))
          else 0) /
      (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < ∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) := by
    exact_mod_cast hm
  have hres : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 2) (n + 1),
        ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
          ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if hij : i + 2 ≤ j ∧ j ≤ n then
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
              (chainIncl V attachL attachR (by omega : i ≤ n) (attachR i))
              (chainIncl V attachL attachR hij.2 (attachL j))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : Finset.Ico (i + 2) (n + 1) ⊆ Finset.range (n + 1) := fun j hj ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    have hzero : ∑ j ∈ Finset.range (n + 1) \ Finset.Ico (i + 2) (n + 1),
        (if hij : i + 2 ≤ j ∧ j ≤ n then
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
              (chainIncl V attachL attachR (by omega : i ≤ n) (attachR i))
              (chainIncl V attachL attachR hij.2 (attachL j))
        else 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hj
      split_ifs with hc
      · omega
      · rfl
    have hmain : ∑ j ∈ Finset.Ico (i + 2) (n + 1),
          (if hij : i + 2 ≤ j ∧ j ≤ n then
            ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
              (oneSumChainGraph V G attachL attachR n).effectiveResistance 1
                (chainIncl V attachL attachR (by omega : i ≤ n) (attachR i))
                (chainIncl V attachL attachR hij.2 (attachL j))
          else 0) =
        ∑ j ∈ Finset.Ico (i + 2) (n + 1),
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : i + 2 ≤ j ∧ j ≤ n := by
        have := Finset.mem_Ico.mp hj; exact ⟨this.1, by omega⟩
      exact dite_eq_left_of_eq_true (eq_true hj') ▸ by
        rw [effectiveResistance_oneSumChainGraph_cut V G attachL attachR hG
          (by omega : i < j) hj'.2]
    symm
    rw [← Finset.sum_sdiff hsub, hzero, zero_add]
    exact hmain
  refine eq_div_of_mul_eq hm_pos.ne' ?_
  rw [mul_comm, sum_card_edgeFinset_mul_kemenyConstant_oneSumChainGraph V G attachL attachR n hG,
    hres]

/-- Component-resistance form of `kemenyConstant_oneSumChainGraph`, expanding each ambient
cut-vertex resistance `r_G(v_{i, i+1}, v_{j-1, j})` as
`∑ k ∈ Ioo i j, r_{G_k}(attachL k, attachR k)`. -/
theorem kemenyConstant_oneSumChainGraph_eq_sum_resistance (V : ℕ → Type*)
    (G : ∀ i, SimpleGraph (V i)) (attachL attachR : ∀ i, V i)
    [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] {n : ℕ}
    [Fintype (OneSumChainVertex V attachL n)] (hG : ∀ i ≤ n, (G i).Connected)
    (hm : 0 < ∑ i ∈ Finset.range (n + 1), (G i).edgeFinset.card) :
    (oneSumChainGraph V G attachL attachR n).kemenyConstant =
      ((∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) *
          ((G i).kemenyConstant +
            ∑ j ∈ (Finset.range (n + 1)).erase i,
              (G j).moment (if i < j then attachL j else attachR j))) +
        2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 2) (n + 1),
          ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
            ∑ k ∈ Finset.Ioo i j, (G k).effectiveResistance 1 (attachL k) (attachR k)) /
      (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < ∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) := by
    exact_mod_cast hm
  refine eq_div_of_mul_eq hm_pos.ne' ?_
  rw [mul_comm]
  exact sum_card_edgeFinset_mul_kemenyConstant_oneSumChainGraph V G attachL attachR n hG

/-- **Bouquet 1-separation formula for Kemeny's constant**: when all summands `G₀, …, Gₙ` are
1-summed at a single shared cut vertex (`attachL = attachR = attach`), all cross-resistance terms
vanish and `K(G₀ ⊕ᵥ ⋯ ⊕ᵥ Gₙ) = (∑ i, mᵢ (K(Gᵢ) + ∑_{j ≠ i} μ(Gⱼ, v))) / ∑ i, mᵢ`. -/
theorem kemenyConstant_oneSumBouquet (V : ℕ → Type*) (G : ∀ i, SimpleGraph (V i))
    (attach : ∀ i, V i) [∀ i, Fintype (V i)] [∀ i, Fintype (G i).edgeSet] {n : ℕ}
    [Fintype (OneSumChainVertex V attach n)] (hG : ∀ i ≤ n, (G i).Connected)
    (hm : 0 < ∑ i ∈ Finset.range (n + 1), (G i).edgeFinset.card) :
    (oneSumChainGraph V G attach attach n).kemenyConstant =
      (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ) *
        ((G i).kemenyConstant +
          ∑ j ∈ (Finset.range (n + 1)).erase i, (G j).moment (attach j))) /
      (∑ i ∈ Finset.range (n + 1), ((G i).edgeFinset.card : ℝ)) := by
  rw [kemenyConstant_oneSumChainGraph V G attach attach hG hm]
  have hzero : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (if hij : i + 2 ≤ j ∧ j ≤ n then
        ((G i).edgeFinset.card : ℝ) * ((G j).edgeFinset.card : ℝ) *
          (oneSumChainGraph V G attach attach n).effectiveResistance 1
            (chainIncl V attach attach (by omega : i ≤ n) (attach i))
            (chainIncl V attach attach hij.2 (attach j))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [chainIncl_attach_const V attach (by omega : i ≤ n) hij.2,
        effectiveResistance_self_one, mul_zero]
    · rfl
  rw [hzero, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl

end OneSumChainFormulas

/-! ### 5. Concrete Nontrivial Verification Witnesses -/

section Witnesses

private def pathGraphFourIsoThreeOne :
    pathGraph 4 ≃g (pathGraph 3).oneSum (pathGraph 2) 2 0 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr ⟨1, by decide⟩
  invFun
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2
    | .inr ⟨0, h⟩ => absurd rfl h | .inr ⟨1, _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl i => by fin_cases i <;> rfl
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h | .inr ⟨⟨1, _⟩, _⟩ => rfl
    | .inr ⟨⟨_ + 2, hj⟩, _⟩ => absurd hj (by omega)
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp [pathGraph_adj, oneSum_adj_inl_inl, oneSum_adj_inl_inr, oneSum_adj_inr_inl]

/-- Concrete binary 1-sum witness on `pathGraph 4 ≃g (pathGraph 3).oneSum (pathGraph 2) 2 0`:
verifies `kemenyConstant_oneSum` (`19 / 6`) and `moment_oneSum_inl` (`9`). -/
theorem pathGraph_four_oneSum_witness :
    let P₃ := pathGraph 3; let P₂ := pathGraph 2
    Nonempty (pathGraph 4 ≃g P₃.oneSum P₂ 2 0) ∧
      (P₃.oneSum P₂ 2 0).kemenyConstant = 19 / 6 ∧
      (P₃.oneSum P₂ 2 0).kemenyConstant = (pathGraph 4).kemenyConstant ∧
      (P₃.oneSum P₂ 2 0).moment (.inl 0) = 9 ∧
      (P₃.oneSum P₂ 2 0).moment (.inl 0) = (pathGraph 4).moment 0 := by
  intro P₃ P₂
  have hc3 : P₃.Connected := connected_pathGraph.mpr (by decide)
  have hc2 : P₂.Connected := connected_pathGraph.mpr (by decide)
  have he3 : P₃.edgeFinset.card = 2 := by decide
  have he2 : P₂.edgeFinset.card = 1 := by decide
  have hK3 : P₃.kemenyConstant = 3 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 3)]; norm_num
  have hK2 : P₂.kemenyConstant = 1 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
  have hm3 : P₃.moment 2 = 4 := by rw [moment_pathGraph (2 : Fin 3)]; norm_num
  have hm30 : P₃.moment 0 = 4 := by rw [moment_pathGraph (0 : Fin 3)]; norm_num
  have hm2 : P₂.moment 0 = 1 := by rw [moment_pathGraph (0 : Fin 2)]; norm_num
  have hR3 : P₃.effectiveResistance 1 0 2 = 2 := by rw [effectiveResistance_pathGraph]; norm_num
  have hK_sum := kemenyConstant_oneSum P₃ P₂ 2 0 hc3 hc2 (by rw [he3, he2]; decide)
  rw [he3, he2, hK3, hK2, hm3, hm2] at hK_sum
  have hK_val : (P₃.oneSum P₂ 2 0).kemenyConstant = 19 / 6 := by rw [hK_sum]; norm_num
  have hm_sum := moment_oneSum_inl P₃ P₂ 2 0 hc3 hc2 0
  rw [hm30, hm2, he2, hR3] at hm_sum
  have hm_val : (P₃.oneSum P₂ 2 0).moment (.inl 0) = 9 := by rw [hm_sum]; norm_num
  have hK4 : (pathGraph 4).kemenyConstant = 19 / 6 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 4)]; norm_num
  have hm4 : (pathGraph 4).moment 0 = 9 := by rw [moment_pathGraph (0 : Fin 4)]; norm_num
  exact ⟨⟨pathGraphFourIsoThreeOne⟩, hK_val, hK_val.trans hK4.symm, hm_val, hm_val.trans hm4.symm⟩

private noncomputable def pathGraphFourIsoChain :
    pathGraph 4 ≃g
      oneSumChainGraph (fun _ : ℕ ↦ Fin 2) (fun _ ↦ pathGraph 2)
        (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)) 2 where
  toFun
    | 0 => .inl (.inl 0) | 1 => .inl (.inl 1)
    | 2 => .inl (.inr ⟨1, by decide⟩) | 3 => .inr ⟨1, by decide⟩
  invFun
    | .inl (.inl 0) => 0 | .inl (.inl 1) => 1
    | .inl (.inr ⟨0, h⟩) => absurd rfl h | .inl (.inr ⟨1, _⟩) => 2
    | .inr ⟨0, h⟩ => absurd rfl h | .inr ⟨1, _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl (.inl a) => by fin_cases a <;> rfl
    | .inl (.inr ⟨b, hb⟩) => by fin_cases b <;> [exact absurd rfl hb; rfl]
    | .inr ⟨c, hc⟩ => by fin_cases c <;> [exact absurd rfl hc; rfl]
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp [pathGraph_adj, oneSumChainGraph_succ, oneSumChainGraph_zero,
        chainRightVertex_succ, chainRightVertex_zero, oneSumInr_of_ne]

private noncomputable def starGraphFourIsoBouquet :
    starGraph (0 : Fin 4) ≃g
      oneSumChainGraph (fun _ : ℕ ↦ Fin 2) (fun _ ↦ pathGraph 2)
        (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (0 : Fin 2)) 2 where
  toFun
    | 0 => .inl (.inl 0) | 1 => .inl (.inl 1)
    | 2 => .inl (.inr ⟨1, by decide⟩) | 3 => .inr ⟨1, by decide⟩
  invFun
    | .inl (.inl 0) => 0 | .inl (.inl 1) => 1
    | .inl (.inr ⟨0, h⟩) => absurd rfl h | .inl (.inr ⟨1, _⟩) => 2
    | .inr ⟨0, h⟩ => absurd rfl h | .inr ⟨1, _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl (.inl a) => by fin_cases a <;> rfl
    | .inl (.inr ⟨b, hb⟩) => by fin_cases b <;> [exact absurd rfl hb; rfl]
    | .inr ⟨c, hc⟩ => by fin_cases c <;> [exact absurd rfl hc; rfl]
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;>
      simp [starGraph_adj, pathGraph_adj, oneSumChainGraph_succ, oneSumChainGraph_zero,
        chainRightVertex_succ, chainRightVertex_zero, oneSumInr_self]

/-- Concrete multi-1-sum chain witness comparing `pathGraph 4` against the three-edge chain of
`pathGraph 2` summands (`attachL = 0, attachR = 1`): verifies `moment_oneSumChainGraph` (`9`),
`kemenyConstant_oneSumChainGraph` (`19 / 6`), and the graph isomorphism `pathGraph 4 ≃g chain`. -/
theorem pathGraph_four_chain_witness :
    let V : ℕ → Type := fun _ ↦ Fin 2
    let G : ∀ i, SimpleGraph (V i) := fun _ ↦ pathGraph 2
    let aL : ∀ i, V i := fun _ ↦ 0
    let aR : ∀ i, V i := fun _ ↦ 1
    let C := oneSumChainGraph V G aL aR 2
    Nonempty (pathGraph 4 ≃g C) ∧
      C.moment (chainIncl V aL aR (Nat.zero_le 2) 0) = 9 ∧
      C.kemenyConstant = 19 / 6 ∧
      C.kemenyConstant = (pathGraph 4).kemenyConstant := by
  intro V G aL aR C
  have hconn : ∀ i ≤ 2, (G i).Connected := fun _ _ ↦ connected_pathGraph.mpr (by decide)
  have hedge : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hm0 : (pathGraph 2).moment 0 = 1 := by rw [moment_pathGraph (0 : Fin 2)]; norm_num
  have hm1 : (pathGraph 2).moment 1 = 1 := by rw [moment_pathGraph (1 : Fin 2)]; norm_num
  have hK : (pathGraph 2).kemenyConstant = 1 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
  have hR : (pathGraph 2).effectiveResistance 1 0 1 = 1 := by
    rw [effectiveResistance_pathGraph]; norm_num
  have hmom_val : C.moment (chainIncl V aL aR (Nat.zero_le 2) 0) = 9 := by
    dsimp only [C]
    rw [moment_oneSumChainGraph V G aL aR 2 hconn]
    dsimp only [V, G, aL, aR]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one,
      show Finset.Icc 1 2 = insert 2 {1} by decide, show Finset.Icc 2 2 = {2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton, hm0, hR, hedge]
    norm_num
  have hK_val : C.kemenyConstant = 19 / 6 := by
    dsimp only [C]
    rw [kemenyConstant_oneSumChainGraph_eq_sum_resistance V G aL aR hconn (by simp [G, hedge])]
    dsimp only [V, G, aL, aR]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (Finset.range 3).erase 0 = insert 2 {1} by decide,
      show (Finset.range 3).erase 1 = insert 2 {0} by decide,
      show (Finset.range 3).erase 2 = insert 1 {0} by decide,
      show Finset.Ico 2 3 = {2} by decide, show Finset.Ico 3 3 = ∅ by decide,
      show Finset.Ico 4 3 = ∅ by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty,
      show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton]
    simp only [↓reduceIte, show (0 : ℕ) < 1 by decide, show (0 : ℕ) < 2 by decide,
      show ¬ (1 : ℕ) < 0 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ (2 : ℕ) < 0 by decide, show ¬ (2 : ℕ) < 1 by decide,
      hm0, hm1, hK, hR, hedge]
    norm_num
  have hK4 : (pathGraph 4).kemenyConstant = 19 / 6 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 4)]; norm_num
  exact ⟨⟨pathGraphFourIsoChain⟩, hmom_val, hK_val, hK_val.trans hK4.symm⟩

/-- Concrete bouquet witness on `starGraph (0 : Fin 4)` built as a 3-petal bouquet of `pathGraph 2`
summands (`attach = 0`): verifies `kemenyConstant_oneSumBouquet` (`5 / 2`) and strict separation
`K(S₄) = 5 / 2 < 19 / 6 = K(P₄)`. -/
theorem starGraph_four_bouquet_witness :
    let V : ℕ → Type := fun _ ↦ Fin 2
    let G : ∀ i, SimpleGraph (V i) := fun _ ↦ pathGraph 2
    let a : ∀ i, V i := fun _ ↦ 0
    let B := oneSumChainGraph V G a a 2
    Nonempty (starGraph (0 : Fin 4) ≃g B) ∧
      B.kemenyConstant = 5 / 2 ∧
      B.kemenyConstant = (starGraph (0 : Fin 4)).kemenyConstant ∧
      B.kemenyConstant < (pathGraph 4).kemenyConstant := by
  intro V G a B
  have hconn : ∀ i ≤ 2, (G i).Connected := fun _ _ ↦ connected_pathGraph.mpr (by decide)
  have hedge : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hm0 : (pathGraph 2).moment 0 = 1 := by rw [moment_pathGraph (0 : Fin 2)]; norm_num
  have hK : (pathGraph 2).kemenyConstant = 1 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
  have hB_val : B.kemenyConstant = 5 / 2 := by
    dsimp only [B]
    rw [kemenyConstant_oneSumBouquet V G a hconn (by simp [G, hedge])]
    dsimp only [V, G, a]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (Finset.range 3).erase 0 = insert 2 {1} by decide,
      show (Finset.range 3).erase 1 = insert 2 {0} by decide,
      show (Finset.range 3).erase 2 = insert 1 {0} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
      hm0, hK, hedge]
    norm_num
  have hS4 : (starGraph (0 : Fin 4)).kemenyConstant = 5 / 2 := by
    rw [kemenyConstant_starGraph (0 : Fin 4) (by decide : 2 ≤ Fintype.card (Fin 4))]; norm_num
  have hP4 : (pathGraph 4).kemenyConstant = 19 / 6 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 4)]; norm_num
  exact ⟨⟨starGraphFourIsoBouquet⟩, hB_val, hB_val.trans hS4.symm, by rw [hB_val, hP4]; norm_num⟩

/-- Non-tree 1-separation witness on the 4-vertex lollipop graph `K₃ ⊕ P₂`:
`K(K₃ ⊕ P₂) = 61 / 24` and cut-vertex moment `μ(K₃ ⊕ P₂, v) = 11 / 3`. -/
theorem lollipop_oneSum_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤; let P₂ := pathGraph 2
    ¬ (K₃.oneSum P₂ 0 0).IsTree ∧
      (K₃.oneSum P₂ 0 0).kemenyConstant = 61 / 24 ∧
      (K₃.oneSum P₂ 0 0).moment (.inl 0) = 11 / 3 := by
  intro K₃ P₂
  have hnot_tree : ¬ (K₃.oneSum P₂ 0 0).IsTree := by
    rw [isTree_oneSum_iff]; rintro ⟨hT3, _⟩
    have hcard := hT3.card_edgeFinset
    have he3 : K₃.edgeFinset.card = 3 := by decide
    rw [he3, Fintype.card_fin] at hcard; omega
  have hK3 : K₃.kemenyConstant = 4 / 3 := kemenyConstant_top_fin_three_witness.1
  have hm3 : K₃.moment 0 = 8 / 3 := kemenyConstant_top_fin_three_witness.2.1
  have hK2 : P₂.kemenyConstant = 1 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
  have hm2 : P₂.moment 0 = 1 := by rw [moment_pathGraph (0 : Fin 2)]; norm_num
  have he3 : K₃.edgeFinset.card = 3 := by decide
  have he2 : P₂.edgeFinset.card = 1 := by decide
  have hK_sum := kemenyConstant_oneSum K₃ P₂ 0 0 connected_top
    (connected_pathGraph.mpr (by decide)) (by rw [he3, he2]; decide)
  rw [he3, he2, hK3, hK2, hm3, hm2] at hK_sum
  have hm_sum := moment_oneSum_cut K₃ P₂ 0 0 connected_top (connected_pathGraph.mpr (by decide))
  rw [hm3, hm2] at hm_sum
  exact ⟨hnot_tree, by rw [hK_sum]; norm_num, by rw [hm_sum]; norm_num⟩

/-- Boundary-case witness where the left summand is the one-vertex graph `K₁` (`m₁ = 0`):
`K(K₁ ⊕ P₃) = K(P₃) = 3 / 2`. -/
theorem subsingleton_oneSum_witness :
    let K₁ : SimpleGraph (Fin 1) := ⊥; let P₃ := pathGraph 3
    K₁.edgeFinset.card = 0 ∧ (K₁.oneSum P₃ 0 0).kemenyConstant = 3 / 2 := by
  intro K₁ P₃
  have hconn1 : K₁.Connected :=
    { preconnected := fun x y ↦ by rw [Subsingleton.elim x y], nonempty := ⟨0⟩ }
  have hconn3 : P₃.Connected := connected_pathGraph.mpr (by decide)
  have he1 : K₁.edgeFinset.card = 0 := by simp [K₁]
  have he3 : P₃.edgeFinset.card = 2 := by decide
  have hK3 : P₃.kemenyConstant = 3 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 3)]; norm_num
  have hm1 : K₁.moment 0 = 0 := moment_bot 0
  have hK_sum := kemenyConstant_oneSum K₁ P₃ 0 0 hconn1 hconn3 (by rw [he1, he3]; decide)
  rw [he1, he3, hK3, hm1] at hK_sum
  exact ⟨he1, by rw [hK_sum]; norm_num⟩

end Witnesses

end Papers.arxiv_2108_01061

end
