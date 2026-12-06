module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Schweitzer and Constantin Seebach,
   "Resolution with Symmetry Rule Applied to Linear Equations", lipics-stacs-2021-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2021.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2021_58.GraphIso
public import Papers.lipics_stacs_2021_58.LinearEquations
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Linear-Sized SRC-II Refutations for Asymmetric Multipede Graphs (Section 5)

This module formalizes Section 5 (Theorem 26) of Pascal Schweitzer and Constantin Seebach,
*Resolution with Symmetry Rule Applied to Linear Equations*
(STACS 2021, `doi:10.4230/LIPIcs.STACS.2021.58`), proving that for any finite bipartite graph
`G = (V, W, adj)` whose multipede `MP(G)` is asymmetric and any `ω ∈ W`, the graph-isomorphism
CNF formula `F(MP(G)_{a_ω}, MP(G)_{b_ω})` admits a linear-sized SRC-II refutation
(explicitly, of length at most `8 * |F(MP(G)_{a_ω}, MP(G)_{b_ω})|`).

We also include unconditional non-degenerate joint non-vacuity witnesses for Theorem 26 and
Theorem 1 / Corollary 25.

## Main results

* `Papers.lipics_stacs_2021_58.theorem_26`: linear-sized SRC-II refutation of
  `F(MP(G)_{a_ω}, MP(G)_{b_ω})` for asymmetric multipedes (Theorem 26).
* `Papers.lipics_stacs_2021_58.theorem_26_path_witness`: unconditional non-degenerate witness
  instantiating Theorem 26 on a connected 2+2 bipartite path graph.
* `Papers.lipics_stacs_2021_58.theorem_1_f3_witness`: unconditional non-degenerate witness
  instantiating Theorem 1 and Corollary 25 on an inconsistent linear system over `𝔽₃`.
-/

public section

namespace Papers.lipics_stacs_2021_58

open Cslib.Logic.PL Matrix

/-! ### List, parity, and resolution helpers -/

private theorem sublist_filter_of_imp {α : Type*} (p q : α → Bool)
    (hpq : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).Sublist (l.filter q)
  | [] => .slnil
  | a :: l => by
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · exact sublist_filter_of_imp p q hpq l
      · exact (sublist_filter_of_imp p q hpq l).cons a
    · rw [hpq a hp]
      exact (sublist_filter_of_imp p q hpq l).cons_cons a

private theorem sublist_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih =>
    simpa only [List.flatMap_cons, List.nil_append] using (List.nil_sublist (f a)).append ih
  | cons_cons a _ ih =>
    simpa only [List.flatMap_cons] using (List.Sublist.refl (f a)).append ih

private theorem zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem isSRCII_of_isResDerivation {V : Type*} [DecidableEq V] {A : ClauseSet V}
    {ls : List (SetClause V)} (h : IsResDerivation A ls) : IsSRCII A ls := by
  induction h with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih => exact ih.resolvent l h₁ h₂ hl₁ hl₂

/-- Taking the symmetric difference of an odd finset `B` with `{u}` yields an even finset. -/
private theorem even_card_symmDiff_singleton {α : Type*} [DecidableEq α] {B : Finset α}
    (hB : Odd B.card) (u : α) : Even (symmDiff B {u}).card := by
  by_cases hu : u ∈ B
  · have heq : symmDiff B {u} = B.erase u := by
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨hzB, hzne⟩ | ⟨rfl, hznot⟩)
        · exact ⟨hzne, hzB⟩
        · exact (hznot hu).elim
      · rintro ⟨hzne, hzB⟩
        exact Or.inl ⟨hzB, hzne⟩
    rw [heq, Finset.card_erase_of_mem hu]
    obtain ⟨k, hk⟩ := hB
    exact ⟨k, by omega⟩
  · have heq : symmDiff B {u} = insert u B := by
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨hzB, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr hzB
        · exact Or.inl rfl
      · rintro (rfl | hzB)
        · exact Or.inr ⟨rfl, hu⟩
        · exact Or.inl ⟨hzB, fun h => hu (h ▸ hzB)⟩
    rw [heq, Finset.card_insert_of_notMem hu]
    obtain ⟨k, hk⟩ := hB
    exact ⟨k + 1, by omega⟩

/-! ### Clause structure and size lower bound for `F₀ = F(MP(G)_{a_ω}, MP(G)_{b_ω})` -/

section MultipedeSetup

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (adj : V → W → Prop) [DecidableRel adj] (ω : W)

private abbrev mpGa : ColoredGraph (MultipedeVertex adj) (MultipedeColor V W × Bool) :=
  individualize (multipedeGraph adj) (.a ω)

private abbrev mpGb : ColoredGraph (MultipedeVertex adj) (MultipedeColor V W × Bool) :=
  individualize (multipedeGraph adj) (.b ω)

private abbrev mpF0 : ClauseSet (MultipedeVertex adj × MultipedeVertex adj) :=
  isoFormula (mpGa adj ω) (mpGb adj ω)

/-- Unit Type 1 clause for `a_ω`: `{+x(a_ω, b_ω)} ∈ F₀`. -/
private theorem mpF0_omega_unit_mem :
    ({(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) :
      Literal (MultipedeVertex adj × MultipedeVertex adj))} : SetClause _) ∈ mpF0 adj ω := by
  have heq : isoType1Clause (mpGa adj ω) (mpGb adj ω) (.a ω) =
      {(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) :
        Literal (MultipedeVertex adj × MultipedeVertex adj))} := by
    ext l
    rw [mem_isoType1Clause]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨x, hcol, rfl⟩
      cases x with
      | a w =>
        simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_a, Prod.mk.injEq,
          decide_true] at hcol
        have hbad : (MultipedeVertex.a w : MultipedeVertex adj) = .b ω :=
          of_decide_eq_true hcol.2.symm
        cases hbad
      | b w =>
        simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_a, multipedeGraph_color_b,
          Prod.mk.injEq, MultipedeColor.foot.injEq, decide_true] at hcol
        rw [hcol.1]
      | m v S =>
        simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_a, multipedeGraph_color_m,
          Prod.mk.injEq] at hcol
        cases hcol.1
    · rintro rfl
      exact ⟨.b ω, by simp [mpGa, mpGb], rfl⟩
  rw [← heq]
  exact isoType1Clause_mem_isoFormula (mpGa adj ω) (mpGb adj ω) (.a ω)

/-- Type 1 clause for `a_w` (`w ≠ ω`): `{+x(a_w, a_w), +x(a_w, b_w)} ∈ F₀`. -/
private theorem mpF0_foot_type1_mem {w : W} (hw : w ≠ ω) :
    ({(((MultipedeVertex.a w, MultipedeVertex.a w), true) :
        Literal (MultipedeVertex adj × MultipedeVertex adj)),
      (((MultipedeVertex.a w, MultipedeVertex.b w), true) :
        Literal (MultipedeVertex adj × MultipedeVertex adj))} : SetClause _) ∈ mpF0 adj ω := by
  have heq : isoType1Clause (mpGa adj ω) (mpGb adj ω) (.a w) =
      {(((MultipedeVertex.a w, MultipedeVertex.a w), true) :
          Literal (MultipedeVertex adj × MultipedeVertex adj)),
        (((MultipedeVertex.a w, MultipedeVertex.b w), true) :
          Literal (MultipedeVertex adj × MultipedeVertex adj))} := by
    ext l
    rw [mem_isoType1Clause]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hcol, rfl⟩
      cases x with
      | a w' =>
        simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_a, Prod.mk.injEq,
          MultipedeColor.foot.injEq] at hcol
        rw [hcol.1]
        exact Or.inl rfl
      | b w' =>
        simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_a, multipedeGraph_color_b,
          Prod.mk.injEq, MultipedeColor.foot.injEq] at hcol
        rw [hcol.1]
        exact Or.inr rfl
      | m v S =>
        simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_a, multipedeGraph_color_m,
          Prod.mk.injEq] at hcol
        cases hcol.1
    · rintro (rfl | rfl)
      · exact ⟨.a w, by simp [mpGa, mpGb, hw], rfl⟩
      · exact ⟨.b w, by simp [mpGa, mpGb, hw], rfl⟩
  rw [← heq]
  exact isoType1Clause_mem_isoFormula (mpGa adj ω) (mpGb adj ω) (.a w)

/-- Type 1 clause for middle vertex `m v S₀`. -/
private theorem mpF0_mid_type1_eq (v : V) (S₀ : EvenSubset { w : W // adj v w }) :
    isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m v S₀) =
      Finset.univ.image (fun S : EvenSubset { w : W // adj v w } =>
        (((MultipedeVertex.m v S₀, MultipedeVertex.m v S), true) :
          Literal (MultipedeVertex adj × MultipedeVertex adj))) := by
  ext l
  rw [mem_isoType1Clause]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hcol, rfl⟩
    cases x with
    | a w =>
      simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_m, multipedeGraph_color_a,
        Prod.mk.injEq] at hcol
      cases hcol.1
    | b w =>
      simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_m, multipedeGraph_color_b,
        Prod.mk.injEq] at hcol
      cases hcol.1
    | m v' S =>
      simp only [mpGa, mpGb, individualize_color, multipedeGraph_color_m, Prod.mk.injEq,
        MultipedeColor.mid.injEq] at hcol
      cases hcol.1
      exact ⟨S, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨.m v S, by simp [mpGa, mpGb], rfl⟩

/-- Size lower bound `1 + ∑ v, |EvenSubset N(v)|^2 ≤ |F₀|` using disjoint Type 1 and Type 2
clauses in `F₀ = F(MP(G)_{a_ω}, MP(G)_{b_ω})`. -/
private theorem card_mpF0_lower_bound :
    1 + ∑ v : V, (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2 ≤ (mpF0 adj ω).card := by
  classical
  let T1_mid : ClauseSet (MultipedeVertex adj × MultipedeVertex adj) :=
    (Finset.univ : Finset (Σ v : V, EvenSubset { w : W // adj v w })).image
      fun p => isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m p.1 p.2)
  have hT1_mid_sub : T1_mid ⊆ mpF0 adj ω := by
    intro c hc
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    exact isoType1Clause_mem_isoFormula (mpGa adj ω) (mpGb adj ω) (.m p.1 p.2)
  have hT1_mid_card : T1_mid.card = ∑ v : V, Fintype.card (EvenSubset { w : W // adj v w }) := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_sigma]
    · rintro ⟨v₁, S₁⟩ ⟨v₂, S₂⟩ h
      dsimp only at h
      have hmem : (((MultipedeVertex.m v₁ S₁, MultipedeVertex.m v₁ S₁), true) :
          Literal _) ∈ isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m v₁ S₁) := by
        rw [mpF0_mid_type1_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ S₁)
      rw [h, mpF0_mid_type1_eq] at hmem
      obtain ⟨_, -, heq⟩ := Finset.mem_image.1 hmem
      have h1 : MultipedeVertex.m v₁ S₁ = MultipedeVertex.m v₂ S₂ :=
        (congrArg (fun l => l.1.1) heq).symm
      cases h1
      rfl
  let cOmega : SetClause (MultipedeVertex adj × MultipedeVertex adj) :=
    {(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) : Literal _)}
  have hcOmega_mem : cOmega ∈ mpF0 adj ω := mpF0_omega_unit_mem adj ω
  have hcOmega_not : cOmega ∉ T1_mid := by
    intro hmem
    obtain ⟨p, -, heq⟩ := Finset.mem_image.1 hmem
    have hl : (((MultipedeVertex.a ω, MultipedeVertex.b ω), true) : Literal _) ∈
        isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m p.1 p.2) := by
      rw [heq]
      exact Finset.mem_singleton_self _
    rw [mpF0_mid_type1_eq] at hl
    obtain ⟨_, -, hl_eq⟩ := Finset.mem_image.1 hl
    have h1 := congrArg (fun l => l.1.1) hl_eq
    cases h1
  let NonEmptyEven (v : V) :=
    { S : EvenSubset { w : W // adj v w } // ¬ (S = EvenSubset.empty _) }
  let T2_mid : ClauseSet (MultipedeVertex adj × MultipedeVertex adj) :=
    (Finset.univ : Finset (Σ v : V, EvenSubset { w : W // adj v w } × NonEmptyEven v)).image
      fun p => ({(((MultipedeVertex.m p.1 (.empty _), MultipedeVertex.m p.1 p.2.1), false) :
          Literal _),
        (((MultipedeVertex.m p.1 p.2.2.1, MultipedeVertex.m p.1 p.2.1), false) : Literal _)} :
        SetClause _)
  have hT2_mid_sub : T2_mid ⊆ mpF0 adj ω := by
    intro c hc
    obtain ⟨⟨v, T, ⟨S, hSne⟩⟩, -, rfl⟩ := Finset.mem_image.1 hc
    refine type2_mem_isoFormula (mpGa adj ω) (mpGb adj ω) ?_ (by simp [mpGa, mpGb])
      (by simp [mpGa, mpGb])
    intro h
    simp only [MultipedeVertex.m.injEq, heq_eq_eq, true_and] at h
    exact hSne h.symm
  have hT2_mid_card : T2_mid.card =
      ∑ v : V, Fintype.card (EvenSubset { w : W // adj v w }) *
        (Fintype.card (EvenSubset { w : W // adj v w }) - 1) := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.card_prod]
      congr 1
      have h1 := Fintype.card_subtype_compl (fun S : EvenSubset { w : W // adj v w } =>
        S = EvenSubset.empty _)
      have h2 : Fintype.card { S : EvenSubset { w : W // adj v w } // S = EvenSubset.empty _ } =
          1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨EvenSubset.empty _, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
      dsimp only [NonEmptyEven]
      omega
    · rintro ⟨v₁, T₁, ⟨S₁, hS₁ne⟩⟩ ⟨v₂, T₂, ⟨S₂, hS₂ne⟩⟩ h
      dsimp only at h
      have hmem1 : (((MultipedeVertex.m v₁ S₁, MultipedeVertex.m v₁ T₁), false) : Literal _) ∈
          ({(((MultipedeVertex.m v₂ (.empty _), MultipedeVertex.m v₂ T₂), false) : Literal _),
            (((MultipedeVertex.m v₂ S₂, MultipedeVertex.m v₂ T₂), false) : Literal _)} :
            SetClause _) := by
        rw [← h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at hmem1
      rcases hmem1 with ⟨h1, _⟩ | ⟨h1, h2⟩
      · cases h1
        exact (hS₁ne rfl).elim
      · cases h1
        cases h2
        rfl
  have hdisj : Disjoint (insert cOmega T1_mid) T2_mid := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨⟨v, T, ⟨S, hSne⟩⟩, -, rfl⟩ := Finset.mem_image.1 hc2
    dsimp only at hc1
    have hfalse_in : (((MultipedeVertex.m v (.empty _), MultipedeVertex.m v T), false) :
        Literal _) ∈ ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v T), false) :
          Literal _),
        (((MultipedeVertex.m v S, MultipedeVertex.m v T), false) : Literal _)} : SetClause _) :=
      Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hc1 with heq | hT1
    · rw [heq] at hfalse_in
      simp only [cOmega, Finset.mem_singleton, Prod.mk.injEq] at hfalse_in
      exact Bool.false_ne_true hfalse_in.2
    · obtain ⟨p, -, heq⟩ := Finset.mem_image.1 hT1
      rw [← heq, mpF0_mid_type1_eq] at hfalse_in
      obtain ⟨_, -, hl⟩ := Finset.mem_image.1 hfalse_in
      exact Bool.false_ne_true (congrArg Prod.snd hl).symm
  have hall_sub : insert cOmega T1_mid ∪ T2_mid ⊆ mpF0 adj ω :=
    Finset.union_subset (Finset.insert_subset hcOmega_mem hT1_mid_sub) hT2_mid_sub
  have hcard_le := Finset.card_le_card hall_sub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hcOmega_not,
    hT1_mid_card, hT2_mid_card] at hcard_le
  have hsum_sq : (∑ v : V, Fintype.card (EvenSubset { w : W // adj v w })) +
      (∑ v : V, Fintype.card (EvenSubset { w : W // adj v w }) *
        (Fintype.card (EvenSubset { w : W // adj v w }) - 1)) =
      ∑ v : V, (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpos : 1 ≤ Fintype.card (EvenSubset { w : W // adj v w }) :=
      Fintype.card_pos_iff.2 ⟨EvenSubset.empty _⟩
    set e := Fintype.card (EvenSubset { w : W // adj v w })
    have hmul : e * (e - 1) + e = e * e := by
      cases e with
      | zero => omega
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    rw [sq]
    omega
  omega

/-! ### Reduced linear system `M' x = b'`, local clause subsets `F0_sub`, and helper lemmas -/

private abbrev mpMatrix {m n' : ℕ} (eV : Fin m ≃ V) (eW' : Fin n' ≃ { w : W // w ≠ ω }) :
    Matrix (Fin m) (Fin n') (ZMod 2) :=
  Matrix.of fun i j => if adj (eV i) (eW' j).1 then 1 else 0

private abbrev mpRhs {m : ℕ} (eV : Fin m ≃ V) : Fin m → ZMod 2 :=
  fun i => if adj (eV i) ω then 1 else 0

private def mpVarEmb {n' : ℕ} (eW' : Fin n' ≃ { w : W // w ≠ ω }) :
    LinVar n' 2 ↪ MultipedeVertex adj × MultipedeVertex adj where
  toFun p := (.a (eW' p.1).1, if p.2 = 0 then .a (eW' p.1).1 else .b (eW' p.1).1)
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨j₁, k₁⟩
    rcases p₂ with ⟨j₂, k₂⟩
    simp only [Prod.mk.injEq, MultipedeVertex.a.injEq] at h
    have hj : j₁ = j₂ := eW'.injective (Subtype.ext h.1)
    subst hj
    have hk : k₁ = k₂ := by
      rcases zmod_two_cases k₁ with rfl | rfl <;> rcases zmod_two_cases k₂ with rfl | rfl
      · rfl
      · exfalso; have h2 := h.2; simp only [↓reduceIte, one_ne_zero] at h2; cases h2
      · exfalso; have h2 := h.2; simp only [↓reduceIte, one_ne_zero] at h2; cases h2
      · rfl
    exact Prod.ext rfl hk

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableRel adj] in
private theorem mpVarEmb_apply {n' : ℕ} (eW' : Fin n' ≃ { w : W // w ≠ ω }) (j : Fin n')
    (k : ZMod 2) :
    mpVarEmb adj ω eW' (j, k) =
      (.a (eW' j).1, if k = 0 then .a (eW' j).1 else .b (eW' j).1) :=
  rfl

private def mpMidType3 {m : ℕ} (eV : Fin m ≃ V) (i : Fin m) :
    ClauseSet (MultipedeVertex adj × MultipedeVertex adj) :=
  ((Finset.univ : Finset (EvenSubset { w : W // adj (eV i) w } × W × Bool)).filter fun t =>
    decide ((mpGa adj ω).graph.Adj (.m (eV i) (.empty _)) (.a t.2.1)) ≠
      decide ((mpGb adj ω).graph.Adj (.m (eV i) t.1)
        (if t.2.2 then .b t.2.1 else .a t.2.1)) ∧
    (t.2.1 = ω → t.2.2 = true)).image fun t =>
      ({(((MultipedeVertex.m (eV i) (.empty _), MultipedeVertex.m (eV i) t.1), false) :
          Literal _),
        (((MultipedeVertex.a t.2.1, if t.2.2 then .b t.2.1 else .a t.2.1), false) :
          Literal _)} : SetClause _)

private def mpF0Base {n' : ℕ} (eW' : Fin n' ≃ { w : W // w ≠ ω }) :
    ClauseSet (MultipedeVertex adj × MultipedeVertex adj) :=
  insert ({(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) : Literal _)} : SetClause _)
    ((Finset.univ : Finset (Fin n')).image fun j =>
      ({(((MultipedeVertex.a (eW' j).1, MultipedeVertex.a (eW' j).1), true) : Literal _),
        (((MultipedeVertex.a (eW' j).1, MultipedeVertex.b (eW' j).1), true) : Literal _)} :
        SetClause _))

private def mpF0Sub {m n' : ℕ} (eV : Fin m ≃ V) (eW' : Fin n' ≃ { w : W // w ≠ ω })
    (I : Finset (Fin m)) : ClauseSet (MultipedeVertex adj × MultipedeVertex adj) :=
  mpF0Base adj ω eW' ∪ I.biUnion fun i =>
    insert (isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m (eV i) (.empty _)))
      (mpMidType3 adj ω eV i)

omit [Fintype V] [DecidableEq V] in
/-- Shared mod-2 dot-product counting helper: `mpMatrix i ⬝ᵥ x` equals the cardinality mod 2 of
`{u : N(eV i) | u.1 ≠ ω ∧ x (eW'.symm u) = 1}`. -/
private theorem mp_dotProduct_eq_card_mod2 {m n' : ℕ} (eV : Fin m ≃ V)
    (eW' : Fin n' ≃ { w : W // w ≠ ω }) (i : Fin m) (x : Fin n' → ZMod 2) :
    mpMatrix adj ω eV eW' i ⬝ᵥ x =
      ((Finset.univ.filter fun u : { w : W // adj (eV i) w } =>
        if hu : u.1 = ω then false else decide (x (eW'.symm ⟨u.1, hu⟩) = 1)).card : ZMod 2) := by
  simp only [dotProduct, mpMatrix, Matrix.of_apply]
  have h1 : ∑ j : Fin n', (if adj (eV i) (eW' j).1 then (1 : ZMod 2) else 0) * x j =
      ∑ j : Fin n', if adj (eV i) (eW' j).1 ∧ x j = 1 then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod_two_cases (x j) with hx | hx <;>
      by_cases h : adj (eV i) (eW' j).1 <;> simp [h, hx, zero_ne_one]
  rw [h1, Finset.sum_boole]
  congr 1
  refine Finset.card_bij
    (fun j hj => ⟨(eW' j).1, (Finset.mem_filter.1 hj).2.1⟩) ?_ ?_ ?_
  · intro j hj
    obtain ⟨-, _, hxj⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp [(eW' j).2, hxj]
  · intro j₁ _ j₂ _ h
    have hv : (eW' j₁).1 = (eW' j₂).1 := congrArg (fun u : { w : W // adj (eV i) w } => u.1) h
    exact eW'.injective (Subtype.ext hv)
  · intro u hu
    have hfl := (Finset.mem_filter.1 hu).2
    have hu_ne : u.1 ≠ ω := by intro h; simp [h] at hfl
    have hx1 : x (eW'.symm ⟨u.1, hu_ne⟩) = 1 := by simpa [hu_ne] using hfl
    exact ⟨eW'.symm ⟨u.1, hu_ne⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using u.2, hx1⟩,
      Subtype.ext (by simp)⟩

/-- Every solution `d` to `M'_I d = 0` lifts to a symmetry `ψ` of `mpF0Sub I` commuting with
`shiftRenaming d` through `mpVarEmb`. -/
private theorem mp_trans_symm {m n' : ℕ} (eV : Fin m ≃ V)
    (eW' : Fin n' ≃ { w : W // w ≠ ω }) (I : Finset (Fin m)) (d : Fin n' → ZMod 2)
    (hd : ∀ i ∈ I, mpMatrix adj ω eV eW' i ⬝ᵥ d = 0) :
    ∃ ψ : LiteralRenaming (MultipedeVertex adj × MultipedeVertex adj),
      ψ.IsSymmetry (mpF0Sub adj ω eV eW' I) ∧
      ∀ c : SetClause (LinVar n' 2),
        ψ.mapClause (embedClause (mpVarEmb adj ω eW') c) =
          embedClause (mpVarEmb adj ω eW') ((shiftRenaming d).mapClause c) := by
  let flipW : W → Bool := fun w => if hw : w = ω then false else decide (d (eW'.symm ⟨w, hw⟩) = 1)
  let D_of : (v : V) → Finset { w : W // adj v w } :=
    fun v => (Finset.univ : Finset { w : W // adj v w }).filter (fun u => flipW u.1 = true)
  have hD_even : ∀ v : V, eV.symm v ∈ I → Even (D_of v).card := by
    intro v hvI
    have hi : eV (eV.symm v) = v := eV.apply_symm_apply v
    have hsum := mp_dotProduct_eq_card_mod2 adj ω eV eW' (eV.symm v) d
    rw [hd (eV.symm v) hvI] at hsum
    have h1 : Even ((Finset.univ : Finset { w : W // adj (eV (eV.symm v)) w }).filter
        (fun u => flipW u.1 = true)).card := by
      rw [← ZMod.natCast_eq_zero_iff_even]
      exact hsum.symm
    exact hi ▸ h1
  let φ_fun : MultipedeVertex adj → MultipedeVertex adj
    | .a w => if flipW w then .b w else .a w
    | .b w => if flipW w then .a w else .b w
    | .m v S =>
      if hI : eV.symm v ∈ I then
        .m v (S.symmDiff ⟨D_of v, hD_even v hI⟩)
      else .m v S
  let φ : MultipedeVertex adj ≃ MultipedeVertex adj :=
    { toFun := φ_fun
      invFun := φ_fun
      left_inv := fun x => by
        cases x with
        | a w => cases h : flipW w <;> simp [φ_fun, h]
        | b w => cases h : flipW w <;> simp [φ_fun, h]
        | m v S =>
          by_cases hI : eV.symm v ∈ I
          · simp only [φ_fun, dite_eq_left hI, MultipedeVertex.m.injEq, heq_eq_eq, true_and]
            apply Subtype.ext
            rw [EvenSubset.val_symmDiff, EvenSubset.val_symmDiff, symmDiff_symmDiff_cancel_right]
          · simp [φ_fun, hI]
      right_inv := fun x => by
        cases x with
        | a w => cases h : flipW w <;> simp [φ_fun, h]
        | b w => cases h : flipW w <;> simp [φ_fun, h]
        | m v S =>
          by_cases hI : eV.symm v ∈ I
          · simp only [φ_fun, dite_eq_left hI, MultipedeVertex.m.injEq, heq_eq_eq, true_and]
            apply Subtype.ext
            rw [EvenSubset.val_symmDiff, EvenSubset.val_symmDiff, symmDiff_symmDiff_cancel_right]
          · simp [φ_fun, hI] }
  let ψ : LiteralRenaming (MultipedeVertex adj × MultipedeVertex adj) :=
    LiteralRenaming.ofVarEquiv (Equiv.prodCongr (Equiv.refl _) φ)
  have hψ_apply : ∀ l : Literal (MultipedeVertex adj × MultipedeVertex adj),
      ψ.toEquiv l = ((l.1.1, φ l.1.2), l.2) := by
    rintro ⟨⟨x, y⟩, b⟩
    simp [ψ]
  have hflip_ω : flipW ω = false := by simp [flipW]
  refine ⟨ψ, ?_, ?_⟩
  · rw [LiteralRenaming.isSymmetry_iff]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := (ψ.mem_mapClauseSet _ c).1 hc
    rcases Finset.mem_union.1 hc₀ with hbase | hbi
    · refine Finset.mem_union_left _ ?_
      rcases Finset.mem_insert.1 hbase with rfl | hfoot
      · have heq : ψ.mapClause {(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) :
            Literal _)} = {(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) : Literal _)} := by
          ext l
          rw [LiteralRenaming.mem_mapClause]
          simp only [Finset.mem_singleton, hψ_apply]
          have hφb : φ (.b ω) = .b ω := by simp [φ, φ_fun, hflip_ω]
          exact ⟨by rintro ⟨_, rfl, rfl⟩; simp [hφb],
            by rintro rfl; exact ⟨_, rfl, by simp [hφb]⟩⟩
        rw [heq]
        exact Finset.mem_insert_self _ _
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hfoot
        have heq : ψ.mapClause
            ({(((MultipedeVertex.a (eW' j).1, MultipedeVertex.a (eW' j).1), true) : Literal _),
              (((MultipedeVertex.a (eW' j).1, MultipedeVertex.b (eW' j).1), true) : Literal _)} :
              SetClause _) =
            {(((MultipedeVertex.a (eW' j).1, MultipedeVertex.a (eW' j).1), true) : Literal _),
              (((MultipedeVertex.a (eW' j).1, MultipedeVertex.b (eW' j).1), true) :
                Literal _)} := by
          ext l
          simp only [LiteralRenaming.mem_mapClause, hψ_apply, Finset.mem_insert,
            Finset.mem_singleton]
          cases hfl : flipW (eW' j).1 <;> simp [φ, φ_fun, hfl] <;> tauto
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · obtain ⟨i, hiI, hi⟩ := Finset.mem_biUnion.1 hbi
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hiI, ?_⟩)
      have hiI' : eV.symm (eV i) ∈ I := by simpa using hiI
      let Di : EvenSubset { w : W // adj (eV i) w } := ⟨D_of (eV i), hD_even (eV i) hiI'⟩
      have hφm : ∀ S : EvenSubset { w : W // adj (eV i) w },
          φ (.m (eV i) S) = .m (eV i) (S.symmDiff Di) := fun S => by
        change φ_fun (.m (eV i) S) = .m (eV i) (S.symmDiff Di)
        simp only [φ_fun, dite_eq_left hiI', Di]
      rcases Finset.mem_insert.1 hi with rfl | ht3
      · have heq : ψ.mapClause (isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m (eV i) (.empty _))) =
            isoType1Clause (mpGa adj ω) (mpGb adj ω) (.m (eV i) (.empty _)) := by
          ext l
          rw [LiteralRenaming.mem_mapClause, mpF0_mid_type1_eq]
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hψ_apply]
          constructor
          · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
            exact ⟨S.symmDiff Di, by rw [hφm]⟩
          · rintro ⟨S, rfl⟩
            refine ⟨_, ⟨S.symmDiff Di, rfl⟩, ?_⟩
            rw [hφm]
            have hinv : (S.symmDiff Di).symmDiff Di = S := by
              apply Subtype.ext
              rw [EvenSubset.val_symmDiff, EvenSubset.val_symmDiff, symmDiff_symmDiff_cancel_right]
            rw [hinv]
        rw [heq]
        exact Finset.mem_insert_self _ _
      · obtain ⟨⟨S, w, b⟩, hflt, rfl⟩ := Finset.mem_image.1 ht3
        obtain ⟨-, hadj_ne, hωb⟩ := Finset.mem_filter.1 hflt
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(S.symmDiff Di, w, xor b (flipW w)),
          ?_, ?_⟩)
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · have hadj_eq : (mpGb adj ω).graph.Adj (.m (eV i) (S.symmDiff Di))
                (if xor b (flipW w) then .b w else .a w) ↔
                (mpGb adj ω).graph.Adj (.m (eV i) S) (if b then .b w else .a w) := by
              cases b <;> cases hfl : flipW w <;>
                simp only [mpGb, individualize_graph, Bool.false_xor, Bool.true_xor,
                  Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  multipedeGraph_adj_m_a, multipedeGraph_adj_m_b]
              · exact exists_congr fun h => by
                  simp [EvenSubset.val_symmDiff, Finset.mem_symmDiff, Di, D_of, hfl]
              · exact exists_congr fun h => by
                  simp [EvenSubset.val_symmDiff, Finset.mem_symmDiff, Di, D_of, hfl]
              · exact exists_congr fun h => by
                  simp [EvenSubset.val_symmDiff, Finset.mem_symmDiff, Di, D_of, hfl]
              · exact exists_congr fun h => by
                  simp [EvenSubset.val_symmDiff, Finset.mem_symmDiff, Di, D_of, hfl]
            rwa [decide_eq_decide.2 hadj_eq]
          · intro hw
            dsimp only at hw ⊢
            rw [hw, hflip_ω, Bool.xor_false]
            exact hωb hw
        · ext l
          simp only [LiteralRenaming.mem_mapClause, hψ_apply, Finset.mem_insert,
            Finset.mem_singleton]
          have hφw : φ (if b then .b w else .a w) = if xor b (flipW w) then .b w else .a w := by
            cases b <;> cases hfl : flipW w <;> simp [φ, φ_fun, hfl]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨_, Or.inl rfl, by rw [hφm]⟩
            · exact ⟨_, Or.inr rfl, by rw [hφw]⟩
          · rintro ⟨l', rfl | rfl, rfl⟩
            · exact Or.inl (by rw [hφm])
            · exact Or.inr (by rw [hφw])
  · intro c
    ext l
    rw [LiteralRenaming.mem_mapClause, mem_embedClause]
    have hstep : ∀ (j : Fin n') (k : ZMod 2),
        φ (if k = 0 then .a (eW' j).1 else .b (eW' j).1) =
          if k + d j = 0 then .a (eW' j).1 else .b (eW' j).1 := by
      intro j k
      have hfl : flipW (eW' j).1 = decide (d j = 1) := by simp [flipW, (eW' j).2]
      rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases (d j) with hd | hd
      · simp [φ, φ_fun, hfl, hd]
      · simp [φ, φ_fun, hfl, hd, one_ne_zero]
      · simp [φ, φ_fun, hfl, hd, one_ne_zero]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [φ, φ_fun, hfl, hd, one_ne_zero, h11]
    constructor
    · rintro ⟨l₀, hl₀, rfl⟩
      obtain ⟨⟨⟨j, k⟩, pol⟩, hmem, rfl⟩ := (mem_embedClause (mpVarEmb adj ω eW') c l₀).1 hl₀
      refine ⟨((j, k + d j), pol), (LiteralRenaming.mem_mapClause _ _ _).2
        ⟨((j, k), pol), hmem, by simp⟩, ?_⟩
      rw [hψ_apply, mpVarEmb_apply, mpVarEmb_apply]
      dsimp only
      rw [hstep j k]
    · rintro ⟨l₁, hl₁, rfl⟩
      obtain ⟨⟨⟨j, k⟩, pol⟩, hmem, rfl⟩ := (LiteralRenaming.mem_mapClause _ _ _).1 hl₁
      refine ⟨(mpVarEmb adj ω eW' (j, k), pol),
        (mem_embedClause (mpVarEmb adj ω eW') c _).2 ⟨((j, k), pol), hmem, rfl⟩, ?_⟩
      rw [hψ_apply, shiftRenaming_apply, mpVarEmb_apply, mpVarEmb_apply]
      dsimp only
      rw [hstep j k]

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
/-- Cardinality bound `|(unsatVectors (M' i) (b' i))| ≤ |EvenSubset N(eV i)|`. -/
private theorem mp_card_unsat_le {m n' : ℕ} (eV : Fin m ≃ V)
    (eW' : Fin n' ≃ { w : W // w ≠ ω }) (i : Fin m) :
    (unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)).card ≤
      Fintype.card (EvenSubset { w : W // adj (eV i) w }) := by
  classical
  let v := eV i
  let Nv := { w : W // adj v w }
  by_cases hvω : adj v ω
  · have hsupp_card : (vecSupport (mpMatrix adj ω eV eW' i)).card + 1 = Fintype.card Nv := by
      have h1 : (vecSupport (mpMatrix adj ω eV eW' i)).card =
          ((Finset.univ : Finset Nv).erase ⟨ω, hvω⟩).card := by
        refine Finset.card_bij (fun j hj => ⟨(eW' j).1, ?_⟩) ?_ ?_ ?_
        · rw [mem_vecSupport] at hj
          by_contra hnot
          exact hj (by simp [mpMatrix, v, hnot])
        · intro j _
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
          intro heq
          exact (eW' j).2 (congrArg Subtype.val heq)
        · intro j₁ _ j₂ _ h
          have hv : (eW' j₁).1 = (eW' j₂).1 := congrArg (fun u : Nv => u.1) h
          exact eW'.injective (Subtype.ext hv)
        · intro u hu
          have hu_ne : u.1 ≠ ω := fun h => (Finset.mem_erase.1 hu).1 (Subtype.ext h)
          refine ⟨eW'.symm ⟨u.1, hu_ne⟩, ?_, Subtype.ext (by simp)⟩
          rw [mem_vecSupport]
          simp [mpMatrix, v, u.2]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card Nv := Fintype.card_pos_iff.2 ⟨⟨ω, hvω⟩⟩
      omega
    have : Nonempty Nv := ⟨⟨ω, hvω⟩⟩
    have hEv_eq : Fintype.card (EvenSubset Nv) =
        2 ^ (vecSupport (mpMatrix adj ω eV eW' i)).card := by
      have hc : Fintype.card (EvenSubset Nv) = 2 ^ (Fintype.card Nv - 1) :=
        card_evenSubset (N := Nv)
      have hsub : Fintype.card Nv - 1 = (vecSupport (mpMatrix adj ω eV eW' i)).card := by omega
      rw [hc, hsub]
    change (unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)).card ≤
      Fintype.card (EvenSubset Nv)
    rw [hEv_eq]
    let emb : { x // x ∈ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) } ↪
        ({ j // j ∈ vecSupport (mpMatrix adj ω eV eW' i) } → ZMod 2) :=
      { toFun := fun x j => x.1 j.1
        inj' := fun x₁ x₂ h => by
          apply Subtype.ext
          ext j
          by_cases hj : j ∈ vecSupport (mpMatrix adj ω eV eW' i)
          · exact congrFun h ⟨j, hj⟩
          · have h1 : x₁.1 j = 0 := by
              by_contra hne
              exact hj (((mem_unsatVectors _ _ _).1 x₁.2).2 ((mem_vecSupport _ _).2 hne))
            have h2 : x₂.1 j = 0 := by
              by_contra hne
              exact hj (((mem_unsatVectors _ _ _).1 x₂.2).2 ((mem_vecSupport _ _).2 hne))
            rw [h1, h2] }
    calc (unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)).card
        = Fintype.card { x // x ∈ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) } :=
          (Fintype.card_coe _).symm
      _ ≤ Fintype.card ({ j // j ∈ vecSupport (mpMatrix adj ω eV eW' i) } → ZMod 2) :=
          Fintype.card_le_of_injective emb emb.injective
      _ = 2 ^ (vecSupport (mpMatrix adj ω eV eW' i)).card := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  · by_cases hNv0 : Fintype.card Nv = 0
    · have hM0 : mpMatrix adj ω eV eW' i = 0 := by
        ext j
        by_contra hne
        have hadj_j : adj v (eW' j).1 := by
          by_contra hnot
          exact hne (by simp [mpMatrix, v, hnot])
        have hpos : 0 < Fintype.card Nv := Fintype.card_pos_iff.2 ⟨(⟨(eW' j).1, hadj_j⟩ : Nv)⟩
        omega
      have hb0 : mpRhs adj ω eV i = 0 := by simp [mpRhs, v, hvω]
      have hempty : unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) = ∅ := by
        ext x
        simp [mem_unsatVectors, hM0, hb0]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨u₀⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hNv0)
      let BxOf (x : Fin n' → ZMod 2) : Finset Nv := Finset.univ.filter fun u =>
        if hu : u.1 = ω then false else decide (x (eW'.symm ⟨u.1, hu⟩) = 1)
      let toEven : { x // x ∈ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) } →
          EvenSubset Nv := fun x =>
        ⟨symmDiff (BxOf x.1) {u₀}, by
          refine even_card_symmDiff_singleton ?_ u₀
          rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
          have hdot := mp_dotProduct_eq_card_mod2 adj ω eV eW' i x.1
          have hcard_eq : (BxOf x.1).card = (Finset.univ.filter fun u : Nv =>
              if hu : u.1 = ω then false else decide (x.1 (eW'.symm ⟨u.1, hu⟩) = 1)).card := by
            congr 1
          have hne : mpMatrix adj ω eV eW' i ⬝ᵥ x.1 ≠ 0 := by
            have h := ((mem_unsatVectors _ _ _).1 x.2).1
            simpa [mpRhs, v, hvω] using h
          rw [hdot] at hne
          convert hne using 2⟩
      have hinj : Function.Injective toEven := by
        intro x₁ x₂ h
        have hval : symmDiff (BxOf x₁.1) {u₀} = symmDiff (BxOf x₂.1) {u₀} := congrArg Subtype.val h
        have hB_eq : BxOf x₁.1 = BxOf x₂.1 := by
          have h1 := symmDiff_symmDiff_cancel_right ({u₀} : Finset Nv) (BxOf x₁.1)
          have h2 := symmDiff_symmDiff_cancel_right ({u₀} : Finset Nv) (BxOf x₂.1)
          rw [← h1, hval, h2]
        apply Subtype.ext
        ext j
        by_cases hadj_j : adj v (eW' j).1
        · have hmem_iff : (⟨(eW' j).1, hadj_j⟩ : Nv) ∈ BxOf x₁.1 ↔
              (⟨(eW' j).1, hadj_j⟩ : Nv) ∈ BxOf x₂.1 := by rw [hB_eq]
          simp only [BxOf, Finset.mem_filter, Finset.mem_univ, true_and,
            dite_eq_right (eW' j).2, decide_eq_true_eq] at hmem_iff
          have hj_eq : eW'.symm ⟨(eW' j).1, (eW' j).2⟩ = j := by simp
          rw [hj_eq] at hmem_iff
          rcases zmod_two_cases (x₁.1 j) with hx1 | hx1 <;>
            rcases zmod_two_cases (x₂.1 j) with hx2 | hx2
          · rw [hx1, hx2]
          · rw [hx1, hx2] at hmem_iff
            exact (zero_ne_one (hmem_iff.2 rfl)).elim
          · rw [hx1, hx2] at hmem_iff
            exact (zero_ne_one (hmem_iff.1 rfl)).elim
          · rw [hx1, hx2]
        · have hj_not : j ∉ vecSupport (mpMatrix adj ω eV eW' i) := by
            simp [mpMatrix, v, hadj_j]
          have h1 : x₁.1 j = 0 := by
            by_contra hne
            exact hj_not (((mem_unsatVectors _ _ _).1 x₁.2).2 ((mem_vecSupport _ _).2 hne))
          have h2 : x₂.1 j = 0 := by
            by_contra hne
            exact hj_not (((mem_unsatVectors _ _ _).1 x₂.2).2 ((mem_vecSupport _ _).2 hne))
          rw [h1, h2]
      calc (unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)).card
          = Fintype.card { x // x ∈ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) } :=
            (Fintype.card_coe _).symm
        _ ≤ Fintype.card (EvenSubset Nv) := Fintype.card_le_of_injective toEven hinj

/-- Exact plain-resolution derivation of all clauses of `r'(rowFormula (M' i) (b' i))` from
`mpF0Sub {i}` in at most `2 * |EvenSubset N(eV i)|^2` steps. -/
private theorem mp_row_prep {m n' : ℕ} (eV : Fin m ≃ V)
    (eW' : Fin n' ≃ { w : W // w ≠ ω }) (i : Fin m) :
    ∃ ls_i, IsResDerivation (mpF0Sub adj ω eV eW' {i}) ls_i ∧
      ls_i.length ≤ 2 * (Fintype.card (EvenSubset { w : W // adj (eV i) w })) ^ 2 ∧
      ∀ c ∈ embedClauseSet (mpVarEmb adj ω eW')
          (rowFormula (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)),
        c ∈ mpF0Sub adj ω eV eW' {i} ∨ c ∈ ls_i := by
  classical
  let v := eV i
  let Nv := { w : W // adj v w }
  let Ev := Fintype.card (EvenSubset Nv)
  let r' := mpVarEmb adj ω eW'
  let F_i := mpF0Sub adj ω eV eW' {i}
  have hmidT1 : Finset.univ.image (fun S : EvenSubset Nv =>
      (((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), true) : Literal _)) ∈ F_i := by
    rw [← mpF0_mid_type1_eq adj ω v (.empty _)]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_singleton_self i, Finset.mem_insert_self _ _⟩)
  have hmidT3_mem : ∀ (S : EvenSubset Nv) (w : W) (b : Bool),
      decide ((mpGa adj ω).graph.Adj (.m v (.empty _)) (.a w)) ≠
        decide ((mpGb adj ω).graph.Adj (.m v S) (if b then .b w else .a w)) →
      (w = ω → b = true) →
      ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _),
        (((MultipedeVertex.a w, if b then .b w else .a w), false) : Literal _)} :
        SetClause _) ∈ F_i := by
    intro S w b hadj hωb
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_singleton_self i, Finset.mem_insert_of_mem ?_⟩)
    exact Finset.mem_image.2 ⟨(S, w, b),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hωb⟩, rfl⟩
  -- Pre-derive unit clauses `{¬x(m v ∅, m v S)}` for `S` with `⟨ω, hvω⟩ ∉ S` (if `adj v ω`)
  have hpre_ω : ∃ ls_pre, IsResDerivation F_i ls_pre ∧ ls_pre.length ≤ Ev ∧
      ∀ (hvω : adj v ω) (S : EvenSubset Nv), ⟨ω, hvω⟩ ∉ S.1 →
        ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _)} :
          SetClause _) ∈ F_i ∨
        ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _)} :
          SetClause _) ∈ ls_pre := by
    by_cases hvω : adj v ω
    · let Sbad : Finset (EvenSubset Nv) := Finset.univ.filter (fun S => ⟨ω, hvω⟩ ∉ S.1)
      have hstep : ∀ T : Finset (EvenSubset Nv), T ⊆ Sbad →
          ∃ lsT, IsResDerivation F_i lsT ∧ lsT.length ≤ T.card ∧
            ∀ S ∈ T, ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) :
              Literal _)} : SetClause _) ∈ lsT := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨[], .nil, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
        | @insert S T' hSnot ihT =>
          intro hTsub
          obtain ⟨lsT, hlsT, hlenT, hcovT⟩ := ihT ((Finset.subset_insert S T').trans hTsub)
          have hSnotmem : ⟨ω, hvω⟩ ∉ S.1 :=
            (Finset.mem_filter.1 (hTsub (Finset.mem_insert_self S T'))).2
          have ht3 : ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) :
                Literal _),
              (((MultipedeVertex.a ω, MultipedeVertex.b ω), false) : Literal _)} :
              SetClause _) ∈ F_i := by
            refine hmidT3_mem S ω true ?_ (fun _ => rfl)
            have h1 : ¬ (mpGa adj ω).graph.Adj (.m v (.empty _)) (.a ω) := by simp [mpGa]
            have h2 : (mpGb adj ω).graph.Adj (.m v S) (.b ω) := by simp [mpGb, hvω, hSnotmem]
            simp only [↓reduceIte]
            rw [decide_eq_false h1, decide_eq_true h2]
            decide
          have hunit : ({(((MultipedeVertex.a ω, MultipedeVertex.b ω), true) : Literal _)} :
              SetClause _) ∈ F_i :=
            Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          let litω : Literal (MultipedeVertex adj × MultipedeVertex adj) :=
            ((.a ω, .b ω), true)
          have hres_eq : resolvent {litω}
              {(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _),
                (((MultipedeVertex.a ω, MultipedeVertex.b ω), false) : Literal _)} litω =
              {(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _)} := by
            ext l
            rw [mem_resolvent]
            simp only [litω, Finset.mem_singleton, Finset.mem_insert, Std.Sat.Literal.negate,
              Bool.not_true]
            constructor
            · rintro (⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩)
              · exact (hne rfl).elim
              · rfl
              · exact (hne rfl).elim
            · rintro rfl
              refine Or.inr ⟨?_, Or.inl rfl⟩
              intro h
              have h1 := congrArg (fun x => x.1.1) h
              cases h1
          refine ⟨({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) :
              Literal _)} : SetClause _) :: lsT, ?_, ?_, ?_⟩
          · rw [← hres_eq]
            exact hlsT.resolvent litω (Or.inl hunit) (Or.inl ht3)
              (Finset.mem_singleton_self _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [List.length_cons, Finset.card_insert_of_notMem hSnot]
            omega
          · intro S' hS'
            rcases Finset.mem_insert.1 hS' with rfl | hT'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hcovT S' hT')
      obtain ⟨ls_pre, hls_pre, hlen_pre, hcov_pre⟩ := hstep Sbad (Finset.Subset.refl _)
      have hcard_le : Sbad.card ≤ Ev := (Finset.card_le_univ _).trans (by simp [Ev])
      refine ⟨ls_pre, hls_pre, hlen_pre.trans hcard_le, fun hvω' S hnot =>
        Or.inr (hcov_pre S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩))⟩
    · exact ⟨[], .nil, Nat.zero_le _, fun hvω' => (hvω hvω').elim⟩
  obtain ⟨ls_pre, hls_pre, hlen_pre, hcov_pre⟩ := hpre_ω
  -- Derive each single clause `embedClause r' (rowClause (M' i) x)` in `≤ Ev` steps
  have hclause_der : ∀ x ∈ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i),
      ∃ ls_x, IsResDerivation (F_i ∪ ls_pre.toFinset) ls_x ∧ ls_x.length ≤ Ev ∧
        (embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) ∈ F_i ∪ ls_pre.toFinset ∨
          embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) ∈ ls_x) := by
    intro x hxP
    have hxne : mpMatrix adj ω eV eW' i ⬝ᵥ x ≠ mpRhs adj ω eV i :=
      ((mem_unsatVectors _ _ _).1 hxP).1
    let B : Finset Nv := Finset.univ.filter fun u =>
      if hu : u.1 = ω then true else decide (x (eW'.symm ⟨u.1, hu⟩) = 1)
    have hB_odd : Odd B.card := by
      rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
      have hcard_mod : (B.card : ZMod 2) = mpMatrix adj ω eV eW' i ⬝ᵥ x + mpRhs adj ω eV i := by
        rw [mp_dotProduct_eq_card_mod2 adj ω eV eW' i x]
        by_cases hvω : adj v ω
        · have hB_ins : B = insert ⟨ω, hvω⟩
              (Finset.univ.filter fun u : Nv =>
                if hu : u.1 = ω then false else decide (x (eW'.symm ⟨u.1, hu⟩) = 1)) := by
            ext u
            simp only [B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hu : u.1 = ω
            · have hu_eq : u = ⟨ω, hvω⟩ := Subtype.ext hu
              simp [hu_eq]
            · have hu_ne : u ≠ ⟨ω, hvω⟩ := fun h => hu (congrArg Subtype.val h)
              simp [hu, hu_ne]
          have hnot : (⟨ω, hvω⟩ : Nv) ∉ (Finset.univ.filter fun u : Nv =>
              if hu : u.1 = ω then false else decide (x (eW'.symm ⟨u.1, hu⟩) = 1)) := by
            simp
          rw [hB_ins, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
          simp only [mpRhs, v, hvω, ↓reduceIte]
          congr 1
        · have hB_eq : B = Finset.univ.filter fun u : Nv =>
              if hu : u.1 = ω then false else decide (x (eW'.symm ⟨u.1, hu⟩) = 1) := by
            ext u
            have hu_ne : u.1 ≠ ω := fun h => hvω (h ▸ u.2)
            simp [B, hu_ne]
          rw [hB_eq]
          simp only [mpRhs, v, hvω, ↓reduceIte, add_zero]
          congr 1
      rw [hcard_mod]
      generalize mpMatrix adj ω eV eW' i ⬝ᵥ x = s₁ at hxne
      generalize mpRhs adj ω eV i = s₂ at hxne
      fin_cases s₁ <;> fin_cases s₂
      all_goals first | exact (hxne rfl).elim | decide
    let S_of (u : Nv) : EvenSubset Nv := ⟨symmDiff B {u}, even_card_symmDiff_singleton hB_odd u⟩
    have hdiff_ne : ∀ S : EvenSubset Nv, (symmDiff S.1 B).Nonempty := by
      intro S
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.bot_eq_empty, symmDiff_eq_bot] at hne
      have hcard : S.1.card = B.card := congrArg Finset.card hne
      rw [← hcard] at hB_odd
      exact (Nat.not_even_iff_odd.2 hB_odd) S.2
    let litOf (u : Nv) (hu : u.1 ≠ ω) : Literal (MultipedeVertex adj × MultipedeVertex adj) :=
      let j := eW'.symm ⟨u.1, hu⟩
      (r' (j, x j), false)
    have hlitOf_mem : ∀ (u : Nv) (hu : u.1 ≠ ω),
        litOf u hu ∈ embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) := by
      intro u hu
      rw [mem_embedClause]
      refine ⟨((eW'.symm ⟨u.1, hu⟩, x (eW'.symm ⟨u.1, hu⟩)), false), ?_, rfl⟩
      rw [mem_rowClause]
      refine ⟨eW'.symm ⟨u.1, hu⟩, ?_, rfl⟩
      rw [mem_vecSupport]
      simp [mpMatrix, v, u.2]
    have hlitOf_t3 : ∀ (S : EvenSubset Nv) (u : Nv) (hu : u.1 ≠ ω), u ∈ symmDiff S.1 B →
        ({(((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _),
          litOf u hu} : SetClause _) ∈ F_i := by
      intro S u hu huDiff
      let j := eW'.symm ⟨u.1, hu⟩
      have huB : u ∈ B ↔ x j = 1 := by simp [B, hu, j]
      have h1 : ¬ (mpGa adj ω).graph.Adj (.m v (.empty _)) (.a u.1) := by simp [mpGa]
      by_cases hxj : x j = 0
      · have huNotB : u ∉ B := by rw [huB, hxj]; exact zero_ne_one
        have huS : u ∈ S.1 := by
          rcases Finset.mem_symmDiff.1 huDiff with ⟨hS, _⟩ | ⟨hB, _⟩
          · exact hS
          · exact (huNotB hB).elim
        have h2 : (mpGb adj ω).graph.Adj (.m v S) (.a u.1) := by simp [mpGb, u.2, huS]
        have hlit_eq : litOf u hu = ((.a u.1, .a u.1), false) := by
          simp [litOf, r', mpVarEmb, j, hxj]
        rw [hlit_eq]
        refine hmidT3_mem S u.1 false ?_ (fun h => (hu h).elim)
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [decide_eq_false h1, decide_eq_true h2]
        decide
      · have hxj1 : x j = 1 := by
          generalize x j = z at hxj
          fin_cases z
          · exact (hxj rfl).elim
          · rfl
        have huInB : u ∈ B := huB.2 hxj1
        have huNotS : u ∉ S.1 := by
          rcases Finset.mem_symmDiff.1 huDiff with ⟨_, hnotB⟩ | ⟨_, hnotS⟩
          · exact (hnotB huInB).elim
          · exact hnotS
        have h2 : (mpGb adj ω).graph.Adj (.m v S) (.b u.1) := by simp [mpGb, u.2, huNotS]
        have hlit_eq : litOf u hu = ((.a u.1, .b u.1), false) := by
          simp [litOf, r', mpVarEmb, j, hxj1]
        rw [hlit_eq]
        refine hmidT3_mem S u.1 true ?_ (fun _ => rfl)
        simp only [↓reduceIte]
        rw [decide_eq_false h1, decide_eq_true h2]
        decide
    have hchoose_R : ∀ S : EvenSubset Nv,
        ∃ cR : SetClause (MultipedeVertex adj × MultipedeVertex adj),
          cR ⊆ embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) ∧
          insert (((MultipedeVertex.m v (.empty _), MultipedeVertex.m v S), false) : Literal _)
            cR ∈ F_i ∪ ls_pre.toFinset ∧
          (∀ (u : Nv) (hu : u.1 ≠ ω), S = S_of u → litOf u hu ∈ cR) := by
      intro S
      by_cases hexu : ∃ u : Nv, u.1 ≠ ω ∧ S = S_of u
      · obtain ⟨u, hu, hSu⟩ := hexu
        have huDiff : u ∈ symmDiff S.1 B := by
          rw [hSu]
          change u ∈ symmDiff (symmDiff B {u}) B
          rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
          exact Finset.mem_singleton_self u
        refine ⟨{litOf u hu}, Finset.singleton_subset_iff.2 (hlitOf_mem u hu),
          Finset.mem_union_left _ (hlitOf_t3 S u hu huDiff), ?_⟩
        intro u' hu' hSu'
        have hsing : ({u} : Finset Nv) = {u'} := by
          have heq : symmDiff B {u} = symmDiff B {u'} :=
            congrArg Subtype.val (hSu.symm.trans hSu')
          calc ({u} : Finset Nv) = symmDiff B (symmDiff B {u}) :=
                (symmDiff_symmDiff_cancel_left B {u}).symm
            _ = symmDiff B (symmDiff B {u'}) := by rw [heq]
            _ = {u'} := symmDiff_symmDiff_cancel_left B {u'}
        have huu' : u' = u := Finset.singleton_injective hsing.symm
        subst huu'
        exact Finset.mem_singleton_self _
      · by_cases hbad : ∃ hvω : adj v ω, ⟨ω, hvω⟩ ∉ S.1
        · obtain ⟨hvω, hnotS⟩ := hbad
          refine ⟨∅, Finset.empty_subset _, ?_, fun u hu hSu => (hexu ⟨u, hu, hSu⟩).elim⟩
          rcases hcov_pre hvω S hnotS with hmem | hls
          · exact Finset.mem_union_left _ hmem
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 hls)
        · obtain ⟨u, huDiff⟩ := hdiff_ne S
          have hu_ne : u.1 ≠ ω := by
            intro huω
            have hvω : adj v ω := huω ▸ u.2
            have hu_eq : u = ⟨ω, hvω⟩ := Subtype.ext huω
            have hωS : ⟨ω, hvω⟩ ∈ S.1 := by
              by_contra hnot
              exact hbad ⟨hvω, hnot⟩
            have hωB : ⟨ω, hvω⟩ ∈ B := by simp [B]
            rw [hu_eq] at huDiff
            rcases Finset.mem_symmDiff.1 huDiff with ⟨_, hnotB⟩ | ⟨_, hnotS⟩
            · exact hnotB hωB
            · exact hnotS hωS
          exact ⟨{litOf u hu_ne}, Finset.singleton_subset_iff.2 (hlitOf_mem u hu_ne),
            Finset.mem_union_left _ (hlitOf_t3 S u hu_ne huDiff),
            fun u' hu' hSu' => (hexu ⟨u', hu', hSu'⟩).elim⟩
    choose R hR_sub hR_mem hR_cover using hchoose_R
    have hbiUnion_eq : (Finset.univ : Finset (EvenSubset Nv)).biUnion R =
        embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) := by
      ext l
      constructor
      · intro hl
        obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 hl
        exact hR_sub S hS
      · intro hl
        obtain ⟨l₀, hl₀, rfl⟩ := (mem_embedClause r' _ l).1 hl
        obtain ⟨j, hj, rfl⟩ := (mem_rowClause _ _ _).1 hl₀
        have hadj_j : adj v (eW' j).1 := by
          rw [mem_vecSupport] at hj
          by_contra hnot
          exact hj (by simp [mpMatrix, v, hnot])
        let u : Nv := ⟨(eW' j).1, hadj_j⟩
        have hu_ne : u.1 ≠ ω := (eW' j).2
        have hlit_eq : litOf u hu_ne = (r' (j, x j), false) := by
          have hj_eq : eW'.symm ⟨u.1, hu_ne⟩ = j := by
            apply eW'.injective
            exact Subtype.ext (by simp [u])
          simp [litOf, hj_eq]
        rw [← hlit_eq]
        exact Finset.mem_biUnion.2 ⟨S_of u, Finset.mem_univ _, hR_cover (S_of u) u hu_ne rfl⟩
    let varMap : EvenSubset Nv → MultipedeVertex adj × MultipedeVertex adj :=
      fun S => (.m v (.empty _), .m v S)
    have hder := resDerivesIn_biUnion_elim (A := F_i ∪ ls_pre.toFinset)
      (S := (Finset.univ : Finset (EvenSubset Nv))) varMap R
      (by
        intro s₁ _ s₂ _ h
        have hm := congrArg Prod.snd h
        simp only [varMap, MultipedeVertex.m.injEq, heq_eq_eq, true_and] at hm
        exact hm)
      (by
        intro s _ t _ b hb
        have h1 := hR_sub s hb
        obtain ⟨l₀, -, heq⟩ := (mem_embedClause r' _ _).1 h1
        have hfirst := congrArg (fun l => l.1.1) heq
        simp only [varMap, r', mpVarEmb] at hfirst
        cases hfirst)
      (Finset.mem_union_left _ hmidT1)
      (fun s _ => hR_mem s)
    rw [hbiUnion_eq] at hder
    obtain ⟨ls_x, hls_x, hlen_x, hcov_x⟩ := (resDerivesIn_iff _ _ _).1 hder
    exact ⟨ls_x, hls_x, by simpa [Ev] using hlen_x, hcov_x _ (Finset.mem_singleton_self _)⟩
  choose ls_x_of hls_x_of hlen_x_of hcov_x_of using hclause_der
  have hconcat_x : ∀ (U : Finset (Fin n' → ZMod 2)),
      U ⊆ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) →
      ∃ lsU, IsResDerivation (F_i ∪ ls_pre.toFinset) lsU ∧ lsU.length ≤ U.card * Ev ∧
        ∀ x ∈ U, (embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) ∈ F_i ∪ ls_pre.toFinset ∨
          embedClause r' (rowClause (mpMatrix adj ω eV eW' i) x) ∈ lsU) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], .nil, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert x U' hxNot ihU =>
      intro hUsub
      have hxP : x ∈ unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i) :=
        hUsub (Finset.mem_insert_self x U')
      obtain ⟨lsU, hlsU, hlenU, hcovU⟩ := ihU ((Finset.subset_insert x U').trans hUsub)
      refine ⟨ls_x_of x hxP ++ lsU, hlsU.append (hls_x_of x hxP), ?_, ?_⟩
      · rw [List.length_append, Finset.card_insert_of_notMem hxNot, add_mul, one_mul]
        have := hlen_x_of x hxP
        omega
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact (hcov_x_of y hxP).imp id (List.mem_append_left lsU)
        · exact (hcovU y hy').imp id (List.mem_append_right (ls_x_of x hxP))
  obtain ⟨lsU, hlsU, hlenU, hcovU⟩ := hconcat_x _ (Finset.Subset.refl _)
  -- Bound `(unsatVectors (M' i) (b' i)).card ≤ Ev`
  have hunsat_le : (unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)).card ≤ Ev :=
    mp_card_unsat_le adj ω eV eW' i
  have hcomp : IsResDerivation F_i (lsU ++ ls_pre) := by
    clear hlenU hcovU hunsat_le
    induction hlsU with
    | nil => exact hls_pre
    | @resolvent ls' c₁ c₂ l _ hc₁ hc₂ hl₁ hl₂ ih =>
      have lift : ∀ c, (c ∈ F_i ∪ ls_pre.toFinset ∨ c ∈ ls') → (c ∈ F_i ∨ c ∈ ls' ++ ls_pre) := by
        intro c hc
        rcases hc with hU | hls'
        · rcases Finset.mem_union.1 hU with hF | hpre
          · exact Or.inl hF
          · exact Or.inr (List.mem_append_right _ (List.mem_toFinset.1 hpre))
        · exact Or.inr (List.mem_append_left ls_pre hls')
      exact ih.resolvent l (lift c₁ hc₁) (lift c₂ hc₂) hl₁ hl₂
  refine ⟨lsU ++ ls_pre, hcomp, ?_, ?_⟩
  · change (lsU ++ ls_pre).length ≤ 2 * Ev ^ 2
    rw [List.length_append]
    have hsq : Ev + Ev * Ev ≤ 2 * Ev ^ 2 := by
      have : Ev ≤ Ev * Ev := Nat.le_mul_self Ev
      rw [sq]
      omega
    have hmul : (unsatVectors (mpMatrix adj ω eV eW' i) (mpRhs adj ω eV i)).card * Ev ≤ Ev * Ev :=
      Nat.mul_le_mul_right Ev hunsat_le
    omega
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := (mem_embedClauseSet r' _ c).1 hc
    obtain ⟨x, hxP, rfl⟩ := (mem_rowFormula _ _ _).1 hc₀
    rcases hcovU x hxP with hU | hls
    · rcases Finset.mem_union.1 hU with hF | hpre
      · exact Or.inl hF
      · exact Or.inr (List.mem_append_right _ (List.mem_toFinset.1 hpre))
    · exact Or.inr (List.mem_append_left ls_pre hls)

end MultipedeSetup

/-! ### Theorem 26 (Section 5) -/

/-- **Theorem 26**: for any finite bipartite graph `(V, W, adj)` whose multipede `MP(G)` is
asymmetric and any vertex `ω : W`, the graph-isomorphism CNF formula
`F(MP(G)_{a_ω}, MP(G)_{b_ω})` admits a linear-sized SRC-II refutation (explicitly, of length at
most `8 * |F(MP(G)_{a_ω}, MP(G)_{b_ω})|`). (Connectedness of the bipartite graph is not required;
asymmetry of `MP(G)` already ensures the inhomogeneous mod-2 system is unsatisfiable.) -/
theorem theorem_26 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (adj : V → W → Prop) [DecidableRel adj]
    (hasym : IsAsymmetric (multipedeGraph adj)) (ω : W) :
    SRCIIDerivesIn
      (isoFormula (individualize (multipedeGraph adj) (.a ω))
        (individualize (multipedeGraph adj) (.b ω)))
      (8 * (isoFormula (individualize (multipedeGraph adj) (.a ω))
        (individualize (multipedeGraph adj) (.b ω))).card) {∅} := by
  classical
  let m := Fintype.card V
  let W' := { w : W // w ≠ ω }
  let n' := Fintype.card W'
  let eV : Fin m ≃ V := (Fintype.equivFin V).symm
  let eW' : Fin n' ≃ W' := (Fintype.equivFin W').symm
  let M' := mpMatrix adj ω eV eW'
  let b' := mpRhs adj ω eV
  let r' := mpVarEmb adj ω eW'
  let F0_sub := mpF0Sub adj ω eV eW'
  have hF0_sub_mono : ∀ {I₁ I₂ : Finset (Fin m)}, I₁ ⊆ I₂ → F0_sub I₁ ⊆ F0_sub I₂ :=
    fun h => Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ h)
  have hF0_sub_le : ∀ I : Finset (Fin m), F0_sub I ⊆ mpF0 adj ω := by
    intro I c hc
    rcases Finset.mem_union.1 hc with hbase | hbi
    · rcases Finset.mem_insert.1 hbase with rfl | hfoot
      · exact mpF0_omega_unit_mem adj ω
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hfoot
        exact mpF0_foot_type1_mem adj ω (eW' j).2
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hbi
      rcases Finset.mem_insert.1 hi with rfl | ht3
      · exact isoType1Clause_mem_isoFormula (mpGa adj ω) (mpGb adj ω) (.m (eV i) (.empty _))
      · obtain ⟨⟨S, w, b⟩, hflt, rfl⟩ := Finset.mem_image.1 ht3
        obtain ⟨-, hadj_ne, hωb⟩ := Finset.mem_filter.1 hflt
        refine type3_mem_isoFormula (mpGa adj ω) (mpGb adj ω) (by simp)
          (by cases b <;> simp) (by simp [mpGa, mpGb]) ?_ hadj_ne
        by_cases hw : w = ω
        · subst hw
          have hb : b = true := hωb rfl
          simp [mpGa, mpGb, hb]
        · cases b <;> simp [mpGa, mpGb, hw]
  have hval_sub : ∀ I : Finset (Fin m), embedClauseSet r' (valFormula n' 2) ⊆ F0_sub I := by
    intro I c hc
    obtain ⟨c₀, hc₀, rfl⟩ := (mem_embedClauseSet r' _ c).1 hc
    obtain ⟨j, rfl⟩ := (mem_valFormula c₀).1 hc₀
    refine Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩))
    ext l
    rw [mem_embedClause]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨((j, 0), true), ⟨0, rfl⟩, by simp [r', mpVarEmb]⟩
      · exact ⟨((j, 1), true), ⟨1, rfl⟩, by simp [r', mpVarEmb]⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      rcases zmod_two_cases k with rfl | rfl
      · exact Or.inl (by simp [r', mpVarEmb_apply])
      · exact Or.inr (by simp [r', mpVarEmb_apply, one_ne_zero])
  have hunsat : ¬ ∃ x : Fin n' → ZMod 2, M' *ᵥ x = b' := by
    rintro ⟨x, hx⟩
    let y : W → ZMod 2 := fun w => if hw : w = ω then 1 else x (eW'.symm ⟨w, hw⟩)
    have hMy : bipartiteMatrix adj *ᵥ y = 0 := by
      ext v
      have hrow := congrFun hx (eV.symm v)
      simp only [Matrix.mulVec, dotProduct, M', b', mpMatrix, mpRhs, Matrix.of_apply,
        Equiv.apply_symm_apply] at hrow
      simp only [Matrix.mulVec, dotProduct, bipartiteMatrix_apply, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω)]
      have hω_term : (if adj v ω then (1 : ZMod 2) else 0) * y ω =
          if adj v ω then 1 else 0 := by
        simp [y]
      have hrest : ∑ w ∈ Finset.univ.erase ω, (if adj v w then (1 : ZMod 2) else 0) * y w =
          ∑ j : Fin n', (if adj v (eW' j).1 then (1 : ZMod 2) else 0) * x j := by
        refine Finset.sum_bij (fun w hw => eW'.symm ⟨w, (Finset.mem_erase.1 hw).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro w₁ _ w₂ _ h
          exact congrArg Subtype.val (eW'.symm.injective h)
        · intro j _
          exact ⟨(eW' j).1, Finset.mem_erase.2 ⟨(eW' j).2, Finset.mem_univ _⟩, by simp⟩
        · intro w hw
          have hne : w ≠ ω := (Finset.mem_erase.1 hw).1
          simp only [Equiv.apply_symm_apply, y, dite_eq_right hne]
      rw [hω_term, hrest, hrow]
      split_ifs <;> decide
    have hy0 : y = 0 := (multipede_asymmetric_iff adj).1 hasym y hMy
    have hyω : y ω = 0 := congrFun hy0 ω
    simp [y] at hyω
  obtain ⟨w_cert, hwA, hwb⟩ := lemma_16 M' b' hunsat
  choose ls_row hls_row hlen_row hcov_row using mp_row_prep adj ω eV eW'
  let S_prep (I : Finset (Fin m)) : List (SetClause (MultipedeVertex adj × MultipedeVertex adj)) :=
    ((List.finRange m).filter (fun i => decide (i ∈ I))).flatMap ls_row
  have hS_prep_sublist : ∀ {I₁ I₂ : Finset (Fin m)}, I₁ ⊆ I₂ → (S_prep I₁).Sublist (S_prep I₂) := by
    intro I₁ I₂ hsub
    exact sublist_flatMap ls_row (sublist_filter_of_imp _ _ (fun a ha =>
      decide_eq_true (hsub (of_decide_eq_true ha))) (List.finRange m))
  have hS_prep_der : ∀ I : Finset (Fin m), IsResDerivation (F0_sub I) (S_prep I) := by
    intro I
    have haux : ∀ L : List (Fin m), (∀ i ∈ L, i ∈ I) →
        IsResDerivation (F0_sub I) (L.flatMap ls_row) := by
      intro L
      induction L with
      | nil => intro _; exact .nil
      | cons i L' ih =>
        intro hmem
        rw [List.flatMap_cons]
        have hiI : i ∈ I := hmem i (List.mem_cons_self ..)
        have h1 : IsResDerivation (F0_sub I) (ls_row i) :=
          (hls_row i).mono (hF0_sub_mono (Finset.singleton_subset_iff.2 hiI))
        have h2 : IsResDerivation (F0_sub I) (L'.flatMap ls_row) :=
          ih (fun j hj => hmem j (List.mem_cons_of_mem i hj))
        exact h2.append h1
    exact haux _ (fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2)
  have hS_prep_cover : ∀ (I : Finset (Fin m)) (c : SetClause (LinVar n' 2)),
      c ∈ subSysFormula M' b' I ∪ valFormula n' 2 →
      embedClause r' c ∈ F0_sub I ∨ embedClause r' c ∈ S_prep I := by
    intro I c hc
    rcases Finset.mem_union.1 hc with hS | hV
    · obtain ⟨i, hiI, hci⟩ := (mem_subSysFormula M' b' I c).1 hS
      rcases hcov_row i (embedClause r' c) ((apply_mem_embedClauseSet r' _ _).2 hci) with hF | hls
      · exact Or.inl (hF0_sub_mono (Finset.singleton_subset_iff.2 hiI) hF)
      · refine Or.inr (List.mem_flatMap.2 ⟨i, ?_, hls⟩)
        exact List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true hiI⟩
    · exact Or.inl (hval_sub I ((apply_mem_embedClauseSet r' _ _).2 hV))
  have hS_prep_len : ∀ I : Finset (Fin m), (S_prep I).length ≤
      ∑ i ∈ I, 2 * (Fintype.card (EvenSubset { w : W // adj (eV i) w })) ^ 2 := by
    intro I
    have haux : ∀ L : List (Fin m), L.Nodup →
        (L.flatMap ls_row).length ≤
          ∑ i ∈ L.toFinset, 2 * (Fintype.card (EvenSubset { w : W // adj (eV i) w })) ^ 2 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons i L' ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.length_append, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
        have h1 := hlen_row i
        have h2 := ih hnd.2
        omega
    have hnd : ((List.finRange m).filter (fun i => decide (i ∈ I))).Nodup :=
      (List.nodup_finRange m).filter _
    have htoFin : ((List.finRange m).filter (fun i => decide (i ∈ I))).toFinset = I := by
      ext i
      simp
    simpa [S_prep, htoFin] using haux _ hnd
  have hlift : ∀ {I : Finset (Fin m)} {ls : List (SetClause (LinVar n' 2))},
      IsTransSRCII M' b' I ls →
      IsSRCII (F0_sub I) (ls.map (embedClause r') ++ S_prep I) := by
    intro I ls hder
    induction hder with
    | nil =>
      simpa using isSRCII_of_isResDerivation (hS_prep_der _)
    | @resolvent I ls c₁ c₂ l _ h₁ h₂ hl₁ hl₂ ih =>
      have lift_mem : ∀ c, (c ∈ subSysFormula M' b' I ∪ valFormula n' 2 ∨ c ∈ ls) →
          embedClause r' c ∈ F0_sub I ∨
            embedClause r' c ∈ ls.map (embedClause r') ++ S_prep I := by
        intro c hc
        rcases hc with hA | hls
        · exact (hS_prep_cover I c hA).imp id (List.mem_append_right _)
        · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem hls))
      have hres_eq := embedClause_resolvent r' c₁ c₂ l
      have hl₁' : (r' l.1, l.2) ∈ embedClause r' c₁ :=
        (mem_embedClause r' c₁ _).2 ⟨l, hl₁, rfl⟩
      have hl₂' : Std.Sat.Literal.negate (r' l.1, l.2) ∈ embedClause r' c₂ :=
        (mem_embedClause r' c₂ _).2 ⟨l.negate, hl₂, by rcases l with ⟨v, b⟩; rfl⟩
      rw [List.map_cons, List.cons_append, hres_eq]
      exact ih.resolvent (r' l.1, l.2) (lift_mem c₁ h₁) (lift_mem c₂ h₂) hl₁' hl₂'
    | @transSymm I I' ls ls' c d _ hsub hsubseq _ hc hd ih ih' =>
      obtain ⟨ψ, hψ_sym, hψ_comm⟩ := mp_trans_symm adj ω eV eW' I' d hd
      have hsubseq_all : (ls'.map (embedClause r') ++ S_prep I').Sublist
          (ls.map (embedClause r') ++ S_prep I) :=
        (hsubseq.map (embedClause r')).append (hS_prep_sublist hsub)
      have hc' : embedClause r' c ∈ F0_sub I' ∨
          embedClause r' c ∈ ls'.map (embedClause r') ++ S_prep I' := by
        rcases hc with hA | hls'
        · exact (hS_prep_cover I' c hA).imp id (List.mem_append_right _)
        · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem hls'))
      have hsym_sub : ψ.mapClauseSet (F0_sub I') ⊆ F0_sub I :=
        ((LiteralRenaming.isSymmetry_iff _ _).1 hψ_sym).trans (hF0_sub_mono hsub)
      rw [List.map_cons, List.cons_append, ← hψ_comm c]
      exact ih.localSymm ψ (hF0_sub_mono hsub) hsubseq_all ih' hc' hsym_sub
  have hmem_empty : ({∅} : ClauseSet (LinVar n' 2)) ⊆
      rowFormula (w_cert ᵥ* M') (w_cert ⬝ᵥ b') := by
    rw [hwA, hwb, rowFormula_zero_ne one_ne_zero]
  obtain ⟨ls_t, hls_t, hlen_t, hcov_t⟩ :=
    (transSRCIIWeakIn_iff _ _ _ _ _).1
      (theorem_24_mod2_heterogeneous M' b' w_cert {∅} hmem_empty)
  obtain ⟨c₀, hc₀, hc₀sub⟩ := hcov_t ∅ (Finset.mem_singleton_self ∅)
  have hc₀eq : c₀ = ∅ := Finset.subset_empty.1 hc₀sub
  subst hc₀eq
  let I := vecSupport w_cert
  have hder_F0 : IsSRCII (mpF0 adj ω) (ls_t.map (embedClause r') ++ S_prep I) :=
    (hlift hls_t).mono (hF0_sub_le I)
  have hempty_in : (∅ : SetClause (MultipedeVertex adj × MultipedeVertex adj)) ∈ mpF0 adj ω ∨
      ∅ ∈ ls_t.map (embedClause r') ++ S_prep I := by
    rcases hc₀ with hA | hls
    · have h := hS_prep_cover I ∅ hA
      rw [embedClause_empty] at h
      exact h.imp (fun hm => hF0_sub_le I hm) (List.mem_append_right _)
    · exact Or.inr (List.mem_append_left _ (by
        rw [← embedClause_empty r']
        exact List.mem_map_of_mem hls))
  rw [srciiDerivesIn_iff]
  refine ⟨ls_t.map (embedClause r') ++ S_prep I, hder_F0, ?_, ?_⟩
  · have hpow_le : ∀ i : Fin m,
        2 ^ (vecSupport (M' i)).card ≤
          2 * Fintype.card (EvenSubset { w : W // adj (eV i) w }) := by
      intro i
      let Nv := { w : W // adj (eV i) w }
      have hsupp_le : (vecSupport (M' i)).card ≤ Fintype.card Nv := by
        let emb : { j // j ∈ vecSupport (M' i) } ↪ Nv :=
          { toFun := fun j => ⟨(eW' j.1).1, by
              have hj := (mem_vecSupport _ _).1 j.2
              by_contra hnot
              exact hj (by simp [M', mpMatrix, hnot])⟩
            inj' := fun j₁ j₂ h => by
              have hv : (eW' j₁.1).1 = (eW' j₂.1).1 := congrArg (fun u : Nv => u.1) h
              exact Subtype.ext (eW'.injective (Subtype.ext hv)) }
        calc (vecSupport (M' i)).card = Fintype.card { j // j ∈ vecSupport (M' i) } :=
              (Fintype.card_coe _).symm
          _ ≤ Fintype.card Nv := Fintype.card_le_of_injective emb emb.injective
      by_cases h0 : Fintype.card Nv = 0
      · have hsz0 : (vecSupport (M' i)).card = 0 := by omega
        have hpos : 1 ≤ Fintype.card (EvenSubset Nv) :=
          Fintype.card_pos_iff.2 ⟨EvenSubset.empty _⟩
        change 2 ^ (vecSupport (M' i)).card ≤ 2 * Fintype.card (EvenSubset Nv)
        rw [hsz0]
        omega
      · have : Nonempty Nv := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h0)
        have hc : Fintype.card (EvenSubset Nv) = 2 ^ (Fintype.card Nv - 1) :=
          card_evenSubset (N := Nv)
        rw [hc]
        have hpow : 2 ^ (vecSupport (M' i)).card ≤ 2 ^ Fintype.card Nv :=
          Nat.pow_le_pow_right (by omega) hsupp_le
        have h2 : 2 ^ Fintype.card Nv = 2 * 2 ^ (Fintype.card Nv - 1) := by
          cases hN : Fintype.card Nv with
          | zero => exact (h0 hN).elim
          | succ k => simp [pow_succ']
        omega
    have hsum1 : 3 * ∑ i ∈ I, 2 ^ (vecSupport (M' i)).card ≤
        6 * ∑ v : V, (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2 := by
      calc 3 * ∑ i ∈ I, 2 ^ (vecSupport (M' i)).card
          ≤ 3 * ∑ i : Fin m, 2 ^ (vecSupport (M' i)).card :=
            Nat.mul_le_mul_left 3 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        _ ≤ 3 * ∑ i : Fin m, 2 * Fintype.card (EvenSubset { w : W // adj (eV i) w }) :=
            Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun i _ => hpow_le i)
        _ = 6 * ∑ i : Fin m, Fintype.card (EvenSubset { w : W // adj (eV i) w }) := by
            rw [← Finset.mul_sum]; ring
        _ = 6 * ∑ v : V, Fintype.card (EvenSubset { w : W // adj v w }) := by
            congr 1
            exact Equiv.sum_comp eV (fun v => Fintype.card (EvenSubset { w : W // adj v w }))
        _ ≤ 6 * ∑ v : V, (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2 := by
            refine Nat.mul_le_mul_left 6 (Finset.sum_le_sum fun v _ => ?_)
            rw [sq]
            exact Nat.le_mul_self _
    have hsum2 : (S_prep I).length ≤
        2 * ∑ v : V, (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2 := by
      calc (S_prep I).length
          ≤ ∑ i ∈ I, 2 * (Fintype.card (EvenSubset { w : W // adj (eV i) w })) ^ 2 :=
            hS_prep_len I
        _ ≤ ∑ i : Fin m, 2 * (Fintype.card (EvenSubset { w : W // adj (eV i) w })) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * ∑ i : Fin m, (Fintype.card (EvenSubset { w : W // adj (eV i) w })) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 2 * ∑ v : V, (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2 := by
            congr 1
            exact Equiv.sum_comp eV (fun v => (Fintype.card (EvenSubset { w : W // adj v w })) ^ 2)
    have hcard_F0 := card_mpF0_lower_bound adj ω
    rw [List.length_append, List.length_map]
    rw [Finset.card_singleton] at hlen_t
    change ls_t.length ≤ 3 * ∑ i ∈ I, 2 ^ (vecSupport (M' i)).card + 1 at hlen_t
    dsimp only [mpF0, mpGa, mpGb] at hcard_F0
    omega
  · intro c hc
    rw [Finset.mem_singleton.1 hc]
    exact hempty_in

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Unconditional non-degenerate joint non-vacuity witness for **Theorem 26**:
the connected 2+2 bipartite path `v₀ — w₀ — v₁ — w₁` has invertible `2 × 2` adjacency matrix
`[[1, 0], [1, 1]]` over `𝔽₂`, so its multipede `MP(G)` is asymmetric with a nontrivial degree-2
gadget at `v₁`, and `F(MP(G)_{a_{w₀}}, MP(G)_{b_{w₀}})` admits a linear-sized SRC-II refutation. -/
theorem theorem_26_path_witness :
    let adj : Fin 2 → Fin 2 → Prop := fun v w => v = 0 ∧ w = 0 ∨ v = 1
    (bipartiteSimpleGraph adj).Connected ∧
      IsAsymmetric (multipedeGraph adj) ∧
      SRCIIDerivesIn
        (isoFormula (individualize (multipedeGraph adj) (.a (0 : Fin 2)))
          (individualize (multipedeGraph adj) (.b (0 : Fin 2))))
        (8 * (isoFormula (individualize (multipedeGraph adj) (.a (0 : Fin 2)))
          (individualize (multipedeGraph adj) (.b (0 : Fin 2)))).card) {∅} := by
  let adj : Fin 2 → Fin 2 → Prop := fun v w => v = 0 ∧ w = 0 ∨ v = 1
  have hconn : (bipartiteSimpleGraph adj).Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hto : ∀ z : Fin 2 ⊕ Fin 2, (bipartiteSimpleGraph adj).Reachable (.inr 0) z := by
      intro z
      rcases z with v | w
      · fin_cases v
        · exact SimpleGraph.Adj.reachable (by simp [adj])
        · exact SimpleGraph.Adj.reachable (by simp [adj])
      · fin_cases w
        · exact SimpleGraph.Reachable.refl _
        · have h1 : (bipartiteSimpleGraph adj).Adj (.inr 0) (.inl 1) := by simp [adj]
          have h2 : (bipartiteSimpleGraph adj).Adj (.inl 1) (.inr 1) := by simp [adj]
          exact h1.reachable.trans h2.reachable
    exact (hto x).symm.trans (hto y)
  have hasym : IsAsymmetric (multipedeGraph adj) := by
    rw [multipede_asymmetric_iff]
    intro y hy
    have h0 : y 0 = 0 := by
      have h := congrFun hy 0
      simpa [Matrix.mulVec, dotProduct, adj, Fin.sum_univ_two] using h
    have h1 : y 0 + y 1 = 0 := by
      have h := congrFun hy 1
      simpa [Matrix.mulVec, dotProduct, adj, Fin.sum_univ_two] using h
    ext w
    fin_cases w
    · exact h0
    · rw [h0, zero_add] at h1
      exact h1
  exact ⟨hconn, hasym, theorem_26 adj hasym 0⟩

/-- Unconditional non-degenerate joint non-vacuity witness for **Theorem 1** and
**Corollary 25** over `𝔽₃`: the 3-equation, 2-variable, width-2 linear system
`x₀ + x₁ = 0`, `x₀ + 2 x₁ = 0`, `x₀ = 1` over `𝔽₃` is inconsistent and admits a polynomial-length
SRC-II refutation. -/
theorem theorem_1_f3_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let A : Matrix (Fin 3) (Fin 2) (ZMod 3) := ![![1, 1], ![1, 2], ![1, 0]]
    let b : Fin 3 → ZMod 3 := ![0, 0, 1]
    (∀ i : Fin 3, (vecSupport (A i)).card ≤ 2) ∧
      (¬ ∃ x : Fin 2 → ZMod 3, A *ᵥ x = b) ∧
      SRCIIDerivesIn (sysFormula A b ∪ valFormula 2 3) (3 * 3 ^ (2 + 1) * 3 ^ 3 + 1) {∅} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A : Matrix (Fin 3) (Fin 2) (ZMod 3) := ![![1, 1], ![1, 2], ![1, 0]]
  let b : Fin 3 → ZMod 3 := ![0, 0, 1]
  have hwidth : ∀ i : Fin 3, (vecSupport (A i)).card ≤ 2 := fun i =>
    (Finset.card_le_univ _).trans (by simp)
  have hunsat : ¬ ∃ x : Fin 2 → ZMod 3, A *ᵥ x = b := by
    rintro ⟨x, hx⟩
    have h0 : x 0 + x 1 = 0 := by
      have h := congrFun hx 0
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have h1 : x 0 + 2 * x 1 = 0 := by
      have h := congrFun hx 1
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have h2 : x 0 = 1 := by
      have h := congrFun hx 2
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    rw [h2] at h0 h1
    generalize x 1 = z at h0 h1
    fin_cases z
    · exact (by decide : (1 : ZMod 3) + 0 ≠ 0) h0
    · exact (by decide : (1 : ZMod 3) + 1 ≠ 0) h0
    · exact (by decide : (1 : ZMod 3) + 2 * 2 ≠ 0) h1
  exact ⟨hwidth, hunsat, theorem_1 A b hwidth hunsat⟩

end Papers.lipics_stacs_2021_58
