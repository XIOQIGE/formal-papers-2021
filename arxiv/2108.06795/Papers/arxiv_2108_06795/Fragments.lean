module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Fragments in Symmetric Configurations with Block Size 3

Formalization in Lean with standard axioms of the introductory foundations, two-block and
three-block fragment classifications, Levi graph six-cycle correspondence, and exact fragment
counting formulae for symmetric configurations $v_3$ from Section 1 of Erskine, Griggs, and
Širáň, *"Fragments in symmetric configurations with block size 3"* (`arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.IsConnectedSymmetricConfig`,
  `Papers.arxiv_2108_06795.Decomposable`,
  `Papers.arxiv_2108_06795.indecomposable_iff_connected_leviGraph`,
  `Papers.arxiv_2108_06795.pointIncidenceGraph`,
  `Papers.arxiv_2108_06795.isRegularOfDegree_pointIncidenceGraph`,
  `Papers.arxiv_2108_06795.connected_leviGraph_iff_connected_pointIncidenceGraph`,
  `Papers.arxiv_2108_06795.seven_le_card_points`:
  connected symmetric $v_3$ configurations, indecomposability vs Levi connectivity, `6`-regularity
  and connectivity of the point incidence graph, and the lower bound `7 ≤ v`.
- `Papers.arxiv_2108_06795.twoBlockPairFinset`,
  `Papers.arxiv_2108_06795.intersectingPairFinset`,
  `Papers.arxiv_2108_06795.disjointPairFinset`,
  `Papers.arxiv_2108_06795.card_intersectingPairFinset`,
  `Papers.arxiv_2108_06795.two_mul_card_disjointPairFinset`:
  two-block fragment finsets and the constant counts `a₂ = 3v` and `2a₁ = v(v - 7)`.
- `Papers.arxiv_2108_06795.IsFragB1`, `Papers.arxiv_2108_06795.IsFragB2`,
  `Papers.arxiv_2108_06795.IsFragB3`, `Papers.arxiv_2108_06795.IsFragB4`,
  `Papers.arxiv_2108_06795.IsFragB5`, `Papers.arxiv_2108_06795.threeBlockFragment_partition`,
  `Papers.arxiv_2108_06795.coveredPoints`, `Papers.arxiv_2108_06795.fragCountB1`,
  `Papers.arxiv_2108_06795.fragCountB2`, `Papers.arxiv_2108_06795.fragCountB3`,
  `Papers.arxiv_2108_06795.fragCountB4`, `Papers.arxiv_2108_06795.fragCountB5`,
  `Papers.arxiv_2108_06795.triangleCount`,
  `Papers.arxiv_2108_06795.triangleCount_eq_zero_iff_hasNoTriangles`,
  `Papers.arxiv_2108_06795.Iso.fragCountB1_eq`,
  `Papers.arxiv_2108_06795.Iso.triangleCount_eq`:
  the five three-block fragments, partition, covered-point cardinalities, fragment counts, and
  configuration isomorphism invariance.

## Source correspondence

- `Fragments.tex`:
  - Section ``: symmetric configurations $v_3$, indecomposability, Levi graph
    and point incidence graph, one- and two-block fragments, and the five three-block fragments
    $B_1, \dots, B_5$ (Figure ``).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section ConnectedAndIncidenceGraph

variable (P L : Type*) [Membership P L]

/-- A configuration `(P, L)` is a *connected symmetric configuration of block size 3* (`v_3`)
if it is partial linear, `3`-symmetric, and has a connected Levi incidence graph. -/
def IsConnectedSymmetricConfig : Prop :=
  Configuration.PartialLinear P L ∧ Configuration.IsSymmetricConfig P L 3 ∧
    (Configuration.leviGraph P L).Connected

variable {P L}

/-- Definitional unfolding of `IsConnectedSymmetricConfig`. -/
lemma isConnectedSymmetricConfig_def :
    IsConnectedSymmetricConfig P L = (Configuration.PartialLinear P L ∧
      Configuration.IsSymmetricConfig P L 3 ∧ (Configuration.leviGraph P L).Connected) := rfl

/-- Explicit characterization of `IsConnectedSymmetricConfig`. -/
@[simp, grind =] lemma isConnectedSymmetricConfig_iff :
    IsConnectedSymmetricConfig P L ↔ Configuration.PartialLinear P L ∧
      Configuration.IsSymmetricConfig P L 3 ∧ (Configuration.leviGraph P L).Connected := Iff.rfl

lemma IsConnectedSymmetricConfig.partialLinear (h : IsConnectedSymmetricConfig P L) :
    Configuration.PartialLinear P L := h.1

lemma IsConnectedSymmetricConfig.isSymmetricConfig (h : IsConnectedSymmetricConfig P L) :
    Configuration.IsSymmetricConfig P L 3 := h.2.1

lemma IsConnectedSymmetricConfig.connected_leviGraph (h : IsConnectedSymmetricConfig P L) :
    (Configuration.leviGraph P L).Connected := h.2.2

private lemma exists_mem_line_of_symm [Configuration.IsSymmetricConfig P L 3] (p : P) :
    ∃ l : L, p ∈ l := by
  have hpos : 0 < Nat.card {l : L // p ∈ l} := by
    rw [← Configuration.lineCount,
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p]
    decide
  obtain ⟨⟨l, hl⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨l, hl⟩

private lemma exists_mem_point_of_symm [Configuration.IsSymmetricConfig P L 3] (l : L) :
    ∃ p : P, p ∈ l := by
  have hpos : 0 < Nat.card {p : P // p ∈ l} := by
    rw [← Configuration.pointCount,
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l]
    decide
  obtain ⟨⟨p, hp⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨p, hp⟩

lemma IsConnectedSymmetricConfig.nonempty_points (h : IsConnectedSymmetricConfig P L) :
    Nonempty P := by
  have _ := h.isSymmetricConfig
  obtain ⟨p | l⟩ := h.connected_leviGraph.nonempty
  · exact ⟨p⟩
  · obtain ⟨p, _⟩ := exists_mem_point_of_symm (P := P) l
    exact ⟨p⟩

lemma IsConnectedSymmetricConfig.nonempty_lines (h : IsConnectedSymmetricConfig P L) :
    Nonempty L := by
  have _ := h.isSymmetricConfig
  obtain ⟨p⟩ := h.nonempty_points
  obtain ⟨l, _⟩ := exists_mem_line_of_symm (L := L) p
  exact ⟨l⟩

private lemma simpleGraph_iso_connected_iff {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.Connected ↔ G₂.Connected := by
  constructor
  · intro h
    have _ : Nonempty V₂ := ⟨e h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨w⟩ := h.preconnected (e.symm u) (e.symm v)
    simpa using (w.map e.toHom).reachable
  · intro h
    have _ : Nonempty V₁ := ⟨e.symm h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨w⟩ := h.preconnected (e u) (e v)
    simpa using (w.map e.symm.toHom).reachable

lemma Iso.isConnectedSymmetricConfig_iff {P₂ L₂ : Type*} [Membership P₂ L₂]
    (e : Configuration.Iso P L P₂ L₂) :
    IsConnectedSymmetricConfig P L ↔ IsConnectedSymmetricConfig P₂ L₂ :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨@Configuration.Iso.partialLinear _ _ _ _ _ _ e h1,
      e.isSymmetricConfig_iff.mp h2, (simpleGraph_iso_connected_iff e.leviGraphIso).mp h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨@Configuration.Iso.partialLinear _ _ _ _ _ _ e.symm h1,
      e.isSymmetricConfig_iff.mpr h2, (simpleGraph_iso_connected_iff e.leviGraphIso).mpr h3⟩⟩

variable (P L) in
/-- A configuration `(P, L)` is *decomposable* if `P` and `L` admit nontrivial partitions into two
nonempty parts with no incidences across parts. -/
def Decomposable : Prop :=
  ∃ (P₁ P₂ : Set P) (L₁ L₂ : Set L),
    P₁.Nonempty ∧ P₂.Nonempty ∧ L₁.Nonempty ∧ L₂.Nonempty ∧
    (∀ p : P, p ∈ P₁ ↔ p ∉ P₂) ∧
    (∀ l : L, l ∈ L₁ ↔ l ∉ L₂) ∧
    (∀ p : P, ∀ l : L, p ∈ l → (p ∈ P₁ ∧ l ∈ L₁) ∨ (p ∈ P₂ ∧ l ∈ L₂))

/-- Definitional unfolding of `Decomposable`. -/
lemma decomposable_def :
    Decomposable P L = ∃ (P₁ P₂ : Set P) (L₁ L₂ : Set L),
      P₁.Nonempty ∧ P₂.Nonempty ∧ L₁.Nonempty ∧ L₂.Nonempty ∧
      (∀ p : P, p ∈ P₁ ↔ p ∉ P₂) ∧
      (∀ l : L, l ∈ L₁ ↔ l ∉ L₂) ∧
      (∀ p : P, ∀ l : L, p ∈ l → (p ∈ P₁ ∧ l ∈ L₁) ∨ (p ∈ P₂ ∧ l ∈ L₂)) := rfl

/-- Explicit characterization of `Decomposable`. -/
@[simp, grind =] lemma decomposable_iff :
    Decomposable P L ↔ ∃ (P₁ P₂ : Set P) (L₁ L₂ : Set L),
      P₁.Nonempty ∧ P₂.Nonempty ∧ L₁.Nonempty ∧ L₂.Nonempty ∧
      (∀ p : P, p ∈ P₁ ↔ p ∉ P₂) ∧
      (∀ l : L, l ∈ L₁ ↔ l ∉ L₂) ∧
      (∀ p : P, ∀ l : L, p ∈ l → (p ∈ P₁ ∧ l ∈ L₁) ∨ (p ∈ P₂ ∧ l ∈ L₂)) := Iff.rfl

/-- A nonempty symmetric configuration `v_3` is indecomposable if and only if its Levi incidence
graph is connected. -/
theorem indecomposable_iff_connected_leviGraph [Nonempty P]
    [Configuration.IsSymmetricConfig P L 3] :
    ¬ Decomposable P L ↔ (Configuration.leviGraph P L).Connected := by
  constructor
  · intro hndec
    have : Nonempty (P ⊕ L) := ⟨Sum.inl (Classical.arbitrary P)⟩
    by_contra hnc
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnc
    push Not at hnc
    obtain ⟨u⟩ := ‹Nonempty (P ⊕ L)›
    obtain ⟨v, huv⟩ := hnc u
    let R : Set (P ⊕ L) := {w | (Configuration.leviGraph P L).Reachable u w}
    have hR_adj : ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Adj x y → (x ∈ R ↔ y ∈ R) :=
      fun hadj ↦ ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
    have hne1 : ∃ w : P ⊕ L, w ∈ R := ⟨u, SimpleGraph.Reachable.refl u⟩
    have hne2 : ∃ w : P ⊕ L, w ∉ R := ⟨v, huv⟩
    have hP1 : {p : P | Sum.inl p ∈ R}.Nonempty := by
      rcases hne1 with ⟨p | l, hw⟩
      · exact ⟨p, hw⟩
      · obtain ⟨p, hpl⟩ := exists_mem_point_of_symm (P := P) l
        exact ⟨p, (hR_adj (Configuration.leviGraph_adj_inl_inr.mpr hpl)).mpr hw⟩
    have hP2 : {p : P | Sum.inl p ∉ R}.Nonempty := by
      rcases hne2 with ⟨p | l, hw⟩
      · exact ⟨p, hw⟩
      · obtain ⟨p, hpl⟩ := exists_mem_point_of_symm (P := P) l
        exact ⟨p, fun h ↦ hw ((hR_adj (Configuration.leviGraph_adj_inl_inr.mpr hpl)).mp h)⟩
    have hL1 : {l : L | Sum.inr l ∈ R}.Nonempty := by
      rcases hne1 with ⟨p | l, hw⟩
      · obtain ⟨l, hpl⟩ := exists_mem_line_of_symm (L := L) p
        exact ⟨l, (hR_adj (Configuration.leviGraph_adj_inl_inr.mpr hpl)).mp hw⟩
      · exact ⟨l, hw⟩
    have hL2 : {l : L | Sum.inr l ∉ R}.Nonempty := by
      rcases hne2 with ⟨p | l, hw⟩
      · obtain ⟨l, hpl⟩ := exists_mem_line_of_symm (L := L) p
        exact ⟨l, fun h ↦ hw ((hR_adj (Configuration.leviGraph_adj_inl_inr.mpr hpl)).mpr h)⟩
      · exact ⟨l, hw⟩
    refine hndec ⟨{p | Sum.inl p ∈ R}, {p | Sum.inl p ∉ R},
      {l | Sum.inr l ∈ R}, {l | Sum.inr l ∉ R}, hP1, hP2, hL1, hL2,
      fun _ ↦ not_not.symm, fun _ ↦ not_not.symm, fun p l hpl ↦ ?_⟩
    by_cases hp : Sum.inl p ∈ R
    · exact Or.inl ⟨hp, (hR_adj (Configuration.leviGraph_adj_inl_inr.mpr hpl)).mp hp⟩
    · exact Or.inr ⟨hp, fun hl ↦ hp ((hR_adj (Configuration.leviGraph_adj_inl_inr.mpr hpl)).mpr hl)⟩
  · rintro hconn ⟨P₁, P₂, L₁, L₂, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, _, _, hP, hL, hinc⟩
    let Q : P ⊕ L → Prop := Sum.elim (· ∈ P₁) (· ∈ L₁)
    have hQ_adj : ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Adj x y → (Q x ↔ Q y) := by
      rintro (p | l) (q | m) hadj
      · exact False.elim hadj
      · rcases hinc p m hadj with ⟨hp, hm⟩ | ⟨hp, hm⟩
        · exact iff_of_true hp hm
        · exact iff_of_false ((hP p).not.mpr (not_not.mpr hp)) ((hL m).not.mpr (not_not.mpr hm))
      · rcases hinc q l hadj with ⟨hq, hl⟩ | ⟨hq, hl⟩
        · exact iff_of_true hl hq
        · exact iff_of_false ((hL l).not.mpr (not_not.mpr hl)) ((hP q).not.mpr (not_not.mpr hq))
      · exact False.elim hadj
    have hQ_walk : ∀ {x y : P ⊕ L}, (Configuration.leviGraph P L).Walk x y → (Q x ↔ Q y) := by
      intro x y w
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hQ_adj hadj).trans ih
    obtain ⟨w⟩ := hconn.preconnected (Sum.inl p₁) (Sum.inl p₂)
    exact (hP p₂).mp ((hQ_walk w).mp hp₁) hp₂

variable (P L) in
/-- The *point incidence graph* of `(P, L)`: two distinct points are adjacent if and only if they
lie on a common line. -/
def pointIncidenceGraph : SimpleGraph P where
  Adj p₁ p₂ := p₁ ≠ p₂ ∧ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l
  symm := ⟨fun _ _ ⟨hne, l, h₁, h₂⟩ ↦ ⟨hne.symm, l, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

variable (P L) in
/-- Definitional unfolding of `pointIncidenceGraph`. -/
lemma pointIncidenceGraph_def :
    (pointIncidenceGraph P L).Adj = fun p₁ p₂ ↦ p₁ ≠ p₂ ∧ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := rfl

/-- Adjacency characterization in `pointIncidenceGraph P L`. -/
@[simp, grind =] lemma pointIncidenceGraph_adj {p₁ p₂ : P} :
    (pointIncidenceGraph P L).Adj p₁ p₂ ↔ p₁ ≠ p₂ ∧ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := Iff.rfl

variable (P L) in
/-- Decidable adjacency on `pointIncidenceGraph P L`. -/
instance instDecidableRelPointIncidenceGraphAdj [Fintype L] [DecidableEq P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    DecidableRel (pointIncidenceGraph P L).Adj :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁ ≠ p₂ ∧ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l) pointIncidenceGraph_adj.symm

private lemma neighborSigmaExt {p₀ p : P} {l l' : L}
    {hl : p₀ ∈ l} {hl' : p₀ ∈ l'} {hp : p ∈ l} {hp' : p ∈ l'} {hpne : p ≠ p₀}
    (h : l' = l) :
    (⟨⟨l', hl'⟩, ⟨p, hp'⟩, hpne⟩ :
      Σ m : {m : L // p₀ ∈ m}, {x : {q : P // q ∈ m.1} // x.1 ≠ p₀}) =
    ⟨⟨l, hl⟩, ⟨p, hp⟩, hpne⟩ := by
  cases h; rfl

private noncomputable def neighborPointIncidenceEquiv [Configuration.PartialLinear P L] (p₀ : P) :
    (Σ l : {l : L // p₀ ∈ l}, {x : {p : P // p ∈ l.1} // x.1 ≠ p₀}) ≃
      (pointIncidenceGraph P L).neighborSet p₀ where
  toFun x := ⟨x.2.1.1, x.2.2.symm, x.1.1, x.1.2, x.2.1.2⟩
  invFun y := ⟨⟨Classical.choose y.2.2, (Classical.choose_spec y.2.2).1⟩,
    ⟨y.1, (Classical.choose_spec y.2.2).2⟩, y.2.1.symm⟩
  left_inv := by
    rintro ⟨⟨l, hl₀⟩, ⟨p, hpl⟩, hpne⟩
    have hspec := Classical.choose_spec (⟨l, hl₀, hpl⟩ : ∃ l' : L, p₀ ∈ l' ∧ p ∈ l')
    have hleq : Classical.choose (⟨l, hl₀, hpl⟩ : ∃ l' : L, p₀ ∈ l' ∧ p ∈ l') = l :=
      Configuration.PartialLinear.eq_of_ne_point hpne hspec.2 hspec.1 hpl hl₀
    exact neighborSigmaExt hleq
  right_inv := by rintro ⟨p, _, _⟩; rfl

/-- In any partial linear `3`-symmetric configuration `(P, L)` whose point incidence graph is
locally finite, `pointIncidenceGraph P L` is regular of valency `6`. -/
theorem isRegularOfDegree_pointIncidenceGraph [Configuration.PartialLinear P L]
    [hSymm : Configuration.IsSymmetricConfig P L 3] [(pointIncidenceGraph P L).LocallyFinite] :
    (pointIncidenceGraph P L).IsRegularOfDegree 6 := by
  classical
  intro p₀
  let _ : ∀ l : L, Fintype {p : P // p ∈ l} := fun l ↦
    @Fintype.ofFinite _ (hSymm.finite_pointsOn l)
  let _ : Fintype {l : L // p₀ ∈ l} := @Fintype.ofFinite _ (hSymm.finite_linesThrough p₀)
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (neighborPointIncidenceEquiv (P := P) (L := L) p₀),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ l : {l : L // p₀ ∈ l},
      Fintype.card {x : {p : P // p ∈ l.1} // x.1 ≠ p₀} = 2 := by
    intro l
    rw [Fintype.card_subtype_compl fun x : {p : P // p ∈ l.1} ↦ x.1 = p₀]
    have h1 : Fintype.card {x : {p : P // p ∈ l.1} // x.1 = p₀} = 1 := by
      convert Fintype.card_subtype_eq (⟨p₀, l.2⟩ : {p : P // p ∈ l.1}) using 2
      simp [Subtype.ext_iff]
    have h3 : Fintype.card {p : P // p ∈ l.1} = 3 := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
        Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l.1]
    omega
  rw [Finset.sum_congr rfl fun l _ ↦ hfib l, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Configuration.lineCount,
    Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p₀]

private lemma reachable_pointIncidence_of_levi_walk :
    ∀ {p₁ p₂ : P}, (Configuration.leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₂) →
      (pointIncidenceGraph P L).Reachable p₁ p₂
  | p₁, _, .nil => SimpleGraph.Reachable.refl p₁
  | _, _, .cons (v := Sum.inl _) hadj _ => False.elim hadj
  | p₁, _, .cons (v := Sum.inr l) hadj₁ (.cons (v := Sum.inl q) hadj₂ w') => by
      have h1q : (pointIncidenceGraph P L).Reachable p₁ q := by
        by_cases hpq : p₁ = q
        · subst hpq; exact SimpleGraph.Reachable.refl p₁
        · exact SimpleGraph.Adj.reachable ⟨hpq, l, hadj₁, hadj₂⟩
      exact h1q.trans (reachable_pointIncidence_of_levi_walk w')
  | _, _, .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) hadj₂ _) => False.elim hadj₂

private lemma reachable_levi_of_pointIncidence_walk :
    ∀ {p₁ p₂ : P}, (pointIncidenceGraph P L).Walk p₁ p₂ →
      (Configuration.leviGraph P L).Reachable (Sum.inl p₁) (Sum.inl p₂)
  | p₁, _, .nil => SimpleGraph.Reachable.refl (Sum.inl p₁)
  | _, _, .cons hadj w' => by
      obtain ⟨_, l, h₁, h₂⟩ := hadj
      exact ((Configuration.leviGraph_adj_inl_inr.mpr h₁).reachable.trans
        (Configuration.leviGraph_adj_inr_inl.mpr h₂).reachable).trans
        (reachable_levi_of_pointIncidence_walk w')

/-- In any `3`-symmetric configuration `(P, L)`, the Levi incidence graph is connected if and only
if the point incidence graph is connected. -/
theorem connected_leviGraph_iff_connected_pointIncidenceGraph
    [Configuration.IsSymmetricConfig P L 3] :
    (Configuration.leviGraph P L).Connected ↔ (pointIncidenceGraph P L).Connected := by
  constructor
  · intro hconn
    have hneP : Nonempty P := by
      obtain ⟨p | l⟩ := hconn.nonempty
      · exact ⟨p⟩
      · obtain ⟨p, _⟩ := exists_mem_point_of_symm (P := P) l
        exact ⟨p⟩
    refine SimpleGraph.Connected.mk fun p₁ p₂ ↦ ?_
    obtain ⟨w⟩ := hconn.preconnected (Sum.inl p₁) (Sum.inl p₂)
    exact reachable_pointIncidence_of_levi_walk w
  · intro hconn
    have hnePL : Nonempty (P ⊕ L) := ⟨Sum.inl hconn.nonempty.some⟩
    have hpt : ∀ p₁ p₂ : P, (Configuration.leviGraph P L).Reachable (Sum.inl p₁) (Sum.inl p₂) :=
      fun p₁ p₂ ↦ reachable_levi_of_pointIncidence_walk (hconn.preconnected p₁ p₂).some
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
    · exact hpt p₁ p₂
    · obtain ⟨p₂, hp₂⟩ := exists_mem_point_of_symm (P := P) l₂
      exact (hpt p₁ p₂).trans (Configuration.leviGraph_adj_inl_inr.mpr hp₂).reachable
    · obtain ⟨p₁, hp₁⟩ := exists_mem_point_of_symm (P := P) l₁
      exact (Configuration.leviGraph_adj_inr_inl.mpr hp₁).reachable.trans (hpt p₁ p₂)
    · obtain ⟨p₁, hp₁⟩ := exists_mem_point_of_symm (P := P) l₁
      obtain ⟨p₂, hp₂⟩ := exists_mem_point_of_symm (P := P) l₂
      exact ((Configuration.leviGraph_adj_inr_inl.mpr hp₁).reachable.trans (hpt p₁ p₂)).trans
        (Configuration.leviGraph_adj_inl_inr.mpr hp₂).reachable

/-- Every nonempty finite partial linear `3`-symmetric configuration has at least `7` points and
an equal number of points and lines (`v = b ≥ 7`). -/
theorem seven_le_card_points [Fintype P] [Fintype L] [Nonempty P]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3] :
    7 ≤ Fintype.card P ∧ Fintype.card L = Fintype.card P :=
  ⟨Configuration.IsTactical.fintypeCard_points_ge (P := P) (L := L) (r := 3) (k := 3),
   (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
     (P := P) (L := L) (k := 3) (by decide)).symm⟩

end ConnectedAndIncidenceGraph

section TwoBlockFragments

/-- Finset of all `2`-element subsets of lines in `L` (two-block fragments). -/
def twoBlockPairFinset (L : Type*) [Fintype L] : Finset (Finset L) :=
  Finset.univ.powersetCard 2

/-- Definitional unfolding of `twoBlockPairFinset`. -/
lemma twoBlockPairFinset_def (L : Type*) [Fintype L] :
    twoBlockPairFinset L = Finset.univ.powersetCard 2 := rfl

/-- Membership characterization for `twoBlockPairFinset`. -/
@[simp, grind =] lemma mem_twoBlockPairFinset {L : Type*} [Fintype L]
    {S : Finset L} : S ∈ twoBlockPairFinset L ↔ S.card = 2 := by
  simp [twoBlockPairFinset]

/-- Cardinality of `twoBlockPairFinset L`. -/
@[simp, grind =] lemma card_twoBlockPairFinset (L : Type*) [Fintype L] :
    (twoBlockPairFinset L).card = Nat.choose (Fintype.card L) 2 := by
  simp [twoBlockPairFinset]

variable (P L : Type*) [Membership P L] [Fintype P] [Fintype L] [DecidableEq L]
  [∀ p : P, ∀ l : L, Decidable (p ∈ l)]

/-- Finset of intersecting pairs of distinct lines (`A₂` fragments). -/
def intersectingPairFinset : Finset (Finset L) :=
  (twoBlockPairFinset L).filter fun S ↦ ∃ p : P, ∀ l ∈ S, p ∈ l

/-- Finset of disjoint pairs of distinct lines (`A₁` fragments). -/
def disjointPairFinset : Finset (Finset L) :=
  (twoBlockPairFinset L).filter fun S ↦ ¬ ∃ p : P, ∀ l ∈ S, p ∈ l

variable {P L}

/-- Definitional unfolding of `intersectingPairFinset`. -/
lemma intersectingPairFinset_def :
    intersectingPairFinset P L =
      (twoBlockPairFinset L).filter fun S ↦ ∃ p : P, ∀ l ∈ S, p ∈ l := rfl

/-- Definitional unfolding of `disjointPairFinset`. -/
lemma disjointPairFinset_def :
    disjointPairFinset P L =
      (twoBlockPairFinset L).filter fun S ↦ ¬ ∃ p : P, ∀ l ∈ S, p ∈ l := rfl

/-- Membership characterization for `intersectingPairFinset`. -/
@[simp, grind =] lemma mem_intersectingPairFinset {S : Finset L} :
    S ∈ intersectingPairFinset P L ↔ S.card = 2 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l := by
  simp [intersectingPairFinset]

/-- Membership characterization for `disjointPairFinset`. -/
@[simp, grind =] lemma mem_disjointPairFinset {S : Finset L} :
    S ∈ disjointPairFinset P L ↔ S.card = 2 ∧ ¬ ∃ p : P, ∀ l ∈ S, p ∈ l := by
  simp [disjointPairFinset]

lemma mem_intersectingPairFinset_pair {l₁ l₂ : L} :
    ({l₁, l₂} : Finset L) ∈ intersectingPairFinset P L ↔
      l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := by
  rw [mem_intersectingPairFinset]
  constructor
  · rintro ⟨hcard, p, hp⟩
    rw [Finset.card_pair_eq_two_iff] at hcard
    exact ⟨hcard, p, hp l₁ (Finset.mem_insert_self _ _),
      hp l₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro ⟨hne, p, h₁, h₂⟩
    refine ⟨Finset.card_pair hne, p, fun l hl ↦ ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact h₁
    · rw [Finset.mem_singleton.mp hl]; exact h₂

lemma mem_disjointPairFinset_pair {l₁ l₂ : L} :
    ({l₁, l₂} : Finset L) ∈ disjointPairFinset P L ↔
      l₁ ≠ l₂ ∧ ¬ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := by
  rw [mem_disjointPairFinset]
  constructor
  · rintro ⟨hcard, hnp⟩
    rw [Finset.card_pair_eq_two_iff] at hcard
    refine ⟨hcard, fun ⟨p, h₁, h₂⟩ ↦ hnp ⟨p, fun l hl ↦ ?_⟩⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact h₁
    · rw [Finset.mem_singleton.mp hl]; exact h₂
  · rintro ⟨hne, hnp⟩
    exact ⟨Finset.card_pair hne, fun ⟨p, hp⟩ ↦ hnp ⟨p, hp l₁ (Finset.mem_insert_self _ _),
      hp l₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩

/-- Total count of two-block fragments `a₁ + a₂ = v.choose 2`. -/
theorem card_disjointPairFinset_add_intersectingPairFinset
    [Configuration.IsSymmetricConfig P L 3] :
    (disjointPairFinset P L).card + (intersectingPairFinset P L).card =
      Nat.choose (Fintype.card P) 2 := by
  have hcardL : Fintype.card L = Fintype.card P :=
    (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)).symm
  rw [disjointPairFinset_def, intersectingPairFinset_def, add_comm,
    Finset.card_filter_add_card_filter_not, card_twoBlockPairFinset, hcardL]

/-- Count of intersecting two-block fragments `a₂ = 3 * v`. -/
theorem card_intersectingPairFinset [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    (intersectingPairFinset P L).card = 3 * Fintype.card P := by
  have hbi : intersectingPairFinset P L =
      (Finset.univ : Finset P).biUnion
        (fun p ↦ (Finset.univ.filter fun l : L ↦ p ∈ l).powersetCard 2) := by
    ext S
    simp only [mem_intersectingPairFinset, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, true_and]
    tauto
  rw [hbi, Finset.card_biUnion]
  · have hfib : ∀ p ∈ (Finset.univ : Finset P),
        ((Finset.univ.filter fun l : L ↦ p ∈ l).powersetCard 2).card = 3 := by
      intro p _
      rw [Finset.card_powersetCard]
      have h3 : (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := by
        simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p
      rw [h3]; decide
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    obtain ⟨l₁, l₂, hl₁₂, rfl⟩ := Finset.card_eq_two.mp hS₁.2
    have hp₁₁ : p₁ ∈ l₁ := (Finset.mem_filter.mp (hS₁.1 (Finset.mem_insert_self _ _))).2
    have hp₁₂ : p₁ ∈ l₂ :=
      (Finset.mem_filter.mp (hS₁.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    have hp₂₁ : p₂ ∈ l₁ := (Finset.mem_filter.mp (hS₂.1 (Finset.mem_insert_self _ _))).2
    have hp₂₂ : p₂ ∈ l₂ :=
      (Finset.mem_filter.mp (hS₂.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    exact hne (Configuration.PartialLinear.eq_of_ne_line hl₁₂ hp₁₁ hp₂₁ hp₁₂ hp₂₂)

/-- Count of disjoint two-block fragments `2 * a₁ = v * (v - 7)`. -/
theorem two_mul_card_disjointPairFinset [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    2 * (disjointPairFinset P L).card = Fintype.card P * (Fintype.card P - 7) := by
  have hsum := card_disjointPairFinset_add_intersectingPairFinset (P := P) (L := L)
  rw [card_intersectingPairFinset] at hsum
  set v := Fintype.card P
  have hch : 2 * Nat.choose v 2 = v * (v - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self v).two_dvd]
  rcases Nat.eq_zero_or_pos v with hv0 | hv
  · rw [hv0] at hsum ⊢; simp at hsum; simp [hsum]
  · have h6 : 6 * v ≤ v * (v - 1) := by omega
    have hv7 : 7 ≤ v := by
      by_contra hlt
      have hv6 : v - 1 < 6 := by omega
      have : (v - 1) * v < 6 * v := Nat.mul_lt_mul_of_pos_right hv6 hv
      rw [Nat.mul_comm] at this
      omega
    have hmul : v * (v - 1) - 6 * v = v * (v - 7) := by
      zify [hv, hv7, h6]; ring
    omega

end TwoBlockFragments

section ThreeBlockFragments

variable (P L : Type*) [Membership P L]

/-- Number of pairs of distinct lines in `S` that share a point. -/
noncomputable def intersectingLinePairCount (S : Finset L) : ℕ :=
  (@Finset.filter (Finset L) (fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l)
    (Classical.decPred _) (S.powersetCard 2)).card

variable {P L}

/-- Definitional unfolding of `intersectingLinePairCount`. -/
lemma intersectingLinePairCount_def (S : Finset L) :
    intersectingLinePairCount P L S =
      (@Finset.filter (Finset L) (fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l)
        (Classical.decPred _) (S.powersetCard 2)).card := rfl

lemma intersectingLinePairCount_eq_card_filter [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (S : Finset L) :
    intersectingLinePairCount P L S =
      ((S.powersetCard 2).filter fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l).card := by
  rw [intersectingLinePairCount_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

lemma intersectingLinePairCount_le_three {S : Finset L} (hS : S.card = 3) :
    intersectingLinePairCount P L S ≤ 3 := by
  let _ := Classical.decPred (fun T : Finset L ↦ ∃ p : P, ∀ l ∈ T, p ∈ l)
  calc intersectingLinePairCount P L S
      ≤ (S.powersetCard 2).card := Finset.card_filter_le _ _
    _ = Nat.choose S.card 2 := Finset.card_powersetCard 2 S
    _ = 3 := by rw [hS]; decide

lemma intersectingLinePairCount_eq_three_of_concurrent {S : Finset L} (hS : S.card = 3)
    (hconc : ∃ p : P, ∀ l ∈ S, p ∈ l) :
    intersectingLinePairCount P L S = 3 := by
  let _ := Classical.decPred (fun T : Finset L ↦ ∃ q : P, ∀ l ∈ T, q ∈ l)
  obtain ⟨p, hp⟩ := hconc
  have hfilt : (S.powersetCard 2).filter (fun T ↦ ∃ q : P, ∀ l ∈ T, q ∈ l) =
      S.powersetCard 2 := by
    rw [Finset.filter_eq_self]
    intro T hT
    exact ⟨p, fun l hl ↦ hp l ((Finset.mem_powersetCard.mp hT).1 hl)⟩
  rw [intersectingLinePairCount_def, hfilt, Finset.card_powersetCard, hS]
  decide

variable (P L)

/-- Three-block fragment `B₁` (3-partial parallel class): three pairwise disjoint triples. -/
def IsFragB1 (S : Finset L) : Prop :=
  S.card = 3 ∧ intersectingLinePairCount P L S = 0

/-- Three-block fragment `B₂` (hut): three triples with exactly one intersecting pair. -/
def IsFragB2 (S : Finset L) : Prop :=
  S.card = 3 ∧ intersectingLinePairCount P L S = 1

/-- Three-block fragment `B₃` (3-star): three triples sharing a common point. -/
def IsFragB3 (S : Finset L) : Prop :=
  S.card = 3 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l

/-- Three-block fragment `B₄` (3-path): three non-concurrent triples with two intersecting pairs. -/
def IsFragB4 (S : Finset L) : Prop :=
  S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧ intersectingLinePairCount P L S = 2

/-- Three-block fragment `B₅` (triangle): three non-concurrent pairwise intersecting triples. -/
def IsFragB5 (S : Finset L) : Prop :=
  S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧ intersectingLinePairCount P L S = 3

variable {P L}

lemma isFragB1_def (S : Finset L) :
    IsFragB1 P L S = (S.card = 3 ∧ intersectingLinePairCount P L S = 0) := rfl
lemma isFragB2_def (S : Finset L) :
    IsFragB2 P L S = (S.card = 3 ∧ intersectingLinePairCount P L S = 1) := rfl
lemma isFragB3_def (S : Finset L) :
    IsFragB3 P L S = (S.card = 3 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l) := rfl
lemma isFragB4_def (S : Finset L) :
    IsFragB4 P L S =
      (S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧ intersectingLinePairCount P L S = 2) := rfl
lemma isFragB5_def (S : Finset L) :
    IsFragB5 P L S =
      (S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧ intersectingLinePairCount P L S = 3) := rfl

@[simp, grind =] lemma isFragB1_iff {S : Finset L} :
    IsFragB1 P L S ↔ S.card = 3 ∧ intersectingLinePairCount P L S = 0 := Iff.rfl
@[simp, grind =] lemma isFragB2_iff {S : Finset L} :
    IsFragB2 P L S ↔ S.card = 3 ∧ intersectingLinePairCount P L S = 1 := Iff.rfl
@[simp, grind =] lemma isFragB3_iff {S : Finset L} :
    IsFragB3 P L S ↔ S.card = 3 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l := Iff.rfl
@[simp, grind =] lemma isFragB4_iff {S : Finset L} :
    IsFragB4 P L S ↔
      S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧ intersectingLinePairCount P L S = 2 := Iff.rfl
@[simp, grind =] lemma isFragB5_iff {S : Finset L} :
    IsFragB5 P L S ↔
      S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧ intersectingLinePairCount P L S = 3 := Iff.rfl

instance instDecidablePredIsFragB1 [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : DecidablePred (IsFragB1 P L) :=
  fun S ↦ decidable_of_iff
    (S.card = 3 ∧ ((S.powersetCard 2).filter fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l).card = 0)
    (by rw [isFragB1_iff, intersectingLinePairCount_eq_card_filter])

instance instDecidablePredIsFragB2 [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : DecidablePred (IsFragB2 P L) :=
  fun S ↦ decidable_of_iff
    (S.card = 3 ∧ ((S.powersetCard 2).filter fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l).card = 1)
    (by rw [isFragB2_iff, intersectingLinePairCount_eq_card_filter])

instance instDecidablePredIsFragB3 [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : DecidablePred (IsFragB3 P L) :=
  fun S ↦ decidable_of_iff (S.card = 3 ∧ ∃ p : P, ∀ l ∈ S, p ∈ l) isFragB3_iff.symm

instance instDecidablePredIsFragB4 [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : DecidablePred (IsFragB4 P L) :=
  fun S ↦ decidable_of_iff
    (S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧
      ((S.powersetCard 2).filter fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l).card = 2)
    (by rw [isFragB4_iff, intersectingLinePairCount_eq_card_filter])

instance instDecidablePredIsFragB5 [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] : DecidablePred (IsFragB5 P L) :=
  fun S ↦ decidable_of_iff
    (S.card = 3 ∧ (¬ ∃ p : P, ∀ l ∈ S, p ∈ l) ∧
      ((S.powersetCard 2).filter fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l).card = 3)
    (by rw [isFragB5_iff, intersectingLinePairCount_eq_card_filter])

lemma IsFragB1.not_isFragB2 {S : Finset L} (h₁ : IsFragB1 P L S) (h₂ : IsFragB2 P L S) :
    False := by rw [isFragB1_iff, isFragB2_iff] at *; omega
lemma IsFragB1.not_isFragB3 {S : Finset L} (h₁ : IsFragB1 P L S) (h₃ : IsFragB3 P L S) :
    False := by
  rw [isFragB1_iff, isFragB3_iff] at *
  have := intersectingLinePairCount_eq_three_of_concurrent h₁.1 h₃.2; omega
lemma IsFragB1.not_isFragB4 {S : Finset L} (h₁ : IsFragB1 P L S) (h₄ : IsFragB4 P L S) :
    False := by rw [isFragB1_iff, isFragB4_iff] at *; omega
lemma IsFragB1.not_isFragB5 {S : Finset L} (h₁ : IsFragB1 P L S) (h₅ : IsFragB5 P L S) :
    False := by rw [isFragB1_iff, isFragB5_iff] at *; omega
lemma IsFragB2.not_isFragB3 {S : Finset L} (h₂ : IsFragB2 P L S) (h₃ : IsFragB3 P L S) :
    False := by
  rw [isFragB2_iff, isFragB3_iff] at *
  have := intersectingLinePairCount_eq_three_of_concurrent h₂.1 h₃.2; omega
lemma IsFragB2.not_isFragB4 {S : Finset L} (h₂ : IsFragB2 P L S) (h₄ : IsFragB4 P L S) :
    False := by rw [isFragB2_iff, isFragB4_iff] at *; omega
lemma IsFragB2.not_isFragB5 {S : Finset L} (h₂ : IsFragB2 P L S) (h₅ : IsFragB5 P L S) :
    False := by rw [isFragB2_iff, isFragB5_iff] at *; omega
lemma IsFragB3.not_isFragB4 {S : Finset L} (h₃ : IsFragB3 P L S) (h₄ : IsFragB4 P L S) :
    False := h₄.2.1 h₃.2
lemma IsFragB3.not_isFragB5 {S : Finset L} (h₃ : IsFragB3 P L S) (h₅ : IsFragB5 P L S) :
    False := h₅.2.1 h₃.2
lemma IsFragB4.not_isFragB5 {S : Finset L} (h₄ : IsFragB4 P L S) (h₅ : IsFragB5 P L S) :
    False := by rw [isFragB4_iff, isFragB5_iff] at *; omega

/-- Every `3`-element set of lines belongs to one of the five three-block fragment types
`B₁, B₂, B₃, B₄, B₅`. -/
theorem threeBlockFragment_partition {S : Finset L} (hS : S.card = 3) :
    IsFragB1 P L S ∨ IsFragB2 P L S ∨ IsFragB3 P L S ∨ IsFragB4 P L S ∨ IsFragB5 P L S := by
  have hle := intersectingLinePairCount_le_three (P := P) hS
  by_cases hconc : ∃ p : P, ∀ l ∈ S, p ∈ l
  · exact Or.inr (Or.inr (Or.inl ⟨hS, hconc⟩))
  · obtain h0 | h1 | h2 | h3 : intersectingLinePairCount P L S = 0 ∨
        intersectingLinePairCount P L S = 1 ∨ intersectingLinePairCount P L S = 2 ∨
        intersectingLinePairCount P L S = 3 := by omega
    · exact Or.inl ⟨hS, h0⟩
    · exact Or.inr (Or.inl ⟨hS, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hS, hconc, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hS, hconc, h3⟩)))

variable (P L) in
/-- Finset of points incident with at least one line in `S`. -/
def coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (S : Finset L) : Finset P :=
  Finset.univ.filter fun p : P ↦ ∃ l ∈ S, p ∈ l

/-- Definitional unfolding of `coveredPoints`. -/
lemma coveredPoints_def [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (S : Finset L) :
    coveredPoints P L S = Finset.univ.filter fun p : P ↦ ∃ l ∈ S, p ∈ l := rfl

/-- Membership characterization for `coveredPoints`. -/
@[simp, grind =] lemma mem_coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    {S : Finset L} {p : P} : p ∈ coveredPoints P L S ↔ ∃ l ∈ S, p ∈ l := by
  simp [coveredPoints]

private lemma finset_card_union_three_add {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter A (B ∪ C)
  have h2 := Finset.card_union_add_card_inter B C
  have h3 := Finset.card_union_add_card_inter (A ∩ B) (A ∩ C)
  have hunion : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Finset.inter_union_distrib_left A B C
  have hinter : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [hunion] at h1
  rw [hinter] at h3
  omega

private lemma card_inter_line_filter [Fintype P] [DecidableEq P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L]
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    ((Finset.univ.filter fun p : P ↦ p ∈ l₁) ∩
      (Finset.univ.filter fun p : P ↦ p ∈ l₂)).card =
      if ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨p, h₁, h₂⟩ := hex
    have heq : (Finset.univ.filter fun q : P ↦ q ∈ l₁) ∩
        (Finset.univ.filter fun q : P ↦ q ∈ l₂) = {p} := by
      ext q
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hq₁, hq₂⟩ ↦ Configuration.PartialLinear.eq_of_ne_line hne hq₁ h₁ hq₂ h₂,
        fun hq ↦ hq ▸ ⟨h₁, h₂⟩⟩
    rw [heq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hex ⟨p, hp⟩

private lemma powersetCard_two_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
  ext T
  rw [Finset.mem_powersetCard, Finset.card_eq_two]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.subset_iff]
  constructor
  · rintro ⟨hsub, x, y, hxy, rfl⟩
    have hx := hsub (Finset.mem_insert_self x {y})
    have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm x y)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm x y))
    · exact Or.inr (Or.inr (Finset.pair_comm x y))
    · exact absurd rfl hxy
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        a, b, hab, rfl⟩
    · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        a, c, hac, rfl⟩
    · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        b, c, hbc, rfl⟩

/-- Master covered-point cardinality identity for any `3`-element set of lines in a partial linear
`3`-symmetric configuration. -/
theorem card_coveredPoints_add_intersectingLinePairCount [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] {S : Finset L} (hS : S.card = 3) :
    (coveredPoints P L S).card + intersectingLinePairCount P L S =
      9 + if ∃ p : P, ∀ l ∈ S, p ∈ l then 1 else 0 := by
  classical
  obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hS
  let A₁ := Finset.univ.filter fun p : P ↦ p ∈ l₁
  let A₂ := Finset.univ.filter fun p : P ↦ p ∈ l₂
  let A₃ := Finset.univ.filter fun p : P ↦ p ∈ l₃
  have hcov : coveredPoints P L {l₁, l₂, l₃} = A₁ ∪ (A₂ ∪ A₃) := by
    ext p
    simp only [mem_coveredPoints, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, A₁, A₂, A₃]
    aesop
  have hA : ∀ l : L, (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := fun l ↦ by
    simpa [Configuration.lineCount, Configuration.pointCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype] using Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l
  have hinter3 : (A₁ ∩ A₂ ∩ A₃).card =
      if ∃ p : P, ∀ l ∈ ({l₁, l₂, l₃} : Finset L), p ∈ l then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨p, hp⟩ := hex
      have hp₁ := hp l₁ (Finset.mem_insert_self _ _)
      have hp₂ := hp l₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hp₃ :=
        hp l₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have heq : A₁ ∩ A₂ ∩ A₃ = {p} := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, A₁, A₂, A₃]
        exact ⟨fun ⟨⟨hq₁, hq₂⟩, _⟩ ↦ Configuration.PartialLinear.eq_of_ne_line h₁₂ hq₁ hp₁ hq₂ hp₂,
          fun hq ↦ hq ▸ ⟨⟨hp₁, hp₂⟩, hp₃⟩⟩
      rw [heq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, A₁, A₂, A₃] at hp
      refine hex ⟨p, fun l hl ↦ ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hp.1.1
      · rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hp.1.2
        · rw [Finset.mem_singleton.mp hl]; exact hp.2
  have hpair_eq : intersectingLinePairCount P L {l₁, l₂, l₃} =
      (A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card := by
    rw [intersectingLinePairCount_eq_card_filter, powersetCard_two_three h₁₂ h₁₃ h₂₃]
    have hp12 : ({l₁, l₂} : Finset L) ≠ {l₁, l₃} := fun h ↦ by
      rcases Finset.mem_insert.mp ((Finset.ext_iff.mp h l₂).mp
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with h' | h'
      · exact h₁₂ h'.symm
      · exact h₂₃ (Finset.mem_singleton.mp h')
    have hp13 : ({l₁, l₂} : Finset L) ≠ {l₂, l₃} := fun h ↦ by
      rcases Finset.mem_insert.mp ((Finset.ext_iff.mp h l₁).mp
        (Finset.mem_insert_self _ _)) with h' | h'
      · exact h₁₂ h'
      · exact h₁₃ (Finset.mem_singleton.mp h')
    have hp23 : ({l₁, l₃} : Finset L) ≠ {l₂, l₃} := fun h ↦ by
      rcases Finset.mem_insert.mp ((Finset.ext_iff.mp h l₁).mp
        (Finset.mem_insert_self _ _)) with h' | h'
      · exact h₁₂ h'
      · exact h₁₃ (Finset.mem_singleton.mp h')
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hpair_pt : ∀ x y : L, (∃ p : P, ∀ l ∈ ({x, y} : Finset L), p ∈ l) ↔
        ∃ p : P, p ∈ x ∧ p ∈ y := fun x y ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp x (Finset.mem_insert_self _ _),
        hp y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
       fun ⟨p, hx, hy⟩ ↦ ⟨p, fun l hl ↦ by
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hx
        · rw [Finset.mem_singleton.mp hl]; exact hy⟩⟩
    rw [card_inter_line_filter h₁₂, card_inter_line_filter h₁₃, card_inter_line_filter h₂₃]
    simp only [hpair_pt]
    split_ifs <;> simp_all [Finset.card_insert_of_notMem]
  have hu := finset_card_union_three_add A₁ A₂ A₃
  rw [← hcov, hA l₁, hA l₂, hA l₃, hinter3] at hu
  omega

private lemma card_coveredPoints_of_nonconc [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset L} (hS : S.card = 3) (hnc : ¬ ∃ p : P, ∀ l ∈ S, p ∈ l) :
    (coveredPoints P L S).card + intersectingLinePairCount P L S = 9 := by
  have hm := card_coveredPoints_add_intersectingLinePairCount (P := P) hS
  rw [ite_eq_right fun hc ↦ absurd hc hnc] at hm
  exact hm

/-- Fragment `B₁` covers `9` points. -/
theorem IsFragB1.card_coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset L} (h : IsFragB1 P L S) : (coveredPoints P L S).card = 9 := by
  have hm := card_coveredPoints_of_nonconc h.1 fun hc ↦ h.not_isFragB3 ⟨h.1, hc⟩
  rw [h.2] at hm; omega

/-- Fragment `B₂` covers `8` points. -/
theorem IsFragB2.card_coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset L} (h : IsFragB2 P L S) : (coveredPoints P L S).card = 8 := by
  have hm := card_coveredPoints_of_nonconc h.1 fun hc ↦ h.not_isFragB3 ⟨h.1, hc⟩
  rw [h.2] at hm; omega

/-- Fragment `B₃` covers `7` points. -/
theorem IsFragB3.card_coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset L} (h : IsFragB3 P L S) : (coveredPoints P L S).card = 7 := by
  have hm := card_coveredPoints_add_intersectingLinePairCount (P := P) h.1
  have hc3 := intersectingLinePairCount_eq_three_of_concurrent h.1 h.2
  split_ifs at hm with hconc
  · rw [hc3] at hm; omega
  · exact absurd h.2 hconc

/-- Fragment `B₄` covers `7` points. -/
theorem IsFragB4.card_coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset L} (h : IsFragB4 P L S) : (coveredPoints P L S).card = 7 := by
  have hm := card_coveredPoints_of_nonconc h.1 h.2.1
  rw [h.2.2] at hm; omega

/-- Fragment `B₅` covers `6` points. -/
theorem IsFragB5.card_coveredPoints [Fintype P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3]
    {S : Finset L} (h : IsFragB5 P L S) : (coveredPoints P L S).card = 6 := by
  have hm := card_coveredPoints_of_nonconc h.1 h.2.1
  rw [h.2.2] at hm; omega

/-- Explicit triangle characterization of `IsFragB5`. -/
theorem isFragB5_iff_exists_triangle [DecidableEq L] [Configuration.PartialLinear P L]
    {S : Finset L} :
    IsFragB5 P L S ↔
      ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
        p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₁ ∈ l₃ ∧
        S = {l₁, l₂, l₃} := by
  classical
  constructor
  · rintro ⟨hS, hnc, hcnt⟩
    obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃, hSeq⟩ := Finset.card_eq_three.mp hS
    subst hSeq
    have hall : ∀ T ∈ (Finset.powersetCard 2 {l₁, l₂, l₃}), ∃ p : P, ∀ l ∈ T, p ∈ l := by
      have hcard : (Finset.powersetCard 2 ({l₁, l₂, l₃} : Finset L)).card = 3 := by
        rw [Finset.card_powersetCard, Finset.card_insert_of_notMem, Finset.card_pair h₂₃] <;>
          simp [h₁₂, h₁₃]
      rw [intersectingLinePairCount_def] at hcnt
      have heq : (@Finset.filter (Finset L) (fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l)
          (Classical.decPred _) (Finset.powersetCard 2 {l₁, l₂, l₃})) =
          Finset.powersetCard 2 {l₁, l₂, l₃} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcnt, hcard])
      intro T hT
      have hmem : T ∈ (@Finset.filter (Finset L) (fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l)
          (Classical.decPred _) (Finset.powersetCard 2 {l₁, l₂, l₃})) := by
        rw [heq]; exact hT
      exact (Finset.mem_filter.mp hmem).2
    have hsub2 : ∀ x y : L, x ∈ ({l₁, l₂, l₃} : Finset L) → y ∈ ({l₁, l₂, l₃} : Finset L) →
        x ≠ y → ∃ p : P, p ∈ x ∧ p ∈ y := fun x y hx hy hxy ↦ by
      obtain ⟨p, hp⟩ := hall {x, y} (Finset.mem_powersetCard.mpr ⟨fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [Finset.mem_singleton.mp hz]; exact hy, Finset.card_pair hxy⟩)
      exact ⟨p, hp x (Finset.mem_insert_self _ _),
        hp y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    obtain ⟨p₂, hp₂₁, hp₂₂⟩ := hsub2 l₁ l₂ (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h₁₂
    obtain ⟨p₃, hp₃₂, hp₃₃⟩ := hsub2 l₂ l₃
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h₂₃
    obtain ⟨p₁, hp₁₁, hp₁₃⟩ := hsub2 l₁ l₃ (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h₁₃
    have hconc3 : ∀ {x : P}, x ∈ l₁ → x ∈ l₂ → x ∈ l₃ → False := fun {x} h1 h2 h3 ↦
      hnc ⟨x, fun l hl ↦ by
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact h1
        · rcases Finset.mem_insert.mp hl with rfl | hl
          · exact h2
          · rw [Finset.mem_singleton.mp hl]; exact h3⟩
    exact ⟨p₁, p₂, p₃, l₁, l₂, l₃,
      fun h ↦ hconc3 hp₂₁ hp₂₂ (h ▸ hp₁₃),
      fun h ↦ hconc3 (h ▸ hp₁₁) (h ▸ hp₃₂) hp₁₃,
      fun h ↦ hconc3 (h ▸ hp₂₁) (h ▸ hp₂₂) hp₃₃,
      h₁₂, h₁₃, h₂₃, hp₁₁, hp₂₁, hp₂₂, hp₃₂, hp₃₃, hp₁₃, rfl⟩
  · rintro ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, _, _, hl₁₂, hl₁₃, hl₂₃,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, rfl⟩
    have hcard : ({l₁, l₂, l₃} : Finset L).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hl₂₃]; simp [hl₁₂, hl₁₃]
    refine ⟨hcard, fun ⟨p, hp⟩ ↦ ?_, ?_⟩
    · have hpl₁ := hp l₁ (Finset.mem_insert_self _ _)
      have hpl₂ := hp l₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hpl₃ :=
        hp l₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact hp₁₂ ((Configuration.PartialLinear.eq_of_ne_line hl₁₃ h₁₁ hpl₁ h₁₃ hpl₃).trans
        (Configuration.PartialLinear.eq_of_ne_line hl₁₂ hpl₁ h₂₁ hpl₂ h₂₂))
    · rw [intersectingLinePairCount_def]
      have hfilt : (@Finset.filter (Finset L) (fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l)
          (Classical.decPred _) (({l₁, l₂, l₃} : Finset L).powersetCard 2)) =
          ({l₁, l₂, l₃} : Finset L).powersetCard 2 := by
        rw [Finset.filter_eq_self, powersetCard_two_three hl₁₂ hl₁₃ hl₂₃]
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · exact ⟨p₂, fun l hl ↦ by
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact h₂₁
            · rw [Finset.mem_singleton.mp hl]; exact h₂₂⟩
        · exact ⟨p₁, fun l hl ↦ by
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact h₁₁
            · rw [Finset.mem_singleton.mp hl]; exact h₁₃⟩
        · exact ⟨p₃, fun l hl ↦ by
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact h₃₂
            · rw [Finset.mem_singleton.mp hl]; exact h₃₃⟩
      rw [hfilt, Finset.card_powersetCard, hcard]; decide

section FragmentCounts

variable (P L) [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]

/-- Number of occurrences `b₁` of three-block fragment `B₁` (3-PPC). -/
def fragCountB1 : ℕ := ((Finset.univ.powersetCard 3).filter (IsFragB1 P L)).card
/-- Number of occurrences `b₂` of three-block fragment `B₂` (hut). -/
def fragCountB2 : ℕ := ((Finset.univ.powersetCard 3).filter (IsFragB2 P L)).card
/-- Number of occurrences `b₃` of three-block fragment `B₃` (3-star). -/
def fragCountB3 : ℕ := ((Finset.univ.powersetCard 3).filter (IsFragB3 P L)).card
/-- Number of occurrences `b₄` of three-block fragment `B₄` (3-path). -/
def fragCountB4 : ℕ := ((Finset.univ.powersetCard 3).filter (IsFragB4 P L)).card
/-- Number of occurrences `b₅` of three-block fragment `B₅` (triangle). -/
def fragCountB5 : ℕ := ((Finset.univ.powersetCard 3).filter (IsFragB5 P L)).card
/-- Number of triangles `t` in a finite configuration `(P, L)`. -/
def triangleCount : ℕ := fragCountB5 P L

variable {P L}

lemma fragCountB1_def :
    fragCountB1 P L = ((Finset.univ.powersetCard 3).filter (IsFragB1 P L)).card := rfl
lemma fragCountB2_def :
    fragCountB2 P L = ((Finset.univ.powersetCard 3).filter (IsFragB2 P L)).card := rfl
lemma fragCountB3_def :
    fragCountB3 P L = ((Finset.univ.powersetCard 3).filter (IsFragB3 P L)).card := rfl
lemma fragCountB4_def :
    fragCountB4 P L = ((Finset.univ.powersetCard 3).filter (IsFragB4 P L)).card := rfl
lemma fragCountB5_def :
    fragCountB5 P L = ((Finset.univ.powersetCard 3).filter (IsFragB5 P L)).card := rfl
lemma triangleCount_def : triangleCount P L = fragCountB5 P L := rfl

/-- `triangleCount P L` equals `fragCountB5 P L`. -/
@[simp, grind =] lemma triangleCount_eq_fragCountB5 : triangleCount P L = fragCountB5 P L := rfl

/-- A finite partial linear configuration has `triangleCount P L = 0` if and only if it has no
triangles (`Configuration.HasNoTriangles P L`). -/
theorem triangleCount_eq_zero_iff_hasNoTriangles [Configuration.PartialLinear P L] :
    triangleCount P L = 0 ↔ Configuration.HasNoTriangles P L := by
  classical
  rw [triangleCount_def, fragCountB5_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Configuration.hasNoTriangles_iff]
  constructor
  · intro h p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
    have h5 : IsFragB5 P L {l₁, l₂, l₃} := isFragB5_iff_exists_triangle.mpr
      ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
       h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, rfl⟩
    exact h {l₁, l₂, l₃} (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h5.1⟩, h5⟩)
  · intro hnt S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, _⟩ := isFragB5_iff_exists_triangle.mp hS.2
    exact hnt p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃

end FragmentCounts

end ThreeBlockFragments

section IsoFragmentCounts

private lemma iso_intersectingLinePairCount_map {P L P₂ L₂ : Type*}
    [Membership P L] [Membership P₂ L₂] (e : Configuration.Iso P L P₂ L₂) (S : Finset L) :
    intersectingLinePairCount P₂ L₂ (S.map e.lineEquiv.toEmbedding) =
      intersectingLinePairCount P L S := by
  classical
  simp only [intersectingLinePairCount_def]
  refine Finset.card_bij (fun T _ ↦ T.map e.lineEquiv.symm.toEmbedding) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    refine ⟨⟨fun l hl ↦ ?_, by simp [hT.1.2]⟩, ?_⟩
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
      obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_map.mp (hT.1.1 hl')
      simpa using hl₀
    · obtain ⟨p, hp⟩ := hT.2
      exact ⟨e.pointEquiv.symm p, fun l hl ↦ by
        obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
        simp only [Equiv.coe_toEmbedding]
        rw [e.pointEquiv_symm_mem_iff, e.lineEquiv.apply_symm_apply]
        exact hp l' hl'⟩
  · intro T₁ _ T₂ _ h
    ext l
    simpa using Finset.ext_iff.mp h (e.lineEquiv.symm l)
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.map e.lineEquiv.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.map_subset_map.mpr hT.1.1, by simp [hT.1.2]⟩, ?_⟩
      obtain ⟨p, hp⟩ := hT.2
      exact ⟨e.pointEquiv p, fun l hl ↦ by
        obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
        exact e.mem_iff.mpr (hp l' hl')⟩
    · ext l
      simp

private lemma iso_concurrent_map {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    (e : Configuration.Iso P L P₂ L₂) (S : Finset L) :
    (∃ p : P₂, ∀ l ∈ S.map e.lineEquiv.toEmbedding, p ∈ l) ↔ (∃ p : P, ∀ l ∈ S, p ∈ l) :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨e.pointEquiv.symm p, fun l hl ↦
      e.pointEquiv_symm_mem_iff.mpr (hp (e.lineEquiv l) (Finset.mem_map_of_mem _ hl))⟩,
   fun ⟨p, hp⟩ ↦ ⟨e.pointEquiv p, fun l hl ↦ by
      obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
      exact e.mem_iff.mpr (hp l' hl')⟩⟩

private lemma iso_filter_powersetCard_three_eq {L L₂ : Type*} [Fintype L] [Fintype L₂]
    (eL : L ≃ L₂) (Q₁ : Finset L → Prop) (Q₂ : Finset L₂ → Prop)
    [DecidablePred Q₁] [DecidablePred Q₂]
    (hQ : ∀ S : Finset L, Q₂ (S.map eL.toEmbedding) ↔ Q₁ S) :
    ((Finset.univ.powersetCard 3).filter Q₁).card =
      ((Finset.univ.powersetCard 3).filter Q₂).card := by
  refine Finset.card_bij (fun S _ ↦ S.map eL.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    exact ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, (hQ S).mpr hS.2⟩
  · intro S₁ _ S₂ _ h
    ext l; simpa using Finset.ext_iff.mp h (eL l)
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    refine ⟨S.map eL.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, ?_⟩
      rw [← hQ]
      convert hS.2 using 1
      ext l; simp
    · ext l; simp

/-- All five three-block fragment counts and `triangleCount` are invariant under configuration
isomorphism. -/
lemma Iso.fragCountB1_eq {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Fintype P₂] [Fintype L₂] [∀ p : P₂, ∀ l : L₂, Decidable (p ∈ l)]
    (e : Configuration.Iso P L P₂ L₂) : fragCountB1 P L = fragCountB1 P₂ L₂ :=
  iso_filter_powersetCard_three_eq e.lineEquiv (IsFragB1 P L) (IsFragB1 P₂ L₂) fun S ↦ by
    simp only [isFragB1_iff, Finset.card_map, iso_intersectingLinePairCount_map]

lemma Iso.fragCountB2_eq {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Fintype P₂] [Fintype L₂] [∀ p : P₂, ∀ l : L₂, Decidable (p ∈ l)]
    (e : Configuration.Iso P L P₂ L₂) : fragCountB2 P L = fragCountB2 P₂ L₂ :=
  iso_filter_powersetCard_three_eq e.lineEquiv (IsFragB2 P L) (IsFragB2 P₂ L₂) fun S ↦ by
    simp only [isFragB2_iff, Finset.card_map, iso_intersectingLinePairCount_map]

lemma Iso.fragCountB3_eq {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Fintype P₂] [Fintype L₂] [∀ p : P₂, ∀ l : L₂, Decidable (p ∈ l)]
    (e : Configuration.Iso P L P₂ L₂) : fragCountB3 P L = fragCountB3 P₂ L₂ :=
  iso_filter_powersetCard_three_eq e.lineEquiv (IsFragB3 P L) (IsFragB3 P₂ L₂) fun S ↦ by
    simp only [isFragB3_iff, Finset.card_map, iso_concurrent_map]

lemma Iso.fragCountB4_eq {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Fintype P₂] [Fintype L₂] [∀ p : P₂, ∀ l : L₂, Decidable (p ∈ l)]
    (e : Configuration.Iso P L P₂ L₂) : fragCountB4 P L = fragCountB4 P₂ L₂ :=
  iso_filter_powersetCard_three_eq e.lineEquiv (IsFragB4 P L) (IsFragB4 P₂ L₂) fun S ↦ by
    simp only [isFragB4_iff, Finset.card_map, iso_intersectingLinePairCount_map, iso_concurrent_map]

lemma Iso.fragCountB5_eq {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Fintype P₂] [Fintype L₂] [∀ p : P₂, ∀ l : L₂, Decidable (p ∈ l)]
    (e : Configuration.Iso P L P₂ L₂) : fragCountB5 P L = fragCountB5 P₂ L₂ :=
  iso_filter_powersetCard_three_eq e.lineEquiv (IsFragB5 P L) (IsFragB5 P₂ L₂) fun S ↦ by
    simp only [isFragB5_iff, Finset.card_map, iso_intersectingLinePairCount_map, iso_concurrent_map]

lemma Iso.triangleCount_eq {P L P₂ L₂ : Type*} [Membership P L] [Membership P₂ L₂]
    [Fintype P] [Fintype L] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    [Fintype P₂] [Fintype L₂] [∀ p : P₂, ∀ l : L₂, Decidable (p ∈ l)]
    (e : Configuration.Iso P L P₂ L₂) : triangleCount P L = triangleCount P₂ L₂ :=
  Iso.fragCountB5_eq e

end IsoFragmentCounts

end Papers.arxiv_2108_06795

end
