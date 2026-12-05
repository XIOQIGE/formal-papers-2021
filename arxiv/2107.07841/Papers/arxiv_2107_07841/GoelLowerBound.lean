module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2107_07841.Defs
public import Papers.arxiv_2107_07841.RuzsaSzemeredi

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Communication Lower Bound of Goel, Kapralov, and Khanna (`thm:goel-hardness`)

Formalization of Section 3.1 (`fig:lambda` and `thm:goel-hardness`, main.tex:256–293) of
Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms for Maximum Bipartite
Matching* (`arXiv:2107.07841`), proving Goel–Kapralov–Khanna's one-way communication lower bound
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `LambdaSetup`: data of the hard distribution `λ` (Figure `fig:lambda`, main.tex:270–286).
- `LambdaSetup.Approximates`: success predicate for a `ρ`-approximation matching on `G ~ λ`.

## Main results

- `LambdaSetup.matchingNumber_ge`: lower bound `μ(G) ≥ 2 (N - r) + r'` for every `G ~ λ`.
- `LambdaSetup.card_sdiff_special_le`: any matching uses at most `2 (N - r)` edges outside `M_s`.
- `goel_one_way_quantitative`: core combinatorial message-length bound.
- `goel_one_way_lower_bound`: Theorem (`thm:goel-hardness`, main.tex:291–293).
-/

public section

namespace Papers.arxiv_2107_07841

open Cslib.Probability.PMF

/-! ### 1. Hard Input Distribution `λ` (Figure `fig:lambda`) -/

/-- Configuration of Goel et al.'s hard input distribution `λ` (Figure `fig:lambda`,
main.tex:270–286) built from a bipartite `(r, t)`-Ruzsa-Szemerédi graph on `(A, B)` with
`|A| = |B| = N`, exact matching size `r`, subsample size `r' ≤ r`, and auxiliary sets
`X = Y = Fin (N - r)`. -/
structure LambdaSetup (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] where
  /-- Number of vertices on each side of the underlying RS graph. -/
  N : ℕ
  /-- Size of each induced matching `M_i`. -/
  r : ℕ
  /-- Subsampled size `|\widehat{M}_i|`. -/
  r' : ℕ
  /-- Number of disjoint induced matchings in `G^{RS}`. -/
  t : ℕ
  /-- Underlying RS graph `G^{RS}`. -/
  G_RS : BipartiteGraph A B
  /-- Partition of `G^{RS}` into `t` disjoint induced matchings. -/
  M : Fin t → Finset (A × B)
  /-- `|A| = N`. -/
  cardA : Fintype.card A = N
  /-- `|B| = N`. -/
  cardB : Fintype.card B = N
  /-- `r' ≤ r`. -/
  hr' : r' ≤ r
  /-- `0 < t`. -/
  ht_pos : 0 < t
  /-- Pairwise edge-disjointness of the `M_i`. -/
  hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j)
  /-- `G_RS.edges` is the union of the `M_i`. -/
  hpart : ∀ e, e ∈ G_RS.edges ↔ ∃ i, e ∈ M i
  /-- Exact cardinality `|M_i| = r`. -/
  hcard : ∀ i, (M i).card = r
  /-- Induced matching property of every `M_i` in `G_RS`. -/
  hind : ∀ i, G_RS.IsInducedMatching (M i)
  /-- Fixed perfect matching `M_X^*(s)` between `X = Fin (N - r)` and `B \ B(M_s)`. -/
  eX : ∀ s : Fin t, Fin (N - r) ≃ {b : B // b ∉ BipartiteGraph.rightVerts (M s)}
  /-- Fixed perfect matching `M_Y^*(s)` between `Y = Fin (N - r)` and `A \ A(M_s)`. -/
  eY : ∀ s : Fin t, Fin (N - r) ≃ {a : A // a ∉ BipartiteGraph.leftVerts (M s)}

namespace LambdaSetup

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Lift an edge `(a, b) ∈ A × B` into `(A ⊕ Fin d) × (B ⊕ Fin d)`. -/
@[expose]
def liftEdge {d : ℕ} (e : A × B) : (A ⊕ Fin d) × (B ⊕ Fin d) :=
  (Sum.inl e.1, Sum.inl e.2)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- `liftEdge` is injective. -/
theorem liftEdge_injective {d : ℕ} : Function.Injective (@liftEdge A B d) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [liftEdge, Prod.mk.injEq, Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

/-- Alice's sample space: for each `i ∈ Fin t`, a subset `\widehat{M}_i ⊆ M_i` of size `r'`. -/
abbrev AliceInput (L : LambdaSetup A B) : Type _ :=
  ∀ i : Fin L.t, {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'}

/-- Nonemptiness of each coordinate of `AliceInput L`. -/
theorem nonempty_coord (L : LambdaSetup A B) (i : Fin L.t) :
    Nonempty {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} := by
  have hle : L.r' ≤ (L.M i).card := by rw [L.hcard i]; exact L.hr'
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩⟩

/-- Nonemptiness of `AliceInput L`. -/
theorem nonempty_aliceInput (L : LambdaSetup A B) : Nonempty L.AliceInput :=
  ⟨fun i => (L.nonempty_coord i).some⟩

/-- Nonemptiness of `Fin L.t`. -/
theorem nonempty_finT (L : LambdaSetup A B) : Nonempty (Fin L.t) :=
  ⟨⟨0, L.ht_pos⟩⟩

/-- Alice's edge set `E₁ = ⋃_{i=1}^t \widehat{M}_i` embedded in `(A ⊕ X) × (B ⊕ Y)`. -/
@[expose]
def edgesE1 (L : LambdaSetup A B) (a : L.AliceInput) :
    Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r))) :=
  Finset.univ.biUnion fun i : Fin L.t =>
    (a i).1.map ⟨liftEdge, liftEdge_injective⟩

/-- Bob's matching `M_X^*` between `X = Fin (N - r)` and `B \ B(M_s)`. -/
@[expose]
def matchingMX (L : LambdaSetup A B) (s : Fin L.t) :
    Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r))) :=
  Finset.univ.image fun x : Fin (L.N - L.r) => (Sum.inr x, Sum.inl (L.eX s x).1)

/-- Bob's matching `M_Y^*` between `A \ A(M_s)` and `Y = Fin (N - r)`. -/
@[expose]
def matchingMY (L : LambdaSetup A B) (s : Fin L.t) :
    Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r))) :=
  Finset.univ.image fun y : Fin (L.N - L.r) => (Sum.inl (L.eY s y).1, Sum.inr y)

/-- Bob's edge set `E₂ = M_X^* ∪ M_Y^*`. -/
@[expose]
def edgesE2 (L : LambdaSetup A B) (s : Fin L.t) :
    Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r))) :=
  L.matchingMX s ∪ L.matchingMY s

/-- Input graph `G = (A ∪ X, B ∪ Y, E₁ ∪ E₂)` sampled from `λ`. -/
@[expose]
def graph (L : LambdaSetup A B) (a : L.AliceInput) (s : Fin L.t) :
    BipartiteGraph (A ⊕ Fin (L.N - L.r)) (B ⊕ Fin (L.N - L.r)) :=
  ⟨L.edgesE1 a ∪ L.edgesE2 s⟩

/-- Uniform distribution `λ` over `(a, s) ∈ AliceInput L × Fin L.t`. -/
noncomputable def dist (L : LambdaSetup A B) : PMF (L.AliceInput × Fin L.t) :=
  have : Nonempty (L.AliceInput × Fin L.t) := ⟨((L.nonempty_aliceInput).some, ⟨0, L.ht_pos⟩)⟩
  Cslib.Probability.PMF.uniformOfFintype (L.AliceInput × Fin L.t)

/-- Total vertex count of `L.graph a s` is `2 N + 2 (N - r)`. -/
theorem totalVertices (L : LambdaSetup A B) :
    Fintype.card (A ⊕ Fin (L.N - L.r)) + Fintype.card (B ⊕ Fin (L.N - L.r)) =
      2 * L.N + 2 * (L.N - L.r) := by
  simp only [Fintype.card_sum, Fintype.card_fin, L.cardA, L.cardB]
  omega

/-- Every graph `G ~ λ` has matching number `μ(G) ≥ 2 (N - r) + r'` (main.tex:288, giving
`μ(G) ≥ (3/2) N` when `r = (1/2 - δ) N` and `r' = (1/2 - 2δ) N`). -/
theorem matchingNumber_ge (L : LambdaSetup A B) (a : L.AliceInput) (s : Fin L.t) :
    2 * (L.N - L.r) + L.r' ≤ (L.graph a s).matchingNumber := by
  let Ms := (a s).1.map ⟨liftEdge (d := L.N - L.r), liftEdge_injective⟩
  let cand := L.matchingMX s ∪ L.matchingMY s ∪ Ms
  have hsubMs : (a s).1 ⊆ L.M s := (Finset.mem_powersetCard.mp (a s).2).1
  have hcardMs : Ms.card = L.r' := by
    rw [Finset.card_map, (Finset.mem_powersetCard.mp (a s).2).2]
  have hcardMX : (L.matchingMX s).card = L.N - L.r := by
    unfold matchingMX
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact h.1)]
    simp
  have hcardMY : (L.matchingMY s).card = L.N - L.r := by
    unfold matchingMY
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact h.2)]
    simp
  have hdisjXY : Disjoint (L.matchingMX s) (L.matchingMY s) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, _, hEq⟩
    exact Sum.inl_ne_inr (congrArg Prod.fst hEq)
  have hdisjM : Disjoint (L.matchingMX s ∪ L.matchingMY s) Ms := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_map.mp h2 with ⟨⟨u, v⟩, _, rfl⟩
    rcases Finset.mem_union.mp h1 with hx | hy
    · rcases Finset.mem_image.mp hx with ⟨x, _, hEq⟩
      exact Sum.inr_ne_inl (congrArg Prod.fst hEq)
    · rcases Finset.mem_image.mp hy with ⟨y, _, hEq⟩
      exact Sum.inr_ne_inl (congrArg Prod.snd hEq)
  have hcard : cand.card = 2 * (L.N - L.r) + L.r' := by
    change ((L.matchingMX s ∪ L.matchingMY s) ∪ Ms).card = 2 * (L.N - L.r) + L.r'
    rw [Finset.card_union_of_disjoint hdisjM, Finset.card_union_of_disjoint hdisjXY,
      hcardMX, hcardMY, hcardMs]
    omega
  have hMmatch := BipartiteGraph.isMatching_iff.mp
    (BipartiteGraph.isInducedMatching_iff.mp (L.hind s)).1
  have hcandMatch : (L.graph a s).IsMatching cand := by
    rw [BipartiteGraph.isMatching_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with hxy | hms
      · exact Finset.mem_union_right _ hxy
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hms⟩)
    · intro e₁ h₁ e₂ h₂ ha
      rcases Finset.mem_union.mp h₁ with hxy₁ | hm₁ <;>
        rcases Finset.mem_union.mp h₂ with hxy₂ | hm₂
      · rcases Finset.mem_union.mp hxy₁ with hx₁ | hy₁ <;>
          rcases Finset.mem_union.mp hxy₂ with hx₂ | hy₂
        · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
          have hx : x₁ = x₂ := Sum.inr.inj ha
          subst hx; rfl
        · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
          exact False.elim (Sum.inr_ne_inl ha)
        · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
          exact False.elim (Sum.inl_ne_inr ha)
        · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
          have hy : y₁ = y₂ := (L.eY s).injective (Subtype.ext (Sum.inl.inj ha))
          subst hy; rfl
      · rcases Finset.mem_map.mp hm₂ with ⟨⟨u₂, v₂⟩, huv₂, rfl⟩
        rcases Finset.mem_union.mp hxy₁ with hx₁ | hy₁
        · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
          exact False.elim (Sum.inr_ne_inl ha)
        · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
          exfalso
          have hu : (L.eY s y₁).1 = u₂ := Sum.inl.inj ha
          exact (L.eY s y₁).2 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨v₂, hu ▸ hsubMs huv₂⟩)
      · rcases Finset.mem_map.mp hm₁ with ⟨⟨u₁, v₁⟩, huv₁, rfl⟩
        rcases Finset.mem_union.mp hxy₂ with hx₂ | hy₂
        · rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
          exact False.elim (Sum.inl_ne_inr ha)
        · rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
          exfalso
          have hu : u₁ = (L.eY s y₂).1 := Sum.inl.inj ha
          exact (L.eY s y₂).2 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨v₁, hu ▸ hsubMs huv₁⟩)
      · rcases Finset.mem_map.mp hm₁ with ⟨⟨u₁, v₁⟩, huv₁, rfl⟩
        rcases Finset.mem_map.mp hm₂ with ⟨⟨u₂, v₂⟩, huv₂, rfl⟩
        have hu : u₁ = u₂ := Sum.inl.inj ha
        exact congrArg liftEdge (hMmatch.2.1 _ (hsubMs huv₁) _ (hsubMs huv₂) hu)
    · intro e₁ h₁ e₂ h₂ hb
      rcases Finset.mem_union.mp h₁ with hxy₁ | hm₁ <;>
        rcases Finset.mem_union.mp h₂ with hxy₂ | hm₂
      · rcases Finset.mem_union.mp hxy₁ with hx₁ | hy₁ <;>
          rcases Finset.mem_union.mp hxy₂ with hx₂ | hy₂
        · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
          have hx : x₁ = x₂ := (L.eX s).injective (Subtype.ext (Sum.inl.inj hb))
          subst hx; rfl
        · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
          exact False.elim (Sum.inl_ne_inr hb)
        · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
          exact False.elim (Sum.inr_ne_inl hb)
        · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
          have hy : y₁ = y₂ := Sum.inr.inj hb
          subst hy; rfl
      · rcases Finset.mem_map.mp hm₂ with ⟨⟨u₂, v₂⟩, huv₂, rfl⟩
        rcases Finset.mem_union.mp hxy₁ with hx₁ | hy₁
        · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
          exfalso
          have hv : (L.eX s x₁).1 = v₂ := Sum.inl.inj hb
          exact (L.eX s x₁).2 (BipartiteGraph.mem_rightVerts_iff.mpr ⟨u₂, hv ▸ hsubMs huv₂⟩)
        · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
          exact False.elim (Sum.inr_ne_inl hb)
      · rcases Finset.mem_map.mp hm₁ with ⟨⟨u₁, v₁⟩, huv₁, rfl⟩
        rcases Finset.mem_union.mp hxy₂ with hx₂ | hy₂
        · rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
          exfalso
          have hv : v₁ = (L.eX s x₂).1 := Sum.inl.inj hb
          exact (L.eX s x₂).2 (BipartiteGraph.mem_rightVerts_iff.mpr ⟨u₁, hv ▸ hsubMs huv₁⟩)
        · rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
          exact False.elim (Sum.inl_ne_inr hb)
      · rcases Finset.mem_map.mp hm₁ with ⟨⟨u₁, v₁⟩, huv₁, rfl⟩
        rcases Finset.mem_map.mp hm₂ with ⟨⟨u₂, v₂⟩, huv₂, rfl⟩
        have hv : v₁ = v₂ := Sum.inl.inj hb
        exact congrArg liftEdge (hMmatch.2.2 _ (hsubMs huv₁) _ (hsubMs huv₂) hv)
  rw [← hcard]
  exact hcandMatch.card_le_matchingNumber

/-- Success predicate for a matching `M_out` to be a `ρ`-approximation on `L.graph a s`. -/
def Approximates (L : LambdaSetup A B) (ρ : ℝ) (a : L.AliceInput) (s : Fin L.t)
    (M_out : Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r)))) : Prop :=
  (L.graph a s).IsMatching M_out ∧ ρ * ((L.graph a s).matchingNumber : ℝ) ≤ (M_out.card : ℝ)

/-- Logical characterization of `LambdaSetup.Approximates`. -/
theorem approximates_iff {L : LambdaSetup A B} {ρ : ℝ} {a : L.AliceInput} {s : Fin L.t}
    {M_out : Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r)))} :
    L.Approximates ρ a s M_out ↔
      (L.graph a s).IsMatching M_out ∧ ρ * ((L.graph a s).matchingNumber : ℝ) ≤ (M_out.card : ℝ) :=
  Iff.rfl

/-- Key structural lemma: any matching `M_out` in `L.graph a s` uses at most `2 (N - r)` edges
outside `liftEdge '' M_s`, because `M_s` is an induced matching in `G_RS`. -/
theorem card_sdiff_special_le (L : LambdaSetup A B) (a : L.AliceInput) (s : Fin L.t)
    {M_out : Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r)))}
    (hM : (L.graph a s).IsMatching M_out) :
    (M_out \ (L.M s).map ⟨liftEdge, liftEdge_injective⟩).card ≤ 2 * (L.N - L.r) := by
  have hM' := BipartiteGraph.isMatching_iff.mp hM
  have hMsM := (BipartiteGraph.isInducedMatching_iff.mp (L.hind s)).1
  let rest := M_out \ (L.M s).map ⟨liftEdge, liftEdge_injective⟩
  let unmA : Finset A := Finset.univ \ BipartiteGraph.leftVerts (L.M s)
  let unmB : Finset B := Finset.univ \ BipartiteGraph.rightVerts (L.M s)
  have hunmA_card : unmA.card = L.N - L.r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, L.cardA,
      hMsM.card_leftVerts, L.hcard s]
  have hunmB_card : unmB.card = L.N - L.r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, L.cardB,
      hMsM.card_rightVerts, L.hcard s]
  have hcover : rest ⊆
      rest.filter (fun e => ∃ u ∈ unmA, e.1 = Sum.inl u) ∪
      rest.filter (fun e => ∃ v ∈ unmB, e.2 = Sum.inl v) := by
    intro e he
    have heM : e ∈ M_out := (Finset.mem_sdiff.mp he).1
    have heNotS : e ∉ (L.M s).map ⟨liftEdge, liftEdge_injective⟩ := (Finset.mem_sdiff.mp he).2
    rcases Finset.mem_union.mp (hM'.1 heM) with hE1 | hE2
    · rcases Finset.mem_biUnion.mp hE1 with ⟨i, _, hi⟩
      rcases Finset.mem_map.mp hi with ⟨⟨u, v⟩, huv, rfl⟩
      have huvRS : (u, v) ∈ L.G_RS.edges :=
        (L.hpart _).mpr ⟨i, (Finset.mem_powersetCard.mp (a i).2).1 huv⟩
      by_cases hu : u ∈ BipartiteGraph.leftVerts (L.M s)
      · by_cases hv : v ∈ BipartiteGraph.rightVerts (L.M s)
        · exfalso
          have hmem : (u, v) ∈ L.M s :=
            (BipartiteGraph.isInducedMatching_iff_bipartite.mp (L.hind s)).2 u v huvRS hu hv
          exact heNotS (Finset.mem_map.mpr ⟨(u, v), hmem, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨he, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨he, ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩⟩)
    · rcases Finset.mem_union.mp hE2 with hX | hY
      · rcases Finset.mem_image.mp hX with ⟨x, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨he, ⟨(L.eX s x).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (L.eX s x).2⟩, rfl⟩⟩)
      · rcases Finset.mem_image.mp hY with ⟨y, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨he, ⟨(L.eY s y).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (L.eY s y).2⟩, rfl⟩⟩)
  have hA_le : (rest.filter fun e => ∃ u ∈ unmA, e.1 = Sum.inl u).card ≤ unmA.card := by
    have h1 : (rest.filter fun e => ∃ u ∈ unmA, e.1 = Sum.inl u).card =
        ((rest.filter fun e => ∃ u ∈ unmA, e.1 = Sum.inl u).image Prod.fst).card := by
      symm
      exact Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ ha =>
        hM'.2.1 e₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1
          e₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1 ha
    rw [h1, ← Finset.card_image_of_injective unmA
      (Sum.inl_injective : Function.Injective (Sum.inl : A → A ⊕ Fin (L.N - L.r)))]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, hEq⟩
    exact Finset.mem_image.mpr ⟨u, hu, hEq.symm⟩
  have hB_le : (rest.filter fun e => ∃ v ∈ unmB, e.2 = Sum.inl v).card ≤ unmB.card := by
    have h1 : (rest.filter fun e => ∃ v ∈ unmB, e.2 = Sum.inl v).card =
        ((rest.filter fun e => ∃ v ∈ unmB, e.2 = Sum.inl v).image Prod.snd).card := by
      symm
      exact Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ hb =>
        hM'.2.2 e₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1
          e₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1 hb
    rw [h1, ← Finset.card_image_of_injective unmB
      (Sum.inl_injective : Function.Injective (Sum.inl : B → B ⊕ Fin (L.N - L.r)))]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨v, hv, hEq⟩
    exact Finset.mem_image.mpr ⟨v, hv, hEq.symm⟩
  have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  change rest.card ≤ 2 * (L.N - L.r)
  omega

/-- Every edge of `M_out ∩ liftEdge(M_s)` belongs to `liftEdge(\widehat{M}_s)`. -/
theorem inter_special_subset_alice (L : LambdaSetup A B) (a : L.AliceInput) (s : Fin L.t)
    {M_out : Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r)))}
    (hsub : M_out ⊆ (L.graph a s).edges) :
    M_out ∩ (L.M s).map ⟨liftEdge, liftEdge_injective⟩ ⊆
      (a s).1.map ⟨liftEdge, liftEdge_injective⟩ := by
  intro e he
  rcases Finset.mem_inter.mp he with ⟨hMout, hMs⟩
  rcases Finset.mem_map.mp hMs with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_union.mp (hsub hMout) with hE1 | hE2
  · rcases Finset.mem_biUnion.mp hE1 with ⟨i, _, hi⟩
    rcases Finset.mem_map.mp hi with ⟨⟨u', v'⟩, huv', hEq⟩
    have hpair : (u', v') = (u, v) := liftEdge_injective hEq
    cases hpair
    have hi_eq : i = s := by
      by_contra hne
      exact Finset.disjoint_left.mp (L.hdisj i s hne)
        ((Finset.mem_powersetCard.mp (a i).2).1 huv') huv
    subst hi_eq
    exact Finset.mem_map.mpr ⟨(u, v), huv', rfl⟩
  · exfalso
    rcases Finset.mem_union.mp hE2 with hX | hY
    · rcases Finset.mem_image.mp hX with ⟨x, _, hEq⟩
      exact Sum.inr_ne_inl (congrArg Prod.fst hEq)
    · rcases Finset.mem_image.mp hY with ⟨y, _, hEq⟩
      exact Sum.inr_ne_inl (congrArg Prod.snd hEq)

end LambdaSetup

/-! ### 2. Goel et al.'s One-Way Communication Lower Bound (`thm:goel-hardness`) -/

private theorem subset_contain_prob_le {α : Type*} [DecidableEq α] {M S : Finset α}
    {r r' k : ℕ} (hM : M.card = r) (hSM : S ⊆ M) (hSk : k ≤ S.card) (hr' : r' ≤ r)
    (hr_pos : 0 < r) :
    (((M.powersetCard r').filter fun U => S ⊆ U).card : ℝ) /
        ((M.powersetCard r').card : ℝ) ≤
      ((r' : ℝ) / (r : ℝ)) ^ k := by
  by_cases hkr' : S.card ≤ r'
  · have hcount : ((M.powersetCard r').filter fun U => S ⊆ U).card =
        Nat.choose (r - S.card) (r' - S.card) := by
      have hcard_sdiff : (M \ S).card = r - S.card := by
        rw [Finset.card_sdiff_of_subset hSM, hM]
      rw [← hcard_sdiff, ← Finset.card_powersetCard (r' - S.card) (M \ S)]
      refine Finset.card_bij (fun U _ => U \ S) ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
        refine ⟨Finset.sdiff_subset_sdiff hU.1.1 Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hU.2, hU.1.2]
      · intro U₁ h₁ U₂ h₂ hEq
        have hS1 := (Finset.mem_filter.mp h₁).2
        have hS2 := (Finset.mem_filter.mp h₂).2
        rw [← Finset.sdiff_union_of_subset hS1, ← Finset.sdiff_union_of_subset hS2, hEq]
      · intro V hV
        simp only [Finset.mem_powersetCard] at hV
        have hdisj : Disjoint V S :=
          Finset.disjoint_left.mpr fun x hxV hxS => (Finset.mem_sdiff.mp (hV.1 hxV)).2 hxS
        refine ⟨V ∪ S, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.union_subset (hV.1.trans Finset.sdiff_subset) hSM, ?_⟩,
            Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hV.2]; omega
        · exact Finset.union_sdiff_cancel_right hdisj
    rw [hcount, Finset.card_powersetCard, hM]
    have hratio : ∀ s ≤ r',
        (Nat.choose (r - s) (r' - s) : ℝ) / (Nat.choose r r' : ℝ) ≤ ((r' : ℝ) / (r : ℝ)) ^ s := by
      intro s
      induction s with
      | zero =>
        intro _
        simp only [Nat.sub_zero, pow_zero]
        have hpos : (0 : ℝ) < Nat.choose r r' := by exact_mod_cast Nat.choose_pos hr'
        rw [div_self hpos.ne']
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        have hstep_eq : (Nat.choose (r - (s + 1)) (r' - (s + 1)) : ℝ) * ((r - s : ℕ) : ℝ) =
            (Nat.choose (r - s) (r' - s) : ℝ) * ((r' - s : ℕ) : ℝ) := by
          have h1 : (r - s) = (r - (s + 1)) + 1 := by omega
          have h2 : (r' - s) = (r' - (s + 1)) + 1 := by omega
          have hnat : Nat.choose (r - (s + 1) + 1) (r' - (s + 1) + 1) * (r' - (s + 1) + 1) =
              Nat.choose (r - (s + 1)) (r' - (s + 1)) * (r - (s + 1) + 1) := by
            simpa [mul_comm] using (Nat.add_one_mul_choose_eq (r - (s + 1)) (r' - (s + 1))).symm
          rw [← h1, ← h2] at hnat
          exact_mod_cast hnat.symm
        have hrs_pos : (0 : ℝ) < ((r - s : ℕ) : ℝ) := by
          have : 0 < r - s := by omega
          exact_mod_cast this
        have hfrac : ((r' - s : ℕ) : ℝ) / ((r - s : ℕ) : ℝ) ≤ (r' : ℝ) / (r : ℝ) := by
          rw [div_le_div_iff₀ hrs_pos (by positivity)]
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hr'R : (r' : ℝ) ≤ r := by exact_mod_cast hr'
          nlinarith
        have hcm_pos : (0 : ℝ) < Nat.choose r r' := by exact_mod_cast Nat.choose_pos hr'
        have hrewrite : (Nat.choose (r - (s + 1)) (r' - (s + 1)) : ℝ) / (Nat.choose r r' : ℝ) =
            ((Nat.choose (r - s) (r' - s) : ℝ) / (Nat.choose r r' : ℝ)) *
              (((r' - s : ℕ) : ℝ) / ((r - s : ℕ) : ℝ)) := by
          field_simp [hcm_pos.ne', hrs_pos.ne']
          linarith
        rw [hrewrite, pow_succ]
        exact mul_le_mul hprev hfrac (by positivity) (by positivity)
    have hpow_le : ((r' : ℝ) / (r : ℝ)) ^ S.card ≤ ((r' : ℝ) / (r : ℝ)) ^ k :=
      pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast hr')) hSk
    exact (hratio S.card hkr').trans hpow_le
  · have hempty : ((M.powersetCard r').filter fun U => S ⊆ U) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U hU hSU
      have hcardU := (Finset.mem_powersetCard.mp hU).2
      have := Finset.card_le_card hSU
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- Core quantitative message-length inequality behind Goel et al.'s one-way communication lower
bound (`thm:goel-hardness`). -/
theorem goel_one_way_quantitative {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (L : LambdaSetup A B) {b : ℕ}
    (P : OneWayProtocol L.AliceInput (Fin L.t)
      (Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r)))) b)
    {ρ η : ℝ} (hη : η < 1) (hr_pos : 0 < L.r)
    (herr : (L.dist.toOuterMeasure {p | ¬ L.Approximates ρ p.1 p.2 (P.run p.1 p.2)}).toReal ≤ η)
    {k₀ : ℕ} (hk₀ : (k₀ : ℝ) ≤ ρ * ((2 * (L.N - L.r) + L.r' : ℕ) : ℝ) - (2 * (L.N - L.r) : ℕ)) :
    (1 - η) / 2 ≤
      (2 : ℝ) ^ b * (2 : ℝ) ^ L.t *
        ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * Nat.ceil (((1 - η) / 2) * (L.t : ℝ))) := by
  classical
  have : Nonempty L.AliceInput := L.nonempty_aliceInput
  have : Nonempty (Fin L.t) := L.nonempty_finT
  have : ∀ i : Fin L.t, Nonempty {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} :=
    fun i => L.nonempty_coord i
  set q := Nat.ceil (((1 - η) / 2) * (L.t : ℝ))
  let goodCoord : Cslib.BitString b → (s : Fin L.t) →
      {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'} → Prop := fun msg s sub =>
    let S := (P.bob msg s) ∩ (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩
    k₀ ≤ S.card ∧ S ⊆ sub.1.map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩
  have hsucc_imp : ∀ a s, L.Approximates ρ a s (P.run a s) → goodCoord (P.alice a) s (a s) := by
    intro a s hApp
    obtain ⟨hMatch, happrox⟩ := LambdaSetup.approximates_iff.mp hApp
    have hMatch' := BipartiteGraph.isMatching_iff.mp hMatch
    have hrest := L.card_sdiff_special_le a s hMatch
    have hsub := L.inter_special_subset_alice a s hMatch'.1
    have hmu := L.matchingNumber_ge a s
    by_cases hρ0 : 0 ≤ ρ
    · have hcard_ge : ((2 * (L.N - L.r) : ℕ) : ℝ) + (k₀ : ℝ) ≤ ((P.run a s).card : ℝ) := by
        have hmuR : ((2 * (L.N - L.r) + L.r' : ℕ) : ℝ) ≤ ((L.graph a s).matchingNumber : ℝ) := by
          exact_mod_cast hmu
        have h1 : ρ * ((2 * (L.N - L.r) + L.r' : ℕ) : ℝ) ≤ ((P.run a s).card : ℝ) :=
          (mul_le_mul_of_nonneg_left hmuR hρ0).trans happrox
        linarith
      have hsplit : (P.run a s).card =
          (P.run a s \ (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card +
          (P.run a s ∩ (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card :=
        (Finset.card_sdiff_add_card_inter _ _).symm
      have hcard_inter : k₀ ≤
          (P.run a s ∩
            (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card := by
        have hrestR : ((P.run a s \
            (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card : ℝ) ≤
            ((2 * (L.N - L.r) : ℕ) : ℝ) := by exact_mod_cast hrest
        have hsplitR : ((P.run a s).card : ℝ) =
            ((P.run a s \
              (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card : ℝ) +
            ((P.run a s ∩
              (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card : ℝ) := by
          exact_mod_cast hsplit
        have : (k₀ : ℝ) ≤ ((P.run a s ∩
            (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩).card : ℝ) := by
          linarith
        exact_mod_cast this
      exact ⟨hcard_inter, hsub⟩
    · push Not at hρ0
      have hnonneg : (0 : ℝ) ≤ (2 * (L.N - L.r) + L.r' : ℕ) := Nat.cast_nonneg _
      have hmul : ρ * ((2 * (L.N - L.r) + L.r' : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hρ0.le hnonneg
      have hk0_le0 : (k₀ : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (2 * (L.N - L.r))]
      have hk0_eq : k₀ = 0 := by
        have : (k₀ : ℝ) = 0 := le_antisymm hk0_le0 (Nat.cast_nonneg _)
        exact_mod_cast this
      exact ⟨by rw [hk0_eq]; exact Nat.zero_le _, hsub⟩
  have hcoord_prob : ∀ (msg : Cslib.BitString b) (s : Fin L.t),
      ((Finset.univ.filter fun sub : {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'} =>
          goodCoord msg s sub).card : ℝ) /
        (Fintype.card {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'} : ℝ) ≤
      ((L.r' : ℝ) / (L.r : ℝ)) ^ k₀ := by
    intro msg s
    set S_lift := (P.bob msg s) ∩ (L.M s).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩
    by_cases hk : k₀ ≤ S_lift.card
    · let S_base : Finset (A × B) := (L.M s).filter fun e => LambdaSetup.liftEdge e ∈ P.bob msg s
      have hS_sub : S_base ⊆ L.M s := Finset.filter_subset _ _
      have hS_lift_eq : S_base.map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩ =
          S_lift := by
        ext e
        simp only [S_base, S_lift, Finset.mem_map, Finset.mem_filter, Finset.mem_inter,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨e', ⟨he'M, he'B⟩, rfl⟩
          exact ⟨he'B, ⟨e', he'M, rfl⟩⟩
        · rintro ⟨heB, ⟨e', he'M, rfl⟩⟩
          exact ⟨e', ⟨he'M, heB⟩, rfl⟩
      have hS_card : k₀ ≤ S_base.card := by
        rw [← Finset.card_map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩, hS_lift_eq]
        exact hk
      have hsub_iff : ∀ sub : {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'},
          goodCoord msg s sub ↔ S_base ⊆ sub.1 := by
        intro sub
        change k₀ ≤ S_lift.card ∧
            S_lift ⊆ sub.1.map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩ ↔
          S_base ⊆ sub.1
        simp only [hk, true_and]
        rw [← hS_lift_eq]
        constructor
        · intro h e he
          have hmem := h (Finset.mem_map.mpr ⟨e, he, rfl⟩)
          rcases Finset.mem_map.mp hmem with ⟨e', he', hEq⟩
          exact (LambdaSetup.liftEdge_injective hEq) ▸ he'
        · intro h e he
          rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
          exact Finset.mem_map.mpr ⟨e', h he', rfl⟩
      have hnum_eq : (Finset.univ.filter fun sub :
            {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'} =>
            goodCoord msg s sub).card =
          (((L.M s).powersetCard L.r').filter fun U => S_base ⊆ U).card := by
        refine Finset.card_bij (fun sub _ => sub.1) ?_ ?_ ?_
        · intro sub hsub
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsub ⊢
          exact ⟨sub.2, (hsub_iff sub).mp hsub⟩
        · intro s₁ _ s₂ _ hEq; exact Subtype.ext hEq
        · intro U hU
          simp only [Finset.mem_filter] at hU
          refine ⟨⟨U, hU.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hsub_iff ⟨U, hU.1⟩).mpr hU.2
      have hden_eq : Fintype.card {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'} =
          ((L.M s).powersetCard L.r').card := Fintype.card_coe _
      rw [hnum_eq, hden_eq]
      exact subset_contain_prob_le (L.hcard s) hS_sub hS_card L.hr' hr_pos
    · have hempty : (Finset.univ.filter fun sub :
          {S : Finset (A × B) // S ∈ (L.M s).powersetCard L.r'} =>
          goodCoord msg s sub) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro sub _ h
        exact hk h.1
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hT_prob : ∀ (msg : Cslib.BitString b) (T : Finset (Fin L.t)), T.card = q →
      ((Finset.univ.filter fun a : L.AliceInput => ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) /
        (Fintype.card L.AliceInput : ℝ) ≤
      ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by
    intro msg T hTcard
    let sets : ∀ i : Fin L.t, Finset {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} :=
      fun i => if i ∈ T then Finset.univ.filter (fun sub => goodCoord msg i sub) else Finset.univ
    have hfilt_eq : (Finset.univ.filter fun a : L.AliceInput =>
          ∀ s ∈ T, goodCoord msg s (a s)) = Fintype.piFinset sets := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, sets]
      constructor
      · intro h i
        split_ifs with hi
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
        · exact Finset.mem_univ _
      · intro h s hs
        have := h s
        simp only [hs, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
    rw [hfilt_eq, Fintype.card_piFinset, Fintype.card_pi]
    push_cast
    rw [← Finset.prod_div_distrib]
    have hprod_eq : (∏ i : Fin L.t, ((sets i).card : ℝ) /
          (Fintype.card {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} : ℝ)) =
        ∏ i ∈ T, ((Finset.univ.filter fun sub :
          {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} =>
          goodCoord msg i sub).card : ℝ) /
          (Fintype.card {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} : ℝ) := by
      rw [← Finset.prod_subset (Finset.subset_univ T)]
      · refine Finset.prod_congr rfl fun i hi => by simp [sets, hi]
      · intro i _ hi
        simp only [sets, hi, ↓reduceIte, Finset.card_univ]
        have hpos : (0 : ℝ) <
            Fintype.card {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} := by
          exact_mod_cast Fintype.card_pos
        exact div_self hpos.ne'
    rw [hprod_eq]
    calc (∏ i ∈ T, ((Finset.univ.filter fun sub :
            {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} =>
            goodCoord msg i sub).card : ℝ) /
            (Fintype.card {S : Finset (A × B) // S ∈ (L.M i).powersetCard L.r'} : ℝ))
        ≤ ∏ _i ∈ T, ((L.r' : ℝ) / (L.r : ℝ)) ^ k₀ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hcoord_prob msg i)
      _ = (((L.r' : ℝ) / (L.r : ℝ)) ^ k₀) ^ T.card := Finset.prod_const _
      _ = ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by rw [hTcard, ← pow_mul]
  let badAlice : Finset L.AliceInput :=
    Finset.univ.filter fun a =>
      ∃ msg : Cslib.BitString b,
        q ≤ (Finset.univ.filter fun s : Fin L.t => goodCoord msg s (a s)).card
  have hbad_prob : (badAlice.card : ℝ) / (Fintype.card L.AliceInput : ℝ) ≤
      (2 : ℝ) ^ b * (2 : ℝ) ^ L.t * ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by
    have hsub : badAlice ⊆
        (Finset.univ : Finset (Cslib.BitString b)).biUnion fun msg =>
          ((Finset.univ : Finset (Fin L.t)).powersetCard q).biUnion fun T =>
            Finset.univ.filter fun a : L.AliceInput => ∀ s ∈ T, goodCoord msg s (a s) := by
      intro a ha
      simp only [badAlice, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨msg, hq⟩ := ha
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hq
      refine Finset.mem_biUnion.mpr ⟨msg, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ a, fun s hs => (Finset.mem_filter.mp (hTsub hs)).2⟩⟩⟩
    have hcard_le : badAlice.card ≤
        ∑ msg : Cslib.BitString b, ∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
          (Finset.univ.filter fun a : L.AliceInput => ∀ s ∈ T, goodCoord msg s (a s)).card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum fun msg _ => Finset.card_biUnion_le
    have hA_pos : (0 : ℝ) < Fintype.card L.AliceInput := by exact_mod_cast Fintype.card_pos
    have hcard_div : (badAlice.card : ℝ) / (Fintype.card L.AliceInput : ℝ) ≤
        ∑ msg : Cslib.BitString b, ∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
          ((Finset.univ.filter fun a : L.AliceInput => ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) /
            (Fintype.card L.AliceInput : ℝ) := by
      rw [div_le_iff₀ hA_pos, Finset.sum_mul]
      have h1 : ∀ msg : Cslib.BitString b,
          (∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
            ((Finset.univ.filter fun a : L.AliceInput =>
              ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) /
              (Fintype.card L.AliceInput : ℝ)) * (Fintype.card L.AliceInput : ℝ) =
          ∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
            ((Finset.univ.filter fun a : L.AliceInput =>
              ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) := by
        intro msg
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun T _ => div_mul_cancel₀ _ hA_pos.ne'
      simp_rw [h1]
      exact_mod_cast hcard_le
    refine hcard_div.trans ?_
    have hinner : ∀ msg : Cslib.BitString b,
        (∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
          ((Finset.univ.filter fun a : L.AliceInput => ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) /
            (Fintype.card L.AliceInput : ℝ)) ≤
        (2 : ℝ) ^ L.t * ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by
      intro msg
      calc (∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
              ((Finset.univ.filter fun a : L.AliceInput =>
                ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) /
                (Fintype.card L.AliceInput : ℝ))
          ≤ ∑ _T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
              ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) :=
            Finset.sum_le_sum fun T hT => hT_prob msg T (Finset.mem_powersetCard.mp hT).2
        _ = ((((Finset.univ : Finset (Fin L.t)).powersetCard q).card : ℕ) : ℝ) *
              ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ L.t * ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : ((Finset.univ : Finset (Fin L.t)).powersetCard q).card ≤
                (Finset.univ : Finset (Fin L.t)).powerset.card :=
              Finset.card_le_card fun U hU =>
                Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
            rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hle
            exact_mod_cast hle
    calc (∑ msg : Cslib.BitString b, ∑ T ∈ (Finset.univ : Finset (Fin L.t)).powersetCard q,
            ((Finset.univ.filter fun a : L.AliceInput =>
              ∀ s ∈ T, goodCoord msg s (a s)).card : ℝ) /
              (Fintype.card L.AliceInput : ℝ))
        ≤ ∑ _msg : Cslib.BitString b, (2 : ℝ) ^ L.t * ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) :=
          Finset.sum_le_sum fun msg _ => hinner msg
      _ = (Fintype.card (Cslib.BitString b) : ℝ) *
            ((2 : ℝ) ^ L.t * ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) ^ b * (2 : ℝ) ^ L.t * ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q) := by
          have hcardB : Fintype.card (Cslib.BitString b) = 2 ^ b := by
            simp
          rw [hcardB]
          push_cast
          ring
  have hsucc_prob : 1 - η ≤
      (L.dist.toOuterMeasure {p | L.Approximates ρ p.1 p.2 (P.run p.1 p.2)}).toReal := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl L.dist
      {p | L.Approximates ρ p.1 p.2 (P.run p.1 p.2)}
    have heq : {p : L.AliceInput × Fin L.t | L.Approximates ρ p.1 p.2 (P.run p.1 p.2)}ᶜ =
        {p | ¬ L.Approximates ρ p.1 p.2 (P.run p.1 p.2)} := rfl
    rw [heq] at hcompl
    linarith
  have hA_pos : (0 : ℝ) < Fintype.card L.AliceInput := by exact_mod_cast Fintype.card_pos
  have ht_posR : (0 : ℝ) < L.t := by exact_mod_cast L.ht_pos
  have hsucc_eq : (L.dist.toOuterMeasure {p | L.Approximates ρ p.1 p.2 (P.run p.1 p.2)}).toReal =
      (∑ a : L.AliceInput,
        ((Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)).card : ℝ)) /
        ((Fintype.card L.AliceInput : ℝ) * (L.t : ℝ)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    have hweight : ∀ a s, (L.dist (a, s)).toReal =
        1 / ((Fintype.card L.AliceInput : ℝ) * (L.t : ℝ)) := by
      intro a s
      simp only [LambdaSetup.dist, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_prod, Fintype.card_fin, one_div]
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      push_cast
      rfl
    have hsum : ∀ a : L.AliceInput,
        (∑ s : Fin L.t, if (a, s) ∈ {p | L.Approximates ρ p.1 p.2 (P.run p.1 p.2)} then
          (L.dist (a, s)).toReal else 0) =
        ((Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)).card : ℝ) /
          ((Fintype.card L.AliceInput : ℝ) * (L.t : ℝ)) := by
      intro a
      simp_rw [Set.mem_ofPred_eq, hweight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div]
    simp_rw [hsum, ← Finset.sum_div]
  have hsucc_upper :
      (∑ a : L.AliceInput,
        ((Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)).card : ℝ)) /
        ((Fintype.card L.AliceInput : ℝ) * (L.t : ℝ)) ≤
      (1 - η) / 2 + (badAlice.card : ℝ) / (Fintype.card L.AliceInput : ℝ) := by
    have hq_pos : 1 ≤ q := by
      have hpos : (0 : ℝ) < ((1 - η) / 2) * (L.t : ℝ) := by
        have h1m : 0 < 1 - η := sub_pos.mpr hη
        positivity
      exact Nat.ceil_pos.mpr hpos
    have hq_sub_le : ((q - 1 : ℕ) : ℝ) ≤ ((1 - η) / 2) * (L.t : ℝ) := by
      have h1m : 0 < 1 - η := sub_pos.mpr hη
      have hlt : (q : ℝ) < ((1 - η) / 2) * (L.t : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [Nat.cast_sub hq_pos, Nat.cast_one]
      linarith
    have hperA : ∀ a : L.AliceInput,
        ((Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)).card : ℝ) ≤
          ((1 - η) / 2) * (L.t : ℝ) + if a ∈ badAlice then (L.t : ℝ) else 0 := by
      intro a
      by_cases ha : a ∈ badAlice
      · simp only [ha, ↓reduceIte]
        have hle : (Finset.univ.filter fun s : Fin L.t =>
            L.Approximates ρ a s (P.run a s)).card ≤ L.t := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L.t)) _
        have hleR : ((Finset.univ.filter fun s : Fin L.t =>
            L.Approximates ρ a s (P.run a s)).card : ℝ) ≤ (L.t : ℝ) := by exact_mod_cast hle
        have h1m : 0 < 1 - η := sub_pos.mpr hη
        linarith [show (0 : ℝ) ≤ ((1 - η) / 2) * (L.t : ℝ) by positivity]
      · simp only [ha, ↓reduceIte, add_zero]
        have hlt : (Finset.univ.filter fun s : Fin L.t =>
            goodCoord (P.alice a) s (a s)).card < q := by
          simp only [badAlice, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_le] at ha
          exact ha (P.alice a)
        have hsub : (Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)) ⊆
            Finset.univ.filter fun s : Fin L.t => goodCoord (P.alice a) s (a s) :=
          fun s hs => Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, hsucc_imp a s (Finset.mem_filter.mp hs).2⟩
        have hle : (Finset.univ.filter fun s : Fin L.t =>
            L.Approximates ρ a s (P.run a s)).card ≤ q - 1 := by
          have := Finset.card_le_card hsub; omega
        exact (Nat.cast_le.mpr hle).trans hq_sub_le
    have hsum_le : (∑ a : L.AliceInput,
          ((Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)).card : ℝ)) ≤
        (Fintype.card L.AliceInput : ℝ) * (((1 - η) / 2) * (L.t : ℝ)) +
          (badAlice.card : ℝ) * (L.t : ℝ) := by
      calc (∑ a : L.AliceInput,
              ((Finset.univ.filter fun s : Fin L.t => L.Approximates ρ a s (P.run a s)).card : ℝ))
          ≤ ∑ a : L.AliceInput, (((1 - η) / 2) * (L.t : ℝ) +
              if a ∈ badAlice then (L.t : ℝ) else 0) :=
            Finset.sum_le_sum fun a _ => hperA a
        _ = (∑ _a : L.AliceInput, ((1 - η) / 2) * (L.t : ℝ)) +
              ∑ a : L.AliceInput, if a ∈ badAlice then (L.t : ℝ) else 0 := Finset.sum_add_distrib
        _ = (Fintype.card L.AliceInput : ℝ) * (((1 - η) / 2) * (L.t : ℝ)) +
              (badAlice.card : ℝ) * (L.t : ℝ) := by
            have hfilt_bad : (Finset.univ.filter fun a : L.AliceInput => a ∈ badAlice) =
                badAlice := by ext a; simp
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter,
              hfilt_bad, Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (mul_pos hA_pos ht_posR)]
    have hRHS : ((1 - η) / 2 + (badAlice.card : ℝ) / (Fintype.card L.AliceInput : ℝ)) *
        ((Fintype.card L.AliceInput : ℝ) * (L.t : ℝ)) =
        (Fintype.card L.AliceInput : ℝ) * (((1 - η) / 2) * (L.t : ℝ)) +
          (badAlice.card : ℝ) * (L.t : ℝ) := by
      field_simp [hA_pos.ne']
    linarith
  linarith

/-- For any `c > 0` and `C > 0`, `N ^ (c / log (log N))` eventually dominates `C`. -/
theorem rpow_div_log_log_eventually_ge {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → C ≤ (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) := by
  let M : ℝ := max 16 (Real.exp (Real.exp (max 2 (2 * Real.log C / c))))
  refine ⟨Nat.ceil M + 1, ?_, fun N hN => ?_⟩
  · have : (16 : ℝ) ≤ M := le_max_left _ _
    have h1 : (16 : ℝ) ≤ (Nat.ceil M : ℝ) := this.trans (Nat.le_ceil M)
    have h2 : 16 ≤ Nat.ceil M := by exact_mod_cast h1
    omega
  · have hNM : M ≤ (N : ℝ) :=
      (Nat.le_ceil M).trans (by exact_mod_cast (by omega : Nat.ceil M ≤ N))
    have hN16 : (16 : ℝ) ≤ N := (le_max_left _ _).trans hNM
    have hN_pos : (0 : ℝ) < N := by linarith
    have hN_ge_ee : Real.exp (Real.exp (max 2 (2 * Real.log C / c))) ≤ (N : ℝ) :=
      (le_max_right _ _).trans hNM
    have hlogN_ge : Real.exp (max 2 (2 * Real.log C / c)) ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le hN_pos]
      exact hN_ge_ee
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogN_ge
    have hloglogN_ge : max 2 (2 * Real.log C / c) ≤ Real.log (Real.log (N : ℝ)) := by
      rw [Real.le_log_iff_exp_le hlogN_pos]
      exact hlogN_ge
    have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) :=
      lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hloglogN_ge)
    have hquad : (Real.log (Real.log (N : ℝ))) ^ 2 / 2 ≤ Real.log (N : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log (Real.log (N : ℝ))) hloglogN_pos.le 2
      rw [Real.exp_log hlogN_pos] at h1
      simpa [Nat.factorial] using h1
    have hquot : Real.log (Real.log (N : ℝ)) / 2 ≤
        Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
      rw [le_div_iff₀ hloglogN_pos]
      linarith [show Real.log (Real.log (N : ℝ)) / 2 * Real.log (Real.log (N : ℝ)) =
        (Real.log (Real.log (N : ℝ))) ^ 2 / 2 by ring]
    have hlogC_le : Real.log C ≤ (c / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) := by
      have h1 : 2 * Real.log C / c ≤ Real.log (Real.log (N : ℝ)) :=
        (le_max_right _ _).trans hloglogN_ge
      have h2 : Real.log C ≤ c * (Real.log (Real.log (N : ℝ)) / 2) := by
        have h3 := (div_le_iff₀ hc).mp h1
        linarith
      have h4 : c * (Real.log (Real.log (N : ℝ)) / 2) ≤
          c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hquot hc.le
      calc Real.log C ≤ c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := h2.trans h4
        _ = (c / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) := by ring
    rw [Real.rpow_def_of_pos hN_pos, ← Real.exp_log hC]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlogC_le)

/-- Asymptotic transfer from `C₀ * N * t ≤ b` (where `t ≥ N ^ (c / log (log N))` and
`N ≤ n ≤ 4 * N`) to `n ^ (1 + (c / 4) / log (log n)) ≤ b` for all large enough `N`. -/
theorem lower_bound_asymptotic_transfer {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) :
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ (N n t : ℕ) (b : ℝ),
      N₁ ≤ N → N ≤ n → n ≤ 4 * N →
      (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) ≤ (t : ℝ) →
      C₀ * (N : ℝ) * (t : ℝ) ≤ b →
      (n : ℝ) ^ (1 + (c / 4) / Real.log (Real.log (n : ℝ))) ≤ b := by
  obtain ⟨N₁, hN₁_16, hdom⟩ := rpow_div_log_log_eventually_ge (c := c / 2) (C := 4 / C₀)
    (by positivity) (by positivity)
  refine ⟨N₁, hN₁_16, fun N n t b hN hNn hn4N ht hb => ?_⟩
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast (hN₁_16.trans hN)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hn_pos : (0 : ℝ) < n := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hNn
    linarith
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hN_pos]
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogn_ge : Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNn)
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    Real.log_pos (by linarith)
  have hloglogn_ge : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlogN_pos hlogn_ge
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le hloglogN_pos hloglogn_ge
  have hn_le_N2 : (n : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hn4N
    nlinarith
  have hrpow1 : (n : ℝ) ^ ((c / 4) / Real.log (Real.log (n : ℝ))) ≤
      (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hN_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h := Real.log_le_log hn_pos hn_le_N2
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hinv_le : 1 / Real.log (Real.log (n : ℝ)) ≤ 1 / Real.log (Real.log (N : ℝ)) :=
      one_div_le_one_div_of_le hloglogN_pos hloglogn_ge
    calc Real.log (n : ℝ) * ((c / 4) / Real.log (Real.log (n : ℝ)))
        ≤ (2 * Real.log (N : ℝ)) * ((c / 4) / Real.log (Real.log (N : ℝ))) := by
          refine mul_le_mul hlogn_le ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) hloglogN_pos hloglogn_ge
      _ = Real.log (N : ℝ) * ((c / 2) / Real.log (Real.log (N : ℝ))) := by ring
  have h4_le : 4 / C₀ ≤ (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ))) := hdom N hN
  have hn_rpow : (n : ℝ) ^ (1 + (c / 4) / Real.log (Real.log (n : ℝ))) =
      (n : ℝ) * (n : ℝ) ^ ((c / 4) / Real.log (Real.log (n : ℝ))) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  rw [hn_rpow]
  have hprod : (n : ℝ) * (n : ℝ) ^ ((c / 4) / Real.log (Real.log (n : ℝ))) ≤
      C₀ * (N : ℝ) * (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) := by
    have hn4R : (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hn4N
    have hadd_exp : (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ))) *
        (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ))) =
        (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) := by
      rw [← Real.rpow_add hN_pos]
      congr 1; ring
    calc (n : ℝ) * (n : ℝ) ^ ((c / 4) / Real.log (Real.log (n : ℝ)))
        ≤ (4 * (N : ℝ)) * (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ))) :=
          mul_le_mul hn4R hrpow1 (by positivity) (by positivity)
      _ = C₀ * (N : ℝ) * ((4 / C₀) * (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ)))) := by
          field_simp [hC₀.ne']
      _ ≤ C₀ * (N : ℝ) *
            ((N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ))) *
              (N : ℝ) ^ ((c / 2) / Real.log (Real.log (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ = C₀ * (N : ℝ) * (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) := by rw [hadd_exp]
  exact hprod.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hb)

/-- Derive `b ≥ C₀ * N * t` from `goel_one_way_quantitative` for a unit-fraction `δ = 1 / K`
RS setup. -/
theorem msg_bits_ge_of_quantitative {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (L : LambdaSetup A B) {K b : ℕ}
    (hK : 10 ≤ K) {ε η : ℝ} (hε : 0 < ε) (hη : η < 1)
    (hKε : 4 / ε ≤ (K : ℝ))
    (hr_eq : (L.r : ℝ) = (1 / 2 - 1 / (K : ℝ)) * (L.N : ℝ))
    (hr'_eq : (L.r' : ℝ) = (1 / 2 - 2 / (K : ℝ)) * (L.N : ℝ))
    (hN_large : 4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) + 1 ≤
      (L.N : ℝ))
    (P : OneWayProtocol L.AliceInput (Fin L.t)
      (Finset ((A ⊕ Fin (L.N - L.r)) × (B ⊕ Fin (L.N - L.r)))) b)
    (herr : (L.dist.toOuterMeasure
      {p | ¬ L.Approximates (2 / 3 + ε) p.1 p.2 (P.run p.1 p.2)}).toReal ≤ η) :
    (ε * (1 - η) / (4 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) ≤ (b : ℝ) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hK10 : (10 : ℝ) ≤ K := by exact_mod_cast hK
  have h1mη : 0 < 1 - η := sub_pos.mpr hη
  have hη_nn : 0 ≤ η := le_trans ENNReal.toReal_nonneg herr
  have hlog_neg : Real.log ((1 - η) / 2) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith)
  have hN_pos : (0 : ℝ) < L.N := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ 4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hr_pos : 0 < L.r := by
    have : (0 : ℝ) < (L.r : ℝ) := by
      rw [hr_eq]
      have : (0 : ℝ) < 1 / 2 - 1 / (K : ℝ) := by
        have : 1 / (K : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hK10
        linarith
      positivity
    exact_mod_cast this
  have hr_le_N : L.r ≤ L.N := by
    have : (L.r : ℝ) ≤ (L.N : ℝ) := by
      rw [hr_eq]
      have : 1 / 2 - 1 / (K : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
        linarith
      nlinarith
    exact_mod_cast this
  set k₀ : ℕ := Nat.floor (ε * (L.N : ℝ))
  have hk₀_le : (k₀ : ℝ) ≤ (2 / 3 + ε) * ((2 * (L.N - L.r) + L.r' : ℕ) : ℝ) -
      ((2 * (L.N - L.r) : ℕ) : ℝ) := by
    have h1 : (k₀ : ℝ) ≤ ε * (L.N : ℝ) := Nat.floor_le (by positivity)
    have h2 : ((2 * (L.N - L.r) + L.r' : ℕ) : ℝ) = (3 / 2 : ℝ) * (L.N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr_le_N, hr_eq, hr'_eq]
      ring
    have h3 : ((2 * (L.N - L.r) : ℕ) : ℝ) = (1 + 2 / (K : ℝ)) * (L.N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr_le_N, hr_eq]
      ring
    rw [h2, h3]
    have h2K : 2 / (K : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hKpos]
      have := (div_le_iff₀ hε).mp hKε
      linarith
    nlinarith
  have hquant := goel_one_way_quantitative L P hη hr_pos herr hk₀_le
  set q := Nat.ceil (((1 - η) / 2) * (L.t : ℝ))
  have hq_ge : ((1 - η) / 2) * (L.t : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hr'_div_r : (L.r' : ℝ) / (L.r : ℝ) ≤ Real.exp (-2 / (K : ℝ)) := by
    rw [hr'_eq, hr_eq]
    have hden_pos : (0 : ℝ) < 1 / 2 - 1 / (K : ℝ) := by
      have : 1 / (K : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hK10
      linarith
    have hsimp : ((1 / 2 - 2 / (K : ℝ)) * (L.N : ℝ)) / ((1 / 2 - 1 / (K : ℝ)) * (L.N : ℝ)) =
        1 - (1 / (K : ℝ)) / (1 / 2 - 1 / (K : ℝ)) := by
      have hK2 : (K : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hN_pos.ne', hden_pos.ne', hKpos.ne', hK2]
      ring
    rw [hsimp]
    have hle1 : 2 / (K : ℝ) ≤ (1 / (K : ℝ)) / (1 / 2 - 1 / (K : ℝ)) := by
      rw [le_div_iff₀ hden_pos]
      have : 2 / (K : ℝ) * (1 / 2 - 1 / (K : ℝ)) = 1 / (K : ℝ) - 2 / (K : ℝ) ^ 2 := by ring
      linarith [show (0 : ℝ) ≤ 2 / (K : ℝ) ^ 2 by positivity]
    have hexp := Real.add_one_le_exp (-2 / (K : ℝ))
    have hneg2 : -2 / (K : ℝ) = -(2 / (K : ℝ)) := neg_div _ _
    linarith
  have hquant_exp : (1 - η) / 2 ≤
      (2 : ℝ) ^ b * (2 : ℝ) ^ L.t * Real.exp (-(2 / (K : ℝ)) * ((k₀ * q : ℕ) : ℝ)) := by
    refine hquant.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((L.r' : ℝ) / (L.r : ℝ)) ^ (k₀ * q)
        ≤ (Real.exp (-2 / (K : ℝ))) ^ (k₀ * q) :=
          pow_le_pow_left₀ (by positivity) hr'_div_r (k₀ * q)
      _ = Real.exp (-(2 / (K : ℝ)) * ((k₀ * q : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog := Real.log_le_log (by positivity) hquant_exp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  have hk₀_ge : ε * (L.N : ℝ) - 1 ≤ (k₀ : ℝ) := by
    have := Nat.lt_floor_add_one (ε * (L.N : ℝ))
    linarith
  have hk₀_half : (ε / 2) * (L.N : ℝ) ≤ (k₀ : ℝ) := by
    have hN_ge2 : 2 / ε ≤ (L.N : ℝ) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : 2 / ε ≤
          4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) := by
        have h1m_le1 : 1 - η ≤ 1 := by linarith
        have hK1 : (1 : ℝ) ≤ K := by linarith
        have h2 : 2 / ε ≤ 4 * (K : ℝ) / (ε * (1 - η)) * (1 / 2) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hε (by positivity)]
          nlinarith
        have h3 : 4 * (K : ℝ) / (ε * (1 - η)) * (1 / 2) ≤
            4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h2.trans h3
      linarith
    have : 1 ≤ (ε / 2) * (L.N : ℝ) := by
      have := (div_le_iff₀ hε).mp hN_ge2
      linarith
    linarith
  have hprod_ge : ((ε * (1 - η)) / (2 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) ≤
      (2 / (K : ℝ)) * ((k₀ * q : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have hmul : ((ε / 2) * (L.N : ℝ)) * (((1 - η) / 2) * (L.t : ℝ)) ≤ (k₀ : ℝ) * (q : ℝ) :=
      mul_le_mul hk₀_half hq_ge (by positivity) (by positivity)
    have h2K := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / (K : ℝ) by positivity)
    linarith [show (2 / (K : ℝ)) * (((ε / 2) * (L.N : ℝ)) * (((1 - η) / 2) * (L.t : ℝ))) =
      ((ε * (1 - η)) / (2 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) by ring]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hsmall_terms : (L.t : ℝ) * Real.log 2 - Real.log ((1 - η) / 2) ≤
      ((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ L.t := by exact_mod_cast L.ht_pos
    have h1 : (L.t : ℝ) * Real.log 2 - Real.log ((1 - η) / 2) ≤
        (L.t : ℝ) * (Real.log 2 - Real.log ((1 - η) / 2)) := by nlinarith
    have h2 : Real.log 2 - Real.log ((1 - η) / 2) ≤
        ((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ) := by
      have hmul : 4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) ≤
          (L.N : ℝ) := by linarith
      have hpos : 0 < (ε * (1 - η)) / (4 * (K : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hmul hpos.le
      have hcancel : (ε * (1 - η)) / (4 * (K : ℝ)) *
          (4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2))) =
          Real.log 2 - Real.log ((1 - η) / 2) := by
        field_simp [hKpos.ne', hε.ne', h1mη.ne']
      linarith
    have h3 : (L.t : ℝ) * (Real.log 2 - Real.log ((1 - η) / 2)) ≤
        (L.t : ℝ) * (((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [show (L.t : ℝ) * (((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ)) =
      ((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) by ring]
  have hneg_prod : -(2 / (K : ℝ)) * ((k₀ * q : ℕ) : ℝ) =
      -((2 / (K : ℝ)) * ((k₀ * q : ℕ) : ℝ)) := by ring
  have hhalf_eq : ((ε * (1 - η)) / (2 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) =
      2 * (((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ)) := by ring
  have hb_log2 : ((ε * (1 - η)) / (4 * (K : ℝ))) * (L.N : ℝ) * (L.t : ℝ) ≤
      (b : ℝ) * Real.log 2 := by linarith
  have hb_le : (b : ℝ) * Real.log 2 ≤ (b : ℝ) := by
    calc (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
      _ = (b : ℝ) := mul_one _
  exact hb_log2.trans hb_le

/-- **Theorem (`thm:goel-hardness`, main.tex:291–293)**: For every `ε > 0` and constant
distributional error bound `η < 1`, there exists `c > 0` and an infinite family of hard
distributions `λ` (with vertex count `n = 2 N + 2 (N - r) = (3 + 2 δ) N`) such that every
deterministic `(2 / 3 + ε)`-approximation one-way two-party communication protocol with
distributional error at most `η` over `λ` requires a message of length at least
`n ^ (1 + c / log (log n))` bits. -/
theorem goel_one_way_lower_bound {ε η : ℝ} (hε : 0 < ε) (hη : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ (m : ℕ) (L : LambdaSetup (RSVertex m) (RSVertex m)),
      let n := Fintype.card (RSVertex m ⊕ Fin (L.N - L.r)) +
               Fintype.card (RSVertex m ⊕ Fin (L.N - L.r))
      n₀ ≤ n ∧
      ∀ (b : ℕ) (P : OneWayProtocol L.AliceInput (Fin L.t)
          (Finset ((RSVertex m ⊕ Fin (L.N - L.r)) × (RSVertex m ⊕ Fin (L.N - L.r)))) b),
        (L.dist.toOuterMeasure
          {p | ¬ L.Approximates (2 / 3 + ε) p.1 p.2 (P.run p.1 p.2)}).toReal ≤ η →
        (n : ℝ) ^ (1 + c / Real.log (Real.log (n : ℝ))) ≤ (b : ℝ) := by
  classical
  let K : ℕ := max 10 (Nat.ceil (4 / ε))
  have hK10 : 10 ≤ K := le_max_left _ _
  have hKε : 4 / ε ≤ (K : ℝ) :=
    (Nat.le_ceil (4 / ε)).trans (by exact_mod_cast le_max_right 10 _)
  obtain ⟨c_rs, hc_rs, hfamily⟩ := exists_rs_graph_exact_unit_frac hK10
  have h1mη : 0 < 1 - η := sub_pos.mpr hη
  let C₀ : ℝ := ε * (1 - η) / (4 * (K : ℝ))
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨N₁, hN₁_16, htransfer⟩ := lower_bound_asymptotic_transfer hc_rs hC₀
  refine ⟨c_rs / 4, by positivity, fun n₀ => ?_⟩
  let N_min : ℕ := max (max N₁ n₀)
    (Nat.ceil (4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) + 1) + 1)
  let ℓ : ℕ := max ((120 * K) ^ 2) (N_min + 1)
  have hℓ : (120 * K) ^ 2 ≤ ℓ := le_max_left _ _
  let m := 6 * K * ℓ
  let N := m ^ (2 * m)
  let r := N / 2 - N / K
  let r' := N / 2 - 2 * (N / K)
  obtain ⟨G, t, M, M', hNcard, hr_eq, ht_ge, hMc, _, _, hpair_disj, hGpart, hind, _⟩ :=
    hfamily ℓ hℓ
  have hN_ge_ℓ : ℓ ≤ N := by
    have h1 : ℓ ≤ m := by dsimp only [m]; nlinarith
    exact h1.trans (Nat.le_self_pow (by omega : 2 * m ≠ 0) m)
  have hN_ge_Nmin : N_min ≤ N := le_trans (by omega : N_min ≤ N_min + 1)
    ((le_max_right _ _).trans hN_ge_ℓ)
  have hN_ge_N1 : N₁ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN_ge_Nmin
  have hN_ge_n0 : n₀ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN_ge_Nmin
  have ht_pos : 0 < t := by
    have hN_pos : (0 : ℝ) < N := by
      have : 16 ≤ N := hN₁_16.trans hN_ge_N1
      positivity
    have : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) ht_ge
    exact_mod_cast this
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hdvd2 : 2 ∣ N := dvd_pow ⟨3 * K * ℓ, by dsimp only [m]; ring⟩ (by omega : 2 * m ≠ 0)
  have hdvdK : K ∣ N := dvd_pow ⟨6 * ℓ, by dsimp only [m]; ring⟩ (by omega : 2 * m ≠ 0)
  have hr'_eq : (r' : ℝ) = (1 / 2 - 2 / (K : ℝ)) * (N : ℝ) := by
    obtain ⟨q2, hq2⟩ := hdvd2
    obtain ⟨qK, hqK⟩ := hdvdK
    have h1 : N / 2 = q2 := by rw [hq2, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : N / K = qK := by rw [hqK, Nat.mul_div_cancel_left _ (by omega)]
    have hle : 2 * qK ≤ q2 := by nlinarith
    have h1R : (q2 : ℝ) = (N : ℝ) / 2 := by rw [hq2]; push_cast; ring
    have h2R : (qK : ℝ) = (N : ℝ) / (K : ℝ) := by
      rw [hqK]; push_cast
      field_simp [(show (K : ℝ) ≠ 0 by positivity)]
    dsimp only [r']
    rw [h1, h2, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, h1R, h2R]
    ring
  let G_sub : BipartiteGraph (RSVertex m) (RSVertex m) := ⟨Finset.univ.biUnion M⟩
  have hsub_edges : G_sub.edges ⊆ G.edges := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    exact (hGpart e).mpr ⟨i, Finset.mem_union_left _ hi⟩
  have hM_disj : ∀ i j, i ≠ j → Disjoint (M i) (M j) := fun i j hne =>
    (hpair_disj i j hne).mono Finset.subset_union_left Finset.subset_union_left
  have hM_ind : ∀ i, G_sub.IsInducedMatching (M i) := fun i => by
    rw [BipartiteGraph.isInducedMatching_iff_bipartite]
    have hi := BipartiteGraph.isInducedMatching_iff_bipartite.mp (hind i).1
    have hiM := BipartiteGraph.isMatching_iff.mp hi.1
    refine ⟨BipartiteGraph.isMatching_iff.mpr
      ⟨fun e he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩,
        hiM.2.1, hiM.2.2⟩, fun a b hab ha hb => hi.2 a b (hsub_edges hab) ha hb⟩
  have heX_ex : ∀ s : Fin t,
      Nonempty (Fin (N - r) ≃ {b : RSVertex m // b ∉ BipartiteGraph.rightVerts (M s)}) := by
    intro s
    refine Fintype.card_eq.mp ?_
    have hm := (BipartiteGraph.isInducedMatching_iff.mp (hM_ind s)).1
    rw [Fintype.card_fin, Fintype.card_subtype_compl, ← hNcard, Fintype.card_coe,
      hm.card_rightVerts, (hMc s).1]
  have heY_ex : ∀ s : Fin t,
      Nonempty (Fin (N - r) ≃ {a : RSVertex m // a ∉ BipartiteGraph.leftVerts (M s)}) := by
    intro s
    refine Fintype.card_eq.mp ?_
    have hm := (BipartiteGraph.isInducedMatching_iff.mp (hM_ind s)).1
    rw [Fintype.card_fin, Fintype.card_subtype_compl, ← hNcard, Fintype.card_coe,
      hm.card_leftVerts, (hMc s).1]
  let L : LambdaSetup (RSVertex m) (RSVertex m) :=
    { N := N
      r := r
      r' := r'
      t := t
      G_RS := G_sub
      M := M
      cardA := hNcard.symm
      cardB := hNcard.symm
      hr' := by omega
      ht_pos := ht_pos
      hdisj := hM_disj
      hpart := fun e => by simp [G_sub]
      hcard := fun i => (hMc i).1
      hind := hM_ind
      eX := fun s => (heX_ex s).some
      eY := fun s => (heY_ex s).some }
  have htot : Fintype.card (RSVertex m ⊕ Fin (L.N - L.r)) +
      Fintype.card (RSVertex m ⊕ Fin (L.N - L.r)) = 2 * N + 2 * (N - r) := L.totalVertices
  have hr_le_N : r ≤ N := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  refine ⟨m, L, ?_, ?_⟩
  · omega
  · intro b P herr
    have hN_large : 4 * (K : ℝ) / (ε * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) + 1 ≤
        (L.N : ℝ) := by
      have hle : Nat.ceil (4 * (K : ℝ) / (ε * (1 - η)) *
          (Real.log 2 - Real.log ((1 - η) / 2)) + 1) ≤ N :=
        le_trans (by omega) ((le_max_right _ _).trans hN_ge_Nmin)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hb_ge := msg_bits_ge_of_quantitative L hK10 hε hη hKε hr_eq hr'_eq hN_large P herr
    set n := Fintype.card (RSVertex m ⊕ Fin (L.N - L.r)) +
             Fintype.card (RSVertex m ⊕ Fin (L.N - L.r))
    have htot' : n = 2 * N + 2 * (N - r) := htot
    have hNn : N ≤ n := by omega
    have hn4N : n ≤ 4 * N := by omega
    exact htransfer N n t (b : ℝ) hN_ge_N1 hNn hn4N ht_ge (by simpa [C₀] using hb_ge)

end Papers.arxiv_2107_07841
