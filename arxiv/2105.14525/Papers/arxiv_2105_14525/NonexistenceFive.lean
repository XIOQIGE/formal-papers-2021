module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Braun, Dean Crnković, Maarten De
   Boeck, Vedrana Mikulić Crnković, Andrea Švob, "q-analogs of strongly regular graphs",
   arXiv:2105.14525, https://arxiv.org/abs/2105.14525, DOI:
   https://doi.org/10.1016/j.laa.2023.11.001. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2105_14525.QGraph

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonexistence of Strongly Regular `q`-ary Graphs with Parameters `(5, 2, q - 1, 1; q)`

Formalizes the bipartite point-line incidence graph construction, regularity and cardinality
identities, short-cycle exclusion, metric/diameter/girth characterizations, and nonexistence of
strongly regular `q`-ary graphs in `SRG(5, 2, q - 1, 1; q)` from Section 4 (``) of
Braun, Crnković, De Boeck, Mikulić Crnković, and Švob, *q-analogs of strongly regular graphs*
(`arXiv:2105.14525`), proved under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)

- Bipartite incidence graph, degrees, & counts (L338–339): `QGraph.incidenceGraph`,
  `QGraph.isBipartite_incidenceGraph`, `QGraph.not_isCycle_of_length_eq_four_incidenceGraph`,
  `QGraph.IsRegular.incidenceGraph_isRegularOfDegree`,
  `QGraph.IsRGWith.card_projectivization_eq_qBinom`, `QGraph.IsRGWith.natCard_edgeSet_eq_qBinom`.
- Short cycles, distances, spheres, diameter `5`, and girth `10` (L339–347):
  `QGraph.IsSRGWith.neighborSubmodule_injective`,
  `QGraph.IsSRGWith.not_isCycle_of_length_eq_six_incidenceGraph`,
  `QGraph.IsSRGWith.not_quadrangle`,
  `QGraph.IsSRGWith.not_isCycle_of_length_eq_eight_incidenceGraph`,
  `QGraph.IsRegular.dist_incidenceGraph_inl_inl_of_adj`,
  `QGraph.IsSRGWith.dist_incidenceGraph_inl_inl_of_not_le`,
  `QGraph.dist_incidenceGraph_inl_inr_eq_one_iff`,
  `QGraph.IsSRGWith.dist_incidenceGraph_inl_inr_eq_three_iff`,
  `QGraph.IsSRGWith.dist_incidenceGraph_inl_inr_eq_five_iff`,
  `QGraph.IsSRGWith.card_sphere_incidenceGraph_inr`,
  `QGraph.IsSRGWith.dist_incidenceGraph_inr_inr_le_four`,
  `QGraph.IsSRGWith.diam_incidenceGraph_eq_five`, `QGraph.IsSRGWith.girth_incidenceGraph_eq_ten`.
- `` (L334–348): `not_isSRGWith_five_two`, `not_exists_isSRGWith_five_two`.
-/

public section

namespace Papers.arxiv_2105_14525

open scoped Finset LinearAlgebra.Projectivization

/-- Scoped `Fintype` instance on `E.edgeSet` for a finite-dimensional space over a finite field. -/
noncomputable scoped instance instFintypeQGraphEdgeSet {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (E : QGraph F W) : Fintype E.edgeSet :=
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (SetLike.coe : Submodule F W → Set W) SetLike.coe_injective
  Fintype.ofFinite E.edgeSet

namespace QGraph

section IncidenceBasic

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma span_singleton_le_of_mem {U : Submodule F W} {w : W} (hw : w ∈ U) : (F ∙ w) ≤ U :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)

/-- The bipartite point-edge incidence graph of a `q`-ary graph `E` on `ℙ F W ⊕ E.edgeSet`, where
a projective point `p : ℙ F W` is adjacent to an edge `e : E.edgeSet` iff `p.submodule ≤ e.1`. -/
def incidenceGraph (E : QGraph F W) : SimpleGraph (ℙ F W ⊕ E.edgeSet) where
  Adj
    | Sum.inl p, Sum.inr e | Sum.inr e, Sum.inl p => p.submodule ≤ e.1
    | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (p | e) (r | f) h <;> exact h⟩
  loopless := ⟨by rintro (p | e) h <;> exact h⟩

@[simp, grind =] lemma incidenceGraph_adj_inl_inr {E : QGraph F W} {p : ℙ F W} {e : E.edgeSet} :
    E.incidenceGraph.Adj (Sum.inl p) (Sum.inr e) ↔ p.submodule ≤ e.1 := by rfl

@[simp, grind =] lemma incidenceGraph_adj_inr_inl {E : QGraph F W} {e : E.edgeSet} {p : ℙ F W} :
    E.incidenceGraph.Adj (Sum.inr e) (Sum.inl p) ↔ p.submodule ≤ e.1 := by rfl

@[simp] lemma not_incidenceGraph_adj_inl_inl (E : QGraph F W) (p r : ℙ F W) :
    ¬ E.incidenceGraph.Adj (Sum.inl p) (Sum.inl r) := id

@[simp] lemma not_incidenceGraph_adj_inr_inr (E : QGraph F W) (e₁ e₂ : E.edgeSet) :
    ¬ E.incidenceGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := id

/-- The incidence graph `E.incidenceGraph` is bipartite with parts `range Sum.inl` and
`range Sum.inr`. -/
theorem isBipartiteWith_incidenceGraph (E : QGraph F W) :
    E.incidenceGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_iff.mpr fun _ ⟨⟨_, hp⟩, ⟨_, he⟩⟩ ↦ Sum.inl_ne_inr (hp.trans he.symm)
  mem_of_adj := by
    rintro (p | e) (r | f) h
    exacts [h.elim, Or.inl ⟨⟨p, rfl⟩, ⟨f, rfl⟩⟩, Or.inr ⟨⟨e, rfl⟩, ⟨r, rfl⟩⟩, h.elim]

/-- The incidence graph `E.incidenceGraph` is bipartite. -/
theorem isBipartite_incidenceGraph (E : QGraph F W) : E.incidenceGraph.IsBipartite :=
  E.isBipartiteWith_incidenceGraph.isBipartite

private lemma even_length_walk_iff {E : QGraph F W} {u v : ℙ F W ⊕ E.edgeSet}
    (w : E.incidenceGraph.Walk u v) : Even w.length ↔ (u.isLeft ↔ v.isLeft) := by
  induction w with
  | nil => simp
  | @cons a b c hadj _ ih =>
    rcases a with p | e <;> rcases b with r | f <;>
      first | exact hadj.elim |
        (rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]; cases c <;> simp)

/-- Every walk from a point vertex to an edge vertex in `E.incidenceGraph` has odd length. -/
lemma odd_length_walk_inl_inr {E : QGraph F W} {p : ℙ F W} {e : E.edgeSet}
    (w : E.incidenceGraph.Walk (Sum.inl p) (Sum.inr e)) : Odd w.length :=
  Nat.not_even_iff_odd.mp fun h ↦ by simpa using (even_length_walk_iff w).mp h

/-- Every closed walk in `E.incidenceGraph` has even length. -/
lemma even_length_closed_walk_incidenceGraph {E : QGraph F W} {u : ℙ F W ⊕ E.edgeSet}
    (w : E.incidenceGraph.Walk u u) : Even w.length :=
  (even_length_walk_iff w).mpr Iff.rfl

private lemma exists_inl_isCycle_of_isCycle {E : QGraph F W} {u : ℙ F W ⊕ E.edgeSet}
    {c : E.incidenceGraph.Walk u u} (hc : c.IsCycle) :
    ∃ (p₀ : ℙ F W) (c' : E.incidenceGraph.Walk (Sum.inl p₀) (Sum.inl p₀)),
      c'.IsCycle ∧ c'.length = c.length := by
  rcases u with p₀ | e₀; · exact ⟨p₀, c, hc, rfl⟩
  cases c with
  | nil => exact (hc.not_nil .nil).elim
  | @cons _ v _ h₀ w =>
    rcases v with p₀ | _; swap; · exact h₀.elim
    refine ⟨p₀, w.concat h₀, ?_, by simp⟩
    rw [← SimpleGraph.Walk.isCycle_reverse, SimpleGraph.Walk.reverse_concat,
      SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_reverse_iff,
      SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    exact (SimpleGraph.Walk.cons_isCycle_iff w h₀).mp hc

/-- Two distinct projective points contained in an edge `e ∈ E.edgeSet` span `e`. -/
lemma sup_eq_of_le_mem_edgeSet {E : QGraph F W} {p₁ p₂ : ℙ F W} {e : Submodule F W}
    (hne : p₁ ≠ p₂) (he : e ∈ E.edgeSet) (h₁ : p₁.submodule ≤ e) (h₂ : p₂.submodule ≤ e) :
    p₁.submodule ⊔ p₂.submodule = e := by
  have h2 : Module.finrank F e = 2 := E.finrank_eq_two e he
  have : FiniteDimensional F e := Module.finite_of_finrank_pos (by omega)
  have hne' : p₁.submodule ≠ p₂.submodule := fun h ↦ hne (Projectivization.submodule_injective h)
  exact Submodule.eq_of_le_of_finrank_eq (sup_le h₁ h₂)
    (((finrank_sup_eq_two_iff_ne p₁.finrank_submodule p₂.finrank_submodule).mpr hne').trans h2.symm)

/-- The incidence graph `E.incidenceGraph` contains no cycles of length `4`. -/
theorem not_isCycle_of_length_eq_four_incidenceGraph (E : QGraph F W) {u : ℙ F W ⊕ E.edgeSet}
    {c : E.incidenceGraph.Walk u u} (hc : c.IsCycle) : c.length ≠ 4 := by
  intro hlen
  rcases exists_inl_isCycle_of_isCycle hc with ⟨p₁, c', hc', hlen'⟩
  rw [hlen] at hlen'
  rcases c' with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try (simp at hlen'; done)
  rename_i v₁ v₂ v₃
  rcases v₁ with _ | e₁; · exact h₁.elim
  rcases v₂ with p₂ | _; swap; · exact h₂.elim
  rcases v₃ with _ | e₂; · exact h₃.elim
  have hnodup := hc'.support_nodup; simp at hnodup
  have ⟨he₁₂, hp₁₂⟩ : e₁ ≠ e₂ ∧ p₁ ≠ p₂ := by tauto
  exact he₁₂ (Subtype.ext ((sup_eq_of_le_mem_edgeSet hp₁₂ e₁.2 h₁ h₂).symm.trans
    (sup_eq_of_le_mem_edgeSet hp₁₂ e₂.2 h₄ h₃)))

/-- Every cycle in `E.incidenceGraph` has length at least `6`. -/
theorem six_le_length_of_isCycle_incidenceGraph (E : QGraph F W) {u : ℙ F W ⊕ E.edgeSet}
    {c : E.incidenceGraph.Walk u u} (hc : c.IsCycle) : 6 ≤ c.length := by
  have h3 := hc.three_le_length
  have hne4 := E.not_isCycle_of_length_eq_four_incidenceGraph hc
  rcases even_length_closed_walk_incidenceGraph c with ⟨m, hm⟩; omega

/-- In a `k`-regular `q`-ary graph `E`, edges containing a `1`-space `X` are the `2`-spaces between
`X` and `E.neighborSubmodule X`. -/
theorem IsRegular.mem_edgeSet_and_le_iff {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X e : Submodule F W} (hX : Module.finrank F X = 1) :
    (e ∈ E.edgeSet ∧ X ≤ e) ↔ (X ≤ e ∧ e ≤ E.neighborSubmodule X ∧ Module.finrank F e = 2) := by
  have hcompl (h2 : Module.finrank F e = 2) (hXe : X ≤ e) :
      ∃ Y : Submodule F W, Module.finrank F Y = 1 ∧ Y ≤ e ∧ X ≠ Y ∧ X ⊔ Y = e := by
    have : FiniteDimensional F e := Module.finite_of_finrank_pos (by omega)
    rcases exists_finrank_one_sup_eq_of_finrank_eq_two h2 with ⟨A, B, hA, hB, hAB, hAe, hBe, _⟩
    refine if hXA : X = A then ⟨B, hB, hBe, hXA ▸ hAB, ?_⟩ else ⟨A, hA, hAe, hXA, ?_⟩
    · exact Submodule.eq_of_le_of_finrank_eq (sup_le hXe hBe)
        (((finrank_sup_eq_two_iff_ne hX hB).mpr (hXA ▸ hAB)).trans h2.symm)
    · exact Submodule.eq_of_le_of_finrank_eq (sup_le hXe hAe)
        (((finrank_sup_eq_two_iff_ne hX hA).mpr hXA).trans h2.symm)
  refine ⟨fun ⟨he, hXe⟩ ↦ ?_, fun ⟨hXe, heN, h2⟩ ↦ ⟨?_, hXe⟩⟩
  · have h2 := E.finrank_eq_two e he
    rcases hcompl h2 hXe with ⟨Y, hY, _, hXY, hsup⟩
    exact ⟨hXe, hsup ▸ sup_le (self_le_neighborSubmodule hX)
      ((h.sup_mem_edgeSet_iff hX hY hXY).mp (hsup.symm ▸ he)), h2⟩
  · rcases hcompl h2 hXe with ⟨Y, hY, hYe, hXY, hsup⟩
    exact hsup ▸ (h.sup_mem_edgeSet_iff hX hY hXY).mpr (hYe.trans heN)

/-- Distinct adjacent projective points have distance `2` in `E.incidenceGraph`. -/
theorem IsRegular.dist_incidenceGraph_inl_inl_of_adj {E : QGraph F W} {k : ℕ}
    (h : E.IsRegular k) {p r : ℙ F W} (hne : p ≠ r)
    (hle : r.submodule ≤ E.neighborSubmodule p.submodule) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inl r) = 2 := by
  have hadj : E.Adj p.submodule r.submodule :=
    (h.adj_iff_le_neighborSubmodule p.finrank_submodule r.finrank_submodule
      fun heq ↦ hne (Projectivization.submodule_injective heq)).mpr hle
  let w : E.incidenceGraph.Walk (Sum.inl p) (Sum.inl r) :=
    .cons (p := .cons (p := .nil) (v := Sum.inl r) le_sup_right)
      (v := Sum.inr ⟨p.submodule ⊔ r.submodule, hadj.sup_mem⟩) le_sup_left
  have hle2 : E.incidenceGraph.dist (Sum.inl p) (Sum.inl r) ≤ 2 := E.incidenceGraph.dist_le w
  have hgt1 := SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj ⟨w⟩
    (Sum.inl_injective.ne hne) (by simp)
  omega

/-- Point-edge distance `1` characterization in `E.incidenceGraph`: `d(X, Y) = 1 ↔ X ≤ Y`. -/
theorem dist_incidenceGraph_inl_inr_eq_one_iff (E : QGraph F W) (p : ℙ F W) (e : E.edgeSet) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) = 1 ↔ p.submodule ≤ e.1 :=
  E.incidenceGraph.dist_eq_one_iff_adj

private lemma dist_inl_inr_eq_three_of_not_le_of_not_disjoint {E : QGraph F W} {k : ℕ}
    (h : E.IsRegular k) {p : ℙ F W} {e : E.edgeSet} (hnle : ¬ p.submodule ≤ e.1)
    (hndisj : ¬ Disjoint e.1 (E.neighborSubmodule p.submodule)) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) = 3 := by
  rw [Submodule.disjoint_def] at hndisj; push Not at hndisj
  rcases hndisj with ⟨x, hxe, hxN, hx0⟩
  let r : ℙ F W := Projectivization.mk F x hx0
  have hr_sub : r.submodule = (F ∙ x) := Projectivization.submodule_mk x hx0
  have hre : r.submodule ≤ e.1 := hr_sub ▸ span_singleton_le_of_mem hxe
  have hrN : r.submodule ≤ E.neighborSubmodule p.submodule := hr_sub ▸ span_singleton_le_of_mem hxN
  have hne_pr : p ≠ r := fun heq ↦ hnle (heq ▸ hre)
  have hadj_pr : E.Adj p.submodule r.submodule :=
    (h.adj_iff_le_neighborSubmodule p.finrank_submodule r.finrank_submodule
      fun heq ↦ hne_pr (Projectivization.submodule_injective heq)).mpr hrN
  have hadj_re : E.incidenceGraph.Adj (Sum.inl r) (Sum.inr e) := hre
  let w₃ : E.incidenceGraph.Walk (Sum.inl p) (Sum.inr e) :=
    .cons (v := Sum.inr ⟨p.submodule ⊔ r.submodule, hadj_pr.sup_mem⟩) le_sup_left
      (.cons (v := Sum.inl r) le_sup_right (.cons hadj_re .nil))
  have hreach : E.incidenceGraph.Reachable (Sum.inl p) (Sum.inr e) := ⟨w₃⟩
  have hle3 : E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) ≤ 3 := E.incidenceGraph.dist_le w₃
  rcases hreach.exists_walk_length_eq_dist with ⟨w₀, hw₀⟩
  have hne1 : E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) ≠ 1 := fun hd1 ↦
    hnle (E.incidenceGraph.dist_eq_one_iff_adj.mp hd1)
  rcases (hw₀ ▸ odd_length_walk_inl_inr w₀ : Odd _) with ⟨m, hm⟩; omega

end IncidenceBasic

section IncidenceFiniteField

variable {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

omit [Finite F] in
private lemma sup_three_eq_neighborSubmodule {E : QGraph F W} (hreg : E.IsRegular 2)
    {p₁ p₂ p₃ : ℙ F W} {e₁ e₂ : E.edgeSet} (he₁₂ : e₁ ≠ e₂) (hp₁₂ : p₁ ≠ p₂) (hp₂₃ : p₂ ≠ p₃)
    (h₁₁ : p₁.submodule ≤ e₁.1) (h₂₁ : p₂.submodule ≤ e₁.1)
    (h₂₂ : p₂.submodule ≤ e₂.1) (h₃₂ : p₃.submodule ≤ e₂.1) :
    p₁.submodule ⊔ p₂.submodule ⊔ p₃.submodule = E.neighborSubmodule p₂.submodule := by
  have he₁_eq := sup_eq_of_le_mem_edgeSet hp₁₂ e₁.2 h₁₁ h₂₁
  have he₂_eq := sup_eq_of_le_mem_edgeSet hp₂₃ e₂.2 h₂₂ h₃₂
  have hnle : ¬ p₃.submodule ≤ e₁.1 := fun hle ↦ he₁₂ <| Subtype.ext <|
    (Submodule.eq_of_le_of_finrank_eq (he₂_eq ▸ sup_le h₂₁ hle)
      ((E.finrank_eq_two e₂.1 e₂.2).trans (E.finrank_eq_two e₁.1 e₁.2).symm)).symm
  have hinf0 : Module.finrank F ↥(e₁.1 ⊓ p₃.submodule) = 0 := by
    have hle1 : Module.finrank F ↥(e₁.1 ⊓ p₃.submodule) ≤ 1 :=
      p₃.finrank_submodule ▸ Submodule.finrank_mono inf_le_right
    by_contra hne0
    have heq1 : Module.finrank F ↥(e₁.1 ⊓ p₃.submodule) = 1 := by omega
    exact hnle (Submodule.eq_of_le_of_finrank_eq inf_le_right
      (heq1.trans p₃.finrank_submodule.symm) ▸ inf_le_left)
  have hdim3 : Module.finrank F ↥(p₁.submodule ⊔ p₂.submodule ⊔ p₃.submodule) = 3 := by
    rw [he₁_eq]
    have hg := Submodule.finrank_sup_add_finrank_inf_eq e₁.1 p₃.submodule
    rw [E.finrank_eq_two e₁.1 e₁.2, p₃.finrank_submodule, hinf0] at hg; omega
  have hN1 := ((hreg.mem_edgeSet_and_le_iff p₂.finrank_submodule).mp ⟨e₁.2, h₂₁⟩).2.1
  have hN2 := ((hreg.mem_edgeSet_and_le_iff p₂.finrank_submodule).mp ⟨e₂.2, h₂₂⟩).2.1
  exact Submodule.eq_of_le_of_finrank_eq (sup_le (he₁_eq.symm ▸ hN1) (h₃₂.trans hN2))
    (hdim3.trans (hreg.finrank_neighborSubmodule p₂.finrank_submodule).symm)

/-- In `SRG(v, k, l, 1; q)`, there are no four `1`-spaces `X₁, X₂, X₃, X₄` with `X₁ ≠ X₃`,
`X₂ ≠ X₄`, `E.Adj X₁ X₂`, `E.Adj X₂ X₃`, `E.Adj X₃ X₄`, `E.Adj X₄ X₁`, and `¬ E.Adj X₁ X₃`. -/
theorem IsSRGWith.not_quadrangle {E : QGraph F W} {v k l : ℕ} (h : E.IsSRGWith v k l 1)
    {X₁ X₂ X₃ X₄ : Submodule F W} (hne₁₃ : X₁ ≠ X₃) (hne₂₄ : X₂ ≠ X₄)
    (h₁₂ : E.Adj X₁ X₂) (h₂₃ : E.Adj X₂ X₃) (h₃₄ : E.Adj X₃ X₄) (h₄₁ : E.Adj X₄ X₁)
    (hn₁₃ : ¬ E.Adj X₁ X₃) : False := by
  have hncard := h.ncard_neighborVertices_inter_of_not_adj h₁₂.finrank_left h₂₃.finrank_right
    hne₁₃ hn₁₃
  have hsub : ({X₂, X₄} : Set (Submodule F W)) ⊆ E.neighborVertices X₁ ∩ E.neighborVertices X₃ :=
    Set.pair_subset ⟨mem_neighborVertices_iff.mpr ⟨h₁₂.finrank_right, Or.inr h₁₂⟩,
        mem_neighborVertices_iff.mpr ⟨h₂₃.finrank_left, Or.inr h₂₃.symm⟩⟩
      ⟨mem_neighborVertices_iff.mpr ⟨h₄₁.finrank_left, Or.inr h₄₁.symm⟩,
        mem_neighborVertices_iff.mpr ⟨h₃₄.finrank_right, Or.inr h₃₄⟩⟩
  have : Finite W := Module.finite_of_finite F
  have : Finite (Submodule F W) :=
    Finite.of_injective (SetLike.coe : Submodule F W → Set W) SetLike.coe_injective
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne₂₄, hncard] at hle; omega

omit [Finite F] [FiniteDimensional F W] in
/-- Non-adjacent projective points (`r.submodule ≰ E.neighborSubmodule p.submodule`) have distance
`4` in `E.incidenceGraph` whenever `1 ≤ μ`. -/
theorem IsSRGWith.dist_incidenceGraph_inl_inl_of_not_le {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) (hμ : 1 ≤ μ) {p r : ℙ F W}
    (hnle : ¬ r.submodule ≤ E.neighborSubmodule p.submodule) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inl r) = 4 := by
  have hne : p ≠ r := fun heq ↦ hnle (heq ▸ self_le_neighborSubmodule p.finrank_submodule)
  have hne_sub : p.submodule ≠ r.submodule := fun h ↦ hne (Projectivization.submodule_injective h)
  have hnadj : ¬ E.Adj p.submodule r.submodule := fun hadj ↦
    hnle ((h.isRegular.adj_iff_le_neighborSubmodule p.finrank_submodule r.finrank_submodule
      hne_sub).mp hadj)
  have hncard := h.ncard_neighborVertices_inter_of_not_adj p.finrank_submodule r.finrank_submodule
    hne_sub hnadj
  rcases Set.nonempty_of_ncard_ne_zero (s := E.neighborVertices p.submodule ∩
    E.neighborVertices r.submodule) (by omega) with ⟨Z, hZp, hZr⟩
  have hadj_pZ : E.Adj p.submodule Z := (mem_neighborVertices_iff.mp hZp).2.resolve_left fun h0 ↦
    (mem_neighborVertices_iff.mp (h0 ▸ hZr)).2.elim hne_sub fun hrp ↦ hnadj hrp.symm
  have hadj_rZ : E.Adj r.submodule Z :=
    (mem_neighborVertices_iff.mp hZr).2.resolve_left fun h0 ↦ hnadj (h0 ▸ hadj_pZ)
  let s : ℙ F W := Projectivization.mk'' Z hadj_pZ.finrank_right
  have hsZ : s.submodule = Z := Projectivization.submodule_mk'' Z hadj_pZ.finrank_right
  let w₄ : E.incidenceGraph.Walk (Sum.inl p) (Sum.inl r) :=
    .cons (v := Sum.inr ⟨p.submodule ⊔ s.submodule, hsZ.symm ▸ hadj_pZ.sup_mem⟩) le_sup_left
      (.cons (v := Sum.inl s) le_sup_right
        (.cons (v := Sum.inr ⟨r.submodule ⊔ s.submodule, hsZ.symm ▸ hadj_rZ.sup_mem⟩) le_sup_right
          (.cons le_sup_left .nil)))
  have hreach : E.incidenceGraph.Reachable (Sum.inl p) (Sum.inl r) := ⟨w₄⟩
  have hle4 : E.incidenceGraph.dist (Sum.inl p) (Sum.inl r) ≤ 4 := E.incidenceGraph.dist_le w₄
  rcases hreach.exists_walk_length_eq_dist with ⟨w₀, hw₀⟩
  have hpos := hreach.pos_dist_of_ne (Sum.inl_injective.ne hne)
  have hne2 : E.incidenceGraph.dist (Sum.inl p) (Sum.inl r) ≠ 2 := fun hd2 ↦ by
    rw [hd2] at hw₀
    rcases w₀ with _ | ⟨ha, _ | ⟨hb, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hw₀; done)
    rename_i mid; rcases mid with _ | emid; · exact ha.elim
    exact hnadj (adj_iff.mpr ⟨p.finrank_submodule, r.finrank_submodule,
      (sup_eq_of_le_mem_edgeSet hne emid.2 ha hb) ▸ emid.2⟩)
  rcases (hw₀ ▸ (even_length_walk_iff w₀).mpr (by simp) : Even _) with ⟨m, hm⟩; omega

omit [Finite F] [FiniteDimensional F W] in
private lemma dist_inl_inr_eq_five_of_disjoint {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) (hμ : 1 ≤ μ) {p : ℙ F W} {e : E.edgeSet}
    (hdisj : Disjoint e.1 (E.neighborSubmodule p.submodule)) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) = 5 := by
  have h2 : Module.finrank F e.1 = 2 := E.finrank_eq_two e.1 e.2
  have he_ne_bot : e.1 ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h2; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot he_ne_bot with ⟨x, hxe, hx0⟩
  let r : ℙ F W := Projectivization.mk F x hx0
  have hr_sub : r.submodule = (F ∙ x) := Projectivization.submodule_mk x hx0
  have hre : r.submodule ≤ e.1 := hr_sub ▸ span_singleton_le_of_mem hxe
  have hnot_bot {q : ℙ F W} (hqe : q.submodule ≤ e.1)
      (hqN : q.submodule ≤ E.neighborSubmodule p.submodule) : False := by
    have hdim := q.finrank_submodule
    rw [le_bot_iff.mp ((le_inf hqe hqN).trans hdisj.le_bot), finrank_bot] at hdim; omega
  have hd4 : E.incidenceGraph.dist (Sum.inl p) (Sum.inl r) = 4 :=
    h.dist_incidenceGraph_inl_inl_of_not_le hμ (hnot_bot hre)
  have hreach_pr : E.incidenceGraph.Reachable (Sum.inl p) (Sum.inl r) :=
    SimpleGraph.Reachable.of_dist_ne_zero (by omega)
  have hadj_re : E.incidenceGraph.Adj (Sum.inl r) (Sum.inr e) := hre
  have hreach : E.incidenceGraph.Reachable (Sum.inl p) (Sum.inr e) :=
    hreach_pr.trans hadj_re.reachable
  have hle5 : E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) ≤ 5 := by
    have htri := hreach_pr.dist_triangle_left (Sum.inr e)
    have hd1 := E.incidenceGraph.dist_eq_one_iff_adj.mpr hadj_re; omega
  rcases hreach.exists_walk_length_eq_dist with ⟨w₀, hw₀⟩
  have hne1 : E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) ≠ 1 := fun hd1 ↦
    hnot_bot (E.incidenceGraph.dist_eq_one_iff_adj.mp hd1)
      (self_le_neighborSubmodule p.finrank_submodule)
  have hne3 : E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) ≠ 3 := fun hd3 ↦ by
    rw [hd3] at hw₀
    match w₀, hw₀ with
    | .cons (v := Sum.inl _) ha _, _ => exact ha.elim
    | .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) hb _), _ => exact hb.elim
    | .cons (v := Sum.inr e₁) ha (.cons (v := Sum.inl s) hb (.cons hc .nil)), _ =>
      exact hnot_bot hc
        (hb.trans ((h.isRegular.mem_edgeSet_and_le_iff p.finrank_submodule).mp ⟨e₁.2, ha⟩).2.1)
    | .cons _ (.cons _ (.cons _ (.cons _ _))), hw₀ => simp at hw₀
  rcases (hw₀ ▸ odd_length_walk_inl_inr w₀ : Odd _) with ⟨m, hm⟩; omega

omit [Finite F] [FiniteDimensional F W] in
/-- Point-edge distance `3` characterization: `d(X, Y) = 3 ↔ ¬ X ≤ Y ∧ Y ⊓ N_E(X) ≠ ⊥`. -/
theorem IsSRGWith.dist_incidenceGraph_inl_inr_eq_three_iff {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) (hμ : 1 ≤ μ) (p : ℙ F W) (e : E.edgeSet) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) = 3 ↔
      ¬ p.submodule ≤ e.1 ∧ e.1 ⊓ E.neighborSubmodule p.submodule ≠ ⊥ := by
  rw [Ne, ← disjoint_iff]
  by_cases hle : p.submodule ≤ e.1
  · simp [hle, (E.dist_incidenceGraph_inl_inr_eq_one_iff p e).mpr hle]
  · by_cases hdisj : Disjoint e.1 (E.neighborSubmodule p.submodule)
    · simp [hle, hdisj, dist_inl_inr_eq_five_of_disjoint h hμ hdisj]
    · simp [hle, hdisj, dist_inl_inr_eq_three_of_not_le_of_not_disjoint h.isRegular hle hdisj]

omit [Finite F] [FiniteDimensional F W] in
/-- Point-edge distance `5` characterization: `d(X, Y) = 5 ↔ Disjoint Y (N_E(X))`. -/
theorem IsSRGWith.dist_incidenceGraph_inl_inr_eq_five_iff {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) (hμ : 1 ≤ μ) (p : ℙ F W) (e : E.edgeSet) :
    E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) = 5 ↔
      Disjoint e.1 (E.neighborSubmodule p.submodule) := by
  by_cases hdisj : Disjoint e.1 (E.neighborSubmodule p.submodule)
  · simp [hdisj, dist_inl_inr_eq_five_of_disjoint h hμ hdisj]
  · by_cases hle : p.submodule ≤ e.1
    · simp [hdisj, (E.dist_incidenceGraph_inl_inr_eq_one_iff p e).mpr hle]
    · simp [hdisj, dist_inl_inr_eq_three_of_not_le_of_not_disjoint h.isRegular hle hdisj]

omit [Finite F] in
private lemma connected_incidenceGraph {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ)
    (hv : 0 < v) (hμ : 1 ≤ μ) : E.incidenceGraph.Connected := by
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W) (h := 1)
    (by rw [finrank_top, h.finrank_eq]; omega) with ⟨X₀, _, hX₀⟩
  let p₀ : ℙ F W := Projectivization.mk'' X₀ hX₀
  have : Nonempty (ℙ F W ⊕ E.edgeSet) := ⟨Sum.inl p₀⟩
  have hpt (p : ℙ F W) : E.incidenceGraph.Reachable (Sum.inl p₀) (Sum.inl p) := by
    by_cases hp : p₀ = p; · exact hp ▸ .refl _
    by_cases hle : p.submodule ≤ E.neighborSubmodule p₀.submodule
    · exact .of_dist_ne_zero (by rw [h.isRegular.dist_incidenceGraph_inl_inl_of_adj hp hle]; omega)
    · exact .of_dist_ne_zero (by rw [h.dist_incidenceGraph_inl_inl_of_not_le hμ hle]; omega)
  have hreach : ∀ u : ℙ F W ⊕ E.edgeSet, E.incidenceGraph.Reachable (Sum.inl p₀) u
    | Sum.inl p => hpt p
    | Sum.inr e => by
      have h2 := E.finrank_eq_two e.1 e.2
      have hne_bot : e.1 ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h2; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨x, hxe, hx0⟩
      let r : ℙ F W := Projectivization.mk F x hx0
      have hr_sub : r.submodule = (F ∙ x) := Projectivization.submodule_mk x hx0
      have hadj : E.incidenceGraph.Adj (Sum.inl r) (Sum.inr e) :=
        show r.submodule ≤ e.1 from hr_sub ▸ span_singleton_le_of_mem hxe
      exact (hpt r).trans hadj.reachable
  exact SimpleGraph.Connected.mk fun u w ↦ (hreach u).symm.trans (hreach w)

end IncidenceFiniteField

section IncidenceFintype

variable {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

private lemma qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right]; simp [Finset.sum_range_succ]; omega

private lemma qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring

private lemma qBinom_five_one (q : ℕ) : qBinom q 5 1 = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring

/-- Every edge `e : E.edgeSet` is incident with `q + 1` projective points in `E.incidenceGraph`. -/
theorem degree_incidenceGraph_inr (E : QGraph F W) [DecidableRel E.incidenceGraph.Adj]
    (e : E.edgeSet) : E.incidenceGraph.degree (Sum.inr e) = Fintype.card F + 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h1 : E.incidenceGraph.neighborSet (Sum.inr e) =
      Sum.inl '' {p : ℙ F W | p.submodule ≤ e.1} := by
    ext x; rcases x with p | g <;> simp [SimpleGraph.mem_neighborSet]
  have h2 : Projectivization.submodule '' {p : ℙ F W | p.submodule ≤ e.1} =
      {X : Submodule F W | Module.finrank F X = 1 ∧ X ≤ e.1} := by
    ext X; simp only [Set.mem_image, Set.mem_ofPred]
    exact ⟨fun ⟨p, hle, hpX⟩ ↦ hpX ▸ ⟨p.finrank_submodule, hle⟩, fun ⟨hX, hle⟩ ↦
      ⟨Projectivization.mk'' X hX, by rw [Projectivization.submodule_mk'']; exact hle,
        Projectivization.submodule_mk'' X hX⟩⟩
  rw [h1, Set.ncard_image_of_injective _ Sum.inl_injective,
    ← Set.ncard_image_of_injective _ Projectivization.submodule_injective, h2,
    ncard_setOf_finrank_eq_and_le, E.finrank_eq_two e.1 e.2, qBinom_two_one]

/-- In a `k`-regular `q`-ary graph `E`, every projective point `p` has degree `[k]_q`. -/
theorem IsRegular.degree_incidenceGraph_inl {E : QGraph F W} {k : ℕ}
    (h : E.IsRegular k) [DecidableRel E.incidenceGraph.Adj] (p : ℙ F W) :
    E.incidenceGraph.degree (Sum.inl p) = qBinom (Fintype.card F) k 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h1 : E.incidenceGraph.neighborSet (Sum.inl p) =
      Sum.inr '' {g : E.edgeSet | p.submodule ≤ g.1} := by
    ext x; rcases x with r | g <;> simp [SimpleGraph.mem_neighborSet]
  have h2 : Subtype.val '' {g : E.edgeSet | p.submodule ≤ g.1} =
      {e : Submodule F W | p.submodule ≤ e ∧ e ≤ E.neighborSubmodule p.submodule ∧
        Module.finrank F e = Module.finrank F p.submodule + 1} := by
    ext e; simp only [Set.mem_image, Set.mem_ofPred]
    refine ⟨fun ⟨g, hpe, hge⟩ ↦ ?_, fun ⟨hpe, heN, hdim⟩ ↦ ?_⟩
    · subst hge; rw [p.finrank_submodule]
      exact (h.mem_edgeSet_and_le_iff p.finrank_submodule).mp ⟨g.2, hpe⟩
    · rw [p.finrank_submodule] at hdim
      have hmem := (h.mem_edgeSet_and_le_iff p.finrank_submodule).mpr ⟨hpe, heN, hdim⟩
      exact ⟨⟨e, hmem.1⟩, hmem.2, rfl⟩
  rw [h1, Set.ncard_image_of_injective _ Sum.inr_injective,
    ← Set.ncard_image_of_injective _ Subtype.val_injective, h2, ← Nat.card_coe_set_eq]
  refine (Submodule.natCard_le_and_le_and_finrank_eq
    (self_le_neighborSubmodule (E := E) p.finrank_submodule) 1).trans ?_
  rw [Nat.card_eq_fintype_card, h.finrank_neighborSubmodule p.finrank_submodule,
    p.finrank_submodule, Nat.add_sub_cancel_right]

/-- If `E` is `2`-regular, then `E.incidenceGraph` is `(q + 1)`-regular. -/
theorem IsRegular.incidenceGraph_isRegularOfDegree {E : QGraph F W}
    (h : E.IsRegular 2) [DecidableRel E.incidenceGraph.Adj] :
    E.incidenceGraph.IsRegularOfDegree (Fintype.card F + 1)
  | Sum.inl p => by rw [h.degree_incidenceGraph_inl p, qBinom_two_one]
  | Sum.inr e => E.degree_incidenceGraph_inr e

omit [Fintype F] in
private lemma isBipartiteWith_univ_map [Finite F] (E : QGraph F W) :
    E.incidenceGraph.IsBipartiteWith
      ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (ℙ F W ⊕ E.edgeSet)) : Set _)
      ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (ℙ F W ⊕ E.edgeSet)) : Set _) := by
  have hs : ((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (ℙ F W ⊕ E.edgeSet)) :
      Set (ℙ F W ⊕ E.edgeSet)) = Set.range Sum.inl := by ext x; simp
  have ht : ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (ℙ F W ⊕ E.edgeSet)) :
      Set (ℙ F W ⊕ E.edgeSet)) = Set.range Sum.inr := by ext x; simp
  rw [hs, ht]; exact E.isBipartiteWith_incidenceGraph

omit [Fintype F] in
/-- Double counting incident pairs in a `2`-regular `q`-ary graph shows `|ℒ| = |𝒫|`. -/
theorem IsRegular.natCard_edgeSet_eq_natCard_projectivization [Finite F] {E : QGraph F W}
    (h : E.IsRegular 2) : Nat.card E.edgeSet = Nat.card (ℙ F W) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq (isBipartiteWith_univ_map E)
  have hreg := h.incidenceGraph_isRegularOfDegree
  rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_congr rfl fun w _ ↦ hreg w,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
  simp only [Finset.card_map, Finset.card_univ] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hsum.symm

/-- For `E ∈ RG(v, k; q)`, `#(ℙ F W) = [v]_q`. -/
theorem IsRGWith.card_projectivization_eq_qBinom {E : QGraph F W} {v k : ℕ}
    (h : E.IsRGWith v k) : Fintype.card (ℙ F W) = qBinom (Fintype.card F) v 1 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (Projectivization.equivSubmodule F W),
    Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card, h.finrank_eq]

/-- For `E ∈ RG(v, 2; q)`, `Nat.card E.edgeSet = [v]_q`. -/
theorem IsRGWith.natCard_edgeSet_eq_qBinom {E : QGraph F W} {v : ℕ}
    (h : E.IsRGWith v 2) : Nat.card E.edgeSet = qBinom (Fintype.card F) v 1 := by
  rw [h.isRegular.natCard_edgeSet_eq_natCard_projectivization, Nat.card_eq_fintype_card,
    h.card_projectivization_eq_qBinom]

/-- In `SRG(v, 2, q - 1, μ; q)`, adjacent `1`-spaces satisfy `N_E(X) ⊓ N_E(Y) = X ⊔ Y`. -/
theorem IsSRGWith.neighborSubmodule_inf_eq_sup_of_adj {E : QGraph F W} {v μ : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) μ) {X Y : Submodule F W} (hadj : E.Adj X Y) :
    E.neighborSubmodule X ⊓ E.neighborSubmodule Y = X ⊔ Y := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqb := h.qBinom_finrank_inf_of_adj hadj
  have hge2 := E.two_le_finrank_inf_of_adj hadj
  set d := Module.finrank F ↥(E.neighborSubmodule X ⊓ E.neighborSubmodule Y)
  have hd2 : d = 2 := by
    by_contra hne2
    have hmono : qBinom (Fintype.card F) 3 1 ≤ qBinom (Fintype.card F) d 1 := by
      rw [qBinom_one_right, qBinom_one_right]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 3 ≤ d))
    rw [qBinom_three_one, hqb] at hmono
    have hsq : 2 * 2 ≤ Fintype.card F ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    omega
  have hle : X ⊔ Y ≤ E.neighborSubmodule X ⊓ E.neighborSubmodule Y :=
    le_inf (sup_le (self_le_neighborSubmodule hadj.finrank_left)
      (le_neighborSubmodule_of_mem (mem_neighborVertices_iff.mpr ⟨hadj.finrank_right, .inr hadj⟩)))
      (sup_le (le_neighborSubmodule_of_mem (mem_neighborVertices_iff.mpr
        ⟨hadj.finrank_left, .inr hadj.symm⟩)) (self_le_neighborSubmodule hadj.finrank_right))
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (((finrank_sup_eq_two_iff_ne hadj.finrank_left hadj.finrank_right).mpr hadj.ne).trans
      hd2.symm)).symm

/-- In `SRG(v, 2, q - 1, μ; q)`, no two distinct `1`-spaces have the same neighborhood subspace. -/
theorem IsSRGWith.neighborSubmodule_injective {E : QGraph F W} {v μ : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) μ) {X Y : Submodule F W}
    (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1)
    (heq : E.neighborSubmodule X = E.neighborSubmodule Y) : X = Y := by
  by_contra hne
  have hinf := h.neighborSubmodule_inf_eq_sup_of_adj
    ((h.isRegular.adj_iff_le_neighborSubmodule hX hY hne).mpr (heq ▸ self_le_neighborSubmodule hY))
  rw [← heq, inf_idem] at hinf
  have hdim := congrArg (fun U : Submodule F W ↦ Module.finrank F U) hinf
  rw [h.isRegular.finrank_neighborSubmodule hX, (finrank_sup_eq_two_iff_ne hX hY).mpr hne] at hdim
  omega

/-- In `SRG(v, 2, q - 1, μ; q)`, `E.incidenceGraph` contains no cycles of length `6`. -/
theorem IsSRGWith.not_isCycle_of_length_eq_six_incidenceGraph {E : QGraph F W} {v μ : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) μ) {u : ℙ F W ⊕ E.edgeSet}
    {c : E.incidenceGraph.Walk u u} (hc : c.IsCycle) : c.length ≠ 6 := by
  intro hlen
  rcases exists_inl_isCycle_of_isCycle hc with ⟨p₁, c', hc', hlen'⟩
  rw [hlen] at hlen'
  rcases c' with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen'; done)
  rename_i v₁ v₂ v₃ v₄ v₅
  rcases v₁ with _ | e₁; · exact h₁.elim
  rcases v₂ with p₂ | _; swap; · exact h₂.elim
  rcases v₃ with _ | e₂; · exact h₃.elim
  rcases v₄ with p₃ | _; swap; · exact h₄.elim
  rcases v₅ with _ | e₃; · exact h₅.elim
  have hnodup := hc'.support_nodup; simp at hnodup
  have ⟨he₁₂, he₂₃, hp₁₂, hp₂₃, hp₃₁⟩ :
      e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₃ ≠ p₁ := by tauto
  have hN₂ := sup_three_eq_neighborSubmodule h.isRegular he₁₂ hp₁₂ hp₂₃ h₁ h₂ h₃ h₄
  have hN₃ := sup_three_eq_neighborSubmodule h.isRegular he₂₃ hp₂₃ hp₃₁ h₃ h₄ h₅ h₆
  have hsup : p₁.submodule ⊔ p₂.submodule ⊔ p₃.submodule =
      p₂.submodule ⊔ p₃.submodule ⊔ p₁.submodule := by ac_rfl
  exact hp₂₃ (Projectivization.submodule_injective (h.neighborSubmodule_injective
    p₂.finrank_submodule p₃.finrank_submodule (hN₂.symm.trans (hsup.trans hN₃))))

/-- In `SRG(v, 2, q - 1, 1; q)`, `E.incidenceGraph` contains no cycles of length `8`. -/
theorem IsSRGWith.not_isCycle_of_length_eq_eight_incidenceGraph {E : QGraph F W} {v : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) 1) {u : ℙ F W ⊕ E.edgeSet}
    {c : E.incidenceGraph.Walk u u} (hc : c.IsCycle) : c.length ≠ 8 := by
  intro hlen
  rcases exists_inl_isCycle_of_isCycle hc with ⟨p₁, c', hc', hlen'⟩
  rw [hlen] at hlen'
  rcases c' with
    _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | ⟨h₇, _ | ⟨h₈, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen'; done)
  rename_i v₁ v₂ v₃ v₄ v₅ v₆ v₇
  rcases v₁ with _ | e₁; · exact h₁.elim
  rcases v₂ with p₂ | _; swap; · exact h₂.elim
  rcases v₃ with _ | e₂; · exact h₃.elim
  rcases v₄ with p₃ | _; swap; · exact h₄.elim
  rcases v₅ with _ | e₃; · exact h₅.elim
  rcases v₆ with p₄ | _; swap; · exact h₆.elim
  rcases v₇ with _ | e₄; · exact h₇.elim
  have hnodup := hc'.support_nodup; simp at hnodup
  have ⟨he₁₂, hp₁₂, hp₁₃, hp₂₃, hp₂₄, hp₃₄, hp₄₁⟩ :
      e₁ ≠ e₂ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧ p₄ ≠ p₁ := by tauto
  have hadj {p r : ℙ F W} {e : E.edgeSet} (hne : p ≠ r) (hp : p.submodule ≤ e.1)
      (hr : r.submodule ≤ e.1) : E.Adj p.submodule r.submodule :=
    adj_iff.mpr ⟨p.finrank_submodule, r.finrank_submodule,
      (sup_eq_of_le_mem_edgeSet hne e.2 hp hr) ▸ e.2⟩
  have hnadj₁₃ : ¬ E.Adj p₁.submodule p₃.submodule := fun hadj₁₃ ↦ by
    have hN₂ := sup_three_eq_neighborSubmodule h.isRegular he₁₂ hp₁₂ hp₂₃ h₁ h₂ h₃ h₄
    have hsub₁ : p₁.submodule ⊔ p₂.submodule ⊔ p₃.submodule ≤ E.neighborSubmodule p₁.submodule :=
      sup_le (sup_le (self_le_neighborSubmodule p₁.finrank_submodule)
        (le_neighborSubmodule_of_mem (mem_neighborVertices_iff.mpr
          ⟨p₂.finrank_submodule, .inr (hadj hp₁₂ h₁ h₂)⟩)))
        (le_neighborSubmodule_of_mem (mem_neighborVertices_iff.mpr
          ⟨p₃.finrank_submodule, .inr hadj₁₃⟩))
    have hdim3 : Module.finrank F ↥(p₁.submodule ⊔ p₂.submodule ⊔ p₃.submodule) = 3 := by
      rw [hN₂, h.isRegular.finrank_neighborSubmodule p₂.finrank_submodule]
    have hN₁ := Submodule.eq_of_le_of_finrank_eq hsub₁
      (hdim3.trans (h.isRegular.finrank_neighborSubmodule p₁.finrank_submodule).symm)
    exact hp₁₂ (Projectivization.submodule_injective (h.neighborSubmodule_injective
      p₁.finrank_submodule p₂.finrank_submodule (hN₁.symm.trans hN₂)))
  exact h.not_quadrangle (fun heq ↦ hp₁₃ (Projectivization.submodule_injective heq))
    (fun heq ↦ hp₂₄ (Projectivization.submodule_injective heq))
    (hadj hp₁₂ h₁ h₂) (hadj hp₂₃ h₃ h₄) (hadj hp₃₄ h₅ h₆) (hadj hp₄₁ h₇ h₈) hnadj₁₃

/-- In `SRG(v, 2, q - 1, 1; q)`, every cycle in `E.incidenceGraph` has length at least `10`. -/
theorem IsSRGWith.ten_le_length_of_isCycle_incidenceGraph {E : QGraph F W} {v : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) 1) {u : ℙ F W ⊕ E.edgeSet}
    {c : E.incidenceGraph.Walk u u} (hc : c.IsCycle) : 10 ≤ c.length := by
  have h6 := E.six_le_length_of_isCycle_incidenceGraph hc
  have hne6 := h.not_isCycle_of_length_eq_six_incidenceGraph hc
  have hne8 := h.not_isCycle_of_length_eq_eight_incidenceGraph hc
  rcases even_length_closed_walk_incidenceGraph c with ⟨m, hm⟩; omega

private lemma unique_pred_of_dist_le_four {E : QGraph F W} {v : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) 1) (hv : 0 < v)
    (o x y₁ y₂ : ℙ F W ⊕ E.edgeSet) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (hx : E.incidenceGraph.dist o x = r)
    (hxy₁ : E.incidenceGraph.Adj x y₁) (hxy₂ : E.incidenceGraph.Adj x y₂)
    (hy₁ : E.incidenceGraph.dist o y₁ = r - 1) (hy₂ : E.incidenceGraph.dist o y₂ = r - 1) :
    y₁ = y₂ := by
  classical
  by_contra hne
  have hconn := connected_incidenceGraph h hv (le_refl 1)
  rcases hconn.exists_path_of_dist y₁ o with ⟨p₁, _, hp₁_len⟩
  rcases hconn.exists_path_of_dist o y₂ with ⟨p₂, _, hp₂_len⟩
  rw [E.incidenceGraph.dist_comm, hy₁] at hp₁_len; rw [hy₂] at hp₂_len
  let w₀ := p₁.append p₂
  have hx_not_supp : x ∉ w₀.support := fun hx_mem ↦ by
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append p₁ p₂ ▸ hx_mem) with hx₁ | hx₂
    · have hxr : x ∈ p₁.reverse.support := by simp [hx₁]
      have h1 := E.incidenceGraph.dist_le (p₁.reverse.takeUntil x hxr)
      have h2 := p₁.reverse.length_takeUntil_le_length hxr
      rw [SimpleGraph.Walk.length_reverse, hp₁_len] at h2; omega
    · have hx₂' := List.mem_of_mem_tail hx₂
      have h1 := E.incidenceGraph.dist_le (p₂.takeUntil x hx₂')
      have h2 := p₂.length_takeUntil_le_length hx₂'; rw [hp₂_len] at h2; omega
  let q := w₀.concat hxy₂.symm
  have hb_no_edge : s(x, y₁) ∉ q.bypass.edges := fun he ↦ by
    have heq := q.edges_bypass_subset_edges he
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at heq
    rcases heq with he₀ | he_eq
    · exact hx_not_supp ((SimpleGraph.Walk.mem_support_iff_exists_mem_edges (p := w₀)).mpr
        (Or.inr ⟨s(x, y₁), he₀, Sym2.mem_mk_left x y₁⟩))
    · rcases Sym2.eq_iff.mp he_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact E.incidenceGraph.loopless.irrefl x hxy₂
      · exact hne rfl
  let c := SimpleGraph.Walk.cons hxy₁ q.bypass
  have hc : c.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff q.bypass hxy₁).mpr ⟨q.bypass_isPath, hb_no_edge⟩
  have hblen : q.bypass.length ≤ q.length := by simpa using q.darts_bypass_sublist_darts.length_le
  have hqlen : q.length = (r - 1) + (r - 1) + 1 := by simp [q, w₀, hp₁_len, hp₂_len]
  have hclen : c.length = q.bypass.length + 1 := rfl
  have h10 := h.ten_le_length_of_isCycle_incidenceGraph hc; omega

private lemma exists_adj_dist_pred {E : QGraph F W} {v : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) 1) (hv : 0 < v)
    (o x : ℙ F W ⊕ E.edgeSet) {r : ℕ} (hr1 : 1 ≤ r) (hx : E.incidenceGraph.dist o x = r) :
    ∃ y, E.incidenceGraph.Adj x y ∧ E.incidenceGraph.dist o y = r - 1 := by
  have hconn := connected_incidenceGraph h hv (le_refl 1)
  rcases hconn.exists_path_of_dist x o with ⟨w, _, hw⟩
  rw [E.incidenceGraph.dist_comm, hx] at hw
  cases w with
  | nil => simp at hw; omega
  | @cons _ y _ hxy w' =>
    have hle : E.incidenceGraph.dist o y ≤ r - 1 := by
      rw [E.incidenceGraph.dist_comm]; have := E.incidenceGraph.dist_le w'
      simp only [SimpleGraph.Walk.length_cons] at hw; omega
    have htri := hconn.dist_triangle (u := o) (v := y) (w := x)
    have hd1 := E.incidenceGraph.dist_eq_one_iff_adj.mpr hxy.symm
    exact ⟨y, hxy, by omega⟩

private lemma dist_adj_eq_pred_or_succ {E : QGraph F W} {v : ℕ}
    (h : E.IsSRGWith v 2 (Fintype.card F - 1) 1) (hv : 0 < v)
    (o x y : ℙ F W ⊕ E.edgeSet) (hadj : E.incidenceGraph.Adj x y) :
    E.incidenceGraph.dist o y + 1 = E.incidenceGraph.dist o x ∨
      E.incidenceGraph.dist o y = E.incidenceGraph.dist o x + 1 := by
  have hconn := connected_incidenceGraph h hv (le_refl 1)
  rcases hadj.diff_dist_adj (u := o) with heq | hsucc | hpred
  · rcases hconn.exists_path_of_dist o x with ⟨wx, _, hwx⟩
    rcases hconn.exists_path_of_dist o y with ⟨wy, _, hwy⟩
    have hpx := even_length_walk_iff wx; have hpy := even_length_walk_iff wy
    rw [hwx, ← heq, ← hwy, hpy] at hpx
    rcases o with _ | _ <;> rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all
  · exact Or.inr hsucc
  · have hne0 : E.incidenceGraph.dist o x ≠ 0 := fun h0 ↦ by
      have hox : o = x := hconn.dist_eq_zero_iff.mp h0
      subst hox
      rw [SimpleGraph.dist_self, E.incidenceGraph.dist_eq_one_iff_adj.mpr hadj] at hpred; omega
    exact Or.inl (by omega)

/-- Sphere cardinalities around any vertex `o` in `E.incidenceGraph` for `SRG(5, 2, q - 1, 1; q)`:
for `1 ≤ r ≤ 4`, there are `(q + 1) * q ^ (r - 1)` vertices at distance `r` from `o`. -/
theorem IsSRGWith.card_sphere_incidenceGraph {E : QGraph F W}
    (h : E.IsSRGWith 5 2 (Fintype.card F - 1) 1) (o : ℙ F W ⊕ E.edgeSet)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    #(Finset.univ.filter fun x ↦ E.incidenceGraph.dist o x = r) =
      (Fintype.card F + 1) * Fintype.card F ^ (r - 1) := by
  classical
  have hreg := h.isRegular.incidenceGraph_isRegularOfDegree
  let S (k : ℕ) : Finset (ℙ F W ⊕ E.edgeSet) :=
    Finset.univ.filter fun x ↦ E.incidenceGraph.dist o x = k
  have hS1 : #(S 1) = Fintype.card F + 1 := by
    rw [show S 1 = E.incidenceGraph.neighborFinset o by
      ext x; simp [S, SimpleGraph.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]]
    exact hreg o
  have hpred_one {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (x : ℙ F W ⊕ E.edgeSet)
      (hx : E.incidenceGraph.dist o x = m) :
      #(S (m - 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y) = 1 := by
    rcases exists_adj_dist_pred h (by omega) o x hm1 hx with ⟨y₀, hxy₀, hy₀⟩
    refine Finset.card_eq_one.mpr ⟨y₀, Finset.ext fun y ↦ ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hxy⟩ ↦ unique_pred_of_dist_le_four h (by omega) o x y y₀ hm1 hm4
      hx hxy hxy₀ hy hy₀, fun hy ↦ hy ▸ ⟨hy₀, hxy₀⟩⟩
  have hstep {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : #(S (k + 1)) = #(S k) * Fintype.card F := by
    have hsucc_card (x : ℙ F W ⊕ E.edgeSet) (hx : x ∈ S k) :
        #(S (k + 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y) = Fintype.card F := by
      have hxk : E.incidenceGraph.dist o x = k := (Finset.mem_filter.mp hx).2
      have hpart : E.incidenceGraph.neighborFinset x =
          (S (k - 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y) ∪
            (S (k + 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y) := by
        ext y; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun hxy ↦ (dist_adj_eq_pred_or_succ h (by omega) o x y hxy).elim
          (fun h1 ↦ .inl ⟨by omega, hxy⟩) (fun h2 ↦ .inr ⟨by rw [h2, hxk], hxy⟩),
          fun hy ↦ hy.elim And.right And.right⟩
      have hdisj : Disjoint (S (k - 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y)
          (S (k + 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y) := by
        rw [Finset.disjoint_left]; intro y hy₁ hy₂
        have d₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
        have d₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2; omega
      have hdeg : #(E.incidenceGraph.neighborFinset x) = Fintype.card F + 1 := hreg x
      rw [hpart, Finset.card_union_of_disjoint hdisj, hpred_one hk1 (by omega) x hxk] at hdeg
      omega
    have hup_card (y : ℙ F W ⊕ E.edgeSet) (hy : y ∈ S (k + 1)) :
        #(S k |>.filter fun x ↦ E.incidenceGraph.Adj x y) = 1 := by
      have hyk := (Finset.mem_filter.mp hy).2
      simpa only [SimpleGraph.adj_comm, Nat.add_sub_cancel] using
        hpred_one (by omega : 1 ≤ k + 1) (by omega) y hyk
    have hsum : ∑ x ∈ S k, #(S (k + 1) |>.filter fun y ↦ E.incidenceGraph.Adj x y) =
        ∑ y ∈ S (k + 1), #(S k |>.filter fun x ↦ E.incidenceGraph.Adj x y) := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun x hx ↦ hsucc_card x hx, Finset.sum_const, smul_eq_mul,
      Finset.sum_congr rfl fun y hy ↦ hup_card y hy, Finset.sum_const, smul_eq_mul, mul_one]
      at hsum
    exact hsum.symm
  change #(S r) = (Fintype.card F + 1) * Fintype.card F ^ (r - 1)
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
  · simp [hS1]
  · rw [hstep (by omega) (by omega), hS1]; ring
  · rw [hstep (by omega) (by omega), hstep (by omega) (by omega), hS1]; ring
  · rw [hstep (by omega) (by omega), hstep (by omega) (by omega),
      hstep (by omega) (by omega), hS1]; ring

/-- Sphere cardinalities around an edge vertex `Sum.inr e` in `E.incidenceGraph` (`1 ≤ r ≤ 4`). -/
theorem IsSRGWith.card_sphere_incidenceGraph_inr {E : QGraph F W}
    (h : E.IsSRGWith 5 2 (Fintype.card F - 1) 1) (e : E.edgeSet)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    #(Finset.univ.filter fun x ↦ E.incidenceGraph.dist (Sum.inr e) x = r) =
      (Fintype.card F + 1) * Fintype.card F ^ (r - 1) :=
  h.card_sphere_incidenceGraph (Sum.inr e) hr1 hr4

/-- In `SRG(5, 2, q - 1, 1; q)`, any two edges are at distance at most `4` in `E.incidenceGraph`. -/
theorem IsSRGWith.dist_incidenceGraph_inr_inr_le_four {E : QGraph F W}
    (h : E.IsSRGWith 5 2 (Fintype.card F - 1) 1) (e₁ e₂ : E.edgeSet) :
    E.incidenceGraph.dist (Sum.inr e₁) (Sum.inr e₂) ≤ 4 := by
  classical
  have hconn := connected_incidenceGraph h (by omega) (le_refl 1)
  let S (k : ℕ) : Finset (ℙ F W ⊕ E.edgeSet) :=
    Finset.univ.filter fun x ↦ E.incidenceGraph.dist (Sum.inr e₁) x = k
  let L : Finset (ℙ F W ⊕ E.edgeSet) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hsub (k : ℕ) (hk : Even k) : S k ⊆ L := fun x hx ↦ by
    rcases hconn.exists_path_of_dist (Sum.inr e₁) x with ⟨w, _, hw⟩
    have hp := (even_length_walk_iff w).mp (hw ▸ (Finset.mem_filter.mp hx).2 ▸ hk)
    rcases x with p | f; · simp at hp
    exact Finset.mem_map.mpr ⟨f, Finset.mem_univ f, rfl⟩
  have hS0 : #(S 0) = 1 := Finset.card_eq_one.mpr ⟨Sum.inr e₁, Finset.ext fun x ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hconn.dist_eq_zero_iff, eq_comm]⟩
  have hS2 := h.card_sphere_incidenceGraph_inr e₁ (r := 2) (by omega) (by omega)
  have hS4 := h.card_sphere_incidenceGraph_inr e₁ (r := 4) (by omega) (by omega)
  have hdisj (a b : ℕ) (hab : a ≠ b) : Disjoint (S a) (S b) :=
    Finset.disjoint_filter.mpr fun _ _ da db ↦ hab (da ▸ db)
  have hunion_sub : S 0 ∪ S 2 ∪ S 4 ⊆ L :=
    Finset.union_subset (Finset.union_subset (hsub 0 ⟨0, rfl⟩) (hsub 2 ⟨1, rfl⟩)) (hsub 4 ⟨2, rfl⟩)
  have hL_card : #L =
      Fintype.card F ^ 4 + Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
    simp only [L, Finset.card_map, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, h.isRGWith.natCard_edgeSet_eq_qBinom, qBinom_five_one]
  have hunion_card : #(S 0 ∪ S 2 ∪ S 4) = #L := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj 0 4 (by omega), hdisj 2 4 (by omega)⟩),
      Finset.card_union_of_disjoint (hdisj 0 2 (by omega)), hS0, hS2, hS4, hL_card]
    ring
  have hmem : Sum.inr e₂ ∈ S 0 ∪ S 2 ∪ S 4 :=
    Finset.eq_of_subset_of_card_le hunion_sub (hunion_card ▸ le_rfl) ▸
      Finset.mem_map.mpr ⟨e₂, Finset.mem_univ e₂, rfl⟩
  simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with (hd | hd) | hd <;> omega

/-- In `SRG(5, 2, q - 1, 1; q)`, the incidence graph `E.incidenceGraph` has diameter `5`. -/
theorem IsSRGWith.diam_incidenceGraph_eq_five {E : QGraph F W}
    (h : E.IsSRGWith 5 2 (Fintype.card F - 1) 1) : E.incidenceGraph.diam = 5 := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hconn := connected_incidenceGraph h (by omega) (le_refl 1)
  have : Nonempty (ℙ F W ⊕ E.edgeSet) := hconn.nonempty
  have hediam_ne_top := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hpt_ed (p : ℙ F W) (e : E.edgeSet) : E.incidenceGraph.dist (Sum.inl p) (Sum.inr e) ≤ 5 := by
    by_cases hdisj : Disjoint e.1 (E.neighborSubmodule p.submodule)
    · rw [(h.dist_incidenceGraph_inl_inr_eq_five_iff (le_refl 1) p e).mpr hdisj]
    · by_cases hle : p.submodule ≤ e.1
      · rw [(E.dist_incidenceGraph_inl_inr_eq_one_iff p e).mpr hle]; omega
      · rw [dist_inl_inr_eq_three_of_not_le_of_not_disjoint h.isRegular hle hdisj]; omega
  have hall_le5 : ∀ u w : ℙ F W ⊕ E.edgeSet, E.incidenceGraph.dist u w ≤ 5
    | Sum.inl p, Sum.inl r => by
      by_cases hpr : p = r; · subst hpr; simp
      by_cases hle : r.submodule ≤ E.neighborSubmodule p.submodule
      · rw [h.isRegular.dist_incidenceGraph_inl_inl_of_adj hpr hle]; omega
      · rw [h.dist_incidenceGraph_inl_inl_of_not_le (le_refl 1) hle]; omega
    | Sum.inl p, Sum.inr e => hpt_ed p e
    | Sum.inr e, Sum.inl r =>
      by rw [E.incidenceGraph.dist_comm]; exact hpt_ed r e
    | Sum.inr e₁, Sum.inr e₂ => (h.dist_incidenceGraph_inr_inr_le_four e₁ e₂).trans (by omega)
  have hcardL : Fintype.card E.edgeSet =
      Fintype.card F ^ 4 + Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, h.isRGWith.natCard_edgeSet_eq_qBinom, qBinom_five_one]
  obtain ⟨e₀⟩ : Nonempty E.edgeSet := Fintype.card_pos_iff.mp (by omega)
  let S (k : ℕ) : Finset (ℙ F W ⊕ E.edgeSet) :=
    Finset.univ.filter fun x ↦ E.incidenceGraph.dist (Sum.inr e₀) x = k
  let Pset : Finset (ℙ F W ⊕ E.edgeSet) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hlt : #(S 1 ∪ S 3) < #Pset := by
    have hle := Finset.card_union_le (S 1) (S 3)
    have hS1 := h.card_sphere_incidenceGraph_inr e₀ (r := 1) (by omega) (by omega)
    have hS3 := h.card_sphere_incidenceGraph_inr e₀ (r := 3) (by omega) (by omega)
    change #(S 1) = (Fintype.card F + 1) * Fintype.card F ^ 0 at hS1
    change #(S 3) = (Fintype.card F + 1) * Fintype.card F ^ 2 at hS3
    rw [hS1, hS3] at hle
    simp only [Pset, Finset.card_map, Finset.card_univ,
      h.isRGWith.card_projectivization_eq_qBinom, qBinom_five_one]
    have hq0 : Fintype.card F ^ 0 = 1 := rfl
    have hq4 : 1 ≤ Fintype.card F ^ 4 := Nat.one_le_pow 4 _ (by omega)
    nlinarith
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨x, hxP, hx_not⟩
  rcases Finset.mem_map.mp hxP with ⟨p₀, _, rfl⟩
  simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    Function.Embedding.coeFn_mk] at hx_not
  rw [E.incidenceGraph.dist_comm] at hx_not
  rcases hconn.exists_path_of_dist (Sum.inl p₀) (Sum.inr e₀) with ⟨w, _, hw⟩
  have hle5_p := hall_le5 (Sum.inl p₀) (Sum.inr e₀)
  have hd5 : E.incidenceGraph.dist (Sum.inl p₀) (Sum.inr e₀) = 5 := by
    rcases (hw ▸ odd_length_walk_inl_inr w : Odd _) with ⟨m, hm⟩; omega
  have hge5 : 5 ≤ E.incidenceGraph.diam := hd5 ▸ E.incidenceGraph.dist_le_diam hediam_ne_top
  rcases E.incidenceGraph.exists_dist_eq_diam with ⟨u, w, huw⟩
  have hle5_d : E.incidenceGraph.diam ≤ 5 := huw ▸ hall_le5 u w
  omega

/-- In `SRG(5, 2, q - 1, 1; q)`, the incidence graph `E.incidenceGraph` has girth `10`. -/
theorem IsSRGWith.girth_incidenceGraph_eq_ten {E : QGraph F W}
    (h : E.IsSRGWith 5 2 (Fintype.card F - 1) 1) : E.incidenceGraph.girth = 10 := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hconn := connected_incidenceGraph h (by omega) (le_refl 1)
  have : Nonempty (ℙ F W ⊕ E.edgeSet) := hconn.nonempty
  have hP := h.isRGWith.card_projectivization_eq_qBinom
  have hL : Fintype.card E.edgeSet = qBinom (Fintype.card F) 5 1 := by
    rw [← Nat.card_eq_fintype_card, h.isRGWith.natCard_edgeSet_eq_qBinom]
  have hnot_acyc : ¬ E.incidenceGraph.IsAcyclic := by
    have hedges :=
      SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (isBipartiteWith_univ_map E)
    have hreg := h.isRegular.incidenceGraph_isRegularOfDegree
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul] at hedges
    simp only [Finset.card_map, Finset.card_univ, hP] at hedges
    have hcardV : Nat.card (ℙ F W ⊕ E.edgeSet) = 2 * qBinom (Fintype.card F) 5 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, hP, hL]; ring
    have hcardE : E.incidenceGraph.edgeSet.ncard =
        qBinom (Fintype.card F) 5 1 * (Fintype.card F + 1) := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← hedges]
    rcases SimpleGraph.exists_isCycle_of_card_le (G := E.incidenceGraph) (by nlinarith) with
      ⟨_, c, hc⟩
    exact fun hacyc ↦ hacyc c hc
  rcases E.incidenceGraph.exists_girth_eq_length.mpr hnot_acyc with ⟨_, w, hw_cyc, hgw⟩
  have h10 := hgw ▸ h.ten_le_length_of_isCycle_incidenceGraph hw_cyc
  have hle11 := E.incidenceGraph.girth_le_two_mul_diam_add_one
    (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
  rw [h.diam_incidenceGraph_eq_five] at hle11
  rcases (hgw ▸ even_length_closed_walk_incidenceGraph w : Even _) with ⟨m, hm⟩; omega

end IncidenceFintype

end QGraph

section Nonexistence

private lemma trace_eq_restrict_add_mapQ {U : Type*} [AddCommGroup U] [Module ℚ U]
    [FiniteDimensional ℚ U] (S : U →ₗ[ℚ] U) (P : Submodule ℚ U) (hP : ∀ x ∈ P, S x ∈ P) :
    LinearMap.trace ℚ U S = LinearMap.trace ℚ P (S.restrict hP) +
      LinearMap.trace ℚ (U ⧸ P) (Submodule.mapQ P P S hP) := by
  classical
  let bP := Module.finBasis ℚ P; let bQ := Module.finBasis ℚ (U ⧸ P); let b := bP.sumQuot bQ
  rw [LinearMap.trace_eq_matrix_trace ℚ b S, LinearMap.trace_eq_matrix_trace ℚ bP (S.restrict hP),
    LinearMap.trace_eq_matrix_trace ℚ bQ (Submodule.mapQ P P S hP),
    Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl]
    exact Module.Basis.sumQuot_repr_inl_of_mem bP bQ (S (bP i)) (hP _ (bP i).2) i
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_repr_inr]
    rw [P.mkQ_apply, ← Submodule.mapQ_apply P P S (h := hP), Module.Basis.sumQuot_inr]

private lemma trace_eq_zero_of_sq_eq_smul {U : Type*} [AddCommGroup U] [Module ℚ U]
    [FiniteDimensional ℚ U] (S : U →ₗ[ℚ] U) {c : ℚ} (hS : S ∘ₗ S = c • LinearMap.id)
    (hc : ∀ r : ℚ, r ^ 2 ≠ c) : LinearMap.trace ℚ U S = 0 := by
  suffices ∀ n : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      Module.finrank ℚ V = n → ∀ T : V →ₗ[ℚ] V, T ∘ₗ T = c • LinearMap.id →
        LinearMap.trace ℚ V T = 0 from this (Module.finrank ℚ U) U rfl S hS
  intro n; refine Nat.strongRecOn n fun n ih V _ _ _ hdim T hT ↦ ?_
  by_cases hsub : Subsingleton V
  · have : Subsingleton (V →ₗ[ℚ] V) := inferInstance
    rw [Subsingleton.elim T 0, map_zero]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rcases exists_ne (0 : V) with ⟨u, hu⟩
    have hTT (x : V) : T (T x) = c • x := by simpa using LinearMap.ext_iff.mp hT x
    have hli : LinearIndependent ℚ ![u, T u] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_two] at hg; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg
        intro i; fin_cases i <;> simp [hg.resolve_right hu, hg1]
      · exfalso
        let r : ℚ := -g 0 / g 1
        have h1 : g 1 • T u = (-g 0) • u :=
          (eq_neg_of_add_eq_zero_right hg).trans (neg_smul (g 0) u).symm
        have hTu : T u = r • u := by
          calc T u = (g 1)⁻¹ • (g 1 • T u) := by rw [inv_smul_smul₀ hg1]
            _ = (g 1)⁻¹ • ((-g 0) • u) := by rw [h1]
            _ = r • u := by rw [smul_smul]; congr 1; dsimp [r]; ring
        have hcu : c • u = (r ^ 2) • u := by
          rw [← hTT u, hTu, T.map_smul, hTu, smul_smul, sq]
        rcases smul_eq_zero.mp (by rw [sub_smul, hcu, sub_self] : (r ^ 2 - c) • u = 0) with h0 | rfl
        · exact hc r (sub_eq_zero.mp h0)
        · exact hu rfl
    let P : Submodule ℚ V := Submodule.span ℚ (Set.range ![u, T u])
    let bP : Module.Basis (Fin 2) ℚ P := Module.Basis.span hli
    have hP_inv : ∀ x ∈ P, T x ∈ P := by
      change P ≤ P.comap T; rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span ⟨1, rfl⟩
      · change T (T u) ∈ P; rw [hTT u]; exact P.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
    have htrP : LinearMap.trace ℚ P (T.restrict hP_inv) = 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℚ bP (T.restrict hP_inv), Matrix.trace, Fin.sum_univ_two]
      have hb0 : T.restrict hP_inv (bP 0) = bP 1 := Subtype.ext (by
        dsimp [bP]; rw [Module.Basis.span_apply, Module.Basis.span_apply]; rfl)
      have hb1 : T.restrict hP_inv (bP 1) = c • bP 0 := Subtype.ext (by
        simp only [LinearMap.restrict_apply, SetLike.val_smul, bP]
        rw [Module.Basis.span_apply, Module.Basis.span_apply]; exact hTT u)
      simp [LinearMap.toMatrix_apply, hb0, hb1]
    let T_Q := Submodule.mapQ P P T hP_inv
    have hTQ_sq : T_Q ∘ₗ T_Q = c • LinearMap.id := LinearMap.ext fun x ↦ by
      rcases Submodule.Quotient.mk_surjective P x with ⟨v, rfl⟩
      simp [T_Q, Submodule.mapQ_apply, hTT v]
    have hdimP : Module.finrank ℚ P = 2 := by rw [Module.finrank_eq_card_basis bP, Fintype.card_fin]
    have hdimQ_lt : Module.finrank ℚ (V ⧸ P) < n := by
      have := Submodule.finrank_quotient_add_finrank P; omega
    rw [trace_eq_restrict_add_mapQ T P hP_inv, htrP,
      ih _ hdimQ_lt (V ⧸ P) rfl T_Q hTQ_sq, add_zero]

private lemma not_sq_eq_five_mul_sq {q : ℕ} (hq : 2 ≤ q) (r : ℚ) : r ^ 2 ≠ 5 * (q : ℚ) ^ 2 := by
  intro hr
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s : ℚ := r / (q : ℚ)
  have hs : s ^ 2 = 5 := by
    simp only [s, div_pow, hr]; exact mul_div_cancel_right₀ 5 (pow_ne_zero 2 hq0)
  let a : ℕ := s.num.natAbs
  let b : ℕ := s.den
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hrat : (s.num : ℚ) ^ 2 = 5 * (b : ℚ) ^ 2 := by
    rw [← s.num_div_den, div_pow, div_eq_iff (pow_ne_zero 2 hb0)] at hs; exact hs
  have hint : s.num ^ 2 = 5 * (b : ℤ) ^ 2 := by exact_mod_cast hrat
  have hnat : a ^ 2 = 5 * b ^ 2 := by
    have h1 : ((a : ℤ) ^ 2) = s.num ^ 2 := Int.natAbs_sq s.num
    have h2 : ((a ^ 2 : ℕ) : ℤ) = ((5 * b ^ 2 : ℕ) : ℤ) := by push_cast; rw [h1, hint]
    exact Int.ofNat.inj h2
  have hdiv5 {m k : ℕ} (hm : m ^ 2 = 5 * k ^ 2) : 5 ∣ m :=
    (by decide : Nat.Prime 5).dvd_of_dvd_pow ⟨k ^ 2, hm⟩
  rcases hdiv5 hnat with ⟨k, hk⟩
  have h5gcd : 5 ∣ Nat.gcd a b :=
    Nat.dvd_gcd ⟨k, hk⟩ (hdiv5 (by rw [hk] at hnat; nlinarith : b ^ 2 = 5 * k ^ 2))
  rw [s.reduced.gcd_eq_one] at h5gcd; omega

/-- Nonexistence of strongly regular `q`-ary graphs with parameters `(5, 2, q - 1, 1; q)`. -/
theorem not_isSRGWith_five_two {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (E : QGraph F W) :
    ¬ E.IsSRGWith 5 2 (Fintype.card F - 1) 1 := by
  intro h; classical
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let V := ℙ F W; let G := E.projGraph
  have hsrg := h.projGraph_isSRGWith
  let n : ℕ := qBinom q 5 1; let K : ℕ := qBinom q 3 1 - 1
  have hn_eq : n = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := QGraph.qBinom_five_one q
  have hK_eq : K = q ^ 2 + q := by dsimp only [K]; rw [QGraph.qBinom_three_one]; omega
  have hcardV : Fintype.card V = n := hsrg.card
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ ↦ 1
  have hAJ : Gᶜ.adjMatrix ℚ = J - A - 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [A, J, SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj i j <;> simp [A, J, SimpleGraph.adjMatrix_apply, hij, hadj]
  have hA2 : A ^ 2 = ((q : ℚ) ^ 2 + q - 1) • (1 : Matrix V V ℚ) + ((q : ℚ) - 2) • A + J := by
    have hmeq := hsrg.matrix_eq (α := ℚ)
    change A ^ 2 = K • (1 : Matrix V V ℚ) + (q - 1) • A + 1 • Gᶜ.adjMatrix ℚ at hmeq
    rw [one_smul, hAJ] at hmeq; ext i j
    have hij := congrFun (congrFun hmeq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at hij ⊢
    simp only [nsmul_eq_mul, smul_eq_mul, hK_eq, Nat.cast_add, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hij ⊢
    linarith
  let B : Matrix V V ℚ := (2 : ℚ) • A - ((q : ℚ) - 2) • (1 : Matrix V V ℚ)
  have hB2 : B * B = (5 * (q : ℚ) ^ 2) • (1 : Matrix V V ℚ) + (4 : ℚ) • J := by
    have hcalc : B * B = (4 : ℚ) • A ^ 2 - (4 * ((q : ℚ) - 2)) • A + (((q : ℚ) - 2) ^ 2) • 1 := by
      simp only [B, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hcalc, hA2]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcol (j : V) : ∑ i : V, A i j = (q : ℚ) ^ 2 + q := by
    have hsymm : ∑ i : V, A i j = ∑ i : V, A j i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    rw [hsymm]
    simp only [A, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    have hfin : (Finset.univ.filter fun i ↦ G.Adj j i) = G.neighborFinset j := by
      ext i; simp [SimpleGraph.mem_neighborFinset]
    have hregj : #(G.neighborFinset j) = K := hsrg.regular j
    rw [hfin, hregj, hK_eq]; push_cast; rfl
  let T : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' B
  let σ : (V → ℚ) →ₗ[ℚ] ℚ := ∑ i : V, LinearMap.proj i
  let H : Submodule ℚ (V → ℚ) := LinearMap.ker σ
  have hσ_apply (x : V → ℚ) : σ x = ∑ i : V, x i := by simp [σ]
  have hσ_T (x : V → ℚ) : σ (T x) = (2 * (q : ℚ) ^ 2 + q + 2) * σ x := by
    have hσ_A : σ (Matrix.toLin' A x) = ((q : ℚ) ^ 2 + q) * σ x := by
      rw [hσ_apply, hσ_apply]; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      calc ∑ j : V, ∑ i : V, A i j * x j
          = ∑ j : V, (∑ i : V, A i j) * x j :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ((q : ℚ) ^ 2 + q) * ∑ j : V, x j := by
            simp_rw [hcol, ← Finset.mul_sum]
    simp only [T, B, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toLin'_one, LinearMap.id_apply, smul_eq_mul, hσ_A]; ring
  have hH_inv : ∀ x ∈ H, T x ∈ H := fun x hx ↦ by
    change σ (T x) = 0; rw [hσ_T x, show σ x = 0 from hx, mul_zero]
  let T_H : H →ₗ[ℚ] H := T.restrict hH_inv
  have hTH_sq : T_H ∘ₗ T_H = (5 * (q : ℚ) ^ 2) • LinearMap.id := by
    ext ⟨x, hx⟩
    have hx0 : ∑ j : V, x j = 0 := by rwa [← hσ_apply]
    have hJx : J.mulVec x = 0 := by ext i; simp [J, Matrix.mulVec, dotProduct, hx0]
    have hBBx : (T ∘ₗ T) x = (5 * (q : ℚ) ^ 2) • x := by
      change (Matrix.toLin' B ∘ₗ Matrix.toLin' B) x = _
      rw [← Matrix.toLin'_mul, hB2]; simp [Matrix.toLin'_apply, hJx]
    exact congrFun hBBx _
  have htr_TH : LinearMap.trace ℚ H T_H = 0 :=
    trace_eq_zero_of_sq_eq_smul T_H hTH_sq (not_sq_eq_five_mul_sq hq)
  let T_Q := Submodule.mapQ H H T hH_inv
  have hTQ_eq : T_Q = (2 * (q : ℚ) ^ 2 + q + 2) • LinearMap.id := LinearMap.ext fun z ↦ by
    rcases Submodule.Quotient.mk_surjective H z with ⟨x, rfl⟩
    simp only [T_Q, Submodule.mapQ_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    change σ (T x - (2 * (q : ℚ) ^ 2 + q + 2) • x) = 0
    rw [map_sub, map_smul, smul_eq_mul, hσ_T x, sub_self]
  have hσ_surj : Function.Surjective σ := fun r ↦ by
    have hn_pos : 0 < n := Nat.qBinom_pos q (by omega)
    refine ⟨fun _ ↦ r / (n : ℚ), ?_⟩
    rw [hσ_apply, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul,
      mul_div_cancel₀ r (Nat.cast_ne_zero.mpr (by omega))]
  have hdimQ : Module.finrank ℚ ((V → ℚ) ⧸ H) = 1 := by
    rw [LinearEquiv.finrank_eq (σ.quotKerEquivOfSurjective hσ_surj), Module.finrank_self]
  have htr_T1 : LinearMap.trace ℚ (V → ℚ) T = 2 * (q : ℚ) ^ 2 + q + 2 := by
    rw [trace_eq_restrict_add_mapQ T H hH_inv, htr_TH,
      show Submodule.mapQ H H T hH_inv = T_Q from rfl, hTQ_eq, map_smul, LinearMap.trace_id,
      hdimQ, Nat.cast_one, smul_eq_mul, mul_one, zero_add]
  have htr_T2 : LinearMap.trace ℚ (V → ℚ) T = -((q : ℚ) - 2) * (n : ℚ) := by
    rw [show LinearMap.trace ℚ (V → ℚ) T = B.trace from Matrix.trace_toLin'_eq B]
    have htrA : A.trace = 0 := by simp [A, Matrix.trace, SimpleGraph.adjMatrix_apply]
    have htr1 : (1 : Matrix V V ℚ).trace = (n : ℚ) := by simp [Matrix.trace, hcardV]
    simp only [B, Matrix.trace_sub, Matrix.trace_smul, htrA, htr1, smul_eq_mul, mul_zero, zero_sub,
      neg_mul]
  have heq_q : -((q : ℚ) - 2) * ((q : ℚ) ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
      2 * (q : ℚ) ^ 2 + q + 2 := by
    rw [show ((q : ℚ) ^ 4 + q ^ 3 + q ^ 2 + q + 1) = (n : ℚ) by rw [hn_eq]; push_cast; ring,
      ← htr_T2, htr_T1]
  have hfac : (q : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 * ((q : ℚ) + 1) = 0 := by linarith
  have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpos : 0 < (q : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 * ((q : ℚ) + 1) :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))) (by linarith)
  linarith

/-- No `q`-ary graph `E : QGraph F W` belongs to `SRG(5, 2, q - 1, 1; q)`. -/
theorem not_exists_isSRGWith_five_two (F W : Type*) [Field F] [Fintype F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] :
    ¬ ∃ E : QGraph F W, E.IsSRGWith 5 2 (Fintype.card F - 1) 1 :=
  fun ⟨E, hE⟩ ↦ not_isSRGWith_five_two E hE

end Nonexistence

end Papers.arxiv_2105_14525
