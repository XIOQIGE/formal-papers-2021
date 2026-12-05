module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Nöllenburg, Anaïs Villedieu, Jules
   Wulms, "Layered Area-Proportional Rectangle Contact Representations", arXiv:2108.10711,
   https://arxiv.org/abs/2108.10711. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10711.Compactification
public import Papers.arxiv_2108_10711.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integer Linear Program for Contact Maximization (Section 3.2 and Appendix C, Theorem 3)

Formalization of the ILP model `M` (Eqs. 1–7) and Theorem 3 (`main.tex:230–258, 347–390`) of
*Layered Area-Proportional Rectangle Contact Representations* (`arXiv:2108.10711`).

## Main definitions

* `Papers.arxiv_2108_10711.ILPSolution`: feasible solutions `(x, cHoriz, cVert)` to Eqs. (2)–(7)
  for parameters `(ε, M)`.
* `Papers.arxiv_2108_10711.ILPSolution.ilpObjective`: Eq. (1), `∑_{e ∈ E} c(e)`.
* `Papers.arxiv_2108_10711.IsOptimalILPSolution`: optimality predicate for model `M`.
* `Papers.arxiv_2108_10711.threeLayerILPWitnessGraph`: concrete 3-layer (`L = 3 > 2`) witness.

## Main results

* `Papers.arxiv_2108_10711.exists_bounded_validRepr_same_contacts`: every valid representation
  admits a contact-preserving valid representation in `[0, G.totalWidth]` (justifying the explicit
  big-`M` sufficiency threshold `G.totalWidth ≤ M`).
* `Papers.arxiv_2108_10711.exists_optimal_ilpSolution`: existence of an optimal ILP solution for
  any `ε` with `∀ v, ε ≤ G.vWidth v` and any `M ≥ G.totalWidth`.
* `Papers.arxiv_2108_10711.theorem_ilp_optimal`: Theorem 3 (`main.tex:379–381`) — every optimal
  solution of model `M` yields a contact-maximal valid representation realizing exactly
  `|E| - objective` contacts.
* `Papers.arxiv_2108_10711.ilp_width_lt_eps_counterexample`: sharpness of `∀ v, ε ≤ G.vWidth v`.
* `Papers.arxiv_2108_10711.ilp_small_M_counterexample`: sharpness of the big-`M` bound.
* `Papers.arxiv_2108_10711.threeLayerILPWitness_optimal`: joint non-vacuity witness on `L = 3`.
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### ILP Model `M` (Eqs. 1–7, `main.tex:235–257, 354–376`) -/

/-- A feasible solution to ILP model `M` (Eqs. 2–7, `main.tex:242–257, 361–376`) for minimum
contact length `ε` and indicator constant `M`. The binary indicator `c(e) ∈ {0, 1}` is represented
as `Bool` (`false` = `0`, contact realized; `true` = `1`, contact relaxed by `+ M`). -/
@[ext]
structure ILPSolution (G : LayeredGraph) (ε M : ℝ) where
  /-- Left x-coordinate `x_{i,j}` of each rectangle. -/
  x : G.Vertex → ℝ
  /-- Binary non-realization indicator `c(v_{i,j}, v_{i,j+1})` for horizontal edges. -/
  cHoriz : G.HorizEdge → Bool
  /-- Binary non-realization indicator `c(v_{i,j}, v_{i+1,j'})` for vertical edges. -/
  cVert : G.VertEdge → Bool
  /-- Eq. (2): horizontal non-overlap `x_{i,j} + w_{i,j} ≤ x_{i,j+1}`. -/
  horiz_nonoverlap : ∀ e : G.HorizEdge,
    x (G.horizLeft e) + G.vWidth (G.horizLeft e) ≤ x (G.horizRight e)
  /-- Eq. (3): horizontal contact indicator `x_{i,j+1} ≤ x_{i,j} + w_{i,j} + c(e) · M`. -/
  horiz_contact : ∀ e : G.HorizEdge,
    x (G.horizRight e) ≤
      x (G.horizLeft e) + G.vWidth (G.horizLeft e) + if cHoriz e then M else 0
  /-- Eq. (4): vertical contact left bound `x_{i+1,j'} ≤ x_{i,j} + w_{i,j} - ε + c(e) · M`. -/
  vert_contact_left : ∀ e : G.VertEdge,
    x (G.vertTop e) ≤
      x (G.vertBot e) + G.vWidth (G.vertBot e) - ε + if cVert e then M else 0
  /-- Eq. (5): vertical contact right bound `x_{i,j} ≤ x_{i+1,j'} + w_{i+1,j'} - ε + c(e) · M`. -/
  vert_contact_right : ∀ e : G.VertEdge,
    x (G.vertBot e) ≤
      x (G.vertTop e) + G.vWidth (G.vertTop e) - ε + if cVert e then M else 0
  /-- Eq. (6): left false-adjacency separation `F_L`. -/
  fl_sep : ∀ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))),
    G.isFL s j j' →
      x ⟨G.stripTop s, j'⟩ + G.vWidth ⟨G.stripTop s, j'⟩ ≤ x ⟨G.stripBot s, j⟩
  /-- Eq. (7): right false-adjacency separation `F_R`. -/
  fr_sep : ∀ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))),
    G.isFR s j j' →
      x ⟨G.stripBot s, j⟩ + G.vWidth ⟨G.stripBot s, j⟩ ≤ x ⟨G.stripTop s, j'⟩

namespace ILPSolution

/-- The rectangle representation induced by an ILP solution. -/
def toRepr {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) : Representation G :=
  ⟨s.x⟩

theorem toRepr_x {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) (v : G.Vertex) :
    s.toRepr.x v = s.x v := by rfl

/-- Objective function Eq. (1) (`main.tex:237, 356`): `∑_{(v, v') ∈ E} c(v, v')`. -/
def ilpObjective {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) : ℕ :=
  (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = true).card +
  (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = true).card

theorem ilpObjective_eq {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) :
    s.ilpObjective =
      (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = true).card +
      (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = true).card := by rfl

theorem ilpObjective_le_numEdges {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) :
    s.ilpObjective ≤ G.numEdges := by
  rw [ilpObjective_eq, LayeredGraph.numEdges_eq]
  exact Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

/-- An ILP solution `s` is *optimal* if it minimizes `ilpObjective` over all feasible solutions. -/
def IsOptimal {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) : Prop :=
  ∀ s' : ILPSolution G ε M, s.ilpObjective ≤ s'.ilpObjective

theorem isOptimal_iff {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) :
    s.IsOptimal ↔ ∀ s' : ILPSolution G ε M, s.ilpObjective ≤ s'.ilpObjective := by rfl

end ILPSolution

/-! ### Soundness: `c(e) = 0` implies realized contact (`main.tex:383–388`) -/

/-- Every feasible ILP solution induces a valid representation. -/
theorem ilpSolution_toRepr_isValid {G : LayeredGraph} {ε M : ℝ} (s : ILPSolution G ε M) :
    s.toRepr.IsValid where
  noHorizOverlap := by
    rw [Representation.noHorizOverlap_iff]
    intro e
    rw [Representation.rightX_eq]
    exact s.horiz_nonoverlap e
  fl i j j' hfl := by
    rw [Representation.rightX_eq]
    exact s.fl_sep i j j' hfl
  fr i j j' hfr := by
    rw [Representation.rightX_eq]
    exact s.fr_sep i j j' hfr

/-- Whenever `cHoriz e = false` (`c(e) = 0`), the horizontal contact `e` is realized. -/
theorem ilpSolution_realizesHoriz_of_false {G : LayeredGraph} {ε M : ℝ}
    (s : ILPSolution G ε M) {e : G.HorizEdge} (hc : s.cHoriz e = false) :
    s.toRepr.RealizesHoriz e := by
  rw [Representation.realizesHoriz_iff, Representation.rightX_eq,
    ILPSolution.toRepr_x, ILPSolution.toRepr_x]
  have h1 := s.horiz_nonoverlap e
  have h2 := s.horiz_contact e
  simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero] at h2
  linarith

private lemma card_filter_add_card_filter_not {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun a ↦ ¬ p a).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h hn ↦ hn h)]
  have hunion : (Finset.univ.filter p) ∪ (Finset.univ.filter fun a ↦ ¬ p a) = Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (p a)
  rw [hunion, Finset.card_univ]

/-- Whenever `cVert e = false` (`c(e) = 0`) and both endpoints have width at least `ε`, the
vertical contact `e` is realized with overlap length at least `ε`. -/
theorem ilpSolution_realizesVert_of_false {G : LayeredGraph} {ε M : ℝ}
    (s : ILPSolution G ε M) {e : G.VertEdge} (hc : s.cVert e = false)
    (h1 : ε ≤ G.vWidth (G.vertBot e)) (h2 : ε ≤ G.vWidth (G.vertTop e)) :
    s.toRepr.RealizesVert ε e := by
  rw [Representation.realizesVert_iff_ineqs s.toRepr e h1 h2,
    Representation.rightX_eq, Representation.rightX_eq]
  have hl := s.vert_contact_left e
  have hr := s.vert_contact_right e
  simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero] at hl hr
  exact ⟨hl, hr⟩

/-- Counting inequality: every `c(e) = 0` contributes a realized contact, so
`|E| - objective(s) ≤ realizedContacts(s.toRepr)`. -/
theorem numEdges_sub_ilpObjective_le_realizedContacts {G : LayeredGraph} {ε M : ℝ}
    (hw : ∀ v : G.Vertex, ε ≤ G.vWidth v) (s : ILPSolution G ε M) :
    G.numEdges - s.ilpObjective ≤ s.toRepr.realizedContacts ε := by
  classical
  rw [LayeredGraph.numEdges_eq, ILPSolution.ilpObjective_eq,
    Representation.realizedContacts_eq_card_add]
  have hpartH :
      (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = true).card +
      (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = false).card =
        Fintype.card G.HorizEdge := by
    have hcomp :
        (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = false) =
        (Finset.univ.filter fun e : G.HorizEdge ↦ ¬ (s.cHoriz e = true)) := by
      ext e; simp
    rw [hcomp]
    exact card_filter_add_card_filter_not (fun e : G.HorizEdge ↦ s.cHoriz e = true)
  have hpartV :
      (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = true).card +
      (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = false).card =
        Fintype.card G.VertEdge := by
    have hcomp :
        (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = false) =
        (Finset.univ.filter fun e : G.VertEdge ↦ ¬ (s.cVert e = true)) := by
      ext e; simp
    rw [hcomp]
    exact card_filter_add_card_filter_not (fun e : G.VertEdge ↦ s.cVert e = true)
  have hsubH :
      (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = false) ⊆
      (Finset.univ.filter s.toRepr.RealizesHoriz) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, ilpSolution_realizesHoriz_of_false s he.2⟩
  have hsubV :
      (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = false) ⊆
      (Finset.univ.filter (s.toRepr.RealizesVert ε)) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, ilpSolution_realizesVert_of_false s he.2 (hw _) (hw _)⟩
  have hcardH := Finset.card_le_card hsubH
  have hcardV := Finset.card_le_card hsubV
  omega

/-! ### Completeness: bounded contact-preserving representation and big-`M` sufficiency -/

/-- **Contact-preserving coordinate bound**: under `∀ v, ε ≤ G.vWidth v`, every valid
representation `R` can be compacted into `[0, G.totalWidth]` (i.e., `0 ≤ R'.x v ≤ G.totalWidth`
for all `v`) while remaining valid and preserving every horizontal and vertical contact realized
by `R`. This establishes that `G.totalWidth ≤ M` is universally sufficient for the big-`M`
formulation. -/
theorem exists_bounded_validRepr_same_contacts {G : LayeredGraph} {ε : ℝ}
    (hw : ∀ v : G.Vertex, ε ≤ G.vWidth v) (R : Representation G) (hValid : R.IsValid) :
    ∃ R' : Representation G,
      R'.IsValid ∧
      (∀ v : G.Vertex, 0 ≤ R'.x v ∧ R'.x v ≤ G.totalWidth) ∧
      (∀ e : G.HorizEdge, R.RealizesHoriz e → R'.RealizesHoriz e) ∧
      (∀ e : G.VertEdge, R.RealizesVert ε e → R'.RealizesVert ε e) := by
  classical
  let allPairs : List (G.Vertex × G.Vertex) :=
    (Finset.univ : Finset (G.Vertex × G.Vertex)).toList
  let validEdges : List (DiffEdge G.Vertex) :=
    (allPairs.filter fun p ↦ decide (ConstraintArc G p.1 p.2)).map
      fun p ↦ (p.2, p.1, -G.vWidth p.1)
  let horizEdges : List (DiffEdge G.Vertex) :=
    ((Finset.univ : Finset G.HorizEdge).toList.filter fun e ↦ decide (R.RealizesHoriz e)).map
      fun e ↦ (G.horizLeft e, G.horizRight e, G.vWidth (G.horizLeft e))
  let vertEdges1 : List (DiffEdge G.Vertex) :=
    ((Finset.univ : Finset G.VertEdge).toList.filter fun e ↦ decide (R.RealizesVert ε e)).map
      fun e ↦ (G.vertBot e, G.vertTop e, G.vWidth (G.vertBot e) - ε)
  let vertEdges2 : List (DiffEdge G.Vertex) :=
    ((Finset.univ : Finset G.VertEdge).toList.filter fun e ↦ decide (R.RealizesVert ε e)).map
      fun e ↦ (G.vertTop e, G.vertBot e, G.vWidth (G.vertTop e) - ε)
  let edges : List (DiffEdge G.Vertex) := validEdges ++ horizEdges ++ vertEdges1 ++ vertEdges2
  have hneg : ∀ e ∈ edges, -G.vWidth e.2.1 ≤ e.2.2 := by
    intro e he
    simp only [edges, List.mem_append] at he
    rcases he with (((h | h) | h) | h)
    · simp only [validEdges, List.mem_map, List.mem_filter] at h
      obtain ⟨p, _, rfl⟩ := h
      exact le_rfl
    · simp only [horizEdges, List.mem_map, List.mem_filter] at h
      obtain ⟨e', _, rfl⟩ := h
      linarith [G.vWidth_pos (G.horizLeft e'), G.vWidth_pos (G.horizRight e')]
    · simp only [vertEdges1, List.mem_map, List.mem_filter] at h
      obtain ⟨e', _, rfl⟩ := h
      linarith [hw (G.vertBot e'), G.vWidth_pos (G.vertTop e')]
    · simp only [vertEdges2, List.mem_map, List.mem_filter] at h
      obtain ⟨e', _, rfl⟩ := h
      linarith [hw (G.vertTop e'), G.vWidth_pos (G.vertBot e')]
  have hfeas : ∃ x : G.Vertex → ℝ, ∀ u v c, (u, v, c) ∈ edges → x v - x u ≤ c := by
    refine ⟨R.x, fun u v c he ↦ ?_⟩
    simp only [edges, List.mem_append] at he
    rcases he with (((h | h) | h) | h)
    · simp only [validEdges, allPairs, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq, Prod.exists] at h
      obtain ⟨a, b, hab, hEq⟩ := h
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      have hva := (isValid_iff_constraintArc R).1 hValid a b hab
      rw [Representation.rightX_eq] at hva
      linarith
    · simp only [horizEdges, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq] at h
      obtain ⟨e', he', hEq⟩ := h
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      rw [Representation.realizesHoriz_iff, Representation.rightX_eq] at he'
      linarith
    · simp only [vertEdges1, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq] at h
      obtain ⟨e', he', hEq⟩ := h
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      have h1 := ((Representation.realizesVert_iff_ineqs R e' (hw _) (hw _)).1 he').1
      rw [Representation.rightX_eq] at h1
      linarith
    · simp only [vertEdges2, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq] at h
      obtain ⟨e', he', hEq⟩ := h
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      have h2 := ((Representation.realizesVert_iff_ineqs R e' (hw _) (hw _)).1 he').2
      rw [Representation.rightX_eq] at h2
      linarith
  obtain ⟨d, hdbnd, hdfe⟩ := exists_diffSystem_solution_head_bounded edges G.vWidth
    (fun v ↦ le_of_lt (G.vWidth_pos v)) hneg hfeas
  let R' : Representation G := ⟨fun v ↦ d v + G.totalWidth⟩
  have hR'_valid : R'.IsValid := by
    rw [isValid_iff_constraintArc]
    intro u v huv
    rw [Representation.rightX_eq]
    have hmem : (v, u, -G.vWidth u) ∈ edges := by
      simp only [edges, List.mem_append]
      left; left; left
      simp only [validEdges, allPairs, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq, Prod.exists]
      exact ⟨u, v, huv, rfl⟩
    have hstep := hdfe v u (-G.vWidth u) hmem
    dsimp [R']
    linarith
  refine ⟨R', hR'_valid, ?_, ?_, ?_⟩
  · intro v
    have hb := hdbnd v
    rw [← LayeredGraph.totalWidth_eq_sum] at hb
    dsimp [R']
    exact ⟨by linarith, by linarith⟩
  · intro e he
    rw [Representation.realizesHoriz_iff, Representation.rightX_eq]
    have hlo := (Representation.noHorizOverlap_iff R').1 hR'_valid.noHorizOverlap e
    rw [Representation.rightX_eq] at hlo
    have hmem : (G.horizLeft e, G.horizRight e, G.vWidth (G.horizLeft e)) ∈ edges := by
      simp only [edges, List.mem_append]
      left; left; right
      simp only [horizEdges, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨e, he, rfl⟩
    have hhi := hdfe _ _ _ hmem
    dsimp [R'] at hlo ⊢
    linarith
  · intro e he
    rw [Representation.realizesVert_iff_ineqs R' e (hw _) (hw _),
      Representation.rightX_eq, Representation.rightX_eq]
    have hmem1 : (G.vertBot e, G.vertTop e, G.vWidth (G.vertBot e) - ε) ∈ edges := by
      simp only [edges, List.mem_append]
      left; right
      simp only [vertEdges1, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨e, he, rfl⟩
    have hmem2 : (G.vertTop e, G.vertBot e, G.vWidth (G.vertTop e) - ε) ∈ edges := by
      simp only [edges, List.mem_append]
      right
      simp only [vertEdges2, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨e, he, rfl⟩
    have h1 := hdfe _ _ _ hmem1
    have h2 := hdfe _ _ _ hmem2
    dsimp [R']
    exact ⟨by linarith, by linarith⟩

/-- Any valid representation `R` gives rise to a feasible ILP solution `s` with objective at most
`|E| - R.realizedContacts ε`, whenever `∀ v, ε ≤ G.vWidth v` and `G.totalWidth ≤ M`. -/
theorem exists_ilpSolution_of_validRepr {G : LayeredGraph} {ε M : ℝ}
    (hw : ∀ v : G.Vertex, ε ≤ G.vWidth v) (hM : G.totalWidth ≤ M)
    (R : Representation G) (hValid : R.IsValid) :
    ∃ s : ILPSolution G ε M, s.ilpObjective ≤ G.numEdges - R.realizedContacts ε := by
  classical
  obtain ⟨R', hV', hBnd', hH', hVrt'⟩ := exists_bounded_validRepr_same_contacts hw R hValid
  let s : ILPSolution G ε M :=
    { x := R'.x
      cHoriz := fun e ↦ !decide (R'.RealizesHoriz e)
      cVert := fun e ↦ !decide (R'.RealizesVert ε e)
      horiz_nonoverlap := fun e ↦ by
        have h := (Representation.noHorizOverlap_iff R').1 hV'.noHorizOverlap e
        rwa [Representation.rightX_eq] at h
      horiz_contact := fun e ↦ by
        by_cases h : R'.RealizesHoriz e
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [Representation.realizesHoriz_iff, Representation.rightX_eq] at h
          linarith
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
          have h1 := (hBnd' (G.horizLeft e)).1
          have h2 := (hBnd' (G.horizRight e)).2
          linarith [G.vWidth_pos (G.horizLeft e)]
      vert_contact_left := fun e ↦ by
        by_cases h : R'.RealizesVert ε e
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
          have h1 := ((Representation.realizesVert_iff_ineqs R' e (hw _) (hw _)).1 h).1
          rwa [Representation.rightX_eq] at h1
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
          have h1 := (hBnd' (G.vertBot e)).1
          have h2 := (hBnd' (G.vertTop e)).2
          linarith [hw (G.vertBot e)]
      vert_contact_right := fun e ↦ by
        by_cases h : R'.RealizesVert ε e
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
          have h2 := ((Representation.realizesVert_iff_ineqs R' e (hw _) (hw _)).1 h).2
          rwa [Representation.rightX_eq] at h2
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
          have h1 := (hBnd' (G.vertTop e)).1
          have h2 := (hBnd' (G.vertBot e)).2
          linarith [hw (G.vertTop e)]
      fl_sep := fun i j j' hfl ↦ by
        have h := hV'.fl i j j' hfl
        rwa [Representation.rightX_eq] at h
      fr_sep := fun i j j' hfr ↦ by
        have h := hV'.fr i j j' hfr
        rwa [Representation.rightX_eq] at h }
  refine ⟨s, ?_⟩
  have hobj : s.ilpObjective = G.numEdges - R'.realizedContacts ε := by
    rw [ILPSolution.ilpObjective_eq, LayeredGraph.numEdges_eq,
      Representation.realizedContacts_eq_card_add]
    have hH : (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = true).card +
        (Finset.univ.filter R'.RealizesHoriz).card = Fintype.card G.HorizEdge := by
      have heq : (Finset.univ.filter fun e : G.HorizEdge ↦ s.cHoriz e = true) =
          (Finset.univ.filter fun e : G.HorizEdge ↦ ¬ R'.RealizesHoriz e) := by
        ext e; simp [s]
      rw [heq, add_comm]
      exact card_filter_add_card_filter_not R'.RealizesHoriz
    have hV : (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = true).card +
        (Finset.univ.filter (R'.RealizesVert ε)).card = Fintype.card G.VertEdge := by
      have heq : (Finset.univ.filter fun e : G.VertEdge ↦ s.cVert e = true) =
          (Finset.univ.filter fun e : G.VertEdge ↦ ¬ R'.RealizesVert ε e) := by
        ext e; simp [s]
      rw [heq, add_comm]
      exact card_filter_add_card_filter_not (R'.RealizesVert ε)
    omega
  have hmono : R.realizedContacts ε ≤ R'.realizedContacts ε := by
    rw [Representation.realizedContacts_eq_card_add, Representation.realizedContacts_eq_card_add]
    refine Nat.add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)
    · intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, hH' e he.2⟩
    · intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, hVrt' e he.2⟩
  omega

/-- Existence of an optimal solution to ILP model `M` whenever `∀ v, ε ≤ G.vWidth v` and
`G.totalWidth ≤ M`. -/
theorem exists_optimal_ilpSolution (G : LayeredGraph) {ε M : ℝ}
    (hw : ∀ v : G.Vertex, ε ≤ G.vWidth v) (hM : G.totalWidth ≤ M) :
    ∃ s : ILPSolution G ε M, s.IsOptimal := by
  classical
  have hex : ∃ k : ℕ, ∃ s : ILPSolution G ε M, s.ilpObjective = k := by
    obtain ⟨R, hV, _⟩ := exists_valid_fitsInBox_totalWidth G
    obtain ⟨s, _⟩ := exists_ilpSolution_of_validRepr hw hM R hV
    exact ⟨s.ilpObjective, s, rfl⟩
  let kMin := Nat.find hex
  obtain ⟨sMin, hsMin⟩ := Nat.find_spec hex
  refine ⟨sMin, (ILPSolution.isOptimal_iff sMin).2 fun s' ↦ ?_⟩
  rw [hsMin]
  exact Nat.find_min' hex ⟨s', rfl⟩

/-- **Theorem 3 (`main.tex:379–381`)**: solving ILP model `M` (Eqs. 1–7) optimally yields a
contact-maximal valid representation realizing exactly `|E| - objective` contacts, under the
standing width bound `∀ v, ε ≤ G.vWidth v` and sufficient big-`M` bound `G.totalWidth ≤ M`. -/
theorem theorem_ilp_optimal (G : LayeredGraph) {ε M : ℝ}
    (hw : ∀ v : G.Vertex, ε ≤ G.vWidth v) (hM : G.totalWidth ≤ M)
    (s : ILPSolution G ε M) (hs : s.IsOptimal) :
    s.toRepr.IsContactMaximal ε ∧ s.toRepr.realizedContacts ε = G.numEdges - s.ilpObjective := by
  rw [ILPSolution.isOptimal_iff] at hs
  have hvalid : s.toRepr.IsValid := ilpSolution_toRepr_isValid s
  have hge : G.numEdges - s.ilpObjective ≤ s.toRepr.realizedContacts ε :=
    numEdges_sub_ilpObjective_le_realizedContacts hw s
  have hle_all : ∀ R' : Representation G, R'.IsValid →
      R'.realizedContacts ε ≤ G.numEdges - s.ilpObjective := by
    intro R' hR'
    obtain ⟨s', hs'⟩ := exists_ilpSolution_of_validRepr hw hM R' hR'
    have hopt := hs s'
    have hleE := R'.realizedContacts_le_numEdges ε
    omega
  have hle_self := hle_all s.toRepr hvalid
  have heq : s.toRepr.realizedContacts ε = G.numEdges - s.ilpObjective :=
    le_antisymm hle_self hge
  refine ⟨(Representation.isContactMaximal_iff s.toRepr ε).2 ⟨hvalid, fun R' hR' ↦ ?_⟩, heq⟩
  rw [heq]
  exact hle_all R' hR'

/-! ### Sharpness Counterexamples and 3-Layer Joint Non-Vacuity Witness -/

/-- Simple 2-vertex, 2-layer graph with `w_{0,0} = 1/2` and `w_{1,0} = 4`, showing that Eqs. (4)–(5)
fail to force a contact of length `ε = 1` when `w_{0,0} < ε`. -/
noncomputable def ilpSmallWidthGraph : LayeredGraph where
  numLayers := 2
  numLayers_pos := by omega
  layerSize _ := 1
  layerSize_pos _ := by omega
  width i _ := if i.1 = 0 then (1 / 2 : ℝ) else 4
  width_pos _ _ := by split_ifs <;> norm_num
  strip _ :=
    { lo := fun _ ↦ ⟨0, by omega⟩
      hi := fun _ ↦ ⟨0, by omega⟩
      lo_le_hi := fun _ ↦ le_rfl
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun j hj ↦ by omega }

/-- **Sharpness of `∀ v, ε ≤ G.vWidth v`**: when a vertex has width `1/2 < ε = 1`, placing it
strictly inside a wider neighbor satisfies Eqs. (4)–(5) with `c = 0` (`ilpObjective = 0`), even
though the actual overlap length is only `1/2 < 1` (`realizedContacts = 0`). -/
theorem ilp_width_lt_eps_counterexample :
    ∃ s : ILPSolution ilpSmallWidthGraph 1 10,
      s.ilpObjective = 0 ∧ s.toRepr.realizedContacts 1 = 0 := by
  let s : ILPSolution ilpSmallWidthGraph 1 10 :=
    { x := fun v ↦ if v.1.1 = 0 then 2 else 0
      cHoriz := fun _ ↦ false
      cVert := fun _ ↦ false
      horiz_nonoverlap := fun ⟨_, ⟨_, hj⟩⟩ ↦ by dsimp [ilpSmallWidthGraph] at hj; omega
      horiz_contact := fun ⟨_, ⟨_, hj⟩⟩ ↦ by dsimp [ilpSmallWidthGraph] at hj; omega
      vert_contact_left := fun ⟨⟨si, hsi⟩, ⟨bi, hbi⟩, ⟨ti, hti⟩, _⟩ ↦ by
        rw [LayeredGraph.vertBot_mk, LayeredGraph.vertTop_mk, LayeredGraph.vWidth_mk]
        dsimp [ilpSmallWidthGraph] at hsi hbi hti ⊢
        interval_cases si; interval_cases bi; interval_cases ti; norm_num
      vert_contact_right := fun ⟨⟨si, hsi⟩, ⟨bi, hbi⟩, ⟨ti, hti⟩, _⟩ ↦ by
        rw [LayeredGraph.vertBot_mk, LayeredGraph.vertTop_mk, LayeredGraph.vWidth_mk]
        dsimp [ilpSmallWidthGraph] at hsi hbi hti ⊢
        interval_cases si; interval_cases bi; interval_cases ti; norm_num
      fl_sep := fun ⟨si, hsi⟩ ⟨bi, hbi⟩ ⟨ti, hti⟩ hfl ↦ by
        rw [LayeredGraph.isFL_iff] at hfl
        dsimp [ilpSmallWidthGraph] at hsi hbi hti hfl; omega
      fr_sep := fun ⟨si, hsi⟩ ⟨bi, hbi⟩ ⟨ti, hti⟩ hfr ↦ by
        rw [LayeredGraph.isFR_iff] at hfr
        dsimp [ilpSmallWidthGraph] at hsi hbi hti hfr; omega }
  refine ⟨s, ?_, ?_⟩
  · rw [ILPSolution.ilpObjective_eq]
    simp [s]
  · classical
    rw [Representation.realizedContacts_eq_card_add]
    have hH : (Finset.univ.filter s.toRepr.RealizesHoriz).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨_, ⟨_, hj⟩⟩ _; dsimp [ilpSmallWidthGraph] at hj; omega
    have hV : (Finset.univ.filter (s.toRepr.RealizesVert 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨⟨si, hsi⟩, ⟨bi, hbi⟩, ⟨ti, hti⟩, _⟩ _ hreal
      rw [Representation.realizesVert_iff, Representation.xOverlapLen_eq,
        Representation.rightX_eq, Representation.rightX_eq,
        LayeredGraph.vertBot_mk, LayeredGraph.vertTop_mk,
        LayeredGraph.vWidth_mk, LayeredGraph.vWidth_mk] at hreal
      dsimp [ILPSolution.toRepr, s, ilpSmallWidthGraph] at hsi hbi hti hreal
      interval_cases si; interval_cases bi; interval_cases ti
      norm_num at hreal
    omega

/-- **Sharpness of the big-`M` bound**: on a 2-layer graph where forced `F_L`/`F_R` separation
pushes horizontal gap width to `9` (namely `positiveGapWitnessGraph`, or here an explicit 3×3
2-layer graph with widths `(1, 1, 1)` and `(1, 10, 1)`), setting `M = 5` makes the ILP
completely infeasible even though valid representations exist. -/
def ilpSmallMGraph : LayeredGraph where
  numLayers := 2
  numLayers_pos := by omega
  layerSize _ := 3
  layerSize_pos _ := by omega
  width i j := if i.1 = 1 ∧ j.1 = 1 then 10 else 1
  width_pos _ _ := by split_ifs <;> norm_num
  strip _ :=
    { lo := fun j ↦ if j.1 = 2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      hi := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
      lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun j hj ↦ by
        match j with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega }

/-- On `ilpSmallMGraph`, `M = 4` renders the ILP infeasible (`IsEmpty`), demonstrating that a
sufficiently large `M` (such as `G.totalWidth ≤ M`) is essential. -/
theorem ilp_small_M_counterexample :
    IsEmpty (ILPSolution ilpSmallMGraph (1 / 2) 4) := by
  refine ⟨fun s ↦ ?_⟩
  let s0 : Fin (ilpSmallMGraph.numLayers - 1) := ⟨0, by decide⟩
  let i0 : Fin ilpSmallMGraph.numLayers := ilpSmallMGraph.stripBot s0
  let hfr := s.fr_sep s0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by rw [LayeredGraph.isFR_iff]; rfl)
  let hfl := s.fl_sep s0 ⟨2, by decide⟩ ⟨1, by decide⟩ (by rw [LayeredGraph.isFL_iff]; rfl)
  have hc0 := s.horiz_contact ⟨i0, ⟨0, by decide⟩⟩
  have hc1 := s.horiz_contact ⟨i0, ⟨1, by decide⟩⟩
  rw [LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk] at hc0 hc1
  rw [LayeredGraph.vWidth_mk] at hfr hfl
  have hb0 : (if s.cHoriz ⟨i0, ⟨0, by decide⟩⟩ then (4 : ℝ) else 0) ≤ 4 := by split_ifs <;> norm_num
  have hb1 : (if s.cHoriz ⟨i0, ⟨1, by decide⟩⟩ then (4 : ℝ) else 0) ≤ 4 := by split_ifs <;> norm_num
  have hw00 : ilpSmallMGraph.width i0 ⟨0, by decide⟩ = 1 := by
    dsimp [ilpSmallMGraph, i0, s0]
  have hw01 : ilpSmallMGraph.width i0 ⟨1, by decide⟩ = 1 := by
    dsimp [ilpSmallMGraph, i0, s0]
  have hw11 : ilpSmallMGraph.width (ilpSmallMGraph.stripTop s0) ⟨1, by decide⟩ = 10 := by
    dsimp [ilpSmallMGraph, s0]
  change s.x ⟨i0, ⟨1, by decide⟩⟩ ≤
      s.x ⟨i0, ⟨0, by decide⟩⟩ + ilpSmallMGraph.width i0 ⟨0, by decide⟩ +
        (if s.cHoriz ⟨i0, ⟨0, by decide⟩⟩ then 4 else 0) at hc0
  change s.x ⟨i0, ⟨2, by decide⟩⟩ ≤
      s.x ⟨i0, ⟨1, by decide⟩⟩ + ilpSmallMGraph.width i0 ⟨1, by decide⟩ +
        (if s.cHoriz ⟨i0, ⟨1, by decide⟩⟩ then 4 else 0) at hc1
  linarith

/-- Concrete 3-layer (`L = 3 > 2`) internally triangulated graph for joint non-vacuity of
`theorem_ilp_optimal`: layer sizes `(2, 2, 2)`, all rectangle widths `2`, strip 0 edges
`(0,0)-(1,0)`, `(0,1)-(1,0)`, `(0,1)-(1,1)` and strip 1 edges `(1,0)-(2,0)`, `(1,0)-(2,1)`,
`(1,1)-(2,1)`. Total edges: `3` horizontal + `6` vertical = `9`, all simultaneously realizable
with `ε = 1/2`. -/
def threeLayerILPWitnessGraph : LayeredGraph where
  numLayers := 3
  numLayers_pos := by omega
  layerSize _ := 2
  layerSize_pos _ := by omega
  width _ _ := 2
  width_pos _ _ := by norm_num
  strip s :=
    if s.1 = 0 then
      { lo := fun _ ↦ ⟨0, by omega⟩
        hi := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
        lo_zero := rfl
        hi_last := rfl
        lo_succ := fun j hj ↦ by
          match j with
          | 0 => rfl
          | _ + 1 => omega }
    else
      { lo := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        hi := fun _ ↦ ⟨1, by omega⟩
        lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
        lo_zero := rfl
        hi_last := rfl
        lo_succ := fun j hj ↦ by
          match j with
          | 0 => rfl
          | _ + 1 => omega }

/-- Joint non-vacuity witness for `theorem_ilp_optimal` on a 3-layer (`L = 3 > 2`) graph:
with `ε = 1/2` and `M = G.totalWidth`, there exists an optimal ILP solution with objective `0`
whose representation is contact-maximal and realizes all `9` contacts. -/
theorem threeLayerILPWitness_optimal :
    ∃ s : ILPSolution threeLayerILPWitnessGraph (1 / 2) threeLayerILPWitnessGraph.totalWidth,
      s.IsOptimal ∧ s.ilpObjective = 0 ∧
      s.toRepr.IsContactMaximal (1 / 2) ∧
      s.toRepr.realizedContacts (1 / 2) = threeLayerILPWitnessGraph.numEdges := by
  let s : ILPSolution threeLayerILPWitnessGraph (1 / 2) threeLayerILPWitnessGraph.totalWidth :=
    { x := fun v ↦
        if v.1.1 = 0 then (if v.2.1 = 0 then 0 else 2)
        else if v.1.1 = 1 then (if v.2.1 = 0 then 1 else 3)
        else (if v.2.1 = 0 then 0 else 2)
      cHoriz := fun _ ↦ false
      cVert := fun _ ↦ false
      horiz_nonoverlap := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ by
        rw [LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
        dsimp [threeLayerILPWitnessGraph] at hi hj ⊢
        interval_cases i <;> interval_cases j <;> norm_num
      horiz_contact := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ by
        rw [LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
        dsimp [threeLayerILPWitnessGraph] at hi hj ⊢
        interval_cases i <;> interval_cases j <;> norm_num
      vert_contact_left := fun ⟨⟨si, hsi⟩, ⟨bi, hbi⟩, ⟨ti, hti⟩, hadj⟩ ↦ by
        rw [LayeredGraph.vertBot_mk, LayeredGraph.vertTop_mk, LayeredGraph.vWidth_mk]
        rw [TriangulatedStrip.adj_iff] at hadj
        dsimp [threeLayerILPWitnessGraph] at hsi hbi hti hadj ⊢
        interval_cases si <;> interval_cases bi <;> interval_cases ti <;>
          simp at hadj <;> norm_num
      vert_contact_right := fun ⟨⟨si, hsi⟩, ⟨bi, hbi⟩, ⟨ti, hti⟩, hadj⟩ ↦ by
        rw [LayeredGraph.vertBot_mk, LayeredGraph.vertTop_mk, LayeredGraph.vWidth_mk]
        rw [TriangulatedStrip.adj_iff] at hadj
        dsimp [threeLayerILPWitnessGraph] at hsi hbi hti hadj ⊢
        interval_cases si <;> interval_cases bi <;> interval_cases ti <;>
          simp at hadj <;> norm_num
      fl_sep := fun ⟨si, hsi⟩ ⟨bi, hbi⟩ ⟨ti, hti⟩ hfl ↦ by
        rw [LayeredGraph.isFL_iff] at hfl
        rw [LayeredGraph.vWidth_mk]
        dsimp [threeLayerILPWitnessGraph] at hsi hbi hti hfl ⊢
        interval_cases si <;> interval_cases bi <;> interval_cases ti <;>
          simp at hfl; norm_num
      fr_sep := fun ⟨si, hsi⟩ ⟨bi, hbi⟩ ⟨ti, hti⟩ hfr ↦ by
        rw [LayeredGraph.isFR_iff] at hfr
        rw [LayeredGraph.vWidth_mk]
        dsimp [threeLayerILPWitnessGraph] at hsi hbi hti hfr ⊢
        interval_cases si <;> interval_cases bi <;> interval_cases ti <;>
          simp at hfr; norm_num }
  have hobj : s.ilpObjective = 0 := by
    rw [ILPSolution.ilpObjective_eq]; simp [s]
  have hopt : s.IsOptimal :=
    (ILPSolution.isOptimal_iff s).2 fun _ ↦ by rw [hobj]; exact Nat.zero_le _
  have hw : ∀ v : threeLayerILPWitnessGraph.Vertex,
      (1 / 2 : ℝ) ≤ threeLayerILPWitnessGraph.vWidth v :=
    fun ⟨_, _⟩ ↦ by rw [LayeredGraph.vWidth_mk]; dsimp [threeLayerILPWitnessGraph]; norm_num
  have hthm := theorem_ilp_optimal threeLayerILPWitnessGraph hw le_rfl s hopt
  refine ⟨s, hopt, hobj, hthm.1, ?_⟩
  rw [hthm.2, hobj, Nat.sub_zero]

end Papers.arxiv_2108_10711
