module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.ConflictColoring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Cardinality

/-!
# Counterexamples and Conflict-Degree Lower Bounds (`arXiv:2107.04253v1`)

Formalizes the conflict-choosability counterexamples, iterated parallel-edge blowup lower bounds
on the conflict degree, and statement-discrepancy analyses for Section 1 of Aliaj and Molloy
(`arXiv:2107.04253v1`). All proofs hold under standard Lean axioms.

## Main declarations

- **Unbounded-conflict-degree construction**: `counterexample1Graph`,
  `counterexample1_conflictChoosability_gt_sqrt`.
- **Exponent `badfactF` and statement-discrepancy disproofs**: `badfactF`, `badfactF_def`,
  `badfactF_nonneg`, `badfactF_lt_one`, `badfactF_monotoneOn`, `tendsto_badfactF_atTop`,
  `badfactF_eq_fifteen_sixteenths`, `badfactF_eq_seven_eighths`,
  `not_eventually_badfactF_eq_fifteen_sixteenths_nhds`,
  `literal_badfact_disproof_exact_list_size`, `literal_badfact_disproof_graph_exact_list_size`.
- **Parallel-edge blowup and iterated lower bounds**: `blowupGraph`, `blowupOrientation`,
  `blowupLabeling`, `blowupGraph_loopless`, `blowupGraph_finite_vertexSet`,
  `blowupGraph_finite_edgeSet`, `blowupGraph_noCycleOfLengthThreeOrFour`, `blowupGraph_degree`,
  `blowupGraph_maxDegree`, `blowupOrientation_pairConflictDegree`,
  `blowupOrientation_conflictDegree`, `blowupLabeling_not_isConflictListColoring`,
  `blowupParamStep`, `blowupParamIter`, `blowupParamIter_eq`, `blowupParamIter_ratio_eq`,
  `blowupParamIter_conflictDegree_rpow`, `tendsto_iteratedBlowup_list_ratio`,
  `exists_uncolorable_multigraph_badfact`, `exists_uncolorable_multigraph_two_sqrt_two`,
  `exists_uncolorable_multigraph_two_sqrt_two_add_eps`.

## Source correspondence

- `arXiv:2107.04253v1`, ``: `counterexample1Graph`,
  `counterexample1_conflictChoosability_gt_sqrt`.
- `arXiv:2107.04253v1`, ``: `badfactF`, `badfactF_nonneg`, `badfactF_lt_one`,
  `badfactF_monotoneOn`, `tendsto_badfactF_atTop`, `badfactF_eq_fifteen_sixteenths`,
  `badfactF_eq_seven_eighths`, `literal_badfact_disproof_exact_list_size`,
  `literal_badfact_disproof_graph_exact_list_size`,
  `not_eventually_badfactF_eq_fifteen_sixteenths_nhds`,
  `exists_uncolorable_multigraph_badfact`, `exists_uncolorable_multigraph_two_sqrt_two`,
  `exists_uncolorable_multigraph_two_sqrt_two_add_eps`.
- `arXiv:2107.04253v1`, ``, ``: `blowupGraph`,
  `blowupOrientation`, `blowupLabeling`, `blowupGraph_noCycleOfLengthThreeOrFour`,
  `blowupGraph_maxDegree`, `blowupOrientation_conflictDegree`,
  `blowupLabeling_not_isConflictListColoring`, `blowupParamStep`, `blowupParamIter`,
  `blowupParamIter_eq`, `blowupParamIter_ratio_eq`, `blowupParamIter_conflictDegree_rpow`,
  `tendsto_iteratedBlowup_list_ratio`, `exists_uncolorable_multigraph_badfact`.

## Source notes

- **Statement discrepancies in `` (`arXiv:2107.04253v1`)**: ``
  writes exact list-size equality $\ell = \alpha \sqrt{\Delta / \ln \Delta}$ for every
  $\alpha \ge 1$ and $f(\alpha) = 15/16$ for $\alpha = 2\sqrt{2} + o(1)$. Uncountability of
  $[1, \infty)$ vs countability of $\mathbb{N} \times \mathbb{N}$ rules out exact integer
  list-size equality for all $\alpha \ge 1$ (`literal_badfact_disproof_exact_list_size`,
  `literal_badfact_disproof_graph_exact_list_size`), matching
  $\ell \ge \alpha \sqrt{\Delta / \ln \Delta}$ in ``; moreover
  $f(\alpha) = 7/8$ on $[2, 2\sqrt{2})$ (`badfactF_eq_seven_eighths`), so $f(\alpha) = 15/16$
  holds on $[2\sqrt{2}, 4)$ (`badfactF_eq_fifteen_sixteenths`) rather than on a two-sided
  neighborhood of $2\sqrt{2}$ (`not_eventually_badfactF_eq_fifteen_sixteenths_nhds`). Repaired in
  `exists_uncolorable_multigraph_badfact`, `exists_uncolorable_multigraph_two_sqrt_two`, and
  `exists_uncolorable_multigraph_two_sqrt_two_add_eps`.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph

/-! ### 1. Two-Vertex Banana and Star Construction -/

section Counterexample1

private abbrev CE1Vertex (Δ : ℕ) := Bool ⊕ Option (Fin Δ)
private abbrev CE1Edge (Δ : ℕ) :=
  (Fin (Nat.floor (Real.sqrt (Δ : ℝ))) × Fin (Nat.floor (Real.sqrt (Δ : ℝ)))) ⊕ Fin Δ

private def ce1IsLink (Δ : ℕ) : CE1Edge Δ → CE1Vertex Δ → CE1Vertex Δ → Prop
  | .inl _, .inl false, .inl true => True
  | .inl _, .inl true, .inl false => True
  | .inr i, .inr none, .inr (some j) => i = j
  | .inr i, .inr (some j), .inr none => i = j
  | _, _, _ => False

private lemma ce1IsLink_inl_iff {Δ : ℕ} {p} {x y : CE1Vertex Δ} :
    ce1IsLink Δ (.inl p) x y ↔
      (x = .inl false ∧ y = .inl true) ∨ (x = .inl true ∧ y = .inl false) := by
  rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;> simp [ce1IsLink]

private lemma ce1IsLink_inr_iff {Δ : ℕ} {i : Fin Δ} {x y : CE1Vertex Δ} :
    ce1IsLink Δ (.inr i) x y ↔
      (x = .inr none ∧ y = .inr (some i)) ∨ (x = .inr (some i) ∧ y = .inr none) := by
  rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;>
    simp [ce1IsLink, eq_comm]

/-- Finite loopless multigraph formed by the disjoint union of a two-vertex `⌊√Δ⌋²`-edge banana
and a `Δ`-edge star, achieving maximum degree `Δ` with no cycles of length `3` or `4`. -/
def counterexample1Graph (Δ : ℕ) :
    Graph (Bool ⊕ Option (Fin Δ))
      ((Fin (Nat.floor (Real.sqrt (Δ : ℝ))) × Fin (Nat.floor (Real.sqrt (Δ : ℝ)))) ⊕ Fin Δ) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := ce1IsLink Δ
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    rcases e with _ | _
    · rcases ce1IsLink_inl_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ce1IsLink]
    · rcases ce1IsLink_inr_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ce1IsLink]⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h1 h2 := by
    rcases e with _ | _
    · rcases ce1IsLink_inl_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ce1IsLink_inl_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases ce1IsLink_inr_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ce1IsLink_inr_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ match e with
    | .inl _ => ⟨.inl false, .inl true, trivial⟩
    | .inr i => ⟨.inr none, .inr (some i), rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma counterexample1Graph_loopless (Δ : ℕ) : (counterexample1Graph Δ).Loopless where
  not_isLoopAt e x hx := by
    rcases e with _ | _
    · rcases ce1IsLink_inl_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · rcases ce1IsLink_inr_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

private def ce1Parity {Δ : ℕ} : CE1Vertex Δ → Bool
  | .inl b => b | .inr none => false | .inr (some _) => true

private def ce1UniqueNbr {Δ : ℕ} : CE1Vertex Δ → CE1Vertex Δ
  | .inl b => .inl (!b) | .inr _ => .inr none

private lemma ce1_adj_unique_of_ne_none {Δ : ℕ} {z w : CE1Vertex Δ} (hz : z ≠ .inr none)
    (h : (counterexample1Graph Δ).Adj z w) : w = ce1UniqueNbr z := by
  rcases h with ⟨p | i, he⟩
  · rcases ce1IsLink_inl_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases ce1IsLink_inr_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hz rfl)
    · rfl

private lemma counterexample1Graph_noCycle (Δ : ℕ) :
    (counterexample1Graph Δ).NoCycleOfLengthThreeOrFour := by
  have : (counterexample1Graph Δ).Loopless := counterexample1Graph_loopless Δ
  have hpar {x y : CE1Vertex Δ} (h : (counterexample1Graph Δ).Adj x y) :
      ce1Parity x ≠ ce1Parity y := by
    rcases h with ⟨_ | _, he⟩
    · rcases ce1IsLink_inl_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ce1Parity]
    · rcases ce1IsLink_inr_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ce1Parity]
  rw [noCycleOfLengthThreeOrFour_iff_of_loopless]
  refine ⟨fun v x y hvx hvy hxy ↦ ?_, fun u v x y huv hux hvx huy _ ↦ ?_⟩
  · have h1 := hpar hvx
    have h2 := hpar hvy
    have h3 := hpar hxy
    cases hb1 : ce1Parity v <;> cases hb2 : ce1Parity x <;> cases hb3 : ce1Parity y <;> simp_all
  · by_cases hx : x = .inr none
    · subst hx; rw [ce1_adj_unique_of_ne_none hux.ne hux, ce1_adj_unique_of_ne_none hux.ne huy]
    · exact False.elim (huv ((ce1_adj_unique_of_ne_none hx hux.symm).trans
        (ce1_adj_unique_of_ne_none hx hvx.symm).symm))

private lemma ce1Graph_isLink_inl {Δ : ℕ} (p) (x y : CE1Vertex Δ) :
    (counterexample1Graph Δ).IsLink (.inl p) x y ↔
      (x = .inl false ∧ y = .inl true) ∨ (x = .inl true ∧ y = .inl false) := ce1IsLink_inl_iff

private lemma ce1Graph_isLink_inr {Δ : ℕ} (i : Fin Δ) (x y : CE1Vertex Δ) :
    (counterexample1Graph Δ).IsLink (.inr i) x y ↔
      (x = .inr none ∧ y = .inr (some i)) ∨ (x = .inr (some i) ∧ y = .inr none) :=
  ce1IsLink_inr_iff

private lemma counterexample1Graph_maxDegree (Δ : ℕ) :
    (counterexample1Graph Δ).maxDegree = Δ := by
  classical
  let G := counterexample1Graph Δ
  let ℓ := Nat.floor (Real.sqrt (Δ : ℝ))
  have : G.Loopless := counterexample1Graph_loopless Δ
  have hℓsq : ℓ ^ 2 ≤ Δ := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg ℓ)
      (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg Δ))
  have hdeg_none : G.degree (.inr none) = Δ := by
    rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
    have hinc : G.incidenceSet (.inr none) = Set.range Sum.inr := by
      ext e; simp only [mem_incidenceSet, Inc, Set.mem_range]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · rcases e with p | i
        · rcases (ce1Graph_isLink_inl p _ y).mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · exact ⟨i, rfl⟩
      · subst hi; exact ⟨.inr (some i), (ce1Graph_isLink_inr i _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
    rw [hinc, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdeg_le (x : CE1Vertex Δ) : G.degree x ≤ Δ := by
    rcases x with b | (_ | j)
    · rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
      have hsub : G.incidenceSet (.inl b) ⊆ Set.range Sum.inl := by
        rintro (p | i) ⟨y, hy⟩
        · exact ⟨p, rfl⟩
        · rcases (ce1Graph_isLink_inr i _ y).mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      refine ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq ?_).trans hℓsq
      rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, sq]
    · exact hdeg_none.le
    · rw [G.degree_eq_incidenceCount, G.incidenceCount_def]
      have hsub : G.incidenceSet (.inr (some j)) ⊆ {Sum.inr j} := by
        rintro (p | i) ⟨y, hy⟩
        · rcases (ce1Graph_isLink_inl p _ y).mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases (ce1Graph_isLink_inr i _ y).mp hy with ⟨h, _⟩ | ⟨h, _⟩
          · simp at h
          · exact Set.mem_singleton_iff.mpr (by simpa using h.symm)
      exact ((Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq
        (Set.ncard_singleton _)).trans (Nat.succ_le_of_lt (Fin.pos j))
  have : Finite V(G) := Set.finite_univ
  exact le_antisymm (maxDegree_le_iff.mpr fun x _ ↦ hdeg_le x)
    (hdeg_none.symm.le.trans (G.degree_le_maxDegree (.inr none)))

/-- For every `Δ : ℕ`, `counterexample1Graph Δ` is a finite nonempty loopless multigraph with no
cycles of length `3` or `4` and maximum degree `Δ` that admits an orientation and edge labeling of
conflict degree `⌊√Δ⌋₊` with no proper conflict coloring from lists of size `⌊√Δ⌋₊`, hence has
finite conflict choosability strictly exceeding `√Δ`. -/
theorem counterexample1_conflictChoosability_gt_sqrt (Δ : ℕ) :
    let G := counterexample1Graph Δ
    let ℓ := Nat.floor (Real.sqrt (Δ : ℝ))
    G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ Nonempty V(G) ∧
    G.NoCycleOfLengthThreeOrFour ∧ G.maxDegree = Δ ∧
    (∃ (o : G.Orientation) (τ : E(G) → ℕ × ℕ),
      o.conflictDegree τ = ℓ ∧
      ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ (fun _ ↦ Finset.range ℓ) σ) ∧
    ¬ G.IsConflictListColorable ℓ ∧
    G.conflictChoosability < ⊤ ∧
    Real.sqrt (Δ : ℝ) < (G.conflictChoosability.toNat : ℝ) := by
  classical
  let G := counterexample1Graph Δ
  let ℓ := Nat.floor (Real.sqrt (Δ : ℝ))
  have hloop : G.Loopless := counterexample1Graph_loopless Δ
  have hfinV : Finite V(G) := Set.finite_univ
  have hfinE : Finite E(G) := Set.finite_univ
  have hmax : G.maxDegree = Δ := counterexample1Graph_maxDegree Δ
  let u : V(G) := ⟨.inl false, Set.mem_univ _⟩
  let v : V(G) := ⟨.inl true, Set.mem_univ _⟩
  let o : G.Orientation :=
    ⟨fun e ↦ match e.1 with | .inl _ => u | .inr _ => ⟨.inr none, Set.mem_univ _⟩,
     fun e ↦ match e.1 with | .inl _ => v | .inr i => ⟨.inr (some i), Set.mem_univ _⟩,
     fun e ↦ by
       cases he : e.1 with
       | inl p => exact (ce1Graph_isLink_inl p _ _).mpr (.inl ⟨rfl, rfl⟩)
       | inr i => exact (ce1Graph_isLink_inr i _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
  let τ : E(G) → ℕ × ℕ := fun e ↦ match e.1 with | .inl (a, b) => (a.1, b.1) | .inr _ => (0, 0)
  have hno_col : ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ (fun _ ↦ Finset.range ℓ) σ :=
    fun ⟨σ, hσL, hσp⟩ ↦ hσp
      ⟨.inl (⟨σ u, Finset.mem_range.mp (hσL u)⟩, ⟨σ v, Finset.mem_range.mp (hσL v)⟩),
        Set.mem_univ _⟩ rfl
  have hcd : o.conflictDegree τ = ℓ := by
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔpos
    · have hℓ0 : ℓ = 0 := by simp [ℓ]
      rw [hℓ0]; refine le_antisymm (o.conflictDegree_le_iff.mpr fun c x y ↦ ?_) (Nat.zero_le _)
      rw [o.pairConflictDegree_def]
      have hempty : ({e : E(G) | (o.tail e = x ∧ o.head e = y ∧ (τ e).1 = c) ∨
          (o.tail e = y ∧ o.head e = x ∧ (τ e).2 = c)} : Set E(G)) = ∅ := by
        ext ⟨⟨a, _⟩ | i, _⟩
        · have ha := a.2; simp at ha
        · exact Fin.elim0 i
      simp [hempty]
    · have hℓpos : 1 ≤ ℓ := Nat.le_floor (by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg Δ)]; exact_mod_cast hΔpos)
      refine le_antisymm (o.conflictDegree_le_iff.mpr fun c x y ↦ ?_) ?_
      · rw [o.pairConflictDegree_def]
        let S : Set E(G) := {e : E(G) | (o.tail e = x ∧ o.head e = y ∧ (τ e).1 = c) ∨
          (o.tail e = y ∧ o.head e = x ∧ (τ e).2 = c)}
        change S.ncard ≤ ℓ
        by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · let g : E(G) → Fin ℓ := fun e ↦
            match e.1 with | .inl (a, b) => if x = u then b else a | .inr _ => ⟨0, hℓpos⟩
          have hinj : Set.InjOn g S := by
            rintro ⟨⟨a₁, b₁⟩ | i₁, _⟩ he₁ ⟨⟨a₂, b₂⟩ | i₂, _⟩ he₂ hg
            · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases he₁ with ⟨_, _, ha₁⟩ | ⟨htu, _, _⟩
                · rcases he₂ with ⟨_, _, ha₂⟩ | ⟨htu, _, _⟩
                  · exact Subtype.ext (congrArg Sum.inl
                      (Prod.ext (Fin.ext (ha₁.trans ha₂.symm)) (by simpa [g] using hg)))
                  · nomatch congrArg Subtype.val htu
                · nomatch congrArg Subtype.val htu
              · have hvu : v ≠ u := fun h ↦ by nomatch congrArg Subtype.val h
                rcases he₁ with ⟨htu, _, _⟩ | ⟨_, _, hb₁⟩
                · nomatch congrArg Subtype.val htu
                · rcases he₂ with ⟨htu, _, _⟩ | ⟨_, _, hb₂⟩
                  · nomatch congrArg Subtype.val htu
                  · exact Subtype.ext (congrArg Sum.inl
                      (Prod.ext (by simpa [g, hvu] using hg) (Fin.ext (hb₁.trans hb₂.symm))))
            · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (rcases he₂ with ⟨ht, _, _⟩ | ⟨ht, _, _⟩ <;> nomatch congrArg Subtype.val ht)
            · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (rcases he₁ with ⟨ht, _, _⟩ | ⟨ht, _, _⟩ <;> nomatch congrArg Subtype.val ht)
            · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (rcases he₁ with ⟨ht, _, _⟩ | ⟨ht, _, _⟩ <;> nomatch congrArg Subtype.val ht)
          exact (Set.ncard_le_ncard_of_injOn g (fun _ _ ↦ Set.mem_univ _) hinj
            Set.finite_univ).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
        · have hsub : S.Subsingleton := by
            rintro ⟨⟨a₁, b₁⟩ | i₁, _⟩ he₁ ⟨e₂, _⟩ he₂
            · exfalso; apply hxy; rcases he₁ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
                [exact .inl ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩]
            · rcases e₂ with ⟨a₂, b₂⟩ | i₂
              · exfalso; apply hxy; rcases he₂ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
                  [exact .inl ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩]
              · rcases he₁ with ⟨ht₁, hh₁, _⟩ | ⟨ht₁, hh₁, _⟩ <;>
                  rcases he₂ with ⟨ht₂, hh₂, _⟩ | ⟨ht₂, hh₂, _⟩
                · have hval := congrArg Subtype.val (hh₁.trans hh₂.symm)
                  simp only [o, Sum.inr.injEq, Option.some.injEq] at hval
                  exact Subtype.ext (congrArg Sum.inr hval)
                · exfalso
                  have hval := congrArg Subtype.val (ht₁.trans hh₂.symm); simp [o] at hval
                · exfalso
                  have hval := congrArg Subtype.val (hh₁.trans ht₂.symm); simp [o] at hval
                · have hval := congrArg Subtype.val (hh₁.trans hh₂.symm)
                  simp only [o, Sum.inr.injEq, Option.some.injEq] at hval
                  exact Subtype.ext (congrArg Sum.inr hval)
          exact ((Set.ncard_le_one hsub.finite).mpr hsub).trans hℓpos
      · refine le_trans ?_ (o.pairConflictDegree_le_conflictDegree τ 0 u v)
        rw [o.pairConflictDegree_def]
        let f : Fin ℓ → E(G) := fun b ↦ ⟨.inl (⟨0, hℓpos⟩, b), Set.mem_univ _⟩
        have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ by
          simpa [f] using congrArg Subtype.val h
        have hsub : Set.range f ⊆ ({e : E(G) | (o.tail e = u ∧ o.head e = v ∧ (τ e).1 = 0) ∨
            (o.tail e = v ∧ o.head e = u ∧ (τ e).2 = 0)} : Set E(G)) := by
          rintro _ ⟨b, rfl⟩; exact .inl ⟨rfl, rfl, rfl⟩
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans' ?_
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnot : ¬ G.IsConflictListColorable ℓ := fun hcol ↦
    hno_col (hcol o τ (fun _ ↦ Finset.range ℓ) (fun _ ↦ Finset.card_range ℓ))
  have hne_top : G.conflictChoosability ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (conflictChoosability_le_of_isConflictListColorable
      (isConflictListColorable_of_maxDegree_lt (hmax.symm ▸ Nat.lt_succ_self Δ)))
  have hle_ch : ((ℓ + 1 : ℕ) : ℕ∞) ≤ G.conflictChoosability := by
    rw [conflictChoosability_def]; refine le_iInf₂ fun k hk ↦ ?_
    by_contra hlt
    have hkle : k ≤ ℓ := by
      have : k < ℓ + 1 := by exact_mod_cast lt_of_not_ge hlt
      omega
    exact hnot (fun o' ↦ (hk o').mono hkle)
  have hle_toNat : ℓ + 1 ≤ G.conflictChoosability.toNat := by
    exact_mod_cast (ENat.natCast_toNat hne_top).symm ▸ hle_ch
  exact ⟨hloop, hfinV, hfinE, ⟨u⟩, counterexample1Graph_noCycle Δ, hmax, ⟨o, τ, hcd, hno_col⟩,
    hnot, lt_top_iff_ne_top.mpr hne_top,
    (Nat.lt_floor_add_one (Real.sqrt (Δ : ℝ))).trans_le (by exact_mod_cast hle_toNat)⟩

end Counterexample1

/-! ### 2. The Exponent Function `badfactF` and Statement-Discrepancy Disproofs -/

section BadfactF

/-- Conflict-degree exponent `f(α) = 1 - 2 ^ (-⌊log_{√2} α⌋ - 1)` governing the iterated blowup
construction for list-size constant `α ≥ 1`. -/
def badfactF (α : ℝ) : ℝ := 1 - (2 : ℝ) ^ (-Int.floor (Real.logb (Real.sqrt 2) α) - 1)

/-- Explicit formula for `badfactF α`. -/
theorem badfactF_def (α : ℝ) :
    badfactF α = 1 - (2 : ℝ) ^ (-Int.floor (Real.logb (Real.sqrt 2) α) - 1) := by rfl

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
private lemma logb_sqrt_two_nonneg {α : ℝ} (hα : 1 ≤ α) : 0 ≤ Real.logb (Real.sqrt 2) α :=
  div_nonneg (Real.log_nonneg hα) (Real.log_pos one_lt_sqrt_two).le
private lemma logb_sqrt_two_pow (n : ℕ) : Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ n) = n := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by positivity) one_lt_sqrt_two.ne']

/-- `badfactF α` is nonnegative for all `α ≥ 1`. -/
theorem badfactF_nonneg {α : ℝ} (hα : 1 ≤ α) : 0 ≤ badfactF α := by
  rw [badfactF_def, sub_nonneg]
  have hfl : (0 : ℤ) ≤ Int.floor (Real.logb (Real.sqrt 2) α) :=
    Int.floor_nonneg.mpr (logb_sqrt_two_nonneg hα)
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- `badfactF α` is strictly less than `1` for every real `α`. -/
theorem badfactF_lt_one (α : ℝ) : badfactF α < 1 := by
  rw [badfactF_def, sub_lt_self_iff]; exact zpow_pos (by norm_num) _

/-- `badfactF` is nondecreasing on `[1, ∞)`. -/
theorem badfactF_monotoneOn : MonotoneOn badfactF (Set.Ici (1 : ℝ)) := by
  intro α hα β _ hαβ; rw [badfactF_def, badfactF_def]
  have hfl : Int.floor (Real.logb (Real.sqrt 2) α) ≤ Int.floor (Real.logb (Real.sqrt 2) β) :=
    Int.floor_mono (Real.logb_le_logb_of_le one_lt_sqrt_two (zero_lt_one.trans_le hα) hαβ)
  linarith [zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num)
    (show -⌊Real.logb (Real.sqrt 2) β⌋ - 1 ≤ -⌊Real.logb (Real.sqrt 2) α⌋ - 1 by omega)]

/-- `badfactF α` tends to `1` as `α → ∞`. -/
theorem tendsto_badfactF_atTop : Filter.Tendsto badfactF Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun α : ℝ ↦ Real.logb (Real.sqrt 2) α) Filter.atTop Filter.atTop :=
    Real.tendsto_logb_atTop one_lt_sqrt_two
  have hpow : Filter.Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (-⌊Real.logb (Real.sqrt 2) α⌋ - 1))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hnat : Filter.Tendsto (fun α : ℝ ↦ Int.toNat ⌊Real.logb (Real.sqrt 2) α⌋)
        Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun N ↦
      let ⟨A, hA⟩ := Filter.tendsto_atTop_atTop.mp hlog (N : ℝ)
      ⟨A, fun α hα ↦ by
        have : (N : ℤ) ≤ ⌊Real.logb (Real.sqrt 2) α⌋ :=
          Int.le_floor.mpr (by exact_mod_cast hA α hα)
        omega⟩
    refine (ht.comp hnat).congr' ?_
    filter_upwards [hlog.eventually_ge_atTop 0] with α hα
    have hfl : 0 ≤ ⌊Real.logb (Real.sqrt 2) α⌋ := Int.floor_nonneg.mpr hα
    have hcast : ((Int.toNat ⌊Real.logb (Real.sqrt 2) α⌋ + 1 : ℕ) : ℤ) =
        ⌊Real.logb (Real.sqrt 2) α⌋ + 1 := by omega
    dsimp only [Function.comp_def]
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, hcast, neg_add, ← sub_eq_add_neg]
  simpa only [sub_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).congr fun α ↦ (badfactF_def α).symm

private lemma logb_sqrt_two_two_mul_sqrt_two : Real.logb (Real.sqrt 2) (2 * Real.sqrt 2) = 3 := by
  have h3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ', Real.sq_sqrt (by norm_num), mul_comm]
  simpa [h3] using logb_sqrt_two_pow 3

/-- On the right-sided interval `[2√2, 4)`, `badfactF α = 15 / 16`. -/
theorem badfactF_eq_fifteen_sixteenths {α : ℝ} (hα : α ∈ Set.Ico (2 * Real.sqrt 2) 4) :
    badfactF α = 15 / 16 := by
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  have h4 : Real.logb (Real.sqrt 2) 4 = 4 := by
    have hpow : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    simpa [hpow] using logb_sqrt_two_pow 4
  have hle : (3 : ℝ) ≤ Real.logb (Real.sqrt 2) α := logb_sqrt_two_two_mul_sqrt_two.symm.trans_le
    (Real.logb_le_logb_of_le one_lt_sqrt_two hpos hα.1)
  have hlt : Real.logb (Real.sqrt 2) α < 4 :=
    ((Real.logb_lt_logb_iff one_lt_sqrt_two (hpos.trans_le hα.1) (by norm_num)).mpr hα.2).trans_eq
      h4
  have hfl : Int.floor (Real.logb (Real.sqrt 2) α) = 3 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; exact hle, by norm_num; exact hlt⟩
  rw [badfactF_def, hfl]; norm_num

/-- On the interval `[2, 2√2)` immediately to the left of `2√2`, `badfactF α = 7 / 8`. -/
theorem badfactF_eq_seven_eighths {α : ℝ} (hα : α ∈ Set.Ico 2 (2 * Real.sqrt 2)) :
    badfactF α = 7 / 8 := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  have h2 : Real.logb (Real.sqrt 2) 2 = 2 := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using logb_sqrt_two_pow 2
  have hle : (2 : ℝ) ≤ Real.logb (Real.sqrt 2) α :=
    h2.symm.trans_le (Real.logb_le_logb_of_le one_lt_sqrt_two hpos hα.1)
  have hlt : Real.logb (Real.sqrt 2) α < 3 :=
    ((Real.logb_lt_logb_iff one_lt_sqrt_two (hpos.trans_le hα.1)
      (by positivity)).mpr hα.2).trans_eq logb_sqrt_two_two_mul_sqrt_two
  have hfl : Int.floor (Real.logb (Real.sqrt 2) α) = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; exact hle, by norm_num; exact hlt⟩
  rw [badfactF_def, hfl]; norm_num

/-- `badfactF α = 15 / 16` fails to hold on any two-sided neighborhood of `2√2`, since
`badfactF α = 7 / 8` for all `α ∈ [2, 2√2)`. -/
theorem not_eventually_badfactF_eq_fifteen_sixteenths_nhds :
    ¬ ∀ᶠ α in nhds (2 * Real.sqrt 2), badfactF α = 15 / 16 := by
  intro hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let α : ℝ := max 2 (2 * Real.sqrt 2 - ε / 2)
  have hα_mem : α ∈ Set.Ico 2 (2 * Real.sqrt 2) :=
    ⟨le_max_left _ _, max_lt (by nlinarith [one_lt_sqrt_two]) (by linarith)⟩
  have hdist : dist α (2 * Real.sqrt 2) < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (2 : ℝ) (2 * Real.sqrt 2 - ε / 2)], by linarith [hα_mem.2]⟩
  linarith [hball hdist, badfactF_eq_seven_eighths hα_mem]

/-- Uncountability disproof of exact integer list-size equality: it is false that for every real
`α ≥ 1` there exist natural numbers `ℓ` and `Δ ≥ 2` satisfying `ℓ = α √(Δ / ln Δ)`. -/
theorem literal_badfact_disproof_exact_list_size :
    ¬ ∀ α : ℝ, 1 ≤ α →
      ∃ ℓ Δ : ℕ, 2 ≤ Δ ∧ (ℓ : ℝ) = α * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) := by
  intro h
  let g : Set.Ici (1 : ℝ) → ℕ × ℕ := fun x ↦
    (Classical.choose (h x.1 x.2), Classical.choose (Classical.choose_spec (h x.1 x.2)))
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    let hx₁ := h x.1 x.2
    let hy₁ := h y.1 y.2
    let ℓx : ℕ := Classical.choose hx₁
    let Δx : ℕ := Classical.choose (Classical.choose_spec hx₁)
    let ℓy : ℕ := Classical.choose hy₁
    let Δy : ℕ := Classical.choose (Classical.choose_spec hy₁)
    have hx : 2 ≤ Δx ∧ (ℓx : ℝ) = x.1 * Real.sqrt ((Δx : ℝ) / Real.log (Δx : ℝ)) :=
      Classical.choose_spec (Classical.choose_spec hx₁)
    have hy : 2 ≤ Δy ∧ (ℓy : ℝ) = y.1 * Real.sqrt ((Δy : ℝ) / Real.log (Δy : ℝ)) :=
      Classical.choose_spec (Classical.choose_spec hy₁)
    have hℓ : ℓx = ℓy := congrArg Prod.fst hxy
    have hΔ : Δx = Δy := congrArg Prod.snd hxy
    have hsqrt_pos : 0 < Real.sqrt ((Δx : ℝ) / Real.log (Δx : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by have := hx.1; omega : 0 < Δx))
        (Real.log_pos (by exact_mod_cast (by have := hx.1; omega : 1 < Δx))))
    exact Subtype.ext (mul_right_cancel₀ hsqrt_pos.ne' (by rw [← hx.2, hℓ, hy.2, hΔ]))
  exact @not_uncountable (Set.Ici (1 : ℝ)) hg_inj.countable
    (Cardinal.aleph0_lt_mk_iff.mp (Cardinal.mk_Ici_real 1 ▸ Cardinal.aleph0_lt_continuum))

/-- Graph-level corollary of `literal_badfact_disproof_exact_list_size`: there cannot exist for
every real `α ≥ 1` a nonempty finite multigraph `G` with `2 ≤ G.maxDegree` and vertex lists `L`
all of exact real-valued size `α √(G.maxDegree / ln G.maxDegree)`. -/
theorem literal_badfact_disproof_graph_exact_list_size :
    ¬ ∀ α : ℝ, 1 ≤ α →
      ∃ (V E : Type) (G : Graph V E) (_ : Finite V(G)) (_ : Finite E(G)) (L : V(G) → Finset ℕ),
        Nonempty V(G) ∧ 2 ≤ G.maxDegree ∧
        ∀ v, ((L v).card : ℝ) =
          α * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) :=
  fun h ↦ literal_badfact_disproof_exact_list_size fun α hα ↦
    let ⟨_, _, G, _, _, L, ⟨v₀⟩, hΔ, hL⟩ := h α hα
    ⟨(L v₀).card, G.maxDegree, hΔ, hL v₀⟩

end BadfactF

/-! ### 3. Parallel-Edge Blowup and Repaired Conflict-Degree Lower Bounds -/

section Blowup

/-- The `M²` parallel-edge blowup of `G₀`, replacing every edge `e₀ : E(G₀)` by `M²` parallel
edges `(e₀, r₁, r₂)` with the same endpoints as `e₀`. -/
@[expose]
def blowupGraph {α β : Type*} (G₀ : Graph α β) (M : ℕ) :
    Graph α (E(G₀) × Fin M × Fin M) where
  vertexSet := V(G₀)
  edgeSet := Set.univ
  IsLink e x y := G₀.IsLink e.1.1 x y
  isLink_symm e _ := G₀.isLink_symm e.1.2
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := G₀.eq_or_eq_of_isLink_of_isLink h1 h2
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ (G₀.edge_mem_iff_exists_isLink e.1.1).mp e.1.2, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ h := G₀.left_mem_of_isLink h

/-- Vertex set of `blowupGraph G₀ M`. -/
@[simp] theorem blowupGraph_vertexSet {α β : Type*} (G₀ : Graph α β) (M : ℕ) :
    V(blowupGraph G₀ M) = V(G₀) := rfl

/-- Edge set of `blowupGraph G₀ M`. -/
@[simp] theorem blowupGraph_edgeSet {α β : Type*} (G₀ : Graph α β) (M : ℕ) :
    E(blowupGraph G₀ M) = Set.univ := rfl

/-- Link relation in `blowupGraph G₀ M`. -/
@[simp] theorem blowupGraph_isLink {α β : Type*} (G₀ : Graph α β) (M : ℕ)
    (e : E(G₀) × Fin M × Fin M) (x y : α) :
    (blowupGraph G₀ M).IsLink e x y ↔ G₀.IsLink e.1.1 x y := Iff.rfl

/-- Orientation of `blowupGraph G₀ M` lifted from an orientation `o₀` of `G₀`. -/
def blowupOrientation {α β : Type*} {G₀ : Graph α β} (o₀ : G₀.Orientation) (M : ℕ) :
    (blowupGraph G₀ M).Orientation where
  tail e := o₀.tail e.1.1
  head e := o₀.head e.1.1
  isLink e := o₀.isLink e.1.1

/-- Tail of an edge under `blowupOrientation o₀ M`. -/
@[simp] theorem blowupOrientation_tail {α β : Type*} {G₀ : Graph α β} (o₀ : G₀.Orientation)
    (M : ℕ) (e : E(blowupGraph G₀ M)) : (blowupOrientation o₀ M).tail e = o₀.tail e.1.1 := by rfl

/-- Head of an edge under `blowupOrientation o₀ M`. -/
@[simp] theorem blowupOrientation_head {α β : Type*} {G₀ : Graph α β} (o₀ : G₀.Orientation)
    (M : ℕ) (e : E(blowupGraph G₀ M)) : (blowupOrientation o₀ M).head e = o₀.head e.1.1 := by rfl

/-- Block-product edge labeling of `blowupGraph G₀ M` assigning to `(e₀, r₁, r₂)` the color pair
`((τ₀ e₀).1 * M + r₁, (τ₀ e₀).2 * M + r₂)`. -/
def blowupLabeling {α β : Type*} {G₀ : Graph α β} (τ₀ : E(G₀) → ℕ × ℕ) (M : ℕ) :
    E(blowupGraph G₀ M) → ℕ × ℕ :=
  fun e ↦ ((τ₀ e.1.1).1 * M + e.1.2.1.1, (τ₀ e.1.1).2 * M + e.1.2.2.1)

/-- Function-level definition of `blowupLabeling`. -/
theorem blowupLabeling_def {α β : Type*} {G₀ : Graph α β} (τ₀ : E(G₀) → ℕ × ℕ) (M : ℕ) :
    blowupLabeling τ₀ M =
      fun e ↦ ((τ₀ e.1.1).1 * M + e.1.2.1.1, (τ₀ e.1.1).2 * M + e.1.2.2.1) := by rfl

/-- Evaluation formula for `blowupLabeling τ₀ M`. -/
@[simp] theorem blowupLabeling_apply {α β : Type*} {G₀ : Graph α β} (τ₀ : E(G₀) → ℕ × ℕ) (M : ℕ)
    (e : E(blowupGraph G₀ M)) :
    blowupLabeling τ₀ M e =
      ((τ₀ e.1.1).1 * M + e.1.2.1.1, (τ₀ e.1.1).2 * M + e.1.2.2.1) := by rfl

/-- `blowupGraph G₀ M` is loopless whenever `G₀` is loopless. -/
theorem blowupGraph_loopless {α β : Type*} (G₀ : Graph α β) [G₀.Loopless] (M : ℕ) :
    (blowupGraph G₀ M).Loopless where
  not_isLoopAt e x hx := G₀.not_isLoopAt e.1.1 x hx

/-- `V(blowupGraph G₀ M)` is finite whenever `V(G₀)` is finite. -/
theorem blowupGraph_finite_vertexSet {α β : Type*} (G₀ : Graph α β) [Finite V(G₀)] (M : ℕ) :
    Finite V(blowupGraph G₀ M) := inferInstanceAs (Finite V(G₀))

/-- `E(blowupGraph G₀ M)` is finite whenever `E(G₀)` is finite. -/
theorem blowupGraph_finite_edgeSet {α β : Type*} (G₀ : Graph α β) [Finite E(G₀)] (M : ℕ) :
    Finite E(blowupGraph G₀ M) := Set.finite_univ

private lemma blowupGraph_adj_iff {α β : Type*} {G₀ : Graph α β} {M : ℕ} (hM : 1 ≤ M)
    (x y : α) : (blowupGraph G₀ M).Adj x y ↔ G₀.Adj x y :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.1.1, he⟩, fun ⟨e, he⟩ ↦ ⟨(⟨e, he.edge_mem⟩, ⟨0, hM⟩, ⟨0, hM⟩), he⟩⟩

/-- For `1 ≤ M`, `blowupGraph G₀ M` has no cycles of length `3` or `4` whenever the loopless
multigraph `G₀` has no cycles of length `3` or `4`. -/
theorem blowupGraph_noCycleOfLengthThreeOrFour {α β : Type*} {G₀ : Graph α β} [G₀.Loopless]
    {M : ℕ} (hM : 1 ≤ M) (hcyc : G₀.NoCycleOfLengthThreeOrFour) :
    (blowupGraph G₀ M).NoCycleOfLengthThreeOrFour := by
  have : (blowupGraph G₀ M).Loopless := blowupGraph_loopless G₀ M
  rw [noCycleOfLengthThreeOrFour_iff_of_loopless] at hcyc ⊢
  simpa only [blowupGraph_adj_iff hM] using hcyc

/-- Every vertex degree in `blowupGraph G₀ M` scales by `M ^ 2`. -/
theorem blowupGraph_degree {α β : Type*} (G₀ : Graph α β) [G₀.Loopless] (M : ℕ) (x : α) :
    (blowupGraph G₀ M).degree x = G₀.degree x * M ^ 2 := by
  have : (blowupGraph G₀ M).Loopless := blowupGraph_loopless G₀ M
  rw [(blowupGraph G₀ M).degree_eq_incidenceCount, (blowupGraph G₀ M).incidenceCount_def,
    G₀.degree_eq_incidenceCount, G₀.incidenceCount_def]
  let S₀ : Set E(G₀) := {e₀ : E(G₀) | G₀.Inc e₀.1 x}
  have hS₀_card : S₀.ncard = (G₀.incidenceSet x).ncard := by
    have himg : Subtype.val '' S₀ = G₀.incidenceSet x := by
      ext b; simp only [Set.mem_image, S₀, Set.mem_ofPred_eq, mem_incidenceSet]
      exact ⟨fun ⟨e₀, he₀, hval⟩ ↦ hval ▸ he₀, fun hb ↦ ⟨⟨b, hb.edge_mem⟩, hb, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hinc : (blowupGraph G₀ M).incidenceSet x = S₀ ×ˢ (Set.univ : Set (Fin M × Fin M)) := by
    ext ⟨e₀, r₁, r₂⟩; simp [mem_incidenceSet, Inc, S₀]
  rw [hinc, Set.ncard_prod, hS₀_card, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- The maximum degree of `blowupGraph G₀ M` equals `G₀.maxDegree * M ^ 2`. -/
theorem blowupGraph_maxDegree {α β : Type*} (G₀ : Graph α β) [G₀.Loopless]
    [Finite V(G₀)] (M : ℕ) : (blowupGraph G₀ M).maxDegree = G₀.maxDegree * M ^ 2 := by
  have : Finite V(blowupGraph G₀ M) := blowupGraph_finite_vertexSet G₀ M
  refine le_antisymm (maxDegree_le_iff.mpr fun x _ ↦ ?_) ?_
  · rw [blowupGraph_degree]; exact Nat.mul_le_mul_right (M ^ 2) (G₀.degree_le_maxDegree x)
  · rcases V(G₀).eq_empty_or_nonempty with hV | hV
    · simp [maxDegree_def, hV]
    · obtain ⟨x₀, _, hx₀⟩ := (G₀.maxDegree_def ▸
        Nat.sSup_mem (hV.image G₀.degree) ((Set.toFinite V(G₀)).image G₀.degree).bddAbove :
        G₀.maxDegree ∈ G₀.degree '' V(G₀))
      exact (by rw [blowupGraph_degree, hx₀] : G₀.maxDegree * M ^ 2 = _).trans_le
        ((blowupGraph G₀ M).degree_le_maxDegree x₀)

private lemma mul_add_fin_eq_iff {M : ℕ} (hM : 1 ≤ M) (a c : ℕ) (r : Fin M) :
    a * M + r.1 = c ↔ a = c / M ∧ r = ⟨c % M, Nat.mod_lt c hM⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hr⟩ ↦ by
    subst ha; rw [congrArg Fin.val hr, mul_comm, Nat.div_add_mod]⟩
  subst h
  exact ⟨by rw [add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt r.2, zero_add],
    Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2])⟩

/-- For `1 ≤ M`, every pair conflict degree in `(blowupOrientation o₀ M, blowupLabeling τ₀ M)` at
color `c` equals `M` times the base pair conflict degree at color `c / M`. -/
theorem blowupOrientation_pairConflictDegree {α β : Type*} {G₀ : Graph α β} [G₀.Loopless]
    (o₀ : G₀.Orientation) (τ₀ : E(G₀) → ℕ × ℕ) {M : ℕ} (hM : 1 ≤ M)
    (c : ℕ) (u v : V(blowupGraph G₀ M)) :
    (blowupOrientation o₀ M).pairConflictDegree (blowupLabeling τ₀ M) c u v =
      o₀.pairConflictDegree τ₀ (c / M) ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ * M := by
  classical
  let u₀ : V(G₀) := ⟨u.1, u.2⟩
  let v₀ : V(G₀) := ⟨v.1, v.2⟩
  have htail_eq (e : E(blowupGraph G₀ M)) (w : V(blowupGraph G₀ M)) :
      (blowupOrientation o₀ M).tail e = w ↔ o₀.tail e.1.1 = ⟨w.1, w.2⟩ := by
    simp only [Subtype.ext_iff]; rfl
  have hhead_eq (e : E(blowupGraph G₀ M)) (w : V(blowupGraph G₀ M)) :
      (blowupOrientation o₀ M).head e = w ↔ o₀.head e.1.1 = ⟨w.1, w.2⟩ := by
    simp only [Subtype.ext_iff]; rfl
  rw [(blowupOrientation o₀ M).pairConflictDegree_def, o₀.pairConflictDegree_def]
  let r₀ : Fin M := ⟨c % M, Nat.mod_lt c hM⟩
  let S₀ : Set E(G₀) := {e₀ : E(G₀) |
    (o₀.tail e₀ = u₀ ∧ o₀.head e₀ = v₀ ∧ (τ₀ e₀).1 = c / M) ∨
    (o₀.tail e₀ = v₀ ∧ o₀.head e₀ = u₀ ∧ (τ₀ e₀).2 = c / M)}
  let φ : E(G₀) × Fin M → E(blowupGraph G₀ M) := fun ⟨e₀, s⟩ ↦
    ⟨(e₀, if o₀.tail e₀ = u₀ then (r₀, s) else (s, r₀)), Set.mem_univ _⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
    have he : e₁ = e₂ := congrArg (fun x : E(blowupGraph G₀ M) ↦ x.1.1) h
    subst he
    have hp := congrArg (fun x : E(blowupGraph G₀ M) ↦ x.1.2) h
    by_cases h₁ : o₀.tail e₁ = u₀ <;> exact Prod.ext rfl (by simpa [φ, h₁] using hp)
  have himg : φ '' (S₀ ×ˢ (Set.univ : Set (Fin M))) = {e : E(blowupGraph G₀ M) |
      ((blowupOrientation o₀ M).tail e = u ∧ (blowupOrientation o₀ M).head e = v ∧
        (blowupLabeling τ₀ M e).1 = c) ∨
      ((blowupOrientation o₀ M).tail e = v ∧ (blowupOrientation o₀ M).head e = u ∧
        (blowupLabeling τ₀ M e).2 = c)} := by
    ext e; simp only [Set.mem_ofPred_eq, htail_eq, hhead_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e₀, s⟩, ⟨he₀, _⟩, rfl⟩
      have hth : o₀.tail e₀ ≠ o₀.head e₀ := fun h ↦ (o₀.isLink e₀).ne (congrArg Subtype.val h)
      rcases he₀ with ⟨ht, hh, hc₁⟩ | ⟨ht, hh, hc₂⟩
      · simp only [blowupLabeling_apply, φ, u₀, ht, ↓reduceIte]
        exact .inl ⟨trivial, hh, (mul_add_fin_eq_iff hM _ c r₀).mpr ⟨hc₁, rfl⟩⟩
      · have htu : o₀.tail e₀ ≠ u₀ := fun h ↦ hth (h.trans hh.symm)
        simp only [blowupLabeling_apply, φ, u₀, htu, ↓reduceIte]
        exact .inr ⟨ht, hh, (mul_add_fin_eq_iff hM _ c r₀).mpr ⟨hc₂, rfl⟩⟩
    · rintro hmem; rcases e with ⟨⟨e₀, r₁, r₂⟩, _⟩
      simp only [blowupLabeling_apply] at hmem
      have hth : o₀.tail e₀ ≠ o₀.head e₀ := fun h ↦ (o₀.isLink e₀).ne (congrArg Subtype.val h)
      rcases hmem with ⟨ht, hh, hc₁⟩ | ⟨ht, hh, hc₂⟩
      · obtain ⟨hq, hr⟩ := (mul_add_fin_eq_iff hM (τ₀ e₀).1 c r₁).mp hc₁
        exact ⟨(e₀, r₂), ⟨.inl ⟨ht, hh, hq⟩, Set.mem_univ _⟩, by simp [φ, u₀, ht, r₀, ← hr]⟩
      · obtain ⟨hq, hr⟩ := (mul_add_fin_eq_iff hM (τ₀ e₀).2 c r₂).mp hc₂
        have htu : o₀.tail e₀ ≠ u₀ := fun h ↦ hth (h.trans hh.symm)
        exact ⟨(e₀, r₁), ⟨.inr ⟨ht, hh, hq⟩, Set.mem_univ _⟩, by simp [φ, u₀, htu, r₀, ← hr]⟩
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `1 ≤ M`, the conflict degree of `(blowupOrientation o₀ M, blowupLabeling τ₀ M)` equals
`o₀.conflictDegree τ₀ * M`. -/
theorem blowupOrientation_conflictDegree {α β : Type*} {G₀ : Graph α β} [G₀.Loopless]
    [Finite E(G₀)] (o₀ : G₀.Orientation) (τ₀ : E(G₀) → ℕ × ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (blowupOrientation o₀ M).conflictDegree (blowupLabeling τ₀ M) =
      o₀.conflictDegree τ₀ * M := by
  have : Finite E(blowupGraph G₀ M) := blowupGraph_finite_edgeSet G₀ M
  refine le_antisymm (Orientation.conflictDegree_le_iff.mpr fun c u v ↦ ?_) ?_
  · rw [blowupOrientation_pairConflictDegree o₀ τ₀ hM]
    exact Nat.mul_le_mul_right M
      (o₀.pairConflictDegree_le_conflictDegree τ₀ (c / M) ⟨u.1, u.2⟩ ⟨v.1, v.2⟩)
  · have hdiv : o₀.conflictDegree τ₀ ≤
        (blowupOrientation o₀ M).conflictDegree (blowupLabeling τ₀ M) / M :=
      Orientation.conflictDegree_le_iff.mpr fun c u₀ v₀ ↦ (Nat.le_div_iff_mul_le hM).mpr <| by
        calc o₀.pairConflictDegree τ₀ c u₀ v₀ * M
            = (blowupOrientation o₀ M).pairConflictDegree (blowupLabeling τ₀ M) (c * M)
                ⟨u₀.1, u₀.2⟩ ⟨v₀.1, v₀.2⟩ := by
              rw [blowupOrientation_pairConflictDegree o₀ τ₀ hM, Nat.mul_div_cancel c hM]
          _ ≤ _ := (blowupOrientation o₀ M).pairConflictDegree_le_conflictDegree _ (c * M)
              ⟨u₀.1, u₀.2⟩ ⟨v₀.1, v₀.2⟩
    exact (Nat.mul_le_mul_right M hdiv).trans (Nat.div_mul_le_self _ M)

/-- Uncolorability transfer across `blowupGraph G₀ M`: for `1 ≤ M`, if `(G₀, o₀, τ₀)` admits no
proper conflict coloring from `[ℓ]`, then `(blowupGraph G₀ M, blowupOrientation o₀ M,
blowupLabeling τ₀ M)` admits no proper conflict coloring from `[ℓ * M]`. -/
theorem blowupLabeling_not_isConflictListColoring {α β : Type*} {G₀ : Graph α β}
    {o₀ : G₀.Orientation} {τ₀ : E(G₀) → ℕ × ℕ} {ℓ M : ℕ} (hM : 1 ≤ M)
    (hno : ¬ ∃ σ : V(G₀) → ℕ, o₀.IsConflictListColoring τ₀ (fun _ ↦ Finset.range ℓ) σ) :
    ¬ ∃ σ' : V(blowupGraph G₀ M) → ℕ,
      (blowupOrientation o₀ M).IsConflictListColoring (blowupLabeling τ₀ M)
        (fun _ ↦ Finset.range (ℓ * M)) σ' := by
  rintro ⟨σ', hσ'L, hσ'p⟩; apply hno
  refine ⟨fun v ↦ σ' ⟨v.1, v.2⟩ / M, fun v ↦ ?_, fun e₀ heq ↦ ?_⟩
  · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr (Finset.mem_range.mp (hσ'L _)))
  · let u : V(blowupGraph G₀ M) := ⟨(o₀.tail e₀).1, (o₀.tail e₀).2⟩
    let v : V(blowupGraph G₀ M) := ⟨(o₀.head e₀).1, (o₀.head e₀).2⟩
    let e : E(blowupGraph G₀ M) :=
      ⟨(e₀, ⟨σ' u % M, Nat.mod_lt _ hM⟩, ⟨σ' v % M, Nat.mod_lt _ hM⟩), Set.mem_univ _⟩
    have htu : (blowupOrientation o₀ M).tail e = u := Subtype.ext rfl
    have hhv : (blowupOrientation o₀ M).head e = v := Subtype.ext rfl
    apply hσ'p e; rw [blowupLabeling_apply, htu, hhv]
    dsimp only [e]; rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
    exact Prod.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod])
      (by dsimp only; rw [mul_comm, Nat.div_add_mod])

/-- One step `(ℓ, Δ, D) ↦ (ℓ², Δ * ℓ², D * ℓ)` of the iterated blowup parameter recurrence. -/
def blowupParamStep (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1 ^ 2, p.2.1 * p.1 ^ 2, p.2.2 * p.1)

/-- Explicit formula for `blowupParamStep`. -/
theorem blowupParamStep_def (p : ℕ × ℕ × ℕ) :
    blowupParamStep p = (p.1 ^ 2, p.2.1 * p.1 ^ 2, p.2.2 * p.1) := by rfl

/-- The `k`-th iterate `(ℓ_k, Δ_k, D_k)` of `blowupParamStep` starting from `(ℓ₀, Δ₀, D₀)`. -/
def blowupParamIter (ℓ₀ Δ₀ D₀ k : ℕ) : ℕ × ℕ × ℕ := (blowupParamStep^[k]) (ℓ₀, Δ₀, D₀)

/-- Explicit formula for `blowupParamIter`. -/
theorem blowupParamIter_def (ℓ₀ Δ₀ D₀ k : ℕ) :
    blowupParamIter ℓ₀ Δ₀ D₀ k = (blowupParamStep^[k]) (ℓ₀, Δ₀, D₀) := by rfl

/-- Closed-form solution of the `k`-fold blowup recurrence `(ℓ_k, Δ_k, D_k)`. -/
theorem blowupParamIter_eq (ℓ₀ Δ₀ D₀ k : ℕ) :
    blowupParamIter ℓ₀ Δ₀ D₀ k =
      (ℓ₀ ^ (2 ^ k), Δ₀ * ℓ₀ ^ (2 * (2 ^ k - 1)), D₀ * ℓ₀ ^ (2 ^ k - 1)) := by
  induction k with
  | zero => simp [blowupParamIter_def]
  | succ k ih =>
    rw [blowupParamIter_def, Function.iterate_succ_apply', ← blowupParamIter_def, ih,
      blowupParamStep_def]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    refine Prod.ext (by dsimp only; rw [← pow_mul, pow_succ]) (Prod.ext ?_ ?_)
    · dsimp only; rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega
    · dsimp only; rw [mul_assoc, ← pow_add]; congr 2; omega

/-- Algebraic degree-to-list-size invariance `(Δ_k : ℝ) * ℓ₀² = (Δ₀ : ℝ) * ℓ_k²` across `k`
blowup iterations. -/
theorem blowupParamIter_ratio_eq (ℓ₀ Δ₀ D₀ k : ℕ) :
    ((blowupParamIter ℓ₀ Δ₀ D₀ k).2.1 : ℝ) * (ℓ₀ : ℝ) ^ 2 =
      (Δ₀ : ℝ) * ((blowupParamIter ℓ₀ Δ₀ D₀ k).1 : ℝ) ^ 2 := by
  rw [blowupParamIter_eq]; dsimp only
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hnat : Δ₀ * ℓ₀ ^ (2 * (2 ^ k - 1)) * ℓ₀ ^ 2 = Δ₀ * (ℓ₀ ^ (2 ^ k)) ^ 2 := by
    rw [mul_assoc, ← pow_add, show 2 * (2 ^ k - 1) + 2 = 2 ^ k * 2 by omega, pow_mul]
  exact_mod_cast hnat

/-- Exact real power law `(D_k : ℝ) = (ℓ_k : ℝ) ^ (1 - 2 ^ (-k))` for `D₀ = 1`. -/
theorem blowupParamIter_conflictDegree_rpow (ℓ₀ Δ₀ k : ℕ) :
    ((blowupParamIter ℓ₀ Δ₀ 1 k).2.2 : ℝ) =
      ((blowupParamIter ℓ₀ Δ₀ 1 k).1 : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
  rw [blowupParamIter_eq]; dsimp only; rw [one_mul]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2k_inv : ((2 : ℝ) ^ k) * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have hexp : ((2 ^ k : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-(k : ℤ))) = ((2 ^ k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_sub, mul_one, h2k_inv, Nat.cast_sub hpow]; norm_num
  symm
  calc ((ℓ₀ ^ (2 ^ k) : ℕ) : ℝ) ^ (1 - (2 : ℝ) ^ (-(k : ℤ)))
      = ((ℓ₀ : ℝ) ^ ((2 ^ k : ℕ) : ℝ)) ^ (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
        rw [Real.rpow_natCast, Nat.cast_pow]
    _ = (ℓ₀ : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-(k : ℤ)))) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg ℓ₀)]
    _ = ((ℓ₀ ^ (2 ^ k - 1) : ℕ) : ℝ) := by rw [hexp, Real.rpow_natCast, Nat.cast_pow]

private lemma log_lt_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 2 * Real.sqrt x := by
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow, Real.sq_sqrt hx.le]; ring
  linarith [(Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)).trans_lt (sub_one_lt _)]

/-- As the base degree `d → ∞`, the list-size ratio `ℓ_k / √(Δ_k / ln Δ_k)` after `k`
parallel-edge blowup steps converges to `(√2) ^ k`. -/
theorem tendsto_iteratedBlowup_list_ratio (k : ℕ) :
    Filter.Tendsto (fun d : ℕ ↦
      let ℓ₀ := Nat.floor (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)))
      let p := blowupParamIter ℓ₀ d 1 k
      (p.1 : ℝ) / Real.sqrt ((p.2.1 : ℝ) / Real.log (p.2.1 : ℝ)))
      Filter.atTop (nhds ((Real.sqrt 2) ^ k)) := by
  let s : ℕ → ℝ := fun d ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ))
  let ℓ₀ : ℕ → ℕ := fun d ↦ Nat.floor (s d)
  have hs_atTop : Filter.Tendsto s Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
      ⟨max 3 (Nat.ceil ((2 * max B 0 ^ 2) ^ 2)), fun d hd ↦ by
        have hd3 : 3 ≤ d := (le_max_left 3 _).trans hd
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
        have hsq : 2 * max B 0 ^ 2 ≤ Real.sqrt (d : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * max B 0 ^ 2)]
          exact Real.sqrt_le_sqrt
            ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd))
        refine (le_max_left B 0).trans ((Real.le_sqrt (le_max_right B 0)
          (div_nonneg hd_pos.le hlog_pos.le)).mpr ?_)
        rw [le_div_iff₀ hlog_pos]
        nlinarith [log_lt_two_mul_sqrt hd_pos, Real.mul_self_sqrt hd_pos.le, sq_nonneg (max B 0)]⟩
  have hfac1 : Filter.Tendsto (fun d ↦ (ℓ₀ d : ℝ) / s d) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hs_atTop))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hs_atTop.eventually_gt_atTop 0] with d hsd
      rw [← one_div, sub_div' hsd.ne']
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (s d)]) hsd.le
    · filter_upwards [hs_atTop.eventually_gt_atTop 0] with d hsd
      exact (div_le_one hsd).mpr (Nat.floor_le hsd.le)
  have hlog_d : Filter.Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ratio : Filter.Tendsto (fun d ↦ 2 * Real.log (ℓ₀ d : ℝ) / Real.log (d : ℝ))
      Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun d : ℕ ↦ 1 - Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) -
        2 * Real.log 2 / Real.log (d : ℝ)) Filter.atTop (nhds 1) := by
      have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_d
      have h2 : Filter.Tendsto (fun d : ℕ ↦ 2 * Real.log 2 / Real.log (d : ℝ))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp hlog_d).const_mul (2 * Real.log 2)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hs_atTop.eventually_ge_atTop 3, hlog_d.eventually_gt_atTop 1,
        Filter.eventually_ge_atTop 3] with d hsd hlog1 hd3
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog1
      have h2logs : 2 * Real.log (s d) = Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) := by
        rw [show 2 * Real.log (s d) = Real.log (s d ^ 2) by rw [Real.log_pow]; ring,
          Real.sq_sqrt (div_nonneg hd_pos.le hlog_pos.le), Real.log_div hd_pos.ne' hlog_pos.ne']
      have hlt : Real.log (s d / 2) ≤ Real.log (ℓ₀ d : ℝ) :=
        Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one (s d)])
      rw [Real.log_div (by linarith) (by norm_num)] at hlt
      have hnum : Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) - 2 * Real.log 2 ≤
          2 * Real.log (ℓ₀ d : ℝ) := by linarith
      refine (div_le_div_of_nonneg_right hnum hlog_pos.le).trans' ?_
      field_simp [hlog_pos.ne']; rfl
    · filter_upwards [hs_atTop.eventually_ge_atTop 3, hlog_d.eventually_gt_atTop 1,
        Filter.eventually_ge_atTop 3] with d hsd hlog1 hd3
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog1
      have h2logs : 2 * Real.log (s d) = Real.log (d : ℝ) - Real.log (Real.log (d : ℝ)) := by
        rw [show 2 * Real.log (s d) = Real.log (s d ^ 2) by rw [Real.log_pow]; ring,
          Real.sq_sqrt (div_nonneg hd_pos.le hlog_pos.le), Real.log_div hd_pos.ne' hlog_pos.ne']
      have hle : Real.log (ℓ₀ d : ℝ) ≤ Real.log (s d) :=
        Real.log_le_log (by linarith [Nat.lt_floor_add_one (s d)]) (Nat.floor_le (by linarith))
      exact (div_le_one hlog_pos).mpr (by linarith [Real.log_pos hlog1])
  have hsq : Filter.Tendsto (fun d : ℕ ↦
      let p := blowupParamIter (ℓ₀ d) d 1 k
      (p.1 : ℝ) ^ 2 / ((p.2.1 : ℝ) / Real.log (p.2.1 : ℝ)))
      Filter.atTop (nhds ((2 : ℝ) ^ k)) := by
    have hprod : Filter.Tendsto (fun d ↦ ((ℓ₀ d : ℝ) ^ 2 / s d ^ 2) *
        (1 + ((2 : ℝ) ^ k - 1) * (2 * Real.log (ℓ₀ d : ℝ) / Real.log (d : ℝ))))
        Filter.atTop (nhds ((2 : ℝ) ^ k)) := by
      have hf1 : Filter.Tendsto (fun d ↦ (ℓ₀ d : ℝ) ^ 2 / s d ^ 2) Filter.atTop (nhds 1) := by
        simpa [div_pow] using hfac1.pow 2
      have hf2 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_ratio.const_mul ((2 : ℝ) ^ k - 1))
      simpa using hf1.mul hf2
    refine hprod.congr' ?_
    filter_upwards [hs_atTop.eventually_ge_atTop 3, hlog_d.eventually_gt_atTop 1,
      Filter.eventually_ge_atTop 3] with d hsd hlog1 hd3
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog1
    have hℓ₀_ge2 : 2 ≤ ℓ₀ d := by
      by_contra hlt; have : (ℓ₀ d : ℝ) ≤ 1 := by exact_mod_cast (by omega : ℓ₀ d ≤ 1)
      linarith [Nat.lt_floor_add_one (s d)]
    have hp_pos : (0 : ℝ) < (blowupParamIter (ℓ₀ d) d 1 k).2.1 := by
      rw [blowupParamIter_eq]
      exact_mod_cast Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have hlogΔ : Real.log ((blowupParamIter (ℓ₀ d) d 1 k).2.1 : ℝ) / Real.log (d : ℝ) =
        1 + ((2 : ℝ) ^ k - 1) * (2 * Real.log (ℓ₀ d : ℝ) / Real.log (d : ℝ)) := by
      rw [blowupParamIter_eq]; dsimp only
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hd_pos.ne' (by positivity), Real.log_pow,
        add_div, div_self hlog_pos.ne']
      push_cast; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    have hrel := blowupParamIter_ratio_eq (ℓ₀ d) d 1 k
    dsimp only [s]
    rw [← hlogΔ, Real.sq_sqrt (div_nonneg hd_pos.le hlog_pos.le)]
    field_simp [hd_pos.ne', hlog_pos.ne', hp_pos.ne']
    linear_combination Real.log ((blowupParamIter (ℓ₀ d) d 1 k).2.1 : ℝ) * hrel
  have heq : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
    rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg (by norm_num) k) (pow_nonneg (Real.sqrt_nonneg 2) k),
      ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
  refine ((heq ▸ Real.continuous_sqrt.continuousAt.tendsto).comp hsq).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with d _
  dsimp only [Function.comp_def, ℓ₀, s]
  simp only [blowupParamIter_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- For every real constant `α ≥ 1` and minimum degree threshold `Δ_min : ℕ`, there exist a
finite nonempty loopless multigraph `G` with no cycles of length `3` or `4` and maximum degree at
least `Δ_min`, an orientation `o`, an edge labeling `τ`, and an integer list size `ℓ` satisfying
`α √(G.maxDegree / ln G.maxDegree) ≤ ℓ` and `o.conflictDegree τ = ℓ ^ badfactF α` such that
`(G, o, τ)` admits no proper conflict coloring from `[ℓ]`. -/
theorem exists_uncolorable_multigraph_badfact {α : ℝ} (hα : 1 ≤ α) (Δ_min : ℕ) :
    ∃ (V E : Type) (G : Graph V E) (_ : Finite V(G)) (_ : Finite E(G)) (_ : G.Loopless)
      (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (ℓ : ℕ),
      Nonempty V(G) ∧ Δ_min ≤ G.maxDegree ∧ 2 ≤ G.maxDegree ∧ G.NoCycleOfLengthThreeOrFour ∧
      α * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤ (ℓ : ℝ) ∧
      (o.conflictDegree τ : ℝ) = (ℓ : ℝ) ^ badfactF α ∧
      ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ (fun _ ↦ Finset.range ℓ) σ := by
  classical
  let k : ℕ := Int.toNat ⌊Real.logb (Real.sqrt 2) α⌋ + 1
  have hfl_nonneg : 0 ≤ ⌊Real.logb (Real.sqrt 2) α⌋ :=
    Int.floor_nonneg.mpr (logb_sqrt_two_nonneg hα)
  have hk_cast : (k : ℤ) = ⌊Real.logb (Real.sqrt 2) α⌋ + 1 := by omega
  have hbad_eq : badfactF α = 1 - (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [badfactF_def, show -⌊Real.logb (Real.sqrt 2) α⌋ - 1 = -(k : ℤ) by omega]
  have hα_lt : α < (Real.sqrt 2) ^ k := by
    have hkr : (k : ℝ) = (⌊Real.logb (Real.sqrt 2) α⌋ : ℝ) + 1 := by exact_mod_cast hk_cast
    have hlog_lt : Real.logb (Real.sqrt 2) α < Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ k) := by
      linarith [Int.lt_floor_add_one (Real.logb (Real.sqrt 2) α), logb_sqrt_two_pow k]
    exact (Real.logb_lt_logb_iff one_lt_sqrt_two (by positivity) (by positivity)).mp hlog_lt
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_iteratedBlowup_list_ratio k).eventually (Ici_mem_nhds hα_lt))
  let d : ℕ := max (max Δ_min 9) d₀
  have hd_min : Δ_min ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have hd9 : 9 ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  have hratio_ge := hd₀ d (le_max_right _ _)
  let ℓ₀ : ℕ := Nat.floor (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)))
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hℓ₀_pos : 1 ≤ ℓ₀ := Nat.le_floor <| by
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by positivity) (Real.log_pos hd1).le),
      Nat.cast_one, one_pow, one_le_div (Real.log_pos hd1)]
    have hsqrtd : (3 : ℝ) ≤ Real.sqrt (d : ℝ) :=
      (Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)).mpr (by norm_num; exact_mod_cast hd9)
    nlinarith [log_lt_two_mul_sqrt (show (0 : ℝ) < d by positivity),
      Real.mul_self_sqrt (Nat.cast_nonneg d)]
  let M : ℕ := ℓ₀ ^ (2 ^ k - 1)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ hℓ₀_pos
  obtain ⟨V, hfinV_type, hneV_type, H, hdecH, hreg, hcyc₀⟩ :=
    SimpleGraph.exists_isRegularOfDegree_noCycleOfLengthThreeOrFour.{0} d
  let _ := hfinV_type; let _ := hneV_type; let _ := hdecH
  obtain ⟨v₀⟩ := hneV_type
  let G₀ := Graph.ofSimpleGraph H
  have : G₀.Simple :=
    { not_isLoopAt := fun _ x hx ↦ H.loopless.irrefl x (by simpa [hx.1] using hx.2)
      eq_of_isLink := fun _ _ _ _ he hf ↦ he.1.trans hf.1.symm }
  let o₀ : G₀.Orientation := Orientation.ofEdgeEnds G₀
  obtain ⟨τ₀, _, hno₀⟩ :=
    Orientation.exists_not_isConflictListColoring_of_isRegularOfDegree
      hreg (by omega : 2 ≤ d) o₀ hℓ₀_pos (Nat.floor_le (Real.sqrt_nonneg _))
  have hmaxG₀ : G₀.maxDegree = d := by
    rw [maxDegree_ofSimpleGraph]
    refine le_antisymm (H.maxDegree_le_of_forall_degree_le d fun v ↦
      le_of_eq (by convert hreg.degree_eq v)) ?_
    have hv₀ : H.degree v₀ = d := by convert hreg.degree_eq v₀
    exact hv₀ ▸ H.degree_le_maxDegree v₀
  have hcdG₀ : o₀.conflictDegree τ₀ = 1 := by
    refine le_antisymm (o₀.conflictDegree_le_one_of_simple τ₀) ?_
    have hdeg_pos : 0 < H.degree v₀ := by
      have hv₀ : H.degree v₀ = d := by convert hreg.degree_eq v₀
      omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (H.card_neighborFinset_eq_degree v₀ ▸ hdeg_pos)
    obtain ⟨b₀, hb₀⟩ := (ofSimpleGraph_adj_iff v₀ w₀).mpr ((H.mem_neighborFinset v₀ w₀).mp hw₀)
    let e₀ : E(G₀) := ⟨b₀, hb₀.edge_mem⟩
    refine le_trans ?_ (o₀.pairConflictDegree_le_conflictDegree τ₀ (τ₀ e₀).1
      (o₀.tail e₀) (o₀.head e₀))
    rw [Orientation.pairConflictDegree_def]
    exact (Set.ncard_singleton e₀).symm ▸ Set.ncard_le_ncard
      (Set.singleton_subset_iff.mpr (.inl ⟨rfl, rfl, rfl⟩)) (Set.toFinite _)
  let G := blowupGraph G₀ M
  let o := blowupOrientation o₀ M
  let τ := blowupLabeling τ₀ M
  let ℓ := ℓ₀ * M
  have hℓ_eq : ℓ = ℓ₀ ^ (2 ^ k) := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only [ℓ, M]; rw [← pow_succ', show (2 ^ k - 1) + 1 = 2 ^ k by omega]
  have hmaxG : G.maxDegree = d * ℓ₀ ^ (2 * (2 ^ k - 1)) := by
    rw [blowupGraph_maxDegree, hmaxG₀]; dsimp only [M]; rw [← pow_mul, mul_comm (2 ^ k - 1) 2]
  have hΔG_ge9 : 9 ≤ G.maxDegree := by
    rw [hmaxG]; exact hd9.trans (Nat.le_mul_of_pos_right d (Nat.one_le_pow _ _ hℓ₀_pos))
  refine ⟨V, E(G₀) × Fin M × Fin M, G, blowupGraph_finite_vertexSet G₀ M,
    blowupGraph_finite_edgeSet G₀ M, blowupGraph_loopless G₀ M, o, τ, ℓ,
    ⟨⟨v₀, Set.mem_univ _⟩⟩, hd_min.trans (by
      rw [hmaxG]; exact Nat.le_mul_of_pos_right d (Nat.one_le_pow _ _ hℓ₀_pos)),
    by omega, blowupGraph_noCycleOfLengthThreeOrFour hM1 hcyc₀, ?_, ?_,
    blowupLabeling_not_isConflictListColoring hM1 hno₀⟩
  · have hpos_sqrt : 0 < Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by omega : 0 < G.maxDegree))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < G.maxDegree))))
    rw [← le_div_iff₀ hpos_sqrt, hmaxG, hℓ_eq]
    simpa [blowupParamIter_eq, ℓ₀] using hratio_ge
  · rw [show o.conflictDegree τ = ℓ₀ ^ (2 ^ k - 1) by
      rw [blowupOrientation_conflictDegree o₀ τ₀ hM1, hcdG₀, one_mul], hℓ_eq, hbad_eq]
    simpa [blowupParamIter_eq] using blowupParamIter_conflictDegree_rpow ℓ₀ d k

/-- At the critical list-size threshold `α = 2√2`, there exist arbitrarily high-degree finite
nonempty loopless multigraphs with no cycles of length `3` or `4`, list size
`ℓ ≥ 2√2 √(G.maxDegree / ln G.maxDegree)`, and conflict degree `D(τ) = ℓ ^ (15 / 16)` admitting no
proper conflict coloring from `[ℓ]`. -/
theorem exists_uncolorable_multigraph_two_sqrt_two (Δ_min : ℕ) :
    ∃ (V E : Type) (G : Graph V E) (_ : Finite V(G)) (_ : Finite E(G)) (_ : G.Loopless)
      (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (ℓ : ℕ),
      Nonempty V(G) ∧ Δ_min ≤ G.maxDegree ∧ 2 ≤ G.maxDegree ∧ G.NoCycleOfLengthThreeOrFour ∧
      (2 * Real.sqrt 2) * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤ (ℓ : ℝ) ∧
      (o.conflictDegree τ : ℝ) = (ℓ : ℝ) ^ (15 / 16 : ℝ) ∧
      ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ (fun _ ↦ Finset.range ℓ) σ := by
  have h15 : badfactF (2 * Real.sqrt 2) = 15 / 16 :=
    badfactF_eq_fifteen_sixteenths ⟨le_rfl, lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)⟩
  obtain ⟨V, E, G, hfinV, hfinE, hloop, o, τ, ℓ, hne, hΔmin, hΔ2, hcyc, hℓ, hcd, hno⟩ :=
    exists_uncolorable_multigraph_badfact (α := 2 * Real.sqrt 2)
      (by nlinarith [one_lt_sqrt_two]) Δ_min
  exact ⟨V, E, G, hfinV, hfinE, hloop, o, τ, ℓ, hne, hΔmin, hΔ2, hcyc, hℓ, h15 ▸ hcd, hno⟩

/-- On the right-sided critical regime `α = 2√2 + ε` with `0 ≤ ε < 4 - 2√2` (including all
small `ε > 0` as in `Theorem 1.5`), there exist arbitrarily high-degree finite nonempty loopless
multigraphs with no cycles of length `3` or `4`, list size
`ℓ ≥ (2√2 + ε) √(G.maxDegree / ln G.maxDegree)`, and conflict degree `D(τ) = ℓ ^ (15 / 16)`
admitting no proper conflict coloring from `[ℓ]`. -/
theorem exists_uncolorable_multigraph_two_sqrt_two_add_eps {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε4 : 2 * Real.sqrt 2 + ε < 4) (Δ_min : ℕ) :
    ∃ (V E : Type) (G : Graph V E) (_ : Finite V(G)) (_ : Finite E(G)) (_ : G.Loopless)
      (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (ℓ : ℕ),
      Nonempty V(G) ∧ Δ_min ≤ G.maxDegree ∧ 2 ≤ G.maxDegree ∧ G.NoCycleOfLengthThreeOrFour ∧
      (2 * Real.sqrt 2 + ε) * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤
        (ℓ : ℝ) ∧
      (o.conflictDegree τ : ℝ) = (ℓ : ℝ) ^ (15 / 16 : ℝ) ∧
      ¬ ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ (fun _ ↦ Finset.range ℓ) σ := by
  have h15 : badfactF (2 * Real.sqrt 2 + ε) = 15 / 16 :=
    badfactF_eq_fifteen_sixteenths ⟨by linarith, hε4⟩
  obtain ⟨V, E, G, hfinV, hfinE, hloop, o, τ, ℓ, hne, hΔmin, hΔ2, hcyc, hℓ, hcd, hno⟩ :=
    exists_uncolorable_multigraph_badfact (α := 2 * Real.sqrt 2 + ε)
      (by nlinarith [one_lt_sqrt_two]) Δ_min
  exact ⟨V, E, G, hfinV, hfinE, hloop, o, τ, ℓ, hne, hΔmin, hΔ2, hcyc, hℓ, h15 ▸ hcd, hno⟩

end Blowup

end Papers.arxiv_2107_04253
