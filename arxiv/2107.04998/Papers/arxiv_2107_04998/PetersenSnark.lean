module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moharram N. Iradmusa, "Counterexamples to a
   conjecture on matching Kneser graphs", arXiv:2107.04998, https://arxiv.org/abs/2107.04998.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2107_04998.SnarkCounterexample

import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# The Petersen Graph as a Snark and Concrete Disproof of the Conjecture

This module proves unconditionally under standard Lean axioms that the canonical `3`-regular
Petersen graph `SimpleGraph.petersenGraph` is a snark (`IsSnark petersenGraph`), establishes its
classical identification `petersenGraph ≃g kneserGraph (Fin 5) 2`, and uses the universe-lifted
Petersen graph to disprove `AlishahiHajiabolhassanConjecture.{u}` unconditionally across every
universe level `u`.

## Main declarations

- `Papers.arxiv_2107_04998.petersenGraph_connected`: connectedness of `SimpleGraph.petersenGraph`.
- `Papers.arxiv_2107_04998.petersenGraph_bridgeless`: bridgelessness of
  `SimpleGraph.petersenGraph`.
- `Papers.arxiv_2107_04998.petersenGraph_not_colorable_lineGraph_three`: non-`3`-edge-colorability
  of `SimpleGraph.petersenGraph`, proved by spoke-parity counting on the outer `5`-cycle and inner
  pentagram.
- `Papers.arxiv_2107_04998.petersenGraph_chromaticNumber_lineGraph`:
  `petersenGraph.lineGraph.chromaticNumber = 4` (via Vizing's theorem).
- `Papers.arxiv_2107_04998.isSnark_petersenGraph`: `IsSnark petersenGraph`.
- `Papers.arxiv_2107_04998.petersenGraphIsoKneser`: `petersenGraph ≃g kneserGraph (Fin 5) 2`.
- `Papers.arxiv_2107_04998.not_alishahiHajiabolhassanConjecture`:
  `¬ AlishahiHajiabolhassanConjecture.{u}` for every universe `u`.

## Source correspondence

- `main.tex` lines 38–43 (`arXiv:2107.04998`, concrete existence of
  a snark counterexample refuting the Alishahi–Hajiabolhassan conjecture).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04998

open SimpleGraph

section PetersenConnectedAndBridgeless

/-- The Petersen graph `SimpleGraph.petersenGraph` is connected. -/
theorem petersenGraph_connected : petersenGraph.Connected := by
  have hreach_outer : ∀ i : Fin 5, petersenGraph.Reachable (i, false) (0, false) := by
    intro i
    fin_cases i
    · exact Reachable.refl _
    · exact (by decide : petersenGraph.Adj (1, false) (0, false)).reachable
    · exact (by decide : petersenGraph.Adj (2, false) (1, false)).reachable.trans
        (by decide : petersenGraph.Adj (1, false) (0, false)).reachable
    · exact (by decide : petersenGraph.Adj (3, false) (4, false)).reachable.trans
        (by decide : petersenGraph.Adj (4, false) (0, false)).reachable
    · exact (by decide : petersenGraph.Adj (4, false) (0, false)).reachable
  have hreach_zero : ∀ x : Fin 5 × Bool, petersenGraph.Reachable x (0, false) := by
    rintro ⟨i, b⟩
    cases b with
    | false => exact hreach_outer i
    | true =>
      have hspoke : petersenGraph.Adj (i, true) (i, false) := by simp
      exact hspoke.reachable.trans (hreach_outer i)
  refine ⟨fun x y ↦ (hreach_zero x).trans (hreach_zero y).symm⟩

private lemma petersenGraph_deleteEdges_reachable_outer_succ (i : Fin 5) :
    (petersenGraph.deleteEdges {s((i, false), (i + 1, false))}).Reachable
      (i, false) (i + 1, false) := by
  let e : Sym2 (Fin 5 × Bool) := s((i, false), (i + 1, false))
  have h1 : (petersenGraph.deleteEdges {e}).Adj (i, false) (i + 4, false) := by
    fin_cases i <;> decide
  have h2 : (petersenGraph.deleteEdges {e}).Adj (i + 4, false) (i + 3, false) := by
    fin_cases i <;> decide
  have h3 : (petersenGraph.deleteEdges {e}).Adj (i + 3, false) (i + 2, false) := by
    fin_cases i <;> decide
  have h4 : (petersenGraph.deleteEdges {e}).Adj (i + 2, false) (i + 1, false) := by
    fin_cases i <;> decide
  exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))

private lemma petersenGraph_deleteEdges_reachable_inner_succ (i : Fin 5) :
    (petersenGraph.deleteEdges {s((i, true), (i + 2, true))}).Reachable
      (i, true) (i + 2, true) := by
  let e : Sym2 (Fin 5 × Bool) := s((i, true), (i + 2, true))
  have h1 : (petersenGraph.deleteEdges {e}).Adj (i, true) (i + 3, true) := by
    fin_cases i <;> decide
  have h2 : (petersenGraph.deleteEdges {e}).Adj (i + 3, true) (i + 1, true) := by
    fin_cases i <;> decide
  have h3 : (petersenGraph.deleteEdges {e}).Adj (i + 1, true) (i + 4, true) := by
    fin_cases i <;> decide
  have h4 : (petersenGraph.deleteEdges {e}).Adj (i + 4, true) (i + 2, true) := by
    fin_cases i <;> decide
  exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))

private lemma petersenGraph_deleteEdges_reachable_spoke (i : Fin 5) :
    (petersenGraph.deleteEdges {s((i, false), (i, true))}).Reachable (i, false) (i, true) := by
  let e : Sym2 (Fin 5 × Bool) := s((i, false), (i, true))
  have h1 : (petersenGraph.deleteEdges {e}).Adj (i, false) (i + 1, false) := by
    fin_cases i <;> decide
  have h2 : (petersenGraph.deleteEdges {e}).Adj (i + 1, false) (i + 1, true) := by
    fin_cases i <;> decide
  have h3 : (petersenGraph.deleteEdges {e}).Adj (i + 1, true) (i + 3, true) := by
    fin_cases i <;> decide
  have h4 : (petersenGraph.deleteEdges {e}).Adj (i + 3, true) (i, true) := by
    fin_cases i <;> decide
  exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))

/-- Every unordered vertex pair `e` of `SimpleGraph.petersenGraph` (and in particular every edge
`e ∈ petersenGraph.edgeSet`) satisfies `¬ petersenGraph.IsBridge e`, as deleting `{e}` leaves
`petersenGraph` connected. -/
theorem petersenGraph_bridgeless (e : Sym2 (Fin 5 × Bool)) : ¬ petersenGraph.IsBridge e := by
  induction e using Sym2.ind with | _ x y =>
  rw [isBridge_iff, not_not]
  by_cases hadj : petersenGraph.Adj x y
  · rcases x with ⟨i, b₁⟩
    rcases y with ⟨j, b₂⟩
    cases b₁ <;> cases b₂
    · rw [petersenGraph_adj] at hadj
      rcases hadj with rfl | rfl
      · exact petersenGraph_deleteEdges_reachable_outer_succ i
      · rw [Sym2.eq_swap]
        exact (petersenGraph_deleteEdges_reachable_outer_succ j).symm
    · have hij : i = j := hadj
      subst hij
      exact petersenGraph_deleteEdges_reachable_spoke i
    · have hij : i = j := hadj
      subst hij
      rw [Sym2.eq_swap]
      exact (petersenGraph_deleteEdges_reachable_spoke i).symm
    · rw [petersenGraph_adj] at hadj
      rcases hadj with rfl | rfl
      · exact petersenGraph_deleteEdges_reachable_inner_succ i
      · rw [Sym2.eq_swap]
        exact (petersenGraph_deleteEdges_reachable_inner_succ j).symm
  · have hdel : petersenGraph.deleteEdges {s(x, y)} = petersenGraph := by
      ext u v
      simp only [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨And.left, fun h ↦ ⟨h, fun heq ↦ hadj ?_⟩⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    rw [hdel]
    exact petersenGraph_connected x y

end PetersenConnectedAndBridgeless

section PetersenChromaticIndex

private lemma petersen_existsUnique_color_neighbor {c : petersenGraph.EdgeLabeling (Fin 3)}
    (hc : petersenGraph.IsProperEdgeColoring c) (x : Fin 5 × Bool) (k : Fin 3) :
    ∃! y : Fin 5 × Bool, ∃ h : petersenGraph.Adj x y, c ⟨s(x, y), h⟩ = k := by
  let f : petersenGraph.neighborFinset x → Fin 3 := fun w ↦
    c ⟨s(x, w.1), (petersenGraph.mem_neighborFinset x w.1).mp w.2⟩
  have hfinj : Function.Injective f := by
    intro w₁ w₂ hw
    exact Subtype.ext ((isProperEdgeColoring_iff_forall_adj.mp hc) x w₁.1 w₂.1
      ((petersenGraph.mem_neighborFinset x w₁.1).mp w₁.2)
      ((petersenGraph.mem_neighborFinset x w₂.1).mp w₂.2) hw)
  have hcard : Fintype.card (petersenGraph.neighborFinset x) = Fintype.card (Fin 3) := by
    rw [Fintype.card_coe, petersenGraph.card_neighborFinset_eq_degree,
      isRegularOfDegree_petersenGraph x, Fintype.card_fin]
  have hsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, hcard⟩ |>.2
  obtain ⟨w, hw⟩ := hsurj k
  refine ⟨w.1, ⟨(petersenGraph.mem_neighborFinset x w.1).mp w.2, hw⟩, ?_⟩
  rintro y ⟨hy, hcy⟩
  exact (isProperEdgeColoring_iff_forall_adj.mp hc) x y w.1 hy
    ((petersenGraph.mem_neighborFinset x w.1).mp w.2) (hcy.trans hw.symm)

private lemma edgeLabeling_swap {V α : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling α)
    {u v : V} (h : G.Adj u v) : c ⟨s(v, u), h.symm⟩ = c ⟨s(u, v), h⟩ := by
  congr 1
  exact Subtype.ext Sym2.eq_swap

private lemma petersen_outer_color_partner {c : petersenGraph.EdgeLabeling (Fin 3)}
    (hc : petersenGraph.IsProperEdgeColoring c) (k : Fin 3) {i : Fin 5}
    (hi : c ⟨s((i, false), (i, true)), petersenGraph_adj (i, false) (i, true) |>.mpr rfl⟩ ≠ k) :
    ∃ j : Fin 5,
      c ⟨s((j, false), (j, true)), petersenGraph_adj (j, false) (j, true) |>.mpr rfl⟩ ≠ k ∧
      j ≠ i ∧ ∃ h : petersenGraph.Adj (i, false) (j, false),
        c ⟨s((i, false), (j, false)), h⟩ = k := by
  obtain ⟨y, ⟨hy, hcy⟩, -⟩ := petersen_existsUnique_color_neighbor hc (i, false) k
  rcases y with ⟨j, b⟩
  cases b with
  | true =>
    have hij : i = j := hy
    subst hij
    exact absurd hcy hi
  | false =>
    have hne : j ≠ i := fun heq ↦ by subst heq; exact petersenGraph.loopless.irrefl _ hy
    refine ⟨j, ?_, hne, hy, hcy⟩
    intro hspj
    have hcy_swap : c ⟨s((j, false), (i, false)), hy.symm⟩ = k :=
      (edgeLabeling_swap c hy).trans hcy
    have heq_nb := (isProperEdgeColoring_iff_forall_adj.mp hc) (j, false) (j, true) (i, false)
      (petersenGraph_adj (j, false) (j, true) |>.mpr rfl) hy.symm (hspj.trans hcy_swap.symm)
    cases heq_nb

private lemma petersen_inner_color_partner {c : petersenGraph.EdgeLabeling (Fin 3)}
    (hc : petersenGraph.IsProperEdgeColoring c) (k : Fin 3) {i : Fin 5}
    (hi : c ⟨s((i, false), (i, true)), petersenGraph_adj (i, false) (i, true) |>.mpr rfl⟩ ≠ k) :
    ∃ j : Fin 5,
      c ⟨s((j, false), (j, true)), petersenGraph_adj (j, false) (j, true) |>.mpr rfl⟩ ≠ k ∧
      j ≠ i ∧ ∃ h : petersenGraph.Adj (i, true) (j, true),
        c ⟨s((i, true), (j, true)), h⟩ = k := by
  have hadj_sp : ∀ m : Fin 5, petersenGraph.Adj (m, false) (m, true) :=
    fun m ↦ petersenGraph_adj (m, false) (m, true) |>.mpr rfl
  obtain ⟨y, ⟨hy, hcy⟩, -⟩ := petersen_existsUnique_color_neighbor hc (i, true) k
  rcases y with ⟨j, b⟩
  cases b with
  | false =>
    have hij : i = j := hy
    subst hij
    have hsp' : c ⟨s((i, false), (i, true)), hadj_sp i⟩ = k :=
      (edgeLabeling_swap c (hadj_sp i)).symm.trans hcy
    exact absurd hsp' hi
  | true =>
    have hne : j ≠ i := fun heq ↦ by subst heq; exact petersenGraph.loopless.irrefl _ hy
    refine ⟨j, ?_, hne, hy, hcy⟩
    intro hspj
    have hspj' : c ⟨s((j, true), (j, false)), (hadj_sp j).symm⟩ = k :=
      (edgeLabeling_swap c (hadj_sp j)).trans hspj
    have hcy_swap : c ⟨s((j, true), (i, true)), hy.symm⟩ = k :=
      (edgeLabeling_swap c hy).trans hcy
    have heq_nb := (isProperEdgeColoring_iff_forall_adj.mp hc) (j, true) (j, false) (i, true)
      (hadj_sp j).symm hy.symm (hspj'.trans hcy_swap.symm)
    cases heq_nb

private lemma petersen_spoke_fiber_odd {c : petersenGraph.EdgeLabeling (Fin 3)}
    (hc : petersenGraph.IsProperEdgeColoring c) (k : Fin 3) :
    Odd (Finset.univ.filter fun i : Fin 5 ↦
      c ⟨s((i, false), (i, true)),
        petersenGraph_adj (i, false) (i, true) |>.mpr rfl⟩ = k).card := by
  let S : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦
    c ⟨s((i, false), (i, true)), petersenGraph_adj (i, false) (i, true) |>.mpr rfl⟩ = k
  let R : Finset (Fin 5) := Sᶜ
  have hmemR : ∀ i : Fin 5, i ∈ R ↔
      c ⟨s((i, false), (i, true)), petersenGraph_adj (i, false) (i, true) |>.mpr rfl⟩ ≠ k := by
    intro i
    simp [R, S]
  have hpair : ∀ i : R, ∃ j : R, j.1 ≠ i.1 ∧
      ∃ h : petersenGraph.Adj (i.1, false) (j.1, false),
        c ⟨s((i.1, false), (j.1, false)), h⟩ = k := by
    intro i
    obtain ⟨j, hj, hne, hy, hcy⟩ := petersen_outer_color_partner hc k ((hmemR i.1).mp i.2)
    exact ⟨⟨j, (hmemR j).mpr hj⟩, hne, hy, hcy⟩
  let μ : R → R := fun i ↦ (hpair i).choose
  have hμ_spec : ∀ i : R, (μ i).1 ≠ i.1 ∧
      ∃ h : petersenGraph.Adj (i.1, false) ((μ i).1, false),
        c ⟨s((i.1, false), ((μ i).1, false)), h⟩ = k :=
    fun i ↦ (hpair i).choose_spec
  have hμ_invol : Function.Involutive μ := by
    intro i
    obtain ⟨_, h1, hc1⟩ := hμ_spec i
    obtain ⟨_, h2, hc2⟩ := hμ_spec (μ i)
    have hc1_swap : c ⟨s(((μ i).1, false), (i.1, false)), h1.symm⟩ = k :=
      (edgeLabeling_swap c h1).trans hc1
    have heq_nb := (isProperEdgeColoring_iff_forall_adj.mp hc) ((μ i).1, false)
      ((μ (μ i)).1, false) (i.1, false) h2 h1.symm (hc2.trans hc1_swap.symm)
    exact Subtype.ext (congrArg Prod.fst heq_nb)
  have hμ_ne : ∀ i : R, (⊤ : SimpleGraph R).Adj i (μ i) :=
    fun i heq ↦ (hμ_spec i).1 (congrArg Subtype.val heq.symm)
  have hevenR : Even (Fintype.card R) :=
    even_card_of_isOneFactor (G := (⊤ : SimpleGraph R)) ⟨hμ_invol, hμ_ne⟩
  have hR_eq : Fintype.card R + S.card = 5 := by
    rw [Fintype.card_coe]
    simp [R]
  obtain ⟨m, hm⟩ := hevenR
  refine ⟨2 - m, ?_⟩
  change S.card = _
  omega

/-- The Petersen graph `SimpleGraph.petersenGraph` has no proper `3`-edge-coloring
(`¬ petersenGraph.lineGraph.Colorable 3`). -/
theorem petersenGraph_not_colorable_lineGraph_three :
    ¬ petersenGraph.lineGraph.Colorable 3 := by
  intro hcol
  obtain ⟨c, hc⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let spokeCol : Fin 5 → Fin 3 := fun i ↦
    c ⟨s((i, false), (i, true)), petersenGraph_adj (i, false) (i, true) |>.mpr rfl⟩
  let S : Fin 3 → Finset (Fin 5) := fun k ↦ Finset.univ.filter fun i ↦ spokeCol i = k
  have hsum_S : ∑ k : Fin 3, (S k).card = 5 := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 5)))
      (t := (Finset.univ : Finset (Fin 3))) spokeCol
    simpa [S] using h
  have hodd_S : ∀ k : Fin 3, Odd (S k).card := fun k ↦ petersen_spoke_fiber_odd hc k
  have hex3 : ∃ k : Fin 3, (S k).card = 3 := by
    obtain ⟨m0, hm0⟩ := hodd_S 0
    obtain ⟨m1, hm1⟩ := hodd_S 1
    obtain ⟨m2, hm2⟩ := hodd_S 2
    have hsum3 : (S 0).card + (S 1).card + (S 2).card = 5 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum_S
    have hcases : (S 0).card = 3 ∨ (S 1).card = 3 ∨ (S 2).card = 3 := by omega
    rcases hcases with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨k, hk⟩ := hex3
  let R : Finset (Fin 5) := (S k)ᶜ
  have hR_card : R.card = 2 := by
    have h := Finset.card_compl_add_card (S k)
    simp only [Fintype.card_fin] at h
    change R.card + (S k).card = 5 at h
    omega
  obtain ⟨a, b, hab, hRab⟩ := Finset.card_eq_two.mp hR_card
  have ha_ne : spokeCol a ≠ k := by
    have haR : a ∈ R := by rw [hRab]; simp
    simpa [R, S] using haR
  have ha_outer : petersenGraph.Adj (a, false) (b, false) := by
    obtain ⟨j, hj, hne, hy, -⟩ := petersen_outer_color_partner hc k ha_ne
    have hjR : j ∈ R := by simpa [R, S, spokeCol] using hj
    rw [hRab, Finset.mem_insert, Finset.mem_singleton] at hjR
    rcases hjR with rfl | rfl
    · exact absurd rfl hne
    · exact hy
  have ha_inner : petersenGraph.Adj (a, true) (b, true) := by
    obtain ⟨j, hj, hne, hy, -⟩ := petersen_inner_color_partner hc k ha_ne
    have hjR : j ∈ R := by simpa [R, S, spokeCol] using hj
    rw [hRab, Finset.mem_insert, Finset.mem_singleton] at hjR
    rcases hjR with rfl | rfl
    · exact absurd rfl hne
    · exact hy
  rw [petersenGraph_adj] at ha_outer ha_inner
  fin_cases a <;> fin_cases b <;> revert ha_outer ha_inner <;> decide

/-- The chromatic index of the Petersen graph is `4`. -/
theorem petersenGraph_chromaticNumber_lineGraph :
    petersenGraph.lineGraph.chromaticNumber = 4 := by
  have hle : petersenGraph.lineGraph.chromaticNumber ≤ 4 := by
    have hv := chromaticNumber_lineGraph_le_add_one_of_forall_degree_le petersenGraph (M := 3)
      fun v ↦ (isRegularOfDegree_petersenGraph v).le
    exact hv.trans_eq (by norm_cast)
  refine le_antisymm hle ?_
  by_contra! hlt
  have hle3 : petersenGraph.lineGraph.chromaticNumber ≤ (3 : ℕ) := by
    change petersenGraph.lineGraph.chromaticNumber < (4 : ℕ) at hlt
    exact Order.le_of_lt_add_one hlt
  exact petersenGraph_not_colorable_lineGraph_three (chromaticNumber_le_iff_colorable.mp hle3)

/-- The Petersen graph `SimpleGraph.petersenGraph` is a snark. -/
theorem isSnark_petersenGraph : IsSnark petersenGraph :=
  isSnark_iff_isRegularOfDegree.mpr
    ⟨petersenGraph_connected, fun e _ ↦ petersenGraph_bridgeless e, isRegularOfDegree_petersenGraph,
      petersenGraph_chromaticNumber_lineGraph⟩

end PetersenChromaticIndex

section PetersenKneserAndDisproof

universe u

private def petersenToKneserFun : Fin 5 × Bool → { s : Finset (Fin 5) // s.card = 2 }
  | (i, false) => ⟨{i, i + 2}, Finset.card_pair (by fin_cases i <;> decide)⟩
  | (i, true) => ⟨{i + 3, i + 4}, Finset.card_pair (by fin_cases i <;> decide)⟩

private lemma petersenToKneserFun_injective : Function.Injective petersenToKneserFun := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hval : (petersenToKneserFun (i₁, b₁)).1 = (petersenToKneserFun (i₂, b₂)).1 :=
    congrArg Subtype.val h
  cases b₁ <;> cases b₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    revert hval <;> decide

private lemma petersenToKneserFun_disjoint_iff (x y : Fin 5 × Bool) :
    Disjoint (petersenToKneserFun x).1 (petersenToKneserFun y).1 ↔ petersenGraph.Adj x y := by
  rcases x with ⟨i, b₁⟩
  rcases y with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

/-- Explicit graph isomorphism `SimpleGraph.petersenGraph ≃g SimpleGraph.kneserGraph (Fin 5) 2`. -/
noncomputable def petersenGraphIsoKneser : petersenGraph ≃g kneserGraph (Fin 5) 2 :=
  let hbij : Function.Bijective petersenToKneserFun :=
    (Fintype.bijective_iff_injective_and_card petersenToKneserFun).mpr
      ⟨petersenToKneserFun_injective, by rw [card_finset_card_eq]; decide⟩
  { toEquiv := Equiv.ofBijective petersenToKneserFun hbij
    map_rel_iff' := fun {x y} ↦ by
      change (kneserGraph (Fin 5) 2).Adj (petersenToKneserFun x) (petersenToKneserFun y) ↔
        petersenGraph.Adj x y
      rw [kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 2), petersenToKneserFun_disjoint_iff] }

@[simp, grind =]
theorem petersenGraphIsoKneser_apply_false (i : Fin 5) :
    (petersenGraphIsoKneser (i, false)).1 = {i, i + 2} := by
  simp [petersenGraphIsoKneser, petersenToKneserFun]

@[simp, grind =]
theorem petersenGraphIsoKneser_apply_true (i : Fin 5) :
    (petersenGraphIsoKneser (i, true)).1 = {i + 3, i + 4} := by
  simp [petersenGraphIsoKneser, petersenToKneserFun]

/-- **Disproof of the Alishahi–Hajiabolhassan Conjecture**: `AlishahiHajiabolhassanConjecture.{u}`
is false for every universe `u`, witnessed by the universe-lifted Petersen graph (a `10`-vertex
snark with $r = 5$). -/
theorem not_alishahiHajiabolhassanConjecture : ¬ AlishahiHajiabolhassanConjecture.{u} := by
  intro hconj
  let G : SimpleGraph (ULift.{u} (Fin 5 × Bool)) := petersenGraph.comap ULift.down
  let e : petersenGraph ≃g G :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hsnark : IsSnark G := isSnark_petersenGraph.congr e
  have hcard : Nat.card (ULift.{u} (Fin 5 × Bool)) = 2 * 5 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card]
    decide
  exact hsnark.counterexample_alishahiHajiabolhassan hcard
    (hconj G 5 hsnark.connected (by decide))

end PetersenKneserAndDisproof

end Papers.arxiv_2107_04998
