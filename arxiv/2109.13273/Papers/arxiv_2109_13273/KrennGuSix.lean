module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alba Cervera-Lierta, Mario Krenn, Alán
   Aspuru-Guzik, "Design of quantum optical experiments with logic artificial intelligence",
   arXiv:2109.13273, https://arxiv.org/abs/2109.13273, DOI:
   https://doi.org/10.22331/q-2022-10-13-836. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Papers.arxiv_2109_13273.MonochromaticObstructions

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Unconditional 6-Vertex Krenn–Gu Theorem via Parallel-Edge Merging

Bridges the unconditional `n = 6, d ≥ 3` monochromatic SAT impossibility
(`monoKlausProp_not_satisfiable_six`, `main.tex:192`) of Cervera-Lierta, Krenn, and Aspuru-Guzik
(`arXiv:2109.13273`) to `PaperLib.Combinatorics.SimpleGraph.Ghz.Basic`, proving
`Graph.KrennGuConjectureAt` (`G.matchingIndex ≤ 2`) unconditionally for every finite loopless
multigraph (and `SimpleGraph`) with `6` actual vertices by merging parallel edges of the same
color.

## Main results

* `krennGuConjectureAt_of_card_six`: every finite loopless multigraph `G` with
  `G.vertexSet.ncard = 6` satisfies `Graph.KrennGuConjectureAt` (`G.matchingIndex ≤ 2`).
* `simpleGraph_krennGuConjectureAt_of_card_six`: every `SimpleGraph` on `6` vertices satisfies
  `SimpleGraph.KrennGuConjectureAt`.
-/

public section

open scoped BigOperators
open TauCeti

namespace Papers.arxiv_2109_13273

/-- Helper: extract the underlying `PerfectMatching (Fin 6)` of a multigraph perfect matching `M`
on a loopless graph `G` equipped with `eV : G.vertexSet ≃ Fin 6`. -/
private noncomputable def pmOfGraphMatching {V E : Type*} {G : Graph V E} (hloop : G.Loopless)
    (eV : G.vertexSet ≃ Fin 6) {M : Set G.edgeSet} (hM : G.IsPerfectMatching M) :
    PerfectMatching (Fin 6) :=
  let edgeOf (i : Fin 6) : G.edgeSet := Classical.choose (hM.existsUnique_inc (eV.symm i))
  have hedgeOf_spec (i : Fin 6) :
      (edgeOf i ∈ M ∧ G.Inc (edgeOf i).1 (eV.symm i).1) ∧
      ∀ e : G.edgeSet, e ∈ M ∧ G.Inc e.1 (eV.symm i).1 → e = edgeOf i :=
    Classical.choose_spec (hM.existsUnique_inc (eV.symm i))
  let partner (i : Fin 6) : Fin 6 :=
    eV ⟨Classical.choose (hedgeOf_spec i).1.2,
      (Classical.choose_spec (hedgeOf_spec i).1.2).right_mem⟩
  have hlink (i : Fin 6) :
      G.IsLink (edgeOf i).1 (eV.symm i).1 (eV.symm (partner i)).1 := by
    have hspec := Classical.choose_spec (hedgeOf_spec i).1.2
    simpa only [partner, Equiv.symm_apply_apply] using hspec
  have hedge_partner (i : Fin 6) : edgeOf (partner i) = edgeOf i := by
    symm
    exact (hedgeOf_spec (partner i)).2 (edgeOf i) ⟨(hedgeOf_spec i).1.1, (hlink i).inc_right⟩
  have hinv : Function.Involutive partner := by
    intro i
    have h1 := hlink i
    have h2 := hlink (partner i)
    rw [hedge_partner i] at h2
    rcases h2.symm.left_eq_or_eq h1 with hback | hsame
    · exact eV.symm.injective (Subtype.ext hback)
    · rw [hsame] at h2
      exact absurd h2 (hloop.not_isLoopAt _ _)
  have hne : ∀ i : Fin 6, partner i ≠ i := by
    intro i h
    have hl := hlink i
    rw [h] at hl
    exact hloop.not_isLoopAt _ _ hl
  PerfectMatching.ofInvolutive hinv hne

private theorem pmOfGraphMatching_isLink {V E : Type*} {G : Graph V E} (hloop : G.Loopless)
    (eV : G.vertexSet ≃ Fin 6) {M : Set G.edgeSet} (hM : G.IsPerfectMatching M) (i : Fin 6) :
    ∃ g ∈ M, G.IsLink g.1 (eV.symm i).1 (eV.symm ((pmOfGraphMatching hloop eV hM).val i)).1 := by
  let edgeOf (k : Fin 6) : G.edgeSet := Classical.choose (hM.existsUnique_inc (eV.symm k))
  have hedgeOf_spec (k : Fin 6) := Classical.choose_spec (hM.existsUnique_inc (eV.symm k))
  have hval : (pmOfGraphMatching hloop eV hM).val i =
      eV ⟨Classical.choose (hedgeOf_spec i).1.2,
        (Classical.choose_spec (hedgeOf_spec i).1.2).right_mem⟩ :=
    PerfectMatching.ofInvolutive_apply _ _ i
  refine ⟨edgeOf i, (hedgeOf_spec i).1.1, ?_⟩
  rw [hval, Equiv.symm_apply_apply]
  exact Classical.choose_spec (hedgeOf_spec i).1.2

/-- **Unconditional `6`-vertex Krenn–Gu theorem**: every finite loopless multigraph `G` with `6`
actual vertices has matching index `G.matchingIndex ≤ 2` (i.e. satisfies `PaperLib`'s
`Graph.KrennGuConjectureAt`), proved by merging parallel edges of the same color and invoking
`monoKlausProp_not_satisfiable_six`. -/
theorem krennGuConjectureAt_of_card_six {V : Type*} {E : Type*} (G : Graph V E) [Finite G.edgeSet]
    (hcard : G.vertexSet.ncard = 6) : G.KrennGuConjectureAt := by
  classical
  rw [Graph.krennGuConjectureAt_def]
  intro hloop hfinV _
  obtain ⟨c, w, hghz, hdim⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  rw [← hdim]
  by_contra hgt
  have hge3 : 3 ≤ G.ghzDimension c := by omega
  have hVne : G.vertexSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have : Fintype G.vertexSet := Fintype.ofFinite G.vertexSet
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hcardV : Fintype.card G.vertexSet = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  let eV : G.vertexSet ≃ Fin 6 := Fintype.equivFinOfCardEq hcardV
  -- Extract 3 distinct feasible monochromatic colors `colMap : Fin 3 → ℕ`.
  let Cset : Set ℕ := {k : ℕ | (G.matchingsOfColoring c (fun _ ↦ k)).Nonempty}
  have hCfin : Cset.Finite := by
    obtain ⟨v₀, hv₀⟩ := hVne
    refine ((G.finite_feasibleMonochromaticColorings c).image
      (fun vc ↦ vc ⟨v₀, hv₀⟩)).subset fun k hk ↦ ?_
    exact ⟨fun _ ↦ k, (G.mem_feasibleMonochromaticColorings_iff c _).2
      ⟨hk, Graph.isMonochromaticColoring_const _ k⟩, rfl⟩
  have hCcard : 3 ≤ hCfin.toFinset.card := by
    have h1 := G.ghzDimension_eq_ncard_colors c hVne
    rw [Set.ncard_eq_toFinset_card Cset hCfin] at h1
    omega
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (by omega : 0 < hCfin.toFinset.card)
  have hC1 : 2 ≤ (hCfin.toFinset.erase k₀).card := by
    rw [Finset.card_erase_of_mem hk₀]; omega
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.1 (by omega : 0 < (hCfin.toFinset.erase k₀).card)
  have hC2 : 1 ≤ ((hCfin.toFinset.erase k₀).erase k₁).card := by
    rw [Finset.card_erase_of_mem hk₁]; omega
  obtain ⟨k₂, hk₂⟩ := Finset.card_pos.1 (by omega : 0 < ((hCfin.toFinset.erase k₀).erase k₁).card)
  obtain ⟨hk₁0, hk₁m⟩ := Finset.mem_erase.1 hk₁
  obtain ⟨hk₂1, hk₂'⟩ := Finset.mem_erase.1 hk₂
  obtain ⟨hk₂0, hk₂m⟩ := Finset.mem_erase.1 hk₂'
  let colMap : Fin 3 → ℕ := ![k₀, k₁, k₂]
  have hcolInj : Function.Injective colMap := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd hab hk₁0.symm
      | exact absurd hab hk₂0.symm
      | exact absurd hab hk₁0
      | exact absurd hab hk₂1.symm
      | exact absurd hab hk₂0
      | exact absurd hab hk₂1
  have hcolFeas : ∀ j : Fin 3, (G.matchingsOfColoring c (fun _ ↦ colMap j)).Nonempty := by
    intro j
    fin_cases j
    · exact (hCfin.mem_toFinset.1 hk₀)
    · exact (hCfin.mem_toFinset.1 hk₁m)
    · exact (hCfin.mem_toFinset.1 hk₂m)
  -- Merge parallel edges of the same color between each ordered vertex pair `(i, j)`.
  let edgeBucket (e : MonochromaticEdge 6 3) : Finset G.edgeSet :=
    Finset.univ.filter fun g : G.edgeSet ↦
      G.IsLink g.1 (eV.symm e.src).1 (eV.symm e.dst).1 ∧ c g.1 = colMap e.color
  let wMerged : MonochromaticWeight 6 3 := fun e ↦ ∑ g ∈ edgeBucket e, w g.1
  -- Show `monoColoringWeight wMerged vc = G.coloringWeight c w (fun v ↦ colMap (vc (eV v)))`.
  have hcollapse (vc : VertexColoring 6 3) :
      monoColoringWeight wMerged vc = G.coloringWeight c w (fun v ↦ colMap (vc (eV v))) := by
    let vcG : G.vertexSet → ℕ := fun v ↦ colMap (vc (eV v))
    let Mfin : Finset (Set G.edgeSet) := (Set.toFinite (G.matchingsOfColoring c vcG)).toFinset
    -- Assign each `M ∈ Mfin` its underlying `PerfectMatching (Fin 6)`.
    have hM_pm (M : Set G.edgeSet) (hM : M ∈ Mfin) : G.IsPerfectMatching M :=
      ((G.mem_matchingsOfColoring_iff c vcG M).1 ((Set.Finite.mem_toFinset _).1 hM)).1
    let toPM (M : Set G.edgeSet) : PerfectMatching (Fin 6) :=
      if h : M ∈ Mfin then pmOfGraphMatching hloop eV (hM_pm M h) else
        PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2, 5, 4])
          (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
    have htoPM_mem (M : Set G.edgeSet) (hM : M ∈ Mfin) : toPM M ∈ monoMatchings vc := by
      rw [mem_monoMatchings_iff, isMonoCompatible_iff]
      simp only [toPM, hM, ↓reduceDIte]
      intro i
      obtain ⟨g, hgM, hglink⟩ := pmOfGraphMatching_isLink hloop eV (hM_pm M hM) i
      have hcov :=
        ((G.mem_matchingsOfColoring_iff c vcG M).1 ((Set.Finite.mem_toFinset _).1 hM)).2
      let j := (pmOfGraphMatching hloop eV (hM_pm M hM)).val i
      obtain ⟨g₁, hg₁M, hg₁inc, hg₁c⟩ := hcov (eV.symm i)
      obtain ⟨g₂, hg₂M, hg₂inc, hg₂c⟩ := hcov (eV.symm j)
      have heq1 : g₁ = g := ((hM_pm M hM).existsUnique_inc (eV.symm i)).unique
        ⟨hg₁M, hg₁inc⟩ ⟨hgM, hglink.inc_left⟩
      have heq2 : g₂ = g := ((hM_pm M hM).existsUnique_inc (eV.symm j)).unique
        ⟨hg₂M, hg₂inc⟩ ⟨hgM, hglink.inc_right⟩
      have hcol_eq : vcG (eV.symm j) = vcG (eV.symm i) := by
        rw [← hg₂c, heq2, ← heq1, hg₁c]
      simpa only [vcG, Equiv.apply_symm_apply] using hcolInj hcol_eq
    rw [Graph.coloringWeight_def]
    change monoColoringWeight wMerged vc = ∑ M ∈ Mfin, G.matchingWeight w M
    rw [← Finset.sum_fiberwise_of_maps_to (g := toPM) (t := monoMatchings vc) htoPM_mem,
      monoColoringWeight_eq_sum]
    refine Finset.sum_congr rfl fun P hPM ↦ ?_
    have hPcompat : IsMonoCompatible P vc := (mem_monoMatchings_iff vc P).1 hPM
    rw [isMonoCompatible_iff] at hPcompat
    -- Expand `monoMatchingWeight wMerged P vc` via `Fintype.prod_sum`.
    let α := { e : MonochromaticEdge 6 3 // e ∈ monoMatchingEdges P vc }
    have hprod_eq : monoMatchingWeight wMerged P vc =
        ∑ p ∈ Fintype.piFinset (fun e : α ↦ edgeBucket e.1), ∏ e : α, w (p e).1 := by
      rw [monoMatchingWeight_eq_prod, ← Finset.prod_coe_sort (monoMatchingEdges P vc)]
      exact Finset.prod_univ_sum (t := fun e : α ↦ edgeBucket e.1) (f := fun _ g ↦ w g.1)
    rw [hprod_eq]
    -- Biject `Fintype.piFinset (fun e : α ↦ edgeBucket e.1)` with `{M ∈ Mfin | toPM M = P}`.
    have hα_of_pt (i : Fin 6) : ∃ e : α, e.1.src = i ∨ e.1.dst = i := by
      rcases lt_or_gt_of_ne (P.apply_ne i) with hlt | hgt
      · refine ⟨⟨⟨P.val i, i, hlt, vc i⟩, ?_⟩, Or.inr rfl⟩
        rw [mem_monoMatchingEdges_iff]
        exact ⟨P.apply_apply i, (hPcompat i).symm, rfl⟩
      · refine ⟨⟨⟨i, P.val i, hgt, vc i⟩, ?_⟩, Or.inl rfl⟩
        rw [mem_monoMatchingEdges_iff]
        exact ⟨rfl, rfl, (hPcompat i).symm⟩
    have hp_inj {p : α → G.edgeSet} (hp : p ∈ Fintype.piFinset (fun e : α ↦ edgeBucket e.1)) :
        Function.Injective p := by
      intro e₁ e₂ heq
      have h1 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp e₁)).2.1
      have h2 := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp e₂)).2.1
      rw [heq] at h1
      have hsrc : e₁.1.src = e₂.1.src ∧ e₁.1.dst = e₂.1.dst := by
        rcases h1.left_eq_or_eq h2 with hl | hr
        · have hs := eV.symm.injective (Subtype.ext hl)
          have hd := eV.symm.injective (Subtype.ext
            ((h1.symm.left_eq_or_eq h2.symm).resolve_right fun h ↦ by
              have hsame := eV.symm.injective (Subtype.ext h)
              exact absurd (hs.trans hsame.symm) e₁.1.lt.ne))
          exact ⟨hs, hd⟩
        · have hs := eV.symm.injective (Subtype.ext hr)
          have hd := eV.symm.injective (Subtype.ext
            ((h1.symm.left_eq_or_eq h2).resolve_right fun h ↦ by
              have hsame := eV.symm.injective (Subtype.ext h)
              exact absurd (hs.trans hsame.symm) e₁.1.lt.ne))
          exact absurd (hs ▸ hd ▸ e₁.1.lt) (lt_asymm e₂.1.lt)
      have hc1 := ((mem_monoMatchingEdges_iff P vc e₁.1).1 e₁.2).2.1
      have hc2 := ((mem_monoMatchingEdges_iff P vc e₂.1).1 e₂.2).2.1
      exact Subtype.ext (MonochromaticEdge.ext hsrc.1 hsrc.2 (hc1.trans (hsrc.1 ▸ hc2.symm)))
    refine Finset.sum_bij (fun p _ ↦ Set.range p) ?_ ?_ ?_ ?_
    · -- Maps `Fintype.piFinset` into `{M ∈ Mfin | toPM M = P}`.
      intro p hp
      have hp_link (e : α) : G.IsLink (p e).1 (eV.symm e.1.src).1 (eV.symm e.1.dst).1 ∧
          c (p e).1 = colMap e.1.color :=
        (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp e)).2
      have hPM_set : G.IsPerfectMatching (Set.range p) := by
        rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
        refine ⟨⟨fun g _ x hx ↦ hloop.not_isLoopAt g.1 x hx, ?_⟩, ?_⟩
        · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne x ⟨hx₁, hx₂⟩
          apply hne
          have hl1 : G.IsLink (p e₁).1 (eV.symm e₁.1.src).1 (eV.symm e₁.1.dst).1 := (hp_link e₁).1
          have hl2 : G.IsLink (p e₂).1 (eV.symm e₂.1.src).1 (eV.symm e₂.1.dst).1 := (hp_link e₂).1
          have hP1 := ((mem_monoMatchingEdges_iff P vc e₁.1).1 e₁.2).1
          have hP2 := ((mem_monoMatchingEdges_iff P vc e₂.1).1 e₂.2).1
          have hx1_eq : x = (eV.symm e₁.1.src).1 ∨ x = (eV.symm e₁.1.dst).1 :=
            let ⟨_, h⟩ := hx₁; h.left_eq_or_eq hl1
          have hx2_eq : x = (eV.symm e₂.1.src).1 ∨ x = (eV.symm e₂.1.dst).1 :=
            let ⟨_, h⟩ := hx₂; h.left_eq_or_eq hl2
          have hpair_eq : e₁.1.src = e₂.1.src ∧ e₁.1.dst = e₂.1.dst := by
            rcases hx1_eq with rfl | rfl <;> rcases hx2_eq with h | h
            · have hs := eV.symm.injective (Subtype.ext h)
              exact ⟨hs, by rw [← hP1, ← hP2, hs]⟩
            · have hs := eV.symm.injective (Subtype.ext h)
              have hd : e₁.1.dst = e₂.1.src := by
                rw [← hP1, hs, P.apply_eq_of_apply_eq hP2]
              exact absurd (lt_trans e₂.1.lt (hs ▸ hd ▸ e₁.1.lt)) (lt_irrefl _)
            · have hs := eV.symm.injective (Subtype.ext h)
              have hd : e₁.1.src = e₂.1.dst := by
                rw [← P.apply_eq_of_apply_eq hP1, hs, hP2]
              exact absurd (lt_trans e₁.1.lt (hs.symm ▸ hd.symm ▸ e₂.1.lt)) (lt_irrefl _)
            · have hd := eV.symm.injective (Subtype.ext h)
              have hs : e₁.1.src = e₂.1.src := by
                rw [← P.apply_eq_of_apply_eq hP1, hd, P.apply_eq_of_apply_eq hP2]
              exact ⟨hs, hd⟩
          have hc1 := ((mem_monoMatchingEdges_iff P vc e₁.1).1 e₁.2).2.1
          have hc2 := ((mem_monoMatchingEdges_iff P vc e₂.1).1 e₂.2).2.1
          have heeq : e₁ = e₂ :=
            Subtype.ext (MonochromaticEdge.ext hpair_eq.1 hpair_eq.2
              (hc1.trans (hpair_eq.1 ▸ hc2.symm)))
          rw [heeq]
        · intro v
          obtain ⟨e, hev⟩ := hα_of_pt (eV v)
          refine ⟨p e, ⟨e, rfl⟩, ?_⟩
          rcases hev with hs | hd
          · simpa [hs] using (hp_link e).1.inc_left
          · simpa [hd] using (hp_link e).1.inc_right
      have hM_mem : Set.range p ∈ Mfin := by
        rw [Set.Finite.mem_toFinset, G.mem_matchingsOfColoring_iff]
        refine ⟨hPM_set, fun v ↦ ?_⟩
        obtain ⟨e, hev⟩ := hα_of_pt (eV v)
        refine ⟨p e, ⟨e, rfl⟩, ?_, ?_⟩
        · rcases hev with hs | hd
          · simpa [hs] using (hp_link e).1.inc_left
          · simpa [hd] using (hp_link e).1.inc_right
        · have hce := ((mem_monoMatchingEdges_iff P vc e.1).1 e.2).2
          rcases hev with hs | hd
          · rw [(hp_link e).2, hce.1, hs]
          · rw [(hp_link e).2, hce.2, hd]
      refine Finset.mem_filter.2 ⟨hM_mem, ?_⟩
      simp only [toPM, hM_mem, ↓reduceDIte]
      apply PerfectMatching.ext
      intro i
      obtain ⟨g, ⟨e, rfl⟩, hglink⟩ := pmOfGraphMatching_isLink hloop eV (hM_pm _ hM_mem) i
      have hl := (hp_link e).1
      have hPe := ((mem_monoMatchingEdges_iff P vc e.1).1 e.2).1
      rcases hglink.left_eq_or_eq hl with hl1 | hl2
      · have hs := eV.symm.injective (Subtype.ext hl1)
        have hd := eV.symm.injective (Subtype.ext
          ((hglink.symm.left_eq_or_eq hl.symm).resolve_right fun h ↦ by
            rw [hl1, h] at hglink
            exact absurd hglink (hloop.not_isLoopAt _ _)))
        rw [hd, ← hPe, hs]
      · have hd := eV.symm.injective (Subtype.ext hl2)
        have hs := eV.symm.injective (Subtype.ext
          ((hglink.symm.left_eq_or_eq hl).resolve_right fun h ↦ by
            rw [hl2, h] at hglink
            exact absurd hglink (hloop.not_isLoopAt _ _)))
        rw [hs, ← P.apply_eq_of_apply_eq hPe, hd]
    · -- Injectivity of `p ↦ Set.range p`.
      intro p₁ hp₁ p₂ hp₂ hr
      funext e
      have hp1_l := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp₁ e)).2.1
      have hmem : p₁ e ∈ Set.range p₂ := by rw [← hr]; exact ⟨e, rfl⟩
      obtain ⟨e', he'⟩ := hmem
      have hp2_l' := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp₂ e')).2.1
      rw [he'] at hp2_l'
      have hP1 := ((mem_monoMatchingEdges_iff P vc e.1).1 e.2).1
      have hP2 := ((mem_monoMatchingEdges_iff P vc e'.1).1 e'.2).1
      have hsrc : e.1.src = e'.1.src ∧ e.1.dst = e'.1.dst := by
        rcases hp1_l.left_eq_or_eq hp2_l' with hl | hr'
        · have hs := eV.symm.injective (Subtype.ext hl)
          exact ⟨hs, by rw [← hP1, ← hP2, hs]⟩
        · have hs := eV.symm.injective (Subtype.ext hr')
          have hd : e.1.dst = e'.1.src := by rw [← hP1, hs, P.apply_eq_of_apply_eq hP2]
          exact absurd (lt_trans e'.1.lt (hs ▸ hd ▸ e.1.lt)) (lt_irrefl _)
      have hc1 := ((mem_monoMatchingEdges_iff P vc e.1).1 e.2).2.1
      have hc2 := ((mem_monoMatchingEdges_iff P vc e'.1).1 e'.2).2.1
      have heeq : e = e' :=
        Subtype.ext (MonochromaticEdge.ext hsrc.1 hsrc.2 (hc1.trans (hsrc.1 ▸ hc2.symm)))
      rw [← he', heeq]
    · -- Surjectivity onto `{M ∈ Mfin | toPM M = P}`.
      intro M hMfilt
      obtain ⟨hMM, htoPM⟩ := Finset.mem_filter.1 hMfilt
      have hMpm := hM_pm M hMM
      have hMcov :=
        ((G.mem_matchingsOfColoring_iff c vcG M).1 ((Set.Finite.mem_toFinset _).1 hMM)).2
      simp only [toPM, hMM, ↓reduceDIte] at htoPM
      let p : α → G.edgeSet := fun e ↦ Classical.choose (hMpm.existsUnique_inc (eV.symm e.1.src))
      have hp_spec (e : α) := Classical.choose_spec (hMpm.existsUnique_inc (eV.symm e.1.src))
      have hp_mem : p ∈ Fintype.piFinset (fun e : α ↦ edgeBucket e.1) := by
        rw [Fintype.mem_piFinset]
        intro e
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · obtain ⟨g, hgM, hglink⟩ := pmOfGraphMatching_isLink hloop eV hMpm e.1.src
          have heq : g = p e := (hp_spec e).2 g ⟨hgM, hglink.inc_left⟩
          have hPsrc := ((mem_monoMatchingEdges_iff P vc e.1).1 e.2).1
          have hval : (pmOfGraphMatching hloop eV hMpm).val e.1.src = P.val e.1.src :=
            congrArg (fun Q : PerfectMatching (Fin 6) ↦ Q.val e.1.src) htoPM
          rw [hval, hPsrc] at hglink
          rw [← heq]
          exact hglink
        · obtain ⟨g, hgM, hginc, hgc⟩ := hMcov (eV.symm e.1.src)
          have heq : g = p e := (hp_spec e).2 g ⟨hgM, hginc⟩
          have hcol := ((mem_monoMatchingEdges_iff P vc e.1).1 e.2).2.1
          rw [← heq, hgc]
          simp only [vcG, Equiv.apply_symm_apply, hcol]
      refine ⟨p, hp_mem, ?_⟩
      ext g
      constructor
      · rintro ⟨e, rfl⟩
        exact (hp_spec e).1.1
      · intro hgM
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet g.2
        let vx : G.vertexSet := ⟨x, hxy.left_mem⟩
        obtain ⟨e, hev⟩ := hα_of_pt (eV vx)
        have hpe_link : G.IsLink (p e).1 (eV.symm e.1.src).1 (eV.symm e.1.dst).1 :=
          (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp_mem e)).2.1
        refine ⟨e, ?_⟩
        rcases hev with hs | hd
        · exact ((hMpm.existsUnique_inc vx).unique
            ⟨(hp_spec e).1.1, by simpa [hs] using hpe_link.inc_left⟩ ⟨hgM, hxy.inc_left⟩)
        · exact ((hMpm.existsUnique_inc vx).unique
            ⟨(hp_spec e).1.1, by simpa [hd] using hpe_link.inc_right⟩ ⟨hgM, hxy.inc_left⟩)
    · -- Weight preservation: `∏ e : α, w (p e).1 = G.matchingWeight w (Set.range p)`.
      intro p hp
      rw [Graph.matchingWeight_def]
      have hfin_eq : (Set.toFinite (Set.range p)).toFinset = Finset.univ.image p := by
        ext g; simp
      rw [hfin_eq, Finset.prod_image (fun a _ b _ h ↦ hp_inj hp h)]
  -- `wMerged` generates the indicator state of `ghzSupport 6 3`, contradicting SAT UNSAT.
  let ψ6 : VertexColoring 6 3 → ℂ := fun vc ↦ if vc ∈ ghzSupport 6 3 then 1 else 0
  have hgen6 : MonoGeneratesState wMerged ψ6 := by
    rw [monoGeneratesState_iff]
    intro vc
    rw [hcollapse vc]
    by_cases hvc : vc ∈ ghzSupport 6 3
    · obtain ⟨j, rfl⟩ := (mem_ghzSupport_iff vc).1 hvc
      simp only [ψ6, hvc, ↓reduceIte]
      exact hghz.monochromatic_weight_eq_one (hcolFeas j)
        (Graph.isMonochromaticColoring_const _ (colMap j))
    · simp only [ψ6, hvc, ↓reduceIte]
      refine hghz.nonmonochromatic_weight_eq_zero fun hmono ↦ hvc ?_
      rw [Graph.isMonochromaticColoring_def] at hmono
      rw [mem_ghzSupport_iff]
      refine ⟨vc 0, funext fun i ↦ ?_⟩
      have := hmono (eV.symm i) (eV.symm 0)
      simpa only [Equiv.apply_symm_apply] using hcolInj this
  exact monoKlausProp_not_satisfiable_six (d := 3) (by omega)
    ⟨monoSupportAssign wMerged,
      eval_monoKlausProp_supportAssign_of_monoGeneratesState
        (fun vc ↦ by by_cases h : vc ∈ ghzSupport 6 3 <;> simp [ψ6, h]) hgen6⟩

/-- Corollary for `SimpleGraph`: every `SimpleGraph` on `6` vertices satisfies
`SimpleGraph.KrennGuConjectureAt`. -/
theorem simpleGraph_krennGuConjectureAt_of_card_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 6) : G.KrennGuConjectureAt := by
  rw [SimpleGraph.krennGuConjectureAt_iff_ofSimpleGraph]
  refine krennGuConjectureAt_of_card_six (Graph.ofSimpleGraph G) ?_
  rw [Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]

end Papers.arxiv_2109_13273
