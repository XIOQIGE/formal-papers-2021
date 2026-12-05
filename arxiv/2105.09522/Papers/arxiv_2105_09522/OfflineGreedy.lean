module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09522.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Greedy Algorithms and Implications for Other Problems

Formalizes Section 2, Section 3.1 (Proof of Theorem
`\ref{thm:approx-delta-lam}`), and Section 3.3 (Bounded Average Degree) of Sankar, Louis, Nasre,
and Nimbhorkar (`arXiv:2105.09522`).

## Main definitions

* `greedyGMISStep`, `greedyGMIS`, `weightedGreedyGMIS`: greedy algorithms for unweighted and
  weighted generalized maximum independent set on hypergraphs (`main.tex:445, 512-520`).
* `ManyToManyCMM.toGMIS`, `ManyToOneCMM.toGMIS`: edge-hypergraph reduction from CMM (Models 1
  and 2) to GMIS (`main.tex:506-510`).
* `avgDegreeGreedyGMIS`: bounded-average-degree GMIS algorithm guessing `OPT` (`main.tex:607-618`).
* `FairRankingInstance`, `fairRankingToCMM`: reduction from fair ranking (`main.tex:357-388`).
* `SimultaneousMatchingInstance`, `simultaneousMatchingToCMM`: reduction from simultaneous
  matchings (`main.tex:393-397`).

## Main results

* `lemma_hyper_indep` (`\label{lem:hyper-indep}`, `main.tex:451-495`): laminar exchange bound
  `|C| ≤ |S| + Δ |B|`.
* `prop_gmis`, `prop_gmis_hypergraph` (`\label{prop:gmis}`, `main.tex:346-349`): `1/Δ`
  approximation for GMIS on hypergraphs of maximum degree `Δ`.
* `weightedGreedyGMIS_approx` (Remark, `main.tex:512-520`): `1/Δ` approximation for weighted GMIS
  under a `Δ`-laminar cover.
* `thm_approx_delta_lam_manyToOne`, `thm_approx_delta_lam_manyToMany`
  (`\label{thm:approx-delta-lam}`, `main.tex:291-295`): `1/(Δ+1)` approximation for Many-to-One
  and weighted Many-to-Many CMM.
* `thm_approx_avg_degree_counterexample`, `thm_approx_avg_degree`
  (`\label{thm:approx-avg-degree}`, `main.tex:351-354, 607-618`): counterexample for `0 < Δ < r/4`
  and sharp `min (1/2) (r / (4 Δ))` (and `r / (4 Δ)` for `r/2 ≤ Δ`) approximation guarantee.
* `fairRanking_approx` (`main.tex:368-388`): `1/(Δ+2)` approximation for weighted partial fair
  ranking with zero quota violation.
* `simultaneousMatching_isFeasible_iff` (`main.tex:393-397`): exact correspondence between
  simultaneous matchings and Many-to-One CMM.
-/

public section

namespace Papers.arxiv_2105_09522

/-! ### Laminar Exchange Lemma and Lemma 1 -/

section LaminarExchange

variable {V I : Type*} [DecidableEq V]

/-- Single-vertex laminar exchange step (`main.tex:464-480`): if `C` and `insert v S` are feasible
with `S ⊆ C`, `v ∉ C`, and the hyperedges incident to `v` admit a `Δ`-laminar cover, then there
exists a set `R ⊆ C \ S` of size at most `Δ` such that `(insert v C) \ R` is feasible. -/
theorem exists_laminar_exchange {H : GMISInstance V I} {Δ : ℕ} {S C : Finset V} {v : V}
    (hC : H.IsFeasible C) (hSv : H.IsFeasible (insert v S)) (hSC : S ⊆ C)
    (hcov : H.HasLaminarCoverAt Δ v) :
    ∃ R : Finset V, R ⊆ C \ S ∧ R.card ≤ Δ ∧ H.IsFeasible (insert v C \ R) := by
  classical
  obtain ⟨ℱ, hcover, hlam⟩ := GMISInstance.hasLaminarCoverAt_iff.mp hcov
  let viol : Fin Δ → Finset I := fun k =>
    (ℱ k).filter (fun i => v ∈ H.edge i ∧ H.quota i < (insert v C ∩ H.edge i).card)
  have hpick : ∀ k : Fin Δ, (viol k).Nonempty →
      ∃ u : V, u ∈ C \ S ∧ ∀ i ∈ viol k, u ∈ H.edge i := by
    intro k hne
    have hlamk : IsLaminarIndexed H.edge (viol k) :=
      (hlam k).subset (Finset.filter_subset _ _)
    have hvmem : ∀ i ∈ viol k, v ∈ H.edge i := fun i hi => (Finset.mem_filter.mp hi).2.1
    obtain ⟨i₀, hi₀, hmin⟩ := hlamk.exists_min_of_mem hne hvmem
    have hlt : (insert v S ∩ H.edge i₀).card < (insert v C ∩ H.edge i₀).card :=
      lt_of_le_of_lt (GMISInstance.isFeasible_iff.mp hSv i₀) (Finset.mem_filter.mp hi₀).2.2
    have hsub : insert v S ∩ H.edge i₀ ⊆ insert v C ∩ H.edge i₀ :=
      Finset.inter_subset_inter_right (Finset.insert_subset_insert v hSC)
    have hssub : insert v S ∩ H.edge i₀ ⊂ insert v C ∩ H.edge i₀ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => lt_irrefl _ (heq ▸ hlt)⟩
    obtain ⟨u, huC, huS⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨hu_insC, hu_e0⟩ := Finset.mem_inter.mp huC
    have hu_not_insS : u ∉ insert v S := fun h => huS (Finset.mem_inter.mpr ⟨h, hu_e0⟩)
    have huv : u ≠ v := fun h => hu_not_insS (h ▸ Finset.mem_insert_self v S)
    have hu_in_C : u ∈ C := by
      rcases Finset.mem_insert.mp hu_insC with rfl | h
      · exact absurd rfl huv
      · exact h
    have hu_not_S : u ∉ S := fun h => hu_not_insS (Finset.mem_insert_of_mem h)
    exact ⟨u, Finset.mem_sdiff.mpr ⟨hu_in_C, hu_not_S⟩, fun i hi => hmin i hi hu_e0⟩
  let f : Fin Δ → Finset V := fun k =>
    if h : (viol k).Nonempty then {(hpick k h).choose} else ∅
  let R : Finset V := Finset.univ.biUnion f
  refine ⟨R, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
    dsimp only [f] at huk
    split_ifs at huk with hne
    · rw [Finset.mem_singleton.mp huk]
      exact (hpick k hne).choose_spec.1
    · exact absurd huk (Finset.notMem_empty u)
  · calc R.card
        ≤ ∑ k : Fin Δ, (f k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin Δ, 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp only [f]
          split_ifs
          · simp
          · simp
      _ = Δ := by simp
  · rw [GMISInstance.isFeasible_iff]
    intro i
    by_cases hv : v ∈ H.edge i
    · by_cases hviol : H.quota i < (insert v C ∩ H.edge i).card
      · obtain ⟨k, hik⟩ := hcover i hv
        have hiv : i ∈ viol k := Finset.mem_filter.mpr ⟨hik, hv, hviol⟩
        have hne : (viol k).Nonempty := ⟨i, hiv⟩
        set u := (hpick k hne).choose
        have huC : u ∈ C := (Finset.mem_sdiff.mp (hpick k hne).choose_spec.1).1
        have hue : u ∈ H.edge i := (hpick k hne).choose_spec.2 i hiv
        have huR : u ∈ R := Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ k, by simp only [f, hne, ↓reduceDIte, Finset.mem_singleton, u]⟩
        have hssub : (insert v C \ R) ∩ H.edge i ⊂ insert v C ∩ H.edge i := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_inter_right Finset.sdiff_subset, fun heq => ?_⟩
          have hu_in : u ∈ (insert v C \ R) ∩ H.edge i := by
            rw [heq]
            exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem huC, hue⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu_in).1).2 huR
        have hlt1 : ((insert v C \ R) ∩ H.edge i).card < (insert v C ∩ H.edge i).card :=
          Finset.card_lt_card hssub
        have hle2 : (insert v C ∩ H.edge i).card ≤ (C ∩ H.edge i).card + 1 := by
          have hsub : insert v C ∩ H.edge i ⊆ insert v (C ∩ H.edge i) := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            rcases Finset.mem_insert.mp hx1 with rfl | hxC
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxC, hx2⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hCi : (C ∩ H.edge i).card ≤ H.quota i := GMISInstance.isFeasible_iff.mp hC i
        omega
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans (Nat.le_of_not_lt hviol)
    · have hsub : (insert v C \ R) ∩ H.edge i ⊆ C ∩ H.edge i := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        have hxins := (Finset.mem_sdiff.mp hx1).1
        rcases Finset.mem_insert.mp hxins with rfl | hxC
        · exact absurd hx2 hv
        · exact Finset.mem_inter.mpr ⟨hxC, hx2⟩
      exact (Finset.card_le_card hsub).trans (GMISInstance.isFeasible_iff.mp hC i)

/-- **Lemma 1** (`\label{lem:hyper-indep}`, `main.tex:451-495`): if `S ⊆ V` and `B ⊆ V \ S` are
such that `S ∪ B` is maximal feasible in `H` and every vertex in `B` has its incident hyperedges
covered by at most `Δ` laminar families, then every feasible set `C` with `S ⊆ C` and
`Disjoint C B` satisfies `|C| ≤ |S| + Δ · |B|`. -/
theorem lemma_hyper_indep {H : GMISInstance V I} {Δ : ℕ} {S B C : Finset V}
    (hdisjSB : Disjoint S B) (hmax : H.IsMaximal (S ∪ B))
    (hcov : ∀ v ∈ B, H.HasLaminarCoverAt Δ v)
    (hC : H.IsFeasible C) (hSC : S ⊆ C) (hdisjCB : Disjoint C B) :
    C.card ≤ S.card + Δ * B.card := by
  induction hn : B.card generalizing S B C with
  | zero =>
    have hB : B = ∅ := Finset.card_eq_zero.mp hn
    subst hB
    rw [Finset.union_empty] at hmax
    have hCS : C = S := by
      refine Finset.Subset.antisymm ?_ hSC
      intro u hu
      by_contra huS
      have hfeas : H.IsFeasible (insert u S) :=
        hC.subset (Finset.insert_subset hu hSC)
      exact hmax.not_isFeasible_insert huS hfeas
    rw [hCS]
    omega
  | succ n ih =>
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvB⟩ := hBne
    have hvS : v ∉ S := Finset.disjoint_right.mp hdisjSB hvB
    have hvC : v ∉ C := Finset.disjoint_right.mp hdisjCB hvB
    have hSv : H.IsFeasible (insert v S) :=
      hmax.isFeasible.subset
        (Finset.insert_subset (Finset.mem_union_right S hvB) Finset.subset_union_left)
    obtain ⟨R, hRCS, hRcard, hC'feas⟩ := exists_laminar_exchange hC hSv hSC (hcov v hvB)
    let S' := insert v S
    let B' := B.erase v
    let C' := insert v C \ R
    have hdisjS'B' : Disjoint S' B' := by
      rw [Finset.disjoint_left]
      intro x hxS' hxB'
      rcases Finset.mem_insert.mp hxS' with rfl | hxS
      · exact (Finset.mem_erase.mp hxB').1 rfl
      · exact Finset.disjoint_left.mp hdisjSB hxS (Finset.mem_of_mem_erase hxB')
    have hunion : S' ∪ B' = S ∪ B := by
      ext x
      simp only [S', B', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hvB]
      · simp [hxv]
    have hmax' : H.IsMaximal (S' ∪ B') := hunion ▸ hmax
    have hS'C' : S' ⊆ C' := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨?_, fun hxR => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_insert_self x C
        · exact Finset.mem_insert_of_mem (hSC hxS)
      · have hxCS := hRCS hxR
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hvC (Finset.mem_sdiff.mp hxCS).1
        · exact (Finset.mem_sdiff.mp hxCS).2 hxS
    have hdisjC'B' : Disjoint C' B' := by
      rw [Finset.disjoint_left]
      intro x hxC' hxB'
      have hxins := (Finset.mem_sdiff.mp hxC').1
      rcases Finset.mem_insert.mp hxins with rfl | hxC
      · exact (Finset.mem_erase.mp hxB').1 rfl
      · exact Finset.disjoint_left.mp hdisjCB hxC (Finset.mem_of_mem_erase hxB')
    have hB'card : B'.card = n := by
      rw [Finset.card_erase_of_mem hvB, hn, Nat.add_sub_cancel]
    have hih := ih hdisjS'B' hmax' (fun u hu => hcov u (Finset.mem_of_mem_erase hu))
      hC'feas hS'C' hdisjC'B' hB'card
    have hRsub : R ⊆ insert v C :=
      fun x hx => Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (hRCS hx)).1
    have hC'card : C'.card + R.card = C.card + 1 := by
      rw [Finset.card_sdiff_add_card_eq_card hRsub, Finset.card_insert_of_notMem hvC]
    have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hvS
    dsimp only [C'] at hC'card
    rw [hS'card] at hih
    have hmul : Δ * (n + 1) = Δ * n + Δ := by ring
    omega

/-- Consequence of Lemma 1 (`main.tex:501-503`): for any maximal feasible set `ALG` and any
feasible set `OPT` under a `Δ`-laminar cover, `|OPT| ≤ max Δ 1 · |ALG|`. -/
theorem card_le_max_mul_of_isMaximal {H : GMISInstance V I} {Δ : ℕ} {ALG OPT : Finset V}
    (hmax : H.IsMaximal ALG) (hcov : H.HasLaminarCover Δ) (hOPT : H.IsFeasible OPT) :
    OPT.card ≤ max Δ 1 * ALG.card := by
  have hdisj : Disjoint (ALG ∩ OPT) (ALG \ OPT) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (ALG ∩ OPT) ∪ (ALG \ OPT) = ALG := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hmax' : H.IsMaximal ((ALG ∩ OPT) ∪ (ALG \ OPT)) := by rwa [hunion]
  have hlem := lemma_hyper_indep (S := ALG ∩ OPT) (B := ALG \ OPT) (C := OPT)
    hdisj hmax' (fun v _ => hcov.at_vertex v) hOPT Finset.inter_subset_right
    (Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 hx)
  have hsplit : (ALG ∩ OPT).card + (ALG \ OPT).card = ALG.card :=
    Finset.card_inter_add_card_sdiff ALG OPT
  have h1 : 1 ≤ max Δ 1 := le_max_right Δ 1
  have h2 : Δ ≤ max Δ 1 := le_max_left Δ 1
  calc OPT.card
      ≤ (ALG ∩ OPT).card + Δ * (ALG \ OPT).card := hlem
    _ ≤ max Δ 1 * (ALG ∩ OPT).card + max Δ 1 * (ALG \ OPT).card := by
        gcongr
        exact Nat.le_mul_of_pos_left _ (by omega)
    _ = max Δ 1 * ((ALG ∩ OPT).card + (ALG \ OPT).card) := by ring
    _ = max Δ 1 * ALG.card := by rw [hsplit]

/-- When `1 ≤ Δ`, Lemma 1 directly gives `|OPT| ≤ Δ · |ALG|` (`main.tex:502`). -/
theorem card_le_mul_of_isMaximal {H : GMISInstance V I} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {ALG OPT : Finset V} (hmax : H.IsMaximal ALG) (hcov : H.HasLaminarCover Δ)
    (hOPT : H.IsFeasible OPT) :
    OPT.card ≤ Δ * ALG.card := by
  have h := card_le_max_mul_of_isMaximal hmax hcov hOPT
  rwa [Nat.max_eq_left hΔ] at h

end LaminarExchange

/-! ### Greedy Algorithm for Unweighted and Weighted GMIS (`prop:gmis` and Remark on Weights) -/

section GreedyGMIS

variable {V I : Type*} [DecidableEq V] [Fintype I]

/-- Computable feasibility test for a finite GMIS instance. -/
def isFeasibleBool (H : GMISInstance V I) (S : Finset V) : Bool :=
  decide (H.IsFeasible S)

theorem isFeasibleBool_eq_true_iff (H : GMISInstance V I) (S : Finset V) :
    isFeasibleBool H S = true ↔ H.IsFeasible S := by
  simp only [isFeasibleBool, decide_eq_true_eq]

/-- Iterative greedy step adding each vertex from `order` whenever feasibility is preserved
(`main.tex:445, 504`). -/
def greedyGMISFrom (H : GMISInstance V I) : Finset V → List V → Finset V
  | acc, [] => acc
  | acc, v :: rest =>
    if isFeasibleBool H (insert v acc) then
      greedyGMISFrom H (insert v acc) rest
    else
      greedyGMISFrom H acc rest

/-- The simple greedy algorithm for GMIS processing vertices in the given `order`
(`main.tex:445`). -/
def greedyGMIS (H : GMISInstance V I) (order : List V) : Finset V :=
  greedyGMISFrom H ∅ order

theorem subset_greedyGMISFrom (H : GMISInstance V I) (acc : Finset V) (order : List V) :
    acc ⊆ greedyGMISFrom H acc order := by
  induction order generalizing acc with
  | nil => exact subset_rfl
  | cons v rest ih =>
    simp only [greedyGMISFrom]
    split_ifs
    · exact (Finset.subset_insert v acc).trans (ih _)
    · exact ih _

theorem isFeasible_greedyGMISFrom (H : GMISInstance V I) {acc : Finset V}
    (hacc : H.IsFeasible acc) (order : List V) :
    H.IsFeasible (greedyGMISFrom H acc order) := by
  induction order generalizing acc with
  | nil => exact hacc
  | cons v rest ih =>
    simp only [greedyGMISFrom]
    split_ifs with h
    · exact ih ((isFeasibleBool_eq_true_iff H _).mp h)
    · exact ih hacc

/-- The greedy GMIS algorithm always outputs a feasible set. -/
theorem isFeasible_greedyGMIS (H : GMISInstance V I) (order : List V) :
    H.IsFeasible (greedyGMIS H order) :=
  isFeasible_greedyGMISFrom H H.isFeasible_empty order

theorem greedyGMISFrom_not_feasible_insert (H : GMISInstance V I) (acc : Finset V)
    (order : List V) {v : V} (hv : v ∈ order) (hnot : v ∉ greedyGMISFrom H acc order) :
    ¬ H.IsFeasible (insert v (greedyGMISFrom H acc order)) := by
  induction order generalizing acc with
  | nil => exact absurd hv List.not_mem_nil
  | cons x rest ih =>
    simp only [greedyGMISFrom] at hnot ⊢
    rcases List.mem_cons.mp hv with rfl | hrest
    · split_ifs at hnot ⊢ with hfeas
      · exact absurd (subset_greedyGMISFrom H _ rest (Finset.mem_insert_self v acc)) hnot
      · intro hfull
        have hsub : insert v acc ⊆ insert v (greedyGMISFrom H acc rest) :=
          Finset.insert_subset_insert v (subset_greedyGMISFrom H acc rest)
        exact hfeas ((isFeasibleBool_eq_true_iff H _).mpr (hfull.subset hsub))
    · split_ifs at hnot ⊢
      · exact ih _ hrest hnot
      · exact ih _ hrest hnot

/-- When `order` contains every vertex of `V`, `greedyGMIS H order` is maximal feasible. -/
theorem isMaximal_greedyGMIS (H : GMISInstance V I) {order : List V} (hcov : ∀ v : V, v ∈ order) :
    H.IsMaximal (greedyGMIS H order) :=
  GMISInstance.isMaximal_iff.mpr
    ⟨isFeasible_greedyGMIS H order,
      fun v hv => greedyGMISFrom_not_feasible_insert H ∅ order (hcov v) hv⟩

/-- Number of elementary hyperedge quota checks performed by `greedyGMIS H order`: at most
`|order| · |I| = O(|V| · |E_H|)` (`main.tex:504`). -/
def greedyGMISCheckCount (_H : GMISInstance V I) (order : List V) : ℕ :=
  order.length * Fintype.card I

omit [DecidableEq V] in
theorem greedyGMISCheckCount_eq [Fintype V] (H : GMISInstance V I) {order : List V}
    (hnd : order.Nodup) (hcov : ∀ v : V, v ∈ order) :
    greedyGMISCheckCount H order = Fintype.card V * Fintype.card I := by
  classical
  have hlen : order.length = Fintype.card V := by
    rw [← order.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [hcov v]
  rw [greedyGMISCheckCount, hlen]

/-- **Proposition 2** (`\label{prop:gmis}`, `main.tex:346-349, 498-505`): on any finite hypergraph
with maximum degree at most `Δ` (`1 ≤ Δ`), the greedy algorithm achieves a `1 / Δ` approximation
to GMIS in `|V| · |E|` quota checks. -/
theorem prop_gmis [Fintype V] (H : GMISInstance V I) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, H.degree v ≤ Δ) {order : List V} (hcov : ∀ v : V, v ∈ order) :
    H.IsFeasible (greedyGMIS H order) ∧
      (1 / (Δ : ℝ)) * (H.optCard : ℝ) ≤ ((greedyGMIS H order).card : ℝ) := by
  refine ⟨isFeasible_greedyGMIS H order, ?_⟩
  obtain ⟨OPT, hOPTfeas, hOPTcard⟩ := H.exists_isFeasible_card_eq_optCard
  have hbound : H.optCard ≤ Δ * (greedyGMIS H order).card := by
    rw [← hOPTcard]
    exact card_le_mul_of_isMaximal hΔ (isMaximal_greedyGMIS H hcov)
      (H.hasLaminarCover_of_forall_degree_le hdeg) hOPTfeas
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ hΔpos]
  exact_mod_cast hbound

/-- **Proposition 2 on Mathlib `Hypergraph V`** (`\label{prop:gmis}`, `main.tex:346-349`):
direct statement for a finite Mathlib `Hypergraph V` with `PaperLib`'s `H.maxDegree`. -/
theorem prop_gmis_hypergraph (H : Hypergraph V) (hV : H.vertexSet.Finite)
    (hE : H.edgeSet.Finite) (f : Set V → ℕ) (hΔ : 1 ≤ H.maxDegree)
    {order : List hV.toFinset} (hcov : ∀ v : hV.toFinset, v ∈ order) :
    let inst := GMISInstance.ofHypergraph H hV hE f
    inst.IsFeasible (greedyGMIS inst order) ∧
      (1 / (H.maxDegree : ℝ)) * (inst.optCard : ℝ) ≤ ((greedyGMIS inst order).card : ℝ) := by
  exact prop_gmis (GMISInstance.ofHypergraph H hV hE f) hΔ
    (fun v => GMISInstance.degree_ofHypergraph_le_maxDegree H hV hE f v) hcov

/-! ### Weighted Greedy Algorithm (Remark on Weights, `main.tex:512-520`) -/

/-- Core prefix-exchange invariant for the weighted greedy algorithm: if `order` is duplicate-free
and sorted in non-increasing order of nonnegative weight `w`, then starting from a feasible `acc`
disjoint from `order`, every feasible `C` with `acc ⊆ C` and `C \ acc ⊆ order` satisfies
`w(C) ≤ w(acc) + max(Δ, 1) · w(G \ acc)` where `G = greedyGMISFrom H acc order`. -/
private theorem totalWeight_le_greedyGMISFrom {H : GMISInstance V I} {Δ : ℕ}
    (hcov : H.HasLaminarCover Δ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∀ {order : List V} (_hnd : order.Nodup)
      (_hsort : order.Pairwise (fun u v => w v ≤ w u))
      {acc : Finset V} (_hacc : H.IsFeasible acc)
      (_hdisj : ∀ x ∈ order, x ∉ acc)
      {C : Finset V} (_hC : H.IsFeasible C) (_haccC : acc ⊆ C)
      (_hrem : ∀ u ∈ C \ acc, u ∈ order),
      GMISInstance.totalWeight w C ≤
        GMISInstance.totalWeight w acc +
          (max Δ 1 : ℝ) * GMISInstance.totalWeight w (greedyGMISFrom H acc order \ acc)
  | [], _, _, acc, _, _, C, _, haccC, hrem => by
    have hCeq : C = acc := by
      refine Finset.Subset.antisymm ?_ haccC
      intro u hu
      by_contra huacc
      exact absurd (hrem u (Finset.mem_sdiff.mpr ⟨hu, huacc⟩)) List.not_mem_nil
    simp [greedyGMISFrom, hCeq]
  | v :: rest, hnd, hsort, acc, hacc, hdisj, C, hC, haccC, hrem => by
    have hvnotrest : v ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hvw : ∀ u ∈ rest, w u ≤ w v := (List.pairwise_cons.mp hsort).1
    have hsort' : rest.Pairwise (fun u x => w x ≤ w u) := (List.pairwise_cons.mp hsort).2
    have hvnotacc : v ∉ acc := hdisj v List.mem_cons_self
    have hdisj' : ∀ x ∈ rest, x ∉ acc := fun x hx => hdisj x (List.mem_cons_of_mem v hx)
    simp only [greedyGMISFrom]
    split_ifs with hfeasb
    · have hfeas : H.IsFeasible (insert v acc) := (isFeasibleBool_eq_true_iff H _).mp hfeasb
      let acc' := insert v acc
      let G := greedyGMISFrom H acc' rest
      have hdisj_acc' : ∀ x ∈ rest, x ∉ acc' := by
        intro x hx hx'
        rcases Finset.mem_insert.mp hx' with rfl | hxacc
        · exact hvnotrest hx
        · exact hdisj' x hx hxacc
      have hvG : v ∈ G := subset_greedyGMISFrom H acc' rest (Finset.mem_insert_self v acc)
      have hGsdiff : G \ acc = insert v (G \ acc') := by
        ext x
        simp only [acc', Finset.mem_sdiff, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [hvG, hvnotacc]
        · simp [hxv]
      have hv_not_Gsdiff' : v ∉ G \ acc' := by
        simp [acc']
      have hGweight : GMISInstance.totalWeight w (G \ acc) =
          w v + GMISInstance.totalWeight w (G \ acc') := by
        rw [hGsdiff, GMISInstance.totalWeight_insert w hv_not_Gsdiff']
      have hacc'_weight : GMISInstance.totalWeight w acc' =
          w v + GMISInstance.totalWeight w acc :=
        GMISInstance.totalWeight_insert w hvnotacc
      have hmax1 : (1 : ℝ) ≤ (max Δ 1 : ℝ) := by exact_mod_cast le_max_right Δ 1
      by_cases hvC : v ∈ C
      · have hacc'C : acc' ⊆ C := Finset.insert_subset hvC haccC
        have hrem' : ∀ u ∈ C \ acc', u ∈ rest := by
          intro u hu
          obtain ⟨huC, hunot⟩ := Finset.mem_sdiff.mp hu
          have huv : u ≠ v := fun h => hunot (h ▸ Finset.mem_insert_self v acc)
          have hunotacc : u ∉ acc := fun h => hunot (Finset.mem_insert_of_mem h)
          rcases List.mem_cons.mp (hrem u (Finset.mem_sdiff.mpr ⟨huC, hunotacc⟩)) with rfl | hr
          · exact absurd rfl huv
          · exact hr
        have hih :=
          totalWeight_le_greedyGMISFrom hcov hw hnd' hsort' hfeas hdisj_acc' hC hacc'C hrem'
        have hwv : 0 ≤ w v := hw v
        rw [hacc'_weight] at hih
        rw [hGweight]
        nlinarith
      · obtain ⟨R, hRCacc, hRcard, hC'feas⟩ :=
          exists_laminar_exchange hC hfeas haccC (hcov.at_vertex v)
        let C' := insert v C \ R
        have hacc'C' : acc' ⊆ C' := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨?_, fun hxR => ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hxacc
            · exact Finset.mem_insert_self x C
            · exact Finset.mem_insert_of_mem (haccC hxacc)
          · have hxCS := hRCacc hxR
            rcases Finset.mem_insert.mp hx with rfl | hxacc
            · exact hvC (Finset.mem_sdiff.mp hxCS).1
            · exact (Finset.mem_sdiff.mp hxCS).2 hxacc
        have hrem' : ∀ u ∈ C' \ acc', u ∈ rest := by
          intro u hu
          obtain ⟨huC', hunot⟩ := Finset.mem_sdiff.mp hu
          have huv : u ≠ v := fun h => hunot (h ▸ Finset.mem_insert_self v acc)
          have hunotacc : u ∉ acc := fun h => hunot (Finset.mem_insert_of_mem h)
          have huins := (Finset.mem_sdiff.mp huC').1
          have huC : u ∈ C := by
            rcases Finset.mem_insert.mp huins with rfl | h
            · exact absurd rfl huv
            · exact h
          rcases List.mem_cons.mp (hrem u (Finset.mem_sdiff.mpr ⟨huC, hunotacc⟩)) with rfl | hr
          · exact absurd rfl huv
          · exact hr
        have hih :=
          totalWeight_le_greedyGMISFrom hcov hw hnd' hsort' hfeas hdisj_acc' hC'feas hacc'C' hrem'
        have hRsub : R ⊆ insert v C :=
          fun x hx => Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (hRCacc hx)).1
        have hC'sum : GMISInstance.totalWeight w C' + GMISInstance.totalWeight w R =
            w v + GMISInstance.totalWeight w C := by
          have h1 : GMISInstance.totalWeight w (insert v C \ R) +
              GMISInstance.totalWeight w R = GMISInstance.totalWeight w (insert v C) := by
            simp only [GMISInstance.totalWeight_eq_sum]
            exact Finset.sum_sdiff hRsub
          rw [GMISInstance.totalWeight_insert w hvC] at h1
          exact h1
        have hRweight : GMISInstance.totalWeight w R ≤ (max Δ 1 : ℝ) * w v := by
          have hstep1 : GMISInstance.totalWeight w R ≤ (R.card : ℝ) * w v := by
            rw [GMISInstance.totalWeight_eq_sum]
            calc ∑ u ∈ R, w u
                ≤ ∑ _u ∈ R, w v := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  have huCacc := hRCacc hu
                  rcases List.mem_cons.mp (hrem u huCacc) with rfl | hr
                  · exact le_rfl
                  · exact hvw u hr
              _ = (R.card : ℝ) * w v := by simp
          have hRmax : (R.card : ℝ) ≤ (max Δ 1 : ℝ) := by
            exact_mod_cast hRcard.trans (le_max_left Δ 1)
          exact hstep1.trans (mul_le_mul_of_nonneg_right hRmax (hw v))
        rw [hacc'_weight] at hih
        rw [hGweight]
        linarith
    · have hvnotC : v ∉ C := by
        intro hvC
        have hfeas : H.IsFeasible (insert v acc) := hC.subset (Finset.insert_subset hvC haccC)
        exact hfeasb ((isFeasibleBool_eq_true_iff H _).mpr hfeas)
      have hrem' : ∀ u ∈ C \ acc, u ∈ rest := by
        intro u hu
        rcases List.mem_cons.mp (hrem u hu) with rfl | hr
        · exact absurd (Finset.mem_sdiff.mp hu).1 hvnotC
        · exact hr
      exact totalWeight_le_greedyGMISFrom hcov hw hnd' hsort' hacc hdisj' hC haccC hrem'

/-- **Remark on Weights** (`main.tex:512-520`): processing vertices in non-increasing order of
nonnegative weight `w` yields a `1 / max Δ 1` (hence `1 / Δ` for `1 ≤ Δ`) approximation to
maximum-weight GMIS under a `Δ`-laminar cover. -/
theorem weightedGreedyGMIS_approx {H : GMISInstance V I} {Δ : ℕ}
    (hcov : H.HasLaminarCover Δ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {order : List V} (hnd : order.Nodup) (hfull : ∀ v : V, v ∈ order)
    (hsort : order.Pairwise (fun u v => w v ≤ w u))
    {C : Finset V} (hC : H.IsFeasible C) :
    GMISInstance.totalWeight w C ≤
      (max Δ 1 : ℝ) * GMISInstance.totalWeight w (greedyGMIS H order) := by
  have h := totalWeight_le_greedyGMISFrom hcov hw hnd hsort H.isFeasible_empty
    (fun _ _ => Finset.notMem_empty _) hC (Finset.empty_subset C)
    (fun u _ => hfull u)
  simpa only [GMISInstance.totalWeight_empty, zero_add, Finset.sdiff_empty, greedyGMIS] using h

omit [DecidableEq V] in
/-- Constructive sorted vertex list in non-increasing order of weight `w : V → ℝ` using
`List.mergeSort`. -/
noncomputable def weightSortedOrder [Fintype V] (w : V → ℝ) : List V := by
  classical
  exact (Finset.univ : Finset V).toList.mergeSort (fun u v => decide (w v ≤ w u))

omit [DecidableEq V] in
theorem weightSortedOrder_nodup [Fintype V] (w : V → ℝ) : (weightSortedOrder w).Nodup := by
  classical
  unfold weightSortedOrder
  exact ((Finset.nodup_toList _).perm (List.mergeSort_perm _ _).symm)

omit [DecidableEq V] in
theorem weightSortedOrder_mem [Fintype V] (w : V → ℝ) (v : V) : v ∈ weightSortedOrder w := by
  classical
  unfold weightSortedOrder
  exact (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))

omit [DecidableEq V] in
theorem weightSortedOrder_pairwise [Fintype V] (w : V → ℝ) :
    (weightSortedOrder w).Pairwise (fun u v => w v ≤ w u) := by
  classical
  unfold weightSortedOrder
  have hpw := List.pairwise_mergeSort (le := fun u v => decide (w v ≤ w u))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (w b) (w a))
    (Finset.univ : Finset V).toList
  exact hpw.imp (fun {a b} h => of_decide_eq_true h)

/-- Weighted greedy algorithm sorting all vertices of `V` in non-increasing weight order. -/
noncomputable def weightedGreedyGMIS [Fintype V] (H : GMISInstance V I) (w : V → ℝ) : Finset V :=
  greedyGMIS H (weightSortedOrder w)

theorem isFeasible_weightedGreedyGMIS [Fintype V] (H : GMISInstance V I) (w : V → ℝ) :
    H.IsFeasible (weightedGreedyGMIS H w) :=
  isFeasible_greedyGMIS H _

theorem weightedGreedyGMIS_ratio [Fintype V] {H : GMISInstance V I} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hcov : H.HasLaminarCover Δ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {C : Finset V} (hC : H.IsFeasible C) :
    (1 / (Δ : ℝ)) * GMISInstance.totalWeight w C ≤
      GMISInstance.totalWeight w (weightedGreedyGMIS H w) := by
  have h := weightedGreedyGMIS_approx hcov hw (weightSortedOrder_nodup w)
    (weightSortedOrder_mem w) (weightSortedOrder_pairwise w) hC
  have hmax : max (Δ : ℝ) 1 = (Δ : ℝ) := max_eq_left (by exact_mod_cast hΔ)
  rw [hmax] at h
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ hΔpos]
  exact h

end GreedyGMIS

/-! ### Reduction from Many-to-One and Many-to-Many CMM to GMIS (`thm:approx-delta-lam`) -/

section CMMToGMIS

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Constraint index type for the edge-hypergraph reduction from `ManyToManyCMM` to `GMISInstance`
(`main.tex:506-510`). -/
inductive CMMConstraintIdx (I : ManyToManyCMM A P) : Type _
  /-- Overall quota `q_p` of platform `p`. -/
  | platformOverall (p : P)
  /-- Class `idx` of platform `p`. -/
  | platformClass (p : P) (idx : Fin (I.platformClasses p).length)
  /-- Overall quota `q_a` of item `a`. -/
  | itemOverall (a : A)
  /-- Class `idx` of item `a`. -/
  | itemClass (a : A) (idx : Fin (I.itemClasses a).length)

noncomputable instance instFintypeCMMConstraintIdx [Fintype A] [Fintype P]
    (I : ManyToManyCMM A P) : Fintype (CMMConstraintIdx I) := by
  classical
  let e : CMMConstraintIdx I ≃
      (P ⊕ (Σ p : P, Fin (I.platformClasses p).length)) ⊕
        (A ⊕ (Σ a : A, Fin (I.itemClasses a).length)) :=
    { toFun := fun
        | .platformOverall p => Sum.inl (Sum.inl p)
        | .platformClass p idx => Sum.inl (Sum.inr ⟨p, idx⟩)
        | .itemOverall a => Sum.inr (Sum.inl a)
        | .itemClass a idx => Sum.inr (Sum.inr ⟨a, idx⟩)
      invFun := fun
        | Sum.inl (Sum.inl p) => .platformOverall p
        | Sum.inl (Sum.inr ⟨p, idx⟩) => .platformClass p idx
        | Sum.inr (Sum.inl a) => .itemOverall a
        | Sum.inr (Sum.inr ⟨a, idx⟩) => .itemClass a idx
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (p | ⟨p, idx⟩) | (a | ⟨a, idx⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Edge-hypergraph reduction (`main.tex:506-510`): every edge `(a, p) ∈ E` becomes a vertex, and
every platform/item overall quota and class constraint becomes a hyperedge. -/
def ManyToManyCMM.toGMIS (I : ManyToManyCMM A P) :
    GMISInstance {e : A × P // e ∈ I.edges} (CMMConstraintIdx I) where
  edge := fun
    | .platformOverall p => I.edges.attach.filter (fun e => e.1.2 = p)
    | .platformClass p idx =>
      I.edges.attach.filter (fun e => e.1.2 = p ∧ e.1.1 ∈ ((I.platformClasses p)[idx]).members)
    | .itemOverall a => I.edges.attach.filter (fun e => e.1.1 = a)
    | .itemClass a idx =>
      I.edges.attach.filter (fun e => e.1.1 = a ∧ e.1.2 ∈ ((I.itemClasses a)[idx]).members)
  quota := fun
    | .platformOverall p => I.platformQuota p
    | .platformClass p idx => ((I.platformClasses p)[idx]).quota
    | .itemOverall a => I.itemQuota a
    | .itemClass a idx => ((I.itemClasses a)[idx]).quota

/-- Lift a subset of edge subtypes to a matching `M ⊆ I.edges`. -/
def edgeSetOfSubtype (I : ManyToManyCMM A P)
    (S : Finset {e : A × P // e ∈ I.edges}) : Finset (A × P) :=
  S.map (Function.Embedding.subtype _)

theorem edgeSetOfSubtype_subset (I : ManyToManyCMM A P)
    (S : Finset {e : A × P // e ∈ I.edges}) :
    edgeSetOfSubtype I S ⊆ I.edges := by
  intro x hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
  exact e.2

theorem card_edgeSetOfSubtype (I : ManyToManyCMM A P)
    (S : Finset {e : A × P // e ∈ I.edges}) :
    (edgeSetOfSubtype I S).card = S.card :=
  Finset.card_map _

theorem mem_edgeSetOfSubtype {I : ManyToManyCMM A P} {S : Finset {e : A × P // e ∈ I.edges}}
    {x : A × P} : x ∈ edgeSetOfSubtype I S ↔ ∃ h : x ∈ I.edges, ⟨x, h⟩ ∈ S := by
  simp [edgeSetOfSubtype]

/-- Exact feasibility equivalence between a Many-to-Many CMM instance and its edge-hypergraph
GMIS reduction (`main.tex:507-510`). -/
theorem ManyToManyCMM.isFeasible_toGMIS_iff (I : ManyToManyCMM A P)
    (S : Finset {e : A × P // e ∈ I.edges}) :
    I.toGMIS.IsFeasible S ↔ I.IsFeasible (edgeSetOfSubtype I S) := by
  let M := edgeSetOfSubtype I S
  have hMsub : M ⊆ I.edges := edgeSetOfSubtype_subset I S
  have hp_card : ∀ p : P,
      (S ∩ I.toGMIS.edge (.platformOverall p)).card =
        (ManyToOneCMM.matchedItems M p).card := by
    intro p
    rw [ManyToOneCMM.card_matchedItems]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨heS, heE⟩ := Finset.mem_inter.mp he
      have hep : e.1.2 = p := (Finset.mem_filter.mp heE).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e, heS, rfl⟩, hep⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro x hx
      obtain ⟨hxM, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨e, heS, rfl⟩ := Finset.mem_map.mp hxM
      exact ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxp⟩⟩, rfl⟩
  have hpc_card : ∀ (p : P) (idx : Fin (I.platformClasses p).length),
      (S ∩ I.toGMIS.edge (.platformClass p idx)).card =
        (ManyToOneCMM.matchedItems M p ∩ ((I.platformClasses p)[idx]).members).card := by
    intro p idx
    refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨heS, heE⟩ := Finset.mem_inter.mp he
      obtain ⟨hep, hea⟩ := (Finset.mem_filter.mp heE).2
      refine Finset.mem_inter.mpr ⟨ManyToOneCMM.mem_matchedItems.mpr ?_, hea⟩
      have hpair : (e.1.1, p) = e.1 := Prod.ext rfl hep.symm
      rw [hpair]
      exact Finset.mem_map.mpr ⟨e, heS, rfl⟩
    · intro e₁ he₁ e₂ he₂ h
      have hp₁ : e₁.1.2 = p := (Finset.mem_filter.mp (Finset.mem_inter.mp he₁).2).2.1
      have hp₂ : e₂.1.2 = p := (Finset.mem_filter.mp (Finset.mem_inter.mp he₂).2).2.1
      exact Subtype.ext (Prod.ext h (hp₁.trans hp₂.symm))
    · intro a ha
      obtain ⟨haM, hac⟩ := Finset.mem_inter.mp ha
      obtain ⟨e, heS, heeq⟩ := Finset.mem_map.mp (ManyToOneCMM.mem_matchedItems.mp haM)
      have heeq' : e.1 = (a, p) := heeq
      refine ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, ?_, ?_⟩⟩, ?_⟩
      · exact congrArg Prod.snd heeq'
      · rw [congrArg Prod.fst heeq']; exact hac
      · exact congrArg Prod.fst heeq'
  have ha_card : ∀ a : A,
      (S ∩ I.toGMIS.edge (.itemOverall a)).card =
        (ManyToOneCMM.matchedPlatforms M a).card := by
    intro a
    rw [ManyToOneCMM.card_matchedPlatforms]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨heS, heE⟩ := Finset.mem_inter.mp he
      have hea : e.1.1 = a := (Finset.mem_filter.mp heE).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e, heS, rfl⟩, hea⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro x hx
      obtain ⟨hxM, hxa⟩ := Finset.mem_filter.mp hx
      obtain ⟨e, heS, rfl⟩ := Finset.mem_map.mp hxM
      exact ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxa⟩⟩, rfl⟩
  have hac_card : ∀ (a : A) (idx : Fin (I.itemClasses a).length),
      (S ∩ I.toGMIS.edge (.itemClass a idx)).card =
        (ManyToOneCMM.matchedPlatforms M a ∩ ((I.itemClasses a)[idx]).members).card := by
    intro a idx
    refine Finset.card_bij (fun e _ => e.1.2) ?_ ?_ ?_
    · intro e he
      obtain ⟨heS, heE⟩ := Finset.mem_inter.mp he
      obtain ⟨hea, hep⟩ := (Finset.mem_filter.mp heE).2
      refine Finset.mem_inter.mpr ⟨ManyToOneCMM.mem_matchedPlatforms.mpr ?_, hep⟩
      have hpair : (a, e.1.2) = e.1 := Prod.ext hea.symm rfl
      rw [hpair]
      exact Finset.mem_map.mpr ⟨e, heS, rfl⟩
    · intro e₁ he₁ e₂ he₂ h
      have ha₁ : e₁.1.1 = a := (Finset.mem_filter.mp (Finset.mem_inter.mp he₁).2).2.1
      have ha₂ : e₂.1.1 = a := (Finset.mem_filter.mp (Finset.mem_inter.mp he₂).2).2.1
      exact Subtype.ext (Prod.ext (ha₁.trans ha₂.symm) h)
    · intro p hp
      obtain ⟨hpM, hpc⟩ := Finset.mem_inter.mp hp
      obtain ⟨e, heS, heeq⟩ := Finset.mem_map.mp (ManyToOneCMM.mem_matchedPlatforms.mp hpM)
      have heeq' : e.1 = (a, p) := heeq
      refine ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, ?_, ?_⟩⟩, ?_⟩
      · exact congrArg Prod.fst heeq'
      · rw [congrArg Prod.snd heeq']; exact hpc
      · exact congrArg Prod.snd heeq'
  rw [GMISInstance.isFeasible_iff, ManyToManyCMM.isFeasible_iff]
  constructor
  · intro hS
    refine ⟨hMsub, fun p => ?_, fun p c hcm => ?_, fun a => ?_, fun a c hcm => ?_⟩
    · rw [← hp_card p]; exact hS (.platformOverall p)
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcm
      have hle := hS (.platformClass p ⟨idx, hidx⟩)
      rw [hpc_card p ⟨idx, hidx⟩] at hle
      exact hle
    · rw [← ha_card a]; exact hS (.itemOverall a)
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcm
      have hle := hS (.itemClass a ⟨idx, hidx⟩)
      rw [hac_card a ⟨idx, hidx⟩] at hle
      exact hle
  · rintro ⟨_, hpq, hpc, haq, hac⟩ i
    cases i with
    | platformOverall p => rw [hp_card p]; exact hpq p
    | platformClass p idx => rw [hpc_card p idx]; exact hpc p _ (List.getElem_mem idx.2)
    | itemOverall a => rw [ha_card a]; exact haq a
    | itemClass a idx => rw [hac_card a idx]; exact hac a _ (List.getElem_mem idx.2)

/-- Lifting a `Δ`-laminar cover (`1 ≤ Δ`) of platform classes in a Many-to-One CMM instance gives
a `(Δ + 1)`-laminar cover of the edge-hypergraph `I.toManyToMany.toGMIS` (`main.tex:506-510`).
The overall platform quota merges into the first laminar family (since every class of `p` lies in
`N(p)`), and the item overall quota `q_a = 1` forms the `(Δ + 1)`-th laminar family. -/
theorem ManyToOneCMM.hasLaminarCover_toGMIS {I : ManyToOneCMM A P} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hcov : ∀ p a, I.HasLaminarCoverAt Δ p a) :
    I.toManyToMany.toGMIS.HasLaminarCover (Δ + 1) := by
  classical
  rw [GMISInstance.hasLaminarCover_iff]
  intro e
  rw [GMISInstance.hasLaminarCoverAt_iff]
  rcases e with ⟨⟨a, p⟩, hap⟩
  obtain ⟨ℱ, hℱcov, hℱlam⟩ := ManyToOneCMM.hasLaminarCoverAt_iff.mp (hcov p a)
  let lift : Fin Δ → Finset (CMMConstraintIdx I.toManyToMany) := fun k =>
    (ℱ k).image (fun idx => CMMConstraintIdx.platformClass p idx)
  let fam : Fin (Δ + 1) → Finset (CMMConstraintIdx I.toManyToMany) := fun k =>
    if h : k.1 < Δ then
      if k.1 = 0 then insert (CMMConstraintIdx.platformOverall p) (lift ⟨k.1, h⟩)
      else lift ⟨k.1, h⟩
    else {CMMConstraintIdx.itemOverall a}
  refine ⟨fam, ?_, ?_⟩
  · intro idx hmem
    cases idx with
    | platformOverall p' =>
      have hp' : p' = p := (Finset.mem_filter.mp hmem).2.symm
      subst hp'
      refine ⟨⟨0, by omega⟩, ?_⟩
      have h0lt : 0 < Δ := hΔ
      simp [fam, h0lt]
    | platformClass p' j =>
      have hp' : p' = p := (Finset.mem_filter.mp hmem).2.1.symm
      subst hp'
      have ha : a ∈ ((I.platformClasses p')[j]).members := (Finset.mem_filter.mp hmem).2.2
      obtain ⟨k, hjk⟩ := hℱcov j ha
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      simp only [fam, k.2, ↓reduceDIte, lift]
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hjk)
      · exact Finset.mem_image_of_mem _ hjk
    | itemOverall a' =>
      have ha' : a' = a := (Finset.mem_filter.mp hmem).2.symm
      subst ha'
      refine ⟨⟨Δ, Nat.lt_succ_self Δ⟩, ?_⟩
      simp [fam]
    | itemClass a' j =>
      exact absurd j.2 (by simp)
  · intro k
    have hlift_lam : ∀ (m : Fin Δ),
        IsLaminarIndexed I.toManyToMany.toGMIS.edge (lift m) := by
      intro m
      refine isLaminarIndexed_of_nestedOrDisjoint fun i₁ hi₁ i₂ hi₂ => ?_
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hi₂
      rcases Finset.nestedOrDisjoint_def.mp
        ((hℱlam m).nestedOrDisjoint hj₁ hj₂) with hsub | hsup | hdisj
      · exact Finset.NestedOrDisjoint.of_subset fun x hx => by
          obtain ⟨hx1, hxp, hxa⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx1, hxp, hsub hxa⟩
      · exact Finset.NestedOrDisjoint.of_superset fun x hx => by
          obtain ⟨hx1, hxp, hxa⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx1, hxp, hsup hxa⟩
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
          Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mp hx₁).2.2 (Finset.mem_filter.mp hx₂).2.2)
    dsimp only [fam]
    split_ifs with hlt hzero
    · refine isLaminarIndexed_of_nestedOrDisjoint fun i₁ hi₁ i₂ hi₂ => ?_
      rcases Finset.mem_insert.mp hi₁ with rfl | hi₁' <;>
        rcases Finset.mem_insert.mp hi₂ with rfl | hi₂'
      · exact Finset.NestedOrDisjoint.of_subset subset_rfl
      · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hi₂'
        exact Finset.NestedOrDisjoint.of_superset fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2.1⟩
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hi₁'
        exact Finset.NestedOrDisjoint.of_subset fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2.1⟩
      · exact (hlift_lam ⟨k.1, hlt⟩).nestedOrDisjoint hi₁' hi₂'
    · exact hlift_lam ⟨k.1, hlt⟩
    · exact isLaminarIndexed_singleton _ _

/-- **Theorem 2 (Many-to-Many weighted and unweighted)** (`\label{thm:approx-delta-lam}`,
`main.tex:291-295, 506-520`): when the classes containing each edge `(a, p)` of a Many-to-Many
CMM instance can be partitioned into `Δ + 1` laminar families, the weighted greedy algorithm
produces a feasible matching of weight at least `1 / (Δ + 1)` times every feasible matching's
weight (and cardinality at least `1 / (Δ + 1)` times `OPT` when all weights are `1`). -/
theorem thm_approx_delta_lam_manyToMany [Fintype A] [Fintype P]
    (I : ManyToManyCMM A P) {Δ : ℕ}
    (hcov : I.toGMIS.HasLaminarCover (Δ + 1))
    (w : A × P → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let w' : {e : A × P // e ∈ I.edges} → ℝ := fun e => w e.1
    let M := edgeSetOfSubtype I (weightedGreedyGMIS I.toGMIS w')
    I.IsFeasible M ∧
      ∀ M' : Finset (A × P), I.IsFeasible M' →
        (1 / ((Δ + 1 : ℕ) : ℝ)) * (∑ e ∈ M', w e) ≤ ∑ e ∈ M, w e := by
  intro w' M
  have hfeas : I.IsFeasible M :=
    (I.isFeasible_toGMIS_iff _).mp (isFeasible_weightedGreedyGMIS I.toGMIS w')
  refine ⟨hfeas, fun M' hM' => ?_⟩
  let S' : Finset {e : A × P // e ∈ I.edges} := M'.subtype (· ∈ I.edges)
  have hS'map : edgeSetOfSubtype I S' = M' := by
    ext x
    simp only [edgeSetOfSubtype, S', Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha,
      fun hx => ⟨x, (ManyToManyCMM.isFeasible_iff.mp hM').1 hx, hx, rfl⟩⟩
  have hS'feas : I.toGMIS.IsFeasible S' :=
    (I.isFeasible_toGMIS_iff S').mpr (hS'map ▸ hM')
  have hratio := weightedGreedyGMIS_ratio (Nat.succ_pos Δ) hcov (fun e => hw e.1) hS'feas
  have hsumM' : GMISInstance.totalWeight w' S' = ∑ e ∈ M', w e := by
    rw [GMISInstance.totalWeight_eq_sum, ← hS'map, edgeSetOfSubtype, Finset.sum_map]
    rfl
  have hsumM : GMISInstance.totalWeight w' (weightedGreedyGMIS I.toGMIS w') = ∑ e ∈ M, w e := by
    rw [GMISInstance.totalWeight_eq_sum,
      show M = edgeSetOfSubtype I (weightedGreedyGMIS I.toGMIS w') from rfl,
      edgeSetOfSubtype, Finset.sum_map]
    rfl
  rw [hsumM', hsumM] at hratio
  exact hratio

/-- **Theorem 2 (Many-to-One, unweighted and weighted)** (`\label{thm:approx-delta-lam}`,
`main.tex:291-295`): when each item belongs to at most `Δ` laminar families of classes per
platform (`1 ≤ Δ`), the greedy algorithm achieves a `1 / (Δ + 1)` approximation for Many-to-One
CMM (both unweighted and weighted). -/
theorem thm_approx_delta_lam_manyToOne [Fintype A] [Fintype P]
    (I : ManyToOneCMM A P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hcov : ∀ p a, I.HasLaminarCoverAt Δ p a)
    (w : A × P → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let w' : {e : A × P // e ∈ I.edges} → ℝ := fun e => w e.1
    let M := edgeSetOfSubtype I.toManyToMany (weightedGreedyGMIS I.toManyToMany.toGMIS w')
    I.IsFeasible M ∧
      ∀ M' : Finset (A × P), I.IsFeasible M' →
        (1 / ((Δ + 1 : ℕ) : ℝ)) * (∑ e ∈ M', w e) ≤ ∑ e ∈ M, w e := by
  have hres := thm_approx_delta_lam_manyToMany I.toManyToMany
    (I.hasLaminarCover_toGMIS hΔ hcov) w hw
  refine ⟨(I.isFeasible_toManyToMany_iff _).mp hres.1,
    fun M' hM' => hres.2 M' ((I.isFeasible_toManyToMany_iff M').mpr hM')⟩

end CMMToGMIS

/-! ### Bounded Average Degree (`thm:approx-avg-degree`, `main.tex:351-356, 601-618`) -/

section BoundedAverageDegree

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]

/-- The set of low-degree vertices for guess `k` (`main.tex:608-609`):
`k · deg(v) ≤ 2 · ∑ u, deg(u)`, equivalent to `deg(v) ≤ (2 / r) · Δ` when `r = k / n`. -/
def lowDegreeVertices (H : GMISInstance V I) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k * H.degree v ≤ 2 * ∑ u : V, H.degree u)

/-- Filter a vertex ordering to elements of `U : Finset V`. -/
def filterOrderToSubtype (order : List V) (U : Finset V) : List {v : V // v ∈ U} :=
  order.filterMap (fun v => if h : v ∈ U then some ⟨v, h⟩ else none)

omit [Fintype V] in
theorem mem_filterOrderToSubtype {order : List V} {U : Finset V} {v : {v : V // v ∈ U}} :
    v ∈ filterOrderToSubtype order U ↔ v.1 ∈ order := by
  simp only [filterOrderToSubtype, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, heq⟩
    split_ifs at heq with haU
    · cases heq; exact ha
  · intro hv
    exact ⟨v.1, hv, by simp [v.2]⟩

/-- Clean computable greedy solution on `H.induce (lowDegreeVertices H k)`. -/
def avgDegreeCandidate (H : GMISInstance V I) (order : List V) (k : ℕ) : Finset V :=
  let U := lowDegreeVertices H k
  (greedyGMIS (H.induce U) (filterOrderToSubtype order U)).map (Function.Embedding.subtype _)

theorem isFeasible_avgDegreeCandidate (H : GMISInstance V I) (order : List V) (k : ℕ) :
    H.IsFeasible (avgDegreeCandidate H order k) :=
  (GMISInstance.isFeasible_induce_iff).mp (isFeasible_greedyGMIS _ _)

/-- The bounded-average-degree algorithm (`main.tex:614-617`): try every guess `k ∈ {1, …, n}`
for `OPT` and pick the candidate of maximum cardinality. -/
def avgDegreeGreedyGMIS (H : GMISInstance V I) (order : List V) : Finset V :=
  (List.range' 1 (Fintype.card V)).foldl
    (fun best k =>
      let cand := avgDegreeCandidate H order k
      if best.card < cand.card then cand else best)
    ∅

omit [Fintype V] [Fintype I] in
private theorem foldl_max_spec {α : Type*} (H : GMISInstance V I) (f : α → Finset V)
    (l : List α) (init : Finset V)
    (hinit : H.IsFeasible init) (hf : ∀ x ∈ l, H.IsFeasible (f x)) :
    let res := l.foldl (fun best k => if best.card < (f k).card then f k else best) init
    H.IsFeasible res ∧ init.card ≤ res.card ∧ ∀ x ∈ l, (f x).card ≤ res.card := by
  induction l generalizing init with
  | nil =>
    exact ⟨hinit, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    have ha : H.IsFeasible (f a) := hf a List.mem_cons_self
    have hrest : ∀ x ∈ rest, H.IsFeasible (f x) := fun x hx => hf x (List.mem_cons_of_mem a hx)
    split_ifs with hlt
    · obtain ⟨hfeas, hle, hall⟩ := ih (f a) ha hrest
      refine ⟨hfeas, (Nat.le_of_lt hlt).trans hle, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact hall x hx'
    · obtain ⟨hfeas, hle, hall⟩ := ih init hinit hrest
      refine ⟨hfeas, hle, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (Nat.le_of_not_lt hlt).trans hle
      · exact hall x hx'

theorem isFeasible_avgDegreeGreedyGMIS (H : GMISInstance V I) (order : List V) :
    H.IsFeasible (avgDegreeGreedyGMIS H order) :=
  (foldl_max_spec H (avgDegreeCandidate H order) (List.range' 1 (Fintype.card V)) ∅
    H.isFeasible_empty (fun k _ => isFeasible_avgDegreeCandidate H order k)).1

theorem card_avgDegreeCandidate_le (H : GMISInstance V I) (order : List V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (avgDegreeCandidate H order k).card ≤ (avgDegreeGreedyGMIS H order).card := by
  have hmem : k ∈ List.range' 1 (Fintype.card V) := by
    rw [List.mem_range']
    exact ⟨k - 1, by omega, by omega⟩
  exact (foldl_max_spec H (avgDegreeCandidate H order) (List.range' 1 (Fintype.card V)) ∅
    H.isFeasible_empty (fun j _ => isFeasible_avgDegreeCandidate H order j)).2.2 k hmem

/-- **Counterexample to the unguarded literal bound of Theorem 5**
(`\label{thm:approx-avg-degree}`, `main.tex:351-354`): on a 10-vertex hypergraph with a single
hyperedge `{0}` of quota `1` (positive integer quota `f(e) = 1`), the average degree is
`Δ = 1 / 10`, `OPT = 10`, `r = OPT / n = 1`, and `(r / (4 * Δ)) * OPT = 25 > 10 = OPT`, so NO
feasible set can have size at least `(r / (4 * Δ)) * OPT`. -/
theorem thm_approx_avg_degree_counterexample :
    ∃ (H : GMISInstance (Fin 10) (Fin 1)),
      (∀ i, 0 < H.quota i) ∧
      let Δ : ℝ := (∑ v : Fin 10, (H.degree v : ℝ)) / 10
      let r : ℝ := (H.optCard : ℝ) / 10
      0 < Δ ∧
      ∀ S : Finset (Fin 10), H.IsFeasible S →
        ((S.card : ℝ) < (r / (4 * Δ)) * (H.optCard : ℝ)) := by
  let H : GMISInstance (Fin 10) (Fin 1) :=
    { edge := fun _ => {0}
      quota := fun _ => 1 }
  have hdeg0 : H.degree 0 = 1 := by
    rw [GMISInstance.degree_eq_card_incidentEdges]
    have heq : H.incidentEdges 0 = Finset.univ := by
      ext i
      simp [GMISInstance.mem_incidentEdges, H, Fin.eq_zero]
    rw [heq]; simp
  have hdegne : ∀ v : Fin 10, v ≠ 0 → H.degree v = 0 := by
    intro v hv
    rw [GMISInstance.degree_eq_card_incidentEdges]
    have heq : H.incidentEdges v = ∅ := by
      ext i
      simp [GMISInstance.mem_incidentEdges, H, hv]
    rw [heq]; simp
  have hsum : ∑ v : Fin 10, (H.degree v : ℝ) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hdeg0]
    · intro b _ hb; simp [hdegne b hb]
    · intro h; exact absurd (Finset.mem_univ 0) h
  refine ⟨H, fun _ => Nat.one_pos, ?_, ?_⟩
  · rw [hsum]
    norm_num
  · intro S _hS
    have hopt : H.optCard = 10 := by
      refine le_antisymm ?_ ?_
      · obtain ⟨T, _, hT⟩ := H.exists_isFeasible_card_eq_optCard
        rw [← hT]
        exact (Finset.card_le_univ T).trans (by simp)
      · have hall : H.IsFeasible Finset.univ := by
          rw [GMISInstance.isFeasible_iff]
          intro i
          simp [H]
        simpa using H.card_le_optCard hall
    have hScard_nat : S.card ≤ 10 := (Finset.card_le_univ S).trans (by simp)
    rw [hsum, hopt]
    have hScard : (S.card : ℝ) ≤ 10 := by exact_mod_cast hScard_nat
    norm_num
    omega

/-- **Theorem 5 (Sharp bounded-average-degree approximation)** (`\label{thm:approx-avg-degree}`,
`main.tex:351-354, 607-618`): if `n = |V| ≥ 1`, `Δ > 0` is an upper bound on the average vertex
degree `(1 / n) ∑ v, deg(v) ≤ Δ`, and `r = OPT / n`, then `avgDegreeGreedyGMIS` achieves
unconditionally `|ALG| ≥ min (1 / 2) (r / (4 Δ)) · OPT`, and hence `|ALG| ≥ (r / (4 Δ)) · OPT`
whenever `r / 2 ≤ Δ` (in particular whenever `1 / 2 ≤ Δ`). -/
theorem thm_approx_avg_degree (H : GMISInstance V I) {order : List V}
    (hcov : ∀ v : V, v ∈ order)
    {Δ : ℝ} (hΔpos : 0 < Δ)
    (havg : (∑ v : V, (H.degree v : ℝ)) ≤ (Fintype.card V : ℝ) * Δ) :
    let r : ℝ := (H.optCard : ℝ) / (Fintype.card V : ℝ)
    H.IsFeasible (avgDegreeGreedyGMIS H order) ∧
      min (1 / 2 : ℝ) (r / (4 * Δ)) * (H.optCard : ℝ) ≤
        ((avgDegreeGreedyGMIS H order).card : ℝ) := by
  refine ⟨isFeasible_avgDegreeGreedyGMIS H order, ?_⟩
  by_cases hopt0 : H.optCard = 0
  · simp [hopt0]
  have hopt_pos : 1 ≤ H.optCard := Nat.pos_of_ne_zero hopt0
  obtain ⟨OPT, hOPTfeas, hOPTcard⟩ := H.exists_isFeasible_card_eq_optCard
  have hopt_le_n : H.optCard ≤ Fintype.card V := by
    rw [← hOPTcard]
    exact Finset.card_le_univ OPT
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero hopt0) hopt_le_n
  set k := H.optCard
  set S_sum := ∑ u : V, H.degree u
  set U := lowDegreeVertices H k
  set High := Finset.univ \ U
  -- Step 1: Markov bound on high-degree vertices: 2 * |High| ≤ k
  have hhigh_bound : 2 * High.card ≤ k := by
    have hgt : ∀ v ∈ High, 2 * S_sum < k * H.degree v := by
      intro v hv
      have hvnotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
      simp only [U, lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        at hvnotU
      exact hvnotU
    by_cases hHne : High.Nonempty
    · have hsum_lt : High.card * (2 * S_sum) < k * (∑ v ∈ High, H.degree v) := by
        calc High.card * (2 * S_sum)
            = ∑ _v ∈ High, (2 * S_sum) := by simp
          _ < ∑ v ∈ High, k * H.degree v := Finset.sum_lt_sum_of_nonempty hHne hgt
          _ = k * ∑ v ∈ High, H.degree v := by rw [Finset.mul_sum]
      have hsub : ∑ v ∈ High, H.degree v ≤ S_sum :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hmul : k * ∑ v ∈ High, H.degree v ≤ k * S_sum := Nat.mul_le_mul_left k hsub
      have hlt2 : High.card * (2 * S_sum) < k * S_sum := lt_of_lt_of_le hsum_lt hmul
      have hSpos : 0 < S_sum := by
        by_contra h0
        have hS0 : S_sum = 0 := Nat.eq_zero_of_not_pos h0
        simp [hS0] at hlt2
      have h2Hlt : 2 * High.card < k := by
        nlinarith
      omega
    · have hH0 : High = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHne
      simp [hH0]
  -- Step 2: OPT restricted to U has size ≥ OPT / 2
  let OPT_U : Finset {v : V // v ∈ U} := OPT.subtype (· ∈ U)
  have hOPT_U_map : OPT_U.map (Function.Embedding.subtype _) = OPT ∩ U := by
    ext x
    simp only [OPT_U, Finset.mem_map, Finset.mem_subtype, Finset.mem_inter,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨a, haU, haO, h⟩ => h ▸ ⟨haO, haU⟩, fun ⟨haO, haU⟩ => ⟨x, haU, haO, rfl⟩⟩
  have hOPT_U_feas : (H.induce U).IsFeasible OPT_U := by
    rw [GMISInstance.isFeasible_induce_iff, hOPT_U_map]
    exact hOPTfeas.subset Finset.inter_subset_left
  have hOPT_U_card : k ≤ 2 * OPT_U.card := by
    have hsplit : (OPT ∩ U).card + (OPT \ U).card = OPT.card :=
      Finset.card_inter_add_card_sdiff OPT U
    have hsdiff_sub : OPT \ U ⊆ High := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    have hsdiff_le : (OPT \ U).card ≤ High.card := Finset.card_le_card hsdiff_sub
    have hmap_card : OPT_U.card = (OPT ∩ U).card := by
      rw [← hOPT_U_map, Finset.card_map]
    omega
  -- Step 3: Max degree on H.induce U is at most D := (2 * S_sum) / k
  let D : ℕ := (2 * S_sum) / k
  have hdegU : ∀ v : {v : V // v ∈ U}, (H.induce U).degree v ≤ D := by
    intro v
    rw [GMISInstance.degree_induce]
    have hvU : k * H.degree v.1 ≤ 2 * S_sum := (Finset.mem_filter.mp v.2).2
    exact (Nat.le_div_iff_mul_le hopt_pos).mpr (by rwa [Nat.mul_comm])
  -- Step 4: Greedy on H.induce U gives OPT_U.card ≤ max D 1 * cand.card
  have hfilt_cov : ∀ v : {v : V // v ∈ U}, v ∈ filterOrderToSubtype order U :=
    fun v => mem_filterOrderToSubtype.mpr (hcov v.1)
  have hgreedy := card_le_max_mul_of_isMaximal
    (isMaximal_greedyGMIS (H.induce U) hfilt_cov)
    ((H.induce U).hasLaminarCover_of_forall_degree_le hdegU)
    hOPT_U_feas
  have hcand_card : (avgDegreeCandidate H order k).card =
      (greedyGMIS (H.induce U) (filterOrderToSubtype order U)).card := by
    change ((greedyGMIS (H.induce U) (filterOrderToSubtype order U)).map
      (Function.Embedding.subtype _)).card = _
    exact Finset.card_map _
  have halg_ge : (avgDegreeCandidate H order k).card ≤ (avgDegreeGreedyGMIS H order).card :=
    card_avgDegreeCandidate_le H order hopt_pos hopt_le_n
  have hcomb : k ≤ 2 * max D 1 * (avgDegreeGreedyGMIS H order).card := by
    have h1 : OPT_U.card ≤ max D 1 * (avgDegreeGreedyGMIS H order).card := by
      rw [← hcand_card] at hgreedy
      exact hgreedy.trans (Nat.mul_le_mul_left _ halg_ge)
    calc k ≤ 2 * OPT_U.card := hOPT_U_card
      _ ≤ 2 * (max D 1 * (avgDegreeGreedyGMIS H order).card) := Nat.mul_le_mul_left 2 h1
      _ = 2 * max D 1 * (avgDegreeGreedyGMIS H order).card := (Nat.mul_assoc _ _ _).symm
  -- Step 5: Split on D = 0 vs 1 ≤ D
  have hcombR : (k : ℝ) ≤ 2 * (max D 1 : ℝ) * ((avgDegreeGreedyGMIS H order).card : ℝ) := by
    exact_mod_cast hcomb
  by_cases hD0 : D = 0
  · have hmax1 : (max D 1 : ℝ) = 1 := by simp [hD0]
    rw [hmax1] at hcombR
    have hmin_le : min (1 / 2 : ℝ) ((k : ℝ) / (Fintype.card V : ℝ) / (4 * Δ)) ≤ 1 / 2 :=
      min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hmin_le (Nat.cast_nonneg k)
    linarith
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hmaxD : (max D 1 : ℝ) = (D : ℝ) := by exact_mod_cast Nat.max_eq_left hD1
    rw [hmaxD] at hcombR
    have hDk : (D : ℝ) * (k : ℝ) ≤ 2 * (S_sum : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 * S_sum) k
    have hSsumR : (S_sum : ℝ) ≤ (Fintype.card V : ℝ) * Δ := by
      simpa only [S_sum, Nat.cast_sum] using havg
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hopt_pos
    have hD_le : (D : ℝ) ≤ 2 * ((Fintype.card V : ℝ) * Δ) / (k : ℝ) :=
      (le_div_iff₀ hkposR).mpr (by linarith)
    have hstep : (k : ℝ) ≤ 2 * (2 * ((Fintype.card V : ℝ) * Δ) / (k : ℝ)) *
        ((avgDegreeGreedyGMIS H order).card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hD_le
        (Nat.cast_nonneg (avgDegreeGreedyGMIS H order).card)
      linarith
    have htarget : ((k : ℝ) / (Fintype.card V : ℝ) / (4 * Δ)) * (k : ℝ) ≤
        ((avgDegreeGreedyGMIS H order).card : ℝ) := by
      have hden : 0 < (Fintype.card V : ℝ) * (4 * Δ) := mul_pos hn_pos (by positivity)
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ hden]
      have hstep2 := mul_le_mul_of_nonneg_left hstep hkposR.le
      have hcancel : (k : ℝ) * (2 * (2 * ((Fintype.card V : ℝ) * Δ) / (k : ℝ)) *
          ((avgDegreeGreedyGMIS H order).card : ℝ)) =
          ((avgDegreeGreedyGMIS H order).card : ℝ) * ((Fintype.card V : ℝ) * (4 * Δ)) := by
        field_simp [hkposR.ne']; ring
      linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)).trans htarget

/-- Corollary of Theorem 5 when `r / 2 ≤ Δ` (in particular whenever `1 / 2 ≤ Δ`, such as any
hypergraph with average degree `≥ 1`): the literal paper bound `(r / (4 Δ)) · OPT ≤ |ALG|` holds. -/
theorem thm_approx_avg_degree_of_ge_half_r (H : GMISInstance V I) {order : List V}
    (hcov : ∀ v : V, v ∈ order)
    {Δ : ℝ} (hΔpos : 0 < Δ)
    (havg : (∑ v : V, (H.degree v : ℝ)) ≤ (Fintype.card V : ℝ) * Δ)
    (hregime : (H.optCard : ℝ) / (Fintype.card V : ℝ) / 2 ≤ Δ) :
    let r : ℝ := (H.optCard : ℝ) / (Fintype.card V : ℝ)
    (r / (4 * Δ)) * (H.optCard : ℝ) ≤ ((avgDegreeGreedyGMIS H order).card : ℝ) := by
  have hmain := (thm_approx_avg_degree H hcov hΔpos havg).2
  have hle : (H.optCard : ℝ) / (Fintype.card V : ℝ) / (4 * Δ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Δ)]
    linarith
  simpa only [min_eq_right hle] using hmain

end BoundedAverageDegree

/-! ### Implications: Fair Ranking (`main.tex:357-388`) and Simultaneous Matchings (`393-397`) -/

section Implications

/-- An instance of the fair ranking problem (`main.tex:369`): choose and rank at most `n` items
from `m` items (`Fin m`), with utility `weight i j ≥ 0` for placing item `i` at rank `j : Fin n`,
properties `prop : P → Finset (Fin m)`, and upper quotas `upperQuota p k` on the number of items
with property `p` in the top `k + 1` positions `{0, …, k}`. -/
@[ext]
structure FairRankingInstance (m n : ℕ) (P : Type*) where
  /-- Utility `W_{i,j}` of placing item `i` at rank `j`. -/
  weight : Fin m → Fin n → ℝ
  /-- Set of items having property `p`. -/
  prop : P → Finset (Fin m)
  /-- Upper bound `U_k^p` on items with property `p` in the top `k + 1` ranks. -/
  upperQuota : P → Fin n → ℕ

namespace FairRankingInstance

variable {m n : ℕ} {P : Type*}

/-- Feasibility of a partial ranking `R : Finset (Fin m × Fin n)` (`main.tex:369-386`): each item
is ranked at most once, each position holds at most one item, and every prefix quota `U_k^p` is
respected with zero violation. -/
def IsFeasible (F : FairRankingInstance m n P) (R : Finset (Fin m × Fin n)) : Prop :=
  (∀ i : Fin m, (R.filter (·.1 = i)).card ≤ 1) ∧
  (∀ j : Fin n, (R.filter (·.2 = j)).card ≤ 1) ∧
  (∀ p : P, ∀ k : Fin n,
    (R.filter (fun x => x.1 ∈ F.prop p ∧ x.2 ≤ k)).card ≤ F.upperQuota p k)

/-- Characterization of `FairRankingInstance.IsFeasible`. -/
theorem isFeasible_iff {F : FairRankingInstance m n P} {R : Finset (Fin m × Fin n)} :
    F.IsFeasible R ↔
      (∀ i : Fin m, (R.filter (·.1 = i)).card ≤ 1) ∧
      (∀ j : Fin n, (R.filter (·.2 = j)).card ≤ 1) ∧
      (∀ p : P, ∀ k : Fin n,
        (R.filter (fun x => x.1 ∈ F.prop p ∧ x.2 ≤ k)).card ≤ F.upperQuota p k) := by
  rfl

/-- Constraint index for the single-platform CMM / GMIS reduction of Fair Ranking
(`main.tex:371-387`). -/
inductive ConstraintIdx (m n : ℕ) (P : Type*) : Type _
  | itemUniq (i : Fin m)
  | rankUniq (j : Fin n)
  | propPrefix (p : P) (k : Fin n)

noncomputable instance instFintypeConstraintIdx [Fintype P] :
    Fintype (ConstraintIdx m n P) := by
  let e : ConstraintIdx m n P ≃ (Fin m ⊕ Fin n) ⊕ (P × Fin n) :=
    { toFun := fun
        | .itemUniq i => Sum.inl (Sum.inl i)
        | .rankUniq j => Sum.inl (Sum.inr j)
        | .propPrefix p k => Sum.inr (p, k)
      invFun := fun
        | Sum.inl (Sum.inl i) => .itemUniq i
        | Sum.inl (Sum.inr j) => .rankUniq j
        | Sum.inr (p, k) => .propPrefix p k
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with (i | j) | ⟨p, k⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Reduction from Fair Ranking to single-platform CMM / GMIS (`main.tex:371-387`). -/
def toGMIS (F : FairRankingInstance m n P) :
    GMISInstance (Fin m × Fin n) (ConstraintIdx m n P) where
  edge := fun
    | .itemUniq i => Finset.univ.filter (·.1 = i)
    | .rankUniq j => Finset.univ.filter (·.2 = j)
    | .propPrefix p k => Finset.univ.filter (fun x => x.1 ∈ F.prop p ∧ x.2 ≤ k)
  quota := fun
    | .itemUniq _ => 1
    | .rankUniq _ => 1
    | .propPrefix p k => F.upperQuota p k

/-- Exact feasibility equivalence for the Fair Ranking reduction (`main.tex:371-387`). -/
theorem isFeasible_toGMIS_iff (F : FairRankingInstance m n P) (R : Finset (Fin m × Fin n)) :
    F.toGMIS.IsFeasible R ↔ F.IsFeasible R := by
  have hfilt : ∀ (q : Fin m × Fin n → Prop) [DecidablePred q],
      R ∩ Finset.univ.filter q = R.filter q := fun q _ => by ext x; simp
  rw [GMISInstance.isFeasible_iff]
  refine ⟨fun h => ⟨fun i => by simpa only [toGMIS, hfilt] using h (.itemUniq i),
    fun j => by simpa only [toGMIS, hfilt] using h (.rankUniq j),
    fun p k => by simpa only [toGMIS, hfilt] using h (.propPrefix p k)⟩, ?_⟩
  rintro ⟨hi, hj, hp⟩ (i | j | ⟨p, k⟩)
  · simpa only [toGMIS, hfilt] using hi i
  · simpa only [toGMIS, hfilt] using hj j
  · simpa only [toGMIS, hfilt] using hp p k

/-- When each item belongs to at most `Δ` properties, every pair `(i, j)` in the Fair Ranking
reduction belongs to at most `Δ + 2` laminar families (`main.tex:388`). -/
theorem hasLaminarCover_toGMIS [Fintype P] (F : FairRankingInstance m n P) {Δ : ℕ}
    (hprop : ∀ i : Fin m, (Finset.univ.filter (fun p : P => i ∈ F.prop p)).card ≤ Δ) :
    F.toGMIS.HasLaminarCover (Δ + 2) := by
  classical
  rw [GMISInstance.hasLaminarCover_iff]
  intro ⟨i, j⟩
  rw [GMISInstance.hasLaminarCoverAt_iff]
  let propsI := (Finset.univ.filter (fun p : P => i ∈ F.prop p)).toList
  have hlen : propsI.length ≤ Δ := by
    simpa only [propsI, Finset.length_toList] using hprop i
  let fam : Fin (Δ + 2) → Finset (ConstraintIdx m n P) := fun t =>
    if h0 : t.1 = 0 then {ConstraintIdx.itemUniq i}
    else if h1 : t.1 = 1 then {ConstraintIdx.rankUniq j}
    else if hlt : t.1 - 2 < propsI.length then
      Finset.univ.image (fun k : Fin n => ConstraintIdx.propPrefix propsI[t.1 - 2] k)
    else ∅
  refine ⟨fam, ?_, ?_⟩
  · intro idx hmem
    cases idx with
    | itemUniq i' =>
      have hi : i' = i := (Finset.mem_filter.mp hmem).2.symm
      subst hi
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp [fam]
    | rankUniq j' =>
      have hj : j' = j := (Finset.mem_filter.mp hmem).2.symm
      subst hj
      refine ⟨⟨1, by omega⟩, ?_⟩
      simp [fam]
    | propPrefix p k =>
      have hip : i ∈ F.prop p := (Finset.mem_filter.mp hmem).2.1
      have hpL : p ∈ propsI :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩)
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hpL
      refine ⟨⟨r + 2, by omega⟩, ?_⟩
      have hne0 : r + 2 ≠ 0 := by omega
      have hne1 : r + 2 ≠ 1 := by omega
      have hsub : r + 2 - 2 = r := by omega
      simp only [fam, hne0, hne1, ↓reduceDIte, hsub, hr]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · intro t
    dsimp only [fam]
    split_ifs with h0 h1 hlt
    · exact isLaminarIndexed_singleton _ _
    · exact isLaminarIndexed_singleton _ _
    · refine isLaminarIndexed_of_nestedOrDisjoint fun x hx y hy => ?_
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy
      rcases le_total k₁ k₂ with hle | hle
      · exact Finset.NestedOrDisjoint.of_subset fun z hz => by
          obtain ⟨hz1, hzp, hzk⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz1, hzp, hzk.trans hle⟩
      · exact Finset.NestedOrDisjoint.of_superset fun z hz => by
          obtain ⟨hz1, hzp, hzk⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz1, hzp, hzk.trans hle⟩
    · exact isLaminarIndexed_empty _

/-- **Fair Ranking `1 / (Δ + 2)`-approximation without quota violation** (`main.tex:360-388`):
if every item belongs to at most `Δ` properties and weights are nonnegative, weighted greedy on
`F.toGMIS` outputs a feasible partial ranking achieving at least `1 / (Δ + 2)` of the optimal
utility without violating any prefix fairness quota. -/
theorem fairRanking_approx [Fintype P] (F : FairRankingInstance m n P) {Δ : ℕ}
    (hprop : ∀ i : Fin m, (Finset.univ.filter (fun p : P => i ∈ F.prop p)).card ≤ Δ)
    (hw : ∀ i j, 0 ≤ F.weight i j) :
    let w : Fin m × Fin n → ℝ := fun x => F.weight x.1 x.2
    let R := weightedGreedyGMIS F.toGMIS w
    F.IsFeasible R ∧
      ∀ R' : Finset (Fin m × Fin n), F.IsFeasible R' →
        (1 / ((Δ + 2 : ℕ) : ℝ)) * (∑ x ∈ R', F.weight x.1 x.2) ≤
          ∑ x ∈ R, F.weight x.1 x.2 := by
  intro w R
  refine ⟨(F.isFeasible_toGMIS_iff R).mp (isFeasible_weightedGreedyGMIS F.toGMIS w),
    fun R' hR' => ?_⟩
  have h := weightedGreedyGMIS_ratio (by omega : 1 ≤ Δ + 2)
    (F.hasLaminarCover_toGMIS hprop) (fun x => hw x.1 x.2) ((F.isFeasible_toGMIS_iff R').mpr hR')
  simpa only [GMISInstance.totalWeight_eq_sum] using h

end FairRankingInstance

/-- An instance of the Simultaneous Matchings problem (`main.tex:393-397`): a bipartite graph
`G = (X ∪ D, E)` and a collection `ℱ` of subsets of `X`. -/
@[ext]
structure SimultaneousMatchingInstance (X D : Type*) [DecidableEq X] [DecidableEq D] where
  /-- Bipartite edges `E ⊆ X × D`. -/
  edges : Finset (X × D)
  /-- Family `ℱ` of subsets of `X` on each of which the solution must restrict to a matching. -/
  families : List (Finset X)

namespace SimultaneousMatchingInstance

variable {X D : Type*} [DecidableEq X] [DecidableEq D]

/-- Feasibility in Simultaneous Matchings (`main.tex:396`): `M ⊆ E` such that for every `C ∈ ℱ`,
`M ∩ (C × D)` is a matching (every `x ∈ C` has degree `≤ 1` and every `d ∈ D` has `≤ 1` neighbor
in `C`). -/
def IsFeasible (S : SimultaneousMatchingInstance X D) (M : Finset (X × D)) : Prop :=
  M ⊆ S.edges ∧
  ∀ C ∈ S.families,
    (∀ x ∈ C, (ManyToOneCMM.matchedPlatforms M x).card ≤ 1) ∧
    (∀ d : D, (ManyToOneCMM.matchedItems M d ∩ C).card ≤ 1)

/-- Characterization of `SimultaneousMatchingInstance.IsFeasible`. -/
theorem isFeasible_iff {S : SimultaneousMatchingInstance X D} {M : Finset (X × D)} :
    S.IsFeasible M ↔
      M ⊆ S.edges ∧
      ∀ C ∈ S.families,
        (∀ x ∈ C, (ManyToOneCMM.matchedPlatforms M x).card ≤ 1) ∧
        (∀ d : D, (ManyToOneCMM.matchedItems M d ∩ C).card ≤ 1) := by
  rfl

/-- Reduction from Simultaneous Matchings to Many-to-One CMM (`main.tex:396-397`): each `d ∈ D`
gets classes `C ∩ N(d)` of quota `1` for every `C ∈ ℱ`, and overall quota `|N(d)|`. -/
def toManyToOneCMM (S : SimultaneousMatchingInstance X D) : ManyToOneCMM X D where
  edges := S.edges
  platformQuota d := ((S.edges.filter (·.2 = d)).image Prod.fst).card
  platformClasses d :=
    S.families.map (fun C => ⟨C ∩ (S.edges.filter (·.2 = d)).image Prod.fst, 1⟩)
  platformClasses_subset d c hcm := by
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hcm
    exact Finset.inter_subset_right

/-- Exact correspondence between Simultaneous Matchings and Many-to-One CMM (`main.tex:396-397`)
when `ℱ` covers the left endpoints of `E`. -/
theorem simultaneousMatching_isFeasible_iff (S : SimultaneousMatchingInstance X D)
    (hcover : ∀ e ∈ S.edges, ∃ C ∈ S.families, e.1 ∈ C) (M : Finset (X × D)) :
    S.toManyToOneCMM.IsFeasible M ↔ S.IsFeasible M := by
  rw [ManyToOneCMM.isFeasible_iff]
  constructor
  · rintro ⟨hsub, hmo, _, hcls⟩
    refine ⟨hsub, fun C hC => ⟨fun x _ => hmo x, fun d => ?_⟩⟩
    have hq := hcls d _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
    have heq : ManyToOneCMM.matchedItems M d ∩
        (C ∩ (S.edges.filter (·.2 = d)).image Prod.fst) =
        ManyToOneCMM.matchedItems M d ∩ C := by
      ext x
      simp only [Finset.mem_inter, ManyToOneCMM.mem_matchedItems, Finset.mem_image,
        Finset.mem_filter, Prod.exists]
      exact ⟨fun ⟨hxM, hxC, _⟩ => ⟨hxM, hxC⟩,
        fun ⟨hxM, hxC⟩ => ⟨hxM, hxC, x, d, ⟨hsub hxM, rfl⟩, rfl⟩⟩
    simpa only [heq] using hq
  · rintro ⟨hsub, hfam⟩
    refine ⟨hsub, fun x => ?_, fun d => ?_, fun d c hcm => ?_⟩
    · by_cases hne : (ManyToOneCMM.matchedPlatforms M x).Nonempty
      · obtain ⟨d, hd⟩ := hne
        obtain ⟨C, hC, hxC⟩ := hcover (x, d) (hsub (ManyToOneCMM.mem_matchedPlatforms.mp hd))
        exact (hfam C hC).1 x hxC
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    · exact Finset.card_le_card (ManyToOneCMM.matchedItems_subset_image hsub d)
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hcm
      exact (Finset.card_le_card
        (Finset.inter_subset_inter_left Finset.inter_subset_left)).trans ((hfam C hC).2 d)

end SimultaneousMatchingInstance

end Implications

end Papers.arxiv_2105_09522
