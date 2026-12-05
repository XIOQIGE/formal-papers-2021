module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.Preliminaries
public import Papers.arxiv_2109_06958.SingleTour

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Lower Bounds for Single- and Multiple-Depot Metric CVRP

This module proves Theorem `thm:new-lower-bound` from Section 4.1 of Mathieu and Zhou
(`arXiv:2109.06958`), its multiple-depot generalization from Section 4.4, and the deterministic
Bompadre–Dror–Orlin Lemmas 8 and 10 used in Section 4.4.

## Main results

- `refine_multiDepotCVRPSolution` and `exists_optimal_multiDepotCVRPSolution`: canonical
  partitioning multiple-depot CVRP solutions and attainment of the optimum.
- `merge_small_multiDepotRoutes`: tour-combining reduction yielding `≤ 2 * |V| / k + |S|` routes.
- `multiDepot_new_lower_bound_quantitative` and `new_lower_bound_quantitative`: finite-threshold
  quantitative strengthening of `OPT ≥ rad` in any metric space.
- `new_lower_bound` (`thm:new-lower-bound`) and `multiDepot_new_lower_bound`: asymptotic
  `k = ω(1)` forms for single and multiple depots.
- `multiDepot_itpCost_le` (BDO Lemma 8) and `multiDepot_tspCost_le_opt_add` (BDO Lemma 10).
-/

public section

namespace Papers.arxiv_2109_06958

open Filter Topology

section MultiDepotAndNewLowerBound

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- Canonical partitioning multiple-depot CVRP solution: every route is nonempty, duplicate-free,
visits at most `k` customers from `V` starting from a depot in `S`, and customer lists are pairwise
disjoint and cover `V`. -/
def IsPartitionMultiDepotCVRPSolution (S : Finset X) (k : ℕ) (V : Finset X)
    (routes : List (MultiDepotRoute X)) : Prop :=
  IsMultiDepotCVRPSolution S k V routes ∧
  (∀ r ∈ routes, r.customers ≠ [] ∧ r.customers.Nodup) ∧
  (routes.map MultiDepotRoute.customers).flatten.Nodup

private def refineMDGo : List (MultiDepotRoute X) → Finset X → List (MultiDepotRoute X)
  | [], _ => []
  | r :: rs, seen =>
    let c' := (r.customers.filter (fun x ↦ decide (x ∉ seen))).dedup
    if c' = [] then refineMDGo rs seen
    else ⟨r.depot, c'⟩ :: refineMDGo rs (seen ∪ c'.toFinset)

omit [DecidableEq X] in
/-- Any feasible multiple-depot CVRP solution can be refined into a canonical partitioning solution
without increasing cost. -/
theorem refine_multiDepotCVRPSolution {S : Finset X} {k : ℕ} {V : Finset X}
    {routes : List (MultiDepotRoute X)} (hsol : IsMultiDepotCVRPSolution S k V routes) :
    ∃ routes', IsPartitionMultiDepotCVRPSolution S k V routes' ∧
      multiDepotCvrpCost routes' ≤ multiDepotCvrpCost routes := by
  classical
  rw [isMultiDepotCVRPSolution_iff] at hsol
  have hgo : ∀ (rs : List (MultiDepotRoute X)) (seen : Finset X),
      (∀ r' ∈ refineMDGo rs seen,
        ∃ r ∈ rs, r'.depot = r.depot ∧ List.Sublist r'.customers r.customers) ∧
      (∀ r' ∈ refineMDGo rs seen, r'.customers ≠ [] ∧ r'.customers.Nodup) ∧
      ((refineMDGo rs seen).map MultiDepotRoute.customers).flatten.Nodup ∧
      (∀ x ∈ ((refineMDGo rs seen).map MultiDepotRoute.customers).flatten, x ∉ seen) ∧
      (∀ x, x ∈ ((refineMDGo rs seen).map MultiDepotRoute.customers).flatten ↔
        x ∉ seen ∧ ∃ r ∈ rs, x ∈ r.customers) ∧
      multiDepotCvrpCost (refineMDGo rs seen) ≤ multiDepotCvrpCost rs := by
    intro rs
    induction rs with
    | nil => intro seen; simp [refineMDGo]
    | cons r rs ih =>
      intro seen
      unfold refineMDGo
      set c' := (r.customers.filter (fun x ↦ decide (x ∉ seen))).dedup
      have hc'_sub : List.Sublist c' r.customers := (List.dedup_sublist _).trans List.filter_sublist
      have hc'_nodup : c'.Nodup := List.nodup_dedup _
      have hc'_mem : ∀ x, x ∈ c' ↔ x ∈ r.customers ∧ x ∉ seen := by
        intro x; simp [c', List.mem_dedup, List.mem_filter]
      by_cases hne : c' = []
      · simp only [hne, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih seen
        refine ⟨fun u hu ↦ ?_, h2, h3, h4, ?_, ?_⟩
        · obtain ⟨w, hw, hd, hs⟩ := h1 u hu
          exact ⟨w, List.mem_cons_of_mem r hw, hd, hs⟩
        · intro x
          rw [h5 x]
          constructor
          · rintro ⟨hx, w, hw, hxw⟩
            exact ⟨hx, w, List.mem_cons_of_mem r hw, hxw⟩
          · rintro ⟨hx, w, hw, hxw⟩
            rcases List.mem_cons.mp hw with rfl | hws
            · have : x ∈ c' := (hc'_mem x).2 ⟨hxw, hx⟩
              rw [hne] at this
              exact (List.not_mem_nil this).elim
            · exact ⟨hx, w, hws, hxw⟩
        · rw [multiDepotCvrpCost_cons]
          linarith [depotTourCost_nonneg r.depot r.customers]
      · simp only [hne, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (seen ∪ c'.toFinset)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hus
          · exact ⟨r, List.mem_cons_self .., rfl, hc'_sub⟩
          · obtain ⟨w, hw, hd, hs⟩ := h1 u hus
            exact ⟨w, List.mem_cons_of_mem r hw, hd, hs⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hus
          · exact ⟨hne, hc'_nodup⟩
          · exact h2 u hus
        · simp only [List.map_cons, List.flatten_cons]
          rw [List.nodup_append]
          refine ⟨hc'_nodup, h3, ?_⟩
          intro x hxc' y hyrest hxy
          subst hxy
          have := h4 x hyrest
          simp only [Finset.mem_union, List.mem_toFinset, not_or] at this
          exact this.2 hxc'
        · intro x hx
          simp only [List.map_cons, List.flatten_cons, List.mem_append] at hx
          rcases hx with hxc' | hxrest
          · exact ((hc'_mem x).1 hxc').2
          · have := h4 x hxrest
            simp only [Finset.mem_union, not_or] at this
            exact this.1
        · intro x
          simp only [List.map_cons, List.flatten_cons, List.mem_append, h5 x,
            Finset.mem_union, List.mem_toFinset, not_or]
          constructor
          · rintro (hxc' | ⟨⟨hxs, _⟩, w, hw, hxw⟩)
            · exact ⟨((hc'_mem x).1 hxc').2, r, List.mem_cons_self .., ((hc'_mem x).1 hxc').1⟩
            · exact ⟨hxs, w, List.mem_cons_of_mem r hw, hxw⟩
          · rintro ⟨hxs, w, hw, hxw⟩
            by_cases hxc' : x ∈ c'
            · exact Or.inl hxc'
            · right
              refine ⟨⟨hxs, hxc'⟩, ?_⟩
              rcases List.mem_cons.mp hw with rfl | hws
              · exact (hxc' ((hc'_mem x).2 ⟨hxw, hxs⟩)).elim
              · exact ⟨w, hws, hxw⟩
        · rw [multiDepotCvrpCost_cons, multiDepotCvrpCost_cons]
          linarith [depotTourCost_le_of_sublist r.depot hc'_sub]
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hgo routes ∅
  refine ⟨refineMDGo routes ∅, ⟨?_, h2, h3⟩, h6⟩
  rw [isMultiDepotCVRPSolution_iff]
  refine ⟨?_, ?_⟩
  · intro r' hr'
    obtain ⟨r, hr, hd, hsub⟩ := h1 r' hr'
    exact ⟨hd ▸ (hsol.1 r hr).1, le_trans hsub.length_le (hsol.1 r hr).2.1,
      fun x hx ↦ (hsol.1 r hr).2.2 x (hsub.subset hx)⟩
  · intro x hxV
    have hxfl : x ∈ ((refineMDGo routes ∅).map MultiDepotRoute.customers).flatten := by
      rw [h5 x]
      exact ⟨Finset.notMem_empty x, hsol.2 x hxV⟩
    obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hxfl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact ⟨r, hr, hxc⟩

omit [DecidableEq X] in
/-- Existence of an exact optimal canonical partitioning multiple-depot CVRP solution whenever
`S` is nonempty and `1 ≤ k`. -/
theorem exists_optimal_multiDepotCVRPSolution {S : Finset X} (hS : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (V : Finset X) :
    ∃ routes, IsPartitionMultiDepotCVRPSolution S k V routes ∧
      multiDepotCvrpCost routes = multiDepotCvrpOpt S k V := by
  classical
  let C_part : Set ℝ :=
    { c | ∃ routes, IsPartitionMultiDepotCVRPSolution S k V routes ∧ multiDepotCvrpCost routes = c }
  let C_all : Set ℝ :=
    { c | ∃ routes, IsMultiDepotCVRPSolution S k V routes ∧ multiDepotCvrpCost routes = c }
  obtain ⟨O₀, hO₀⟩ := hS
  have hne_part : C_part.Nonempty := by
    let triv : List (MultiDepotRoute X) := V.toList.map (fun x ↦ ⟨O₀, [x]⟩)
    refine ⟨multiDepotCvrpCost triv, triv, ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [isMultiDepotCVRPSolution_iff]
      refine ⟨?_, ?_⟩
      · intro r hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact ⟨hO₀, hk, fun y hy ↦ by
          rw [List.mem_singleton.mp hy]
          exact Finset.mem_toList.mp hx⟩
      · intro x hx
        exact ⟨⟨O₀, [x]⟩, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩,
          List.mem_singleton_self x⟩
    · intro r hr
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton x⟩
    · have hfl : (triv.map MultiDepotRoute.customers).flatten = V.toList := by
        dsimp only [triv]
        rw [List.map_map]
        induction V.toList with
        | nil => rfl
        | cons a as ih => simp [ih]
      rw [hfl]
      exact V.nodup_toList
  let allNodup : Finset (List X) :=
    V.powerset.biUnion (fun U ↦ U.toList.permutations.toFinset)
  let allRoutes : Finset (MultiDepotRoute X) :=
    S.biUnion (fun O ↦ allNodup.image (fun c ↦ ⟨O, c⟩))
  have hpart_mem : ∀ routes, IsPartitionMultiDepotCVRPSolution S k V routes →
      routes.length ≤ V.card ∧ ∀ r ∈ routes, r ∈ allRoutes := by
    intro routes hp
    have hsol := isMultiDepotCVRPSolution_iff.mp hp.1
    have hfl_sub : ∀ x ∈ (routes.map MultiDepotRoute.customers).flatten, x ∈ V := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      exact (hsol.1 r hr).2.2 x hxc
    have hfl_len : (routes.map MultiDepotRoute.customers).flatten.length ≤ V.card := by
      have hsub : (routes.map MultiDepotRoute.customers).flatten.toFinset ⊆ V :=
        fun x hx ↦ hfl_sub x (List.mem_toFinset.mp hx)
      calc (routes.map MultiDepotRoute.customers).flatten.length
          = (routes.map MultiDepotRoute.customers).flatten.toFinset.card :=
            (List.toFinset_card_of_nodup hp.2.2).symm
        _ ≤ V.card := Finset.card_le_card hsub
    have hlen : routes.length ≤ (routes.map MultiDepotRoute.customers).flatten.length := by
      have hge1 : ∀ r ∈ routes, 1 ≤ r.customers.length := fun r hr ↦
        List.length_pos_iff.mpr (hp.2.1 r hr).1
      clear hfl_sub hfl_len hp hsol
      induction routes with
      | nil => simp
      | cons r rs ih =>
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
        have hr1 := hge1 r (List.mem_cons_self ..)
        have hrs := ih (fun u hu ↦ hge1 u (List.mem_cons_of_mem r hu))
        omega
    refine ⟨le_trans hlen hfl_len, fun r hr ↦ ?_⟩
    simp only [allRoutes, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨r.depot, (hsol.1 r hr).1, r.customers, ?_, rfl⟩
    simp only [allNodup, Finset.mem_biUnion, Finset.mem_powerset, List.mem_toFinset,
      List.mem_permutations]
    refine ⟨r.customers.toFinset,
      fun x hx ↦ (hsol.1 r hr).2.2 x (List.mem_toFinset.mp hx), ?_⟩
    rw [List.perm_ext_iff_of_nodup (hp.2.1 r hr).2 r.customers.toFinset.nodup_toList]
    intro x
    simp
  have hfin_routes : { routes | IsPartitionMultiDepotCVRPSolution S k V routes }.Finite := by
    let B : Set (List (MultiDepotRoute X)) :=
      ⋃ n ∈ Finset.range (V.card + 1),
        (fun f : Fin n → allRoutes ↦ List.ofFn (fun i ↦ (f i : MultiDepotRoute X))) '' Set.univ
    have hB_fin : B.Finite :=
      (Finset.finite_toSet _).biUnion (fun _ _ ↦ Set.finite_univ.image _)
    refine hB_fin.subset (fun routes hp ↦ ?_)
    obtain ⟨hlen, hmem⟩ := hpart_mem routes hp
    simp only [B, Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨routes.length, Nat.lt_succ_of_le hlen,
      fun i ↦ ⟨routes.get i, hmem _ (List.get_mem _ _)⟩, ?_⟩
    simp
  have hC_part_fin : C_part.Finite := hfin_routes.image multiDepotCvrpCost
  have hbdd_all : BddBelow C_all := ⟨0, fun _ ⟨rs, _, h⟩ ↦ h ▸ multiDepotCvrpCost_nonneg rs⟩
  have hinf_eq : sInf C_all = sInf C_part := by
    apply le_antisymm
    · apply csInf_le_csInf hbdd_all hne_part
      intro c ⟨rs, hp, hc⟩
      exact ⟨rs, hp.1, hc⟩
    · have hne_all : C_all.Nonempty := by
        obtain ⟨c, rs, hp, hc⟩ := hne_part
        exact ⟨c, rs, hp.1, hc⟩
      apply le_csInf hne_all
      intro c ⟨rs, hsol, hc⟩
      obtain ⟨rs', hp', hle⟩ := refine_multiDepotCVRPSolution hsol
      exact le_trans (csInf_le hC_part_fin.bddBelow ⟨rs', hp', rfl⟩) (hc ▸ hle)
  have hmem : sInf C_part ∈ C_part := hC_part_fin.isClosed.csInf_mem hne_part hC_part_fin.bddBelow
  obtain ⟨routes, hp, hcost⟩ := hmem
  exact ⟨routes, hp, by
    rw [multiDepotCvrpOpt_eq_sInf]
    change multiDepotCvrpCost routes = sInf C_all
    rw [hinf_eq, hcost]⟩

omit [DecidableEq X] in
/-- Tour-combining reduction (`main.tex:718`, `main.tex:875`): from any canonical partitioning
multiple-depot CVRP solution, repeatedly merging pairs of small routes (`length ≤ k / 2`) at the
same depot yields a canonical partitioning solution of no greater cost having at most one small
route per depot, and hence at most `2 * |V| / k + |S|` routes in total. -/
theorem merge_small_multiDepotRoutes {S : Finset X} {k : ℕ} (hk : 1 ≤ k) {V : Finset X}
    {routes : List (MultiDepotRoute X)} (hp : IsPartitionMultiDepotCVRPSolution S k V routes) :
    ∃ routes', IsPartitionMultiDepotCVRPSolution S k V routes' ∧
      multiDepotCvrpCost routes' ≤ multiDepotCvrpCost routes ∧
      (routes'.length : ℝ) ≤ 2 * (V.card : ℝ) / (k : ℝ) + (S.card : ℝ) := by
  classical
  have hreduce : ∀ n (rs : List (MultiDepotRoute X)), rs.length = n →
      IsPartitionMultiDepotCVRPSolution S k V rs →
      ∃ rs', IsPartitionMultiDepotCVRPSolution S k V rs' ∧
        multiDepotCvrpCost rs' ≤ multiDepotCvrpCost rs ∧
        ∀ O ∈ S,
          (rs'.filter (fun r ↦ decide (r.depot = O ∧ r.customers.length ≤ k / 2))).length ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro rs hlen hp_rs
      by_cases hex : ∃ O ∈ S,
          2 ≤ (rs.filter (fun r ↦ decide (r.depot = O ∧ r.customers.length ≤ k / 2))).length
      · obtain ⟨O, hOS, hge2⟩ := hex
        let P : MultiDepotRoute X → Bool :=
          fun r ↦ decide (r.depot = O ∧ r.customers.length ≤ k / 2)
        have hge2P : 2 ≤ (rs.filter P).length := hge2
        have hpair : ∃ r₁ r₂ rest, rs.Perm (r₁ :: r₂ :: rest) ∧ P r₁ = true ∧ P r₂ = true := by
          have hf_ne : rs.filter P ≠ [] := List.ne_nil_of_length_pos (by omega)
          obtain ⟨r₁, tail₁, hflt₁⟩ := List.exists_cons_of_ne_nil hf_ne
          have htail_ne : tail₁ ≠ [] := by
            intro ht; rw [hflt₁, ht] at hge2P; simp at hge2P
          obtain ⟨r₂, tail₂, hflt₂⟩ := List.exists_cons_of_ne_nil htail_ne
          have hr₁_mem : r₁ ∈ rs := (List.mem_filter.mp (hflt₁ ▸ List.mem_cons_self ..)).1
          have hr₁_P : P r₁ = true := (List.mem_filter.mp (hflt₁ ▸ List.mem_cons_self ..)).2
          obtain ⟨u₁, v₁, hrs₁⟩ := List.append_of_mem hr₁_mem
          have hperm₁ : rs.Perm (r₁ :: (u₁ ++ v₁)) := by
            rw [hrs₁]
            exact List.perm_middle
          have hflt_perm : (rs.filter P).Perm ((r₁ :: (u₁ ++ v₁)).filter P) := hperm₁.filter P
          rw [List.filter_cons, hr₁_P] at hflt_perm
          simp only [↓reduceIte] at hflt_perm
          rw [hflt₁] at hflt_perm
          have htail_perm : tail₁.Perm ((u₁ ++ v₁).filter P) := (List.perm_cons r₁).mp hflt_perm
          have hr₂_in : r₂ ∈ (u₁ ++ v₁).filter P :=
            htail_perm.subset (hflt₂ ▸ List.mem_cons_self ..)
          have hr₂_mem : r₂ ∈ u₁ ++ v₁ := (List.mem_filter.mp hr₂_in).1
          have hr₂_P : P r₂ = true := (List.mem_filter.mp hr₂_in).2
          obtain ⟨u₂, v₂, hrs₂⟩ := List.append_of_mem hr₂_mem
          have hperm₂ : (u₁ ++ v₁).Perm (r₂ :: (u₂ ++ v₂)) := by
            rw [hrs₂]
            exact List.perm_middle
          exact ⟨r₁, r₂, u₂ ++ v₂, hperm₁.trans (hperm₂.cons r₁), hr₁_P, hr₂_P⟩
        obtain ⟨r₁, r₂, rest, hperm, hr₁P, hr₂P⟩ := hpair
        have hr₁_prop : r₁.depot = O ∧ r₁.customers.length ≤ k / 2 := by simpa [P] using hr₁P
        have hr₂_prop : r₂.depot = O ∧ r₂.customers.length ≤ k / 2 := by simpa [P] using hr₂P
        let merged : MultiDepotRoute X := ⟨O, r₁.customers ++ r₂.customers⟩
        let rs_next : List (MultiDepotRoute X) := merged :: rest
        have hlen_next : rs_next.length < n := by
          have h1 := hperm.length_eq
          simp only [List.length_cons, rs_next] at h1 ⊢
          omega
        have hfl_perm : (rs.map MultiDepotRoute.customers).flatten.Perm
            (r₁.customers ++ r₂.customers ++ (rest.map MultiDepotRoute.customers).flatten) := by
          have h1 : (rs.map MultiDepotRoute.customers).Perm
              ((r₁ :: r₂ :: rest).map MultiDepotRoute.customers) := hperm.map _
          have h2 : (rs.map MultiDepotRoute.customers).flatten.Perm
              (((r₁ :: r₂ :: rest).map MultiDepotRoute.customers).flatten) := h1.flatten
          simpa [List.append_assoc] using h2
        have hcost_perm : multiDepotCvrpCost rs =
            depotTourCost O r₁.customers + depotTourCost O r₂.customers +
              multiDepotCvrpCost rest := by
          rw [multiDepotCvrpCost_perm hperm, multiDepotCvrpCost_cons, multiDepotCvrpCost_cons,
            hr₁_prop.1, hr₂_prop.1]
          ring
        have hsol_rs := isMultiDepotCVRPSolution_iff.mp hp_rs.1
        have hp_next : IsPartitionMultiDepotCVRPSolution S k V rs_next := by
          have hnd_fl : (rs_next.map MultiDepotRoute.customers).flatten.Nodup := by
            have heq : (rs_next.map MultiDepotRoute.customers).flatten =
                r₁.customers ++ r₂.customers ++ (rest.map MultiDepotRoute.customers).flatten := by
              simp [rs_next, merged, List.append_assoc]
            rw [heq]
            exact hfl_perm.nodup_iff.mp hp_rs.2.2
          refine ⟨?_, ?_, hnd_fl⟩
          · rw [isMultiDepotCVRPSolution_iff]
            refine ⟨?_, ?_⟩
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hrest
              · refine ⟨hOS, ?_, ?_⟩
                · simp only [merged, List.length_append]
                  omega
                · intro x hx
                  simp only [merged, List.mem_append] at hx
                  rcases hx with hx1 | hx2
                  · exact (hsol_rs.1 r₁ (hperm.symm.subset (List.mem_cons_self ..))).2.2 x hx1
                  · exact (hsol_rs.1 r₂ (hperm.symm.subset
                      (List.mem_cons_of_mem r₁ (List.mem_cons_self ..)))).2.2 x hx2
              · exact hsol_rs.1 r (hperm.symm.subset
                  (List.mem_cons_of_mem r₁ (List.mem_cons_of_mem r₂ hrest)))
            · intro x hxV
              obtain ⟨r, hr, hxr⟩ := hsol_rs.2 x hxV
              have hr' := hperm.subset hr
              simp only [List.mem_cons] at hr'
              rcases hr' with rfl | rfl | hrest
              · exact ⟨merged, List.mem_cons_self .., List.mem_append_left _ hxr⟩
              · exact ⟨merged, List.mem_cons_self .., List.mem_append_right _ hxr⟩
              · exact ⟨r, List.mem_cons_of_mem merged hrest, hxr⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hrest
            · refine ⟨?_, ?_⟩
              · have hne1 := (hp_rs.2.1 r₁ (hperm.symm.subset (List.mem_cons_self ..))).1
                simp [merged, hne1]
              · exact (List.nodup_append.mp (by
                  simpa [rs_next, merged, List.append_assoc] using hnd_fl)).1
            · exact hp_rs.2.1 r (hperm.symm.subset
                (List.mem_cons_of_mem r₁ (List.mem_cons_of_mem r₂ hrest)))
        have hcost_next : multiDepotCvrpCost rs_next ≤ multiDepotCvrpCost rs := by
          rw [hcost_perm, show rs_next = merged :: rest from rfl, multiDepotCvrpCost_cons]
          linarith [depotTourCost_append_le O r₁.customers r₂.customers]
        obtain ⟨rs', hp', hcost', hsmall'⟩ := ih _ hlen_next rs_next rfl hp_next
        exact ⟨rs', hp', le_trans hcost' hcost_next, hsmall'⟩
      · push Not at hex
        exact ⟨rs, hp_rs, le_rfl, fun O hOS ↦ by have := hex O hOS; omega⟩
  obtain ⟨rs', hp', hcost', hsmall'⟩ := hreduce routes.length routes rfl hp
  refine ⟨rs', hp', hcost', ?_⟩
  let isSmall : MultiDepotRoute X → Bool := fun r ↦ decide (r.customers.length ≤ k / 2)
  have hsplit : rs'.length =
      (rs'.filter isSmall).length + (rs'.filter (fun r ↦ !isSmall r)).length := by
    have aux : ∀ l : List (MultiDepotRoute X),
        l.length = (l.filter isSmall).length + (l.filter (fun r ↦ !isSmall r)).length := by
      intro l
      induction l with
      | nil => simp
      | cons r l ih =>
        cases hb : isSmall r <;> simp [hb] <;> omega
    exact aux rs'
  have hsol' := isMultiDepotCVRPSolution_iff.mp hp'.1
  have hsmall_le : (rs'.filter isSmall).length ≤ S.card := by
    have hsum_eq : (rs'.filter isSmall).length =
        ∑ O ∈ S,
          (rs'.filter (fun r ↦ decide (r.depot = O ∧ r.customers.length ≤ k / 2))).length := by
      have aux : ∀ l : List (MultiDepotRoute X), (∀ r ∈ l, r.depot ∈ S) →
          (l.filter isSmall).length =
            ∑ O ∈ S,
              (l.filter (fun r ↦ decide (r.depot = O ∧ r.customers.length ≤ k / 2))).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons r l ih =>
          intro hS_l
          have hrS : r.depot ∈ S := hS_l r (List.mem_cons_self ..)
          have hih := ih (fun u hu ↦ hS_l u (List.mem_cons_of_mem r hu))
          by_cases hsm : r.customers.length ≤ k / 2
          · have his : isSmall r = true := by simp [isSmall, hsm]
            rw [List.filter_cons, his]
            simp only [↓reduceIte, List.length_cons, hih]
            have hstep : ∀ O ∈ S,
                ((r :: l).filter
                    (fun u ↦ decide (u.depot = O ∧ u.customers.length ≤ k / 2))).length =
                  (if r.depot = O then 1 else 0) +
                    (l.filter
                      (fun u ↦ decide (u.depot = O ∧ u.customers.length ≤ k / 2))).length := by
              intro O _
              by_cases hO : r.depot = O
              · simp [hO, hsm, add_comm]
              · simp [hO]
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
            have h1 : (∑ O ∈ S, if r.depot = O then 1 else 0) = 1 := by simp [hrS]
            omega
          · have his : isSmall r = false := by simp [isSmall, hsm]
            rw [List.filter_cons, his]
            simp only [Bool.false_eq_true, ↓reduceIte, hih]
            apply Finset.sum_congr rfl
            intro O _
            simp [hsm]
      exact aux rs' (fun r hr ↦ (hsol'.1 r hr).1)
    rw [hsum_eq]
    calc ∑ O ∈ S,
            (rs'.filter (fun r ↦ decide (r.depot = O ∧ r.customers.length ≤ k / 2))).length
        ≤ ∑ _O ∈ S, 1 := Finset.sum_le_sum fun O hO ↦ hsmall' O hO
      _ = S.card := by simp
  have hlarge_le : ((rs'.filter (fun r ↦ !isSmall r)).length : ℝ) ≤ 2 * (V.card : ℝ) / (k : ℝ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hfl_card : (rs'.map MultiDepotRoute.customers).flatten.length = V.card := by
      have hset : (rs'.map MultiDepotRoute.customers).flatten.toFinset = V := by
        ext x
        simp only [List.mem_toFinset, List.mem_flatten, List.mem_map]
        constructor
        · rintro ⟨c, ⟨r, hr, rfl⟩, hxc⟩; exact (hsol'.1 r hr).2.2 x hxc
        · intro hx; obtain ⟨r, hr, hxr⟩ := hsol'.2 x hx; exact ⟨r.customers, ⟨r, hr, rfl⟩, hxr⟩
      rw [← hset, List.toFinset_card_of_nodup hp'.2.2]
    have hmul_le : (rs'.filter (fun r ↦ !isSmall r)).length * (k + 1) ≤
        2 * (rs'.map MultiDepotRoute.customers).flatten.length := by
      clear hfl_card hsmall_le hsplit hsmall' hcost' hp' hsol'
      induction rs' with
      | nil => simp
      | cons r l ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append]
        by_cases hsm : r.customers.length ≤ k / 2
        · have his : (!isSmall r) = false := by simp [isSmall, hsm]
          rw [List.filter_cons, his]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · have his : (!isSmall r) = true := by simp [isSmall, hsm]
          rw [List.filter_cons, his]
          simp only [↓reduceIte, List.length_cons]
          have h2r : k + 1 ≤ 2 * r.customers.length := by omega
          nlinarith
    rw [hfl_card] at hmul_le
    have hmulR : ((rs'.filter (fun r ↦ !isSmall r)).length : ℝ) * ((k : ℝ) + 1) ≤
        2 * (V.card : ℝ) := by exact_mod_cast hmul_le
    have hmulK : ((rs'.filter (fun r ↦ !isSmall r)).length : ℝ) * (k : ℝ) ≤
        2 * (V.card : ℝ) := by nlinarith
    exact (le_div_iff₀ hkpos).mpr hmulK
  have hsplitR : (rs'.length : ℝ) =
      ((rs'.filter isSmall).length : ℝ) + ((rs'.filter (fun r ↦ !isSmall r)).length : ℝ) := by
    exact_mod_cast hsplit
  have hsmallR : ((rs'.filter isSmall).length : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hsmall_le
  linarith

/-- Quantitative finite-threshold version of **Theorem `thm:new-lower-bound`** (`main.tex:706-713`)
generalized to multiple depots (`sec:multi-depot`, `main.tex:874-875`): holds in any metric space
for any nonempty finite depot set `S`, customer set `V`, `lam, eps > 0` with `lam + eps < 1`, and
any capacity `k ≥ 1` satisfying `4 * |V| / k + 2 * |S| ≤ (eps / 2) * |V|`. -/
theorem multiDepot_new_lower_bound_quantitative {S : Finset X} (hS : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (V : Finset X) {lam eps : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) (hsum : lam + eps < 1)
    (hthresh : 4 * (V.card : ℝ) / (k : ℝ) + 2 * (S.card : ℝ) ≤ (eps / 2) * (V.card : ℝ)) :
    ∃ U : Finset X, U ⊆ V ∧ (lam + eps / 2) * (V.card : ℝ) < (U.card : ℝ) ∧
      multiDepotRadialCost S k V +
        (1 - lam - eps) * ∑ x ∈ U, nnDist x (U.erase x) ≤
          multiDepotCvrpOpt S k V := by
  obtain ⟨routes₀, hp₀, hopt₀⟩ := exists_optimal_multiDepotCVRPSolution hS hk V
  obtain ⟨routes, hp, hcost_le, hq_le⟩ := merge_small_multiDepotRoutes hk hp₀
  have hopt_eq : multiDepotCvrpCost routes = multiDepotCvrpOpt S k V :=
    le_antisymm (hopt₀ ▸ hcost_le) (multiDepotCvrpOpt_le_of_isSolution hp.1)
  rw [← hopt_eq]
  have hsol := isMultiDepotCVRPSolution_iff.mp hp.1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : 0 < lam + eps := by linarith
  have h1c_pos : 0 < 1 - lam - eps := by linarith
  have hroute_ex : ∀ i : Fin routes.length,
      let r := routes.get i
      ∃ W : Finset X, W ⊆ r.customers.toFinset ∧ (W = ∅ ∨ 2 ≤ W.card) ∧
        (lam + eps) * (r.customers.length : ℝ) - 2 < (W.card : ℝ) ∧
        (2 / (k : ℝ)) * (∑ x ∈ r.customers.toFinset, nearestDepotDist S x) +
          (1 - lam - eps) * (∑ x ∈ W, nnDist x (W.erase x)) ≤
            depotTourCost r.depot r.customers := by
    intro i
    set r := routes.get i
    have hr_mem : r ∈ routes := List.get_mem routes i
    have hr_ne : r.customers ≠ [] := (hp.2.1 r hr_mem).1
    have hr_nd : r.customers.Nodup := (hp.2.1 r hr_mem).2
    have hr_len_le : r.customers.length ≤ k := (hsol.1 r hr_mem).2.1
    have hr_dep : r.depot ∈ S := (hsol.1 r hr_mem).1
    obtain ⟨W, hWsub, hWsize, hWcard, hWcost⟩ :=
      single_tour_lower_bound_any_size r.depot hr_nd hr_ne hc_pos hsum
    refine ⟨W, hWsub, hWsize, hWcard, ?_⟩
    set L := (1 / (r.customers.length : ℝ)) * ∑ x ∈ r.customers.toFinset, dist r.depot x
    have hVne : r.customers.toFinset.Nonempty :=
      ⟨r.customers.head hr_ne, List.mem_toFinset.mpr (List.head_mem hr_ne)⟩
    set Delta := r.customers.toFinset.sup' hVne (fun x ↦ dist r.depot x) - L
    have h2 : 2 * (L + Delta) ≤ depotTourCost r.depot r.customers := by
      obtain ⟨xmax, hxmax, hsup⟩ := Finset.exists_mem_eq_sup' hVne (fun x ↦ dist r.depot x)
      have hle := two_mul_dist_le_depotTourCost r.depot (List.mem_toFinset.mp hxmax)
      have heq : L + Delta = dist r.depot xmax := by dsimp only [Delta]; rw [hsup]; ring
      linarith
    have hcomb : 2 * L + (1 - lam - eps) * ∑ x ∈ W, nnDist x (W.erase x) ≤
        depotTourCost r.depot r.customers := by
      have hlin : (1 - lam - eps) *
            (2 * (L - ((lam + eps) / (1 - lam - eps)) * Delta) +
              ∑ x ∈ W, nnDist x (W.erase x)) +
          (lam + eps) * (2 * (L + Delta)) =
          2 * L + (1 - lam - eps) * ∑ x ∈ W, nnDist x (W.erase x) := by
        field_simp
        ring
      have hle1 := mul_le_mul_of_nonneg_left hWcost (le_of_lt h1c_pos)
      have hle2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc_pos)
      linarith
    have hm_pos : (0 : ℝ) < (r.customers.length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff.mpr hr_ne)
    have h2L_ge : (2 / (k : ℝ)) * ∑ x ∈ r.customers.toFinset, nearestDepotDist S x ≤ 2 * L := by
      have hsum_nn : 0 ≤ ∑ x ∈ r.customers.toFinset, dist r.depot x :=
        Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      have hsum_le : ∑ x ∈ r.customers.toFinset, nearestDepotDist S x ≤
          ∑ x ∈ r.customers.toFinset, dist r.depot x :=
        Finset.sum_le_sum fun x _ ↦ nearestDepotDist_le_dist hr_dep x
      have hinv : 2 / (k : ℝ) ≤ 2 / (r.customers.length : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) hm_pos
        exact_mod_cast hr_len_le
      calc (2 / (k : ℝ)) * ∑ x ∈ r.customers.toFinset, nearestDepotDist S x
          ≤ (2 / (k : ℝ)) * ∑ x ∈ r.customers.toFinset, dist r.depot x :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (2 / (r.customers.length : ℝ)) * ∑ x ∈ r.customers.toFinset, dist r.depot x :=
            mul_le_mul_of_nonneg_right hinv hsum_nn
        _ = 2 * L := by dsimp only [L]; ring
    linarith
  choose W hWsub hWsize hWcard hWcost using hroute_ex
  have hdisj_routes : Pairwise (fun i j : Fin routes.length ↦
      Disjoint (routes.get i).customers.toFinset (routes.get j).customers.toFinset) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have haux : ∀ (l : List (List X)) (a b : Fin l.length), a ≠ b → l.flatten.Nodup →
        ∀ x, x ∈ l.get a → x ∉ l.get b := by
      intro l
      induction l with
      | nil => intro a; exact Fin.elim0 a
      | cons hd tl ih =>
        intro a b hab hfl x hxa hxb
        rw [List.flatten_cons, List.nodup_append] at hfl
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact hab rfl
        · have hxa' : x ∈ hd := by simpa using hxa
          have hxb' : x ∈ tl.get b' := by simpa using hxb
          have : x ∈ tl.flatten := List.mem_flatten.mpr ⟨tl.get b', List.get_mem _ _, hxb'⟩
          exact hfl.2.2 x hxa' x this rfl
        · have hxa' : x ∈ tl.get a' := by simpa using hxa
          have hxb' : x ∈ hd := by simpa using hxb
          have : x ∈ tl.flatten := List.mem_flatten.mpr ⟨tl.get a', List.get_mem _ _, hxa'⟩
          exact hfl.2.2 x hxb' x this rfl
        · have hab' : a' ≠ b' := fun h ↦ hab (congrArg Fin.succ h)
          exact ih a' b' hab' hfl.2.1 x (by simpa using hxa) (by simpa using hxb)
    have hmap_len : (routes.map MultiDepotRoute.customers).length = routes.length :=
      List.length_map ..
    have hi_in : x ∈ (routes.map MultiDepotRoute.customers).get (i.cast hmap_len.symm) := by
      simpa [List.get_eq_getElem] using List.mem_toFinset.mp hxi
    have hj_in : x ∈ (routes.map MultiDepotRoute.customers).get (j.cast hmap_len.symm) := by
      simpa [List.get_eq_getElem] using List.mem_toFinset.mp hxj
    have hij' : i.cast hmap_len.symm ≠ j.cast hmap_len.symm := fun h ↦
      hij (Fin.ext (by simpa using congrArg Fin.val h))
    exact haux _ _ _ hij' hp.2.2 x hi_in hj_in
  have hdisj_W : Set.PairwiseDisjoint (Finset.univ : Finset (Fin routes.length)) W :=
    fun i _ j _ hij ↦ (hdisj_routes hij).mono (hWsub i) (hWsub j)
  set U := Finset.univ.biUnion W
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (hsol.1 (routes.get i) (List.get_mem _ _)).2.2 x (List.mem_toFinset.mp (hWsub i hxi))
  · have hU_card : U.card = ∑ i : Fin routes.length, (W i).card :=
      Finset.card_biUnion hdisj_W
    have hV_card_eq : (∑ i : Fin routes.length, (routes.get i).customers.length) = V.card := by
      have hset : (routes.map MultiDepotRoute.customers).flatten.toFinset = V := by
        ext x
        simp only [List.mem_toFinset, List.mem_flatten, List.mem_map]
        constructor
        · rintro ⟨c, ⟨r, hr, rfl⟩, hxc⟩; exact (hsol.1 r hr).2.2 x hxc
        · intro hx; obtain ⟨r, hr, hxr⟩ := hsol.2 x hx; exact ⟨r.customers, ⟨r, hr, rfl⟩, hxr⟩
      rw [← hset, List.toFinset_card_of_nodup hp.2.2, List.length_flatten, List.map_map]
      have hof : (List.map (List.length ∘ MultiDepotRoute.customers) routes) =
          List.ofFn (fun i : Fin routes.length ↦ (routes.get i).customers.length) := by
        apply List.ext_getElem <;> simp
      rw [hof, List.sum_ofFn]
    have hV_nonempty : routes.length ≠ 0 := by
      intro h0
      have hVc : V.card = 0 := by
        rw [← hV_card_eq]
        have : IsEmpty (Fin routes.length) := by rw [h0]; infer_instance
        simp
      have hSc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      rw [hVc, Nat.cast_zero] at hthresh
      simp only [mul_zero, zero_div, zero_add] at hthresh
      linarith
    have hne_fin : (Finset.univ : Finset (Fin routes.length)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hV_nonempty⟩, Finset.mem_univ _⟩
    have hsum_gt :
        ∑ i : Fin routes.length, ((lam + eps) * ((routes.get i).customers.length : ℝ) - 2) <
          ∑ i : Fin routes.length, ((W i).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ hWcard i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_gt
    have hsum_lenR : (∑ i : Fin routes.length, ((routes.get i).customers.length : ℝ)) =
        (V.card : ℝ) := by exact_mod_cast hV_card_eq
    have hU_cardR : (U.card : ℝ) = ∑ i : Fin routes.length, ((W i).card : ℝ) := by
      exact_mod_cast hU_card
    have h2div : 2 * (2 * (V.card : ℝ) / (k : ℝ)) = 4 * (V.card : ℝ) / (k : ℝ) := by ring
    rw [hsum_lenR] at hsum_gt
    rw [hU_cardR]
    linarith
  · have hsum_cost :
        ∑ i : Fin routes.length,
          ((2 / (k : ℝ)) * (∑ x ∈ (routes.get i).customers.toFinset, nearestDepotDist S x) +
            (1 - lam - eps) * (∑ x ∈ W i, nnDist x ((W i).erase x))) ≤
        ∑ i : Fin routes.length, depotTourCost (routes.get i).depot (routes.get i).customers :=
      Finset.sum_le_sum fun i _ ↦ hWcost i
    have hrad_eq :
        ∑ i : Fin routes.length,
            ((2 / (k : ℝ)) * ∑ x ∈ (routes.get i).customers.toFinset, nearestDepotDist S x) =
          multiDepotRadialCost S k V := by
      rw [← Finset.mul_sum, multiDepotRadialCost_eq]
      congr 1
      have hdisj_fin : Set.PairwiseDisjoint (Finset.univ : Finset (Fin routes.length))
          (fun i ↦ (routes.get i).customers.toFinset) :=
        fun i _ j _ hij ↦ hdisj_routes hij
      rw [← Finset.sum_biUnion hdisj_fin]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and]
      constructor
      · rintro ⟨i, hxi⟩
        exact (hsol.1 (routes.get i) (List.get_mem _ _)).2.2 x hxi
      · intro hx
        obtain ⟨r, hr, hxr⟩ := hsol.2 x hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
        exact ⟨i, hxr⟩
    have hnn_le :
        ∑ x ∈ U, nnDist x (U.erase x) ≤
          ∑ i : Fin routes.length, ∑ x ∈ W i, nnDist x ((W i).erase x) := by
      rw [Finset.sum_biUnion hdisj_W]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro x hxi
      have hge2 : 2 ≤ (W i).card := by
        rcases hWsize i with hemp | h2
        · rw [hemp] at hxi; exact (Finset.notMem_empty x hxi).elim
        · exact h2
      have hne_er : ((W i).erase x).Nonempty := by
        have hpos : 0 < ((W i).erase x).card := by rw [Finset.card_erase_of_mem hxi]; omega
        exact Finset.card_pos.mp hpos
      apply nnDist_anti hne_er
      intro y hy
      rw [Finset.mem_erase] at hy ⊢
      exact ⟨hy.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy.2⟩⟩
    rw [Finset.sum_add_distrib, hrad_eq, ← Finset.mul_sum,
      ← multiDepotCvrpCost_eq_sum_fin] at hsum_cost
    have hmul_nn : (1 - lam - eps) * ∑ x ∈ U, nnDist x (U.erase x) ≤
        (1 - lam - eps) * ∑ i : Fin routes.length, ∑ x ∈ W i, nnDist x ((W i).erase x) :=
      mul_le_mul_of_nonneg_left hnn_le (le_of_lt h1c_pos)
    linarith

/-- Quantitative finite-threshold single-depot version of **Theorem `thm:new-lower-bound`**. -/
theorem new_lower_bound_quantitative (O : X) {k : ℕ} (hk : 1 ≤ k) (V : Finset X)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hsum : lam + eps < 1)
    (hthresh : 4 * (V.card : ℝ) / (k : ℝ) + 2 ≤ (eps / 2) * (V.card : ℝ)) :
    ∃ U : Finset X, U ⊆ V ∧ (lam + eps / 2) * (V.card : ℝ) < (U.card : ℝ) ∧
      radialCost O k V + (1 - lam - eps) * ∑ x ∈ U, nnDist x (U.erase x) ≤
        cvrpOpt O k V := by
  have hS : ({O} : Finset X).Nonempty := Finset.singleton_nonempty O
  have hth' : 4 * (V.card : ℝ) / (k : ℝ) + 2 * (({O} : Finset X).card : ℝ) ≤
      (eps / 2) * (V.card : ℝ) := by simpa using hthresh
  obtain ⟨U, hUV, hUcard, hbound⟩ :=
    multiDepot_new_lower_bound_quantitative hS hk V hlam heps hsum hth'
  rw [multiDepotRadialCost_singleton, multiDepotCvrpOpt_singleton] at hbound
  exact ⟨U, hUV, hUcard, hbound⟩

/-- **Theorem `thm:new-lower-bound`** (`main.tex:706-713`): for any metric space, depot `O`,
positive constants `lam, eps` with `lam + eps < 1`, and capacity sequence `k(n) → ∞`, for all
sufficiently large `n` and any `n`-point set `V` there exists `U ⊆ V` with
`|U| > (lam + eps / 2) * n` and `OPT ≥ rad + (1 - lam - eps) * ∑_{x ∈ U} nnDist x (U \ {x})`. -/
theorem new_lower_bound (O : X) {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    (hsum : lam + eps < 1) {k : ℕ → ℕ} (hk_inf : Tendsto k atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ V : Finset X, V.card = n →
      ∃ U : Finset X, U ⊆ V ∧ (lam + eps / 2) * (n : ℝ) < (U.card : ℝ) ∧
        radialCost O (k n) V + (1 - lam - eps) * ∑ x ∈ U, nnDist x (U.erase x) ≤
          cvrpOpt O (k n) V := by
  have hk_large : ∀ᶠ n : ℕ in atTop, ⌈16 / eps⌉₊ + 1 ≤ k n :=
    hk_inf.eventually_ge_atTop (⌈16 / eps⌉₊ + 1)
  have hn_large : ∀ᶠ n : ℕ in atTop, ⌈8 / eps⌉₊ + 1 ≤ n :=
    eventually_ge_atTop (⌈8 / eps⌉₊ + 1)
  filter_upwards [hk_large, hn_large] with n hkn hnn V hVcard
  have hk1 : 1 ≤ k n := by omega
  have hknR : 16 / eps ≤ (k n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hkn)
  have hnnR : 8 / eps ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hnn)
  have hkpos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have h1 : 4 * (n : ℝ) / (k n : ℝ) ≤ (eps / 4) * (n : ℝ) := by
    rw [div_le_iff₀ hkpos]
    have h16 : 16 ≤ (k n : ℝ) * eps := (div_le_iff₀ heps).mp hknR
    nlinarith
  have h2 : (2 : ℝ) ≤ (eps / 4) * (n : ℝ) := by
    have h8 : 8 ≤ (n : ℝ) * eps := (div_le_iff₀ heps).mp hnnR
    linarith
  have hth : 4 * (V.card : ℝ) / (k n : ℝ) + 2 ≤ (eps / 2) * (V.card : ℝ) := by
    rw [hVcard]; linarith
  simpa only [hVcard] using new_lower_bound_quantitative O hk1 V hlam heps hsum hth

/-- Multiple-depot generalization of **Theorem `thm:new-lower-bound`** (`sec:multi-depot`,
`main.tex:874-875`). -/
theorem multiDepot_new_lower_bound {S : Finset X} (hS : S.Nonempty)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hsum : lam + eps < 1)
    {k : ℕ → ℕ} (hk_inf : Tendsto k atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ V : Finset X, V.card = n →
      ∃ U : Finset X, U ⊆ V ∧ (lam + eps / 2) * (n : ℝ) < (U.card : ℝ) ∧
        multiDepotRadialCost S (k n) V + (1 - lam - eps) * ∑ x ∈ U, nnDist x (U.erase x) ≤
          multiDepotCvrpOpt S (k n) V := by
  have hk_large : ∀ᶠ n : ℕ in atTop, ⌈16 / eps⌉₊ + 1 ≤ k n :=
    hk_inf.eventually_ge_atTop (⌈16 / eps⌉₊ + 1)
  have hn_large : ∀ᶠ n : ℕ in atTop, ⌈8 * (S.card : ℝ) / eps⌉₊ + 1 ≤ n :=
    eventually_ge_atTop (⌈8 * (S.card : ℝ) / eps⌉₊ + 1)
  filter_upwards [hk_large, hn_large] with n hkn hnn V hVcard
  have hk1 : 1 ≤ k n := by omega
  have hknR : 16 / eps ≤ (k n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hkn)
  have hnnR : 8 * (S.card : ℝ) / eps ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hnn)
  have hkpos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have h1 : 4 * (n : ℝ) / (k n : ℝ) ≤ (eps / 4) * (n : ℝ) := by
    rw [div_le_iff₀ hkpos]
    have h16 : 16 ≤ (k n : ℝ) * eps := (div_le_iff₀ heps).mp hknR
    nlinarith
  have h2 : 2 * (S.card : ℝ) ≤ (eps / 4) * (n : ℝ) := by
    have h8 : 8 * (S.card : ℝ) ≤ (n : ℝ) * eps := (div_le_iff₀ heps).mp hnnR
    linarith
  have hth : 4 * (V.card : ℝ) / (k n : ℝ) + 2 * (S.card : ℝ) ≤ (eps / 2) * (V.card : ℝ) := by
    rw [hVcard]; linarith
  simpa only [hVcard] using multiDepot_new_lower_bound_quantitative hS hk1 V hlam heps hsum hth

/-- **Bompadre–Dror–Orlin Lemma 8** (`main.tex:879`): for any closest-depot assignment and tours
`tours O` on each Voronoi cell `{x ∈ V | assign x = O}`,
`OPT ≤ ITP(T) ≤ rad + ∑_{O ∈ S} cost(tours O)`. -/
theorem multiDepot_itpCost_le {S : Finset X} {k : ℕ} (hk : 1 ≤ k) {V : Finset X}
    {assign : X → X} (hassign : IsClosestDepotAssignment S V assign)
    {tours : X → List X}
    (htours : ∀ O ∈ S, IsTSPTour (V.filter (fun x ↦ assign x = O)) (tours O)) :
    multiDepotCvrpOpt S k V ≤ multiDepotItpCost S k tours ∧
    multiDepotItpCost S k tours ≤
      multiDepotRadialCost S k V + ∑ O ∈ S, depotTourCost O (tours O) := by
  rw [isClosestDepotAssignment_iff] at hassign
  have hk0 : 0 < k := hk
  constructor
  · have hex : ∀ O ∈ S, ∃ i : Fin k,
        cvrpCost O (itpRoutes k (i.val + 1) (tours O)) = itpCost O k (tours O) :=
      fun O _ ↦ exists_shift_itpCost_eq O hk0 (tours O)
    choose idx hidx using hex
    let allRoutes : List (MultiDepotRoute X) :=
      (S.toList.map (fun O ↦
        if hO : O ∈ S then
          (itpRoutes k ((idx O hO).val + 1) (tours O)).map (fun c ↦ ⟨O, c⟩)
        else [])).flatten
    have hsol : IsMultiDepotCVRPSolution S k V allRoutes := by
      rw [isMultiDepotCVRPSolution_iff]
      refine ⟨?_, ?_⟩
      · intro r hr
        obtain ⟨grp, hgrp, hr_in⟩ := List.mem_flatten.mp hr
        obtain ⟨O, hO_l, rfl⟩ := List.mem_map.mp hgrp
        have hO : O ∈ S := Finset.mem_toList.mp hO_l
        simp only [hO, ↓reduceDIte, List.mem_map] at hr_in
        obtain ⟨c, hc_in, rfl⟩ := hr_in
        have hsub_sol := isCVRPSolution_iff.mp
          (itpRoutes_isCVRPSolution hk (idx O hO).isLt (htours O hO))
        refine ⟨hO, (hsub_sol.1 c hc_in).1, fun x hx ↦ ?_⟩
        exact (Finset.mem_filter.mp ((hsub_sol.1 c hc_in).2 x hx)).1
      · intro x hxV
        have hO : assign x ∈ S := (hassign x hxV).1
        have hsub_sol := isCVRPSolution_iff.mp
          (itpRoutes_isCVRPSolution hk (idx (assign x) hO).isLt (htours (assign x) hO))
        obtain ⟨c, hc_in, hxc⟩ := hsub_sol.2 x (Finset.mem_filter.mpr ⟨hxV, rfl⟩)
        refine ⟨⟨assign x, c⟩, List.mem_flatten.mpr ?_, hxc⟩
        refine ⟨(itpRoutes k ((idx (assign x) hO).val + 1) (tours (assign x))).map
          (fun c ↦ ⟨assign x, c⟩), ?_, List.mem_map.mpr ⟨c, hc_in, rfl⟩⟩
        refine List.mem_map.mpr ⟨assign x, Finset.mem_toList.mpr hO, ?_⟩
        simp [hO]
    have hcost_eq : multiDepotCvrpCost allRoutes = multiDepotItpCost S k tours := by
      have hmap_cost : ∀ (O : X) (rs : List (List X)),
          multiDepotCvrpCost (rs.map (fun c ↦ ⟨O, c⟩)) = cvrpCost O rs := by
        intro O rs
        induction rs with
        | nil => simp
        | cons r rs ih => simp [ih]
      have aux : ∀ l : List X, l.Nodup → (∀ O ∈ l, O ∈ S) →
          multiDepotCvrpCost ((l.map (fun O ↦
            if hO : O ∈ S then
              (itpRoutes k ((idx O hO).val + 1) (tours O)).map (fun c ↦ ⟨O, c⟩)
            else [])).flatten) =
          ∑ O ∈ l.toFinset, itpCost O k (tours O) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons O Os ih =>
          intro hnd hsub
          have hO : O ∈ S := hsub O (List.mem_cons_self ..)
          have hO_not : O ∉ Os.toFinset := by
            simpa [List.mem_toFinset] using (List.nodup_cons.mp hnd).1
          rw [List.toFinset_cons, Finset.sum_insert hO_not]
          simp only [List.map_cons, List.flatten_cons, hO, ↓reduceDIte]
          rw [multiDepotCvrpCost_append, hmap_cost, hidx O hO,
            ih (List.nodup_cons.mp hnd).2 (fun u hu ↦ hsub u (List.mem_cons_of_mem O hu))]
      have h1 := aux S.toList S.nodup_toList (fun O hO ↦ Finset.mem_toList.mp hO)
      rw [multiDepotItpCost_eq]
      simpa [allRoutes] using h1
    rw [← hcost_eq]
    exact multiDepotCvrpOpt_le_of_isSolution hsol
  · have hcell : ∀ O ∈ S,
        itpCost O k (tours O) ≤
          radialCost O k (V.filter (fun x ↦ assign x = O)) + depotTourCost O (tours O) := by
      intro O hO
      have h1 := itpCost_le_radial_add_tsp O hk (htours O hO)
      have h2 : (1 - 1 / (k : ℝ)) * depotTourCost O (tours O) ≤ depotTourCost O (tours O) := by
        have hnn : 0 ≤ depotTourCost O (tours O) := depotTourCost_nonneg O (tours O)
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        nlinarith
      linarith
    have hsum := Finset.sum_le_sum hcell
    rw [Finset.sum_add_distrib, ← multiDepotItpCost_eq] at hsum
    have hrad : ∑ O ∈ S, radialCost O k (V.filter (fun x ↦ assign x = O)) =
        multiDepotRadialCost S k V := by
      simp_rw [radialCost_eq]
      rw [multiDepotRadialCost_eq, ← Finset.mul_sum]
      congr 1
      have hcongr : ∀ O ∈ S,
          ∑ x ∈ V.filter (fun x ↦ assign x = O), dist O x =
            ∑ x ∈ V.filter (fun x ↦ assign x = O), nearestDepotDist S x := by
        intro O _
        apply Finset.sum_congr rfl
        intro x hx
        have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
        have hax : assign x = O := (Finset.mem_filter.mp hx).2
        rw [← hax, (hassign x hxV).2]
      rw [Finset.sum_congr rfl hcongr]
      exact Finset.sum_fiberwise_of_maps_to (fun x hx ↦ (hassign x hx).1) _
    rw [hrad] at hsum
    exact hsum

/-- **Bompadre–Dror–Orlin Lemma 10** (`main.tex:883`): for any nonempty finite depot set `S`,
customer set `V`, and capacity `k ≥ 1`, an optimal TSP tour on `S ∪ V` has cost at most
`multiDepotCvrpOpt S k V + tspCost S`. -/
theorem multiDepot_tspCost_le_opt_add {S : Finset X} (hS : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (V : Finset X) :
    tspCost (S ∪ V) ≤ multiDepotCvrpOpt S k V + tspCost S := by
  obtain ⟨routes, hp, hopt⟩ := exists_optimal_multiDepotCVRPSolution hS hk V
  obtain ⟨tS, htS, htS_cost⟩ := exists_optimal_tspTour S
  have htS' := isTSPTour_iff.mp htS
  have hsol := isMultiDepotCVRPSolution_iff.mp hp.1
  rw [← hopt, ← htS_cost]
  let spliceAt (O : X) : List X :=
    O :: ((routes.filter (fun r ↦ decide (r.depot = O))).map (fun r ↦ O :: r.customers)).flatten
  let walk : List X := (tS.map spliceAt).flatten
  have hcov : ∀ x ∈ S ∪ V, x ∈ walk := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxV
    · refine List.mem_flatten.mpr ⟨spliceAt x, List.mem_map.mpr ⟨x, (htS'.2 x).2 hxS, rfl⟩, ?_⟩
      exact List.mem_cons_self ..
    · obtain ⟨r, hr, hxr⟩ := hsol.2 x hxV
      have hdepS : r.depot ∈ S := (hsol.1 r hr).1
      refine List.mem_flatten.mpr
        ⟨spliceAt r.depot, List.mem_map.mpr ⟨r.depot, (htS'.2 r.depot).2 hdepS, rfl⟩, ?_⟩
      refine List.mem_cons_of_mem r.depot (List.mem_flatten.mpr ⟨r.depot :: r.customers, ?_,
        List.mem_cons_of_mem r.depot hxr⟩)
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, rfl⟩
  have hsplice_cost : ∀ (O : X) (rs : List (MultiDepotRoute X)),
      (∀ r ∈ rs, r.depot = O) →
      pathCost (O :: (rs.map (fun r ↦ O :: r.customers)).flatten ++ [O]) =
        multiDepotCvrpCost rs := by
    intro O rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro hdep
      have hrO : r.depot = O := hdep r (List.mem_cons_self ..)
      have hih := ih (fun u hu ↦ hdep u (List.mem_cons_of_mem r hu))
      simp only [List.map_cons, List.flatten_cons, multiDepotCvrpCost_cons, hrO]
      have hstep :
          pathCost (O :: (O :: r.customers ++ (rs.map (fun r ↦ O :: r.customers)).flatten) ++ [O]) =
            depotTourCost O r.customers +
              pathCost (O :: (rs.map (fun r ↦ O :: r.customers)).flatten ++ [O]) := by
        have heq :
            O :: (O :: r.customers ++ (rs.map (fun r ↦ O :: r.customers)).flatten) ++ [O] =
              O :: O :: (r.customers ++ ((rs.map (fun r ↦ O :: r.customers)).flatten ++ [O])) := by
          simp
        rw [heq, pathCost_cons_cons, dist_self, zero_add]
        cases rs with
        | nil => simp [depotTourCost_eq]
        | cons r₂ rs₂ =>
          have heq2 :
              O :: (r.customers ++
                  ((List.map (fun r ↦ O :: r.customers) (r₂ :: rs₂)).flatten ++ [O])) =
                (O :: r.customers) ++
                  O :: (r₂.customers ++
                    (List.map (fun r ↦ O :: r.customers) rs₂).flatten ++ [O]) := by simp
          rw [heq2, pathCost_append_cons]
          have htail :
              O :: (List.map (fun r ↦ O :: r.customers) (r₂ :: rs₂)).flatten ++ [O] =
                O :: O :: (r₂.customers ++
                  (List.map (fun r ↦ O :: r.customers) rs₂).flatten ++ [O]) := by simp
          rw [htail, pathCost_cons_cons, dist_self, zero_add, depotTourCost_eq]
      rw [hstep, hih]
  have hpath_splice : ∀ (l : List X) (e : X),
      pathCost ((l.map spliceAt).flatten ++ [e]) ≤
        pathCost (l ++ [e]) +
          (l.map (fun O ↦
            multiDepotCvrpCost (routes.filter (fun r ↦ decide (r.depot = O))))).sum := by
    intro l
    induction l with
    | nil => intro e; simp
    | cons O Os ih =>
      intro e
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
      have hsp := hsplice_cost O (routes.filter (fun r ↦ decide (r.depot = O)))
        (fun r hr ↦ by simpa using (List.mem_filter.mp hr).2)
      have hnext : ∃ b bs, (Os.map spliceAt).flatten ++ [e] = b :: bs ∧
          b = (Os ++ [e]).head (by simp) := by
        cases Os with
        | nil => exact ⟨e, [], by simp, rfl⟩
        | cons O₂ Os₂ =>
          refine ⟨O₂,
            ((routes.filter (fun r ↦ decide (r.depot = O₂))).map
              (fun r ↦ O₂ :: r.customers)).flatten ++ ((Os₂.map spliceAt).flatten ++ [e]),
            ?_, rfl⟩
          simp [spliceAt]
      obtain ⟨b, bs, hbb, hb_eq⟩ := hnext
      have hstep :
          pathCost (spliceAt O ++ ((Os.map spliceAt).flatten ++ [e])) ≤
            pathCost (spliceAt O ++ [O]) + dist O b +
              pathCost ((Os.map spliceAt).flatten ++ [e]) := by
        have hsub : List.Sublist (spliceAt O ++ (b :: bs)) (spliceAt O ++ O :: b :: bs) :=
          (List.Sublist.refl _).append (List.Sublist.cons O (List.Sublist.refl _))
        rw [hbb]
        calc pathCost (spliceAt O ++ b :: bs)
            ≤ pathCost (spliceAt O ++ O :: b :: bs) := pathCost_le_of_sublist hsub
          _ = pathCost (spliceAt O ++ [O]) + pathCost (O :: b :: bs) := pathCost_append_cons _ _ _
          _ = pathCost (spliceAt O ++ [O]) + dist O b + pathCost (b :: bs) := by
            rw [pathCost_cons_cons]; ring
      have hpc_O : pathCost ((O :: Os) ++ [e]) = dist O b + pathCost (Os ++ [e]) := by
        cases Os with
        | nil =>
          simp only [List.nil_append, List.head_cons] at hb_eq
          subst hb_eq
          simp
        | cons O₂ Os₂ =>
          simp only [List.cons_append, List.head_cons] at hb_eq
          subst hb_eq
          simp
      have hih := ih e
      have hsp' : pathCost (spliceAt O ++ [O]) =
          multiDepotCvrpCost (routes.filter (fun r ↦ decide (r.depot = O))) := hsp
      linarith
  have hsum_part :
      (tS.map (fun O ↦ multiDepotCvrpCost (routes.filter (fun r ↦ decide (r.depot = O))))).sum =
        multiDepotCvrpCost routes := by
    have aux : ∀ rs : List (MultiDepotRoute X), (∀ r ∈ rs, r.depot ∈ tS) →
        (tS.map (fun O ↦ multiDepotCvrpCost (rs.filter (fun r ↦ decide (r.depot = O))))).sum =
          multiDepotCvrpCost rs := by
      intro rs
      induction rs with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hdep
        have hr_in : r.depot ∈ tS := hdep r (List.mem_cons_self ..)
        have hih := ih (fun u hu ↦ hdep u (List.mem_cons_of_mem r hu))
        have hsplit_O : ∀ l : List X, l.Nodup →
            (l.map (fun O ↦
              multiDepotCvrpCost ((r :: rs).filter (fun u ↦ decide (u.depot = O))))).sum =
              (if r.depot ∈ l then depotTourCost r.depot r.customers else 0) +
                (l.map (fun O ↦
                  multiDepotCvrpCost (rs.filter (fun u ↦ decide (u.depot = O))))).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons O Os ih_l =>
            intro hnd
            have hO_not : O ∉ Os := (List.nodup_cons.mp hnd).1
            have hih_Os := ih_l (List.nodup_cons.mp hnd).2
            simp only [List.map_cons, List.sum_cons, List.mem_cons]
            by_cases hEq : r.depot = O
            · have hhead :
                  multiDepotCvrpCost ((r :: rs).filter (fun u ↦ decide (u.depot = O))) =
                    depotTourCost r.depot r.customers +
                      multiDepotCvrpCost (rs.filter (fun u ↦ decide (u.depot = O))) := by
                rw [List.filter_cons, decide_eq_true hEq]
                simp [multiDepotCvrpCost_cons]
              rw [hhead, hih_Os]
              simp only [hEq, true_or, hO_not, ↓reduceIte]
              ring
            · have hhead :
                  multiDepotCvrpCost ((r :: rs).filter (fun u ↦ decide (u.depot = O))) =
                    multiDepotCvrpCost (rs.filter (fun u ↦ decide (u.depot = O))) := by
                rw [List.filter_cons, decide_eq_false hEq]
                simp
              rw [hhead, hih_Os]
              simp only [hEq, false_or]
              ring
        rw [hsplit_O tS htS'.1]
        simp only [hr_in, ↓reduceIte, hih, multiDepotCvrpCost_cons]
    exact aux routes (fun r hr ↦ (htS'.2 r.depot).2 (hsol.1 r hr).1)
  have htS_ne : tS ≠ [] := by
    intro h
    obtain ⟨O₀, hO₀⟩ := hS
    have := (htS'.2 O₀).2 hO₀
    rw [h] at this
    exact List.not_mem_nil this
  obtain ⟨O₀, Os, htS_eq⟩ := List.exists_cons_of_ne_nil htS_ne
  have hwalk_head : ∃ ws, walk = O₀ :: ws :=
    ⟨((routes.filter (fun r ↦ decide (r.depot = O₀))).map
        (fun r ↦ O₀ :: r.customers)).flatten ++ (Os.map spliceAt).flatten,
      by simp [walk, htS_eq, spliceAt]⟩
  obtain ⟨ws, hws⟩ := hwalk_head
  have hcyc_le : cycleCost walk ≤ pathCost (walk ++ [O₀]) := by
    rw [hws]
    cases ws with
    | nil => simp
    | cons y ys => simp [cycleCost_cons_cons]
  have hpath_le := hpath_splice tS O₀
  have hts_cyc : pathCost (tS ++ [O₀]) = cycleCost tS := by
    rw [htS_eq]
    cases Os with
    | nil => simp
    | cons y ys => simp [cycleCost_cons_cons]
  have hcost_walk : cycleCost walk ≤ multiDepotCvrpCost routes + cycleCost tS := by
    have : pathCost (walk ++ [O₀]) ≤ cycleCost tS + multiDepotCvrpCost routes := by
      simpa only [walk, hts_cyc, hsum_part] using hpath_le
    linarith
  exact le_trans (tspCost_le_cycleCost_of_subset hcov) hcost_walk

omit [PseudoMetricSpace X] [DecidableEq X] in
/-- Unfolding lemma for `IsPartitionMultiDepotCVRPSolution`. -/
theorem isPartitionMultiDepotCVRPSolution_iff {S : Finset X} {k : ℕ} {V : Finset X}
    {routes : List (MultiDepotRoute X)} :
    IsPartitionMultiDepotCVRPSolution S k V routes ↔
      IsMultiDepotCVRPSolution S k V routes ∧
      (∀ r ∈ routes, r.customers ≠ [] ∧ r.customers.Nodup) ∧
      (routes.map MultiDepotRoute.customers).flatten.Nodup := Iff.rfl

omit [DecidableEq X] in
/-- Multiple-depot radial lower bound: `multiDepotRadialCost S k V ≤ multiDepotCvrpOpt S k V`. -/
theorem multiDepotCvrpOpt_ge_radialCost {S : Finset X} (hS : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (V : Finset X) :
    multiDepotRadialCost S k V ≤ multiDepotCvrpOpt S k V := by
  classical
  obtain ⟨routes, hp, hopt⟩ := exists_optimal_multiDepotCVRPSolution hS hk V
  rw [← hopt]
  have hp' := isPartitionMultiDepotCVRPSolution_iff.mp hp
  have hsol := isMultiDepotCVRPSolution_iff.mp hp'.1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hroute_bound : ∀ r ∈ routes,
      (2 / (k : ℝ)) * (r.customers.map (nearestDepotDist S)).sum ≤
        depotTourCost r.depot r.customers := by
    intro r hr
    have hrS : r.depot ∈ S := (hsol.1 r hr).1
    have hlen : r.customers.length ≤ k := (hsol.1 r hr).2.1
    have hlist_sum : ∀ l : List X,
        (∀ x ∈ l, nearestDepotDist S x ≤ depotTourCost r.depot r.customers / 2) →
        (l.map (nearestDepotDist S)).sum ≤
          (l.length : ℝ) * (depotTourCost r.depot r.customers / 2) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hpt
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hpt a List.mem_cons_self, ih fun x hx ↦ hpt x (List.mem_cons_of_mem a hx)]
    have hpt : ∀ x ∈ r.customers, nearestDepotDist S x ≤ depotTourCost r.depot r.customers / 2 := by
      intro x hx
      have h1 : nearestDepotDist S x ≤ dist r.depot x := nearestDepotDist_le_dist hrS x
      have h2 := two_mul_dist_le_depotTourCost r.depot hx
      linarith
    have hsum := hlist_sum r.customers hpt
    have hnn : 0 ≤ depotTourCost r.depot r.customers / 2 := by
      linarith [depotTourCost_nonneg r.depot r.customers]
    have hle_k : (r.customers.map (nearestDepotDist S)).sum ≤
        (k : ℝ) * (depotTourCost r.depot r.customers / 2) :=
      hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hnn)
    have hmul := mul_le_mul_of_nonneg_left hle_k (show 0 ≤ 2 / (k : ℝ) by positivity)
    have hcancel : (2 / (k : ℝ)) * ((k : ℝ) * (depotTourCost r.depot r.customers / 2)) =
        depotTourCost r.depot r.customers := by field_simp [hkpos.ne']
    linarith
  have hsum_ind : ∀ rs : List (MultiDepotRoute X),
      (∀ r ∈ rs, (2 / (k : ℝ)) * (r.customers.map (nearestDepotDist S)).sum ≤
        depotTourCost r.depot r.customers) →
      (2 / (k : ℝ)) * ((rs.map MultiDepotRoute.customers).flatten.map (nearestDepotDist S)).sum ≤
        multiDepotCvrpCost rs := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro hb
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        multiDepotCvrpCost_cons]
      have hr := hb r List.mem_cons_self
      have hrs := ih fun u hu ↦ hb u (List.mem_cons_of_mem r hu)
      linarith
  have hflat_toFinset : (routes.map MultiDepotRoute.customers).flatten.toFinset = V := by
    ext x
    simp only [List.mem_toFinset, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨c, ⟨r, hr, rfl⟩, hxc⟩
      exact (hsol.1 r hr).2.2 x hxc
    · intro hxV
      obtain ⟨r, hr, hxr⟩ := hsol.2 x hxV
      exact ⟨r.customers, ⟨r, hr, rfl⟩, hxr⟩
  have hsum_eq : ∑ x ∈ V, nearestDepotDist S x =
      ((routes.map MultiDepotRoute.customers).flatten.map (nearestDepotDist S)).sum := by
    rw [← hflat_toFinset]
    exact List.sum_toFinset (nearestDepotDist S) hp'.2.2
  rw [multiDepotRadialCost_eq, hsum_eq]
  exact hsum_ind routes hroute_bound

end MultiDepotAndNewLowerBound

end Papers.arxiv_2109_06958
