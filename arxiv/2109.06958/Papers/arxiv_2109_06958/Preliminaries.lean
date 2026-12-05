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

public import Papers.arxiv_2109_06958.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Deterministic Bounds for CVRP and ITP

This module proves the two classical deterministic bounds from Section 2 of Mathieu and Zhou
(`arXiv:2109.06958`), together with existence of optimal canonical partitioning CVRP solutions and
the exact splitting-pair decomposition of the Iterated Tour Partitioning algorithm.

## Main results

- `refine_cvrpSolution` and `exists_optimal_cvrpSolution`: every feasible CVRP solution can be
  refined to a canonical partitioning solution of no greater cost, and an optimal one exists for
  `1 ≤ k`.
- `cvrpOpt_ge_max_radial_tsp` (`lem:OPT-lower-bound`, Haimovich–Rinnooy Kan 1985):
  `OPT ≥ max(rad, cost(T*))`.
- `cvrpCost_itpRoutes_eq`: exact decomposition of `cvrpCost O (itpRoutes k s c)` into
  `depotTourCost O c` plus the sum of splitting-pair weights.
- `cvrpOpt_le_itpCost` and `itpCost_le_radial_add_tsp` (`lem:ITP-upper-bound`,
  Altinkemer–Gavish 1990): `OPT ≤ ITP(T) ≤ rad + (1 - 1/k) * cost(T)`.
-/

public section

namespace Papers.arxiv_2109_06958

section Preliminaries

variable {X : Type*} [PseudoMetricSpace X]

private def refineGo [DecidableEq X] : List (List X) → Finset X → List (List X)
  | [], _ => []
  | r :: rs, seen =>
    let r' := (r.filter (fun x ↦ decide (x ∉ seen))).dedup
    if r' = [] then refineGo rs seen
    else r' :: refineGo rs (seen ∪ r'.toFinset)

/-- Any feasible CVRP solution can be refined into a canonical partitioning CVRP solution without
increasing its cost. -/
theorem refine_cvrpSolution {O : X} {k : ℕ} {V : Finset X} {routes : List (List X)}
    (hsol : IsCVRPSolution k V routes) :
    ∃ routes', IsPartitionCVRPSolution k V routes' ∧ cvrpCost O routes' ≤ cvrpCost O routes := by
  classical
  rw [isCVRPSolution_iff] at hsol
  have hgo : ∀ (rs : List (List X)) (seen : Finset X),
      (∀ r' ∈ refineGo rs seen, ∃ r ∈ rs, List.Sublist r' r) ∧
      (∀ r' ∈ refineGo rs seen, r' ≠ [] ∧ r'.Nodup) ∧
      (refineGo rs seen).flatten.Nodup ∧
      (∀ x ∈ (refineGo rs seen).flatten, x ∉ seen) ∧
      (∀ x, x ∈ (refineGo rs seen).flatten ↔ x ∉ seen ∧ ∃ r ∈ rs, x ∈ r) ∧
      cvrpCost O (refineGo rs seen) ≤ cvrpCost O rs := by
    intro rs
    induction rs with
    | nil =>
      intro seen
      simp [refineGo]
    | cons r rs ih =>
      intro seen
      unfold refineGo
      set r' := (r.filter (fun x ↦ decide (x ∉ seen))).dedup
      have hr'_sub : List.Sublist r' r := (List.dedup_sublist _).trans List.filter_sublist
      have hr'_nodup : r'.Nodup := List.nodup_dedup _
      have hr'_mem : ∀ x, x ∈ r' ↔ x ∈ r ∧ x ∉ seen := by
        intro x
        simp [r', List.mem_dedup, List.mem_filter]
      by_cases hne : r' = []
      · simp only [hne, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih seen
        refine ⟨fun u hu ↦ ?_, h2, h3, h4, ?_, ?_⟩
        · obtain ⟨w, hw, hsub⟩ := h1 u hu
          exact ⟨w, List.mem_cons_of_mem r hw, hsub⟩
        · intro x
          rw [h5 x]
          constructor
          · rintro ⟨hx, w, hw, hxw⟩
            exact ⟨hx, w, List.mem_cons_of_mem r hw, hxw⟩
          · rintro ⟨hx, w, hw, hxw⟩
            rcases List.mem_cons.mp hw with rfl | hws
            · have : x ∈ r' := (hr'_mem x).2 ⟨hxw, hx⟩
              rw [hne] at this
              exact (List.not_mem_nil this).elim
            · exact ⟨hx, w, hws, hxw⟩
        · have hle : cvrpCost O rs ≤ cvrpCost O (r :: rs) := by
            rw [cvrpCost_cons]
            linarith [depotTourCost_nonneg O r]
          exact le_trans h6 hle
      · simp only [hne, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (seen ∪ r'.toFinset)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hus
          · exact ⟨r, List.mem_cons_self .., hr'_sub⟩
          · obtain ⟨w, hw, hsub⟩ := h1 u hus
            exact ⟨w, List.mem_cons_of_mem r hw, hsub⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hus
          · exact ⟨hne, hr'_nodup⟩
          · exact h2 u hus
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨hr'_nodup, h3, ?_⟩
          intro x hxr' y hyrest hxy
          subst hxy
          have := h4 x hyrest
          simp only [Finset.mem_union, List.mem_toFinset, not_or] at this
          exact this.2 hxr'
        · intro x hx
          rw [List.flatten_cons, List.mem_append] at hx
          rcases hx with hxr' | hxrest
          · exact ((hr'_mem x).1 hxr').2
          · have := h4 x hxrest
            simp only [Finset.mem_union, not_or] at this
            exact this.1
        · intro x
          rw [List.flatten_cons, List.mem_append, h5 x]
          simp only [Finset.mem_union, List.mem_toFinset, not_or]
          constructor
          · rintro (hxr' | ⟨⟨hxs, _⟩, w, hw, hxw⟩)
            · exact ⟨((hr'_mem x).1 hxr').2, r, List.mem_cons_self .., ((hr'_mem x).1 hxr').1⟩
            · exact ⟨hxs, w, List.mem_cons_of_mem r hw, hxw⟩
          · rintro ⟨hxs, w, hw, hxw⟩
            by_cases hxr' : x ∈ r'
            · exact Or.inl hxr'
            · right
              refine ⟨⟨hxs, hxr'⟩, ?_⟩
              rcases List.mem_cons.mp hw with rfl | hws
              · exact (hxr' ((hr'_mem x).2 ⟨hxw, hxs⟩)).elim
              · exact ⟨w, hws, hxw⟩
        · rw [cvrpCost_cons, cvrpCost_cons]
          linarith [depotTourCost_le_of_sublist O hr'_sub]
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hgo routes ∅
  refine ⟨refineGo routes ∅, ?_, h6⟩
  rw [isPartitionCVRPSolution_iff, isCVRPSolution_iff]
  refine ⟨⟨?_, ?_⟩, h2, h3⟩
  · intro r' hr'
    obtain ⟨r, hr, hsub⟩ := h1 r' hr'
    exact ⟨le_trans hsub.length_le (hsol.1 r hr).1,
      fun x hx ↦ (hsol.1 r hr).2 x (hsub.subset hx)⟩
  · intro x hxV
    have hxfl : x ∈ (refineGo routes ∅).flatten := by
      rw [h5 x]
      exact ⟨Finset.notMem_empty x, hsol.2 x hxV⟩
    exact List.mem_flatten.mp hxfl

/-- Existence of an exact optimal canonical partitioning CVRP solution whenever `1 ≤ k`. -/
theorem exists_optimal_cvrpSolution (O : X) {k : ℕ} (hk : 1 ≤ k) (V : Finset X) :
    ∃ routes, IsPartitionCVRPSolution k V routes ∧ cvrpCost O routes = cvrpOpt O k V := by
  classical
  let C_part : Set ℝ :=
    { c | ∃ routes, IsPartitionCVRPSolution k V routes ∧ cvrpCost O routes = c }
  let C_all : Set ℝ :=
    { c | ∃ routes, IsCVRPSolution k V routes ∧ cvrpCost O routes = c }
  have hne_part : C_part.Nonempty := by
    refine ⟨cvrpCost O (V.toList.map (fun x ↦ [x])), V.toList.map (fun x ↦ [x]), ?_, rfl⟩
    rw [isPartitionCVRPSolution_iff, isCVRPSolution_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact ⟨hk, fun y hy ↦ by
        rw [List.mem_singleton.mp hy]
        exact Finset.mem_toList.mp hx⟩
    · intro x hx
      exact ⟨[x], List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, List.mem_singleton_self x⟩
    · intro r hr
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton x⟩
    · have hfl : (V.toList.map (fun x ↦ [x])).flatten = V.toList := by
        induction V.toList with
        | nil => rfl
        | cons a as ih => simp [ih]
      rw [hfl]
      exact V.nodup_toList
  let allNodup : Finset (List X) :=
    V.powerset.biUnion (fun U ↦ U.toList.permutations.toFinset)
  have hpart_mem : ∀ routes, IsPartitionCVRPSolution k V routes →
      routes.length ≤ V.card ∧ ∀ r ∈ routes, r ∈ allNodup := by
    intro routes hp
    rw [isPartitionCVRPSolution_iff, isCVRPSolution_iff] at hp
    have hfl_sub : ∀ x ∈ routes.flatten, x ∈ V := by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
      exact (hp.1.1 r hr).2 x hxr
    have hfl_len : routes.flatten.length ≤ V.card := by
      have : routes.flatten.toFinset ⊆ V := fun x hx ↦ hfl_sub x (List.mem_toFinset.mp hx)
      calc routes.flatten.length
          = routes.flatten.toFinset.card := (List.toFinset_card_of_nodup hp.2.2).symm
        _ ≤ V.card := Finset.card_le_card this
    have hlen : routes.length ≤ routes.flatten.length := by
      have hge1 : ∀ r ∈ routes, 1 ≤ r.length := fun r hr ↦
        List.length_pos_iff.mpr (hp.2.1 r hr).1
      clear hfl_sub hfl_len hp
      induction routes with
      | nil => simp
      | cons r rs ih =>
        simp only [List.length_cons, List.flatten_cons, List.length_append]
        have hr1 := hge1 r (List.mem_cons_self ..)
        have hrs := ih (fun u hu ↦ hge1 u (List.mem_cons_of_mem r hu))
        omega
    refine ⟨le_trans hlen hfl_len, fun r hr ↦ ?_⟩
    simp only [allNodup, Finset.mem_biUnion, Finset.mem_powerset, List.mem_toFinset,
      List.mem_permutations]
    refine ⟨r.toFinset, fun x hx ↦ (hp.1.1 r hr).2 x (List.mem_toFinset.mp hx), ?_⟩
    rw [List.perm_ext_iff_of_nodup (hp.2.1 r hr).2 r.toFinset.nodup_toList]
    intro x
    simp
  have hfin_routes : { routes | IsPartitionCVRPSolution k V routes }.Finite := by
    let B : Set (List (List X)) :=
      ⋃ n ∈ Finset.range (V.card + 1),
        (fun f : Fin n → allNodup ↦ List.ofFn (fun i ↦ (f i : List X))) '' Set.univ
    have hB_fin : B.Finite :=
      (Finset.finite_toSet _).biUnion (fun _ _ ↦ Set.finite_univ.image _)
    refine hB_fin.subset (fun routes hp ↦ ?_)
    obtain ⟨hlen, hmem⟩ := hpart_mem routes hp
    simp only [B, Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨routes.length, Nat.lt_succ_of_le hlen,
      fun i ↦ ⟨routes.get i, hmem _ (List.get_mem _ _)⟩, ?_⟩
    simp
  have hC_part_fin : C_part.Finite := hfin_routes.image (cvrpCost O)
  have hbdd_all : BddBelow C_all := ⟨0, fun _ ⟨rs, _, h⟩ ↦ h ▸ cvrpCost_nonneg O rs⟩
  have hinf_eq : sInf C_all = sInf C_part := by
    apply le_antisymm
    · apply csInf_le_csInf hbdd_all hne_part
      intro c ⟨rs, hp, hc⟩
      exact ⟨rs, (isPartitionCVRPSolution_iff.mp hp).1, hc⟩
    · have hne_all : C_all.Nonempty := by
        obtain ⟨c, rs, hp, hc⟩ := hne_part
        exact ⟨c, rs, (isPartitionCVRPSolution_iff.mp hp).1, hc⟩
      apply le_csInf hne_all
      intro c ⟨rs, hsol, hc⟩
      obtain ⟨rs', hp', hle⟩ := refine_cvrpSolution (O := O) hsol
      exact le_trans (csInf_le hC_part_fin.bddBelow ⟨rs', hp', rfl⟩) (hc ▸ hle)
  have hmem : sInf C_part ∈ C_part := hC_part_fin.isClosed.csInf_mem hne_part hC_part_fin.bddBelow
  obtain ⟨routes, hp, hcost⟩ := hmem
  exact ⟨routes, hp, by
    rw [cvrpOpt_eq_sInf]
    change cvrpCost O routes = sInf C_all
    rw [hinf_eq, hcost]⟩

theorem cvrpOpt_nonneg (O : X) {k : ℕ} (hk : 1 ≤ k) (V : Finset X) :
    0 ≤ cvrpOpt O k V := by
  obtain ⟨routes, _, hcost⟩ := exists_optimal_cvrpSolution O hk V
  rw [← hcost]
  exact cvrpCost_nonneg O routes

/-- **Lemma `lem:OPT-lower-bound`** (Haimovich–Rinnooy Kan 1985): for any customer set `V`,
depot `O`, and capacity `k ≥ 1`, `OPT ≥ max(rad, cost(T*))` where `T*` is an optimal TSP tour on
`V ∪ {O}`. -/
theorem cvrpOpt_ge_max_radial_tsp [DecidableEq X] (O : X) {k : ℕ} (hk : 1 ≤ k) (V : Finset X) :
    max (radialCost O k V) (tspCost (insert O V)) ≤ cvrpOpt O k V := by
  obtain ⟨routes, hp, hopt⟩ := exists_optimal_cvrpSolution O hk V
  rw [isPartitionCVRPSolution_iff, isCVRPSolution_iff] at hp
  rw [← hopt]
  apply max_le
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlist_sum_le : ∀ (c : ℝ) (l : List X), (∀ x ∈ l, dist O x ≤ c) →
        (l.map (dist O)).sum ≤ (l.length : ℝ) * c := by
      intro c l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hpt
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha := hpt a (List.mem_cons_self ..)
        have has := ih (fun x hx ↦ hpt x (List.mem_cons_of_mem a hx))
        linarith
    have hroute_bound : ∀ r ∈ routes,
        (2 / (k : ℝ)) * (r.map (dist O)).sum ≤ depotTourCost O r := by
      intro r hr
      have hlen : r.length ≤ k := (hp.1.1 r hr).1
      have hsum : (r.map (dist O)).sum ≤ (r.length : ℝ) * (depotTourCost O r / 2) :=
        hlist_sum_le (depotTourCost O r / 2) r
          (fun x hx ↦ by linarith [two_mul_dist_le_depotTourCost O hx])
      have hlenR : (r.length : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlen
      have hnn : 0 ≤ depotTourCost O r / 2 := by linarith [depotTourCost_nonneg O r]
      have h2 : (r.map (dist O)).sum ≤ (k : ℝ) * (depotTourCost O r / 2) :=
        le_trans hsum (mul_le_mul_of_nonneg_right hlenR hnn)
      have h3 : (2 / (k : ℝ)) * (r.map (dist O)).sum ≤
          (2 / (k : ℝ)) * ((k : ℝ) * (depotTourCost O r / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (2 / (k : ℝ)) * ((k : ℝ) * (depotTourCost O r / 2)) = depotTourCost O r := by
        field_simp
      linarith
    have hsum_ind : ∀ rs : List (List X),
        (∀ r ∈ rs, (2 / (k : ℝ)) * (r.map (dist O)).sum ≤ depotTourCost O r) →
        (2 / (k : ℝ)) * (rs.flatten.map (dist O)).sum ≤ cvrpCost O rs := by
      intro rs
      induction rs with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hb
        simp only [List.flatten_cons, List.map_append, List.sum_append, cvrpCost_cons]
        have hr := hb r (List.mem_cons_self ..)
        have hrs := ih (fun u hu ↦ hb u (List.mem_cons_of_mem r hu))
        linarith
    have hfl_eq : (routes.flatten.map (dist O)).sum = ∑ x ∈ V, dist O x := by
      have hset : routes.flatten.toFinset = V := by
        ext x
        simp only [List.mem_toFinset, List.mem_flatten]
        constructor
        · rintro ⟨r, hr, hxr⟩
          exact (hp.1.1 r hr).2 x hxr
        · exact hp.1.2 x
      rw [← hset, List.sum_toFinset _ hp.2.2]
    rw [radialCost_eq, ← hfl_eq]
    exact hsum_ind routes hroute_bound
  · let walk : List X := O :: (routes.map (fun r ↦ O :: r)).flatten
    have hcov : ∀ x ∈ insert O V, x ∈ walk := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact List.mem_cons_self ..
      · obtain ⟨r, hr, hxr⟩ := hp.1.2 x hxV
        refine List.mem_cons_of_mem O
          (List.mem_flatten.mpr ⟨O :: r, ?_, List.mem_cons_of_mem O hxr⟩)
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
    have hwalk_cost : cycleCost walk = cvrpCost O routes := by
      have aux : ∀ rs : List (List X),
          pathCost (O :: (rs.map (fun r ↦ O :: r)).flatten ++ [O]) = cvrpCost O rs := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.flatten_cons, cvrpCost_cons]
          have hstep : pathCost (O :: (O :: r ++ (rs.map (fun r ↦ O :: r)).flatten) ++ [O]) =
              depotTourCost O r + pathCost (O :: (rs.map (fun r ↦ O :: r)).flatten ++ [O]) := by
            have heq : O :: (O :: r ++ (rs.map (fun r ↦ O :: r)).flatten) ++ [O] =
                O :: O :: (r ++ ((rs.map (fun r ↦ O :: r)).flatten ++ [O])) := by simp
            rw [heq, pathCost_cons_cons, dist_self, zero_add]
            cases rs with
            | nil => simp [depotTourCost_eq]
            | cons r₂ rs₂ =>
              have heq2 :
                  O :: (r ++ ((List.map (fun r ↦ O :: r) (r₂ :: rs₂)).flatten ++ [O])) =
                    (O :: r) ++ O :: (r₂ ++ (List.map (fun r ↦ O :: r) rs₂).flatten ++ [O]) := by
                simp
              rw [heq2, pathCost_append_cons]
              have htail :
                  O :: (List.map (fun r ↦ O :: r) (r₂ :: rs₂)).flatten ++ [O] =
                    O :: O :: (r₂ ++ (List.map (fun r ↦ O :: r) rs₂).flatten ++ [O]) := by
                simp
              rw [htail, pathCost_cons_cons, dist_self, zero_add, depotTourCost_eq]
          rw [hstep, ih]
      have hcyc : cycleCost walk =
          pathCost (O :: (routes.map (fun r ↦ O :: r)).flatten ++ [O]) := by
        cases hfl : (routes.map (fun r ↦ O :: r)).flatten with
        | nil => simp [walk, hfl]
        | cons y ys => simp [walk, hfl, cycleCost_cons_cons]
      rw [hcyc, aux routes]
    rw [← hwalk_cost]
    exact tspCost_le_cycleCost_of_subset hcov

omit [PseudoMetricSpace X] in
theorem itpRoutes_isCVRPSolution {k s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k)
    {V : Finset X} {c : List X} (hc : IsTSPTour V c) :
    IsCVRPSolution k V (itpRoutes k s c) := by
  rw [isTSPTour_iff] at hc
  rw [isCVRPSolution_iff]
  have hk0 : 0 < k := hk
  have hchunks : ∀ l : List X,
      (∀ r ∈ splitChunks k l, r.length ≤ k ∧ ∀ x ∈ r, x ∈ l) ∧
      (∀ x ∈ l, ∃ r ∈ splitChunks k l, x ∈ r) := by
    intro l
    induction hlen : l.length using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      cases l with
      | nil => simp
      | cons a rest =>
        rw [splitChunks_cons_of_pos hk0]
        have hdrop_len : ((a :: rest).drop k).length < n := by
          rw [← hlen, List.length_drop, List.length_cons]
          omega
        obtain ⟨h1, h2⟩ := ih _ hdrop_len _ rfl
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrest
          · exact ⟨List.length_take_le k (a :: rest),
              fun x hx ↦ List.mem_of_mem_take hx⟩
          · obtain ⟨hl, hmem⟩ := h1 r hrest
            exact ⟨hl, fun x hx ↦ List.mem_of_mem_drop (hmem x hx)⟩
        · intro x hx
          have hcat : (a :: rest).take k ++ (a :: rest).drop k = a :: rest :=
            List.take_append_drop k (a :: rest)
          rw [← hcat, List.mem_append] at hx
          rcases hx with ht | hd
          · exact ⟨(a :: rest).take k, List.mem_cons_self .., ht⟩
          · obtain ⟨r, hr, hxr⟩ := h2 x hd
            exact ⟨r, List.mem_cons_of_mem _ hr, hxr⟩
  cases c with
  | nil =>
    refine ⟨by simp, fun x hxV ↦ ?_⟩
    have := (hc.2 x).2 hxV
    simp at this
  | cons a rest =>
    obtain ⟨h1, h2⟩ := hchunks ((a :: rest).drop s)
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [itpRoutes_cons, List.mem_cons] at hr
      rcases hr with rfl | hrest
      · exact ⟨le_trans (List.length_take_le s _) hsk,
          fun x hx ↦ (hc.2 x).1 (List.mem_of_mem_take hx)⟩
      · obtain ⟨hl, hmem⟩ := h1 r hrest
        exact ⟨hl, fun x hx ↦ (hc.2 x).1 (List.mem_of_mem_drop (hmem x hx))⟩
    · intro x hxV
      have hx : x ∈ a :: rest := (hc.2 x).2 hxV
      have hcat : (a :: rest).take s ++ (a :: rest).drop s = a :: rest :=
        List.take_append_drop s (a :: rest)
      rw [← hcat, List.mem_append] at hx
      rcases hx with ht | hd
      · exact ⟨(a :: rest).take s, by rw [itpRoutes_cons]; exact List.mem_cons_self .., ht⟩
      · obtain ⟨r, hr, hxr⟩ := h2 x hd
        exact ⟨r, by rw [itpRoutes_cons]; exact List.mem_cons_of_mem _ hr, hxr⟩

/-- Exact cost decomposition of a candidate ITP solution `S_s` (`1 ≤ s ≤ k`) as the tour cost plus
the sum of weights of all splitting pairs at positions `j ≡ s - 1 (mod k)`. -/
theorem cvrpCost_itpRoutes_eq (O : X) {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (c : List X) :
    cvrpCost O (itpRoutes k s c) =
      depotTourCost O c +
        ∑ j ∈ (Finset.range (c.length - 1)).filter (fun j ↦ (j + 1) % k = s % k ∧ s ≤ j + 1),
          splitWeight O (c.getD j O) (c.getD (j + 1) O) := by
  have hk0 : 0 < k := hk
  have hsplit_one : ∀ (l : List X) (m : ℕ), 1 ≤ m → m < l.length →
      depotTourCost O (l.take m) + depotTourCost O (l.drop m) =
        depotTourCost O l + splitWeight O (l.getD (m - 1) O) (l.getD m O) := by
    intro l m hm hml
    have htake_ne : l.take m ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [List.length_take, List.length_nil] at hlen
      omega
    have hdrop_ne : l.drop m ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [List.length_drop, List.length_nil] at hlen
      omega
    have htake : l.take m = (l.take m).dropLast ++ [(l.take m).getLast htake_ne] :=
      (List.dropLast_append_getLast htake_ne).symm
    set u := (l.take m).dropLast
    set a := (l.take m).getLast htake_ne
    obtain ⟨b, v, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hl : l = u ++ a :: b :: v := by
      have hcat := (List.take_append_drop m l).symm
      rw [htake, hdrop] at hcat
      simpa [List.append_assoc] using hcat
    have hu_len : u.length = m - 1 := by
      have h1 : (l.take m).length = m := List.length_take_of_le (le_of_lt hml)
      rw [htake, List.length_append, List.length_singleton] at h1
      omega
    have ha : l.getD (m - 1) O = a := by
      rw [hl, ← hu_len]
      simp [List.getD_eq_getElem?_getD]
    have hb : l.getD m O = b := by
      have hm_eq : m = u.length + 1 := by omega
      rw [hl, hm_eq]
      simp [List.getD_eq_getElem?_getD]
    rw [ha, hb, htake, hdrop, hl]
    have hleft : depotTourCost O (u ++ [a]) = pathCost ((O :: u) ++ [a]) + dist a O := by
      rw [depotTourCost_eq]
      have : O :: (u ++ [a]) ++ [O] = (O :: u) ++ a :: [O] := by simp
      rw [this, pathCost_append_cons]
      simp
    have hright : depotTourCost O (b :: v) = dist O b + pathCost (b :: v ++ [O]) := by
      rw [depotTourCost_eq]
      simp
    have hwhole : depotTourCost O (u ++ a :: b :: v) =
        pathCost ((O :: u) ++ [a]) + dist a b + pathCost (b :: v ++ [O]) := by
      rw [depotTourCost_eq]
      have : O :: (u ++ a :: b :: v) ++ [O] = (O :: u) ++ a :: (b :: v ++ [O]) := by simp
      rw [this, pathCost_append_cons]
      simp only [List.cons_append, pathCost_cons_cons]
      ring
    rw [hleft, hright, hwhole, splitWeight_eq, dist_comm a O]
    ring
  have hchunks_eq : ∀ l : List X,
      cvrpCost O (splitChunks k l) =
        depotTourCost O l +
          ∑ j ∈ (Finset.range (l.length - 1)).filter (fun j ↦ (j + 1) % k = 0),
            splitWeight O (l.getD j O) (l.getD (j + 1) O) := by
    intro l
    induction hlen : l.length using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      cases l with
      | nil =>
        have hn : n = 0 := by simpa using hlen.symm
        subst hn
        simp
      | cons a rest =>
        rw [splitChunks_cons_of_pos hk0, cvrpCost_cons]
        by_cases hlt : k < (a :: rest).length
        · have hdrop_lt : ((a :: rest).drop k).length < n := by
            rw [← hlen, List.length_drop, List.length_cons]
            omega
          rw [ih _ hdrop_lt _ rfl]
          have hsp := hsplit_one (a :: rest) k hk hlt
          have hsum_split :
              ∑ j ∈ (Finset.range ((a :: rest).length - 1)).filter (fun j ↦ (j + 1) % k = 0),
                splitWeight O ((a :: rest).getD j O) ((a :: rest).getD (j + 1) O) =
              splitWeight O ((a :: rest).getD (k - 1) O) ((a :: rest).getD k O) +
              ∑ j ∈ (Finset.range (((a :: rest).drop k).length - 1)).filter
                  (fun j ↦ (j + 1) % k = 0),
                splitWeight O (((a :: rest).drop k).getD j O)
                  (((a :: rest).drop k).getD (j + 1) O) := by
            let S := (Finset.range ((a :: rest).length - 1)).filter (fun j ↦ (j + 1) % k = 0)
            have hk_mem : k - 1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              have : k - 1 + 1 = k := by omega
              rw [this, Nat.mod_self]
            rw [← Finset.add_sum_erase _ _ hk_mem]
            congr 1
            · have : k - 1 + 1 = k := by omega
              rw [this]
            · symm
              apply Finset.sum_nbij (fun j ↦ j + k)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_range, List.length_drop] at hj
                simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, by omega, ?_⟩
                rw [show j + k + 1 = (j + 1) + k by omega, Nat.add_mod_right, hj.2]
              · intro j₁ _ j₂ _ h; dsimp only at h; omega
              · intro m hm
                simp only [Finset.mem_coe, S, Finset.mem_erase, Finset.mem_filter,
                  Finset.mem_range] at hm
                have hmk : k ≤ m := by
                  by_contra hlt'
                  push Not at hlt'
                  have hlt1 : m + 1 < k := by omega
                  have := Nat.mod_eq_of_lt hlt1
                  omega
                refine ⟨m - k, ?_, by dsimp only; omega⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_drop]
                refine ⟨by omega, ?_⟩
                have h1 : m - k + 1 + k = m + 1 := by omega
                rw [← Nat.add_mod_right (m - k + 1) k, h1, hm.2.2]
              · intro j _
                have hd1 : (a :: rest).getD (j + k) O = ((a :: rest).drop k).getD j O := by
                  simp [List.getD_eq_getElem?_getD, add_comm]
                have hd2 : (a :: rest).getD (j + k + 1) O =
                    ((a :: rest).drop k).getD (j + 1) O := by
                  simp [List.getD_eq_getElem?_getD, show j + k + 1 = k + (j + 1) by omega]
                rw [hd1, hd2]
          rw [← hlen, hsum_split]
          linarith
        · have hle : (a :: rest).length ≤ k := not_lt.mp hlt
          rw [List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
          simp only [splitChunks_nil, cvrpCost_nil, add_zero]
          have hempty :
              ((Finset.range ((a :: rest).length - 1)).filter (fun j ↦ (j + 1) % k = 0)) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
            intro hj hmod
            have hlt1 : j + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt1] at hmod
            omega
          rw [← hlen, hempty, Finset.sum_empty, add_zero]
  cases c with
  | nil => simp
  | cons a rest =>
    rw [itpRoutes_cons, cvrpCost_cons]
    by_cases hlt : s < (a :: rest).length
    · rw [hchunks_eq ((a :: rest).drop s)]
      have hsp := hsplit_one (a :: rest) s hs hlt
      have hsum_split :
          ∑ j ∈ (Finset.range ((a :: rest).length - 1)).filter
              (fun j ↦ (j + 1) % k = s % k ∧ s ≤ j + 1),
            splitWeight O ((a :: rest).getD j O) ((a :: rest).getD (j + 1) O) =
          splitWeight O ((a :: rest).getD (s - 1) O) ((a :: rest).getD s O) +
          ∑ j ∈ (Finset.range (((a :: rest).drop s).length - 1)).filter
              (fun j ↦ (j + 1) % k = 0),
            splitWeight O (((a :: rest).drop s).getD j O)
              (((a :: rest).drop s).getD (j + 1) O) := by
        let S := (Finset.range ((a :: rest).length - 1)).filter
          (fun j ↦ (j + 1) % k = s % k ∧ s ≤ j + 1)
        have hs_mem : s - 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_, by omega⟩
          have : s - 1 + 1 = s := by omega
          rw [this]
        rw [← Finset.add_sum_erase _ _ hs_mem]
        congr 1
        · have : s - 1 + 1 = s := by omega
          rw [this]
        · symm
          apply Finset.sum_nbij (fun j ↦ j + s)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range, List.length_drop] at hj
            simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, by omega, ?_, by omega⟩
            rw [show j + s + 1 = (j + 1) + s by omega, Nat.add_mod, hj.2, zero_add, Nat.mod_mod]
          · intro j₁ _ j₂ _ h; dsimp only at h; omega
          · intro m hm
            simp only [Finset.mem_coe, S, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_range] at hm
            refine ⟨m - s, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_drop]
            refine ⟨by omega, ?_⟩
            have h1 : (m + 1) % k = s % k := hm.2.2.1
            have h2 : m + 1 = (m - s + 1) + s := by omega
            have h3 : ((m - s + 1) + s) ≡ (0 + s) [MOD k] := by
              change ((m - s + 1) + s) % k = (0 + s) % k
              rw [← h2, zero_add, h1]
            have h4 : (m - s + 1) ≡ 0 [MOD k] := Nat.ModEq.add_right_cancel' s h3
            simpa [Nat.ModEq] using h4
          · intro j _
            have hd1 : (a :: rest).getD (j + s) O = ((a :: rest).drop s).getD j O := by
              simp [List.getD_eq_getElem?_getD, add_comm]
            have hd2 : (a :: rest).getD (j + s + 1) O = ((a :: rest).drop s).getD (j + 1) O := by
              simp [List.getD_eq_getElem?_getD, show j + s + 1 = s + (j + 1) by omega]
            rw [hd1, hd2]
      rw [hsum_split]
      linarith
    · have hle : (a :: rest).length ≤ s := not_lt.mp hlt
      rw [List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
      simp only [splitChunks_nil, cvrpCost_nil, add_zero]
      have hempty :
          ((Finset.range ((a :: rest).length - 1)).filter
            (fun j ↦ (j + 1) % k = s % k ∧ s ≤ j + 1)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hj _
        omega
      rw [hempty, Finset.sum_empty, add_zero]

/-- **Lemma `lem:ITP-upper-bound`, Part 1** (Altinkemer–Gavish 1990): `OPT ≤ ITP(T)`. -/
theorem cvrpOpt_le_itpCost (O : X) {k : ℕ} (hk : 1 ≤ k) {V : Finset X} {c : List X}
    (hc : IsTSPTour V c) :
    cvrpOpt O k V ≤ itpCost O k c := by
  rw [itpCost_eq_inf' O hk]
  apply Finset.le_inf'
  intro i _
  exact cvrpOpt_le_of_isCVRPSolution (itpRoutes_isCVRPSolution hk i.isLt hc)

/-- **Lemma `lem:ITP-upper-bound`, Part 2** (Altinkemer–Gavish 1990): for any traveling salesman
tour `T = (O, c₁, …, cₙ, O)` on `V ∪ {O}` and capacity `k ≥ 1`,
`ITP(T) ≤ rad + (1 - 1 / k) * cost(T)`. -/
theorem itpCost_le_radial_add_tsp (O : X) {k : ℕ} (hk : 1 ≤ k) {V : Finset X} {c : List X}
    (hc : IsTSPTour V c) :
    itpCost O k c ≤ radialCost O k V + (1 - 1 / (k : ℝ)) * depotTourCost O c := by
  classical
  rw [isTSPTour_iff] at hc
  have hk0 : 0 < k := hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  cases c with
  | nil =>
    have hV : V = ∅ := by
      ext x
      simpa using (hc.2 x).symm
    rw [hV]
    have hle := itpCost_le_of_shift O hk0 [] ⟨0, hk0⟩
    simpa [radialCost_eq] using hle
  | cons a rest =>
    set c := a :: rest
    have havg : (k : ℝ) * itpCost O k c ≤ ∑ i : Fin k, cvrpCost O (itpRoutes k (i.val + 1) c) := by
      calc (k : ℝ) * itpCost O k c
          = ∑ _i : Fin k, itpCost O k c := by simp
        _ ≤ ∑ i : Fin k, cvrpCost O (itpRoutes k (i.val + 1) c) :=
            Finset.sum_le_sum fun i _ ↦ itpCost_le_of_shift O hk0 c i
    have hsum_eq :
        ∑ i : Fin k, cvrpCost O (itpRoutes k (i.val + 1) c) =
          (k : ℝ) * depotTourCost O c +
            ∑ j ∈ Finset.range (c.length - 1),
              splitWeight O (c.getD j O) (c.getD (j + 1) O) := by
      have hterm : ∀ i : Fin k,
          cvrpCost O (itpRoutes k (i.val + 1) c) =
            depotTourCost O c +
              ∑ j ∈ (Finset.range (c.length - 1)).filter
                  (fun j ↦ (j + 1) % k = (i.val + 1) % k),
                splitWeight O (c.getD j O) (c.getD (j + 1) O) := by
        intro i
        rw [cvrpCost_itpRoutes_eq O hk (Nat.succ_pos i.val) c]
        congr 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro _
        constructor
        · exact fun h ↦ h.1
        · intro hmod
          refine ⟨hmod, ?_⟩
          have hi : i.val + 1 ≤ k := i.isLt
          by_cases hik : i.val + 1 = k
          · rw [hik, Nat.mod_self] at hmod
            have hpos : 0 < j + 1 := Nat.succ_pos j
            have hdvd : k ∣ j + 1 := Nat.dvd_of_mod_eq_zero hmod
            have := Nat.le_of_dvd hpos hdvd
            omega
          · have hlt : i.val + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt] at hmod
            have hle := Nat.mod_le (j + 1) k
            omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      let f : ℕ → Fin k := fun j ↦
        if h0 : (j + 1) % k = 0 then ⟨k - 1, by omega⟩
        else ⟨(j + 1) % k - 1, by have := Nat.mod_lt (j + 1) hk; omega⟩
      have hfib : ∀ i : Fin k,
          (Finset.range (c.length - 1)).filter (fun j ↦ (j + 1) % k = (i.val + 1) % k) =
          (Finset.range (c.length - 1)).filter (fun j ↦ f j = i) := by
        intro i
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro _
        have hi : i.val < k := i.isLt
        by_cases h0 : (j + 1) % k = 0
        · simp only [f, h0, ↓reduceDIte, Fin.ext_iff]
          constructor
          · intro hmod
            by_cases hik : i.val + 1 = k
            · omega
            · have hik' : i.val + 1 < k := by omega
              rw [Nat.mod_eq_of_lt hik'] at hmod
              omega
          · intro heq
            have : i.val + 1 = k := by omega
            rw [this, Nat.mod_self]
        · simp only [f, h0, ↓reduceDIte, Fin.ext_iff]
          have hlt := Nat.mod_lt (j + 1) hk
          have hpos : 1 ≤ (j + 1) % k := Nat.pos_of_ne_zero h0
          constructor
          · intro hmod
            by_cases hik : i.val + 1 = k
            · rw [hik, Nat.mod_self] at hmod
              exact (h0 hmod).elim
            · have hik' : i.val + 1 < k := by omega
              rw [Nat.mod_eq_of_lt hik'] at hmod
              omega
          · intro heq
            have hik : i.val + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hik]
            omega
      simp_rw [hfib]
      exact Finset.sum_fiberwise (Finset.range (c.length - 1)) f
        (fun j ↦ splitWeight O (c.getD j O) (c.getD (j + 1) O))
    have htele :
        ∑ j ∈ Finset.range (c.length - 1), splitWeight O (c.getD j O) (c.getD (j + 1) O) =
          2 * (c.map (dist O)).sum - depotTourCost O c := by
      have hpath : ∀ l : List X, l ≠ [] →
          ∑ j ∈ Finset.range (l.length - 1), dist (l.getD j O) (l.getD (j + 1) O) = pathCost l := by
        intro l
        induction l with
        | nil => intro h; exact (h rfl).elim
        | cons x xs ih =>
          intro _
          cases xs with
          | nil => simp
          | cons y ys =>
            have h1 := ih (List.cons_ne_nil y ys)
            simp only [List.length_cons, Nat.add_sub_cancel] at h1 ⊢
            rw [Finset.sum_range_succ']
            simp only [List.getD_cons_zero, List.getD_cons_succ, pathCost_cons_cons]
            have hcongr :
                ∑ j ∈ Finset.range ys.length, dist ((y :: ys).getD j O) (ys.getD j O) =
                  ∑ j ∈ Finset.range ys.length,
                    dist ((y :: ys).getD j O) ((y :: ys).getD (j + 1) O) :=
              Finset.sum_congr rfl fun j _ ↦ by simp
            linarith
      have hsum_ell : ∀ l : List X,
          ∑ j ∈ Finset.range l.length, dist O (l.getD j O) = (l.map (dist O)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          linarith
      have hdepot : depotTourCost O c =
          dist O (c.getD 0 O) + pathCost c + dist O (c.getD (c.length - 1) O) := by
        rw [depotTourCost_eq]
        have hne : c ≠ [] := List.cons_ne_nil a rest
        rw [pathCost_cons_append_singleton]
        have hlast : (O :: c).getLast (List.cons_ne_nil _ _) = c.getLast hne := by simp [c]
        have hlast_eq : c.getLast hne = c.getD (c.length - 1) O := by
          rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD]
          have hlt : c.length - 1 < c.length := by simp [c]
          simp [hlt]
        rw [hlast, hlast_eq, dist_comm (c.getD (c.length - 1) O) O]
        simp only [c, pathCost_cons_cons, List.getD_cons_zero]
      have hsum1 : ∑ j ∈ Finset.range (c.length - 1), dist O (c.getD j O) =
          (c.map (dist O)).sum - dist O (c.getD (c.length - 1) O) := by
        have := hsum_ell c
        have hlen : c.length = (c.length - 1) + 1 := by simp [c]
        conv_lhs at this => rw [hlen, Finset.sum_range_succ]
        linarith
      have hsum2 : ∑ j ∈ Finset.range (c.length - 1), dist O (c.getD (j + 1) O) =
          (c.map (dist O)).sum - dist O (c.getD 0 O) := by
        have := hsum_ell c
        have hlen : c.length = (c.length - 1) + 1 := by simp [c]
        conv_lhs at this => rw [hlen, Finset.sum_range_succ']
        linarith
      simp only [splitWeight_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsum1, hsum2, hpath c (List.cons_ne_nil a rest), hdepot]
      ring
    have hmap_sum : (c.map (dist O)).sum = ∑ x ∈ V, dist O x := by
      have hset : c.toFinset = V := by
        ext x
        simpa [List.mem_toFinset] using hc.2 x
      rw [← hset, List.sum_toFinset _ hc.1]
    have hcomb : (k : ℝ) * itpCost O k c ≤
        2 * (∑ x ∈ V, dist O x) + ((k : ℝ) - 1) * depotTourCost O c := by
      linarith [havg, hsum_eq, htele, hmap_sum]
    have hdiv : itpCost O k c ≤
        (2 * (∑ x ∈ V, dist O x) + ((k : ℝ) - 1) * depotTourCost O c) / (k : ℝ) :=
      (le_div_iff₀ hkpos).mpr (by linarith)
    have hrhs : (2 * (∑ x ∈ V, dist O x) + ((k : ℝ) - 1) * depotTourCost O c) / (k : ℝ) =
        radialCost O k V + (1 - 1 / (k : ℝ)) * depotTourCost O c := by
      rw [radialCost_eq]
      field_simp
    linarith

end Preliminaries

end Papers.arxiv_2109_06958
