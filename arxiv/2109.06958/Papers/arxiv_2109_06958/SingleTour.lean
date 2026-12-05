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

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Tour Structural Analysis (`lem:single-tour`)

This module proves Lemma `lem:single-tour` from Section 4.1 of Mathieu and Zhou
(`arXiv:2109.06958`), together with an unrestricted tour-size variant, an `m ≥ 1` variant used in
`thm:new-lower-bound`, and two compiling formalization-note witnesses illustrating the `m = 2`
boundary and why dropping the last visited vertex of `W⁺` fails at `m = 3`.

## Main results

- `exists_subset_nnDist_sum_le_pathCost`: for any duplicate-free path `z` of length `≥ 3`, dropping
  either the first or last vertex yields `W` with `|W| = z.length - 1 ≥ 2` and
  `∑_{x ∈ W} nnDist x (W \ {x}) ≤ pathCost z`.
- `single_tour_lower_bound` (`lem:single-tour`): sharp form under `2 ≤ (λ + ε) * m` guaranteeing
  `|W| ≥ 2` (so every `W \ {x}` is nonempty).
- `single_tour_lower_bound_any_size`: `m ≥ 1` form used directly in `thm:new-lower-bound`.
- `single_tour_lower_bound_all`: unrestricted `m ≥ 1` variant measuring nearest neighbors in
  `{y₁, …, yₘ} \ {x}`.
- `single_tour_m2_counterexample` and `single_tour_drop_last_counterexample`: compiling witnesses.
-/

public section

namespace Papers.arxiv_2109_06958

section SingleTour

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- Core path-to-nearest-neighbor inequality: for any duplicate-free list `z` of length at least
`3`, dropping either the first or last vertex yields a subset `W` of size `z.length - 1 ≥ 2` such
that `∑_{x ∈ W} nnDist x (W.erase x) ≤ pathCost z`. -/
theorem exists_subset_nnDist_sum_le_pathCost {z : List X} (hnodup : z.Nodup)
    (hlen : 3 ≤ z.length) :
    ∃ W : Finset X, W ⊆ z.toFinset ∧ W.card = z.length - 1 ∧ 2 ≤ W.card ∧
      ∑ x ∈ W, nnDist x (W.erase x) ≤ pathCost z := by
  have hright : ∀ (p : List X) (a b : X), (a :: b :: p).Nodup →
      ∑ x ∈ (a :: b :: p).toFinset, nnDist x ((a :: b :: p).toFinset.erase x) ≤
        dist a b + pathCost (a :: b :: p) := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro a b hnd'
      have hab : a ≠ b := by simpa [List.nodup_cons] using hnd'
      have hset : ([a, b] : List X).toFinset = {a, b} := by simp
      rw [hset, Finset.sum_pair hab]
      have h1 : nnDist a (({a, b} : Finset X).erase a) ≤ dist a b :=
        nnDist_le_dist (by simp [hab.symm])
      have h2 : nnDist b (({a, b} : Finset X).erase b) ≤ dist b a :=
        nnDist_le_dist (by simp [hab])
      rw [dist_comm b a] at h2
      simp only [pathCost_cons_cons, pathCost_singleton, add_zero]
      linarith
    | append_singleton p' d ih_r =>
      intro a b hnd'
      have heq : a :: b :: (p' ++ [d]) = (a :: b :: p') ++ [d] := rfl
      rw [heq] at hnd' ⊢
      have hnd_pre : (a :: b :: p').Nodup := (List.nodup_append.mp hnd').1
      have hd_not : d ∉ a :: b :: p' := by
        intro hd
        exact (List.nodup_append.mp hnd').2.2 d hd d (List.mem_singleton_self d) rfl
      set S' := (a :: b :: p').toFinset
      have hset : ((a :: b :: p') ++ [d]).toFinset = insert d S' := by
        ext x; simp [S']; tauto
      have hd_notS : d ∉ S' := by simpa [S'] using hd_not
      rw [hset, Finset.sum_insert hd_notS]
      have hlast_mem : (a :: b :: p').getLast (List.cons_ne_nil _ _) ∈ S' :=
        List.mem_toFinset.mpr (List.getLast_mem _)
      have h_d : nnDist d ((insert d S').erase d) ≤
          dist ((a :: b :: p').getLast (List.cons_ne_nil _ _)) d := by
        rw [Finset.erase_insert hd_notS, dist_comm]
        exact nnDist_le_dist hlast_mem
      have h_pre_sum :
          ∑ x ∈ S', nnDist x ((insert d S').erase x) ≤
            ∑ x ∈ S', nnDist x (S'.erase x) := by
        apply Finset.sum_le_sum
        intro x hx
        have hne : (S'.erase x).Nonempty := by
          have hcard : 2 ≤ S'.card := by
            rw [List.toFinset_card_of_nodup hnd_pre]
            simp
          have hcard_er : 1 ≤ (S'.erase x).card := by
            rw [Finset.card_erase_of_mem hx]
            omega
          exact Finset.card_pos.mp hcard_er
        apply nnDist_anti hne
        intro y hy
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, Finset.mem_insert_of_mem hy.2⟩
      have h_ih := ih_r a b hnd_pre
      have h_pc : pathCost ((a :: b :: p') ++ [d]) =
          pathCost (a :: b :: p') +
            dist ((a :: b :: p').getLast (List.cons_ne_nil _ _)) d :=
        pathCost_cons_append_singleton a d (b :: p')
      linarith
  cases z with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      have hne_z : rest' ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      set d := rest'.getLast hne_z
      set mid := rest'.dropLast
      have hrest' : rest' = mid ++ [d] := (List.dropLast_append_getLast hne_z).symm
      have hz_eq : a :: b :: rest' = (a :: b :: mid) ++ [d] := by rw [hrest']; rfl
      set prev := (a :: b :: mid).getLast (List.cons_ne_nil _ _)
      by_cases hcmp : dist a b ≤ dist prev d
      · have hnd_m : (a :: b :: mid).Nodup := by
          rw [hz_eq] at hnodup
          exact (List.nodup_append.mp hnodup).1
        refine ⟨(a :: b :: mid).toFinset, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [hz_eq]
          simp only [List.mem_toFinset, List.mem_append] at hx ⊢
          exact Or.inl hx
        · rw [List.toFinset_card_of_nodup hnd_m, hz_eq, List.length_append, List.length_singleton]
          omega
        · rw [List.toFinset_card_of_nodup hnd_m]
          simp
        · have h1 := hright mid a b hnd_m
          have h2 : pathCost (a :: b :: rest') = pathCost (a :: b :: mid) + dist prev d := by
            rw [hz_eq]
            exact pathCost_cons_append_singleton a d (b :: mid)
          linarith
      · have hcmp' : dist prev d ≤ dist a b := le_of_not_ge hcmp
        have hrev_eq : (b :: rest').reverse = d :: (b :: mid).reverse := by
          rw [hrest']
          simp [List.reverse_append]
        have hrev_cons : ∃ c rest_r, (b :: rest').reverse = d :: c :: rest_r ∧ c = prev := by
          cases hmid : mid.reverse with
          | nil =>
            have hmid_nil : mid = [] := List.reverse_eq_nil_iff.mp hmid
            refine ⟨b, [], ?_, ?_⟩
            · rw [hrev_eq, hmid_nil]; rfl
            · simp [prev, hmid_nil]
          | cons c cs =>
            have hmid_ne : mid ≠ [] := by
              intro h; rw [h] at hmid; simp at hmid
            have hc_eq : c = mid.getLast hmid_ne := by
              have := congrArg List.head? hmid
              rw [List.head?_reverse, List.getLast?_eq_some_getLast hmid_ne] at this
              simpa using this.symm
            refine ⟨c, cs ++ [b], ?_, ?_⟩
            · rw [hrev_eq, List.reverse_cons, hmid]; rfl
            · simp [prev, hmid_ne, hc_eq]
        obtain ⟨c, rest_r, hrev_br, hc_eq⟩ := hrev_cons
        have hnd_br : (b :: rest').Nodup := (List.nodup_cons.mp hnodup).2
        have hnd_rev : (d :: c :: rest_r).Nodup := by
          rw [← hrev_br]
          exact List.nodup_reverse.mpr hnd_br
        have htoFin : (b :: rest').toFinset = (d :: c :: rest_r).toFinset := by
          rw [← hrev_br]
          ext x
          simp
        refine ⟨(b :: rest').toFinset, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_toFinset, List.mem_cons] at hx ⊢
          exact Or.inr hx
        · rw [List.toFinset_card_of_nodup hnd_br]
          simp
        · rw [List.toFinset_card_of_nodup hnd_br]
          have : 1 ≤ rest'.length := List.length_pos_iff.mpr hne_z
          simp; omega
        · rw [htoFin]
          have h1 := hright rest_r d c hnd_rev
          have hpc_rev : pathCost (d :: c :: rest_r) = pathCost (b :: rest') := by
            rw [← hrev_br, pathCost_reverse]
          rw [hpc_rev, hc_eq, dist_comm d prev] at h1
          rw [hc_eq]
          simp only [pathCost_cons_cons]
          linarith

private theorem card_high_points_gt {O : X} {y : List X} (hnodup : y.Nodup) (hne : y ≠ [])
    {lam eps : ℝ} (hsum : lam + eps < 1) :
    let L := (1 / (y.length : ℝ)) * ∑ x ∈ y.toFinset, dist O x
    let hVne : y.toFinset.Nonempty := ⟨y.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
    let Delta := y.toFinset.sup' hVne (fun x ↦ dist O x) - L
    let thresh := L - ((lam + eps) / (1 - lam - eps)) * Delta
    (lam + eps) * (y.length : ℝ) <
      ((y.filter (fun x ↦ decide (thresh ≤ dist O x))).length : ℝ) := by
  intro L hVne Delta thresh
  set c := lam + eps
  have h1c : 0 < 1 - c := by linarith
  have hm_pos : (0 : ℝ) < (y.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  have hcard : y.toFinset.card = y.length := List.toFinset_card_of_nodup hnodup
  have hDelta_nonneg : 0 ≤ Delta := by
    have havg : ∑ x ∈ y.toFinset, dist O x ≤
        ∑ _x ∈ y.toFinset, y.toFinset.sup' hVne (fun x ↦ dist O x) :=
      Finset.sum_le_sum fun x hx ↦ Finset.le_sup' (fun z ↦ dist O z) hx
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at havg
    have hle : L ≤ y.toFinset.sup' hVne (fun x ↦ dist O x) := by
      dsimp only [L]
      rw [one_div, inv_mul_le_iff₀ hm_pos]
      exact havg
    linarith
  set z := y.filter (fun x ↦ decide (thresh ≤ dist O x))
  have hz_card : (z.length : ℝ) = ((y.toFinset.filter (fun x ↦ thresh ≤ dist O x)).card : ℝ) := by
    have hnd_z : z.Nodup := hnodup.filter _
    rw [← List.toFinset_card_of_nodup hnd_z]
    congr 2
    ext x
    simp [z]
  by_cases hD0 : Delta = 0
  · have hthresh : thresh = L := by simp [thresh, hD0]
    have hall : ∀ x ∈ y.toFinset, dist O x = L := by
      have hle : ∀ x ∈ y.toFinset, dist O x ≤ L := by
        intro x hx
        have := Finset.le_sup' (fun u ↦ dist O u) hx
        linarith
      have hsum_eq : ∑ x ∈ y.toFinset, dist O x = ∑ _x ∈ y.toFinset, L := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        dsimp only [L]
        field_simp
      intro x hx
      by_contra hne_x
      have hlt_x : dist O x < L := lt_of_le_of_ne (hle x hx) hne_x
      have hstrict : ∑ u ∈ y.toFinset, dist O u < ∑ _u ∈ y.toFinset, L :=
        Finset.sum_lt_sum (fun u hu ↦ hle u hu) ⟨x, hx, hlt_x⟩
      linarith
    have hz_all : y.toFinset.filter (fun x ↦ thresh ≤ dist O x) = y.toFinset := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      rw [hthresh, hall x hx]
    rw [hz_card, hz_all, hcard]
    nlinarith
  · have hDpos : 0 < Delta := lt_of_le_of_ne hDelta_nonneg (Ne.symm hD0)
    set A := y.toFinset.filter (fun x ↦ thresh ≤ dist O x)
    set B := y.toFinset.filter (fun x ↦ ¬ thresh ≤ dist O x)
    have hsplit_sum :
        ∑ x ∈ y.toFinset, dist O x = (∑ x ∈ A, dist O x) + ∑ x ∈ B, dist O x :=
      (Finset.sum_filter_add_sum_filter_not y.toFinset (fun x ↦ thresh ≤ dist O x) _).symm
    have hsplit_card : A.card + B.card = y.length := by
      have h := Finset.sum_filter_add_sum_filter_not y.toFinset
        (fun x ↦ thresh ≤ dist O x) (fun _ ↦ (1 : ℕ))
      simpa [A, B, hcard] using h
    by_cases hB : B.Nonempty
    · have hA_le : ∑ x ∈ A, dist O x ≤ (A.card : ℝ) * (L + Delta) := by
        calc ∑ x ∈ A, dist O x
            ≤ ∑ _x ∈ A, (L + Delta) := Finset.sum_le_sum fun x hx ↦ by
              have hxV : x ∈ y.toFinset := (Finset.mem_filter.mp hx).1
              have := Finset.le_sup' (fun u ↦ dist O u) hxV
              linarith
          _ = (A.card : ℝ) * (L + Delta) := by simp; ring
      have hB_lt : ∑ x ∈ B, dist O x < (B.card : ℝ) * thresh := by
        calc ∑ x ∈ B, dist O x
            < ∑ _x ∈ B, thresh := Finset.sum_lt_sum_of_nonempty hB fun x hx ↦
              lt_of_not_ge (Finset.mem_filter.mp hx).2
          _ = (B.card : ℝ) * thresh := by simp
      have hmL : (y.length : ℝ) * L = ∑ x ∈ y.toFinset, dist O x := by
        dsimp only [L]
        field_simp
      have hcardR : (B.card : ℝ) = (y.length : ℝ) - (A.card : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hsplit_card
        push_cast at h
        linarith
      rw [hcardR] at hB_lt
      have hstrict : (y.length : ℝ) * L < (A.card : ℝ) * (L + Delta) +
          ((y.length : ℝ) - (A.card : ℝ)) * thresh := by
        linarith
      have hdiff :
          (A.card : ℝ) * (L + Delta) + ((y.length : ℝ) - (A.card : ℝ)) * thresh -
            (y.length : ℝ) * L =
          ((A.card : ℝ) - c * (y.length : ℝ)) * (Delta / (1 - c)) := by
        dsimp only [thresh, c]
        have h1c' : (1 : ℝ) - lam - eps ≠ 0 := by linarith
        have h1c'' : (1 : ℝ) - (lam + eps) = 1 - lam - eps := by ring
        rw [h1c'']
        field_simp [h1c']
        ring
      have hprod_pos : 0 < ((A.card : ℝ) - c * (y.length : ℝ)) * (Delta / (1 - c)) := by
        linarith
      have hfac_pos : 0 < Delta / (1 - c) := div_pos hDpos h1c
      have hgt : c * (y.length : ℝ) < (A.card : ℝ) := by
        nlinarith
      simpa only [hz_card, A, c] using hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hA_card : A.card = y.length := by
        rw [hB, Finset.card_empty, add_zero] at hsplit_card
        exact hsplit_card
      rw [hz_card]
      change c * (y.length : ℝ) < (A.card : ℝ)
      rw [hA_card]
      nlinarith

/-- **Lemma `lem:single-tour`** (`main.tex:678-687`): for any tour `T = (O, y₁, …, yₘ, O)` starting
and ending at `O` with distinct vertices `y`, constants `lam, eps` with `lam + eps < 1`, and
`2 ≤ (lam + eps) * m`, there exists `W ⊆ {y₁, …, yₘ}` of cardinality `|W| ≥ 2` and
`|W| > (lam + eps) * m - 1` such that
`cost(T) ≥ 2 * (L - ((lam + eps) / (1 - lam - eps)) * Δ) + ∑_{x ∈ W} nnDist x (W \ {x})`. -/
theorem single_tour_lower_bound (O : X) {y : List X} (hnodup : y.Nodup) (hne : y ≠ [])
    {lam eps : ℝ} (hsum : lam + eps < 1) (hm : 2 ≤ (lam + eps) * (y.length : ℝ)) :
    let L := (1 / (y.length : ℝ)) * ∑ x ∈ y.toFinset, dist O x
    let hVne : y.toFinset.Nonempty := ⟨y.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
    let Delta := y.toFinset.sup' hVne (fun x ↦ dist O x) - L
    ∃ W : Finset X, W ⊆ y.toFinset ∧ 2 ≤ W.card ∧
      (lam + eps) * (y.length : ℝ) - 1 < (W.card : ℝ) ∧
      2 * (L - ((lam + eps) / (1 - lam - eps)) * Delta) +
        ∑ x ∈ W, nnDist x (W.erase x) ≤ depotTourCost O y := by
  intro L hVne Delta
  set thresh := L - ((lam + eps) / (1 - lam - eps)) * Delta
  set z := y.filter (fun x ↦ decide (thresh ≤ dist O x))
  have hz_gt : (lam + eps) * (y.length : ℝ) < (z.length : ℝ) :=
    card_high_points_gt hnodup hne hsum
  have hz_ge3 : 3 ≤ z.length := by
    have h2lt : (2 : ℝ) < (z.length : ℝ) := lt_of_le_of_lt hm hz_gt
    have h2ltN : 2 < z.length := by exact_mod_cast h2lt
    omega
  have hz_nodup : z.Nodup := hnodup.filter _
  obtain ⟨W, hWz, hWcard, hWge2, hWcost⟩ := exists_subset_nnDist_sum_le_pathCost hz_nodup hz_ge3
  refine ⟨W, hWz.trans (fun x hx ↦ ?_), hWge2, ?_, ?_⟩
  · simp only [z, List.mem_toFinset, List.mem_filter] at hx ⊢
    exact hx.1
  · have hWcardR : (W.card : ℝ) = (z.length : ℝ) - 1 := by
      rw [hWcard, Nat.cast_sub (by omega : 1 ≤ z.length), Nat.cast_one]
    linarith
  · have hcost_le : depotTourCost O z ≤ depotTourCost O y :=
      depotTourCost_le_of_sublist O List.filter_sublist
    have hz_ne : z ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨u, us, hzu⟩ := List.exists_cons_of_ne_nil hz_ne
    have hdepot_z : depotTourCost O z =
        dist O u + pathCost z + dist (z.getLast hz_ne) O := by
      rw [depotTourCost_eq, pathCost_cons_append_singleton]
      have hlast : (O :: z).getLast (List.cons_ne_nil _ _) = z.getLast hz_ne := by simp [hzu]
      have hpc : pathCost (O :: z) = dist O u + pathCost z := by
        rw [hzu, pathCost_cons_cons]
      rw [hlast, hpc]
    have hu_ge : thresh ≤ dist O u := by
      have hu_mem : u ∈ z := by rw [hzu]; exact List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.mp hu_mem).2
    have hlast_ge : thresh ≤ dist (z.getLast hz_ne) O := by
      rw [dist_comm]
      exact of_decide_eq_true (List.mem_filter.mp (List.getLast_mem hz_ne)).2
    linarith

/-- Tour-level bound valid for every nonempty tour (`m ≥ 1`) with no size threshold, losing at most
`2` points from `(lam + eps) * m` and guaranteeing `W = ∅ ∨ 2 ≤ W.card`. -/
theorem single_tour_lower_bound_any_size (O : X) {y : List X} (hnodup : y.Nodup) (hne : y ≠ [])
    {lam eps : ℝ} (hpos : 0 < lam + eps) (hsum : lam + eps < 1) :
    let L := (1 / (y.length : ℝ)) * ∑ x ∈ y.toFinset, dist O x
    let hVne : y.toFinset.Nonempty := ⟨y.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
    let Delta := y.toFinset.sup' hVne (fun x ↦ dist O x) - L
    ∃ W : Finset X, W ⊆ y.toFinset ∧ (W = ∅ ∨ 2 ≤ W.card) ∧
      (lam + eps) * (y.length : ℝ) - 2 < (W.card : ℝ) ∧
      2 * (L - ((lam + eps) / (1 - lam - eps)) * Delta) +
        ∑ x ∈ W, nnDist x (W.erase x) ≤ depotTourCost O y := by
  intro L hVne Delta
  by_cases hm : 2 ≤ (lam + eps) * (y.length : ℝ)
  · obtain ⟨W, hsub, hge2, hcard, hcost⟩ := single_tour_lower_bound O hnodup hne hsum hm
    exact ⟨W, hsub, Or.inr hge2, by linarith, hcost⟩
  · push Not at hm
    refine ⟨∅, Finset.empty_subset _, Or.inl rfl, by simp; linarith, ?_⟩
    simp only [Finset.sum_empty, add_zero]
    obtain ⟨xmax, hxmax, hsup⟩ := Finset.exists_mem_eq_sup' hVne (fun x ↦ dist O x)
    have h2 : 2 * (L + Delta) ≤ depotTourCost O y := by
      have hle := two_mul_dist_le_depotTourCost O (List.mem_toFinset.mp hxmax)
      have heq : L + Delta = dist O xmax := by dsimp only [Delta]; rw [hsup]; ring
      linarith
    have hDelta_nn : 0 ≤ Delta := by
      have hm_pos : (0 : ℝ) < (y.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
      have hcard : y.toFinset.card = y.length := List.toFinset_card_of_nodup hnodup
      have havg : ∑ x ∈ y.toFinset, dist O x ≤
          ∑ _x ∈ y.toFinset, y.toFinset.sup' hVne (fun x ↦ dist O x) :=
        Finset.sum_le_sum fun x hx ↦ Finset.le_sup' (fun z ↦ dist O z) hx
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at havg
      have hle : L ≤ y.toFinset.sup' hVne (fun x ↦ dist O x) := by
        dsimp only [L]
        rw [one_div, inv_mul_le_iff₀ hm_pos]
        exact havg
      linarith
    have hfac_nn : 0 ≤ (lam + eps) / (1 - lam - eps) :=
      div_nonneg (le_of_lt hpos) (by linarith)
    nlinarith

/-- Unrestricted variant of `lem:single-tour` valid for all nonempty tours `y` when nearest-neighbor
distances are measured against `{y₁, …, yₘ} \ {x}`. -/
theorem single_tour_lower_bound_all (O : X) {y : List X} (hnodup : y.Nodup) (hne : y ≠ [])
    {lam eps : ℝ} (hsum : lam + eps < 1) :
    let L := (1 / (y.length : ℝ)) * ∑ x ∈ y.toFinset, dist O x
    let hVne : y.toFinset.Nonempty := ⟨y.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
    let Delta := y.toFinset.sup' hVne (fun x ↦ dist O x) - L
    ∃ W : Finset X, W ⊆ y.toFinset ∧
      (lam + eps) * (y.length : ℝ) - 1 < (W.card : ℝ) ∧
      2 * (L - ((lam + eps) / (1 - lam - eps)) * Delta) +
        ∑ x ∈ W, nnDist x (y.toFinset.erase x) ≤ depotTourCost O y := by
  intro L hVne Delta
  set thresh := L - ((lam + eps) / (1 - lam - eps)) * Delta
  set z := y.filter (fun x ↦ decide (thresh ≤ dist O x))
  have hz_gt : (lam + eps) * (y.length : ℝ) < (z.length : ℝ) :=
    card_high_points_gt hnodup hne hsum
  have hz_ne : z ≠ [] := by
    intro hemp
    obtain ⟨xmax, hxmax, hsup⟩ := Finset.exists_mem_eq_sup' hVne (fun x ↦ dist O x)
    have hDelta_nn : 0 ≤ Delta := by
      have hm_pos : (0 : ℝ) < (y.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
      have hcard : y.toFinset.card = y.length := List.toFinset_card_of_nodup hnodup
      have havg : ∑ x ∈ y.toFinset, dist O x ≤
          ∑ _x ∈ y.toFinset, y.toFinset.sup' hVne (fun x ↦ dist O x) :=
        Finset.sum_le_sum fun x hx ↦ Finset.le_sup' (fun u ↦ dist O u) hx
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at havg
      have hle : L ≤ y.toFinset.sup' hVne (fun x ↦ dist O x) := by
        dsimp only [L]; rw [one_div, inv_mul_le_iff₀ hm_pos]; exact havg
      linarith
    have hthresh_le : thresh ≤ dist O xmax := by
      have h1 : 1 - lam - eps > 0 := by linarith
      have h2 : L + Delta = dist O xmax := by dsimp only [Delta]; rw [hsup]; ring
      have h3 : -((lam + eps) / (1 - lam - eps)) ≤ 1 := by
        rw [← neg_div, div_le_iff₀ h1]
        linarith
      dsimp only [thresh]
      nlinarith
    have hx_z : xmax ∈ z :=
      List.mem_filter.mpr ⟨List.mem_toFinset.mp hxmax, by simpa using hthresh_le⟩
    rw [hemp] at hx_z
    exact List.not_mem_nil hx_z
  have hz_nodup : z.Nodup := hnodup.filter _
  set Wl := z.dropLast
  set d := z.getLast hz_ne
  have hz_eq : z = Wl ++ [d] := (List.dropLast_append_getLast hz_ne).symm
  have hWl_nodup : Wl.Nodup := by
    rw [hz_eq] at hz_nodup
    exact (List.nodup_append.mp hz_nodup).1
  refine ⟨Wl.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    have hxz : x ∈ z := by
      rw [hz_eq, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_filter.mp hxz).1
  · rw [List.toFinset_card_of_nodup hWl_nodup, List.length_dropLast,
      Nat.cast_sub (List.length_pos_iff.mpr hz_ne), Nat.cast_one]
    linarith
  · have hsum_Wl : ∑ x ∈ Wl.toFinset, nnDist x (y.toFinset.erase x) ≤ pathCost z := by
      have hsub_y : ∀ x ∈ z, x ∈ y := fun x hx ↦ (List.mem_filter.mp hx).1
      have aux : ∀ (l : List X) (e : X), (l ++ [e]).Nodup →
          (∀ x ∈ l ++ [e], x ∈ y) →
          ∑ x ∈ l.toFinset, nnDist x (y.toFinset.erase x) ≤ pathCost (l ++ [e]) := by
        intro l
        induction l with
        | nil => intro _ _ _; simp
        | cons a as ih =>
          intro e hnd hsub
          have ha_not : a ∉ as ++ [e] := (List.nodup_cons.mp hnd).1
          have hnd_tail : (as ++ [e]).Nodup := (List.nodup_cons.mp hnd).2
          have ha_not_as : a ∉ as.toFinset := by
            intro h; exact ha_not (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp h)))
          rw [List.toFinset_cons, Finset.sum_insert ha_not_as]
          obtain ⟨b, bs, hbb⟩ := List.exists_cons_of_ne_nil (by simp : as ++ [e] ≠ [])
          have hb_mem : b ∈ as ++ [e] := by rw [hbb]; exact List.mem_cons_self
          have hab : a ≠ b := fun h ↦ ha_not (h ▸ hb_mem)
          have hb_in : b ∈ y.toFinset.erase a := by
            refine Finset.mem_erase.mpr ⟨Ne.symm hab, List.mem_toFinset.mpr (hsub b ?_)⟩
            exact List.mem_cons_of_mem a hb_mem
          have h_a : nnDist a (y.toFinset.erase a) ≤ dist a b := nnDist_le_dist hb_in
          have h_pc : pathCost ((a :: as) ++ [e]) = dist a b + pathCost (as ++ [e]) := by
            rw [List.cons_append, hbb, pathCost_cons_cons]
          have h_ih := ih e hnd_tail (fun x hx ↦ hsub x (List.mem_cons_of_mem a hx))
          linarith
      rw [hz_eq]
      exact aux Wl d (hz_eq ▸ hz_nodup) (hz_eq ▸ hsub_y)
    have hcost_le : depotTourCost O z ≤ depotTourCost O y :=
      depotTourCost_le_of_sublist O List.filter_sublist
    obtain ⟨u, us, hzu⟩ := List.exists_cons_of_ne_nil hz_ne
    have hdepot_z : depotTourCost O z = dist O u + pathCost z + dist (z.getLast hz_ne) O := by
      rw [depotTourCost_eq, pathCost_cons_append_singleton]
      have hlast : (O :: z).getLast (List.cons_ne_nil _ _) = z.getLast hz_ne := by simp [hzu]
      have hpc : pathCost (O :: z) = dist O u + pathCost z := by
        rw [hzu, pathCost_cons_cons]
      rw [hlast, hpc]
    have hu_ge : thresh ≤ dist O u := by
      have hu_mem : u ∈ z := by rw [hzu]; exact List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.mp hu_mem).2
    have hlast_ge : thresh ≤ dist (z.getLast hz_ne) O := by
      rw [dist_comm]
      exact of_decide_eq_true (List.mem_filter.mp (List.getLast_mem hz_ne)).2
    linarith

/-- Compiling witness showing that at `m = 2`, `lam = 0.4`, `eps = 0.4`
(`(lam + eps) * m = 1.6 < 2`), for `O = 0` and `y = [1, -1]` in `ℝ`, every subset `W ⊆ {1, -1}`
of size `≥ 2` (so `W \ {x}` is nonempty) violates
`depotTourCost O y ≥ 2 * (L - ((lam + eps) / (1 - lam - eps)) * Δ) + ∑_{x ∈ W} δ(x, W \ {x})`. -/
theorem single_tour_m2_counterexample :
    let O : ℝ := 0
    let y : List ℝ := [1, -1]
    let lam : ℝ := 2 / 5
    let eps : ℝ := 2 / 5
    let L := (1 / (y.length : ℝ)) * ∑ x ∈ y.toFinset, dist O x
    let hne : y.toFinset.Nonempty := by simp [y]
    let Delta := y.toFinset.sup' hne (fun x ↦ dist O x) - L
    y.Nodup ∧ 0 < lam ∧ 0 < eps ∧ lam + eps < 1 ∧
    ∀ W : Finset ℝ, W ⊆ y.toFinset → 2 ≤ W.card →
      depotTourCost O y <
        2 * (L - ((lam + eps) / (1 - lam - eps)) * Delta) +
          ∑ x ∈ W, nnDist x (W.erase x) := by
  intro O y lam eps L hne Delta
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hnd : y.Nodup := by simp [y, h1ne]
  have hV : y.toFinset = {(1 : ℝ), -1} := by simp [y]
  have hL : L = 1 := by
    dsimp only [L]
    rw [hV, Finset.sum_pair h1ne]
    simp [y, O, Real.dist_eq]
    norm_num
  have hDelta : Delta = 0 := by
    dsimp only [Delta]
    rw [hL]
    have hsup : y.toFinset.sup' hne (fun x ↦ dist O x) = 1 := by
      apply le_antisymm
      · exact Finset.sup'_le hne _ fun x hx ↦ by
          rw [hV] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp [O]
          · rw [Finset.mem_singleton.mp hx']
            simp [O, Real.dist_eq]
      · have hle : dist O (1 : ℝ) ≤ y.toFinset.sup' hne (fun x ↦ dist O x) :=
          Finset.le_sup' (f := fun x ↦ dist O x) (by simp [y] : (1 : ℝ) ∈ y.toFinset)
        simpa [O] using hle
    linarith
  have hcost : depotTourCost O y = 4 := by
    rw [depotTourCost_eq]
    simp [y, O, Real.dist_eq]
    norm_num
  refine ⟨hnd, by norm_num [lam], by norm_num [eps], by norm_num [lam, eps], ?_⟩
  intro W hWsub hWcard
  have hW_eq : W = y.toFinset := by
    apply Finset.eq_of_subset_of_card_le hWsub
    rw [hV, Finset.card_pair h1ne]
    exact hWcard
  rw [hW_eq, hV, Finset.sum_pair h1ne, hcost, hL, hDelta]
  have he1 : ({(1 : ℝ), -1} : Finset ℝ).erase 1 = {-1} :=
    Finset.erase_insert (by simp [h1ne])
  have he2 : ({(1 : ℝ), -1} : Finset ℝ).erase (-1) = {1} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simp [h1ne.symm])
  rw [he1, he2, nnDist_singleton, nnDist_singleton]
  simp only [Real.dist_eq]
  norm_num

/-- Compiling witness showing that the paper's specific proof choice `W = W⁺ \ {last}` for
`lem:single-tour` (`main.tex:690`) violates the inequality at `m = 3` on the unit circle in `ℝ²`
(`L = 1`, `Δ = 0`), whereas dropping the first point instead succeeds. -/
theorem single_tour_drop_last_counterexample :
    let O : Plane := 0
    let p₁ : Plane := WithLp.toLp 2 ![1, 0]
    let p₂ : Plane := WithLp.toLp 2 ![-1, 0]
    let p₃ : Plane := WithLp.toLp 2 ![-4 / 5, 3 / 5]
    let y : List Plane := [p₁, p₂, p₃]
    let W_drop_last : Finset Plane := {p₁, p₂}
    let W_drop_first : Finset Plane := {p₂, p₃}
    y.Nodup ∧
    dist O p₁ = 1 ∧ dist O p₂ = 1 ∧ dist O p₃ = 1 ∧
    depotTourCost O y < 2 * 1 + ∑ x ∈ W_drop_last, nnDist x (W_drop_last.erase x) ∧
    2 * 1 + ∑ x ∈ W_drop_first, nnDist x (W_drop_first.erase x) ≤ depotTourCost O y := by
  intro O p₁ p₂ p₃ y W_drop_last W_drop_first
  have hdist_eq : ∀ (a b c d : ℝ),
      dist (WithLp.toLp 2 ![a, b] : Plane) (WithLp.toLp 2 ![c, d] : Plane) =
        Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
    intro a b c d
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hO_eq : O = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> simp [O]
  have hd1 : dist O p₁ = 1 := by rw [hO_eq, hdist_eq]; norm_num
  have hd2 : dist O p₂ = 1 := by rw [hO_eq, hdist_eq]; norm_num
  have hd3 : dist O p₃ = 1 := by rw [hO_eq, hdist_eq]; norm_num
  have hd12 : dist p₁ p₂ = 2 := by
    rw [hdist_eq]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd23 : dist p₂ p₃ = Real.sqrt (2 / 5) := by rw [hdist_eq]; norm_num
  have h12 : p₁ ≠ p₂ := by
    intro h; have := congrArg (fun v : Plane ↦ v 0) h; norm_num [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := by
    intro h; have := congrArg (fun v : Plane ↦ v 0) h; norm_num [p₁, p₃] at this
  have h23 : p₂ ≠ p₃ := by
    intro h; have := congrArg (fun v : Plane ↦ v 0) h; norm_num [p₂, p₃] at this
  have hnd : y.Nodup := by simp [y, h12, h13, h23]
  have hcost : depotTourCost O y = 4 + Real.sqrt (2 / 5) := by
    rw [depotTourCost_eq]
    simp only [y, List.cons_append, List.nil_append, pathCost_cons_cons,
      pathCost_singleton, add_zero]
    rw [dist_comm p₃ O, hd1, hd12, hd23, hd3]
    ring
  have hW1 : ∑ x ∈ W_drop_last, nnDist x (W_drop_last.erase x) = 4 := by
    dsimp only [W_drop_last]
    rw [Finset.sum_pair h12]
    have e1 : ({p₁, p₂} : Finset Plane).erase p₁ = {p₂} :=
      Finset.erase_insert (by simp [h12])
    have e2 : ({p₁, p₂} : Finset Plane).erase p₂ = {p₁} := by
      rw [Finset.pair_comm]
      exact Finset.erase_insert (by simp [h12.symm])
    rw [e1, e2, nnDist_singleton, nnDist_singleton, dist_comm p₂ p₁, hd12]
    ring
  have hW2 : ∑ x ∈ W_drop_first, nnDist x (W_drop_first.erase x) = 2 * Real.sqrt (2 / 5) := by
    dsimp only [W_drop_first]
    rw [Finset.sum_pair h23]
    have e1 : ({p₂, p₃} : Finset Plane).erase p₂ = {p₃} :=
      Finset.erase_insert (by simp [h23])
    have e2 : ({p₂, p₃} : Finset Plane).erase p₃ = {p₂} := by
      rw [Finset.pair_comm]
      exact Finset.erase_insert (by simp [h23.symm])
    rw [e1, e2, nnDist_singleton, nnDist_singleton, dist_comm p₃ p₂, hd23]
    ring
  have hsqrt_lt : Real.sqrt (2 / 5) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hnd, hd1, hd2, hd3, ?_, ?_⟩
  · rw [hcost, hW1]; linarith
  · rw [hcost, hW2]; linarith

end SingleTour

end Papers.arxiv_2109_06958
