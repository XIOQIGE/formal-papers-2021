module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Eßmann, Tobias Nipkow, Simon
   Robillard, Ujkan Sulejmani, "Verified Approximation Algorithms", arXiv:2104.13851,
   https://arxiv.org/abs/2104.13851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13851.Hoare
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Section 6: Metric Center Selection (`2`-Approximation)

This module formalizes Section 6 (*Center Selection*) of *Verified Approximation Algorithms*
(`arXiv:2104.13851`, `main.tex:1088-1215`), verifying Gonzalez's greedy `2`-approximation
algorithm for the metric `k`-center problem on a finite nonempty set of sites `S` in a metric
space.

## Main definitions

* `Papers.arxiv_2104_13851.CenterSelection.distance` : minimum distance from a site to a set
  of centers `distance C s = Min (dist s '' C)`.
* `Papers.arxiv_2104_13851.CenterSelection.radius` : covering radius
  `radius S C = Max (distance C '' S)`.
* `Papers.arxiv_2104_13851.CenterSelection.furthestFrom` : furthest site in `S` from `C`.
* `Papers.arxiv_2104_13851.CenterSelection.Invar` : disjunctive loop invariant (`main.tex:1135`).
* `Papers.arxiv_2104_13851.CenterSelection.csProg` : greedy center-selection `WHILE` program.

## Main results

* `Papers.arxiv_2104_13851.CenterSelection.dist_ins` (`lem:dist_ins`, `main.tex:1144-1151`).
* `Papers.arxiv_2104_13851.CenterSelection.invar_step` : invariant preservation
  (`main.tex:1162-1176`).
* `Papers.arxiv_2104_13851.CenterSelection.inv_last_2` (`lem:inv_last_2`,
  `main.tex:1180-1186`).
* `Papers.arxiv_2104_13851.CenterSelection.approx_of_invar` : `2`-approximation postcondition
  from the invariant (`main.tex:1203-1214`).
* `Papers.arxiv_2104_13851.CenterSelection.cs_hoare`, `cs_terminates`, `cs_total` : partial
  correctness (framed Hoare triple at `main.tex:1110-1117`), termination, and total correctness.
-/

public section

namespace Papers.arxiv_2104_13851.CenterSelection

open Papers.arxiv_2104_13851.Hoare

universe u

/-- Distance from a site `s` to a set of centers `C` (`distance C s = Min (dist s '' C)` in
`main.tex:1095`). -/
noncomputable def distance {α : Type u} [MetricSpace α] (C : Set α) (s : α) : ℝ :=
  sInf (dist s '' C)

/-- Covering radius of a set of centers `C` for sites `S` (`radius C = Max (distance C '' S)`
in `main.tex:1093`). -/
noncomputable def radius {α : Type u} [MetricSpace α] (S C : Set α) : ℝ :=
  sSup (distance C '' S)

/-- A site in `S` attaining the maximum distance from `C` (`furthest_from C` in
`main.tex:1121`). -/
noncomputable def furthestFrom {α : Type u} [MetricSpace α] (S : Set α) (hS : S.Nonempty)
    (C : Set α) : α :=
  pickOr hS.choose {s ∈ S | distance C s = radius S C}

/-- Disjunctive loop invariant for greedy center selection (`invar C` in `main.tex:1135-1139`). -/
def Invar {α : Type u} [MetricSpace α] (S : Set α) (k : ℕ) (C : Set α) : Prop :=
  C.Nonempty ∧ C.ncard ≤ k ∧ C ⊆ S ∧
    ∀ C' : Set α,
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * radius S C' < dist c₁ c₂) ∨
      (∀ s ∈ S, distance C s ≤ 2 * radius S C')

private lemma distance_le_dist {α : Type u} [MetricSpace α] {C : Set α} {s c : α}
    (hC_fin : C.Finite) (hc : c ∈ C) : distance C s ≤ dist s c :=
  csInf_le (hC_fin.image (dist s)).bddBelow ⟨c, hc, rfl⟩

private lemma exists_center_eq_distance {α : Type u} [MetricSpace α] {C : Set α}
    (hC_fin : C.Finite) (hC_ne : C.Nonempty) (s : α) :
    ∃ c ∈ C, dist s c = distance C s := by
  classical
  have hfin : (dist s '' C).Finite := hC_fin.image (dist s)
  have hne : (dist s '' C).Nonempty := hC_ne.image (dist s)
  set m := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
  have hm_mem : m ∈ dist s '' C := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have hm_eq : distance C s = m := by
    apply le_antisymm
    · exact csInf_le hfin.bddBelow hm_mem
    · exact le_csInf hne fun y hy ↦ Finset.min'_le _ _ (hfin.mem_toFinset.mpr hy)
  obtain ⟨c, hcC, hcm⟩ := hm_mem
  exact ⟨c, hcC, hcm.trans hm_eq.symm⟩

private lemma distance_nonneg {α : Type u} [MetricSpace α] {C : Set α}
    (hC_fin : C.Finite) (hC_ne : C.Nonempty) (s : α) : 0 ≤ distance C s := by
  obtain ⟨c, _, hc⟩ := exists_center_eq_distance hC_fin hC_ne s
  rw [← hc]
  exact dist_nonneg

private lemma distance_eq_zero_of_mem {α : Type u} [MetricSpace α] {C : Set α} {s : α}
    (hC_fin : C.Finite) (hs : s ∈ C) : distance C s = 0 := by
  apply le_antisymm
  · exact (distance_le_dist hC_fin hs).trans_eq (dist_self s)
  · exact distance_nonneg hC_fin ⟨s, hs⟩ s

private lemma distance_pos_of_notMem {α : Type u} [MetricSpace α] {C : Set α} {s : α}
    (hC_fin : C.Finite) (hC_ne : C.Nonempty) (hs : s ∉ C) : 0 < distance C s := by
  obtain ⟨c, hc, hdist⟩ := exists_center_eq_distance hC_fin hC_ne s
  rw [← hdist]
  exact dist_pos.mpr fun heq ↦ hs (heq ▸ hc)

private lemma distance_anti {α : Type u} [MetricSpace α] {C₁ C₂ : Set α} {s : α}
    (hC₁_ne : C₁.Nonempty) (hC₂_fin : C₂.Finite) (hsub : C₁ ⊆ C₂) :
    distance C₂ s ≤ distance C₁ s :=
  csInf_le_csInf (hC₂_fin.image (dist s)).bddBelow (hC₁_ne.image (dist s))
    (Set.image_mono hsub)

private lemma distance_le_radius {α : Type u} [MetricSpace α] {S C : Set α} {s : α}
    (hS_fin : S.Finite) (hs : s ∈ S) : distance C s ≤ radius S C :=
  le_csSup (hS_fin.image (distance C)).bddAbove ⟨s, hs, rfl⟩

private lemma radius_le_of_forall {α : Type u} [MetricSpace α] {S C : Set α} {b : ℝ}
    (hS_ne : S.Nonempty) (h : ∀ s ∈ S, distance C s ≤ b) : radius S C ≤ b :=
  csSup_le (hS_ne.image (distance C)) fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ h s hs

private lemma radius_nonneg {α : Type u} [MetricSpace α] {S C : Set α}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) (hC_fin : C.Finite) (hC_ne : C.Nonempty) :
    0 ≤ radius S C := by
  obtain ⟨s, hs⟩ := hS_ne
  exact (distance_nonneg hC_fin hC_ne s).trans (distance_le_radius hS_fin hs)

private lemma furthestFrom_spec {α : Type u} [MetricSpace α] {S C : Set α}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    furthestFrom S hS_ne C ∈ S ∧ distance C (furthestFrom S hS_ne C) = radius S C := by
  classical
  have hfin : (distance C '' S).Finite := hS_fin.image (distance C)
  have hne : (distance C '' S).Nonempty := hS_ne.image (distance C)
  set m := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
  have hm_mem : m ∈ distance C '' S := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hm_eq : radius S C = m := by
    apply le_antisymm
    · exact csSup_le hne fun y hy ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hy)
    · exact le_csSup hfin.bddAbove hm_mem
  obtain ⟨s, hsS, hsEq⟩ := hm_mem
  exact pickOr_mem (s := {s ∈ S | distance C s = radius S C}) ⟨s, hsS, hsEq.trans hm_eq.symm⟩

/-- Inserting a site `s` at distance strictly greater than `x` from `C` preserves the pairwise
separation `> x` (`lem:dist_ins`, `main.tex:1144-1151`). -/
theorem dist_ins {α : Type u} [MetricSpace α] {C : Set α} {s : α} {x : ℝ}
    (hsep : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → x < dist c₁ c₂)
    (hdist : x < distance C s) (hC_fin : C.Finite) :
    ∀ c₁ ∈ C ∪ {s}, ∀ c₂ ∈ C ∪ {s}, c₁ ≠ c₂ → x < dist c₁ c₂ := by
  intro c₁ hc₁ c₂ hc₂ hne
  rcases hc₁ with hc₁C | hc₁s <;> rcases hc₂ with hc₂C | hc₂s
  · exact hsep c₁ hc₁C c₂ hc₂C hne
  · rw [Set.mem_singleton_iff.mp hc₂s, dist_comm]
    exact hdist.trans_le (distance_le_dist hC_fin hc₁C)
  · rw [Set.mem_singleton_iff.mp hc₁s]
    exact hdist.trans_le (distance_le_dist hC_fin hc₂C)
  · rw [Set.mem_singleton_iff.mp hc₁s, Set.mem_singleton_iff.mp hc₂s] at hne
    exact (hne rfl).elim

/-- Preservation of `Invar` across one greedy center-selection iteration
(`main.tex:1162-1176`). -/
theorem invar_step {α : Type u} [MetricSpace α] {S C : Set α} {k : ℕ}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    (hinv : Invar S k C) (hcard : C.ncard < k) :
    Invar S k (C ∪ {furthestFrom S hS_ne C}) := by
  obtain ⟨hC_ne, _, hCS, hdisj⟩ := hinv
  have hC_fin : C.Finite := hS_fin.subset hCS
  set s := furthestFrom S hS_ne C
  obtain ⟨hsS, hs_rad⟩ := furthestFrom_spec (C := C) hS_fin hS_ne
  refine ⟨hC_ne.mono Set.subset_union_left, ?_,
    Set.union_subset hCS (Set.singleton_subset_iff.mpr hsS), ?_⟩
  · calc (C ∪ {s}).ncard
        ≤ C.ncard + ({s} : Set α).ncard := Set.ncard_union_le C {s}
      _ = C.ncard + 1 := by rw [Set.ncard_singleton]
      _ ≤ k := hcard
  · intro C'
    set r := radius S C'
    by_cases hcand : 2 * r < distance C s
    · left
      rcases hdisj C' with hsep | hall
      · exact dist_ins hsep hcand hC_fin
      · exact (not_le_of_gt hcand (hall s hsS)).elim
    · right
      have hle : distance C s ≤ 2 * r := not_lt.mp hcand
      intro s' hs'
      calc distance (C ∪ {s}) s'
          ≤ distance C s' := distance_anti hC_ne (hC_fin.union (Set.finite_singleton s))
              Set.subset_union_left
        _ ≤ radius S C := distance_le_radius hS_fin hs'
        _ = distance C s := hs_rad.symm
        _ ≤ 2 * r := hle

/-- Pigeonhole radius lower bound: if `C ⊆ S` has `> n` pairwise `> 2r`-separated sites, then
every set `C'` of size `0 < |C'| ≤ n` has covering radius strictly greater than `r`
(`lem:inv_last_2`, `main.tex:1180-1186`). -/
theorem inv_last_2 {α : Type u} [MetricSpace α] {S C : Set α} {n : ℕ} {r : ℝ}
    (hS_fin : S.Finite) (hC_gt : n < C.ncard) (hCS : C ⊆ S)
    (hsep : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * r < dist c₁ c₂) :
    ∀ C' : Set α, 0 < C'.ncard ∧ C'.ncard ≤ n → r < radius S C' := by
  intro C' ⟨hC'_pos, hC'_le⟩
  have hC'_fin : C'.Finite := Set.finite_of_ncard_pos hC'_pos
  have hC'_ne : C'.Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hC'_pos)
  by_contra hnotlt
  have hrad_le : radius S C' ≤ r := not_lt.mp hnotlt
  have hnear : ∀ c : C, ∃ c' ∈ C', dist c.1 c' ≤ r := by
    intro c
    obtain ⟨c', hc'C', hc'dist⟩ := exists_center_eq_distance hC'_fin hC'_ne c.1
    exact ⟨c', hc'C', hc'dist.trans_le ((distance_le_radius hS_fin (hCS c.2)).trans hrad_le)⟩
  let f : C → C' := fun c ↦ ⟨(hnear c).choose, (hnear c).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    by_contra hne
    have hval : (hnear c₁).choose = (hnear c₂).choose := congrArg Subtype.val heq
    have h1 : dist c₁.1 (hnear c₁).choose ≤ r := (hnear c₁).choose_spec.2
    have h2 : dist c₂.1 (hnear c₁).choose ≤ r := hval ▸ (hnear c₂).choose_spec.2
    have hgt : 2 * r < dist c₁.1 c₂.1 := hsep c₁.1 c₁.2 c₂.1 c₂.2 (fun h ↦ hne (Subtype.ext h))
    have htri : dist c₁.1 c₂.1 ≤ dist c₁.1 (hnear c₁).choose + dist (hnear c₁).choose c₂.1 :=
      dist_triangle _ _ _
    rw [dist_comm (hnear c₁).choose c₂.1] at htri
    linarith
  have : Finite C' := hC'_fin.to_subtype
  have hcard : Nat.card C ≤ Nat.card C' := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  omega

/-- Derivation of the `2`-approximation postcondition from `Invar S k C` and `k ≤ |C|`
(`main.tex:1203-1214`). -/
theorem approx_of_invar {α : Type u} [MetricSpace α] {S C : Set α} {k : ℕ}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) (hinv : Invar S k C) (hk : k ≤ C.ncard) :
    C.ncard = k ∧ ∀ C' : Set α, 0 < C'.ncard ∧ C'.ncard ≤ k → radius S C ≤ 2 * radius S C' := by
  obtain ⟨hC_ne, hC_le, hCS, hdisj⟩ := hinv
  have hC_fin : C.Finite := hS_fin.subset hCS
  have hC_eq : C.ncard = k := le_antisymm hC_le hk
  refine ⟨hC_eq, ?_⟩
  intro C' hC'
  set r := radius S C'
  rcases hdisj C' with hsep | hall
  · by_contra hnotle
    have hrad_gt : 2 * r < radius S C := not_le.mp hnotle
    have hC'_fin : C'.Finite := Set.finite_of_ncard_pos hC'.1
    have hC'_ne : C'.Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hC'.1)
    have hr_nonneg : 0 ≤ r := radius_nonneg hS_fin hS_ne hC'_fin hC'_ne
    set s := furthestFrom S hS_ne C
    obtain ⟨hsS, hs_rad⟩ := furthestFrom_spec (C := C) hS_fin hS_ne
    have hs_dist : 2 * r < distance C s := hs_rad.symm ▸ hrad_gt
    have hs_not_C : s ∉ C := by
      intro hsC
      have h0 : distance C s = 0 := distance_eq_zero_of_mem hC_fin hsC
      linarith
    have hsep' := dist_ins hsep hs_dist hC_fin
    have hcard_gt : k < (C ∪ {s}).ncard := by
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hs_not_C hC_fin, hC_eq]
      exact Nat.lt_succ_self k
    have hlt := inv_last_2 hS_fin hcard_gt
      (Set.union_subset hCS (Set.singleton_subset_iff.mpr hsS)) hsep' C' hC'
    exact lt_irrefl r hlt
  · exact radius_le_of_forall hS_ne hall

/-- Program state for greedy center selection (current set of centers `C`). -/
@[ext]
structure CSState (α : Type u) where
  /-- Current set of selected centers `C`. -/
  C : Set α

/-- Greedy center-selection `WHILE` program (`main.tex:1112-1115`). -/
noncomputable def csProg {α : Type u} [MetricSpace α] (S : Set α) (hS : S.Nonempty)
    (k : ℕ) : Com (CSState α) :=
  .seq (.basic fun _ ↦ ⟨{pickOr hS.choose S}⟩)
    (.while (fun st ↦ st.C.ncard < k)
      (.basic fun st ↦ { st with C := st.C ∪ {furthestFrom S hS st.C} }))

/-- Partial correctness and `2`-approximation guarantee of greedy center selection
(framed Hoare triple at `main.tex:1110-1117`). -/
theorem cs_hoare {α : Type u} [MetricSpace α] {S : Set α} {k : ℕ}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) (hk_pos : 0 < k) :
    HoareTriple (fun _ ↦ k ≤ S.ncard) (csProg S hS_ne k)
      (fun st ↦ st.C.ncard = k ∧
        ∀ C' : Set α, 0 < C'.ncard ∧ C'.ncard ≤ k → radius S st.C ≤ 2 * radius S C') := by
  refine hoare_seq (M := fun st ↦ Invar S k st.C) ?_ ?_
  · refine hoare_basic_of fun _ _ ↦ ?_
    set s₀ := pickOr hS_ne.choose S
    have hs₀ : s₀ ∈ S := pickOr_mem hS_ne
    refine ⟨⟨s₀, rfl⟩, ?_, Set.singleton_subset_iff.mpr hs₀, ?_⟩
    · rw [Set.ncard_singleton]
      exact hk_pos
    · intro C'
      left
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Set.mem_singleton_iff.mp hc₁, Set.mem_singleton_iff.mp hc₂] at hne
      exact (hne rfl).elim
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · exact hoare_basic_of fun st ⟨hinv, hlt⟩ ↦ invar_step hS_fin hS_ne hinv hlt
    · intro st ⟨hinv, hnotlt⟩
      exact approx_of_invar hS_fin hS_ne hinv (Nat.le_of_not_lt hnotlt)

/-- Termination of greedy center selection under `0 < k ≤ |S|` in a metric space. -/
theorem cs_terminates {α : Type u} [MetricSpace α] {S : Set α} {k : ℕ}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) (hk_pos : 0 < k) :
    Terminates (fun _ ↦ k ≤ S.ncard) (csProg S hS_ne k) := by
  refine terminates_seq (M := fun st ↦ Invar S k st.C ∧ k ≤ S.ncard) ?_ (terminates_basic _ _) ?_
  · refine hoare_basic_of fun _ hkS ↦ ⟨?_, hkS⟩
    set s₀ := pickOr hS_ne.choose S
    have hs₀ : s₀ ∈ S := pickOr_mem hS_ne
    refine ⟨⟨s₀, rfl⟩, by rw [Set.ncard_singleton]; exact hk_pos,
      Set.singleton_subset_iff.mpr hs₀, fun _ ↦ Or.inl fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hc₁, Set.mem_singleton_iff.mp hc₂] at hne
    exact (hne rfl).elim
  · refine terminates_while_nat (fun st ↦ k - st.C.ncard) ?_
    intro st ⟨hinv, hkS⟩ hlt
    have ⟨hC_ne, _, hCS, _⟩ := hinv
    have hC_fin : st.C.Finite := hS_fin.subset hCS
    set s := furthestFrom S hS_ne st.C
    obtain ⟨hsS, hs_rad⟩ := furthestFrom_spec (C := st.C) hS_fin hS_ne
    have hdiff_ne : (S \ st.C).Nonempty := by
      by_contra h
      have hsub : S ⊆ st.C := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)
      have heq : st.C = S := Set.Subset.antisymm hCS hsub
      rw [heq] at hlt
      omega
    obtain ⟨s', hs'S, hs'notC⟩ := hdiff_ne
    have hpos : 0 < distance st.C s' := distance_pos_of_notMem hC_fin hC_ne hs'notC
    have hs_pos : 0 < distance st.C s :=
      hpos.trans_le ((distance_le_radius hS_fin hs'S).trans_eq hs_rad.symm)
    have hs_not_C : s ∉ st.C := fun hsC ↦ by
      rw [distance_eq_zero_of_mem hC_fin hsC] at hs_pos
      exact lt_irrefl 0 hs_pos
    refine ⟨{ st with C := st.C ∪ {s} }, .basic _ st,
      ⟨invar_step hS_fin hS_ne hinv hlt, hkS⟩, ?_⟩
    dsimp only
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hs_not_C hC_fin]
    omega

/-- Total correctness of greedy metric center selection. -/
theorem cs_total {α : Type u} [MetricSpace α] {S : Set α} {k : ℕ}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) (hk_pos : 0 < k) :
    TotalTriple (fun _ ↦ k ≤ S.ncard) (csProg S hS_ne k)
      (fun st ↦ st.C.ncard = k ∧
        ∀ C' : Set α, 0 < C'.ncard ∧ C'.ncard ≤ k → radius S st.C ≤ 2 * radius S C') :=
  totalTriple_of_hoare_terminates (cs_hoare hS_fin hS_ne hk_pos)
    (cs_terminates hS_fin hS_ne hk_pos)

/-- Non-degenerate intended-domain witness for `cs_total` on 4 distinct sites `{0, 1, 4, 5}` in
`ℝ` with `k = 2`. -/
theorem cs_nonvacuous_witness :
    ∃ (S : Set ℝ) (hS_ne : S.Nonempty) (st : CSState ℝ),
      S.Finite ∧ 2 ≤ S.ncard ∧
      BigStep (csProg S hS_ne 2) ⟨∅⟩ st ∧
      st.C.ncard = 2 ∧
      ∀ C' : Set ℝ, 0 < C'.ncard ∧ C'.ncard ≤ 2 → radius S st.C ≤ 2 * radius S C' := by
  let S : Set ℝ := {0, 1, 4, 5}
  have hS_ne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hS_fin : S.Finite := by
    exact (Set.finite_singleton (0 : ℝ)).union ((Set.finite_singleton 1).union
      ((Set.finite_singleton 4).union (Set.finite_singleton 5)))
  have hcard : 2 ≤ S.ncard := by
    have hsub : ({(0 : ℝ), 1} : Set ℝ) ⊆ S := by
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hpair : ({(0 : ℝ), 1} : Set ℝ).ncard = 2 := Set.ncard_pair (by norm_num)
    exact hpair ▸ Set.ncard_le_ncard hsub hS_fin
  obtain ⟨st, hstep, hcard_eq, happrox⟩ :=
    (cs_total hS_fin hS_ne (k := 2) (by omega)).run (s := ⟨∅⟩) hcard
  exact ⟨S, hS_ne, st, hS_fin, hcard, hstep, hcard_eq, happrox⟩

end Papers.arxiv_2104_13851.CenterSelection
