module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.Defs
public import Papers.arxiv_2111_05780.TreeCubeHamiltonian

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Node Selection on Trees and 3-Approximation for 2-GBST (Section 3.2)

This module formalizes Section 3.2 (Theorems 5 and 6, `main.tex:307-395`) and the Section 1.2
2-GTSP corollary (`main.tex:141`) of Biniaz, Maheshwari, and Smid (`arXiv:2111.05780`):

* `IsClusterPartition`: a partition of a finite vertex set `V` into `m` nonempty pairwise disjoint
  clusters.
* `exists_cluster_selection_tree_dist_le_three` (**Theorem 6**, upper bound):
  given a finite tree `T₁` and a partition into clusters of size at most `2`, there exists a tree
  `T₂` picking exactly one vertex per cluster whose edges all have distance at most `3` in `T₁`.
* `cluster_selection_dist_three_tight` (**Theorem 6**, tightness lower bound,
  `main.tex:349-357`): on the 8-vertex path `pathGraph 8` partitioned into clusters
  `{0}, {1, 6}, {2, 4}, {3, 5}, {7}`, every tree picking one vertex per cluster has an edge of
  distance at least `3` in `pathGraph 8`.
* `exists_twoGBST_approx` (**Theorem 5**): `3`-approximation for metric
  `2`-GBST via minimum valid threshold graph + Theorem 6.
* `exists_twoGTSP_approx` (Section 1.2): `9`-approximation for metric `2`-GTSP via
  `TreeCubeHamiltonian`.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Cluster partitions and partner involution -/

/-- A partition of a finite vertex set `V` into `m` nonempty pairwise disjoint clusters. -/
structure IsClusterPartition {V : Type*} (m : ℕ) (C : Fin m → Finset V) : Prop where
  /-- Distinct clusters are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j => Disjoint (C i) (C j)
  /-- Every vertex belongs to some cluster. -/
  cover : ∀ x : V, ∃ i : Fin m, x ∈ C i
  /-- Every cluster is nonempty. -/
  nonempty : ∀ i : Fin m, (C i).Nonempty

private theorem graph_dist_triangle_ts {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h := G.edist_triangle (u := u) (v := v) (w := w)
  rw [← (hconn u w).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist,
    ← (hconn v w).coe_dist_eq_edist] at h
  exact_mod_cast h

private theorem graph_dist_eq_one_ts {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (h : G.Adj u v) : G.dist u v = 1 := by
  have h1 : G.edist u v = 1 := G.edist_eq_one_iff_adj.mpr h
  rw [← (hconn u v).coe_dist_eq_edist] at h1
  exact_mod_cast h1

/-! ### Theorem 6: upper bound via Node Selection -/

/-- State of the Node Selection process (`main.tex:363-372`): selected nodes, burned nodes,
burn timestamp map, next timestamp, and optional forced next open node `cur`. -/
private structure SelectionInv {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ : SimpleGraph V} (hT₁ : T₁.IsTree) (r : V) (partner : V → V)
    (sel burn : Finset V) (burnTime : V → ℕ) (step : ℕ) (cur : Option V) : Prop where
  disj : Disjoint sel burn
  singletons : ∀ v, partner v = v → v ∈ sel
  sel_partner : ∀ v ∈ sel, partner v ≠ v → partner v ∈ burn
  burn_partner : ∀ v ∈ burn, partner v ∈ sel ∧ partner v ≠ v
  root_ready : r ∈ sel ∨ cur = some r
  cur_open : ∀ w, cur = some w → w ∉ sel ∧ w ∉ burn
  time_lt : ∀ v ∈ burn, burnTime v < step
  burn_rule : ∀ v ∈ burn, v ≠ r ∧
    let p := hT₁.parent r v
    p ∈ sel ∨ cur = some p ∨
      (p ∈ burn ∧ burnTime p < burnTime v ∧
        ((∃ c ∈ childrenFinset hT₁ r v, c ∈ sel ∨ cur = some c) ∨
         (∀ c ∈ childrenFinset hT₁ r v, c ∈ burn ∧ burnTime c < burnTime v)))

/-- One step of the Node Selection process when some vertex is still open (`sel ∪ burn ≠ univ`). -/
private theorem selection_step {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ : SimpleGraph V} (hT₁ : T₁.IsTree) (r : V) {partner : V → V}
    (hinv : Function.Involutive partner)
    {sel burn : Finset V} {burnTime : V → ℕ} {step : ℕ} {cur : Option V}
    (hS : SelectionInv hT₁ r partner sel burn burnTime step cur)
    (hopen : (sel ∪ burn)ᶜ.Nonempty) :
    ∃ (sel' burn' : Finset V) (burnTime' : V → ℕ) (cur' : Option V),
      SelectionInv hT₁ r partner sel' burn' burnTime' (step + 1) cur' ∧
      (sel ∪ burn).card < (sel' ∪ burn').card := by
  classical
  -- Choose the open node `a₁` to select: `cur` if specified, otherwise any open node.
  have ha1_ex : ∃ a₁ : V, a₁ ∉ sel ∧ a₁ ∉ burn ∧ ∀ w, cur = some w → a₁ = w := by
    cases hcur : cur with
    | some w =>
      obtain ⟨hws, hwb⟩ := hS.cur_open w hcur
      exact ⟨w, hws, hwb, fun _ h => Option.some.inj h⟩
    | none =>
      obtain ⟨w, hw⟩ := hopen
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hw
      exact ⟨w, hw.1, hw.2, fun _ h => by simp at h⟩
  obtain ⟨a₁, ha1_ns, ha1_nb, ha1_cur⟩ := ha1_ex
  let a₂ := partner a₁
  have ha12_ne : a₂ ≠ a₁ := fun h => ha1_ns (hS.singletons a₁ h)
  have ha2_ns : a₂ ∉ sel := fun h => by
    have h1 := hS.sel_partner a₂ h (by rw [hinv a₁]; exact ha12_ne.symm)
    rw [hinv a₁] at h1
    exact ha1_nb h1
  have ha2_nb : a₂ ∉ burn := fun h => by
    have h1 := (hS.burn_partner a₂ h).1
    rw [hinv a₁] at h1
    exact ha1_ns h1
  let sel' : Finset V := insert a₁ sel
  let burn' : Finset V := insert a₂ burn
  let burnTime' : V → ℕ := Function.update burnTime a₂ step
  have hr_sel' : r ∈ sel' := by
    rcases hS.root_ready with hr | hcur
    · exact Finset.mem_insert_of_mem hr
    · rw [← ha1_cur r hcur]; exact Finset.mem_insert_self _ _
  have ha2_ne_r : a₂ ≠ r := by
    intro ha2r
    rcases Finset.mem_insert.mp hr_sel' with hEq | hr_sel
    · exact ha12_ne (ha2r.trans hEq)
    · exact ha2_ns (ha2r ▸ hr_sel)
  -- Compute next forced open node `cur'` from `a₂`'s parent and children.
  let p₂ := hT₁.parent r a₂
  let cur' : Option V :=
    if p₂ ∉ sel' ∧ p₂ ∉ burn' then some p₂
    else if hch : ∃ c ∈ childrenFinset hT₁ r a₂, c ∉ sel' ∧ c ∉ burn' then some hch.choose
    else none
  have hcur'_open : ∀ w, cur' = some w → w ∉ sel' ∧ w ∉ burn' := by
    intro w hw
    dsimp only [cur'] at hw
    split_ifs at hw with h1 h2
    · exact (Option.some.inj hw) ▸ h1
    · exact (Option.some.inj hw) ▸ h2.choose_spec.2
  have hdisj' : Disjoint sel' burn' := by
    rw [Finset.disjoint_left]
    intro x hxs hxb
    rcases Finset.mem_insert.mp hxs with rfl | hxs
    · rcases Finset.mem_insert.mp hxb with hEq | hxb
      · exact ha12_ne hEq.symm
      · exact ha1_nb hxb
    · rcases Finset.mem_insert.mp hxb with rfl | hxb
      · exact ha2_ns hxs
      · exact Finset.disjoint_left.mp hS.disj hxs hxb
  have hburn_rule' : ∀ v ∈ burn', v ≠ r ∧
      let p := hT₁.parent r v
      p ∈ sel' ∨ cur' = some p ∨
        (p ∈ burn' ∧ burnTime' p < burnTime' v ∧
          ((∃ c ∈ childrenFinset hT₁ r v, c ∈ sel' ∨ cur' = some c) ∨
           (∀ c ∈ childrenFinset hT₁ r v, c ∈ burn' ∧ burnTime' c < burnTime' v))) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_old
    · -- Newly burned vertex `a₂` with timestamp `step`.
      refine ⟨ha2_ne_r, ?_⟩
      change p₂ ∈ sel' ∨ cur' = some p₂ ∨ _
      by_cases hp2_s : p₂ ∈ sel'
      · exact Or.inl hp2_s
      · by_cases hp2_b : p₂ ∈ burn'
        · right; right
          have hp2_ne : p₂ ≠ a₂ := (hT₁.adj_parent r ha2_ne_r).ne'
          have hp2_old : p₂ ∈ burn := (Finset.mem_insert.mp hp2_b).resolve_left hp2_ne
          have hp2_lt : burnTime' p₂ < burnTime' a₂ := by
            simp only [burnTime', Function.update_of_ne hp2_ne, Function.update_self]
            exact hS.time_lt p₂ hp2_old
          refine ⟨hp2_b, hp2_lt, ?_⟩
          by_cases hcs : ∃ c ∈ childrenFinset hT₁ r a₂, c ∈ sel'
          · obtain ⟨c, hc, hcs'⟩ := hcs
            exact Or.inl ⟨c, hc, Or.inl hcs'⟩
          · by_cases hco : ∃ c ∈ childrenFinset hT₁ r a₂, c ∉ sel' ∧ c ∉ burn'
            · refine Or.inl ⟨hco.choose, hco.choose_spec.1, Or.inr ?_⟩
              dsimp only [cur']
              have hnot : ¬(p₂ ∉ sel' ∧ p₂ ∉ burn') := fun h => h.2 hp2_b
              simp [hnot, hco]
            · right
              push Not at hcs hco
              intro c hc
              have hc_ns : c ∉ sel' := hcs c hc
              have hc_b : c ∈ burn' := hco c hc hc_ns
              have hc_ne : c ≠ a₂ := by
                have hcm := (mem_childrenFinset hT₁ r a₂ c).mp hc
                exact fun hEq => (hT₁.adj_parent r hcm.1).ne (hcm.2.trans hEq.symm).symm
              have hc_old : c ∈ burn := (Finset.mem_insert.mp hc_b).resolve_left hc_ne
              refine ⟨hc_b, ?_⟩
              simp only [burnTime', Function.update_of_ne hc_ne, Function.update_self]
              exact hS.time_lt c hc_old
        · right; left
          dsimp only [cur']
          simp [hp2_s, hp2_b]
    · -- Previously burned vertex `v ∈ burn`.
      have hv_ne : v ≠ a₂ := fun h => ha2_nb (h ▸ hv_old)
      obtain ⟨hvr, hrule⟩ := hS.burn_rule v hv_old
      refine ⟨hvr, ?_⟩
      rcases hrule with hp_s | hp_cur | ⟨hp_b, hp_lt, hch⟩
      · exact Or.inl (Finset.mem_insert_of_mem hp_s)
      · exact Or.inl (ha1_cur _ hp_cur ▸ Finset.mem_insert_self _ _)
      · right; right
        have hp_ne : hT₁.parent r v ≠ a₂ := fun h => ha2_nb (h ▸ hp_b)
        have hlt' : burnTime' (hT₁.parent r v) < burnTime' v := by
          simp only [burnTime', Function.update_of_ne hp_ne, Function.update_of_ne hv_ne]
          exact hp_lt
        refine ⟨Finset.mem_insert_of_mem hp_b, hlt', ?_⟩
        rcases hch with ⟨c, hc, hc_s | hc_cur⟩ | hall
        · exact Or.inl ⟨c, hc, Or.inl (Finset.mem_insert_of_mem hc_s)⟩
        · exact Or.inl ⟨c, hc, Or.inl (ha1_cur _ hc_cur ▸ Finset.mem_insert_self _ _)⟩
        · right
          intro c hc
          obtain ⟨hc_b, hc_lt⟩ := hall c hc
          have hc_ne : c ≠ a₂ := fun h => ha2_nb (h ▸ hc_b)
          refine ⟨Finset.mem_insert_of_mem hc_b, ?_⟩
          simp only [burnTime', Function.update_of_ne hc_ne, Function.update_of_ne hv_ne]
          exact hc_lt
  refine ⟨sel', burn', burnTime', cur', ?_, ?_⟩
  · refine ⟨hdisj', fun v hv => Finset.mem_insert_of_mem (hS.singletons v hv), ?_, ?_,
      Or.inl hr_sel', hcur'_open, ?_, hburn_rule'⟩
    · intro v hv hne
      rcases Finset.mem_insert.mp hv with rfl | hv_old
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hS.sel_partner v hv_old hne)
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv_old
      · exact ⟨by rw [hinv a₁]; exact Finset.mem_insert_self _ _,
          by rw [hinv a₁]; exact ha12_ne.symm⟩
      · obtain ⟨h1, h2⟩ := hS.burn_partner v hv_old
        exact ⟨Finset.mem_insert_of_mem h1, h2⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv_old
      · simp [burnTime']
      · have hv_ne : v ≠ a₂ := fun h => ha2_nb (h ▸ hv_old)
        simp only [burnTime', Function.update_of_ne hv_ne]
        exact Nat.lt_succ_of_lt (hS.time_lt v hv_old)
  · have hsub : sel ∪ burn ⊂ sel' ∪ burn' := by
      rw [Finset.ssubset_iff_of_subset (Finset.union_subset_union
        (Finset.subset_insert _ _) (Finset.subset_insert _ _))]
      exact ⟨a₁, Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        by simp [ha1_ns, ha1_nb]⟩
    exact Finset.card_lt_card hsub

/-- **Theorem 6 (`\label{T1T2-thr}`, upper bound)**: Given a finite tree `T₁` and a partition
`C : Fin m → Finset V` (`m ≥ 1`) of its vertices into clusters of size at most `2`, there exists
a feasible GBST solution `sol : GBSTSolution C` (selecting exactly one vertex from each cluster)
every edge of which has length at most `3` in the graph metric of `T₁`. -/
theorem exists_cluster_selection_tree_dist_le_three {V : Type*} [Finite V]
    {T₁ : SimpleGraph V} (hT₁ : T₁.IsTree)
    {m : ℕ} (hm : 1 ≤ m) {C : Fin m → Finset V}
    (hC : IsClusterPartition m C) (hcard : ∀ i : Fin m, (C i).card ≤ 2) :
    ∃ sol : GBSTSolution C,
      ∀ x y : sol.verts, sol.tree.Adj x y → T₁.dist x.1 y.1 ≤ 3 := by
  have := Fintype.ofFinite V
  classical
  -- Cluster index and partner involution on `V`.
  let cid : V → Fin m := fun v => (hC.cover v).choose
  have hcid_mem : ∀ v, v ∈ C (cid v) := fun v => (hC.cover v).choose_spec
  have hcid_eq : ∀ {v i}, v ∈ C i → cid v = i := by
    intro v i hvi
    by_contra hne
    exact Finset.disjoint_left.mp (hC.pairwiseDisjoint hne) (hcid_mem v) hvi
  let partner : V → V := fun v =>
    if h : ((C (cid v)).erase v).Nonempty then h.choose else v
  have hpartner_mem : ∀ v, partner v ∈ C (cid v) := by
    intro v
    dsimp only [partner]
    split_ifs with h
    · exact Finset.mem_of_mem_erase h.choose_spec
    · exact hcid_mem v
  have hpartner_eq_or : ∀ v w, w ∈ C (cid v) ↔ w = v ∨ w = partner v := by
    intro v w
    constructor
    · intro hw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · right
        have hne : ((C (cid v)).erase v).Nonempty := ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩⟩
        have hp_spec : partner v ∈ (C (cid v)).erase v := by
          simp only [partner, hne, ↓reduceDIte]
          exact hne.choose_spec
        have hcard_er : ((C (cid v)).erase v).card = 1 := by
          have h1 := Finset.card_erase_of_mem (hcid_mem v)
          have h2 := hcard (cid v)
          have h3 : 1 ≤ ((C (cid v)).erase v).card := Finset.card_pos.mpr hne
          omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_er
        have h1 : w = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_erase.mpr ⟨hwv, hw⟩)
        have h2 : partner v = z := Finset.mem_singleton.mp (hz ▸ hp_spec)
        exact h1.trans h2.symm
    · rintro (h | h)
      · rw [h]; exact hcid_mem v
      · rw [h]; exact hpartner_mem v
  have hpartner_inv : Function.Involutive partner := by
    intro v
    have hcid_p : cid (partner v) = cid v := hcid_eq (hpartner_mem v)
    by_cases hEq : partner v = v
    · rw [hEq, hEq]
    · have hv_mem : v ∈ (C (cid (partner v))).erase (partner v) := by
        rw [hcid_p]
        exact Finset.mem_erase.mpr ⟨Ne.symm hEq, hcid_mem v⟩
      have hne : ((C (cid (partner v))).erase (partner v)).Nonempty := ⟨v, hv_mem⟩
      have hpp_mem : partner (partner v) ∈ (C (cid (partner v))).erase (partner v) := by
        simp only [partner, hne, ↓reduceDIte]
        exact hne.choose_spec
      have hpp_in : partner (partner v) ∈ C (cid v) := by
        rw [← hcid_p]; exact Finset.mem_of_mem_erase hpp_mem
      rcases (hpartner_eq_or v (partner (partner v))).mp hpp_in with h1 | h2
      · exact h1
      · exact absurd h2 (Finset.mem_erase.mp hpp_mem).1
  -- Pick an arbitrary root `r : V`.
  obtain ⟨r, _⟩ := hC.nonempty ⟨0, hm⟩
  -- Run the Node Selection process until all vertices are either selected or burned.
  have hterm : ∀ (rem : ℕ) (sel burn : Finset V) (burnTime : V → ℕ) (step : ℕ) (cur : Option V),
      SelectionInv hT₁ r partner sel burn burnTime step cur →
      (sel ∪ burn)ᶜ.card ≤ rem →
      ∃ (sel' burn' : Finset V) (burnTime' : V → ℕ) (step' : ℕ),
        SelectionInv hT₁ r partner sel' burn' burnTime' step' none ∧
        sel' ∪ burn' = Finset.univ := by
    intro rem
    induction rem with
    | zero =>
      intro sel burn burnTime step cur hS hrem
      have hfull : sel ∪ burn = Finset.univ := by
        have h0 : (sel ∪ burn)ᶜ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
        simpa using congrArg Compl.compl h0
      have hcur_none : cur = none := by
        cases hcur : cur with
        | none => rfl
        | some w =>
          obtain ⟨hws, hwb⟩ := hS.cur_open w hcur
          have hw : w ∈ sel ∪ burn := hfull ▸ Finset.mem_univ w
          exact absurd hw (by simp [hws, hwb])
      subst hcur_none
      exact ⟨sel, burn, burnTime, step, hS, hfull⟩
    | succ rem ih =>
      intro sel burn burnTime step cur hS hrem
      by_cases hne : (sel ∪ burn)ᶜ.Nonempty
      · obtain ⟨sel₁, burn₁, bt₁, cur₁, hS₁, hcard_lt⟩ := selection_step hT₁ r hpartner_inv hS hne
        have hrem₁ : (sel₁ ∪ burn₁)ᶜ.card ≤ rem := by
          have hc0 := Finset.card_compl (sel ∪ burn)
          have hc1 := Finset.card_compl (sel₁ ∪ burn₁)
          have hle1 : (sel₁ ∪ burn₁).card ≤ Fintype.card V := Finset.card_le_univ _
          omega
        exact ih sel₁ burn₁ bt₁ (step + 1) cur₁ hS₁ hrem₁
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hfull : sel ∪ burn = Finset.univ := by simpa using congrArg Compl.compl hne
        have hcur_none : cur = none := by
          cases hcur : cur with
          | none => rfl
          | some w =>
            obtain ⟨hws, hwb⟩ := hS.cur_open w hcur
            have hw : w ∈ sel ∪ burn := hfull ▸ Finset.mem_univ w
            exact absurd hw (by simp [hws, hwb])
        subst hcur_none
        exact ⟨sel, burn, burnTime, step, hS, hfull⟩
  let sel₀ : Finset V := Finset.univ.filter fun v => partner v = v
  let cur₀ : Option V := if partner r = r then none else some r
  have hinit : SelectionInv hT₁ r partner sel₀ ∅ (fun _ => 0) 0 cur₀ := by
    refine ⟨Finset.disjoint_empty_right _,
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩,
      fun v hv hne => absurd (Finset.mem_filter.mp hv).2 hne,
      fun _ hv => False.elim (Finset.notMem_empty _ hv), ?_, ?_,
      fun _ hv => False.elim (Finset.notMem_empty _ hv),
      fun _ hv => False.elim (Finset.notMem_empty _ hv)⟩
    · by_cases hpr : partner r = r
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr⟩)
      · exact Or.inr (by simp [cur₀, hpr])
    · intro w hw
      dsimp only [cur₀] at hw
      split_ifs at hw with hpr
      · obtain rfl := Option.some.inj hw
        exact ⟨by simp [sel₀, hpr], Finset.notMem_empty _⟩
  obtain ⟨sel, burn, burnTime, step, hS, hfull⟩ :=
    hterm (Fintype.card V) sel₀ ∅ (fun _ => 0) 0 cur₀ hinit (Finset.card_le_univ _)
  have hr_sel : r ∈ sel := hS.root_ready.resolve_right (by simp)
  have hpart_or : ∀ v : V, v ∈ sel ∨ v ∈ burn := fun v =>
    Finset.mem_union.mp (hfull ▸ Finset.mem_univ v)
  -- Phase 2: for every `a ∈ sel \ {r}`, find a strictly shallower `b ∈ sel` at `T₁.dist a b ≤ 3`.
  have hex_parent : ∀ a : sel, a.1 ≠ r →
      ∃ b : sel, rootedDepth hT₁ r b.1 < rootedDepth hT₁ r a.1 ∧ T₁.dist a.1 b.1 ≤ 3 := by
    intro ⟨a, ha_sel⟩ har
    let a₁ := hT₁.parent r a
    have ha_a1_dist : T₁.dist a a₁ = 1 := graph_dist_eq_one_ts hT₁.connected (hT₁.adj_parent r har)
    have hdep_a1 : rootedDepth hT₁ r a₁ + 1 = rootedDepth hT₁ r a := rootedDepth_parent hT₁ r har
    by_cases ha1_sel : a₁ ∈ sel
    · exact ⟨⟨a₁, ha1_sel⟩, by dsimp only; omega, by dsimp only; omega⟩
    · have ha1_burn : a₁ ∈ burn := (hpart_or a₁).resolve_left ha1_sel
      obtain ⟨ha1_ne_r, hrule1⟩ := hS.burn_rule a₁ ha1_burn
      let a₂ := hT₁.parent r a₁
      have ha1_a2_dist : T₁.dist a₁ a₂ = 1 :=
        graph_dist_eq_one_ts hT₁.connected (hT₁.adj_parent r ha1_ne_r)
      have hdep_a2 : rootedDepth hT₁ r a₂ + 1 = rootedDepth hT₁ r a₁ :=
        rootedDepth_parent hT₁ r ha1_ne_r
      by_cases ha2_sel : a₂ ∈ sel
      · refine ⟨⟨a₂, ha2_sel⟩, by dsimp only; omega, ?_⟩
        have htri := graph_dist_triangle_ts hT₁.connected a a₁ a₂
        dsimp only; omega
      · have hrule1' : a₂ ∈ burn ∧ burnTime a₂ < burnTime a₁ := by
          rcases hrule1 with h | h | ⟨hb, hlt, _⟩
          · exact absurd h ha2_sel
          · cases h
          · exact ⟨hb, hlt⟩
        obtain ⟨ha2_ne_r, hrule2⟩ := hS.burn_rule a₂ hrule1'.1
        let a₃ := hT₁.parent r a₂
        have ha2_a3_dist : T₁.dist a₂ a₃ = 1 :=
          graph_dist_eq_one_ts hT₁.connected (hT₁.adj_parent r ha2_ne_r)
        have hdep_a3 : rootedDepth hT₁ r a₃ + 1 = rootedDepth hT₁ r a₂ :=
          rootedDepth_parent hT₁ r ha2_ne_r
        by_cases ha3_sel : a₃ ∈ sel
        · refine ⟨⟨a₃, ha3_sel⟩, by dsimp only; omega, ?_⟩
          have htri1 := graph_dist_triangle_ts hT₁.connected a a₁ a₂
          have htri2 := graph_dist_triangle_ts hT₁.connected a a₂ a₃
          dsimp only; omega
        · rcases hrule2 with h | h | ⟨_, _, hch2⟩
          · exact absurd h ha3_sel
          · cases h
          · rcases hch2 with ⟨c, hc, hc_sel | hc_cur⟩ | hall2
            · have hcm := (mem_childrenFinset hT₁ r a₂ c).mp hc
              have hdep_c : rootedDepth hT₁ r a₂ + 1 = rootedDepth hT₁ r c := by
                rw [← hcm.2]; exact rootedDepth_parent hT₁ r hcm.1
              have ha2_c_dist : T₁.dist a₂ c = 1 :=
                graph_dist_eq_one_ts hT₁.connected (hcm.2 ▸ (hT₁.adj_parent r hcm.1).symm)
              refine ⟨⟨c, hc_sel⟩, by dsimp only; omega, ?_⟩
              have htri1 := graph_dist_triangle_ts hT₁.connected a a₁ a₂
              have htri2 := graph_dist_triangle_ts hT₁.connected a a₂ c
              dsimp only; omega
            · cases hc_cur
            · have ha1_child : a₁ ∈ childrenFinset hT₁ r a₂ :=
                (mem_childrenFinset hT₁ r a₂ a₁).mpr ⟨ha1_ne_r, rfl⟩
              have hlt_contra := (hall2 a₁ ha1_child).2
              omega
  -- Define `T₂ = parentGraph p₂` on `sel`.
  let p₂ : sel → sel := fun x =>
    if h : x.1 = r then ⟨r, hr_sel⟩ else (hex_parent x h).choose
  let T₂ : SimpleGraph sel := SimpleGraph.parentGraph p₂
  have hT₂_tree : T₂.IsTree := by
    refine isTree_parentGraph_of_rank_lt ⟨r, hr_sel⟩ p₂ (fun x => rootedDepth hT₁ r x.1)
      (by simp [p₂]) ?_
    intro x hx
    have hxr : x.1 ≠ r := fun h => hx (Subtype.ext h)
    simp only [p₂, hxr, ↓reduceDIte]
    exact (hex_parent x hxr).choose_spec.1
  have hT₂_hits : ∀ i : Fin m, ∃! x : V, x ∈ sel ∧ x ∈ C i := by
    intro i
    obtain ⟨v, hvi⟩ := hC.nonempty i
    have hcid_v : cid v = i := hcid_eq hvi
    have hmem_iff : ∀ w, w ∈ C i ↔ w = v ∨ w = partner v := by
      rw [← hcid_v]; exact hpartner_eq_or v
    rcases hpart_or v with hv_s | hv_b
    · refine ⟨v, ⟨hv_s, hvi⟩, ?_⟩
      rintro w ⟨hw_s, hwi⟩
      rcases (hmem_iff w).mp hwi with rfl | rfl
      · rfl
      · by_cases hEq : partner v = v
        · exact hEq
        · exact absurd (hS.sel_partner v hv_s hEq)
            (Finset.disjoint_left.mp hS.disj hw_s)
    · obtain ⟨hp_s, hp_ne⟩ := hS.burn_partner v hv_b
      refine ⟨partner v, ⟨hp_s, (hmem_iff (partner v)).mpr (Or.inr rfl)⟩, ?_⟩
      rintro w ⟨hw_s, hwi⟩
      rcases (hmem_iff w).mp hwi with rfl | rfl
      · exact absurd hv_b (Finset.disjoint_left.mp hS.disj hw_s)
      · rfl
  refine ⟨⟨sel, T₂, hT₂_tree, hT₂_hits⟩, ?_⟩
  intro x y hxy
  rcases (SimpleGraph.parentGraph_adj.mp hxy).2 with hEq | hEq
  · subst hEq
    by_cases hxr : x.1 = r
    · simp [p₂, hxr]
    · simp only [p₂, hxr, ↓reduceDIte]
      exact (hex_parent x hxr).choose_spec.2
  · subst hEq
    rw [SimpleGraph.dist_comm]
    by_cases hyr : y.1 = r
    · simp [p₂, hyr]
    · simp only [p₂, hyr, ↓reduceDIte]
      exact (hex_parent y hyr).choose_spec.2

/-! ### Theorem 6: tightness lower bound (`main.tex:349-357`) -/

/-- The 5 clusters `{a}, {b₁, b₂}, {c₁, c₂}, {d₁, d₂}, {e}` on `Fin 8` (vertices labeled
`a = 0, b₁ = 1, c₁ = 2, d₁ = 3, c₂ = 4, d₂ = 5, b₂ = 6, e = 7`) from `main.tex:349-357`. -/
def lboundClusters : Fin 5 → Finset (Fin 8)
  | 0 => {0}
  | 1 => {1, 6}
  | 2 => {2, 4}
  | 3 => {3, 5}
  | 4 => {7}

/-- `SimpleGraph.pathGraph n` (`n ≥ 1`) is a tree. -/
theorem isTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).IsTree := by
  let p : Fin n → Fin n := fun i => if h : i.1 = 0 then ⟨0, hn⟩ else ⟨i.1 - 1, by omega⟩
  have hpt : (SimpleGraph.parentGraph p).IsTree := by
    refine isTree_parentGraph_of_rank_lt ⟨0, hn⟩ p (fun i => i.1) (by simp [p]) ?_
    intro i hi
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp only [p, hi0, ↓reduceDIte]
    omega
  have hEq : SimpleGraph.pathGraph n = SimpleGraph.parentGraph p := by
    ext i j
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.parentGraph_adj]
    constructor
    · rintro (h | h)
      · refine ⟨fun hEq => by subst hEq; omega, Or.inr ?_⟩
        apply Fin.ext
        have hj0 : j.1 ≠ 0 := by omega
        simp only [p, hj0, ↓reduceDIte]
        omega
      · refine ⟨fun hEq => by subst hEq; omega, Or.inl ?_⟩
        apply Fin.ext
        have hi0 : i.1 ≠ 0 := by omega
        simp only [p, hi0, ↓reduceDIte]
        omega
    · rintro ⟨hne, h | h⟩
      · have hi0 : i.1 ≠ 0 := fun h0 => hne (by
          rw [← h]; apply Fin.ext; simp [p, h0])
        have hval := congrArg Fin.val h
        simp only [p, hi0, ↓reduceDIte] at hval
        exact Or.inr (by omega)
      · have hj0 : j.1 ≠ 0 := fun h0 => hne (by
          rw [← h]; apply Fin.ext; simp [p, h0])
        have hval := congrArg Fin.val h
        simp only [p, hj0, ↓reduceDIte] at hval
        exact Or.inl (by omega)
  rw [hEq]
  exact hpt

/-- Distance lower bound in `pathGraph n`: `|(i : ℤ) - j| ≤ (pathGraph n).dist i j`. -/
private theorem natAbs_sub_le_pathGraph_dist {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    ((i.1 : ℤ) - (j.1 : ℤ)).natAbs ≤ (SimpleGraph.pathGraph n).dist i j := by
  have hwalk : ∀ {a b : Fin n} (p : (SimpleGraph.pathGraph n).Walk a b),
      |(a.1 : ℤ) - (b.1 : ℤ)| ≤ (p.length : ℤ) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hedge : |(x.1 : ℤ) - (y.1 : ℤ)| ≤ 1 := by
        rw [SimpleGraph.pathGraph_adj] at hxy
        rw [abs_le]
        omega
      have htri : |(x.1 : ℤ) - (z.1 : ℤ)| ≤ |(x.1 : ℤ) - (y.1 : ℤ)| + |(y.1 : ℤ) - (z.1 : ℤ)| := by
        simpa [sub_add_sub_cancel] using abs_add_le ((x.1 : ℤ) - (y.1 : ℤ)) ((y.1 : ℤ) - (z.1 : ℤ))
      linarith
  obtain ⟨p, hp⟩ := ((isTree_pathGraph hn).connected i j).exists_walk_length_eq_dist
  have hle := hwalk p
  rw [hp] at hle
  have habs : (((i.1 : ℤ) - (j.1 : ℤ)).natAbs : ℤ) = |(i.1 : ℤ) - (j.1 : ℤ)| :=
    Int.natCast_natAbs _
  exact_mod_cast (habs.symm ▸ hle)

/-- **Theorem 6 (`\label{T1T2-thr}`, tightness lower bound, `main.tex:349-357`)**:
`lboundClusters` partitions `pathGraph 8` into 5 clusters of size at most `2`, and *every*
feasible `GBSTSolution lboundClusters` contains an edge whose endpoints lie at distance at least
`3` in `pathGraph 8`. -/
theorem cluster_selection_dist_three_tight :
    (SimpleGraph.pathGraph 8).IsTree ∧
    IsClusterPartition 5 lboundClusters ∧
    (∀ i : Fin 5, (lboundClusters i).card ≤ 2) ∧
    ∀ sol : GBSTSolution lboundClusters,
      ∃ x y : sol.verts, sol.tree.Adj x y ∧ 3 ≤ (SimpleGraph.pathGraph 8).dist x.1 y.1 := by
  refine ⟨isTree_pathGraph (by omega), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lboundClusters]
  · intro x
    fin_cases x
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro sol
    -- Extract which nodes are selected from each cluster.
    have h0 : (0 : Fin 8) ∈ sol.verts := by
      obtain ⟨x, ⟨hxV, hxC⟩, _⟩ := sol.hitsCluster 0
      have hx0 : x = 0 := by simpa [lboundClusters] using hxC
      exact hx0 ▸ hxV
    have h7 : (7 : Fin 8) ∈ sol.verts := by
      obtain ⟨x, ⟨hxV, hxC⟩, _⟩ := sol.hitsCluster 4
      have hx7 : x = 7 := by simpa [lboundClusters] using hxC
      exact hx7 ▸ hxV
    have hpair : ∀ (i : Fin 5) (a b : Fin 8), lboundClusters i = {a, b} → a ≠ b →
        (a ∈ sol.verts ∧ b ∉ sol.verts) ∨ (b ∈ sol.verts ∧ a ∉ sol.verts) := by
      intro i a b hEq hab
      obtain ⟨x, ⟨hxV, hxC⟩, huniq⟩ := sol.hitsCluster i
      rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hxC
      rcases hxC with rfl | rfl
      · exact Or.inl ⟨hxV, fun hb => hab.symm (huniq b ⟨hb, by simp [hEq]⟩)⟩
      · exact Or.inr ⟨hxV, fun ha => hab (huniq a ⟨ha, by simp [hEq]⟩)⟩
    have hB := hpair 1 1 6 rfl (by decide)
    have hC := hpair 2 2 4 rfl (by decide)
    have hD := hpair 3 3 5 rfl (by decide)
    -- Every choice of `(b, c, d)` leaves two consecutive missing integers `{t + 1, t + 2}`.
    have hgap : ∃ t : Fin 5,
        (⟨t.1 + 1, by omega⟩ : Fin 8) ∉ sol.verts ∧
        (⟨t.1 + 2, by omega⟩ : Fin 8) ∉ sol.verts := by
      rcases hB with ⟨_, h6⟩ | ⟨_, h1⟩ <;>
      rcases hC with ⟨_, h4⟩ | ⟨_, h2⟩ <;>
      rcases hD with ⟨_, h5⟩ | ⟨_, h3⟩
      · exact ⟨3, h4, h5⟩
      · exact ⟨2, h3, h4⟩
      · exact ⟨4, h5, h6⟩
      · exact ⟨1, h2, h3⟩
      · exact ⟨3, h4, h5⟩
      · exact ⟨2, h3, h4⟩
      · exact ⟨0, h1, h2⟩
      · exact ⟨0, h1, h2⟩
    obtain ⟨t, hnt1, hnt2⟩ := hgap
    -- Any walk in `sol.tree` from `0` (`≤ t`) to `7` (`≥ t + 3`) must jump over `{t + 1, t + 2}`.
    have hjump : ∀ {u v : sol.verts} (p : sol.tree.Walk u v),
        u.1.1 ≤ t.1 → t.1 + 3 ≤ v.1.1 →
        ∃ x y : sol.verts, sol.tree.Adj x y ∧ 3 ≤ ((x.1.1 : ℤ) - (y.1.1 : ℤ)).natAbs := by
      intro u v p
      induction p with
      | nil => intro h1 h2; omega
      | @cons a b c hab q ih =>
        intro ha hc
        by_cases hb : b.1.1 ≤ t.1
        · exact ih hb hc
        · have hb_ge : t.1 + 3 ≤ b.1.1 := by
            have hb1 : b.1.1 ≠ t.1 + 1 := fun h => hnt1 (by
              have : (⟨t.1 + 1, by omega⟩ : Fin 8) = b.1 := Fin.ext h.symm
              exact this ▸ b.2)
            have hb2 : b.1.1 ≠ t.1 + 2 := fun h => hnt2 (by
              have : (⟨t.1 + 2, by omega⟩ : Fin 8) = b.1 := Fin.ext h.symm
              exact this ▸ b.2)
            omega
          exact ⟨a, b, hab, by omega⟩
    obtain ⟨p⟩ := sol.isTree.connected ⟨0, h0⟩ ⟨7, h7⟩
    obtain ⟨x, y, hxy, hdist⟩ := hjump p (by simp) (by have := t.2; dsimp; omega)
    exact ⟨x, y, hxy, hdist.trans (natAbs_sub_le_pathGraph_dist (by omega) x.1 y.1)⟩

/-! ### Theorem 5: 3-approximation for metric 2-GBST -/

/-- Threshold graph at threshold `w`: edges join distinct points at distance at most `w`. -/
private def threshGraph {V : Type*} [PseudoMetricSpace V] (w : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ dist u v ≤ w
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Theorem 5 (`\label{2GBST-thr}`, metric approximation guarantee)**: Given a finite
pseudometric space `V` partitioned into `m ≥ 1` clusters `C` of size at most `2`, there exists a
feasible 2-GBST solution `sol` with `sol.bottleneck ≤ 3 * opt.bottleneck` for every feasible
solution `opt : GBSTSolution C`. -/
theorem exists_twoGBST_approx {V : Type*} [PseudoMetricSpace V]
    {m : ℕ} (hm : 1 ≤ m) {C : Fin m → Finset V}
    (hC : IsClusterPartition m C) (hcard : ∀ i : Fin m, (C i).card ≤ 2) :
    ∃ sol : GBSTSolution C,
      ∀ opt : GBSTSolution C, sol.bottleneck ≤ 3 * opt.bottleneck := by
  classical
  have : Finite V := by
    let U : Finset V := Finset.univ.biUnion C
    have hU : ∀ v : V, v ∈ U := fun v =>
      let ⟨i, hi⟩ := hC.cover v
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
    exact Finite.of_injective (fun v : V => (⟨v, hU v⟩ : U)) fun _ _ h => congrArg Subtype.val h
  let : Fintype V := Fintype.ofFinite V
  have hneV : Nonempty V := by
    obtain ⟨v, _⟩ := hC.nonempty ⟨0, hm⟩
    exact ⟨v⟩
  -- Finite candidate set of all pairwise distances in `V`.
  let W : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun p : V × V => dist p.1 p.2
  have h0_mem : (0 : ℝ) ∈ W := by
    obtain ⟨v⟩ := hneV
    exact Finset.mem_image.mpr
      ⟨(v, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, dist_self v⟩
  let valid : ℝ → Prop := fun w =>
    0 ≤ w ∧ ∃ S : Finset V,
      ((threshGraph w).induce (S : Set V)).Connected ∧
      ∀ i : Fin m, (S ∩ C i).Nonempty
  let Wval : Finset ℝ := W.filter valid
  have hWval_ne : Wval.Nonempty := by
    let wmax := W.max' ⟨0, h0_mem⟩
    have hwmax_mem : wmax ∈ W := Finset.max'_mem W ⟨0, h0_mem⟩
    have hwmax_nn : 0 ≤ wmax := Finset.le_max' W 0 h0_mem
    refine ⟨wmax, Finset.mem_filter.mpr ⟨hwmax_mem, hwmax_nn, Finset.univ, ?_, ?_⟩⟩
    · have : Nonempty (Finset.univ : Finset V) := ⟨⟨hneV.some, Finset.mem_univ _⟩⟩
      refine ⟨fun a b => ?_⟩
      by_cases hab : a = b
      · rw [hab]
      · have hdist_le : dist a.1 b.1 ≤ wmax := Finset.le_max' W _
          (Finset.mem_image.mpr ⟨(a.1, b.1),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
        have hadj : ((threshGraph wmax).induce ((Finset.univ : Finset V) : Set V)).Adj a b :=
          SimpleGraph.induce_adj.mpr ⟨fun h => hab (Subtype.ext h), hdist_le⟩
        exact hadj.reachable
    · intro i
      obtain ⟨v, hvi⟩ := hC.nonempty i
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_univ v, hvi⟩⟩
  let wstar := Wval.min' hWval_ne
  have hwstar_valid : valid wstar := (Finset.mem_filter.mp (Finset.min'_mem Wval hWval_ne)).2
  obtain ⟨hwstar_nn, S, hS_conn, hS_hits⟩ := hwstar_valid
  -- Take a spanning tree `T₁` of `(threshGraph wstar).induce S`.
  obtain ⟨T₁, hT₁_mst⟩ := SimpleGraph.exists_isMST hS_conn (edgeDist (V := S))
  have hT₁_le : T₁ ≤ (threshGraph wstar).induce (S : Set V) := hT₁_mst.1.1
  have hT₁_tree : T₁.IsTree := hT₁_mst.1.2
  have hT₁_bn : bottleneck T₁ ≤ wstar := by
    rw [bottleneck_le_iff hwstar_nn]
    intro x y hxy
    exact (hT₁_le hxy).2
  -- Restrict clusters `C` to `S`.
  let CS : Fin m → Finset S := fun i => Finset.univ.filter fun x : S => x.1 ∈ C i
  have hCS_part : IsClusterPartition m CS := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact Finset.disjoint_left.mp (hC.pairwiseDisjoint hij)
        (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
    · intro x
      obtain ⟨i, hxi⟩ := hC.cover x.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi⟩⟩
    · intro i
      obtain ⟨v, hv⟩ := hS_hits i
      obtain ⟨hvS, hvC⟩ := Finset.mem_inter.mp hv
      exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩⟩
  have hCS_card : ∀ i : Fin m, (CS i).card ≤ 2 := by
    intro i
    have hsub : (CS i).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C i := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hy).2
    calc (CS i).card
        = ((CS i).map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (C i).card := Finset.card_le_card hsub
      _ ≤ 2 := hcard i
  -- Apply Theorem 6 to `(T₁, CS)` to obtain `solS` with every edge at `T₁.dist ≤ 3`.
  obtain ⟨solS, hsolS_dist⟩ :=
    exists_cluster_selection_tree_dist_le_three hT₁_tree hm hCS_part hCS_card
  -- Lift `solS` from `S` back to `V`.
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let vertsV : Finset V := solS.verts.map emb
  let eqv : solS.verts ≃ vertsV :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hmem : x.1 ∈ vertsV := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hmem).choose_spec.2)
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Finset.mem_map.mp hy).choose_spec.2 }
  have heqv_symm_val : ∀ y : vertsV, (eqv.symm y).1.1 = y.1 := fun y =>
    (Finset.mem_map.mp y.2).choose_spec.2
  let treeV : SimpleGraph vertsV := solS.tree.comap eqv.symm
  have htreeV : treeV.IsTree := by
    obtain ⟨r0⟩ := solS.isTree.connected.nonempty
    let p : vertsV → vertsV := fun x => eqv (solS.isTree.parent r0 (eqv.symm x))
    have hpt : (SimpleGraph.parentGraph p).IsTree := by
      refine isTree_parentGraph_of_rank_lt (eqv r0) p
        (fun x => rootedDepth solS.isTree r0 (eqv.symm x)) (by simp [p]) ?_
      intro x hx
      have hne : eqv.symm x ≠ r0 := fun h => hx (eqv.symm.injective (by simp [h]))
      simp only [p, Equiv.symm_apply_apply]
      have hpar := rootedDepth_parent solS.isTree r0 hne
      omega
    have hEq : treeV = SimpleGraph.parentGraph p := by
      ext x y
      simp only [treeV, SimpleGraph.comap_adj, SimpleGraph.parentGraph_adj,
        solS.isTree.adj_iff_parent r0]
      constructor
      · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
        · refine ⟨fun hEq => ?_, Or.inl (by simp [p, hpx])⟩
          rw [hEq] at hpx
          exact (solS.isTree.adj_parent r0 (hEq ▸ hx)).ne hpx.symm
        · refine ⟨fun hEq => ?_, Or.inr (by simp [p, hpy])⟩
          rw [← hEq] at hpy
          exact (solS.isTree.adj_parent r0 (hEq.symm ▸ hy)).ne hpy.symm
      · rintro ⟨hne, h1 | h2⟩
        · have hx : eqv.symm x ≠ r0 := by
            intro h
            apply hne
            rw [← h1]
            simp only [p, h, solS.isTree.parent_self]
            exact (eqv.eq_symm_apply.mp h.symm).symm
          exact Or.inl ⟨hx, by simpa [p] using congrArg eqv.symm h1⟩
        · have hy : eqv.symm y ≠ r0 := by
            intro h
            apply hne
            rw [← h2]
            simp only [p, h, solS.isTree.parent_self]
            exact eqv.eq_symm_apply.mp h.symm
          exact Or.inr ⟨hy, by simpa [p] using congrArg eqv.symm h2⟩
    rw [hEq]
    exact hpt
  let sol : GBSTSolution C :=
    { verts := vertsV
      tree := treeV
      isTree := htreeV
      hitsCluster := fun i => by
        obtain ⟨x, ⟨hxV, hxC⟩, huniq⟩ := solS.hitsCluster i
        refine ⟨x.1, ⟨Finset.mem_map.mpr ⟨x, hxV, rfl⟩, (Finset.mem_filter.mp hxC).2⟩, ?_⟩
        rintro y ⟨hyV, hyC⟩
        obtain ⟨y', hy'V, rfl⟩ := Finset.mem_map.mp hyV
        exact congrArg Subtype.val
          (huniq y' ⟨hy'V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC⟩⟩) }
  have hsol_le : sol.bottleneck ≤ 3 * wstar := by
    have hnn : 0 ≤ 3 * wstar := by linarith
    rw [sol.bottleneck_eq, bottleneck_le_iff hnn]
    intro x y hxy
    have hdist3 : T₁.dist (eqv.symm x).1 (eqv.symm y).1 ≤ 3 :=
      hsolS_dist (eqv.symm x) (eqv.symm y) hxy
    have hmet : dist (eqv.symm x).1.1 (eqv.symm y).1.1 ≤ (3 : ℝ) * bottleneck T₁ := by
      have h1 := dist_le_mul_bottleneck_of_dist_le hT₁_tree.connected hdist3
      simpa only [Subtype.dist_eq, Nat.cast_ofNat] using h1
    rw [heqv_symm_val x, heqv_symm_val y] at hmet
    rw [Subtype.dist_eq]
    linarith
  refine ⟨sol, fun opt => ?_⟩
  -- Every feasible `opt` gives a valid threshold `opt.bottleneck ∈ W`, so `wstar ≤ opt.bottleneck`.
  have hopt_mem_W : opt.bottleneck ∈ W := by
    by_cases hcard2 : 2 ≤ Fintype.card opt.verts
    · obtain ⟨u, v, _, hlong⟩ := exists_longest_edge_of_isTree opt.isTree hcard2
      rw [opt.bottleneck_eq, ← hlong]
      exact Finset.mem_image.mpr ⟨(u.1, v.1),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    · have hsub : Subsingleton opt.verts := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hzero : opt.bottleneck = 0 := by
        apply le_antisymm _ opt.bottleneck_nonneg
        rw [opt.bottleneck_eq, bottleneck_le_iff le_rfl]
        intro x y hxy
        exact absurd (Subsingleton.elim x y) hxy.ne
      rw [hzero]
      exact h0_mem
  have hopt_valid : valid opt.bottleneck := by
    refine ⟨opt.bottleneck_nonneg, opt.verts, ?_, ?_⟩
    · have hle : opt.tree ≤ (threshGraph opt.bottleneck).induce (opt.verts : Set V) := by
        intro x y hxy
        refine ⟨fun h => hxy.ne (Subtype.ext h), ?_⟩
        rw [opt.bottleneck_eq]
        exact dist_le_bottleneck (G := opt.tree) hxy
      have : Nonempty opt.verts := opt.isTree.connected.nonempty
      exact ⟨fun a b => (opt.isTree.connected a b).mono hle⟩
    · intro i
      obtain ⟨x, ⟨hxV, hxC⟩, _⟩ := opt.hitsCluster i
      exact ⟨x, Finset.mem_inter.mpr ⟨hxV, hxC⟩⟩
  have hwstar_le : wstar ≤ opt.bottleneck :=
    Finset.min'_le Wval opt.bottleneck (Finset.mem_filter.mpr ⟨hopt_mem_W, hopt_valid⟩)
  linarith

/-! ### Section 1.2 TSP Extension: 9-approximation for metric 2-GTSP (`main.tex:141`) -/

/-- A feasible solution to the generalized bottleneck TSP (GBTSP / GTSP) problem for clusters `C`:
a bottleneck tour visiting exactly one point from each cluster `C i`. -/
@[ext]
structure GTSPSolution {V : Type*} {m : ℕ} (C : Fin m → Finset V) where
  /-- Selected vertex set (one representative per cluster). -/
  verts : Finset V
  /-- Bottleneck tour on `verts`. -/
  tour : BottleneckTour verts
  /-- `verts` contains exactly one vertex from each cluster `C i`. -/
  hitsCluster : ∀ i : Fin m, ∃! x : V, x ∈ verts ∧ x ∈ C i

/-- Bottleneck of a GTSP solution. -/
noncomputable def GTSPSolution.bottleneck {V : Type*} [PseudoMetricSpace V]
    {m : ℕ} {C : Fin m → Finset V} (sol : GTSPSolution C) : ℝ :=
  sol.tour.bottleneck

/-- **Section 1.2 (`main.tex:141`)**: Converting the `3`-approximate `2`-GBST tree into a
bottleneck tour via Karaganis's theorem (`T³` is Hamiltonian) yields a `9`-approximation for
metric `2`-GTSP. -/
theorem exists_twoGTSP_approx {V : Type*} [PseudoMetricSpace V]
    {m : ℕ} (hm : 1 ≤ m) {C : Fin m → Finset V}
    (hC : IsClusterPartition m C) (hcard : ∀ i : Fin m, (C i).card ≤ 2) :
    ∃ sol : GTSPSolution C,
      ∀ opt : GTSPSolution C, sol.bottleneck ≤ 9 * opt.bottleneck := by
  classical
  obtain ⟨gbst, hgbst⟩ := exists_twoGBST_approx hm hC hcard
  obtain ⟨τ, hτ⟩ := exists_tour_of_isTree_le_three_mul gbst.isTree
  refine ⟨⟨gbst.verts, τ, gbst.hitsCluster⟩, fun opt => ?_⟩
  have : Nonempty opt.verts :=
    ⟨⟨(opt.hitsCluster ⟨0, hm⟩).choose, (opt.hitsCluster ⟨0, hm⟩).choose_spec.1.1⟩⟩
  obtain ⟨Topt, hTopt_tree, hTopt_le⟩ := exists_isTree_of_tour_le opt.tour
  let optGBST : GBSTSolution C := ⟨opt.verts, Topt, hTopt_tree, opt.hitsCluster⟩
  have h1 : optGBST.bottleneck ≤ opt.bottleneck := by
    rw [optGBST.bottleneck_eq]
    exact hTopt_le
  calc τ.bottleneck ≤ 3 * bottleneck gbst.tree := hτ
    _ = 3 * gbst.bottleneck := by rw [gbst.bottleneck_eq]
    _ ≤ 3 * (3 * optGBST.bottleneck) := mul_le_mul_of_nonneg_left (hgbst optGBST) (by norm_num)
    _ ≤ 3 * (3 * opt.bottleneck) := by linarith
    _ = 9 * opt.bottleneck := by ring

end Papers.arxiv_2111_05780
