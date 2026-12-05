module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08980.SpanEquiv
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Cartesian Zero-Span Characterization and Path Corollaries (`arXiv:2111.08980`)

This module formalizes the Cartesian zero-span characterization, radius-1 equality, and
path-graph edge-span corollaries of Section 4 (`tri`, lines 641 and 681–707) of Banič and
Taranenko, *Span of a Graph: Keeping the Safety Distance* (`arXiv:2111.08980`, DMTCS 25:1, 2023).

## Main declarations

- **Cartesian 0-span characterization (`thm:cSpanZero`)**:
  `offDiagBoxSubgraph_connected_of_not_isTree`,
  `offDiagBoxSubgraph_edgeSpansBothFactors_of_not_isTree`,
  `offDiagBoxSubgraph_connected_of_three_le_degree`,
  `offDiagBoxSubgraph_edgeSpansBothFactors_of_three_le_degree`,
  `one_le_cartesianEdgeSpan_of_not_isTree_or_three_le_degree`, `cartesian_span_eq_zero_tfae`.
- **Radius-1 and path equality (`equal:c`)**:
  `cartesianEdgeSpan_eq_one_of_not_pathGraph_of_radius_eq_one`,
  `cartesianVertexSpan_eq_one_of_not_pathGraph_of_radius_eq_one`,
  `cartesianEdgeSpan_eq_cartesianVertexSpan_of_pathGraph_or_radius_eq_one`.
- **Path-graph edge span corollaries (`L641`)**:
  `strongEdgeSpan_eq_strongVertexSpan_pathGraph`, `strongEdgeSpan_pathGraph`,
  `directEdgeSpan_eq_directVertexSpan_pathGraph`, `directEdgeSpan_pathGraph`,
  `cartesianEdgeSpan_pathGraph`, `one_lt_radius_pathGraph`,
  `pathGraph_radius_gt_one_span_eq_witness`.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980`):
- Path-graph remarks (L641), `thm:cSpanZero` (L681–697), and `equal:c` (L699–707).

## Formalization Notes

None (the proof of `equal:c` at `dmtcs-final.tex:706` prints `\dvSpan{H}=\deSpan{H}=1` as a
typographical slip for `\cvSpan{H}=\ceSpan{H}=1`; the theorem statement itself is true).
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph

/-! ### 0. Shared Walk and Finset Helpers -/

section Helpers

private lemma exists_boundary_walk {V : Type*} {H : SimpleGraph V} (S : Set V)
    {a b : V} (p : H.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ x y : V, x ∉ S ∧ y ∈ S ∧ H.Adj x y ∧
      ∃ w : H.Walk a x, ∀ z ∈ w.support, z ∉ S := by
  induction p with
  | nil => exact absurd hb ha
  | @cons a d b hadj p' ih =>
    by_cases hd : d ∈ S
    · exact ⟨a, d, ha, hd, hadj, .nil, fun z hz ↦ by simp_all⟩
    · obtain ⟨x, y, hx, hy, hxy, w, hw⟩ := ih hd hb
      refine ⟨x, y, hx, hy, hxy, .cons hadj w, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact hw z hz'

private lemma finset_card_three_le_exists {V : Type*} {s : Finset V} (hs : 3 ≤ s.card) :
    ∃ a b c : V, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  rw [Finset.mem_erase] at hb'
  have h2 : 1 ≤ ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr hb')]
    omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hc'
  exact ⟨a, b, c, ha, hb'.2, hc'.2.2, hb'.1.symm, hc'.2.1.symm, hc'.1.symm⟩

private lemma exists_ne_of_two_distinct {V : Type*} {u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂) (a b : V) :
    ∃ z : V, z ∈ ({u₀, u₁, u₂} : Set V) ∧ z ≠ a ∧ z ≠ b := by
  by_cases h0 : u₀ ≠ a ∧ u₀ ≠ b
  · exact ⟨u₀, by simp, h0.1, h0.2⟩
  · by_cases h1 : u₁ ≠ a ∧ u₁ ≠ b
    · exact ⟨u₁, by simp, h1.1, h1.2⟩
    · refine ⟨u₂, by simp, ?_, ?_⟩ <;> intro h <;> subst h <;>
        rcases not_and_or.mp h0 with h0a | h0b <;>
        rcases not_and_or.mp h1 with h1a | h1b <;> simp_all

end Helpers

/-! ### 3. Cartesian Zero-Span Characterization (`thm:cSpanZero`, `equal:c`) -/

section CartesianZero

variable {V : Type*}

private lemma offDiagVert_reachable_swap {H : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hr : H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hab) (H.offDiagVert hcd)) :
    H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hab.symm) (H.offDiagVert hcd.symm) := by
  let φ : H.offDiagBoxSubgraph.coe →g H.offDiagBoxSubgraph.coe :=
    ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩, fun h ↦ by
      rcases (offDiagBoxSubgraph_adj H).mp h with ⟨h1, h2, hadj⟩
      refine (offDiagBoxSubgraph_adj H).mpr ⟨h1.symm, h2.symm, ?_⟩
      rcases boxProd_adj.mp hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact boxProd_adj.mpr (Or.inr ⟨ha, hb⟩)
      · exact boxProd_adj.mpr (Or.inl ⟨ha, hb⟩)⟩
  exact hr.map φ

private lemma offDiagVert_step_left {H : SimpleGraph V} {a₁ a₂ b : V}
    (hadj : H.Adj a₁ a₂) (h1 : a₁ ≠ b) (h2 : a₂ ≠ b) :
    H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert h1) (H.offDiagVert h2) := by
  have hadj' : H.offDiagBoxSubgraph.coe.Adj (H.offDiagVert h1) (H.offDiagVert h2) :=
    (offDiagBoxSubgraph_adj H).mpr ⟨h1, h2, boxProd_adj_left.mpr hadj⟩
  exact hadj'.reachable

private lemma offDiagVert_step_right {H : SimpleGraph V} {a b₁ b₂ : V}
    (hadj : H.Adj b₁ b₂) (h1 : a ≠ b₁) (h2 : a ≠ b₂) :
    H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert h1) (H.offDiagVert h2) := by
  have hadj' : H.offDiagBoxSubgraph.coe.Adj (H.offDiagVert h1) (H.offDiagVert h2) :=
    (offDiagBoxSubgraph_adj H).mpr ⟨h1, h2, boxProd_adj_right.mpr hadj⟩
  exact hadj'.reachable

private lemma offDiagVert_reachable_target {H : SimpleGraph V} (hH : H.Connected)
    (t a b : V) (hab : a ≠ b) :
    (∃ hb : t ≠ b,
      H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hab) (H.offDiagVert hb)) ∨
    (∃ ha : a ≠ t,
      H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hab) (H.offDiagVert ha)) := by
  classical
  obtain ⟨p, hp⟩ := (hH a t).exists_isPath
  by_cases hb : b ∈ p.support
  · refine Or.inr ⟨fun h ↦ hab ?_, ?_⟩
    · subst h
      cases p with
      | nil => exact (List.mem_singleton.mp hb).symm
      | cons _ p' => exact absurd p'.end_mem_support (List.nodup_cons.mp hp.support_nodup).1
    · have ha_not : a ∉ (p.dropUntil b hb).support := by
        intro haq
        have hsplit : (p.takeUntil b hb).append (p.dropUntil b hb) = p := Walk.take_spec p hb
        have hne := Walk.IsPath.ne_of_mem_support_of_append (hsplit ▸ hp) hab
          (Walk.start_mem_support _) haq
        exact hne rfl
      exact offDiagVert_reachable_right (p.dropUntil b hb) ha_not
  · exact Or.inl ⟨fun h ↦ hb (h ▸ p.end_mem_support), offDiagVert_reachable_left p hb⟩

private lemma fin_ne_add_ofNat {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d < m + 3)
    (i : Fin (m + 3)) : i ≠ i + Fin.ofNat (m + 3) d := by
  intro h
  have h0 : (Fin.ofNat (m + 3) d).val = 0 := by
    have := congrArg Fin.val (eq_sub_of_add_eq' h.symm)
    simpa using this
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hdm] at h0
  omega

private lemma fin_ne_add_one {m : ℕ} (i : Fin (m + 3)) : i ≠ i + 1 :=
  fin_ne_add_ofNat (m := m) (d := 1) (by omega) (by omega) i

private lemma fin_ne_add_two {m : ℕ} (i : Fin (m + 3)) : i ≠ i + 2 :=
  fin_ne_add_ofNat (m := m) (d := 2) (by omega) (by omega) i

private lemma fin_add_one_add_one {m : ℕ} (a : Fin (m + 3)) : a + 1 + 1 = a + 2 := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_one' (m + 3),
    Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
  have h2 : (2 : Fin (m + 3)).val = 2 := by
    change 2 % (m + 3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2, Nat.mod_add_mod, add_assoc]

private lemma cycleGraph_offDiag_reach_succ {m : ℕ} (i : Fin (m + 3)) :
    ∀ d : ℕ, (hd1 : 1 ≤ d) → (hdm : d < m + 3) →
      (cycleGraph (m + 3)).offDiagBoxSubgraph.coe.Reachable
        ((cycleGraph (m + 3)).offDiagVert (fin_ne_add_ofNat hd1 hdm i))
        ((cycleGraph (m + 3)).offDiagVert (fin_ne_add_one i))
  | 0, hd1, _ => by omega
  | 1, _, _ => by simp
  | d + 2, _, hdm => by
    have hlt1 : d + 1 < m + 3 := by omega
    have hne1 : i ≠ i + Fin.ofNat (m + 3) (d + 1) := fin_ne_add_ofNat (by omega) hlt1 i
    have hne2 : i ≠ i + Fin.ofNat (m + 3) (d + 2) := fin_ne_add_ofNat (by omega) hdm i
    have hstep_adj : (cycleGraph (m + 3)).Adj (i + Fin.ofNat (m + 3) (d + 2))
        (i + Fin.ofNat (m + 3) (d + 1)) := by
      rw [cycleGraph_adj]
      refine Or.inl ?_
      have heq : Fin.ofNat (m + 3) (d + 2) = Fin.ofNat (m + 3) (d + 1) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hdm, Nat.mod_eq_of_lt hlt1,
          Fin.val_one' (m + 3), Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
      rw [heq, ← add_assoc]
      exact add_sub_cancel_left _ 1
    have hstep := offDiagVert_step_right hstep_adj hne2 hne1
    exact hstep.trans (cycleGraph_offDiag_reach_succ i (d + 1) (by omega) hlt1)

private lemma cycleGraph_offDiagBoxSubgraph_connected (m : ℕ) :
    (cycleGraph (m + 3)).offDiagBoxSubgraph.Connected := by
  have h01 : (0 : Fin (m + 3)) ≠ 1 := by
    simp
  have hsucc : ∀ k : ℕ, (hk : k < m + 3) →
      (cycleGraph (m + 3)).offDiagBoxSubgraph.coe.Reachable
        ((cycleGraph (m + 3)).offDiagVert h01)
        ((cycleGraph (m + 3)).offDiagVert (fin_ne_add_one (⟨k, hk⟩ : Fin (m + 3)))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hz : (⟨0, hk⟩ : Fin (m + 3)) = 0 := rfl
      simp [hz]
    | succ k' ih =>
      intro hk
      let a : Fin (m + 3) := ⟨k', by omega⟩
      have ha1 : a ≠ a + 1 := fin_ne_add_one a
      have ha2 : a ≠ a + 2 := fin_ne_add_two a
      have hadj1 : (cycleGraph (m + 3)).Adj (a + 1) (a + 2) := by
        rw [cycleGraph_adj]
        refine Or.inr ?_
        rw [sub_eq_iff_eq_add, add_comm 1]
        exact (fin_add_one_add_one a).symm
      have hadj2 : (cycleGraph (m + 3)).Adj a (a + 1) := by
        rw [cycleGraph_adj]
        refine Or.inr ?_
        simp
      have hs1 : a + 1 = ⟨k' + 1, hk⟩ := by
        apply Fin.ext
        simp [a, Fin.val_add, Nat.mod_eq_of_lt hk]
      have hs2 : a + 2 = ⟨k' + 1, hk⟩ + 1 := by
        rw [← hs1]
        exact (fin_add_one_add_one a).symm
      have hne_next : (⟨k' + 1, hk⟩ : Fin (m + 3)) ≠ ⟨k' + 1, hk⟩ + 1 :=
        fin_ne_add_one ⟨k' + 1, hk⟩
      have hne12 : a + 1 ≠ a + 2 := by rw [hs1, hs2]; exact hne_next
      have step1 := offDiagVert_step_right hadj1 ha1 ha2
      have step2 := offDiagVert_step_left hadj2 ha2 hne12
      have hstep2_eq : (cycleGraph (m + 3)).offDiagVert hne12 =
          (cycleGraph (m + 3)).offDiagVert hne_next :=
        Subtype.ext (by simp [offDiagVert_val, hs1, hs2])
      exact (ih (by omega)).trans (step1.trans (hstep2_eq ▸ step2))
  have : Nonempty (cycleGraph (m + 3)).offDiagBoxSubgraph.verts :=
    ⟨(cycleGraph (m + 3)).offDiagVert h01⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  have hreach_all : ∀ r : (cycleGraph (m + 3)).offDiagBoxSubgraph.verts,
      (cycleGraph (m + 3)).offDiagBoxSubgraph.coe.Reachable
        ((cycleGraph (m + 3)).offDiagVert h01) r := by
    rintro ⟨⟨i, j⟩, hij⟩
    have hij' : i ≠ j := (mem_offDiagBoxSubgraph_verts _).mp hij
    have hd_pos : 1 ≤ (j - i).val := by
      by_contra hlt
      have hz : (j - i).val = 0 := by omega
      exact hij' (eq_of_sub_eq_zero (Fin.ext hz)).symm
    have hd_lt : (j - i).val < m + 3 := (j - i).isLt
    have h_to_succ := cycleGraph_offDiag_reach_succ i (j - i).val hd_pos hd_lt
    have h_from_01 := hsucc i.val i.isLt
    have heq_p : (cycleGraph (m + 3)).offDiagVert (fin_ne_add_ofNat hd_pos hd_lt i) =
        ⟨(i, j), hij⟩ := Subtype.ext (by simp [offDiagVert_val])
    exact h_from_01.trans (heq_p ▸ h_to_succ.symm)
  exact (hreach_all p).symm.trans (hreach_all q)

private lemma cycle_hom_of_isCycle {H : SimpleGraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) :
    ∃ (m : ℕ), c.length = m + 3 ∧ ∃ (φ : cycleGraph (m + 3) →g H),
      Function.Injective φ ∧
      ∀ i : Fin (m + 3), φ i = c.getVert i.val := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  obtain ⟨m, hm⟩ : ∃ m, c.length = m + 3 := ⟨c.length - 3, by omega⟩
  have hget : ∀ i : Fin (m + 3), H.Adj (c.getVert i.val) (c.getVert (i + 1).val) := fun i ↦ by
    have hlt : i.val < c.length := by omega
    have hadj := c.adj_getVert_succ hlt
    by_cases hlast : i.val + 1 = c.length
    · have h0 : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one' (m + 3), Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
        have : i.val + 1 = m + 3 := by omega
        simp [this]
      rw [h0, Walk.getVert_zero]
      rwa [hlast, Walk.getVert_length] at hadj
    · have hnext : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one' (m + 3), Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
        exact Nat.mod_eq_of_lt (by omega)
      rwa [hnext]
  let φ : cycleGraph (m + 3) →g H :=
    { toFun := fun i ↦ c.getVert i.val
      map_rel' := by
        intro i j hij
        rw [cycleGraph_adj] at hij
        rcases hij with hsub | hsub
        · have hj : j + 1 = i := by rw [← hsub]; abel
          rw [← hj]
          exact (hget j).symm
        · have hi : i + 1 = j := by rw [← hsub]; abel
          rw [← hi]
          exact hget i }
  have hinj : Function.Injective φ := fun i j hij ↦ by
    apply Fin.ext
    have hi : i.val ≤ c.length - 1 := by have := i.isLt; omega
    have hj : j.val ≤ c.length - 1 := by have := j.isLt; omega
    exact hc.getVert_injOn' hi hj hij
  exact ⟨m, hm, φ, hinj, fun _ ↦ rfl⟩

/-- If `H` is connected and not a tree, then `H.offDiagBoxSubgraph` is connected (`thm:cSpanZero`,
`dmtcs-final.tex:694`). -/
theorem offDiagBoxSubgraph_connected_of_not_isTree {H : SimpleGraph V}
    (hH : H.Connected) (hnt : ¬ H.IsTree) : H.offDiagBoxSubgraph.Connected := by
  have hna : ¬ H.IsAcyclic := fun ha ↦ hnt ⟨hH, ha⟩
  obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hna
  obtain ⟨m, _hm, φ, hinj, hφ⟩ := cycle_hom_of_isCycle hc
  let φ₂ : (cycleGraph (m + 3)).offDiagBoxSubgraph.coe →g H.offDiagBoxSubgraph.coe :=
    { toFun := fun p ↦ ⟨(φ p.1.1, φ p.1.2), hinj.ne p.2⟩
      map_rel' := by
        intro p q hpq
        rcases (offDiagBoxSubgraph_adj (cycleGraph (m + 3))).mp hpq with ⟨h1, h2, hadj⟩
        refine (offDiagBoxSubgraph_adj H).mpr ⟨hinj.ne h1, hinj.ne h2, ?_⟩
        rcases boxProd_adj.mp hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact boxProd_adj.mpr (Or.inl ⟨φ.map_adj ha, congrArg φ hb⟩)
        · exact boxProd_adj.mpr (Or.inr ⟨φ.map_adj ha, congrArg φ hb⟩) }
  have hcyc_conn := cycleGraph_offDiagBoxSubgraph_connected m
  have h01_fin : (0 : Fin (m + 3)) ≠ 1 := by
    simp
  have h01 : φ 0 ≠ φ 1 := hinj.ne h01_fin
  have hφ0 : φ 0 = v₀ := by rw [hφ 0]; simp
  have hv0_1 : v₀ ≠ φ 1 := hφ0 ▸ h01
  have hv0_1_eq : H.offDiagVert hv0_1 = φ₂ ((cycleGraph (m + 3)).offDiagVert h01_fin) :=
    Subtype.ext (by simp [offDiagVert_val, φ₂, hφ0])
  have hcyc_reach : ∀ i j : Fin (m + 3), (hij : φ i ≠ φ j) →
      H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hij) (H.offDiagVert hv0_1) := by
    intro i j hij
    have hij' : i ≠ j := fun h ↦ hij (congrArg φ h)
    rw [hv0_1_eq]
    exact (hcyc_conn.coe ((cycleGraph (m + 3)).offDiagVert hij')
      ((cycleGraph (m + 3)).offDiagVert h01_fin)).map φ₂
  have hv0_reach : ∀ b : V, (hb : v₀ ≠ b) →
      H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hb) (H.offDiagVert hv0_1) := by
    intro b hb
    by_cases hbc : b ∈ Set.range φ
    · obtain ⟨j, rfl⟩ := hbc
      have h0j : φ 0 ≠ φ j := hφ0.symm ▸ hb
      have heq : H.offDiagVert hb = H.offDiagVert h0j :=
        Subtype.ext (by simp [offDiagVert_val, hφ0])
      rw [heq]
      exact hcyc_reach 0 j h0j
    · obtain ⟨p⟩ := hH b v₀
      have hv0_mem : v₀ ∈ Set.range φ := ⟨0, hφ0⟩
      obtain ⟨x, y, hx, hy, hxy, w, hw⟩ := exists_boundary_walk (Set.range φ) p hbc hv0_mem
      have hv0_not : v₀ ∉ w.support := fun hmem ↦ hx (by
        have := hw v₀ hmem; exact absurd hv0_mem this)
      have hxne : v₀ ≠ x := fun h ↦ hx (h ▸ hv0_mem)
      have hstep1 : H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hb)
          (H.offDiagVert hxne) := offDiagVert_reachable_right w hv0_not
      obtain ⟨j, rfl⟩ := hy
      by_cases hj0 : j = 0
      · subst hj0
        have hxy' : H.Adj x v₀ := hφ0 ▸ hxy
        have h1ne : φ 1 ≠ x := fun h ↦ hx ⟨1, h⟩
        have hstep2 : H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hxne)
            (H.offDiagVert h1ne) :=
          offDiagVert_step_left (hφ0 ▸ φ.map_adj (show (cycleGraph (m + 3)).Adj 0 1 by
            rw [cycleGraph_adj]; right; simp)) hxne h1ne
        have hstep3 : H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert h1ne)
            (H.offDiagVert hv0_1.symm) :=
          offDiagVert_step_right hxy' h1ne hv0_1.symm
        exact hstep1.trans (hstep2.trans (hstep3.trans (by
          have : H.offDiagVert hv0_1.symm = H.offDiagVert (hinj.ne h01_fin.symm) :=
            Subtype.ext (by simp [offDiagVert_val, hφ0])
          rw [this]
          exact hcyc_reach 1 0 (hinj.ne h01_fin.symm))))
      · have hv0j : v₀ ≠ φ j := fun h ↦ hj0 (hinj (hφ0.trans h).symm)
        have hstep2 : H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hxne)
            (H.offDiagVert hv0j) := offDiagVert_step_right hxy hxne hv0j
        have h0j : φ 0 ≠ φ j := hφ0.symm ▸ hv0j
        have heq : H.offDiagVert hv0j = H.offDiagVert h0j :=
          Subtype.ext (by simp [offDiagVert_val, hφ0])
        exact hstep1.trans (hstep2.trans (heq ▸ hcyc_reach 0 j h0j))
  have : Nonempty H.offDiagBoxSubgraph.verts := ⟨H.offDiagVert hv0_1⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  have hall : ∀ r : H.offDiagBoxSubgraph.verts,
      H.offDiagBoxSubgraph.coe.Reachable r (H.offDiagVert hv0_1) := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a ≠ b := (mem_offDiagBoxSubgraph_verts _).mp hab
    have h_eq_r : H.offDiagVert hab' = ⟨(a, b), hab⟩ := Subtype.ext (offDiagVert_val H hab')
    rw [← h_eq_r]
    rcases offDiagVert_reachable_target hH v₀ a b hab' with ⟨hb, hr⟩ | ⟨ha, hr⟩
    · exact hr.trans (hv0_reach b hb)
    · have hswap := offDiagVert_reachable_swap ha.symm hv0_1 (hv0_reach a ha.symm)
      have hmid : H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hv0_1.symm)
          (H.offDiagVert hv0_1) := by
        have h_10 : H.offDiagVert hv0_1.symm = H.offDiagVert (hinj.ne h01_fin.symm) :=
          Subtype.ext (by simp [offDiagVert_val, hφ0])
        rw [h_10]
        exact hcyc_reach 1 0 (hinj.ne h01_fin.symm)
      exact hr.trans (hswap.trans hmid)
  exact (hall p).trans (hall q).symm

/-- If `H` is connected and not a tree, then `H.offDiagBoxSubgraph` edge-spans both factors
(`thm:cSpanZero`). -/
theorem offDiagBoxSubgraph_edgeSpansBothFactors_of_not_isTree {H : SimpleGraph V}
    (hH : H.Connected) (hnt : ¬ H.IsTree) :
    Subgraph.EdgeSpansBothFactors H.offDiagBoxSubgraph H := by
  have hna : ¬ H.IsAcyclic := fun ha ↦ hnt ⟨hH, ha⟩
  obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hna
  obtain ⟨m, _, φ, hinj, _⟩ := cycle_hom_of_isCycle hc
  have h01 : φ 0 ≠ φ 1 := hinj.ne (fin_ne_add_one (0 : Fin (m + 3)))
  have h02 : φ 0 ≠ φ 2 := hinj.ne (fin_ne_add_two (0 : Fin (m + 3)))
  have h12 : φ 1 ≠ φ 2 := hinj.ne (by
    have h : (1 : Fin (m + 3)) + 1 = 2 := by simpa using fin_add_one_add_one (0 : Fin (m + 3))
    exact h ▸ fin_ne_add_one (1 : Fin (m + 3)))
  refine Subgraph.edgeSpansBothFactors_iff.mpr
    ⟨Subgraph.spansBothFactors_iff.mpr fun v ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hv : v = φ 0
    · exact ⟨⟨φ 1, by simp [hv, h01]⟩, ⟨φ 1, by simp [hv, h01.symm]⟩⟩
    · exact ⟨⟨φ 0, by simp [hv]⟩, ⟨φ 0, by simp [Ne.symm hv]⟩⟩
  · obtain ⟨z, _, hza, hzb⟩ := exists_ne_of_two_distinct h01 h02 h12 a b
    exact ⟨(a, z), (b, z), (offDiagBoxSubgraph_adj H).mpr
      ⟨hza.symm, hzb.symm, boxProd_adj_left.mpr hab⟩, rfl, rfl⟩
  · obtain ⟨z, _, hza, hzb⟩ := exists_ne_of_two_distinct h01 h02 h12 a b
    exact ⟨(z, a), (z, b), (offDiagBoxSubgraph_adj H).mpr
      ⟨hza, hzb, boxProd_adj_right.mpr hab⟩, rfl, rfl⟩

/-- If `H` is connected and has a vertex `u₀` of degree at least `3`, then `H.offDiagBoxSubgraph`
is connected (`thm:cSpanZero`, `dmtcs-final.tex:696`). -/
theorem offDiagBoxSubgraph_connected_of_three_le_degree {H : SimpleGraph V} [H.LocallyFinite]
    (hH : H.Connected) {u₀ : V} (hdeg : 3 ≤ H.degree u₀) : H.offDiagBoxSubgraph.Connected := by
  rw [← card_neighborFinset_eq_degree] at hdeg
  obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := finset_card_three_le_exists hdeg
  rw [mem_neighborFinset] at hu₁ hu₂ hu₃
  have h01 : u₀ ≠ u₁ := H.ne_of_adj hu₁
  have h02 : u₀ ≠ u₂ := H.ne_of_adj hu₂
  have h03 : u₀ ≠ u₃ := H.ne_of_adj hu₃
  have hswap : H.offDiagBoxSubgraph.coe.Reachable
      (H.offDiagVert h01.symm) (H.offDiagVert h01) := by
    have s1 := offDiagVert_step_right hu₂ h01.symm h12
    have s2 := offDiagVert_step_left hu₁.symm h12 h02
    have s3 := offDiagVert_step_left hu₃ h02 h23.symm
    have s4 := offDiagVert_step_right hu₂.symm h23.symm h03.symm
    have s5 := offDiagVert_step_right hu₁ h03.symm h13.symm
    have s6 := offDiagVert_step_left hu₃.symm h13.symm h01
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have hfrom_snd : ∀ b : V, (hb : u₀ ≠ b) →
      H.offDiagBoxSubgraph.coe.Reachable (H.offDiagVert hb) (H.offDiagVert h01) := by
    intro b hb
    obtain ⟨p, hp⟩ := (hH b u₀).exists_isPath
    cases hpr : p.reverse with
    | nil =>
      exfalso
      cases p with
      | nil => exact hb rfl
      | cons _ _ => simp at hpr
    | @cons _ w _ hadj r' =>
      have hp_rev : (Walk.cons hadj r').IsPath := hpr ▸ hp.reverse
      have hu0_not : u₀ ∉ r'.support := ((Walk.cons_isPath_iff hadj r').mp hp_rev).2
      have hne_w : u₀ ≠ w := hadj.ne
      have hw_reach : H.offDiagBoxSubgraph.coe.Reachable
          (H.offDiagVert hb) (H.offDiagVert hne_w) :=
        offDiagVert_reachable_right r'.reverse (by simpa [Walk.support_reverse] using hu0_not)
      have hw_to_01 : H.offDiagBoxSubgraph.coe.Reachable
          (H.offDiagVert hne_w) (H.offDiagVert h01) := by
        by_cases hw1 : w = u₁
        · subst hw1; exact Reachable.refl _
        · by_cases hw2 : w = u₂
          · subst hw2
            have s1 := offDiagVert_step_left hu₃ hne_w h23.symm
            have s2 := offDiagVert_step_right hadj.symm h23.symm h03.symm
            have s3 := offDiagVert_step_right hu₁ h03.symm h13.symm
            have s4 := offDiagVert_step_left hu₃.symm h13.symm h01
            exact s1.trans (s2.trans (s3.trans s4))
          · have h2w : u₂ ≠ w := fun h ↦ hw2 h.symm
            have s1 := offDiagVert_step_left hu₂ hne_w h2w
            have s2 := offDiagVert_step_right hadj.symm h2w h02.symm
            have s3 := offDiagVert_step_right hu₁ h02.symm h12.symm
            have s4 := offDiagVert_step_left hu₂.symm h12.symm h01
            exact s1.trans (s2.trans (s3.trans s4))
      exact hw_reach.trans hw_to_01
  have : Nonempty H.offDiagBoxSubgraph.verts := ⟨H.offDiagVert h01⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  have hall : ∀ r : H.offDiagBoxSubgraph.verts,
      H.offDiagBoxSubgraph.coe.Reachable r (H.offDiagVert h01) := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a ≠ b := (mem_offDiagBoxSubgraph_verts _).mp hab
    have h_eq_r : H.offDiagVert hab' = ⟨(a, b), hab⟩ := Subtype.ext (offDiagVert_val H hab')
    rw [← h_eq_r]
    rcases offDiagVert_reachable_target hH u₀ a b hab' with ⟨hb, hr⟩ | ⟨ha, hr⟩
    · exact hr.trans (hfrom_snd b hb)
    · exact hr.trans ((offDiagVert_reachable_swap ha.symm h01 (hfrom_snd a ha.symm)).trans hswap)
  exact (hall p).trans (hall q).symm

/-- If `H` has a vertex `u₀` of degree at least `3`, then `H.offDiagBoxSubgraph` edge-spans both
factors (`thm:cSpanZero`). -/
theorem offDiagBoxSubgraph_edgeSpansBothFactors_of_three_le_degree {H : SimpleGraph V}
    [H.LocallyFinite] {u₀ : V} (hdeg : 3 ≤ H.degree u₀) :
    Subgraph.EdgeSpansBothFactors H.offDiagBoxSubgraph H := by
  rw [← card_neighborFinset_eq_degree] at hdeg
  obtain ⟨u₁, u₂, _, hu₁, hu₂, _, h12, _, _⟩ := finset_card_three_le_exists hdeg
  rw [mem_neighborFinset] at hu₁ hu₂
  have h01 : u₀ ≠ u₁ := H.ne_of_adj hu₁
  have h02 : u₀ ≠ u₂ := H.ne_of_adj hu₂
  refine Subgraph.edgeSpansBothFactors_iff.mpr
    ⟨Subgraph.spansBothFactors_iff.mpr fun v ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hv : v = u₀
    · exact ⟨⟨u₁, by simp [hv, h01]⟩, ⟨u₁, by simp [hv, h01.symm]⟩⟩
    · exact ⟨⟨u₀, by simp [hv]⟩, ⟨u₀, by simp [Ne.symm hv]⟩⟩
  · obtain ⟨z, _, hza, hzb⟩ := exists_ne_of_two_distinct h01 h02 h12 a b
    exact ⟨(a, z), (b, z), (offDiagBoxSubgraph_adj H).mpr
      ⟨hza.symm, hzb.symm, boxProd_adj_left.mpr hab⟩, rfl, rfl⟩
  · obtain ⟨z, _, hza, hzb⟩ := exists_ne_of_two_distinct h01 h02 h12 a b
    exact ⟨(z, a), (z, b), (offDiagBoxSubgraph_adj H).mpr
      ⟨hza, hzb, boxProd_adj_right.mpr hab⟩, rfl, rfl⟩

/-- If `H` is finite, connected, and either not a tree or contains a vertex of degree at least
`3`, then `1 ≤ cartesianEdgeSpan H`. -/
theorem one_le_cartesianEdgeSpan_of_not_isTree_or_three_le_degree [Finite V]
    {H : SimpleGraph V} [H.LocallyFinite] (hH : H.Connected)
    (h : ¬ H.IsTree ∨ ∃ u₀ : V, 3 ≤ H.degree u₀) : 1 ≤ cartesianEdgeSpan H := by
  have hsub : H.offDiagBoxSubgraph.Connected ∧
      Subgraph.EdgeSpansBothFactors H.offDiagBoxSubgraph H := by
    rcases h with hnt | ⟨u₀, hdeg⟩
    · exact ⟨offDiagBoxSubgraph_connected_of_not_isTree hH hnt,
        offDiagBoxSubgraph_edgeSpansBothFactors_of_not_isTree hH hnt⟩
    · exact ⟨offDiagBoxSubgraph_connected_of_three_le_degree hH hdeg,
        offDiagBoxSubgraph_edgeSpansBothFactors_of_three_le_degree hdeg⟩
  have hmin : 1 ≤ H.offDiagBoxSubgraph.projDistMin H := by
    rw [Subgraph.le_projDistMin_iff hsub.1.nonempty]
    intro p hp
    exact (hH p.1 p.2).pos_dist_of_ne ((mem_offDiagBoxSubgraph_verts _).mp hp)
  exact (le_cartesianEdgeSpan_iff_exists_subgraph hH 1).mpr
    ⟨H.offDiagBoxSubgraph, hsub.1, hsub.2, hmin⟩

/-- **Theorem 4.5 (`thm:cSpanZero`)**: for a finite connected graph `H`, `cartesianEdgeSpan H = 0`,
`H.cartesianVertexSpan = 0`, and `H` being isomorphic to `pathGraph n` for some `1 ≤ n` are
equivalent. -/
theorem cartesian_span_eq_zero_tfae [Finite V] {H : SimpleGraph V} (hH : H.Connected) :
    List.TFAE [cartesianEdgeSpan H = 0, H.cartesianVertexSpan = 0,
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃g pathGraph n)] := by
  classical
  have : Fintype V := Fintype.ofFinite V
  tfae_have 3 → 2 := by
    rintro ⟨n, _, ⟨e⟩⟩
    rw [Iso.cartesianVertexSpan_eq e, cartesianVertexSpan_pathGraph]
  tfae_have 2 → 1 := by
    intro h0
    have hle := cartesianEdgeSpan_le_cartesianVertexSpan hH
    omega
  tfae_have 1 → 3 := by
    intro h0
    by_contra hnp
    have hcond : ¬ H.IsTree ∨ ∃ u₀ : V, 3 ≤ H.degree u₀ := by
      by_cases hT : H.IsTree
      · right
        by_contra hdeg
        push Not at hdeg
        have hle2 : ∀ u₀ : V, H.degree u₀ ≤ 2 := fun u₀ ↦ Nat.lt_succ_iff.mp (hdeg u₀)
        have hpos : 1 ≤ Fintype.card V :=
          let ⟨v⟩ := hH.nonempty; Fintype.card_pos_iff.mpr ⟨v⟩
        exact hnp ⟨Fintype.card V, hpos, hT.nonempty_iso_pathGraph_of_degree_le_two hle2⟩
      · exact Or.inl hT
    have h1 := one_le_cartesianEdgeSpan_of_not_isTree_or_three_le_degree hH hcond
    omega
  tfae_finish

/-- Every finite connected non-path graph of radius `1` has Cartesian edge span `1`. -/
theorem cartesianEdgeSpan_eq_one_of_not_pathGraph_of_radius_eq_one [Finite V]
    {H : SimpleGraph V} (hH : H.Connected)
    (hnp : ¬ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃g pathGraph n)) (hr : H.radius = 1) :
    cartesianEdgeSpan H = 1 := by
  have hne0 : cartesianEdgeSpan H ≠ 0 := by
    intro h0
    exact hnp (((cartesian_span_eq_zero_tfae hH).out 1 3).mp h0)
  have h2 : cartesianEdgeSpan H ≤ 1 := by
    calc cartesianEdgeSpan H ≤ H.radius.toNat := cartesianEdgeSpan_le_toNat_radius hH
      _ = 1 := by rw [hr, ENat.toNat_one]
  omega

/-- Every finite connected non-path graph of radius `1` has Cartesian vertex span `1`. -/
theorem cartesianVertexSpan_eq_one_of_not_pathGraph_of_radius_eq_one [Finite V]
    {H : SimpleGraph V} (hH : H.Connected)
    (hnp : ¬ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃g pathGraph n)) (hr : H.radius = 1) :
    H.cartesianVertexSpan = 1 := by
  have h1 : 1 ≤ H.cartesianVertexSpan :=
    (cartesianEdgeSpan_eq_one_of_not_pathGraph_of_radius_eq_one hH hnp hr).symm ▸
      cartesianEdgeSpan_le_cartesianVertexSpan hH
  have h2 : H.cartesianVertexSpan ≤ 1 := by
    calc H.cartesianVertexSpan ≤ H.radius.toNat := hH.cartesianVertexSpan_le_toNat_radius
      _ = 1 := by rw [hr, ENat.toNat_one]
  omega

/-- **Theorem 4.6 (`equal:c`)**: for a finite connected graph `H`, if `H` is a path graph or
`H.radius = 1`, then `cartesianEdgeSpan H = H.cartesianVertexSpan`. -/
theorem cartesianEdgeSpan_eq_cartesianVertexSpan_of_pathGraph_or_radius_eq_one
    [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (h : (∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃g pathGraph n)) ∨ H.radius = 1) :
    cartesianEdgeSpan H = H.cartesianVertexSpan := by
  rcases h with hp | hr
  · have h1 : cartesianEdgeSpan H = 0 := ((cartesian_span_eq_zero_tfae hH).out 3 1).mp hp
    have h2 : H.cartesianVertexSpan = 0 := ((cartesian_span_eq_zero_tfae hH).out 3 2).mp hp
    rw [h1, h2]
  · by_cases hp : ∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃g pathGraph n)
    · have h1 : cartesianEdgeSpan H = 0 := ((cartesian_span_eq_zero_tfae hH).out 3 1).mp hp
      have h2 : H.cartesianVertexSpan = 0 := ((cartesian_span_eq_zero_tfae hH).out 3 2).mp hp
      rw [h1, h2]
    · rw [cartesianEdgeSpan_eq_one_of_not_pathGraph_of_radius_eq_one hH hp hr,
        cartesianVertexSpan_eq_one_of_not_pathGraph_of_radius_eq_one hH hp hr]

end CartesianZero

/-! ### 4. Path-Graph Edge Span Corollaries (`dmtcs-final.tex:641`) -/

section PathCorollaries

/-- For every `n : ℕ`, the strong edge span and strong vertex span of `pathGraph n` agree
(`dmtcs-final.tex:641`). -/
theorem strongEdgeSpan_eq_strongVertexSpan_pathGraph (n : ℕ) :
    strongEdgeSpan (pathGraph n) = (pathGraph n).strongVertexSpan := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [strongEdgeSpan_eq_zero_of_subsingleton, strongVertexSpan_eq_zero_of_subsingleton]
  · exact strongEdgeSpan_eq_strongVertexSpan_of_isTree (isTree_pathGraph.mpr hn.ne')

/-- For every `n ≥ 2`, the strong edge span of `pathGraph n` equals `1` (`dmtcs-final.tex:641`). -/
theorem strongEdgeSpan_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    strongEdgeSpan (pathGraph n) = 1 := by
  rw [strongEdgeSpan_eq_strongVertexSpan_pathGraph, strongVertexSpan_pathGraph hn]

/-- For every `n : ℕ`, the direct edge span and direct vertex span of `pathGraph n` agree. -/
theorem directEdgeSpan_eq_directVertexSpan_pathGraph (n : ℕ) :
    directEdgeSpan (pathGraph n) = (pathGraph n).directVertexSpan := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [directEdgeSpan_eq_zero_of_subsingleton, directVertexSpan_eq_zero_of_subsingleton]
  · exact directEdgeSpan_eq_directVertexSpan_of_isTree (isTree_pathGraph.mpr hn.ne')

/-- For every `n ≥ 2`, the direct edge span of `pathGraph n` equals `1`. -/
theorem directEdgeSpan_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    directEdgeSpan (pathGraph n) = 1 := by
  rw [directEdgeSpan_eq_directVertexSpan_pathGraph, directVertexSpan_pathGraph hn]

/-- For every `n : ℕ`, the Cartesian edge span of `pathGraph n` equals `0`. -/
theorem cartesianEdgeSpan_pathGraph (n : ℕ) :
    cartesianEdgeSpan (pathGraph n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact cartesianEdgeSpan_eq_zero_of_subsingleton _
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn.ne'
    have hle := cartesianEdgeSpan_le_cartesianVertexSpan hconn
    rw [cartesianVertexSpan_pathGraph] at hle
    omega

/-- For every `n ≥ 4`, `(pathGraph n).radius > 1` (`dmtcs-final.tex:641`), witnessing connected
graphs with radius greater than `1` whose edge and vertex spans coincide. -/
theorem one_lt_radius_pathGraph {n : ℕ} (hn : 4 ≤ n) : 1 < (pathGraph n).radius := by
  rw [radius_pathGraph (by omega)]
  exact_mod_cast (by omega : 1 < n / 2)

/-- Witness for `dmtcs-final.tex:641`: for every `n ≥ 4`, `pathGraph n` has radius greater than
`1` while its strong, direct, and Cartesian edge and vertex spans all agree. -/
theorem pathGraph_radius_gt_one_span_eq_witness {n : ℕ} (hn : 4 ≤ n) :
    1 < (pathGraph n).radius ∧
      strongEdgeSpan (pathGraph n) = (pathGraph n).strongVertexSpan ∧
      directEdgeSpan (pathGraph n) = (pathGraph n).directVertexSpan ∧
      cartesianEdgeSpan (pathGraph n) = (pathGraph n).cartesianVertexSpan :=
  ⟨one_lt_radius_pathGraph hn,
    strongEdgeSpan_eq_strongVertexSpan_pathGraph n,
    directEdgeSpan_eq_directVertexSpan_pathGraph n,
    by rw [cartesianEdgeSpan_pathGraph, cartesianVertexSpan_pathGraph]⟩

end PathCorollaries

end Papers.arxiv_2111_08980
