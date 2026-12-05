module

/- Source paper attribution (adapted work):
Authors: Nolan Faught, Mark Kempton, Adam Knudson.
Title: A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges.
Source: arXiv:2108.01061v1 (dated 2021-08-02), https://arxiv.org/abs/2108.01061v1.
Copyright (c) 2021 Nolan Faught, Mark Kempton, Adam Knudson.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty
  (CC BY 4.0 Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated adapted work modified from the
  original preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2108_01061.BraessEdges

import Papers.arxiv_2108_01061.OneSeparation

/-!
# Graphs with Pendant Vertices, Braess Sets, and Pendant Triplets

Formalization of Subsection 4.1 (graphs with `k` pendant vertices attached and Braess sets therein)
and Subsubsection 4.1.1 (pendant triplets and their Kemeny-constant comparisons) from Faught,
Kempton, and Knudson, *A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges*
(`arXiv:2108.01061v1`, dated 2021-08-02).

## Main declarations

- **Kemeny constant with `k` pendants & mesh–star transform**:
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum_starGraph`,
  `Papers.arxiv_2108_01061.mesh_star_effectiveResistance_eq`.
- **Braess sets on `k` pendant vertices**:
  `Papers.arxiv_2108_01061.isBraessSet_oneSum_starGraph`.
- **Pendant triplets (`\bar G`, `\tilde G`, `\hat G`, `G^*`) & Kemeny formulas**:
  `Papers.arxiv_2108_01061.pendantTripletBase`, `Papers.arxiv_2108_01061.pendantTripletBase_def`,
  `Papers.arxiv_2108_01061.pendantTripletOne`, `Papers.arxiv_2108_01061.pendantTripletOne_def`,
  `Papers.arxiv_2108_01061.pendantTripletTwo`, `Papers.arxiv_2108_01061.pendantTripletTwo_def`,
  `Papers.arxiv_2108_01061.pendantTripletComplete`,
  `Papers.arxiv_2108_01061.pendantTripletComplete_def`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletTwo`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletComplete`.
- **Comparison theorems and sharpness witnesses**:
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne_lt_two`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletTwo_lt_complete`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne_lt_complete`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase_lt_two`,
  `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase_le_complete`,
  `Papers.arxiv_2108_01061.starGraph_four_pendantTriplet_counterexample`,
  `Papers.arxiv_2108_01061.pathGraph_two_pendantTriplet_counterexample`,
  `Papers.arxiv_2108_01061.pathGraph_two_pendantTriplet_chain_witness`.

## Source correspondence

* `main.tex` (lines 985–1463):
  - §4.1 (`985–1107`):
    - `thm:kemenykpendants` (`990–1001`) —
      `Papers.arxiv_2108_01061.kemenyConstant_oneSum_starGraph`.
    - `prop:meshstar` (`1006–1008`) —
      `Papers.arxiv_2108_01061.mesh_star_effectiveResistance_eq` (with ambient network equivalence
      in `ElectricalNetwork.effectiveResistance_attachStar_eq_attachMesh`).
    - `thm:starbraess` (`1010–1107`) —
      `Papers.arxiv_2108_01061.isBraessSet_oneSum_starGraph`.
  - §4.1.1 (`1112–1463`):
    - `lem:kemG` (`1119–1164`) — `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase`.
    - `lem:trip1edge` (`1168–1213`) — `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne`.
    - `lem:trip2edge` (`1217–1261`) — `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletTwo`.
    - `lem:tripK4` (`1264–1299`) —
      `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletComplete`.
    - Comparison theorems & `S₄`/`P₂` sharpness witnesses (`1302–1462`) —
      `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne_lt_two`,
      `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletTwo_lt_complete`,
      `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletOne_lt_complete`,
      `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase_lt_two`,
      `Papers.arxiv_2108_01061.kemenyConstant_pendantTripletBase_le_complete`,
      `Papers.arxiv_2108_01061.starGraph_four_pendantTriplet_counterexample`,
      `Papers.arxiv_2108_01061.pathGraph_two_pendantTriplet_counterexample`,
      `Papers.arxiv_2108_01061.pathGraph_two_pendantTriplet_chain_witness`.
-/

set_option linter.style.longFile 1700

@[expose] public section

namespace Papers.arxiv_2108_01061

open SimpleGraph ElectricalNetwork

/-! ### 1. Kemeny Constant with `k` Pendants and Mesh–Star Transform -/

section PendantStarPrelims

private lemma card_edgeFinset_eq_ncard_pendant {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeFinset.card = G.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard]

private lemma card_edgeFinset_starGraph_option {α : Type*} [Fintype α] [DecidableEq α] :
    (starGraph (none : Option α)).edgeFinset.card = Fintype.card α := by
  have htree := (isTree_starGraph (none : Option α)).card_edgeFinset
  rw [Fintype.card_option] at htree; omega

/-- Kemeny's constant of the 1-sum `G₁ ⊕ᵥ S_{k+1}` attaching `k` pendant vertices at `v₁` inside
a connected finite simple graph `G₁`, whenever `0 < |E(G₁)| + k`. -/
theorem kemenyConstant_oneSum_starGraph {V₁ : Type*} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (k : ℕ) [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (hm : 0 < G₁.edgeFinset.card + k) :
    (G₁.oneSum (starGraph (none : Option (Fin k))) v₁ none).kemenyConstant =
      ((G₁.edgeFinset.card : ℝ) * G₁.kemenyConstant + (k : ℝ) * G₁.moment v₁ +
        (k : ℝ) * ((G₁.edgeFinset.card : ℝ) + (k : ℝ) - 1 / 2)) /
        ((G₁.edgeFinset.card : ℝ) + (k : ℝ)) := by
  classical
  let S := starGraph (none : Option (Fin k))
  have hS_edges : S.edgeFinset.card = k := by
    rw [card_edgeFinset_starGraph_option, Fintype.card_fin]
  rw [kemenyConstant_oneSum G₁ S v₁ none hG₁ (connected_starGraph none) (by rwa [hS_edges]),
    hS_edges, moment_starGraph_option_none]
  rcases k with _ | k
  · rw [kemenyConstant_of_subsingleton S]; simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
  · rw [show S.kemenyConstant = ((k + 1 : ℕ) : ℝ) - 1 / 2 by
      rw [kemenyConstant_starGraph none (by rw [Fintype.card_option, Fintype.card_fin]; omega),
        Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]; ring]
    have hden_ne : (G₁.edgeFinset.card : ℝ) + ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hden_ne]; ring

/-- Unit effective resistance between any two vertices of `Kₙ` (`1 ≤ n`) equals the effective
resistance between the corresponding leaves in the star network `S_{n+1}` whose spoke conductances
all equal `n` (edge resistance `1 / n`). -/
theorem mesh_star_effectiveResistance_eq {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (starConductanceNetwork n).effectiveResistance (some i) (some j) =
      (⊤ : SimpleGraph (Fin n)).effectiveResistance 1 i j := by
  rw [effectiveResistance_starConductanceNetwork_some hn i j,
    meshNetwork_eq_resistorNetwork n, ← SimpleGraph.effectiveResistance_def]

end PendantStarPrelims

/-! ### 2. Single-Leaf Resistance Bound and Braess Sets on `k` Pendants -/

section PendantBraessTheorem

private lemma sum_fin_ne_zero_mul {k : ℕ} [NeZero k] (p : Fin k → Prop) [DecidablePred p]
    (x y : ℝ) :
    (∑ a : Fin k, if a = 0 then x else if p a then y else 0) =
      x + (∑ a : Fin k, if a = 0 then (0 : ℝ) else if p a then 1 else 0) * y := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k)), Finset.sum_mul,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
  simp only [↓reduceIte, zero_mul, zero_add]
  congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]; split_ifs <;> ring

private lemma effectiveResistance_starGraph_sup_ge {k : ℕ}
    (L : Finset (Sym2 (Option (Fin k)))) (i : Fin k) :
    let G₂' := starGraph (none : Option (Fin k)) ⊔ fromEdgeSet (L : Set (Sym2 (Option (Fin k))))
    let d := (G₂'.neighborSet (some i)).ncard
    ((k : ℝ) + (d : ℝ)) / ((d : ℝ) * ((k : ℝ) + 1)) ≤
      G₂'.effectiveResistance 1 (some i) none := by
  classical
  intro G₂' d
  have hk : 1 ≤ k := by have := i.isLt; omega
  let _ : NeZero k := ⟨by omega⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap (0 : Fin k) i
  let e₀ : Option (Fin k) ≃ Fin k ⊕ Unit :=
    { toFun := fun | none => .inl 0 | some j => if j = i then .inr () else .inl (σ j)
      invFun := fun | .inl a => if a = 0 then none else some (σ a) | .inr () => some i
      left_inv := fun
        | none => by simp
        | some j => by
          by_cases hj : j = i
          · subst hj; simp
          · have hσ : σ j ≠ 0 := fun h ↦
              hj (σ.injective (h.trans (Equiv.swap_apply_right (0 : Fin k) i).symm))
            simp [hj, hσ, σ]
      right_inv := fun
        | .inl a => by
          by_cases ha : a = 0
          · subst ha; simp
          · have hσ : σ a ≠ i := fun h ↦
              ha (σ.injective (h.trans (Equiv.swap_apply_left (0 : Fin k) i).symm))
            simp [ha, hσ, σ]
        | .inr () => by simp }
  have he₀_symm_inl0 : e₀.symm (.inl 0) = none := by simp [e₀]
  have he₀_symm_inr : e₀.symm (.inr ()) = some i := rfl
  let active : Fin k → Prop := fun a ↦ G₂'.Adj (some i) (e₀.symm (.inl a))
  have hadj_none : G₂'.Adj (some i) none := by
    rw [sup_adj]; exact Or.inl (starGraph_center_adj' (r := none) (Option.some_ne_none i).symm)
  have hactive0 : active 0 := by change G₂'.Adj (some i) (e₀.symm (.inl 0)); rwa [he₀_symm_inl0]
  have hd_eq : (Finset.univ.filter active).card = d := by
    rw [show d = (G₂'.neighborSet (some i)).ncard from rfl, ncard_neighborSet,
      ← G₂'.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun a _ ↦ e₀.symm (.inl a))
      (fun a ha ↦ (G₂'.mem_neighborFinset (some i) _).mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Sum.inl.inj (e₀.symm.injective h)) fun y hy ↦ ?_
    have hadj : G₂'.Adj (some i) y := (G₂'.mem_neighborFinset (some i) y).mp hy
    cases hy_map : e₀ y with
    | inl a =>
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, ?_⟩ <;>
        [change G₂'.Adj (some i) (e₀.symm (.inl a)); skip] <;> rw [← hy_map, e₀.symm_apply_apply]
      exact hadj
    | inr _ => exact absurd (by rw [← e₀.symm_apply_apply y, hy_map]; rfl) hadj.ne.symm
  have hd_ge : 1 ≤ d :=
    hd_eq ▸ Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hactive0⟩⟩
  let M : ResistorNetwork (Fin k ⊕ Unit) :=
    { conductance := fun u v ↦ match u, v with
        | .inr (), .inl a => if active a then 1 else 0
        | .inl a, .inr () => if active a then 1 else 0
        | _, _ => 0
      conductance_nonneg := fun u v ↦ by
        rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;> dsimp only
        · exact le_rfl
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · exact le_rfl
      conductance_symm := fun u v ↦ by rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;> rfl
      conductance_self := fun u ↦ by rcases u with a | ⟨⟩ <;> rfl }
  have hle_cond : ∀ u v : Fin k ⊕ Unit,
      ((G₂'.resistorNetwork 1).map e₀).conductance u v ≤ (attachMesh M).conductance u v := by
    intro u v; rw [ResistorNetwork.map_conductance]
    rcases u with a | u <;> rcases v with b | v
    · rw [attachMesh_conductance_inl_inl]; dsimp only [M]; rw [zero_add]
      by_cases hab : a = b
      · subst hab; rw [(G₂'.resistorNetwork 1).conductance_self, (meshNetwork k).conductance_self]
      · rw [meshNetwork_conductance_of_ne k hab, resistorNetwork_conductance]
        split_ifs <;> norm_num
    · cases v; rw [attachMesh_conductance_inl_inr, (G₂'.resistorNetwork 1).conductance_symm,
        he₀_symm_inr]; dsimp only [M]
      by_cases h : G₂'.Adj (some i) (e₀.symm (.inl a))
      · rw [resistorNetwork_conductance_of_adj one_pos h]; simp [active, h]
      · rw [resistorNetwork_conductance_of_not_adj 1 h]; simp [active, h]
    · cases u; rw [attachMesh_conductance_inr_inl, he₀_symm_inr]; dsimp only [M]
      by_cases h : G₂'.Adj (some i) (e₀.symm (.inl b))
      · rw [resistorNetwork_conductance_of_adj one_pos h]; simp [active, h]
      · rw [resistorNetwork_conductance_of_not_adj 1 h]; simp [active, h]
    · cases u; cases v; exact le_of_eq ((G₂'.resistorNetwork 1).conductance_self _)
  have hanti : (attachMesh M).effectiveResistance (.inr ()) (.inl 0) ≤
      G₂'.effectiveResistance 1 (some i) none := by
    have hreach_map :
        ((G₂'.resistorNetwork 1).map e₀).supportGraph.Reachable (.inr ()) (.inl 0) :=
      SimpleGraph.Adj.reachable (by
        rw [ResistorNetwork.supportGraph_adj, ResistorNetwork.map_conductance, he₀_symm_inr,
          he₀_symm_inl0, resistorNetwork_conductance_of_adj one_pos hadj_none]; norm_num)
    calc (attachMesh M).effectiveResistance (.inr ()) (.inl 0)
        ≤ ((G₂'.resistorNetwork 1).map e₀).effectiveResistance (.inr ()) (.inl 0) :=
          ResistorNetwork.effectiveResistance_anti_of_le hle_cond hreach_map
      _ = G₂'.effectiveResistance 1 (some i) none := by
          rw [← show e₀ (some i) = .inr () by simp [e₀],
            ← show e₀ none = .inl 0 from rfl, ResistorNetwork.effectiveResistance_map,
            ← SimpleGraph.effectiveResistance_def]
  have hms : (attachMesh M).effectiveResistance (.inr ()) (.inl 0) =
      (attachStar M).effectiveResistance (.inr ()) (.inl (some 0)) := by
    have hreach_mesh : (attachMesh M).supportGraph.Reachable (.inr ()) (.inl 0) :=
      SimpleGraph.Adj.reachable (by
        rw [ResistorNetwork.supportGraph_adj, attachMesh_conductance_inr_inl]
        dsimp only [M]; simp [hactive0])
    have h := effectiveResistance_attachStar_eq_attachMesh M hk hreach_mesh
    rw [mapAttachStar_inr, mapAttachStar_inl] at h; exact h.symm
  let c : ℝ := ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) + 1))
  let x : ℝ := 1 / ((k : ℝ) + 1)
  let V : ℝ := ((k : ℝ) + (d : ℝ)) / ((d : ℝ) * ((k : ℝ) + 1))
  let φ : Option (Fin k) ⊕ Unit → ℝ := fun
    | .inl none => c
    | .inl (some a) => if a = 0 then 0 else if active a then x else c
    | .inr () => V
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_ge).ne'
  have hsum_active_ne0 :
      ∑ a : Fin k, (if a = 0 then (0 : ℝ) else if active a then 1 else 0) = (d : ℝ) - 1 := by
    have hsum : ∑ a : Fin k, (if active a then (1 : ℝ) else 0) = (d : ℝ) := by
      rw [← hd_eq, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hback := Finset.add_sum_erase Finset.univ
      (fun a : Fin k ↦ if active a then (1 : ℝ) else 0) (Finset.mem_univ (0 : Fin k))
    rw [hsum, ite_eq_left_iff.mpr (fun h ↦ absurd hactive0 h)] at hback
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
    simp only [↓reduceIte, zero_add]
    have her : ∑ a ∈ Finset.univ.erase (0 : Fin k),
        (if a = 0 then (0 : ℝ) else if active a then 1 else 0) =
        ∑ a ∈ Finset.univ.erase (0 : Fin k), (if active a then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
    linarith [her, hback]
  have hφ_pot : (attachStar M).IsUnitPotential (.inr ()) (.inl (some 0)) φ := by
    rw [ResistorNetwork.isUnitPotential_iff_of_ne _ Sum.inr_ne_inl]
    refine ⟨?_, ?_, fun u hu1 hu2 ↦ ?_⟩
    · rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option]
      simp only [attachStar_conductance_inr_inl_none, attachStar_conductance_inr_inl_some,
        attachStar_conductance_inr_inr, zero_mul, zero_add, Fintype.sum_unique]
      have hterm : ∀ a : Fin k,
          M.conductance (.inr ()) (.inl a) * (φ (.inr ()) - φ (.inl (some a))) =
          if a = 0 then V else if active a then V - x else 0 := fun a ↦ by
        dsimp only [M, φ]; by_cases ha0 : a = 0
        · subst ha0; simp [hactive0]
        · by_cases ha : active a <;> simp [ha0, ha]
      rw [show M.conductance (.inr ()) (.inr ()) = 0 from rfl, zero_mul, add_zero]
      simp_rw [hterm, sum_fin_ne_zero_mul active V (V - x), hsum_active_ne0]
      dsimp only [V, x]; field_simp [hd_ne, hk_ne]; ring
    · rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option]
      simp only [attachStar_conductance_inl_some_inl_none, attachStar_conductance_inl_some_inl_some,
        attachStar_conductance_inl_some_inr, Fintype.sum_unique]
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [M]), add_zero,
        show M.conductance (.inl 0) (.inr ()) = 1 by simp [M, hactive0]]
      dsimp only [φ, c, V]; simp only [↓reduceIte]; field_simp [hd_ne, hk_ne]; ring
    · rcases u with (_ | a) | u
      · rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option]
        simp only [attachStar_conductance_inl_none_inl_none,
          attachStar_conductance_inl_none_inl_some, attachStar_conductance_inl_none_inr,
          zero_mul, zero_add, Fintype.sum_unique, add_zero]
        have hterm : ∀ a : Fin k, (k : ℝ) * (φ (.inl none) - φ (.inl (some a))) =
            (k : ℝ) * (if a = 0 then c else if active a then c - x else 0) := fun a ↦ by
          dsimp only [φ]; by_cases ha0 : a = 0
          · subst ha0; simp
          · by_cases ha : active a <;> simp [ha0, ha]
        simp_rw [hterm, ← Finset.mul_sum, sum_fin_ne_zero_mul active c (c - x), hsum_active_ne0]
        dsimp only [c, x]; field_simp [hd_ne, hk_ne]; ring
      · have ha0 : a ≠ 0 := fun h ↦ hu2 (by subst h; rfl)
        rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option]
        simp only [attachStar_conductance_inl_some_inl_none,
          attachStar_conductance_inl_some_inl_some, attachStar_conductance_inl_some_inr,
          Fintype.sum_unique]
        rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [M]), add_zero]
        by_cases ha : active a
        · rw [show M.conductance (.inl a) (.inr ()) = 1 by simp [M, ha]]
          dsimp only [φ, c, x, V]; simp only [ha0, ↓reduceIte, ha]; field_simp [hd_ne, hk_ne]; ring
        · rw [show M.conductance (.inl a) (.inr ()) = 0 by simp [M, ha], zero_mul, add_zero]
          dsimp only [φ]; simp [ha0, ha]
      · cases u; exact absurd rfl hu1
  have hstar_val : (attachStar M).effectiveResistance (.inr ()) (.inl (some 0)) = V := by
    rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ_pot]; simp [φ]
  rwa [hms, hstar_val] at hanti

private lemma degree_starGraph_sup_none {k : ℕ} (L : Finset (Sym2 (Option (Fin k))))
    [DecidableRel (starGraph (none : Option (Fin k)) ⊔
      fromEdgeSet (L : Set (Sym2 (Option (Fin k))))).Adj]
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag) :
    (starGraph (none : Option (Fin k)) ⊔
      fromEdgeSet (L : Set (Sym2 (Option (Fin k))))).degree none = k := by
  let G₂ := starGraph (none : Option (Fin k))
  let G₂' := G₂ ⊔ fromEdgeSet (L : Set (Sym2 (Option (Fin k))))
  have heq : G₂'.neighborFinset none = G₂.neighborFinset none := by
    ext x; simp only [mem_neighborFinset, G₂', sup_adj, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro (h | ⟨heL, hne⟩)
    · exact h
    · exact absurd (G₂.mem_edgeSet.mpr (starGraph_center_adj hne)) (hL s(none, x) heL).1
  rw [← card_neighborFinset_eq_degree, heq, card_neighborFinset_eq_degree,
    degree_starGraph_center, Fintype.card_option, Fintype.card_fin]; omega

private lemma moment_starGraph_sup_ge {k : ℕ} (L : Finset (Sym2 (Option (Fin k))))
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag) :
    let G₂ := starGraph (none : Option (Fin k))
    let G₂' := G₂ ⊔ fromEdgeSet (L : Set (Sym2 (Option (Fin k))))
    2 * (L.card : ℝ) / ((k : ℝ) + 1) ≤ G₂'.moment none - G₂.moment none := by
  classical
  intro G₂ G₂'
  have hmom2 : G₂.moment none = (k : ℝ) := moment_starGraph_option_none k
  have hm2' : G₂'.edgeFinset.card = k + L.card := by
    rw [card_edgeFinset_sup_fromEdgeSet G₂ L hL, card_edgeFinset_starGraph_option, Fintype.card_fin]
  have hdeg_none : G₂'.degree none = k := degree_starGraph_sup_none L hL
  have hdeg_sum : ∑ i : Fin k, (G₂'.degree (some i) : ℝ) = (k : ℝ) + 2 * (L.card : ℝ) := by
    have htot : ∑ x : Option (Fin k), (G₂'.degree x : ℝ) = 2 * (G₂'.edgeFinset.card : ℝ) := by
      have hnat := G₂'.sum_degrees_eq_twice_card_edges
      have hcard : (@SimpleGraph.edgeFinset _ G₂' G₂'.fintypeEdgeSet).card =
          G₂'.edgeFinset.card := by
        rw [card_edgeFinset_eq_ncard_pendant, card_edgeFinset_eq_ncard_pendant]
      rw [hcard] at hnat; exact_mod_cast hnat
    rw [Fintype.sum_option, hdeg_none, hm2'] at htot; push_cast at htot; linarith
  have hterm_ge : ∀ i : Fin k,
      ((k : ℝ) + (G₂'.degree (some i) : ℝ)) / ((k : ℝ) + 1) ≤
        (G₂'.degree (some i) : ℝ) * G₂'.effectiveResistance 1 (some i) none := by
    intro i
    have hdeg_pos : 1 ≤ G₂'.degree (some i) := by
      rw [← G₂'.card_neighborFinset_eq_degree]
      refine Finset.card_pos.mpr ⟨none, (G₂'.mem_neighborFinset (some i) none).mpr ?_⟩
      rw [sup_adj]; exact Or.inl (starGraph_center_adj' (r := none) (Option.some_ne_none i).symm)
    have hd_pos : (0 : ℝ) < (G₂'.degree (some i) : ℝ) := Nat.cast_pos.mpr hdeg_pos
    have hr := effectiveResistance_starGraph_sup_ge L i
    dsimp only at hr; rw [ncard_neighborSet] at hr
    have hmul := mul_le_mul_of_nonneg_left hr hd_pos.le
    have hsimp : (G₂'.degree (some i) : ℝ) *
        (((k : ℝ) + (G₂'.degree (some i) : ℝ)) /
          ((G₂'.degree (some i) : ℝ) * ((k : ℝ) + 1))) =
        ((k : ℝ) + (G₂'.degree (some i) : ℝ)) / ((k : ℝ) + 1) := by
      field_simp [hd_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    linarith
  have hsum_lb : ((k : ℝ) ^ 2 + (k : ℝ) + 2 * (L.card : ℝ)) / ((k : ℝ) + 1) ≤ G₂'.moment none := by
    rw [moment_eq_sum_degree, Fintype.sum_option, effectiveResistance_def,
      (G₂'.resistorNetwork 1).effectiveResistance_self, mul_zero, zero_add]
    calc ((k : ℝ) ^ 2 + (k : ℝ) + 2 * (L.card : ℝ)) / ((k : ℝ) + 1)
        = ∑ i : Fin k, ((k : ℝ) + (G₂'.degree (some i) : ℝ)) / ((k : ℝ) + 1) := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, hdeg_sum]; ring
      _ ≤ ∑ i : Fin k, (G₂'.degree (some i) : ℝ) * G₂'.effectiveResistance 1 (some i) none :=
          Finset.sum_le_sum fun i _ ↦ hterm_ge i
  rw [hmom2]
  have heq : 2 * (L.card : ℝ) / ((k : ℝ) + 1) =
      ((k : ℝ) ^ 2 + (k : ℝ) + 2 * (L.card : ℝ)) / ((k : ℝ) + 1) - (k : ℝ) := by
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  linarith

private lemma two_le_of_nonempty_starGraph_nonEdges {k : ℕ}
    (L : Finset (Sym2 (Option (Fin k)))) (hL_ne : L.Nonempty)
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag) :
    2 ≤ k := by
  obtain ⟨e, he⟩ := hL_ne
  induction e using Sym2.ind with
  | _ x y =>
    have hxne : x ≠ y := (hL s(x, y) he).2
    have hnot : ¬ (starGraph (none : Option (Fin k))).Adj x y := (hL s(x, y) he).1
    rcases x with _ | a
    · exact absurd (starGraph_center_adj (r := none) hxne) hnot
    · rcases y with _ | b
      · exact absurd (starGraph_center_adj' (r := none) hxne.symm) hnot
      · exact Fintype.card_fin k ▸
          Fintype.one_lt_card_iff.mpr ⟨a, b, fun h ↦ hxne (congrArg some h)⟩

private lemma isBraessSet_oneSum_starGraph_of_le_or_eq_succ {V₁ : Type*} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (k : ℕ) [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (L : Finset (Sym2 (Option (Fin k)))) (hL_ne : L.Nonempty)
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag)
    (hcase : (k ≤ L.card ∧
        (Real.sqrt (33 * (k : ℝ) ^ 2 - 30 * (k : ℝ) + 1) - (k : ℝ) - 1) / 8 <
          (G₁.edgeFinset.card : ℝ)) ∨
      (k = L.card + 1 ∧
        (Real.sqrt (33 * (L.card : ℝ) ^ 2 + 50 * (L.card : ℝ) + 17) - (L.card : ℝ) - 1) / 8 <
          (G₁.edgeFinset.card : ℝ))) :
    IsBraessSet (G₁.oneSum (starGraph (none : Option (Fin k))) v₁ none)
      (Sym2.map (oneSumInr v₁ none) '' (L : Set (Sym2 (Option (Fin k))))) := by
  classical
  let G₂ := starGraph (none : Option (Fin k))
  let G₂' := G₂ ⊔ fromEdgeSet (L : Set (Sym2 (Option (Fin k))))
  have hk2 : 2 ≤ k := two_le_of_nonempty_starGraph_nonEdges L hL_ne hL
  have hl1 : 1 ≤ L.card := Finset.card_pos.mpr hL_ne
  have hG₂ : G₂.Connected := connected_starGraph none
  have hm₂ : G₂.edgeFinset.card = k := by
    rw [card_edgeFinset_starGraph_option, Fintype.card_fin]
  have hK₂ : G₂.kemenyConstant = (k : ℝ) - 1 / 2 := by
    rw [kemenyConstant_starGraph none (by simp; omega), Fintype.card_option, Fintype.card_fin]
    push_cast; ring
  have hmom₂ : G₂.moment none = (k : ℝ) := moment_starGraph_option_none k
  have hK₂'_lb : (k : ℝ) ^ 2 / ((k : ℝ) + 1) ≤ G₂'.kemenyConstant := by
    have h := card_sub_one_sq_div_card_le_kemenyConstant
      (G := G₂') (connected_sup_fromEdgeSet (L : Set _) hG₂)
    rw [Fintype.card_option, Fintype.card_fin] at h; push_cast at h; rwa [add_sub_cancel_right] at h
  let A₀ : ℝ := 2 * (L.card : ℝ) / ((k : ℝ) + 1)
  let B₀ : ℝ := -(k : ℝ) / ((k : ℝ) + 1)
  let C₀ : ℝ := -(k : ℝ) / ((k : ℝ) + 1) + 1 / 2
  have hA : A₀ ≤ G₂'.moment none - G₂.moment none := moment_starGraph_sup_ge L hL
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hB : B₀ ≤ G₂'.kemenyConstant - G₂.moment none := by
    have hId : B₀ = (k : ℝ) ^ 2 / ((k : ℝ) + 1) - (k : ℝ) := by
      dsimp only [B₀]; field_simp [hk1_ne]; ring
    rw [hmom₂]; linarith
  have hC : C₀ ≤ G₂'.kemenyConstant - G₂.kemenyConstant := by
    have hId : C₀ = (k : ℝ) ^ 2 / ((k : ℝ) + 1) - ((k : ℝ) - 1 / 2) := by
      dsimp only [C₀]; field_simp [hk1_ne]; ring
    rw [hK₂]; linarith
  let m₁ : ℝ := (G₁.edgeFinset.card : ℝ)
  let kr : ℝ := (k : ℝ)
  let lr : ℝ := (L.card : ℝ)
  have hm₁_nn : 0 ≤ m₁ := Nat.cast_nonneg _
  have hkr_ge2 : 2 ≤ kr := by change (2 : ℝ) ≤ (k : ℝ); exact_mod_cast hk2
  have hlr_ge1 : 1 ≤ lr := by change (1 : ℝ) ≤ (L.card : ℝ); exact_mod_cast hl1
  have hP_pos : 0 < 4 * lr * m₁ ^ 2 + (2 * kr * lr - kr ^ 2 + kr) * m₁ -
      kr * (kr - 1) * (kr + lr) := by
    rcases hcase with ⟨hkl, hthr⟩ | ⟨hkl, hthr⟩
    · have hkr_le : kr ≤ lr := by change (k : ℝ) ≤ (L.card : ℝ); exact_mod_cast hkl
      have hsq_lt : 33 * kr ^ 2 - 30 * kr + 1 < (8 * m₁ + kr + 1) ^ 2 := by
        have hlt : Real.sqrt (33 * kr ^ 2 - 30 * kr + 1) < 8 * m₁ + kr + 1 := by linarith
        have hnn : 0 ≤ 33 * kr ^ 2 - 30 * kr + 1 := by nlinarith
        nlinarith [Real.sqrt_nonneg (33 * kr ^ 2 - 30 * kr + 1), Real.sq_sqrt hnn]
      have hq1 : 0 < 4 * m₁ ^ 2 + (kr + 1) * m₁ - 2 * kr * (kr - 1) := by linarith
      have hq2 : 0 < 4 * m₁ ^ 2 + 2 * kr * m₁ - kr * (kr - 1) := by nlinarith
      rw [show 4 * lr * m₁ ^ 2 + (2 * kr * lr - kr ^ 2 + kr) * m₁ - kr * (kr - 1) * (kr + lr) =
        kr * (4 * m₁ ^ 2 + (kr + 1) * m₁ - 2 * kr * (kr - 1)) +
          (lr - kr) * (4 * m₁ ^ 2 + 2 * kr * m₁ - kr * (kr - 1)) from by ring]; nlinarith
    · have hkr_eq : kr = lr + 1 := by change (k : ℝ) = (L.card : ℝ) + 1; exact_mod_cast hkl
      have hsq_lt : 33 * lr ^ 2 + 50 * lr + 17 < (8 * m₁ + lr + 1) ^ 2 := by
        have hlt : Real.sqrt (33 * lr ^ 2 + 50 * lr + 17) < 8 * m₁ + lr + 1 := by linarith
        have hnn : 0 ≤ 33 * lr ^ 2 + 50 * lr + 17 := by positivity
        nlinarith [Real.sqrt_nonneg (33 * lr ^ 2 + 50 * lr + 17), Real.sq_sqrt hnn]
      have hq : 0 < 4 * m₁ ^ 2 + (lr + 1) * m₁ - (lr + 1) * (2 * lr + 1) := by linarith
      rw [show 4 * lr * m₁ ^ 2 + (2 * kr * lr - kr ^ 2 + kr) * m₁ - kr * (kr - 1) * (kr + lr) =
        lr * (4 * m₁ ^ 2 + (lr + 1) * m₁ - (lr + 1) * (2 * lr + 1)) from by rw [hkr_eq]; ring]
      exact mul_pos (by linarith) hq
  have hQ0_pos : 0 < A₀ * m₁ ^ 2 + ((A₀ + C₀) * kr + B₀ * lr) * m₁ + C₀ * (kr ^ 2 + lr * kr) := by
    have hmul_id : 2 * (kr + 1) *
        (A₀ * m₁ ^ 2 + ((A₀ + C₀) * kr + B₀ * lr) * m₁ + C₀ * (kr ^ 2 + lr * kr)) =
        4 * lr * m₁ ^ 2 + (2 * kr * lr - kr ^ 2 + kr) * m₁ - kr * (kr - 1) * (kr + lr) := by
      dsimp only [A₀, B₀, C₀, kr, lr]; field_simp [hk1_ne]; ring
    nlinarith [show 0 < 2 * (kr + 1) by linarith]
  have hmono :
      A₀ * m₁ ^ 2 + ((A₀ + C₀) * kr + B₀ * lr) * m₁ + C₀ * (kr ^ 2 + lr * kr) ≤
        (G₂'.moment none - G₂.moment none) * m₁ ^ 2 +
          (((G₂'.moment none - G₂.moment none) + (G₂'.kemenyConstant - G₂.kemenyConstant)) *
              (G₂.edgeFinset.card : ℝ) + (G₂'.kemenyConstant - G₂.moment none) * lr) * m₁ +
          (G₂'.kemenyConstant - G₂.kemenyConstant) *
            ((G₂.edgeFinset.card : ℝ) ^ 2 + lr * (G₂.edgeFinset.card : ℝ)) := by
    rw [hm₂]
    change A₀ * m₁ ^ 2 + ((A₀ + C₀) * kr + B₀ * lr) * m₁ + C₀ * (kr ^ 2 + lr * kr) ≤
      (G₂'.moment none - G₂.moment none) * m₁ ^ 2 +
        (((G₂'.moment none - G₂.moment none) + (G₂'.kemenyConstant - G₂.kemenyConstant)) * kr +
          (G₂'.kemenyConstant - G₂.moment none) * lr) * m₁ +
        (G₂'.kemenyConstant - G₂.kemenyConstant) * (kr ^ 2 + lr * kr)
    nlinarith [show 0 ≤ m₁ ^ 2 + kr * m₁ by positivity, show 0 ≤ lr * m₁ by positivity,
      show 0 ≤ kr * m₁ + (kr ^ 2 + lr * kr) by positivity]
  exact isBraessSet_oneSum_of_pos G₁ G₂ v₁ none L hG₁ hG₂ (by omega) hL
    (lt_of_lt_of_le hQ0_pos hmono)

private lemma starBraess_threshold_lt_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (Real.sqrt (33 * x ^ 2 + 50 * x + 17) - x - 1) / 8 ≤
      (Real.sqrt (33 * y ^ 2 + 50 * y + 17) - y - 1) / 8 := by
  have h1 : Real.sqrt (33 * x ^ 2 + 50 * x + 17) ≤ 6 * x + 5 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h2 : (Real.sqrt (33 * x ^ 2 + 50 * x + 17) + (y - x)) ^ 2 ≤ 33 * y ^ 2 + 50 * y + 17 := by
    have hsq : Real.sqrt (33 * x ^ 2 + 50 * x + 17) ^ 2 = 33 * x ^ 2 + 50 * x + 17 :=
      Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (y - x)]
  linarith [Real.le_sqrt_of_sq_le h2]

private lemma starBraess_threshold_ge_le_lt {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (33 * x ^ 2 - 30 * x + 1) - x - 1) / 8 ≤
      (Real.sqrt (33 * x ^ 2 + 50 * x + 17) - x - 1) / 8 := by
  have hrad : 33 * x ^ 2 - 30 * x + 1 ≤ 33 * x ^ 2 + 50 * x + 17 := by linarith
  linarith [Real.sqrt_le_sqrt hrad]

private noncomputable def oneSumStarGraphCongr {α β : Type*} (e : α ≃ β) :
    starGraph (none : Option α) ≃g starGraph (none : Option β) where
  toEquiv := Equiv.optionCongr e
  map_rel_iff' {x y} := by
    rcases x with _ | a <;> rcases y with _ | b <;>
      simp [starGraph_adj, Equiv.optionCongr_apply, e.injective.eq_iff]

private noncomputable def oneSumIsoRight {V₁ V₂ W₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H₂ : SimpleGraph W₂)
    (v₁ : V₁) (v₂ : V₂) (w₂ : W₂) (φ : G₂ ≃g H₂) (hφ : φ v₂ = w₂) :
    G₁.oneSum G₂ v₁ v₂ ≃g G₁.oneSum H₂ v₁ w₂ where
  toFun | .inl a => .inl a | .inr b => .inr ⟨φ b.1, fun h ↦ b.2 (φ.injective (h.trans hφ.symm))⟩
  invFun | .inl a => .inl a | .inr c => .inr ⟨φ.symm c.1, fun h ↦ c.2 (by
    have h1 : c.1 = φ (φ.symm c.1) := (φ.apply_symm_apply c.1).symm; rw [h1, h, hφ])⟩
  left_inv | .inl _ => rfl | .inr b => by simp
  right_inv | .inl _ => rfl | .inr c => by simp
  map_rel_iff' {x y} := by
    rcases x with a₁ | ⟨b₁, hb₁⟩ <;> rcases y with a₂ | ⟨b₂, hb₂⟩ <;>
      simp [oneSum_adj_inl_inl, oneSum_adj_inl_inr, oneSum_adj_inr_inl, oneSum_adj_inr_inr,
        ← hφ, φ.map_rel_iff]

private lemma isBraessSet_oneSum_starGraph_fintype {V₁ α : Type*} [Fintype V₁] [Fintype α]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (L : Finset (Sym2 (Option α))) (hL_ne : L.Nonempty)
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option α)).edgeSet ∧ ¬ e.IsDiag)
    (hcase : (Fintype.card α ≤ L.card ∧
        (Real.sqrt (33 * (Fintype.card α : ℝ) ^ 2 - 30 * (Fintype.card α : ℝ) + 1) -
          (Fintype.card α : ℝ) - 1) / 8 < (G₁.edgeFinset.card : ℝ)) ∨
      (Fintype.card α = L.card + 1 ∧
        (Real.sqrt (33 * (L.card : ℝ) ^ 2 + 50 * (L.card : ℝ) + 17) - (L.card : ℝ) - 1) / 8 <
          (G₁.edgeFinset.card : ℝ))) :
    IsBraessSet (G₁.oneSum (starGraph (none : Option α)) v₁ none)
      (Sym2.map (oneSumInr v₁ none) '' (L : Set (Sym2 (Option α)))) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let φS := oneSumStarGraphCongr e
  let φ := oneSumIsoRight G₁ (starGraph (none : Option α))
    (starGraph (none : Option (Fin (Fintype.card α)))) v₁ none none φS rfl
  let L' : Finset (Sym2 (Option (Fin (Fintype.card α)))) := L.image (Sym2.map φS)
  have hL'_card : L'.card = L.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective φS.injective)
  have hL' : ∀ e' ∈ L',
      e' ∉ (starGraph (none : Option (Fin (Fintype.card α)))).edgeSet ∧ ¬ e'.IsDiag := by
    intro e' he'
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hmem, hdiag⟩ := hL e₀ he₀
    induction e₀ using Sym2.ind with
    | _ x y =>
      refine ⟨?_, by simpa [Sym2.mk_isDiag_iff, φS.injective.eq_iff] using hdiag⟩
      change ¬ (starGraph (none : Option (Fin (Fintype.card α)))).Adj (φS x) (φS y)
      rwa [φS.map_rel_iff]
  have hB' := isBraessSet_oneSum_starGraph_of_le_or_eq_succ G₁ v₁ (Fintype.card α) hG₁
    L' (hL_ne.image _) hL' (by rwa [hL'_card])
  have hconn : (G₁.oneSum (starGraph (none : Option α)) v₁ none).Connected :=
    (connected_oneSum_iff _ _ _ _).mpr ⟨hG₁, connected_starGraph none⟩
  have himg : Sym2.map φ '' (Sym2.map (oneSumInr v₁ none) '' (L : Set (Sym2 (Option α)))) =
      Sym2.map (oneSumInr v₁ none) '' (L' : Set (Sym2 (Option (Fin (Fintype.card α))))) := by
    ext z; simp only [Set.mem_image, Finset.mem_coe, L', Finset.mem_image]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; refine ⟨Sym2.map φS u, ⟨u, hu, rfl⟩, ?_⟩
      rw [Sym2.map_map, Sym2.map_map]; congr 1; ext x
      rcases x with _ | a <;> simp [φ, oneSumIsoRight, φS, oneSumStarGraphCongr]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; refine ⟨Sym2.map (oneSumInr v₁ none) u, ⟨u, hu, rfl⟩, ?_⟩
      rw [Sym2.map_map, Sym2.map_map]; congr 1; ext x
      rcases x with _ | a <;> simp [φ, oneSumIsoRight, φS, oneSumStarGraphCongr]
  rw [← Iso.isBraessSet_iff φ hconn, himg]; exact hB'

private lemma starGraph_nonEdges_decomp {α : Type*} {L : Finset (Sym2 (Option α))}
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option α)).edgeSet ∧ ¬ e.IsDiag)
    {e : Sym2 (Option α)} (he : e ∈ L) :
    ∃ a b : α, a ≠ b ∧ e = s(some a, some b) := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxne : x ≠ y := (hL s(x, y) he).2
    have hnot : ¬ (starGraph (none : Option α)).Adj x y := (hL s(x, y) he).1
    rcases x with _ | a
    · exact absurd (starGraph_center_adj (r := none) hxne) hnot
    · rcases y with _ | b
      · exact absurd (starGraph_center_adj' (r := none) hxne.symm) hnot
      · exact ⟨a, b, fun h ↦ hxne (congrArg some h), rfl⟩

private noncomputable def restrictNonEdges {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (L₀ : Finset (Sym2 (Option (Fin k)))) : Finset (Sym2 (Option {j : Fin k // p j})) :=
  Finset.univ.filter (fun e ↦ Sym2.map (Option.map Subtype.val) e ∈ L₀)

private lemma mem_restrictNonEdges_iff {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (L₀ : Finset (Sym2 (Option (Fin k)))) (e : Sym2 (Option {j : Fin k // p j})) :
    e ∈ restrictNonEdges p L₀ ↔ Sym2.map (Option.map Subtype.val) e ∈ L₀ := by
  simp [restrictNonEdges]

private lemma restrictNonEdges_nonEdges {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    {L L₀ : Finset (Sym2 (Option (Fin k)))} (hsub : L₀ ⊆ L)
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag) :
    ∀ e ∈ restrictNonEdges p L₀,
      e ∉ (starGraph (none : Option {j : Fin k // p j})).edgeSet ∧ ¬ e.IsDiag := by
  intro e he; rw [mem_restrictNonEdges_iff] at he
  obtain ⟨hmem, hdiag⟩ := hL _ (hsub he)
  induction e using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := fun h ↦ hdiag (by subst h; simp)
    refine ⟨fun hadj ↦ ?_, by simpa [Sym2.mk_isDiag_iff] using hne⟩
    rcases x with _ | a <;> rcases y with _ | b
    · exact hne rfl
    · exact hmem (starGraph_center_adj (r := none) (Option.some_ne_none _).symm)
    · exact hmem (starGraph_center_adj' (r := none) (Option.some_ne_none _).symm)
    · exact (starGraph_adj.mp hadj).2.elim (by simp) (by simp)

private lemma restrictNonEdges_card_le {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (L₀ : Finset (Sym2 (Option (Fin k)))) :
    (restrictNonEdges p L₀).card ≤ L₀.card := by
  have hinj : Function.Injective
      (Sym2.map (Option.map (Subtype.val : {j : Fin k // p j} → Fin k))) :=
    Sym2.map.injective (Option.map_injective Subtype.val_injective)
  rw [← Finset.card_image_of_injective (restrictNonEdges p L₀) hinj]
  refine Finset.card_le_card fun e he ↦ ?_
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  exact (mem_restrictNonEdges_iff p L₀ e₀).mp he₀

private noncomputable def pendantSplitTo {V₁ : Type*} {k : ℕ} (v₁ : V₁)
    {H : SimpleGraph (Fin k)} (c : H.ConnectedComponent) :
    OneSumVertex (OneSumVertex V₁ (Option {j : Fin k // j ∉ c.supp}) none)
        (Option c.supp) none → OneSumVertex V₁ (Option (Fin k)) none
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => oneSumInr v₁ none (Option.map Subtype.val b.1)
  | .inr b => oneSumInr v₁ none (Option.map Subtype.val b.1)

private noncomputable def pendantSplitInv {V₁ : Type*} {k : ℕ}
    {H : SimpleGraph (Fin k)} (c : H.ConnectedComponent)
    [DecidablePred (fun j : Fin k ↦ j ∉ c.supp)] :
    OneSumVertex V₁ (Option (Fin k)) none →
      OneSumVertex (OneSumVertex V₁ (Option {j : Fin k // j ∉ c.supp}) none)
        (Option c.supp) none
  | .inl a => .inl (.inl a)
  | .inr b =>
      let j := b.1.get (Option.isSome_iff_ne_none.mpr b.2)
      if hj : j ∉ c.supp then .inl (.inr ⟨some ⟨j, hj⟩, Option.some_ne_none _⟩)
      else .inr ⟨some ⟨j, not_not.mp hj⟩, Option.some_ne_none _⟩

private lemma pendantSplitTo_inl_oneSumInr {V₁ : Type*} {k : ℕ} (v₁ : V₁)
    {H : SimpleGraph (Fin k)} (c : H.ConnectedComponent) (j : {j : Fin k // j ∉ c.supp}) :
    pendantSplitTo v₁ c (.inl (oneSumInr v₁ none (some j))) = oneSumInr v₁ none (some j.1) := by
  rw [oneSumInr_of_ne _ (Option.some_ne_none _)]; rfl

private lemma pendantSplitTo_oneSumInr {V₁ : Type*} {k : ℕ} (v₁ : V₁)
    {H : SimpleGraph (Fin k)} (c : H.ConnectedComponent) (x : Option c.supp) :
    pendantSplitTo v₁ c (oneSumInr (.inl v₁) none x) =
      oneSumInr v₁ none (Option.map Subtype.val x) := by
  rcases x with _ | a
  · rw [oneSumInr_self, Option.map_none, oneSumInr_self]; rfl
  · rw [oneSumInr_of_ne _ (Option.some_ne_none _), Option.map_some]; rfl

private noncomputable def pendantComponentSplitIso {V₁ : Type*} {k : ℕ}
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (H : SimpleGraph (Fin k)) (c : H.ConnectedComponent)
    [DecidablePred (fun j : Fin k ↦ j ∉ c.supp)]
    (L_S : Finset (Sym2 (Option (Fin k))))
    (hLS_mem : ∀ {a b : Fin k},
      s(some a, some b) ∈ L_S → a ∉ c.supp ∧ b ∉ c.supp ∧ H.Adj a b)
    (hLS_non : ∀ e ∈ L_S,
      e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag) :
    let L_rest := restrictNonEdges (fun j : Fin k ↦ j ∉ c.supp) L_S
    let G_rest := G₁.oneSum
      (starGraph (none : Option {j : Fin k // j ∉ c.supp}) ⊔ fromEdgeSet (L_rest : Set _)) v₁ none
    G_rest.oneSum (starGraph (none : Option c.supp)) (.inl v₁) none ≃g
      G₁.oneSum (starGraph (none : Option (Fin k)) ⊔ fromEdgeSet (L_S : Set _)) v₁ none where
  toFun := pendantSplitTo v₁ c
  invFun := pendantSplitInv c
  left_inv x := by
    rcases x with (a | ⟨_ | j, hj⟩) | ⟨_ | j, hj⟩
    · rfl
    · exact absurd rfl hj
    · dsimp only [pendantSplitTo, pendantSplitInv]
      rw [Option.map_some, oneSumInr_of_ne _ (Option.some_ne_none _)]
      simp only [Option.get_some]
      split_ifs with h <;> first | rfl | exact j.2 h
    · exact absurd rfl hj
    · dsimp only [pendantSplitTo, pendantSplitInv]
      rw [Option.map_some, oneSumInr_of_ne _ (Option.some_ne_none _)]
      simp only [Option.get_some]
      split_ifs with h <;> first | rfl | exact h j.2
  right_inv y := by
    rcases y with a | ⟨_ | j, hj⟩
    · rfl
    · exact absurd rfl hj
    · dsimp only [pendantSplitInv]
      change pendantSplitTo v₁ c (if hj' : j ∉ c.supp then _ else _) = _
      split_ifs <;> simp [pendantSplitTo, oneSumInr_of_ne]
  map_rel_iff' {x y} := by
    let L_rest := restrictNonEdges (fun j : Fin k ↦ j ∉ c.supp) L_S
    let H_rest := starGraph (none : Option {j : Fin k // j ∉ c.supp}) ⊔ fromEdgeSet (L_rest : Set _)
    let H_S := starGraph (none : Option (Fin k)) ⊔ fromEdgeSet (L_S : Set _)
    have hH_rest_none : ∀ j, H_rest.Adj none (some j) := fun j ↦ by
      rw [sup_adj]; exact Or.inl (starGraph_center_adj (Option.some_ne_none j).symm)
    have hH_S_none : ∀ j, H_S.Adj none (some j) := fun j ↦ by
      rw [sup_adj]; exact Or.inl (starGraph_center_adj (Option.some_ne_none j).symm)
    have hH_rest_some : ∀ a b : {j : Fin k // j ∉ c.supp},
        H_rest.Adj (some a) (some b) ↔ s(some a.1, some b.1) ∈ L_S := fun a b ↦ by
      simp only [H_rest, sup_adj, starGraph_adj, reduceCtorEq, or_self, and_false, false_or,
        fromEdgeSet_adj, Finset.mem_coe, ne_eq, Option.some.injEq]
      rw [mem_restrictNonEdges_iff, Sym2.map_mk, Option.map_some, Option.map_some]
      exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun h ↦
        (hLS_non s(some a.1, some b.1) h1).2 (by simp [congrArg Subtype.val h])⟩⟩
    have hH_S_some : ∀ a b : Fin k, H_S.Adj (some a) (some b) ↔ s(some a, some b) ∈ L_S :=
      fun a b ↦ by
      simp only [H_S, sup_adj, starGraph_adj, reduceCtorEq, or_self, and_false, false_or,
        fromEdgeSet_adj, Finset.mem_coe, ne_eq, Option.some.injEq]
      exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦
        ⟨h1, fun h ↦ (hLS_non s(some a, some b) h1).2 (by simp [h])⟩⟩
    change (G₁.oneSum H_S v₁ none).Adj (pendantSplitTo v₁ c x) (pendantSplitTo v₁ c y) ↔
      ((G₁.oneSum H_rest v₁ none).oneSum (starGraph (none : Option c.supp)) (.inl v₁) none).Adj x y
    have hdecom : ∀ z : OneSumVertex (OneSumVertex V₁ (Option {j : Fin k // j ∉ c.supp}) none)
        (Option c.supp) none,
        (∃ a : V₁, z = .inl (.inl a)) ∨
        (∃ j : {j : Fin k // j ∉ c.supp}, z = .inl (oneSumInr v₁ none (some j))) ∨
        (∃ j : c.supp, z = oneSumInr (.inl v₁) none (some j)) := fun z ↦ by
      rcases z with (a | ⟨_ | j, hj⟩) | ⟨_ | j, hj⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact absurd rfl hj
      · exact Or.inr (Or.inl ⟨j, by rw [oneSumInr_of_ne _ (Option.some_ne_none _)]⟩)
      · exact absurd rfl hj
      · exact Or.inr (Or.inr ⟨j, by rw [oneSumInr_of_ne _ (Option.some_ne_none _)]⟩)
    rcases hdecom x with ⟨a₁, rfl⟩ | ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
      rcases hdecom y with ⟨a₂, rfl⟩ | ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
    · rfl
    · rw [pendantSplitTo, pendantSplitTo_inl_oneSumInr, oneSum_adj_inl_inl,
        oneSumInr_of_ne v₁ (Option.some_ne_none _), oneSumInr_of_ne v₁ (Option.some_ne_none _),
        oneSum_adj_inl_inr, oneSum_adj_inl_inr]; simp [hH_rest_none, hH_S_none]
    · rw [pendantSplitTo, pendantSplitTo_oneSumInr, Option.map_some,
        oneSumInr_of_ne v₁ (Option.some_ne_none _),
        oneSumInr_of_ne (Sum.inl v₁) (Option.some_ne_none _),
        oneSum_adj_inl_inr, oneSum_adj_inl_inr]; simp [starGraph_adj, hH_S_none]
    · rw [pendantSplitTo, pendantSplitTo_inl_oneSumInr, oneSum_adj_inl_inl,
        (G₁.oneSum H_S v₁ none).adj_comm, (G₁.oneSum H_rest v₁ none).adj_comm,
        oneSumInr_of_ne v₁ (Option.some_ne_none _), oneSumInr_of_ne v₁ (Option.some_ne_none _),
        oneSum_adj_inl_inr, oneSum_adj_inl_inr]; simp [hH_rest_none, hH_S_none]
    · rw [pendantSplitTo_inl_oneSumInr, pendantSplitTo_inl_oneSumInr, oneSum_adj_inl_inl,
        oneSumInr_adj_iff, oneSumInr_adj_iff, hH_rest_some, hH_S_some]
    · rw [pendantSplitTo_inl_oneSumInr, pendantSplitTo_oneSumInr, Option.map_some,
        oneSumInr_adj_iff, hH_S_some, oneSumInr_of_ne (Sum.inl v₁) (Option.some_ne_none _),
        oneSum_adj_inl_inr, oneSumInr_of_ne v₁ (Option.some_ne_none _)]
      simp only [reduceCtorEq, false_and, iff_false]; intro h; exact (hLS_mem h).2.1 j₂.2
    · rw [pendantSplitTo, pendantSplitTo_oneSumInr, Option.map_some,
        (G₁.oneSum H_S v₁ none).adj_comm,
        ((G₁.oneSum H_rest v₁ none).oneSum _ (Sum.inl v₁) none).adj_comm,
        oneSumInr_of_ne v₁ (Option.some_ne_none _),
        oneSumInr_of_ne (Sum.inl v₁) (Option.some_ne_none _),
        oneSum_adj_inl_inr, oneSum_adj_inl_inr]; simp [starGraph_adj, hH_S_none]
    · rw [pendantSplitTo_oneSumInr, pendantSplitTo_inl_oneSumInr, Option.map_some,
        ((G₁.oneSum H_rest v₁ none).oneSum _ (Sum.inl v₁) none).adj_comm,
        oneSumInr_adj_iff, hH_S_some, oneSumInr_of_ne (Sum.inl v₁) (Option.some_ne_none _),
        oneSum_adj_inl_inr, oneSumInr_of_ne v₁ (Option.some_ne_none _)]
      simp only [reduceCtorEq, false_and, iff_false]; intro h; exact (hLS_mem h).1 j₁.2
    · rw [pendantSplitTo_oneSumInr, pendantSplitTo_oneSumInr, Option.map_some, Option.map_some,
        oneSumInr_adj_iff, oneSumInr_adj_iff, hH_S_some, starGraph_adj]
      simp only [reduceCtorEq, or_self, and_false, iff_false]
      intro h; exact absurd (hLS_mem h).1 (not_not.mpr j₁.2)

/-- **Braess sets on `k` pendant vertices**: if `G₁` is connected and `L` is any nonempty set of
`l = L.card` non-edges between the `k` pendant vertices of `S_{k+1}` such that `|E(G₁)|` exceeds
`(√(33 l² + 50 l + 17) - l - 1) / 8` when `l < k` or `(√(33 k² - 30 k + 1) - k - 1) / 8` when
`k ≤ l`, then attaching `L` inside `S_{k+1}` forms a Braess set in `G₁ ⊕ᵥ S_{k+1}`. -/
theorem isBraessSet_oneSum_starGraph {V₁ : Type*} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (k : ℕ) [Fintype G₁.edgeSet]
    (hG₁ : G₁.Connected) (L : Finset (Sym2 (Option (Fin k))))
    (hL_ne : L.Nonempty)
    (hL : ∀ e ∈ L, e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag)
    (hm : (if L.card < k then
        (Real.sqrt (33 * (L.card : ℝ) ^ 2 + 50 * (L.card : ℝ) + 17) - (L.card : ℝ) - 1) / 8
      else
        (Real.sqrt (33 * (k : ℝ) ^ 2 - 30 * (k : ℝ) + 1) - (k : ℝ) - 1) / 8) <
      (G₁.edgeFinset.card : ℝ)) :
    IsBraessSet (G₁.oneSum (starGraph (none : Option (Fin k))) v₁ none)
      (Sym2.map (oneSumInr v₁ none) '' (L : Set (Sym2 (Option (Fin k))))) := by
  classical
  by_cases hlk : L.card < k
  · simp only [hlk, ↓reduceIte] at hm
    let G := G₁.oneSum (starGraph (none : Option (Fin k))) v₁ none
    have hnon : ∀ e' ∈ Sym2.map (oneSumInr v₁ none) '' (L : Set (Sym2 (Option (Fin k)))),
        e' ∉ G.edgeSet ∧ ¬ e'.IsDiag := by
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨hmem, hdiag⟩ := hL e he
      induction e using Sym2.ind with
      | _ x y =>
        exact ⟨by simpa [G, mem_edgeSet, oneSumInr_adj_iff] using hmem,
          by simpa [Sym2.mk_isDiag_iff, oneSumInr_inj] using hdiag⟩
    refine ⟨hnon, ?_⟩
    let H : SimpleGraph (Fin k) :=
      { Adj := fun a b ↦ s(some a, some b) ∈ L
        symm := ⟨fun a b h ↦ by rwa [Sym2.eq_swap]⟩
        loopless := ⟨fun a h ↦ (hL s(some a, some a) h).2 (by simp)⟩ }
    let compOf : Sym2 (Option (Fin k)) → Option H.ConnectedComponent :=
      Sym2.lift ⟨fun x y ↦ match x, y with
        | some a, some b =>
          if H.connectedComponentMk a = H.connectedComponentMk b then
            some (H.connectedComponentMk a)
          else none
        | _, _ => none, fun x y ↦ by
        rcases x with _ | a <;> rcases y with _ | b <;> try rfl
        dsimp only; by_cases h : H.connectedComponentMk a = H.connectedComponentMk b
        · simp [h]
        · simp [h, Ne.symm h]⟩
    let L_S : Finset H.ConnectedComponent → Finset (Sym2 (Option (Fin k))) := fun S ↦
      L.filter (fun e ↦ ∀ c, compOf e = some c → c ∈ S)
    let L_c : H.ConnectedComponent → Finset (Sym2 (Option (Fin k))) := fun c ↦
      L.filter (fun e ↦ compOf e = some c)
    have hcomp_adj : ∀ {a b : Fin k}, s(some a, some b) ∈ L →
        H.connectedComponentMk a = H.connectedComponentMk b := fun h ↦
      ConnectedComponent.eq.mpr (Adj.reachable h)
    have hcomp_eq : ∀ {a b : Fin k}, s(some a, some b) ∈ L →
        compOf s(some a, some b) = some (H.connectedComponentMk a) := fun {a b} h ↦ by
      change (if H.connectedComponentMk a = H.connectedComponentMk b then
        some (H.connectedComponentMk a) else none) = _
      simp [hcomp_adj h]
    let G_of : Finset H.ConnectedComponent →
        SimpleGraph (OneSumVertex V₁ (Option (Fin k)) none) := fun S ↦
      G₁.oneSum (starGraph (none : Option (Fin k)) ⊔ fromEdgeSet (L_S S : Set _)) v₁ none
    have hG_empty : G_of ∅ = G := by
      have h0 : L_S ∅ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨a, _, _, rfl⟩ := starGraph_nonEdges_decomp hL (Finset.mem_filter.mp he).1
        simpa using (Finset.mem_filter.mp he).2 (H.connectedComponentMk a)
          (hcomp_eq (Finset.mem_filter.mp he).1)
      simp [G_of, h0, G]
    have hG_univ : G_of Finset.univ =
        G ⊔ fromEdgeSet (Sym2.map (oneSumInr v₁ none) '' (L : Set (Sym2 (Option (Fin k))))) := by
      have hu : L_S Finset.univ = L := by ext e; simp [L_S]
      rw [oneSum_sup_fromEdgeSet_inr]; dsimp only [G_of]; rw [hu]
    have hstep_ind : ∀ S : Finset H.ConnectedComponent,
        G.kemenyConstant ≤ (G_of S).kemenyConstant ∧
          ((∃ c ∈ S, (L_c c).Nonempty) → G.kemenyConstant < (G_of S).kemenyConstant) := by
      intro S
      induction S using Finset.induction with
      | empty =>
        rw [hG_empty]; exact ⟨le_rfl, fun ⟨_, hc, _⟩ ↦ absurd hc (Finset.notMem_empty _)⟩
      | @insert c S hcS ih =>
        by_cases hc_ne : (L_c c).Nonempty
        · have hLS_mem : ∀ {a b : Fin k},
              s(some a, some b) ∈ L_S S → a ∉ c.supp ∧ b ∉ c.supp ∧ H.Adj a b := by
            intro a b hab; rw [Finset.mem_filter] at hab
            have h1 := hab.2 (H.connectedComponentMk a) (hcomp_eq hab.1)
            exact ⟨fun ha ↦ hcS ((ConnectedComponent.mem_supp_iff _ _).mp ha ▸ h1),
              fun hb ↦ hcS ((by rwa [ConnectedComponent.mem_supp_iff,
                ← hcomp_adj hab.1] at hb) ▸ h1), hab.1⟩
          have hLS_non : ∀ e ∈ L_S S,
              e ∉ (starGraph (none : Option (Fin k))).edgeSet ∧ ¬ e.IsDiag := fun e he ↦
            hL e (Finset.mem_filter.mp he).1
          let L_rest := restrictNonEdges (fun j : Fin k ↦ j ∉ c.supp) (L_S S)
          let G_rest := G₁.oneSum
            (starGraph (none : Option {j : Fin k // j ∉ c.supp}) ⊔
              fromEdgeSet (L_rest : Set _)) v₁ none
          let _ : Fintype G_rest.edgeSet := Fintype.ofFinite G_rest.edgeSet
          have hG_rest_conn : G_rest.Connected := (connected_oneSum_iff _ _ _ _).mpr
            ⟨hG₁, connected_sup_fromEdgeSet _ (connected_starGraph none)⟩
          have hG₁_le_rest : G₁.edgeFinset.card ≤ G_rest.edgeFinset.card := by
            let incl : V₁ → OneSumVertex V₁ (Option {j : Fin k // j ∉ c.supp}) none := oneSumInl
            have hinj : Function.Injective (Sym2.map incl) :=
              Sym2.map.injective (oneSumInl_injective none)
            calc G₁.edgeFinset.card
                = (G₁.edgeFinset.image (Sym2.map incl)).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ G_rest.edgeFinset.card := Finset.card_le_card fun e he ↦ by
                  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
                  induction e₀ using Sym2.ind with
                  | _ x y =>
                    rw [mem_edgeFinset] at he₀ ⊢
                    change G_rest.Adj (oneSumInl x) (oneSumInl y)
                    exact (oneSumInl_adj_iff G₁ _ v₁ none x y).mpr he₀
          let φ := pendantComponentSplitIso G₁ v₁ H c (L_S S) hLS_mem hLS_non
          let L_c_sub := restrictNonEdges (fun j : Fin k ↦ j ∈ c.supp) (L_c c)
          have hL_c_sub_ne : L_c_sub.Nonempty := by
            obtain ⟨e, he⟩ := hc_ne; rw [Finset.mem_filter] at he
            obtain ⟨a, b, _, rfl⟩ := starGraph_nonEdges_decomp hL he.1
            have ha : a ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
              (Option.some.inj ((hcomp_eq he.1).symm.trans he.2))
            have hb : b ∈ c.supp := c.mem_supp_of_adj_mem_supp ha he.1
            exact ⟨s(some ⟨a, ha⟩, some ⟨b, hb⟩),
              (mem_restrictNonEdges_iff _ _ _).mpr (Finset.mem_filter.mpr he)⟩
          have hL_c_sub_non : ∀ e ∈ L_c_sub,
              e ∉ (starGraph (none : Option c.supp)).edgeSet ∧ ¬ e.IsDiag :=
            restrictNonEdges_nonEdges (fun j ↦ j ∈ c.supp) (Finset.filter_subset _ _) hL
          have hL_c_sub_le : L_c_sub.card ≤ L.card :=
            (restrictNonEdges_card_le _ _).trans (Finset.card_filter_le _ _)
          have hc_edges_eq : c.toSimpleGraph.edgeFinset.card = L_c_sub.card := by
            let injMap : c.supp → Option c.supp := fun x ↦ some x
            have hinj : Function.Injective (Sym2.map injMap) :=
              Sym2.map.injective fun _ _ h ↦ Option.some.inj h
            rw [← Finset.card_image_of_injective _ hinj]; congr 1; ext e
            simp only [Finset.mem_image, mem_edgeFinset]
            constructor
            · rintro ⟨e₀, he₀, rfl⟩
              induction e₀ using Sym2.ind with
              | _ a b =>
                have hadj : s(some a.1, some b.1) ∈ L := he₀
                rw [mem_restrictNonEdges_iff]
                change s(some a.1, some b.1) ∈ L_c c
                refine Finset.mem_filter.mpr ⟨hadj, ?_⟩
                rw [hcomp_eq hadj, (ConnectedComponent.mem_supp_iff c a.1).mp a.2]
            · intro he; rw [mem_restrictNonEdges_iff, Finset.mem_filter] at he
              obtain ⟨a, b, _, hab⟩ := starGraph_nonEdges_decomp hL he.1
              induction e using Sym2.ind with
              | _ x y =>
                rcases x with _ | x <;> rcases y with _ | y
                · simp at hab
                · simp at hab
                · simp at hab
                · exact ⟨s(x, y), he.1, rfl⟩
          have hc_vert_le : Fintype.card c.supp ≤ L_c_sub.card + 1 := by
            have hc_conn := ConnectedComponent.connected_toSimpleGraph c
            have h := hc_conn.card_vert_le_card_edgeSet_add_one
            have hnc : Nat.card ↑c.toSimpleGraph.edgeSet = L_c_sub.card := by
              rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hc_edges_eq]
            rw [hnc] at h; rwa [← Nat.card_eq_fintype_card]
          have hcase_c : (Fintype.card c.supp ≤ L_c_sub.card ∧
              (Real.sqrt (33 * (Fintype.card c.supp : ℝ) ^ 2 - 30 * (Fintype.card c.supp : ℝ) + 1) -
                (Fintype.card c.supp : ℝ) - 1) / 8 < (G_rest.edgeFinset.card : ℝ)) ∨
            (Fintype.card c.supp = L_c_sub.card + 1 ∧
              (Real.sqrt (33 * (L_c_sub.card : ℝ) ^ 2 + 50 * (L_c_sub.card : ℝ) + 17) -
                (L_c_sub.card : ℝ) - 1) / 8 < (G_rest.edgeFinset.card : ℝ)) := by
            have hm_le_rest : (G₁.edgeFinset.card : ℝ) ≤ (G_rest.edgeFinset.card : ℝ) :=
              Nat.cast_le.mpr hG₁_le_rest
            have hL_c_le_L : (L_c_sub.card : ℝ) ≤ (L.card : ℝ) := Nat.cast_le.mpr hL_c_sub_le
            have hmono_L_c := starBraess_threshold_lt_mono (Nat.cast_nonneg _) hL_c_le_L
            rcases eq_or_lt_of_le hc_vert_le with heq | hlt
            · exact Or.inr ⟨heq, lt_of_le_of_lt hmono_L_c (lt_of_lt_of_le hm hm_le_rest)⟩
            · refine Or.inl ⟨Nat.lt_succ_iff.mp hlt, ?_⟩
              have hk_le_L : (Fintype.card c.supp : ℝ) ≤ (L.card : ℝ) :=
                Nat.cast_le.mpr (le_trans (Nat.lt_succ_iff.mp hlt) hL_c_sub_le)
              linarith [starBraess_threshold_ge_le_lt (x := (Fintype.card c.supp : ℝ))
                (Nat.cast_nonneg _), starBraess_threshold_lt_mono (Nat.cast_nonneg _) hk_le_L]
          have hB_c := isBraessSet_oneSum_starGraph_fintype G_rest (.inl v₁) hG_rest_conn
            L_c_sub hL_c_sub_ne hL_c_sub_non hcase_c
          have hconn_os :
              (G_rest.oneSum (starGraph (none : Option c.supp)) (.inl v₁) none).Connected :=
            (connected_oneSum_iff _ _ _ _).mpr ⟨hG_rest_conn, connected_starGraph none⟩
          have himg_ins :
              (G_of S ⊔ fromEdgeSet (Sym2.map φ ''
                (Sym2.map (oneSumInr (.inl v₁) none) '' (L_c_sub : Set (Sym2 (Option c.supp)))))) =
                G_of (insert c S) := by
            have hset : Sym2.map φ ''
                (Sym2.map (oneSumInr (.inl v₁) none) '' (L_c_sub : Set (Sym2 (Option c.supp)))) =
                Sym2.map (oneSumInr v₁ none) '' (L_c c : Set (Sym2 (Option (Fin k)))) := by
              ext z; simp only [Set.mem_image, Finset.mem_coe]; constructor
              · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
                rw [mem_restrictNonEdges_iff] at he₀
                refine ⟨Sym2.map (Option.map Subtype.val) e₀, he₀, ?_⟩
                rw [Sym2.map_map, Sym2.map_map]; congr 1; ext x
                change oneSumInr v₁ none (Option.map Subtype.val x) =
                  pendantSplitTo v₁ c (oneSumInr (.inl v₁) none x)
                exact (pendantSplitTo_oneSumInr v₁ c x).symm
              · rintro ⟨e₀, he₀, rfl⟩
                have he₀' := Finset.mem_filter.mp he₀
                obtain ⟨a, b, _, rfl⟩ := starGraph_nonEdges_decomp hL he₀'.1
                have ha : a ∈ c.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
                  (Option.some.inj ((hcomp_eq he₀'.1).symm.trans he₀'.2))
                have hb : b ∈ c.supp := c.mem_supp_of_adj_mem_supp ha he₀'.1
                refine ⟨Sym2.map (oneSumInr (.inl v₁) none) s(some ⟨a, ha⟩, some ⟨b, hb⟩),
                  ⟨s(some ⟨a, ha⟩, some ⟨b, hb⟩),
                    (mem_restrictNonEdges_iff _ _ _).mpr he₀, rfl⟩, ?_⟩
                rw [Sym2.map_map, Sym2.map_mk, Function.comp_apply, Function.comp_apply]
                change s(pendantSplitTo v₁ c (oneSumInr (.inl v₁) none (some ⟨a, ha⟩)),
                  pendantSplitTo v₁ c (oneSumInr (.inl v₁) none (some ⟨b, hb⟩))) = _
                rw [pendantSplitTo_oneSumInr, pendantSplitTo_oneSumInr]; simp [Option.map_some]
            rw [hset]; dsimp only [G_of]
            rw [← oneSum_sup_fromEdgeSet_inr, sup_assoc, ← fromEdgeSet_union, ← Set.image_union,
              oneSum_sup_fromEdgeSet_inr]; congr 3; ext e
            simp only [Set.mem_union, Finset.mem_coe, L_S, L_c, Finset.mem_filter,
              Finset.mem_insert]
            constructor
            · rintro (⟨heL, hS⟩ | ⟨heL, hc⟩)
              · exact ⟨heL, fun d hd ↦ Or.inr (hS d hd)⟩
              · exact ⟨heL, fun d hd ↦ Or.inl (Option.some.inj (hc.symm.trans hd)).symm⟩
            · rintro ⟨heL, hmem⟩; by_cases hc : compOf e = some c
              · exact Or.inr ⟨heL, hc⟩
              · exact Or.inl ⟨heL, fun d hd ↦ (hmem d hd).elim (fun h ↦ absurd (h ▸ hd) hc) id⟩
          have hlt_step : (G_of S).kemenyConstant < (G_of (insert c S)).kemenyConstant := by
            have := (hB_c.map_iso φ hconn_os).kemenyConstant_lt; rwa [himg_ins] at this
          exact ⟨le_trans ih.1 hlt_step.le, fun _ ↦ lt_of_le_of_lt ih.1 hlt_step⟩
        · have hLS_eq : L_S (insert c S) = L_S S := by
            ext e; simp only [L_S, Finset.mem_filter, Finset.mem_insert]
            refine ⟨fun ⟨heL, h⟩ ↦ ⟨heL, fun d hd ↦ (h d hd).elim (fun h' ↦
              absurd ⟨e, Finset.mem_filter.mpr ⟨heL, h' ▸ hd⟩⟩ hc_ne) id⟩,
              fun ⟨heL, h⟩ ↦ ⟨heL, fun d hd ↦ Or.inr (h d hd)⟩⟩
          have hG_eq : G_of (insert c S) = G_of S := by dsimp only [G_of]; rw [hLS_eq]
          rw [hG_eq]; exact ⟨ih.1, fun ⟨d, hd, hne⟩ ↦
            (Finset.mem_insert.mp hd).elim (fun h ↦ absurd hne (h ▸ hc_ne))
              (fun h ↦ ih.2 ⟨d, h, hne⟩)⟩
    have huniv := (hstep_ind Finset.univ).2 (by
      obtain ⟨e, he⟩ := hL_ne
      obtain ⟨a, b, _, rfl⟩ := starGraph_nonEdges_decomp hL he
      exact ⟨H.connectedComponentMk a, Finset.mem_univ _,
        ⟨s(some a, some b), Finset.mem_filter.mpr ⟨he, hcomp_eq he⟩⟩⟩)
    rwa [hG_univ] at huniv
  · simp only [hlk, ↓reduceIte] at hm
    exact isBraessSet_oneSum_starGraph_of_le_or_eq_succ G₁ v₁ k hG₁ L hL_ne hL
      (Or.inl ⟨not_lt.mp hlk, hm⟩)

end PendantBraessTheorem

/-! ### 3. Pendant Triplets (`\bar G`, `\tilde G`, `\hat G`, `G^*`) -/

section PendantTripletDefs

/-- The pendant-triplet base graph `\bar G = G ⊕ᵥ S₄`, attaching three pendant vertices at `v`. -/
def pendantTripletBase {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph (OneSumVertex V (Option (Fin 3)) none) :=
  G.oneSum (starGraph (none : Option (Fin 3))) v none

/-- Definitional expansion of `Papers.arxiv_2108_01061.pendantTripletBase`. -/
theorem pendantTripletBase_def {V : Type*} (G : SimpleGraph V) (v : V) :
    pendantTripletBase G v = G.oneSum (starGraph (none : Option (Fin 3))) v none := rfl

/-- The one-edge pendant-triplet graph `\tilde G`, adding one edge between two pendants. -/
def pendantTripletOne {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph (OneSumVertex V (Option (Fin 3)) none) :=
  G.oneSum (starGraph (none : Option (Fin 3)) ⊔ fromEdgeSet {s(some 0, some 1)}) v none

/-- Definitional expansion of `Papers.arxiv_2108_01061.pendantTripletOne`. -/
theorem pendantTripletOne_def {V : Type*} (G : SimpleGraph V) (v : V) :
    pendantTripletOne G v =
      G.oneSum (starGraph (none : Option (Fin 3)) ⊔ fromEdgeSet {s(some 0, some 1)}) v none := rfl

/-- The two-edge pendant-triplet graph `\hat G`, adding two adjacent edges among the three
pendant vertices. -/
def pendantTripletTwo {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph (OneSumVertex V (Option (Fin 3)) none) :=
  G.oneSum
    (starGraph (none : Option (Fin 3)) ⊔ fromEdgeSet {s(some 0, some 1), s(some 1, some 2)})
    v none

/-- Definitional expansion of `Papers.arxiv_2108_01061.pendantTripletTwo`. -/
theorem pendantTripletTwo_def {V : Type*} (G : SimpleGraph V) (v : V) :
    pendantTripletTwo G v =
      G.oneSum
        (starGraph (none : Option (Fin 3)) ⊔ fromEdgeSet {s(some 0, some 1), s(some 1, some 2)})
        v none := rfl

/-- The complete pendant-triplet graph `G^* = G ⊕ᵥ K₄`, connecting all pairs among the three
pendant vertices. -/
def pendantTripletComplete {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph (OneSumVertex V (Option (Fin 3)) none) :=
  G.oneSum (⊤ : SimpleGraph (Option (Fin 3))) v none

/-- Definitional expansion of `Papers.arxiv_2108_01061.pendantTripletComplete`. -/
theorem pendantTripletComplete_def {V : Type*} (G : SimpleGraph V) (v : V) :
    pendantTripletComplete G v = G.oneSum (⊤ : SimpleGraph (Option (Fin 3))) v none := rfl

end PendantTripletDefs

section PendantTripletFormulas

private abbrev pendantOneRhs : SimpleGraph (Option (Fin 3)) :=
  starGraph (none : Option (Fin 3)) ⊔ fromEdgeSet {s(some 0, some 1)}

private abbrev pendantTwoRhs : SimpleGraph (Option (Fin 3)) :=
  starGraph (none : Option (Fin 3)) ⊔ fromEdgeSet {s(some 0, some 1), s(some 1, some 2)}

private lemma pendantTwoRhs_adj_iff (x y : Option (Fin 3)) :
    pendantTwoRhs.Adj x y ↔
      x ≠ y ∧ ¬ (x = some 0 ∧ y = some 2) ∧ ¬ (x = some 2 ∧ y = some 0) := by
  rcases x with _ | a <;> rcases y with _ | b
  · simp
  · fin_cases b <;> simp [sup_adj, fromEdgeSet_adj, starGraph_adj]
  · fin_cases a <;> simp [sup_adj, fromEdgeSet_adj, starGraph_adj]
  · fin_cases a <;> fin_cases b <;> simp [sup_adj, fromEdgeSet_adj, starGraph_adj]

private noncomputable def pendantOneIsoLollipop :
    pendantOneRhs ≃g (⊤ : SimpleGraph (Fin 3)).oneSum (pathGraph 2) 0 0 where
  toFun | none => .inl 0 | some 0 => .inl 1 | some 1 => .inl 2 | some 2 => .inr ⟨1, by decide⟩
  invFun
    | .inl 0 => none | .inl 1 => some 0 | .inl 2 => some 1
    | .inr ⟨0, h⟩ => absurd rfl h | .inr ⟨1, _⟩ => some 2
  left_inv := fun | none | some 0 | some 1 | some 2 => rfl
  right_inv := fun | .inl 0 | .inl 1 | .inl 2 | .inr ⟨1, _⟩ => rfl | .inr ⟨0, h⟩ => absurd rfl h
  map_rel_iff' {a b} := by
    rcases a with _ | a <;> rcases b with _ | b
    · simp
    · fin_cases b <;> simp [starGraph_adj, pathGraph_adj]
    · fin_cases a <;> simp [starGraph_adj, pathGraph_adj]
    · fin_cases a <;> fin_cases b <;> simp [sup_adj, fromEdgeSet_adj, starGraph_adj,
        oneSum_adj_inl_inl, oneSum_adj_inl_inr, oneSum_adj_inr_inl]

private def pendantTwoSwap02 : pendantTwoRhs ≃g pendantTwoRhs where
  toFun | none => none | some 0 => some 2 | some 1 => some 1 | some 2 => some 0
  invFun | none => none | some 0 => some 2 | some 1 => some 1 | some 2 => some 0
  left_inv := fun | none | some 0 | some 1 | some 2 => rfl
  right_inv := fun | none | some 0 | some 1 | some 2 => rfl
  map_rel_iff' {a b} := by
    rw [pendantTwoRhs_adj_iff, pendantTwoRhs_adj_iff]
    rcases a with _ | a <;> rcases b with _ | b <;>
      first | decide | (fin_cases a <;> decide) | (fin_cases b <;> decide) |
        (fin_cases a <;> fin_cases b <;> decide)

private def pendantTwoSwapNone1 : pendantTwoRhs ≃g pendantTwoRhs where
  toFun | none => some 1 | some 0 => some 0 | some 1 => none | some 2 => some 2
  invFun | none => some 1 | some 0 => some 0 | some 1 => none | some 2 => some 2
  left_inv := fun | none | some 0 | some 1 | some 2 => rfl
  right_inv := fun | none | some 0 | some 1 | some 2 => rfl
  map_rel_iff' {a b} := by
    rw [pendantTwoRhs_adj_iff, pendantTwoRhs_adj_iff]
    rcases a with _ | a <;> rcases b with _ | b <;>
      first | decide | (fin_cases a <;> decide) | (fin_cases b <;> decide) |
        (fin_cases a <;> fin_cases b <;> decide)

private lemma pendantTwoRhs_netCurrent (φ : Option (Fin 3) → ℝ) :
    (pendantTwoRhs.resistorNetwork 1).netCurrent φ none =
      (φ none - φ (some 0)) + (φ none - φ (some 1)) + (φ none - φ (some 2)) ∧
    (pendantTwoRhs.resistorNetwork 1).netCurrent φ (some 0) =
      (φ (some 0) - φ none) + (φ (some 0) - φ (some 1)) ∧
    (pendantTwoRhs.resistorNetwork 1).netCurrent φ (some 1) =
      (φ (some 1) - φ none) + (φ (some 1) - φ (some 0)) + (φ (some 1) - φ (some 2)) ∧
    (pendantTwoRhs.resistorNetwork 1).netCurrent φ (some 2) =
      (φ (some 2) - φ none) + (φ (some 2) - φ (some 1)) := by
  have hc : ∀ x y : Option (Fin 3),
      (pendantTwoRhs.resistorNetwork 1).conductance x y =
        if x ≠ y ∧ ¬ (x = some 0 ∧ y = some 2) ∧ ¬ (x = some 2 ∧ y = some 0) then 1 else 0 := by
    intro x y
    by_cases hadj : pendantTwoRhs.Adj x y
    · rw [resistorNetwork_conductance_of_adj one_pos hadj, inv_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd ((pendantTwoRhs_adj_iff x y).mp hadj) h)]
    · rw [resistorNetwork_conductance_of_not_adj 1 hadj,
        ite_eq_right_iff.mpr (fun h ↦ absurd ((pendantTwoRhs_adj_iff x y).mpr h) hadj)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [ResistorNetwork.netCurrent_apply, Fintype.sum_option, Fin.sum_univ_three]
    simp only [hc, ne_eq, reduceCtorEq, Option.some.injEq, not_false_eq_true, not_true_eq_false,
      and_true, and_false, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

private lemma pendantTwoRhs_effectiveResistance_values :
    pendantTwoRhs.effectiveResistance 1 none (some 1) = 1 / 2 ∧
      pendantTwoRhs.effectiveResistance 1 none (some 0) = 5 / 8 ∧
      pendantTwoRhs.effectiveResistance 1 (some 0) (some 2) = 1 := by
  have hcheck : ∀ {s t : Option (Fin 3)} (φ : Option (Fin 3) → ℝ),
      (pendantTwoRhs.resistorNetwork 1).netCurrent φ none = unitDemand s t none →
      (pendantTwoRhs.resistorNetwork 1).netCurrent φ (some 0) = unitDemand s t (some 0) →
      (pendantTwoRhs.resistorNetwork 1).netCurrent φ (some 1) = unitDemand s t (some 1) →
      (pendantTwoRhs.resistorNetwork 1).netCurrent φ (some 2) = unitDemand s t (some 2) →
      pendantTwoRhs.effectiveResistance 1 s t = φ s - φ t := by
    intro s t φ h0 h1 h2 h3
    have hpot : (pendantTwoRhs.resistorNetwork 1).IsUnitPotential s t φ := by
      rintro (_ | i); · exact h0
      · fin_cases i <;> assumption
    rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hpot]
  let φ₁ : Option (Fin 3) → ℝ := fun
    | none => 1 / 2 | some 0 => 1 / 4 | some 1 => 0 | some 2 => 1 / 4
  let φ₂ : Option (Fin 3) → ℝ := fun
    | none => 5 / 8 | some 0 => 0 | some 1 => 3 / 8 | some 2 => 1 / 2
  let φ₃ : Option (Fin 3) → ℝ := fun
    | none => 1 / 2 | some 0 => 1 | some 1 => 1 / 2 | some 2 => 0
  obtain ⟨hn, h0, h1, h2⟩ := pendantTwoRhs_netCurrent φ₁
  obtain ⟨hn', h0', h1', h2'⟩ := pendantTwoRhs_netCurrent φ₂
  obtain ⟨hn'', h0'', h1'', h2''⟩ := pendantTwoRhs_netCurrent φ₃
  refine ⟨?_, ?_, ?_⟩
  · rw [hcheck φ₁ (by rw [hn]; simp [φ₁, unitDemand_def]; norm_num)
      (by rw [h0]; simp [φ₁, unitDemand_def]; norm_num)
      (by rw [h1]; simp [φ₁, unitDemand_def]; norm_num)
      (by rw [h2]; simp [φ₁, unitDemand_def]; norm_num)]; norm_num [φ₁]
  · rw [hcheck φ₂ (by rw [hn']; simp [φ₂, unitDemand_def]; norm_num)
      (by rw [h0']; simp [φ₂, unitDemand_def]; norm_num)
      (by rw [h1']; simp [φ₂, unitDemand_def]; norm_num)
      (by rw [h2']; simp [φ₂, unitDemand_def]; norm_num)]; norm_num [φ₂]
  · rw [hcheck φ₃ (by rw [hn'']; simp [φ₃, unitDemand_def]; norm_num)
      (by rw [h0'']; simp [φ₃, unitDemand_def]; norm_num)
      (by rw [h1'']; simp [φ₃, unitDemand_def]; norm_num)
      (by rw [h2'']; simp [φ₃, unitDemand_def]; norm_num)]; norm_num [φ₃]

private lemma pendantTwoRhs_kemeny_and_moment :
    pendantTwoRhs.Connected ∧ pendantTwoRhs.edgeFinset.card = 5 ∧
      pendantTwoRhs.moment none = 4 ∧ pendantTwoRhs.kemenyConstant = 47 / 20 := by
  classical
  let _ : DecidableRel pendantTwoRhs.Adj :=
    fun x y ↦ decidable_of_iff _ (pendantTwoRhs_adj_iff x y).symm
  have hconn : pendantTwoRhs.Connected := connected_sup_fromEdgeSet _ (connected_starGraph none)
  have hedge : pendantTwoRhs.edgeFinset.card = 5 := by
    have hL : ∀ e ∈ ({s(some 0, some 1), s(some 1, some 2)} : Finset (Sym2 (Option (Fin 3)))),
        e ∉ (starGraph (none : Option (Fin 3))).edgeSet ∧ ¬ e.IsDiag := fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he' <;>
        [skip; rw [Finset.mem_singleton.mp he']] <;> simp [mem_edgeSet, starGraph_adj]
    have hc := card_edgeFinset_sup_fromEdgeSet (starGraph (none : Option (Fin 3)))
      {s(some 0, some 1), s(some 1, some 2)} hL
    rw [card_edgeFinset_eq_ncard_pendant, Finset.coe_insert, Finset.coe_singleton] at hc
    rw [card_edgeFinset_eq_ncard_pendant, hc, card_edgeFinset_starGraph_option, Fintype.card_fin]
    decide
  obtain ⟨r_n1, r_n0, r_02⟩ := pendantTwoRhs_effectiveResistance_values
  have r_n2 : pendantTwoRhs.effectiveResistance 1 none (some 2) = 5 / 8 := by
    simpa [pendantTwoSwap02] using
      (effectiveResistance_map_iso pendantTwoSwap02 1 none (some 0)).trans r_n0
  have r_10 : pendantTwoRhs.effectiveResistance 1 (some 1) (some 0) = 5 / 8 := by
    simpa [pendantTwoSwapNone1] using
      (effectiveResistance_map_iso pendantTwoSwapNone1 1 none (some 0)).trans r_n0
  have hsymm : ∀ x y, pendantTwoRhs.effectiveResistance 1 x y =
      pendantTwoRhs.effectiveResistance 1 y x := fun x y ↦ by
    rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
      ← effectiveResistance_def]
  have hself : ∀ x, pendantTwoRhs.effectiveResistance 1 x x = 0 := fun x ↦ by
    rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_self]
  have hdeg : (pendantTwoRhs.degree none : ℝ) = 3 ∧ (pendantTwoRhs.degree (some 0) : ℝ) = 2 ∧
      (pendantTwoRhs.degree (some 1) : ℝ) = 3 ∧ (pendantTwoRhs.degree (some 2) : ℝ) = 2 := by
    have hd : ∀ x : Option (Fin 3), (pendantTwoRhs.degree x : ℝ) =
        ∑ y : Option (Fin 3), if pendantTwoRhs.Adj x y then (1 : ℝ) else 0 := fun x ↦ by
      rw [degree_eq_sum_if_adj]
    simp only [hd, Fintype.sum_option, Fin.sum_univ_three, pendantTwoRhs_adj_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hmom_n : pendantTwoRhs.moment none = 4 := by
    rw [moment_eq_sum_degree, Fintype.sum_option, Fin.sum_univ_three, hself none,
      hsymm (some 0) none, hsymm (some 1) none, hsymm (some 2) none, r_n0, r_n1, r_n2,
      hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2]; norm_num
  have hmom_1 : pendantTwoRhs.moment (some 1) = 4 := by
    simpa [pendantTwoSwapNone1, hmom_n] using Iso.moment_eq pendantTwoSwapNone1 none
  have hmom_0 : pendantTwoRhs.moment (some 0) = 23 / 4 := by
    rw [moment_eq_sum_degree, Fintype.sum_option, Fin.sum_univ_three, r_n0, hself (some 0), r_10,
      hsymm (some 2) (some 0), r_02, hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2]; norm_num
  have hmom_2 : pendantTwoRhs.moment (some 2) = 23 / 4 := by
    simpa [pendantTwoSwap02, hmom_0] using Iso.moment_eq pendantTwoSwap02 (some 0)
  have hK : pendantTwoRhs.kemenyConstant = 47 / 20 := by
    rw [kemenyConstant_eq_sum_degree_mul_moment hconn, Fintype.sum_option, Fin.sum_univ_three,
      hedge, hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2, hmom_n, hmom_0, hmom_1, hmom_2]; norm_num
  exact ⟨hconn, hedge, hmom_n, hK⟩

private def completeOptionFinThreeIsoFinFour :
    (⊤ : SimpleGraph (Option (Fin 3))) ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun | none => 0 | some i => i.succ
  invFun | 0 => none | 1 => some 0 | 2 => some 1 | 3 => some 2
  left_inv := fun | none | some 0 | some 1 | some 2 => rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    rcases a with _ | a <;> rcases b with _ | b <;>
      first | decide | (fin_cases a <;> decide) | (fin_cases b <;> decide) |
        (fin_cases a <;> fin_cases b <;> decide)

/-- Kemeny's constant of the pendant-triplet base graph `\bar G = G ⊕ᵥ S₄`. -/
theorem kemenyConstant_pendantTripletBase {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected) :
    (pendantTripletBase G v).kemenyConstant =
      (2 * (G.edgeFinset.card : ℝ) * G.kemenyConstant + 6 * G.moment v +
        6 * (G.edgeFinset.card : ℝ) + 15) /
        (2 * (G.edgeFinset.card : ℝ) + 6) := by
  rw [pendantTripletBase_def, kemenyConstant_oneSum_starGraph G v 3 hG (by omega)]
  push_cast; have h1 : 2 * (G.edgeFinset.card : ℝ) + 6 ≠ 0 := by positivity
  have h2 : (G.edgeFinset.card : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Kemeny's constant of the one-edge pendant-triplet graph `\tilde G`. -/
theorem kemenyConstant_pendantTripletOne {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected) :
    (pendantTripletOne G v).kemenyConstant =
      (6 * (G.edgeFinset.card : ℝ) * G.kemenyConstant + 24 * G.moment v +
        22 * (G.edgeFinset.card : ℝ) + 61) /
        (6 * (G.edgeFinset.card : ℝ) + 24) := by
  classical
  have hlol := lollipop_oneSum_witness
  have h1_conn : pendantOneRhs.Connected := connected_sup_fromEdgeSet _ (connected_starGraph none)
  have hK_1 : pendantOneRhs.kemenyConstant = 61 / 24 := by
    rw [← Iso.kemenyConstant_eq pendantOneIsoLollipop h1_conn]; exact hlol.2.1
  have hm_1 : pendantOneRhs.moment none = 11 / 3 := by
    have h := Iso.moment_eq pendantOneIsoLollipop none
    change ((⊤ : SimpleGraph (Fin 3)).oneSum (pathGraph 2) 0 0).moment (.inl 0) =
      pendantOneRhs.moment none at h; rw [← h]; exact hlol.2.2
  have he_1 : pendantOneRhs.edgeFinset.card = 4 := by
    have hL : ∀ e ∈ ({s(some 0, some 1)} : Finset (Sym2 (Option (Fin 3)))),
        e ∉ (starGraph (none : Option (Fin 3))).edgeSet ∧ ¬ e.IsDiag := fun e he ↦ by
      rw [Finset.mem_singleton.mp he]; simp [mem_edgeSet, starGraph_adj]
    have hc := card_edgeFinset_sup_fromEdgeSet (starGraph (none : Option (Fin 3)))
      {s(some 0, some 1)} hL
    have hs : (starGraph (none : Option (Fin 3))).edgeFinset.card = 3 := by
      rw [card_edgeFinset_starGraph_option, Fintype.card_fin]
    rw [card_edgeFinset_eq_ncard_pendant, Finset.coe_singleton] at hc
    rw [card_edgeFinset_eq_ncard_pendant, hc, hs, Finset.card_singleton]
  rw [pendantTripletOne_def,
    kemenyConstant_oneSum G pendantOneRhs v none hG h1_conn (by rw [he_1]; omega),
    he_1, hK_1, hm_1]
  push_cast; have h1 : 6 * (G.edgeFinset.card : ℝ) + 24 ≠ 0 := by positivity
  have h2 : (G.edgeFinset.card : ℝ) + 4 ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Kemeny's constant of the two-edge pendant-triplet graph `\hat G`. -/
theorem kemenyConstant_pendantTripletTwo {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected) :
    (pendantTripletTwo G v).kemenyConstant =
      (4 * (G.edgeFinset.card : ℝ) * G.kemenyConstant + 20 * G.moment v +
        16 * (G.edgeFinset.card : ℝ) + 47) /
        (4 * (G.edgeFinset.card : ℝ) + 20) := by
  classical
  obtain ⟨h2_conn, he_2, hm_2, hK_2⟩ := pendantTwoRhs_kemeny_and_moment
  rw [pendantTripletTwo_def,
    kemenyConstant_oneSum G pendantTwoRhs v none hG h2_conn (by rw [he_2]; omega),
    he_2, hK_2, hm_2]
  push_cast; have h1 : 4 * (G.edgeFinset.card : ℝ) + 20 ≠ 0 := by positivity
  have h2 : (G.edgeFinset.card : ℝ) + 5 ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Kemeny's constant of the complete pendant-triplet graph `G^* = G ⊕ᵥ K₄`. -/
theorem kemenyConstant_pendantTripletComplete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected) :
    (pendantTripletComplete G v).kemenyConstant =
      (2 * (G.edgeFinset.card : ℝ) * G.kemenyConstant + 12 * G.moment v +
        9 * (G.edgeFinset.card : ℝ) + 27) /
        (2 * (G.edgeFinset.card : ℝ) + 12) := by
  classical
  let K4 := (⊤ : SimpleGraph (Option (Fin 3)))
  have hK4_conn : K4.Connected := connected_top
  have hK_4 : K4.kemenyConstant = 9 / 4 := by
    rw [← Iso.kemenyConstant_eq completeOptionFinThreeIsoFinFour hK4_conn,
      kemenyConstant_top (by decide : 1 ≤ 4)]; norm_num
  have hm_4 : K4.moment none = 9 / 2 := by
    have h := Iso.moment_eq completeOptionFinThreeIsoFinFour none
    change (⊤ : SimpleGraph (Fin 4)).moment 0 = K4.moment none at h
    rw [← h, moment_top (0 : Fin 4)]; norm_num
  have he_4 : K4.edgeFinset.card = 6 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_option, Fintype.card_fin]; decide
  rw [pendantTripletComplete_def,
    kemenyConstant_oneSum G K4 v none hG hK4_conn (by rw [he_4]; omega), he_4, hK_4, hm_4]
  push_cast; have h1 : 2 * (G.edgeFinset.card : ℝ) + 12 ≠ 0 := by positivity
  have h2 : (G.edgeFinset.card : ℝ) + 6 ≠ 0 := by positivity
  field_simp [h1, h2]; ring

end PendantTripletFormulas

/-! ### 4. Pendant Triplet Comparisons and Sharpness Witnesses -/

section PendantTripletComparisons

private lemma one_half_le_moment_sub_of_edge_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (hm : 1 ≤ G.edgeFinset.card) (v : V) :
    (1 / 2 : ℝ) ≤ G.moment v - G.kemenyConstant := by
  have : Nontrivial V := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hm
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨x, y, G.ne_of_adj (G.mem_edgeFinset.mp he)⟩⟩
  exact one_half_le_moment_sub_kemenyConstant hG v

/-- If `G` is connected with `|E(G)| ≥ 4`, then `K(\tilde G) < K(\hat G)`. -/
theorem kemenyConstant_pendantTripletOne_lt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected)
    (hm : 4 ≤ G.edgeFinset.card) :
    (pendantTripletOne G v).kemenyConstant < (pendantTripletTwo G v).kemenyConstant := by
  have hdiff := one_half_le_moment_sub_of_edge_pos hG (by omega) v
  have hm4 : (4 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
  rw [kemenyConstant_pendantTripletOne G v hG, kemenyConstant_pendantTripletTwo G v hG,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- If `G` is connected with `|E(G)| ≥ 2`, then `K(\hat G) < K(G^*)`. -/
theorem kemenyConstant_pendantTripletTwo_lt_complete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected)
    (hm : 2 ≤ G.edgeFinset.card) :
    (pendantTripletTwo G v).kemenyConstant < (pendantTripletComplete G v).kemenyConstant := by
  have hdiff := one_half_le_moment_sub_of_edge_pos hG (by omega) v
  have hm2 : (2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
  rw [kemenyConstant_pendantTripletTwo G v hG, kemenyConstant_pendantTripletComplete G v hG,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- If `G` is connected with `|E(G)| ≥ 4`, then `K(\tilde G) < K(G^*)`. -/
theorem kemenyConstant_pendantTripletOne_lt_complete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected)
    (hm : 4 ≤ G.edgeFinset.card) :
    (pendantTripletOne G v).kemenyConstant < (pendantTripletComplete G v).kemenyConstant :=
  lt_trans (kemenyConstant_pendantTripletOne_lt_two G v hG hm)
    (kemenyConstant_pendantTripletTwo_lt_complete G v hG (by omega))

/-- If `G` is connected with `|E(G)| ≥ 1`, then `K(\bar G) < K(\hat G)`. -/
theorem kemenyConstant_pendantTripletBase_lt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected)
    (hm : 1 ≤ G.edgeFinset.card) :
    (pendantTripletBase G v).kemenyConstant < (pendantTripletTwo G v).kemenyConstant := by
  have hdiff := one_half_le_moment_sub_of_edge_pos hG hm v
  have hm1 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
  rw [kemenyConstant_pendantTripletBase G v hG, kemenyConstant_pendantTripletTwo G v hG,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma connected_iso_pathGraph_two_of_card_edgeFinset_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (hm : G.edgeFinset.card = 1) :
    Nonempty (G ≃g pathGraph 2) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
  induction e using Sym2.ind with
  | _ x y =>
    have hxy_adj : G.Adj x y := G.mem_edgeFinset.mp he
    have hxy_ne : x ≠ y := G.ne_of_adj hxy_adj
    have hcard_ge : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy_ne⟩
    have hcard_le : Fintype.card V ≤ 2 := by
      have h := hG.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hm] at h; exact h
    have huniv : ({x, y} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy_ne, le_antisymm hcard_le hcard_ge])
    have hall : ∀ z : V, z = x ∨ z = y := fun z ↦ by
      simpa using (huniv ▸ Finset.mem_univ z : z ∈ ({x, y} : Finset V))
    refine ⟨
      { toFun := fun z ↦ if z = x then 0 else 1
        invFun := fun i ↦ match i with | 0 => x | 1 => y
        left_inv := fun z ↦ by rcases hall z with rfl | rfl <;> simp [hxy_ne.symm]
        right_inv := fun i ↦ by fin_cases i <;> simp [hxy_ne.symm]
        map_rel_iff' := fun {a b} ↦ by
          rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
            simp [hxy_ne.symm, hxy_adj, hxy_adj.symm, pathGraph_adj] }⟩

/-- If `G` is connected with `|E(G)| ≥ 1`, then `K(\bar G) ≤ K(G^*)`, with equality if and only if
`G` is isomorphic to `P₂`. -/
theorem kemenyConstant_pendantTripletBase_le_complete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype G.edgeSet] (hG : G.Connected)
    (hm : 1 ≤ G.edgeFinset.card) :
    (pendantTripletBase G v).kemenyConstant ≤ (pendantTripletComplete G v).kemenyConstant ∧
      ((pendantTripletBase G v).kemenyConstant = (pendantTripletComplete G v).kemenyConstant ↔
        Nonempty (G ≃g pathGraph 2)) := by
  have hdiff := one_half_le_moment_sub_of_edge_pos hG hm v
  have hm1 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
  have hle : (pendantTripletBase G v).kemenyConstant ≤
      (pendantTripletComplete G v).kemenyConstant := by
    rw [kemenyConstant_pendantTripletBase G v hG, kemenyConstant_pendantTripletComplete G v hG,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · rw [kemenyConstant_pendantTripletBase G v hG, kemenyConstant_pendantTripletComplete G v hG,
      div_eq_div_iff (by positivity) (by positivity)] at heq
    have hm_le : G.edgeFinset.card ≤ 1 := by
      exact_mod_cast (by nlinarith : (G.edgeFinset.card : ℝ) ≤ 1)
    exact connected_iso_pathGraph_two_of_card_edgeFinset_eq_one hG (by omega)
  · have hK_G : G.kemenyConstant = 1 / 2 := by
      rw [Iso.kemenyConstant_eq φ.symm (connected_pathGraph.mpr (by decide)),
        kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
    have hm_G : G.moment v = 1 := by
      have h := Iso.moment_eq φ v; rw [← h, moment_pathGraph (φ v)]
      rcases (by omega : (φ v).val = 0 ∨ (φ v).val = 1) with h0 | h1 <;>
        [simp [h0]; simp [h1]] <;> norm_num
    have he_G : G.edgeFinset.card = 1 := by rw [φ.card_edgeFinset_eq]; decide
    rw [kemenyConstant_pendantTripletBase G v hG, kemenyConstant_pendantTripletComplete G v hG,
      he_G, hK_G, hm_G]; norm_num

/-- Sharpness counterexample for `|E(G)| = 3`: attaching the pendant triplet to the center `0` of
the star `S₄` (`|E(S₄)| = 3`) satisfies `K(\hat S₄) < K(\tilde S₄)`. -/
theorem starGraph_four_pendantTriplet_counterexample :
    (starGraph (0 : Fin 4)).edgeFinset.card = 3 ∧
      (pendantTripletTwo (starGraph (0 : Fin 4)) 0).kemenyConstant <
        (pendantTripletOne (starGraph (0 : Fin 4)) 0).kemenyConstant := by
  have he : (starGraph (0 : Fin 4)).edgeFinset.card = 3 := by
    have ht := (isTree_starGraph (0 : Fin 4)).card_edgeFinset; rw [Fintype.card_fin] at ht; omega
  have hw := kemenyConstant_starGraph_fin_four_witness
  rw [kemenyConstant_pendantTripletTwo _ _ (connected_starGraph 0),
    kemenyConstant_pendantTripletOne _ _ (connected_starGraph 0), he, hw.1, hw.2.1]
  exact ⟨he, by norm_num⟩

/-- Sharpness counterexample for `|E(G)| = 1`: attaching the pendant triplet to `P₂` (`|E(P₂)| = 1`)
satisfies `K(P₂^*) < K(\hat P₂)`. -/
theorem pathGraph_two_pendantTriplet_counterexample :
    (pathGraph 2).edgeFinset.card = 1 ∧
      (pendantTripletComplete (pathGraph 2) 0).kemenyConstant <
        (pendantTripletTwo (pathGraph 2) 0).kemenyConstant := by
  have hP2_conn : (pathGraph 2).Connected := connected_pathGraph.mpr (by decide)
  have he : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hK : (pathGraph 2).kemenyConstant = 1 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
  have hm : (pathGraph 2).moment 0 = 1 := by rw [moment_pathGraph (0 : Fin 2)]; norm_num
  rw [kemenyConstant_pendantTripletComplete _ _ hP2_conn,
    kemenyConstant_pendantTripletTwo _ _ hP2_conn, he, hK, hm]; exact ⟨he, by norm_num⟩

/-- Exact pendant-triplet chain on `P₂`: `K(\bar P₂) = K(P₂^*) < K(\hat P₂) < K(\tilde P₂)`. -/
theorem pathGraph_two_pendantTriplet_chain_witness :
    (pendantTripletBase (pathGraph 2) 0).kemenyConstant =
        (pendantTripletComplete (pathGraph 2) 0).kemenyConstant ∧
      (pendantTripletComplete (pathGraph 2) 0).kemenyConstant <
        (pendantTripletTwo (pathGraph 2) 0).kemenyConstant ∧
      (pendantTripletTwo (pathGraph 2) 0).kemenyConstant <
        (pendantTripletOne (pathGraph 2) 0).kemenyConstant := by
  have hP2_conn : (pathGraph 2).Connected := connected_pathGraph.mpr (by decide)
  have he : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hK : (pathGraph 2).kemenyConstant = 1 / 2 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 2)]; norm_num
  have hm : (pathGraph 2).moment 0 = 1 := by rw [moment_pathGraph (0 : Fin 2)]; norm_num
  rw [kemenyConstant_pendantTripletBase _ _ hP2_conn,
    kemenyConstant_pendantTripletComplete _ _ hP2_conn,
    kemenyConstant_pendantTripletTwo _ _ hP2_conn,
    kemenyConstant_pendantTripletOne _ _ hP2_conn, he, hK, hm]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

end PendantTripletComparisons

end Papers.arxiv_2108_01061

end
