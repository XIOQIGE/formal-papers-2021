module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08003.TripodDecomposition

import Mathlib.Tactic.FinCases

/-!
# Reducing the Queue Number of Planar Graphs to `42`

This module formalizes Section 5 (`sec:main`) of Bekos, Gronemann, and Raftopoulou,
*On the Queue Number of Planar Graphs* (`arXiv:2106.08003`), proving Lemmas `lem:reduce_1`,
`lem:reduce_2`, and the main theorem `thm:main`: every finite planar graph has queue number at most
`42`, unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2106_08003.branchRank`: the intra-bag-layer vertex rank ordering the three
  vertical paths of each tripod bag with `firstBranch` placed first (`0`), followed by
  `firstBranch + 1` (`1`) and `firstBranch + 2` (`2`).
* `Papers.arxiv_2106_08003.tripodLayoutOrder`: the refined vertex ordering `hPartitionOrder`
  combining the BFS layering, `stackLayoutOrder D.T`, and `branchRank D`.

## Main results

* `Papers.arxiv_2106_08003.lemma_reduce_one`: Lemma `lem:reduce_1` (`main.tex:598-609`) — no
  three intra-bag inter-layer edges `(E.2)` form a `3`-rainbow in `tripodLayoutOrder D`.
* `Papers.arxiv_2106_08003.lemma_reduce_two`: Lemma `lem:reduce_2` (`main.tex:613-646`) — the
  inter-bag edges `(E.3)`–`(E.5)` do not form a `40`-rainbow in `tripodLayoutOrder D`.
* `Papers.arxiv_2106_08003.hasQueueNumberLe_42_of_isWagnerPlanar`,
  `Papers.arxiv_2106_08003.queueNumber_le_42_of_isWagnerPlanar`,
  `Papers.arxiv_2106_08003.hasQueueNumberLe_42_of_isTopologicallyPlanar`,
  `Papers.arxiv_2106_08003.queueNumber_le_42_of_isTopologicallyPlanar`,
  `Papers.arxiv_2106_08003.hasQueueNumberLe_42_of_isKuratowskiPlanar`, and
  `Papers.arxiv_2106_08003.queueNumber_le_42_of_isKuratowskiPlanar`: Theorem `thm:main`
  (`main.tex:650-652`) — every finite planar graph has queue number at most `42`.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

universe u

section BranchRank

/-- Intra-bag-layer vertex rank placing the selected first vertical path
`D.firstBranch (D.P.part v)` at rank `0`, followed cyclically by `firstBranch + 1` (`1`) and
`firstBranch + 2` (`2`). -/
def branchRank {V : Type u} {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) (v : V) : ℕ :=
  ((D.branch v - D.firstBranch (D.P.part v)) : Fin 3).val

/-- Every vertex has `branchRank D v < 3`. -/
theorem branchRank_lt_three {V : Type u} {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) (v : V) : branchRank D v < 3 :=
  ((D.branch v - D.firstBranch (D.P.part v)) : Fin 3).isLt

private lemma fin3_eq_add_of_sub_val {b f k : Fin 3} (h : (b - f).val = k.val) : b = f + k := by
  revert h; fin_cases b <;> fin_cases f <;> fin_cases k <;> decide

/-- Recovering `D.branch v` from `branchRank D v`. -/
theorem branch_eq_firstBranch_add {V : Type u} {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) (v : V) (k : Fin 3) (h : branchRank D v = k.val) :
    D.branch v = D.firstBranch (D.P.part v) + k :=
  fin3_eq_add_of_sub_val h

/-- `branchRank D` is injective on every bag-layer intersection `A_x ∩ V_d`. -/
theorem branchRank_inj {V : Type u} {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) {u v : V}
    (hp : D.P.part u = D.P.part v)
    (hl : (bfsLayering H root).layer u = (bfsLayering H root).layer v)
    (hr : branchRank D u = branchRank D v) : u = v := by
  have hsub : D.branch u - D.firstBranch (D.P.part u) =
      D.branch v - D.firstBranch (D.P.part u) := by
    rw [branchRank, branchRank, ← hp] at hr
    exact Fin.ext hr
  exact D.branch_inj hp hl (sub_left_inj.mp hsub)

/-- The refined linear vertex ordering of `H` induced by `D : TripodDecomposition H root`,
combining `bfsLayering H root`, `stackLayoutOrder D.T`, and `branchRank D`. -/
noncomputable def tripodLayoutOrder {V : Type u} [Fintype V] {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) : V → ℕ :=
  hPartitionOrder D.P (bfsLayering H root) (stackLayoutOrder D.T) (branchRank D)

end BranchRank

section ReduceOne

/-- **Lemma `lem:reduce_1` (`main.tex:598-609`)**:
In the refined layout `tripodLayoutOrder D` of a planar tripod decomposition `D`, no three
intra-bag inter-layer edges `(E.2)` form a `3`-rainbow. -/
theorem lemma_reduce_one {V : Type u} [Fintype V] {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) :
    HasNoRainbow (interLayerIntraBagGraph D.P (bfsLayering H root)) (tripodLayoutOrder D) 3 := by
  rintro ⟨u, v, hadj, hu, hv, huv⟩
  have hπ := stackLayoutOrder_injective D.T
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have hnest01 := interLayerIntraBag_nest_same_bag_and_layers hπ (hadj 0) (hadj 1)
    (hu h01) (huv 1 1) (hv h01)
  have hnest02 := interLayerIntraBag_nest_same_bag_and_layers hπ (hadj 0) (hadj 2)
    (hu h02) (huv 2 2) (hv h02)
  set x := D.P.part (u 0)
  have hpu0 : D.P.part (u 0) = x := rfl
  have hpu1 : D.P.part (u 1) = x := hnest01.1.symm
  have hpu2 : D.P.part (u 2) = x := hnest02.1.symm
  have hpv0 : D.P.part (v 0) = x := (hadj 0).2.2.symm
  have hpv1 : D.P.part (v 1) = x := (hadj 1).2.2.symm.trans hpu1
  have hpv2 : D.P.part (v 2) = x := (hadj 2).2.2.symm.trans hpu2
  have hlu01 : (bfsLayering H root).layer (u 0) = (bfsLayering H root).layer (u 1) := hnest01.2.1
  have hlu02 : (bfsLayering H root).layer (u 0) = (bfsLayering H root).layer (u 2) := hnest02.2.1
  have hlv01 : (bfsLayering H root).layer (v 0) = (bfsLayering H root).layer (v 1) := hnest01.2.2.1
  have hlv02 : (bfsLayering H root).layer (v 0) = (bfsLayering H root).layer (v 2) := hnest02.2.2.1
  have hstep : (bfsLayering H root).layer (u 0) + 1 = (bfsLayering H root).layer (v 0) :=
    hnest01.2.2.2
  have hru01 : branchRank D (u 0) < branchRank D (u 1) :=
    rank_lt_of_hPartitionOrder_lt hπ hlu01 (hpu0.trans hpu1.symm) (hu h01)
  have hru12 : branchRank D (u 1) < branchRank D (u 2) :=
    rank_lt_of_hPartitionOrder_lt hπ (hlu01.symm.trans hlu02) (hpu1.trans hpu2.symm) (hu h12)
  have hrv21 : branchRank D (v 2) < branchRank D (v 1) :=
    rank_lt_of_hPartitionOrder_lt hπ (hlv02.symm.trans hlv01) (hpv2.trans hpv1.symm) (hv h12)
  have hrv10 : branchRank D (v 1) < branchRank D (v 0) :=
    rank_lt_of_hPartitionOrder_lt hπ hlv01.symm (hpv1.trans hpv0.symm) (hv h01)
  have hru2_lt := branchRank_lt_three D (u 2)
  have hrv0_lt := branchRank_lt_three D (v 0)
  have hru0_eq : branchRank D (u 0) = 0 := by omega
  have hru2_eq : branchRank D (u 2) = 2 := by omega
  have hrv2_eq : branchRank D (v 2) = 0 := by omega
  have hrv0_eq : branchRank D (v 0) = 2 := by omega
  have hbu0 : D.branch (u 0) = D.firstBranch x := by
    have := branch_eq_firstBranch_add D (u 0) 0 hru0_eq; simpa [hpu0] using this
  have hbu2 : D.branch (u 2) = D.firstBranch x + 2 := by
    have := branch_eq_firstBranch_add D (u 2) 2 hru2_eq; simpa [hpu2] using this
  have hbv2 : D.branch (v 2) = D.firstBranch x := by
    have := branch_eq_firstBranch_add D (v 2) 0 hrv2_eq; simpa [hpv2] using this
  have hbv0 : D.branch (v 0) = D.firstBranch x + 2 := by
    have := branch_eq_firstBranch_add D (v 0) 2 hrv0_eq; simpa [hpv0] using this
  have hne_st : D.firstBranch x ≠ D.firstBranch x + 2 := by
    generalize D.firstBranch x = f; fin_cases f <;> decide
  exact D.no_crossing x (D.firstBranch x) (D.firstBranch x + 2) hne_st
    hpu0 hbu0 hpv2 hbv2 hpu2 hbu2 hpv0 hbv0
    (hlv02.symm.trans hstep.symm) hlu02.symm hstep.symm
    ⟨(hadj 0).1, (hadj 2).1⟩

end ReduceOne

section ReduceTwo

/-- Unified contradiction core for `lem:reduce_2` covering all three inter-bag categories
`(E.3)`, `(E.4)`, and `(E.5)` on binding queues `c ∈ {2, 3}`. -/
private lemma no_three_rainbow_binding_core {V : Type u} [Fintype V] {H : SimpleGraph V}
    {root : V} (D : TripodDecomposition H root) {c : Fin 5} (hc : c = 2 ∨ c = 3)
    {a b : Fin 3 → V}
    (hadj : ∀ i : Fin 3, H.Adj (a i) (b i))
    (hq : ∀ i : Fin 3, (stackQueuePages D.T c).Adj (D.P.part (a i)) (D.P.part (b i)))
    (hbag_lt : ∀ i : Fin 3,
      stackLayoutOrder D.T (D.P.part (a i)) < stackLayoutOrder D.T (D.P.part (b i)))
    (hsame : (∀ i : Fin 3, D.P.part (a i) = D.P.part (a 0)) ∨
      (∀ i : Fin 3, D.P.part (b i) = D.P.part (b 0)))
    (ha_lay : ∀ i : Fin 3, (bfsLayering H root).layer (a i) = (bfsLayering H root).layer (a 0))
    (ha_ord : StrictMono (fun i : Fin 3 ↦ tripodLayoutOrder D (a i)))
    (hb_bag_anti : ∀ ⦃i j : Fin 3⦄, i < j →
      stackLayoutOrder D.T (D.P.part (b j)) ≤ stackLayoutOrder D.T (D.P.part (b i))) :
    False := by
  have hπ := stackLayoutOrder_injective D.T
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  -- Step 1: all `a i` share a single bag `x`.
  have ha_bag : ∀ i : Fin 3, D.P.part (a i) = D.P.part (a 0) := by
    rcases hsame with ha | hb
    · exact ha
    · intro i
      have hq_c : c = 2 ∨ c = 3 ∨ c = 4 := by rcases hc with rfl | rfl <;> tauto
      exact unique_prev_neighbor_binding D.T hq_c (hb i ▸ hq i) (hq 0) (hb i ▸ hbag_lt i)
        (hbag_lt 0)
  -- Step 2: `a 0, a 1, a 2` take branch ranks `0, 1, 2`, so `x = Sum.inr xu` is an interior tripod.
  have hr01 : branchRank D (a 0) < branchRank D (a 1) :=
    rank_lt_of_hPartitionOrder_lt hπ (ha_lay 1).symm (ha_bag 1).symm (ha_ord h01)
  have hr12 : branchRank D (a 1) < branchRank D (a 2) :=
    rank_lt_of_hPartitionOrder_lt hπ ((ha_lay 1).trans (ha_lay 2).symm)
      ((ha_bag 1).trans (ha_bag 2).symm) (ha_ord h12)
  have hr2_lt := branchRank_lt_three D (a 2)
  have hr0 : branchRank D (a 0) = 0 := by omega
  have hr1 : branchRank D (a 1) = 1 := by omega
  have hr2 : branchRank D (a 2) = 2 := by omega
  have hxu_ex : ∃ xu : StackNode D.T, D.P.part (a 0) = Sum.inr xu := by
    cases hx : D.P.part (a 0) with
    | inl s =>
      have heq := D.outer_singleton s hx ((ha_bag 1).trans hx)
      rw [heq] at hr01; exact (lt_irrefl _ hr01).elim
    | inr xu => exact ⟨xu, rfl⟩
  obtain ⟨xu, hxu⟩ := hxu_ex
  have ha_part : ∀ i : Fin 3, D.P.part (a i) = Sum.inr xu := fun i ↦ (ha_bag i).trans hxu
  have hba0 : D.branch (a 0) = D.firstBranch (Sum.inr xu) := by
    have := branch_eq_firstBranch_add D (a 0) 0 hr0; simpa [ha_part 0] using this
  have hba1 : D.branch (a 1) = D.firstBranch (Sum.inr xu) + 1 := by
    have := branch_eq_firstBranch_add D (a 1) 1 hr1; simpa [ha_part 1] using this
  have hba2 : D.branch (a 2) = D.firstBranch (Sum.inr xu) + 2 := by
    have := branch_eq_firstBranch_add D (a 2) 2 hr2; simpa [ha_part 2] using this
  have hcov_br : ∀ br : Fin 3, ∃ i : Fin 3, D.branch (a i) = br := fun br ↦ by
    have : br = D.firstBranch (Sum.inr xu) ∨ br = D.firstBranch (Sum.inr xu) + 1 ∨
        br = D.firstBranch (Sum.inr xu) + 2 := by
      generalize D.firstBranch (Sum.inr xu) = f; fin_cases f <;> fin_cases br <;> decide
    rcases this with rfl | rfl | rfl
    · exact ⟨0, hba0⟩
    · exact ⟨1, hba1⟩
    · exact ⟨2, hba2⟩
  -- Step 3: extract `y i : StackNode D.T` at level `j + 1` with `Sum.inr xu` in role `role`.
  let j := stackLevel D.T (Sum.inr xu)
  let role : Fin 2 := if c = 2 then 0 else 1
  let s_role : Fin 3 := if role = 0 then 0 else 1
  have hle_lv : ∀ {u v : StackVert D.T}, stackLayoutLt D.T u v →
      stackLevel D.T u ≤ stackLevel D.T v := fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega
  have hy_spec : ∀ i : Fin 3, ∃ yi : StackNode D.T,
      D.P.part (b i) = Sum.inr yi ∧ stackLevel D.T (Sum.inr yi) = j + 1 ∧
      nodeCompFace D.T yi ∈ type3FacesAt D.T j ∧
      Sum.inr xu = faceRoleVert D.T j (nodeCompFace D.T yi) s_role := by
    intro i
    have hqi := hq i
    have hlti := hbag_lt i
    rw [ha_part i] at hqi hlti
    have hbind : isBindingQueue D.T s_role (Sum.inr xu) (D.P.part (b i)) := by
      rcases hc with rfl | rfl
      · simpa [role, s_role, stackQueuePages_two_adj] using hqi
      · simpa [role, s_role, stackQueuePages_three_adj] using hqi
    have hfwd : ∃ yi : StackNode D.T, D.P.part (b i) = Sum.inr yi ∧
        Sum.inr xu = faceRoleVert D.T (stackLevel D.T (Sum.inr yi) - 1)
          (nodeCompFace D.T yi) s_role := by
      rcases hbind.2 with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · have := hle_lv ((stackLayoutOrder_lt_iff D.T _ _).mp hlti); omega
    obtain ⟨yi, hyi, hrole_i⟩ := hfwd
    have hmem := (memTriple_faceVerts_iff_faceRoleVert D.T (nodeCompFace_mem_faces D.T yi) _).mpr
      ⟨s_role, hrole_i⟩
    have hspec := (type3FacesAt_level_spec D.T _ _ (nodeCompFace_mem_faces D.T yi)).1
    have hju : j = stackLevel D.T (Sum.inr yi) - 1 := by
      rcases hmem with h | h | h <;> dsimp only [j] <;> rw [h]
      · exact hspec.1
      · exact hspec.2.1
      · exact hspec.2.2
    have hge1 : 1 ≤ stackLevel D.T (Sum.inr yi) :=
      (type3FacesAt_level_spec D.T 0 .here (by simp [type3FacesAt_zero])).2 yi trivial |>.2
    have hmf : nodeCompFace D.T yi ∈ type3FacesAt D.T j := by
      rw [hju]; exact nodeCompFace_mem_faces D.T yi
    exact ⟨yi, hyi, by omega, hmf, hju ▸ hrole_i⟩
  choose y hy_part hy_lv hp_mem hrole using hy_spec
  let p : Fin 3 → FacePos D.T := fun i ↦ nodeCompFace D.T (y i)
  -- Step 4: `p 2 ≤ p 1 ≤ p 0` in `type3FaceLt D.T j`, not all equal by `(P.6)`.
  have hp_le : ∀ ⦃i k : Fin 3⦄, i < k → p k = p i ∨ type3FaceLt D.T j (p k) (p i) := by
    intro i k hik
    have hle_ord := hb_bag_anti hik
    rw [hy_part k, hy_part i] at hle_ord
    rcases lt_or_eq_of_le hle_ord with hlt | heq
    · rw [stackLayoutOrder_lt_iff] at hlt
      rcases hlt with hlv | ⟨_, hface | ⟨hfeq, _⟩⟩
      · rw [hy_lv k, hy_lv i] at hlv; omega
      · have hj' : stackLevel D.T (Sum.inr (y k)) - 1 = j := by rw [hy_lv k]; omega
        rw [hj'] at hface; exact Or.inr hface
      · exact Or.inl hfeq
    · have hyeq : y k = y i := Sum.inr.inj (hπ heq)
      exact Or.inl (congrArg (nodeCompFace D.T) hyeq)
  have hnot_all_eq : ¬ (p 0 = p 1 ∧ p 1 = p 2) := by
    rintro ⟨h01_p, h12_p⟩
    have hmem0 : memTriple (Sum.inr xu) (faceVerts D.T (p 0)) :=
      (memTriple_faceVerts_iff_faceRoleVert D.T (hp_mem 0) _).mpr ⟨s_role, hrole 0⟩
    obtain ⟨br, hmiss⟩ := D.component_misses_branch xu (p 0) (hp_mem 0) hmem0
    obtain ⟨i, hi_br⟩ := hcov_br br
    have hpi : p i = p 0 := by
      fin_cases i
      · rfl
      · exact h01_p.symm
      · exact (h01_p.trans h12_p).symm
    exact hmiss (b i) (a i) (y i) (ha_part i) hi_br (hy_part i) hpi (hadj i)
  have hp20_lt : type3FaceLt D.T j (p 2) (p 0) := by
    rcases hp_le h01 with h10 | h10 <;> rcases hp_le h12 with h21 | h21
    · exact (hnot_all_eq ⟨h10.symm, h21.symm⟩).elim
    · rwa [← h10]
    · rwa [h21]
    · exact type3FaceLt_trans D.T h21 h10
  -- Step 5: by `lemma_at_most_two`, every `p i` equals `p 2` or `p 0`.
  have hp_in_two : ∀ i : Fin 3, p i = p 2 ∨ p i = p 0 := by
    have h2_lem := lemma_at_most_two D.T (Sum.inr xu)
    have h_ex2 : ∃ q₁ q₂ : FacePos D.T, ∀ i : Fin 3, p i = q₁ ∨ p i = q₂ := by
      rcases hc with rfl | rfl
      · obtain ⟨q₁, q₂, hq12⟩ := h2_lem.1
        refine ⟨q₁, q₂, fun i ↦ hq12 (p i) ⟨hp_mem i, y i, rfl, ?_, ?_⟩⟩
        · have := hq i; rwa [ha_part i, hy_part i] at this
        · have := hbag_lt i; rwa [ha_part i, hy_part i] at this
      · obtain ⟨q₁, q₂, hq12⟩ := h2_lem.2.1
        refine ⟨q₁, q₂, fun i ↦ hq12 (p i) ⟨hp_mem i, y i, rfl, ?_, ?_⟩⟩
        · have := hq i; rwa [ha_part i, hy_part i] at this
        · have := hbag_lt i; rwa [ha_part i, hy_part i] at this
    obtain ⟨q₁, q₂, hq12⟩ := h_ex2
    have hne20 : p 2 ≠ p 0 := fun h ↦ type3FaceLt_irrefl D.T j (p 0) (h ▸ hp20_lt)
    intro i
    rcases hq12 2 with h2 | h2 <;> rcases hq12 0 with h0 | h0 <;> rcases hq12 i with hi | hi
    · exact (hne20 (h2.trans h0.symm)).elim
    · exact (hne20 (h2.trans h0.symm)).elim
    · exact Or.inl (hi.trans h2.symm)
    · exact Or.inr (hi.trans h0.symm)
    · exact Or.inr (hi.trans h0.symm)
    · exact Or.inl (hi.trans h2.symm)
    · exact (hne20 (h2.trans h0.symm)).elim
    · exact (hne20 (h2.trans h0.symm)).elim
  -- Step 6: apply Properties `(P.11)`–`(P.12)` to `(p 2, p 0)` and contradict `H.Adj (a 0) (b 0)`.
  have hcov_all : ∀ br : Fin 3, ∃ (v w : V) (z : StackNode D.T),
      D.P.part w = Sum.inr xu ∧ D.branch w = br ∧ D.P.part v = Sum.inr z ∧
      (nodeCompFace D.T z = p 2 ∨ nodeCompFace D.T z = p 0) ∧ H.Adj w v := fun br ↦ by
    obtain ⟨i, hi_br⟩ := hcov_br br
    exact ⟨b i, a i, y i, ha_part i, hi_br, hy_part i, hp_in_two i, hadj i⟩
  exact D.property_P11_P12 xu role (p 2) (p 0) (hp_mem 2) (hp_mem 0) hp20_lt (hrole 2) (hrole 0)
    hcov_all (b 0) (a 0) (y 0) (ha_part 0) hba0 (hy_part 0) rfl (hadj 0)

private lemma intraLayerInterBagSlice_binding_hasNoRainbow {V : Type u} [Fintype V]
    {H : SimpleGraph V} {root : V} (D : TripodDecomposition H root) {c : Fin 5}
    (hc : c = 2 ∨ c = 3) :
    HasNoRainbow (intraLayerInterBagSlice D.P (bfsLayering H root) (stackQueuePages D.T c))
      (tripodLayoutOrder D) 3 := by
  rintro ⟨u, v, hR⟩
  have hπ := stackLayoutOrder_injective D.T
  have ⟨hlay, hbag_lt, hsame, _⟩ := intraLayerInterBagSlice_rainbow_bags D.width_three hπ
    (stackQueuePages_isQueuePage D.T c) (by decide) hR
  exact no_three_rainbow_binding_core D hc (fun i ↦ (hR.1 i).1) (fun i ↦ (hR.1 i).2.2) hbag_lt
    hsame (fun i ↦ (hlay i).1) hR.2.1 fun i j hij ↦
      bag_le_of_hPartitionOrder_lt hπ ((hlay j).2.trans (hlay i).2.symm) (hR.2.2.1 hij)

private lemma forwardInterLayerInterBagSlice_binding_hasNoRainbow {V : Type u} [Fintype V]
    {H : SimpleGraph V} {root : V} (D : TripodDecomposition H root) {c : Fin 5}
    (hc : c = 2 ∨ c = 3) :
    HasNoRainbow (forwardInterLayerInterBagSlice D.P (bfsLayering H root)
      (stackLayoutOrder D.T) (stackQueuePages D.T c)) (tripodLayoutOrder D) 3 := by
  rintro ⟨u, v, hR⟩
  have hπ := stackLayoutOrder_injective D.T
  have ⟨hlay, hbag_lt, hsame, _⟩ := forwardInterLayerInterBagSlice_rainbow_bags D.width_three hπ
    (stackQueuePages_isQueuePage D.T c) (by decide) hR
  exact no_three_rainbow_binding_core D hc (fun i ↦ (hR.1 i).1) (fun i ↦ (hR.1 i).2.1) hbag_lt
    hsame (fun i ↦ (hlay i).1) hR.2.1 fun i j hij ↦
      bag_le_of_hPartitionOrder_lt hπ ((hlay j).2.trans (hlay i).2.symm) (hR.2.2.1 hij)

private lemma backwardInterLayerInterBagSlice_binding_hasNoRainbow {V : Type u} [Fintype V]
    {H : SimpleGraph V} {root : V} (D : TripodDecomposition H root) {c : Fin 5}
    (hc : c = 2 ∨ c = 3) :
    HasNoRainbow (backwardInterLayerInterBagSlice D.P (bfsLayering H root)
      (stackLayoutOrder D.T) (stackQueuePages D.T c)) (tripodLayoutOrder D) 3 := by
  rintro ⟨u, v, hR⟩
  have hπ := stackLayoutOrder_injective D.T
  have ⟨hlay, hbag_lt, hsame, _⟩ := backwardInterLayerInterBagSlice_rainbow_bags D.width_three hπ
    (stackQueuePages_isQueuePage D.T c) (by decide) hR
  have hrev_same : (∀ i : Fin 3, D.P.part (v (Fin.rev i)) = D.P.part (v (Fin.rev 0))) ∨
      (∀ i : Fin 3, D.P.part (u (Fin.rev i)) = D.P.part (u (Fin.rev 0))) := by
    rcases hsame with hu | hv
    · exact Or.inr fun i ↦ (hu (Fin.rev i)).trans (hu (Fin.rev 0)).symm
    · exact Or.inl fun i ↦ (hv (Fin.rev i)).trans (hv (Fin.rev 0)).symm
  exact no_three_rainbow_binding_core D hc
    (a := fun i ↦ v (Fin.rev i)) (b := fun i ↦ u (Fin.rev i))
    (fun i ↦ (hR.1 (Fin.rev i)).1.symm)
    (fun i ↦ (hR.1 (Fin.rev i)).2.1.symm)
    (fun i ↦ hbag_lt (Fin.rev i))
    hrev_same
    (fun i ↦ (hlay (Fin.rev i)).2.trans (hlay (Fin.rev 0)).2.symm)
    (fun i j hij ↦ hR.2.2.1 (Fin.rev_lt_rev.mpr hij))
    fun i j hij ↦ bag_le_of_hPartitionOrder_lt hπ
      ((hlay (Fin.rev j)).1.trans (hlay (Fin.rev i)).1.symm) (hR.2.1 (Fin.rev_lt_rev.mpr hij))

/-- Combined `lem:reduce_2` and `42`-queue bound for a graph carrying a `TripodDecomposition`. -/
theorem lemma_reduce_two_and_hasQueueNumberLe_42 {V : Type u} [Fintype V] {H : SimpleGraph V}
    {root : V} (D : TripodDecomposition H root) :
    HasNoRainbow (interBagGraph D.P) (tripodLayoutOrder D) 40 ∧ H.HasQueueNumberLe 42 :=
  hasQueueNumberLe_42_of_rainbow_bounds D.P (bfsLayering H root) D.width_three
    (stackLayoutOrder_injective D.T) (stackQueuePages_isQueuePage D.T)
    (stackGraph_le_iSup_stackQueuePages D.T) (fun _ _ ↦ branchRank_inj D)
    (lemma_reduce_one D)
    (fun _ hc ↦ intraLayerInterBagSlice_binding_hasNoRainbow D hc)
    (fun _ hc ↦ forwardInterLayerInterBagSlice_binding_hasNoRainbow D hc)
    (fun _ hc ↦ backwardInterLayerInterBagSlice_binding_hasNoRainbow D hc)

/-- **Lemma `lem:reduce_2` (`main.tex:613-646`)**:
In the refined layout `tripodLayoutOrder D` of a planar tripod decomposition `D`, the inter-bag
edges `(E.3)`–`(E.5)` do not form a `40`-rainbow (they partition into `39` queue pages). -/
theorem lemma_reduce_two {V : Type u} [Fintype V] {H : SimpleGraph V} {root : V}
    (D : TripodDecomposition H root) :
    HasNoRainbow (interBagGraph D.P) (tripodLayoutOrder D) 40 :=
  (lemma_reduce_two_and_hasQueueNumberLe_42 D).1

end ReduceTwo

section MainTheorem

private lemma hasQueueNumberLe_of_le {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hle : G ≤ H) (hH : H.HasQueueNumberLe k) : G.HasQueueNumberLe k := by
  obtain ⟨π, hπ, Q, hQ, hcov⟩ := hH
  exact ⟨π, hπ, Q, hQ, hle.trans hcov⟩

/-- **Theorem `thm:main` (`main.tex:650-652`), Wagner-planarity form**:
Every finite Wagner-planar graph admits a `42`-queue layout. -/
theorem hasQueueNumberLe_42_of_isWagnerPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) : G.HasQueueNumberLe 42 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  by_cases h4 : 4 ≤ Nat.card V
  · obtain ⟨H, M, hGH, h2, hHW, htri⟩ := exists_fullTriangulation_of_isWagnerPlanar hW h4
    have hcard_pos : 0 < Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [← Nat.card_eq_fintype_card]; omega) v₀
    have hconn := h2.connected (by decide)
    obtain ⟨p⟩ := hconn v₀ w₀
    cases p with
    | nil => exact (hw₀ rfl).elim
    | @cons _ u₀ _ hadj _ =>
      let d₀ : H.Dart := ⟨(v₀, u₀), hadj⟩
      obtain ⟨D⟩ := exists_tripodDecomposition M h2 hHW htri d₀
      exact hasQueueNumberLe_of_le hGH (lemma_reduce_two_and_hasQueueNumberLe_42 D).2
  · exact (hasQueueNumberLe_one_of_card_le_three G (by omega)).mono_queue (by decide)

/-- **Theorem `thm:main` (`main.tex:650-652`), Wagner-planarity `queueNumber` form**:
Every finite Wagner-planar graph has queue number at most `42`. -/
theorem queueNumber_le_42_of_isWagnerPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) : queueNumber G ≤ 42 :=
  queueNumber_le_of_hasQueueNumberLe (hasQueueNumberLe_42_of_isWagnerPlanar hW)

/-- **Theorem `thm:main` (`main.tex:650-652`), topological-planarity form**:
Every finite topologically planar graph admits a `42`-queue layout. -/
theorem hasQueueNumberLe_42_of_isTopologicallyPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) : G.HasQueueNumberLe 42 :=
  hasQueueNumberLe_42_of_isWagnerPlanar
    ((isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hP).isWagnerPlanar

/-- **Theorem `thm:main` (`main.tex:650-652`), topological-planarity `queueNumber` form**:
Every finite topologically planar graph has queue number at most `42`. -/
theorem queueNumber_le_42_of_isTopologicallyPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) : queueNumber G ≤ 42 :=
  queueNumber_le_of_hasQueueNumberLe (hasQueueNumberLe_42_of_isTopologicallyPlanar hP)

/-- **Theorem `thm:main` (`main.tex:650-652`), Kuratowski-planarity form**:
Every finite Kuratowski-planar graph admits a `42`-queue layout. -/
theorem hasQueueNumberLe_42_of_isKuratowskiPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hK : G.IsKuratowskiPlanar) : G.HasQueueNumberLe 42 :=
  hasQueueNumberLe_42_of_isWagnerPlanar hK.isWagnerPlanar

/-- **Theorem `thm:main` (`main.tex:650-652`), Kuratowski-planarity `queueNumber` form**:
Every finite Kuratowski-planar graph has queue number at most `42`. -/
theorem queueNumber_le_42_of_isKuratowskiPlanar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hK : G.IsKuratowskiPlanar) : queueNumber G ≤ 42 :=
  queueNumber_le_of_hasQueueNumberLe (hasQueueNumberLe_42_of_isKuratowskiPlanar hK)

/-- Joint non-vacuity witness: `completeGraph (Fin 4)` is a non-degenerate finite `2`-connected
topologically planar, Kuratowski-planar, and Wagner-planar full plane triangulation admitting a
`TripodDecomposition`, and satisfies `HasQueueNumberLe 42` via `lemma_reduce_one` and
`lemma_reduce_two`. -/
theorem witness_completeGraph_fin4_tripodDecomposition :
    (completeGraph (Fin 4)).IsTopologicallyPlanar ∧
    (completeGraph (Fin 4)).IsWagnerPlanar ∧
    Nonempty (TripodDecomposition (completeGraph (Fin 4)) (0 : Fin 4)) ∧
    (completeGraph (Fin 4)).HasQueueNumberLe 42 := by
  obtain ⟨M⟩ := exists_planarMap_completeGraph_fin4
  have h2 : (completeGraph (Fin 4)).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    refine ⟨by decide, fun w ↦ ?_⟩
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 4)) w
    have : Nonempty ({w}ᶜ : Set (Fin 4)) := ⟨⟨x, hx⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · rw [hab]
    · exact Adj.reachable (fun h ↦ hab (Subtype.ext h))
  have hW : (completeGraph (Fin 4)).IsWagnerPlanar :=
    M.isWagnerPlanar (h2.connected (by decide)).preconnected
  have hP : (completeGraph (Fin 4)).IsTopologicallyPlanar :=
    (isTopologicallyPlanar_iff_isKuratowskiPlanar _).mpr hW.isKuratowskiPlanar
  have htri : ∀ d : (completeGraph (Fin 4)).Dart, (M.facePerm ^ 3) d = d := by
    intro d
    by_contra hne3
    obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d
    have hm4 : 4 ≤ m := by
      by_contra hlt; have hm_eq : m = 3 := by omega
      subst hm_eq; exact hne3 hper
    have hne02 : d.fst ≠ ((M.facePerm ^ 2) d).fst := fun heq ↦ by
      have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ := hc_inj (by simpa using heq)
      have : (0 : ℕ) = 2 := congrArg Fin.val hEq; omega
    have hne13 : (M.facePerm d).fst ≠ ((M.facePerm ^ 3) d).fst := fun heq ↦ by
      have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ := hc_inj (by simpa using heq)
      have : (1 : ℕ) = 3 := congrArg Fin.val hEq; omega
    exact M.not_adj_of_face_quad h2 hne3 hne02 hne13
  let d₀ : (completeGraph (Fin 4)).Dart := ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩
  exact ⟨hP, hW, exists_tripodDecomposition M h2 hW htri d₀,
    hasQueueNumberLe_42_of_isWagnerPlanar hW⟩

/-- Non-degenerate topological-planarity witness on the `5`-vertex maximal planar graph
`triangularDipyramidGraph`. -/
example : triangularDipyramidGraph.IsTopologicallyPlanar ∧
    queueNumber triangularDipyramidGraph ≤ 42 := by
  have hP : triangularDipyramidGraph.IsTopologicallyPlanar :=
    (isTopologicallyPlanar_iff_isKuratowskiPlanar _).mpr isKuratowskiPlanar_triangularDipyramidGraph
  exact ⟨hP, queueNumber_le_42_of_isTopologicallyPlanar hP⟩

end MainTheorem

end Papers.arxiv_2106_08003
