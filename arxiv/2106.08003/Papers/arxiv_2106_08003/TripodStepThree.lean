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

public import Papers.arxiv_2106_08003.TripodStepHelpers

import Mathlib.Tactic.FinCases

/-!
# Three-Arc Sperner Tripod Step and Unified Recursive Decomposition Step

This module completes the single-step geometry of the planar tripod decomposition in Section 4.3
(`sec:planar-refine`) of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar Graphs*
(`arXiv:2106.08003`):

* `Papers.arxiv_2106_08003.tripodStep_threeArc`: the `3`-arc Sperner decomposition step when
  all three boundary arcs `U 0, U 1, U 2` are nonempty, constructing up to `3` pairwise-disjoint
  vertical BFS paths satisfying Property `(P.8)` (`no_crossing_edges_of_tripod`) and up to `3`
  strictly smaller child `RegionState`s via `3` sequential slits and `3` sequential chord splits.
* `Papers.arxiv_2106_08003.tripodStep`: unified single-step theorem handling every `RegionState`
  (`1`, `2`, or `3` nonempty boundary arcs) by dispatching to `tripodStep_twoArc` (up to cyclic
  rotation) or `tripodStep_threeArc`.

## Main results

* `Papers.arxiv_2106_08003.tripodStep_threeArc`
* `Papers.arxiv_2106_08003.tripodStep`
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

/-! ### Stage 2: Three Sequential Slits Producing the `3`-Arc Split Map `E₃` -/

/-- Output of the `3` sequential slits along `D.PW 0`, `D.PW 1`, `D.PW 2`: an `EmbedMap E₃` whose
outer face is decomposed into the `3` nonempty sector arcs `Arc₀₁ ++ (Arc₁₂ ++ Arc₂₀)` bounded by
the lifted rainbow triangle `f₀_3`. -/
private structure ThreeSlitData {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) where
  D : RainbowData R
  E₃ : EmbedMap hBFS
  Arc₀₁ : List E₃.G.Dart
  Arc₁₂ : List E₃.G.Dart
  Arc₂₀ : List E₃.G.Dart
  hArc₀₁_pos : 0 < Arc₀₁.length
  hArc₁₂_pos : 0 < Arc₁₂.length
  hArc₂₀_pos : 0 < Arc₂₀.length
  hE₃_L : E₃.L = Arc₀₁ ++ (Arc₁₂ ++ Arc₂₀)
  hE₃_dc : innerDartCount E₃.M E₃.d_out = innerDartCount R.E.M R.E.d_out
  hE₃_in : ∀ v, v ∈ E₃.innerVerts ↔
    v ∈ R.E.innerVerts ∧ v ∉ D.P_V 0 ∧ v ∉ D.P_V 1 ∧ v ∉ D.P_V 2
  f₀_3 : E₃.G.Dart
  hf₀_3_in : ¬ E₃.M.SameFace E₃.d_out f₀_3
  hd01_fst : (Arc₀₁[0]'hArc₀₁_pos).fst = f₀_3.snd
  hd12_fst : (Arc₁₂[0]'hArc₁₂_pos).fst = f₀_3.fst
  hd20_fst : (Arc₂₀[0]'hArc₂₀_pos).fst = ((E₃.M.facePerm ^ 2) f₀_3).fst
  hf0_φ : E₃.φ f₀_3.fst = D.y 1
  hf0_snd_φ : E₃.φ f₀_3.snd = D.y 0
  hf2_φ : E₃.φ ((E₃.M.facePerm ^ 2) f₀_3).fst = D.y 2
  hrot0 : (D.y 1 :: Arc₀₁.map (fun d ↦ E₃.φ d.fst)).drop ((D.P_V 0).length + 1) ++
      (D.y 1 :: Arc₀₁.map (fun d ↦ E₃.φ d.fst)).take ((D.P_V 0).length + 1) =
      (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1 + 1) ++ (D.P_V 1 ++ (D.P_V 0).reverse)
  hrot1 : (D.y 2 :: Arc₁₂.map (fun d ↦ E₃.φ d.fst)).drop ((D.P_V 1).length + 1) ++
      (D.y 2 :: Arc₁₂.map (fun d ↦ E₃.φ d.fst)).take ((D.P_V 1).length + 1) =
      (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2 + 1) ++ (D.P_V 2 ++ (D.P_V 1).reverse)
  hrot2 : (D.y 0 :: Arc₂₀.map (fun d ↦ E₃.φ d.fst)).drop ((D.P_V 2).length + 1) ++
      (D.y 0 :: Arc₂₀.map (fun d ↦ E₃.φ d.fst)).take ((D.P_V 2).length + 1) =
      (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++ (D.P_V 0 ++ (D.P_V 2).reverse)

private lemma map_dropLast_eq {α β : Type*} (f : α → β) (l : List α) :
    l.dropLast.map f = (l.map f).dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.map_take, List.length_map]

private lemma map_proj_list_eq {A B' C V : Type u} (f : A → B') (h : C → B') (g : B' → V)
    (l₁ : List A) (l₂ : List C) (hlen : l₁.length = l₂.length)
    (hget : ∀ (i : ℕ) (hi : i < l₂.length), f (l₁[i]'(hlen.symm ▸ hi)) = h (l₂[i]'hi)) :
    l₁.map (fun x ↦ g (f x)) = l₂.map (fun y ↦ g (h y)) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map]
    exact congrArg g (hget i (by simpa using hi2))

/-- Intermediate state after the first slit along `D.PW 0`. -/
private structure OneSlitData {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) where
  D : RainbowData R
  E₁ : EmbedMap hBFS
  M₁₂ : List E₁.G.Dart
  M₂₀ : List E₁.G.Dart
  M₀₁ : List E₁.G.Dart
  hM₁₂_pos : 0 < M₁₂.length
  hM₂₀_pos : 0 < M₂₀.length
  hM₀₁_pos : 0 < M₀₁.length
  b₁_1 : E₁.G.Dart
  b₂_1 : E₁.G.Dart
  hsf_b1 : E₁.M.SameFace E₁.d_out b₁_1
  hsf_b2 : E₁.M.SameFace E₁.d_out b₂_1
  hcyc1 : IsFaceCycle E₁.M b₁_1 (M₁₂ ++ M₂₀ ++ M₀₁)
  hhead1 : (M₁₂ ++ M₂₀ ++ M₀₁).head? = some b₁_1
  hM₁₂_head : (M₁₂[0]'hM₁₂_pos).fst = b₁_1.fst
  hM₂₀_head : (M₂₀[0]'hM₂₀_pos).fst = b₂_1.fst
  hb₁_φ : E₁.φ b₁_1.fst = D.e_V 1
  hb₂_φ : E₁.φ b₂_1.fst = D.e_V 2
  PW₁_1 : List E₁.W
  PW₂_1 : List E₁.W
  hPW₁_map : PW₁_1.map E₁.φ = D.P_V 1
  hPW₂_map : PW₂_1.map E₁.φ = D.P_V 2
  hPW₁_nd : PW₁_1.Nodup
  hPW₂_nd : PW₂_1.Nodup
  hPW₁_in : ∀ u ∈ PW₁_1, ¬ onOuter E₁.M E₁.d_out u
  hPW₂_in : ∀ u ∈ PW₂_1, ¬ onOuter E₁.M E₁.d_out u
  hPW₁_ch : List.IsChain E₁.G.Adj (b₁_1.fst :: PW₁_1)
  hPW₂_ch : List.IsChain E₁.G.Adj (b₂_1.fst :: PW₂_1)
  hPW_disj : ∀ u ∈ PW₂_1, u ∉ PW₁_1
  hE₁_dc : innerDartCount E₁.M E₁.d_out = innerDartCount R.E.M R.E.d_out
  hE₁_in : ∀ v, v ∈ E₁.innerVerts ↔ v ∈ R.E.innerVerts ∧ v ∉ D.P_V 0
  f₀_1 : E₁.G.Dart
  hf₀_1_in : ¬ E₁.M.SameFace E₁.d_out f₀_1
  hf0_1_φ : E₁.φ f₀_1.fst = D.y 1
  hf0_1_snd_φ : E₁.φ f₀_1.snd = D.y 0
  hf2_1_φ : E₁.φ ((E₁.M.facePerm ^ 2) f₀_1).fst = D.y 2
  hM₀₁_head : (M₀₁[0]'hM₀₁_pos).fst = f₀_1.snd
  hPW₁_nil : PW₁_1 = [] → b₁_1.fst = f₀_1.fst
  hPW₁_last : PW₁_1 ≠ [] → PW₁_1.getLast? = some f₀_1.fst
  hPW₂_nil : PW₂_1 = [] → b₂_1.fst = ((E₁.M.facePerm ^ 2) f₀_1).fst
  hPW₂_last : PW₂_1 ≠ [] → PW₂_1.getLast? = some ((E₁.M.facePerm ^ 2) f₀_1).fst
  hnot_dup1_0 : PW₁_1 ≠ [] → f₀_1.snd ∉ b₁_1.fst :: PW₁_1.dropLast
  hnot_dup1_1 : PW₁_1 ≠ [] → f₀_1.fst ∉ b₁_1.fst :: PW₁_1.dropLast
  hnot_dup1_2 : PW₁_1 ≠ [] → ((E₁.M.facePerm ^ 2) f₀_1).fst ∉ b₁_1.fst :: PW₁_1.dropLast
  hnot_dup2_0 : PW₂_1 ≠ [] → f₀_1.snd ∉ b₂_1.fst :: PW₂_1.dropLast
  hnot_dup2_1 : PW₂_1 ≠ [] → f₀_1.fst ∉ b₂_1.fst :: PW₂_1.dropLast
  hnot_dup2_2 : PW₂_1 ≠ [] → ((E₁.M.facePerm ^ 2) f₀_1).fst ∉ b₂_1.fst :: PW₂_1.dropLast
  hM₀₁_V : M₀₁.map (fun d ↦ E₁.φ d.fst) =
      (D.P_V 0).reverse ++ (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1)
  hM₁₂_V : M₁₂.map (fun d ↦ E₁.φ d.fst) =
      (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2)
  hM₂₀_V : M₂₀.map (fun d ↦ E₁.φ d.fst) ++ [D.y 0] =
      (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++ D.P_V 0

/-- Intermediate state after the first two slits along `D.PW 0` and `D.PW 1`. -/
private structure TwoSlitData {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) where
  D : RainbowData R
  E₂ : EmbedMap hBFS
  N₂₀ : List E₂.G.Dart
  N₀₁ : List E₂.G.Dart
  N₁₂ : List E₂.G.Dart
  hN₂₀_pos : 0 < N₂₀.length
  hN₀₁_pos : 0 < N₀₁.length
  hN₁₂_pos : 0 < N₁₂.length
  b₂_2 : E₂.G.Dart
  hsf_b2 : E₂.M.SameFace E₂.d_out b₂_2
  hcyc2 : IsFaceCycle E₂.M b₂_2 (N₂₀ ++ N₀₁ ++ N₁₂)
  hhead2 : (N₂₀ ++ N₀₁ ++ N₁₂).head? = some b₂_2
  PW₂_2 : List E₂.W
  hPW₂_2_map : PW₂_2.map E₂.φ = D.P_V 2
  hPW₂_2_nd : PW₂_2.Nodup
  hPW₂_2_in : ∀ u ∈ PW₂_2, ¬ onOuter E₂.M E₂.d_out u
  hPW₂_2_ch : List.IsChain E₂.G.Adj (b₂_2.fst :: PW₂_2)
  hE₂_dc : innerDartCount E₂.M E₂.d_out = innerDartCount R.E.M R.E.d_out
  hE₂_in : ∀ v, v ∈ E₂.innerVerts ↔ v ∈ R.E.innerVerts ∧ v ∉ D.P_V 0 ∧ v ∉ D.P_V 1
  f₀_2 : E₂.G.Dart
  hf₀_2_in : ¬ E₂.M.SameFace E₂.d_out f₀_2
  hf0_2_φ : E₂.φ f₀_2.fst = D.y 1
  hf0_2_snd_φ : E₂.φ f₀_2.snd = D.y 0
  hf2_2_φ : E₂.φ ((E₂.M.facePerm ^ 2) f₀_2).fst = D.y 2
  hN₂₀_head : (N₂₀[0]'hN₂₀_pos).fst = b₂_2.fst
  hN₀₁_head : (N₀₁[0]'hN₀₁_pos).fst = f₀_2.snd
  hN₁₂_head : (N₁₂[0]'hN₁₂_pos).fst = f₀_2.fst
  hb₂_φ : E₂.φ b₂_2.fst = D.e_V 2
  hPW₂_2_nil : PW₂_2 = [] → b₂_2.fst = ((E₂.M.facePerm ^ 2) f₀_2).fst
  hPW₂_2_last : PW₂_2 ≠ [] → PW₂_2.getLast? = some ((E₂.M.facePerm ^ 2) f₀_2).fst
  hnot_dup2_0 : PW₂_2 ≠ [] → f₀_2.snd ∉ b₂_2.fst :: PW₂_2.dropLast
  hnot_dup2_1 : PW₂_2 ≠ [] → f₀_2.fst ∉ b₂_2.fst :: PW₂_2.dropLast
  hnot_dup2_2 : PW₂_2 ≠ [] → ((E₂.M.facePerm ^ 2) f₀_2).fst ∉ b₂_2.fst :: PW₂_2.dropLast
  hrot0_2 : (D.y 1 :: N₀₁.map (fun d ↦ E₂.φ d.fst)).drop ((D.P_V 0).length + 1) ++
      (D.y 1 :: N₀₁.map (fun d ↦ E₂.φ d.fst)).take ((D.P_V 0).length + 1) =
      (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1 + 1) ++ (D.P_V 1 ++ (D.P_V 0).reverse)
  hN₁₂_V : N₁₂.map (fun d ↦ E₂.φ d.fst) =
      (D.P_V 1).reverse ++ (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2)
  hN₂₀_V : N₂₀.map (fun d ↦ E₂.φ d.fst) ++ [D.y 0] =
      (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++ D.P_V 0

private theorem slit0_prepare {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} {R : RegionState hBFS} (D : RainbowData R) :
    Nonempty (OneSlitData R) := by
  have : Finite R.E.W := R.E.finiteW
  have : Finite R.E.G.Dart := R.E.M.finite_dart
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  have hPW_disjW : ∀ {a b : Fin 3}, a ≠ b → ∀ x ∈ D.PW a, x ∉ D.PW b := fun hab x hxa hxb ↦
    D.hPV_disj _ _ hab (R.E.φ x)
      (D.hPW_map _ ▸ List.mem_map_of_mem hxa) (D.hPW_map _ ▸ List.mem_map_of_mem hxb)
  have hsf_b0 : R.E.M.SameFace R.E.d_out (D.b 0) := (R.E.isFaceCycle.2.2.1 _).mp (D.hb_m 0)
  have hhead0 : (D.C₀₁ ++ D.C₁₂ ++ D.C₂₀).head? = some (D.b 0) := by
    have hpos : 0 < (D.C₀₁ ++ D.C₁₂ ++ D.C₂₀).length := by simp; have := D.hC₀₁_pos; omega
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    congr 1
    rw [List.getElem_append_left (by simp; have := D.hC₀₁_pos; omega),
      List.getElem_append_left D.hC₀₁_pos]
    exact D.hC₀₁_head
  obtain ⟨S₀⟩ := slitPath R.E.conn R.E.M D.hcyc0 hhead0 (D.PW 0) (D.hPW_nd 0)
    (fun u hu h ↦ D.hPW_in 0 u hu ((onOuter_congr_sameFace hsf_b0 u).mpr h)) (D.hPW_ch 0)
  have : Finite S₀.V' := S₀.finite'
  let E₁ : EmbedMap hBFS := R.E.slitAlong hsf_b0 (D.PW 0) S₀
    (bfs_closed_of_downPath R.E hsf_b0 hrootB (D.hPW_map 0 |>.trans (D.hPV_eq 0)))
  have hE₁_dc : innerDartCount E₁.M E₁.d_out = innerDartCount R.E.M R.E.d_out := by
    change innerDartCount S₀.M' S₀.b_u' = _
    rw [innerDartCount_eq_natCard, S₀.innerDart_card]
    exact Nat.card_congr
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsf_b0.symm.trans h)⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (hsf_b0.trans h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hE₁_in : E₁.innerVerts = R.E.innerVerts \ { v : V | v ∈ D.P_V 0 } :=
    slitAlong_innerVerts R.E hsf_b0 S₀ _ (D.hPW_map 0)
  obtain ⟨C₀₁_1, C₁₂_1, C₂₀_1, hSD₀_eq, hC₀₁_1_len, hC₁₂_1_len, hC₂₀_1_len,
      hC₀₁_1_proj, hC₁₂_1_proj, hC₂₀_1_proj⟩ := slitPath_split3 S₀
  obtain ⟨f₀_1, hf₀_1_in, hf₀_1_p, hf₁_1_p, hf₂_1_p⟩ :=
    slitPath_lift_triangle S₀ (fun h ↦ D.hf₀_in (hsf_b0.trans h))
  let b₁_1 : S₀.G'.Dart := C₁₂_1[0]'(hC₁₂_1_len.symm ▸ D.hC₁₂_pos)
  let b₂_1 : S₀.G'.Dart := C₂₀_1[0]'(hC₂₀_1_len.symm ▸ D.hC₂₀_pos)
  have hb₁_1_p : S₀.proj b₁_1.fst = (D.b 1).fst :=
    (hC₁₂_1_proj 0 D.hC₁₂_pos).1.trans (congrArg (·.fst) D.hC₁₂_head)
  have hb₂_1_p : S₀.proj b₂_1.fst = (D.b 2).fst :=
    (hC₂₀_1_proj 0 D.hC₂₀_pos).1.trans (congrArg (·.fst) D.hC₂₀_head)
  have hb₁_ndup0 : D.PW 0 ≠ [] → (D.b 1).fst ∉ (D.b 0).fst :: (D.PW 0).dropLast := fun _ hm ↦ by
    rcases List.mem_cons.mp hm with h1 | h2
    · exact D.he_ne 1 0 (by decide)
        ((D.hb_φ 1).symm.trans ((congrArg R.E.φ h1).trans (D.hb_φ 0)))
    · exact D.hPW_in 0 _ (List.dropLast_subset _ h2)
        ⟨D.b 1, (R.E.isFaceCycle.2.2.1 _).mp (D.hb_m 1), rfl⟩
  have hb₂_ndup0 : D.PW 0 ≠ [] → (D.b 2).fst ∉ (D.b 0).fst :: (D.PW 0).dropLast := fun _ hm ↦ by
    rcases List.mem_cons.mp hm with h1 | h2
    · exact D.he_ne 2 0 (by decide)
        ((D.hb_φ 2).symm.trans ((congrArg R.E.φ h1).trans (D.hb_φ 0)))
    · exact D.hPW_in 0 _ (List.dropLast_subset _ h2)
        ⟨D.b 2, (R.E.isFaceCycle.2.2.1 _).mp (D.hb_m 2), rfl⟩
  have hlift₁_1 := slitPath_lift_disj_path S₀ (b_other := D.b 1) (b_other' := b₁_1) (Q := D.PW 1)
    hb₁_1_p hb₁_ndup0 (D.hPW_nd 1)
    (fun u hu h ↦ D.hPW_in 1 u hu ((onOuter_congr_sameFace hsf_b0 u).mpr h))
    (hPW_disjW (by decide)) (D.hPW_ch 1)
  have hlift₂_1 := slitPath_lift_disj_path S₀ (b_other := D.b 2) (b_other' := b₂_1) (Q := D.PW 2)
    hb₂_1_p hb₂_ndup0 (D.hPW_nd 2)
    (fun u hu h ↦ D.hPW_in 2 u hu ((onOuter_congr_sameFace hsf_b0 u).mpr h))
    (hPW_disjW (by decide)) (D.hPW_ch 2)
  let PW₁_1 : List S₀.V' := (D.PW 1).map S₀.lift
  let PW₂_1 : List S₀.V' := (D.PW 2).map S₀.lift
  let M₁₂ : List S₀.G'.Dart := C₁₂_1
  let M₂₀ : List S₀.G'.Dart := C₂₀_1 ++ S₀.D_down
  let M₀₁ : List S₀.G'.Dart := S₀.D_up ++ C₀₁_1
  have hM₁₂_pos : 0 < M₁₂.length := by simp only [M₁₂, hC₁₂_1_len]; exact D.hC₁₂_pos
  have hM₂₀_pos : 0 < M₂₀.length := by simp [M₂₀, hC₂₀_1_len]; have := D.hC₂₀_pos; omega
  have hM₀₁_pos : 0 < M₀₁.length := by simp [M₀₁, hC₀₁_1_len]; have := D.hC₀₁_pos; omega
  have hcyc1_base : IsFaceCycle S₀.M' S₀.b_u' (M₁₂ ++ M₂₀ ++ M₀₁) := by
    have h1 : S₀.D_orig' ++ S₀.D_down ++ S₀.D_up =
        C₀₁_1 ++ (C₁₂_1 ++ C₂₀_1 ++ S₀.D_down ++ S₀.D_up) := by
      rw [hSD₀_eq]; simp [List.append_assoc]
    have h2 : IsFaceCycle S₀.M' S₀.b_u' ((C₁₂_1 ++ C₂₀_1 ++ S₀.D_down ++ S₀.D_up) ++ C₀₁_1) :=
      IsFaceCycle.rotate (h1 ▸ S₀.isFaceCycle)
    simpa [M₁₂, M₂₀, M₀₁, List.append_assoc] using h2
  have hsf_b1_1 : S₀.M'.SameFace S₀.b_u' b₁_1 :=
    (hcyc1_base.2.2.1 b₁_1).mp (by simp [M₁₂, b₁_1])
  have hsf_b2_1 : S₀.M'.SameFace S₀.b_u' b₂_1 :=
    (hcyc1_base.2.2.1 b₂_1).mp (by simp [M₂₀, b₂_1])
  have hcyc1 : IsFaceCycle S₀.M' b₁_1 (M₁₂ ++ M₂₀ ++ M₀₁) := hcyc1_base.change_base hsf_b1_1
  have hhead1 : (M₁₂ ++ M₂₀ ++ M₀₁).head? = some b₁_1 := by
    have hpos : 0 < (M₁₂ ++ M₂₀ ++ M₀₁).length := by
      simp [M₁₂, hC₁₂_1_len]; have := D.hC₁₂_pos; omega
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    congr 1
    rw [List.getElem_append_left (by simp [M₁₂, hC₁₂_1_len]; have := D.hC₁₂_pos; omega),
      List.getElem_append_left (by simp only [M₁₂, hC₁₂_1_len]; exact D.hC₁₂_pos)]
  have hM₂₀_head : (M₂₀[0]'hM₂₀_pos).fst = b₂_1.fst := by
    simp only [M₂₀, List.getElem_append_left (hC₂₀_1_len.symm ▸ D.hC₂₀_pos)]; rfl
  have htip_uniq1 : ∀ (t : Fin 3) (x y : S₀.V'), S₀.proj x = D.w t → S₀.proj y = D.w t → x = y :=
    fun t x y hx hy ↦ (S₀.unique_preimage (D.w t) (D.hnot_dup_tip 0 t) x hx).trans
      (S₀.unique_preimage (D.w t) (D.hnot_dup_tip 0 t) y hy).symm
  have hproj_f0_1 : S₀.proj f₀_1.fst = D.w 1 ∧ S₀.proj f₀_1.snd = D.w 0 :=
    ⟨hf₀_1_p.1.trans D.hw1.symm, hf₀_1_p.2.trans D.hf₀_snd⟩
  have hproj_f2_1 : S₀.proj ((S₀.M'.facePerm ^ 2) f₀_1).fst = D.w 2 := hf₂_1_p.1.trans D.hw2.symm
  have hM₀₁_head : (M₀₁[0]'hM₀₁_pos).fst = f₀_1.snd := by
    apply htip_uniq1 0 _ _ _ hproj_f0_1.2
    by_cases h0 : D.PW 0 = []
    · have hup0 : S₀.D_up = [] :=
        List.eq_nil_of_length_eq_zero (by rw [S₀.D_up_len, h0]; rfl)
      have hM0 : M₀₁[0]'hM₀₁_pos = C₀₁_1[0]'(hC₀₁_1_len.symm ▸ D.hC₀₁_pos) := by simp [M₀₁, hup0]
      rw [hM0, (hC₀₁_1_proj 0 D.hC₀₁_pos).1, D.hC₀₁_head, D.hPW_nil 0 h0]
    · have hup_pos : 0 < S₀.D_up.length := by rw [S₀.D_up_len]; exact List.length_pos_of_ne_nil h0
      have hM0 : M₀₁[0]'hM₀₁_pos = S₀.D_up[0]'hup_pos := by
        simp [M₀₁, List.getElem_append_left hup_pos]
      rw [hM0, (S₀.D_up_proj 0 (S₀.D_up_len ▸ hup_pos)).1]
      have hgl := D.hPW_last 0 h0
      rw [List.getLast?_eq_some_getLast h0] at hgl
      rw [← Option.some.inj hgl, List.getLast_eq_getElem]; simp
  have hPW₁_nil : PW₁_1 = [] → b₁_1.fst = f₀_1.fst := fun h ↦ by
    have h0 : D.PW 1 = [] := List.map_eq_nil_iff.mp h
    exact htip_uniq1 1 _ _ (hb₁_1_p.trans (D.hPW_nil 1 h0)) hproj_f0_1.1
  have hPW₁_last : PW₁_1 ≠ [] → PW₁_1.getLast? = some f₀_1.fst := fun h ↦ by
    have h0 : D.PW 1 ≠ [] := fun hn ↦ h (by simp [PW₁_1, hn])
    rw [List.getLast?_eq_some_getLast h]; congr 1
    apply htip_uniq1 1 _ _ _ hproj_f0_1.1
    rw [List.getLast_eq_getElem]
    have hget : PW₁_1[PW₁_1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) (by omega)) =
        S₀.lift ((D.PW 1)[(D.PW 1).length - 1]'(Nat.sub_lt
          (List.length_pos_of_ne_nil h0) (by omega))) := by simp [PW₁_1]
    rw [hget, S₀.proj_lift]
    have hgl := D.hPW_last 1 h0
    rw [List.getLast?_eq_some_getLast h0] at hgl
    rw [← Option.some.inj hgl, List.getLast_eq_getElem]
  have hPW₂_nil : PW₂_1 = [] → b₂_1.fst = ((S₀.M'.facePerm ^ 2) f₀_1).fst := fun h ↦ by
    have h0 : D.PW 2 = [] := List.map_eq_nil_iff.mp h
    exact htip_uniq1 2 _ _ (hb₂_1_p.trans (D.hPW_nil 2 h0)) hproj_f2_1
  have hPW₂_last : PW₂_1 ≠ [] → PW₂_1.getLast? = some ((S₀.M'.facePerm ^ 2) f₀_1).fst :=
      fun h ↦ by
    have h0 : D.PW 2 ≠ [] := fun hn ↦ h (by simp [PW₂_1, hn])
    rw [List.getLast?_eq_some_getLast h]; congr 1
    apply htip_uniq1 2 _ _ _ hproj_f2_1
    rw [List.getLast_eq_getElem]
    have hget : PW₂_1[PW₂_1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) (by omega)) =
        S₀.lift ((D.PW 2)[(D.PW 2).length - 1]'(Nat.sub_lt
          (List.length_pos_of_ne_nil h0) (by omega))) := by simp [PW₂_1]
    rw [hget, S₀.proj_lift]
    have hgl := D.hPW_last 2 h0
    rw [List.getLast?_eq_some_getLast h0] at hgl
    rw [← Option.some.inj hgl, List.getLast_eq_getElem]
  have hnot_dup1 : ∀ (t : Fin 3) (x : S₀.V'), S₀.proj x = D.w t →
      PW₁_1 ≠ [] → x ∉ b₁_1.fst :: PW₁_1.dropLast := fun t x hx hne hm ↦ by
    have hne1 : D.PW 1 ≠ [] := fun h ↦ hne (by simp [PW₁_1, h])
    have hnd1' := D.hnot_dup_tip 1 t hne1
    rcases List.mem_cons.mp hm with h_eq | h2
    · rw [h_eq, hb₁_1_p] at hx; exact hnd1' (hx ▸ List.mem_cons_self ..)
    · have hmp : PW₁_1.dropLast.map S₀.proj = (D.PW 1).dropLast := by
        rw [map_dropLast_eq, hlift₁_1.1]
      have h2' : S₀.proj x ∈ (D.PW 1).dropLast := hmp ▸ List.mem_map_of_mem h2
      rw [hx] at h2'; exact hnd1' (List.mem_cons_of_mem _ h2')
  have hnot_dup2 : ∀ (t : Fin 3) (x : S₀.V'), S₀.proj x = D.w t →
      PW₂_1 ≠ [] → x ∉ b₂_1.fst :: PW₂_1.dropLast := fun t x hx hne hm ↦ by
    have hne2 : D.PW 2 ≠ [] := fun h ↦ hne (by simp [PW₂_1, h])
    have hnd2' := D.hnot_dup_tip 2 t hne2
    rcases List.mem_cons.mp hm with h_eq | h2
    · rw [h_eq, hb₂_1_p] at hx; exact hnd2' (hx ▸ List.mem_cons_self ..)
    · have hmp : PW₂_1.dropLast.map S₀.proj = (D.PW 2).dropLast := by
        rw [map_dropLast_eq, hlift₂_1.1]
      have h2' : S₀.proj x ∈ (D.PW 2).dropLast := hmp ▸ List.mem_map_of_mem h2
      rw [hx] at h2'; exact hnd2' (List.mem_cons_of_mem _ h2')
  have hC₀₁_1_V : C₀₁_1.map (fun d ↦ E₁.φ d.fst) =
      (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) := by
    rw [← D.hC₀₁_map]
    exact map_proj_list_eq (fun d : S₀.G'.Dart ↦ S₀.proj d.fst) (·.fst) R.E.φ C₀₁_1 D.C₀₁
      hC₀₁_1_len (fun i hi ↦ (hC₀₁_1_proj i hi).1)
  have hC₁₂_1_V : C₁₂_1.map (fun d ↦ E₁.φ d.fst) =
      (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) := by
    rw [← D.hC₁₂_map]
    exact map_proj_list_eq (fun d : S₀.G'.Dart ↦ S₀.proj d.fst) (·.fst) R.E.φ C₁₂_1 D.C₁₂
      hC₁₂_1_len (fun i hi ↦ (hC₁₂_1_proj i hi).1)
  have hC₂₀_1_V : C₂₀_1.map (fun d ↦ E₁.φ d.fst) =
      (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0) := by
    rw [← D.hC₂₀_map]
    exact map_proj_list_eq (fun d : S₀.G'.Dart ↦ S₀.proj d.fst) (·.fst) R.E.φ C₂₀_1 D.C₂₀
      hC₂₀_1_len (fun i hi ↦ (hC₂₀_1_proj i hi).1)
  have hDdown0_V : S₀.D_down.map (fun d ↦ E₁.φ d.fst) ++ [D.y 0] = [D.e_V 0] ++ D.P_V 0 := by
    rw [D.hy_eq 0]
    exact slitPath_D_down_proj_V S₀ R.E.φ (D.hb_φ 0) (D.hPW_map 0) (D.hPW_nil 0) (D.hPW_last 0)
  have hDup0_V : S₀.D_up.map (fun d ↦ E₁.φ d.fst) = (D.P_V 0).reverse :=
    slitPath_D_up_proj_V S₀ R.E.φ (D.hPW_map 0)
  have htake_succ0 : (R.U 0).take (D.idx 0) ++ [D.e_V 0] = (R.U 0).take (D.idx 0 + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem (D.hidx_lt 0), Option.toList_some, D.hidx_get 0]
  have hM₀₁_V : M₀₁.map (fun d ↦ E₁.φ d.fst) =
      (D.P_V 0).reverse ++ (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) := by
    simp [M₀₁, hDup0_V, hC₀₁_1_V, List.append_assoc]
  have hM₂₀_V : M₂₀.map (fun d ↦ E₁.φ d.fst) ++ [D.y 0] =
      (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++ D.P_V 0 := by
    calc (C₂₀_1 ++ S₀.D_down).map (fun d ↦ E₁.φ d.fst) ++ [D.y 0]
        = C₂₀_1.map (fun d ↦ E₁.φ d.fst) ++ (S₀.D_down.map (fun d ↦ E₁.φ d.fst) ++ [D.y 0]) := by
          simp [List.append_assoc]
      _ = ((R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0)) ++ ([D.e_V 0] ++ D.P_V 0) := by
          rw [hC₂₀_1_V, hDdown0_V]
      _ = (R.U 2).drop (D.idx 2) ++ ((R.U 0).take (D.idx 0) ++ [D.e_V 0]) ++ D.P_V 0 := by
          simp [List.append_assoc]
      _ = (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++ D.P_V 0 := by
          rw [htake_succ0]
  refine ⟨{
    D := D
    E₁ := E₁
    M₁₂ := M₁₂
    M₂₀ := M₂₀
    M₀₁ := M₀₁
    hM₁₂_pos := hM₁₂_pos
    hM₂₀_pos := hM₂₀_pos
    hM₀₁_pos := hM₀₁_pos
    b₁_1 := b₁_1
    b₂_1 := b₂_1
    hsf_b1 := hsf_b1_1
    hsf_b2 := hsf_b2_1
    hcyc1 := hcyc1
    hhead1 := hhead1
    hM₁₂_head := rfl
    hM₂₀_head := hM₂₀_head
    hb₁_φ := (congrArg R.E.φ hb₁_1_p).trans (D.hb_φ 1)
    hb₂_φ := (congrArg R.E.φ hb₂_1_p).trans (D.hb_φ 2)
    PW₁_1 := PW₁_1
    PW₂_1 := PW₂_1
    hPW₁_map := by
      rw [← D.hPW_map 1]
      change PW₁_1.map (R.E.φ ∘ S₀.proj) = (D.PW 1).map R.E.φ
      rw [← List.map_map, hlift₁_1.1]
    hPW₂_map := by
      rw [← D.hPW_map 2]
      change PW₂_1.map (R.E.φ ∘ S₀.proj) = (D.PW 2).map R.E.φ
      rw [← List.map_map, hlift₂_1.1]
    hPW₁_nd := hlift₁_1.2.1
    hPW₂_nd := hlift₂_1.2.1
    hPW₁_in := hlift₁_1.2.2.1
    hPW₂_in := hlift₂_1.2.2.1
    hPW₁_ch := hlift₁_1.2.2.2
    hPW₂_ch := hlift₂_1.2.2.2
    hPW_disj := fun u hu2 hu1 ↦
      hPW_disjW (a := 2) (b := 1) (by decide) (S₀.proj u)
        (hlift₂_1.1 ▸ List.mem_map_of_mem hu2) (hlift₁_1.1 ▸ List.mem_map_of_mem hu1)
    hE₁_dc := hE₁_dc
    hE₁_in := fun v ↦ by rw [hE₁_in]; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    f₀_1 := f₀_1
    hf₀_1_in := hf₀_1_in
    hf0_1_φ := (congrArg R.E.φ hproj_f0_1.1).trans (D.hy_eq 1).symm
    hf0_1_snd_φ := (congrArg R.E.φ hproj_f0_1.2).trans (D.hy_eq 0).symm
    hf2_1_φ := (congrArg R.E.φ hproj_f2_1).trans (D.hy_eq 2).symm
    hM₀₁_head := hM₀₁_head
    hPW₁_nil := hPW₁_nil
    hPW₁_last := hPW₁_last
    hPW₂_nil := hPW₂_nil
    hPW₂_last := hPW₂_last
    hnot_dup1_0 := hnot_dup1 0 f₀_1.snd hproj_f0_1.2
    hnot_dup1_1 := hnot_dup1 1 f₀_1.fst hproj_f0_1.1
    hnot_dup1_2 := hnot_dup1 2 ((S₀.M'.facePerm ^ 2) f₀_1).fst hproj_f2_1
    hnot_dup2_0 := hnot_dup2 0 f₀_1.snd hproj_f0_1.2
    hnot_dup2_1 := hnot_dup2 1 f₀_1.fst hproj_f0_1.1
    hnot_dup2_2 := hnot_dup2 2 ((S₀.M'.facePerm ^ 2) f₀_1).fst hproj_f2_1
    hM₀₁_V := hM₀₁_V
    hM₁₂_V := hC₁₂_1_V
    hM₂₀_V := hM₂₀_V
  }⟩

private theorem slit1_step {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} {R : RegionState hBFS} (T1 : OneSlitData R) :
    Nonempty (TwoSlitData R) := by
  let D := T1.D
  have : Finite T1.E₁.W := T1.E₁.finiteW
  have : Finite T1.E₁.G.Dart := T1.E₁.M.finite_dart
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  have hrootB₁ : root ∈ (T1.E₁.innerVerts)ᶜ := by
    rintro ⟨z, hz, hr⟩; exact T1.E₁.root_not_in z hz hr
  have hPV₁_B₁ : bfsDownPath hBFS (T1.E₁.innerVerts)ᶜ hrootB₁ (D.y 1) = D.P_V 1 := by
    rw [D.hPV_eq 1]
    refine bfsDownPath_eq_of_subset_disj hBFS hrootB hrootB₁
      (fun v hv hv1 ↦ hv ((T1.hE₁_in v).mp hv1).1) (fun z hz hnot ↦ ?_)
    have hz_in : z ∈ R.E.innerVerts := by
      have := bfsDownPath_not_mem_B hBFS B hrootB hz; simpa [B] using this
    exact hnot ((T1.hE₁_in z).mpr ⟨hz_in, D.hPV_disj 1 0 (by decide) z (D.hPV_eq 1 ▸ hz)⟩)
  have hPW₁_1_map : T1.PW₁_1.map T1.E₁.φ = bfsDownPath hBFS (T1.E₁.innerVerts)ᶜ hrootB₁ (D.y 1) :=
    T1.hPW₁_map.trans hPV₁_B₁.symm
  obtain ⟨S₁⟩ := slitPath T1.E₁.conn T1.E₁.M T1.hcyc1 T1.hhead1 T1.PW₁_1 T1.hPW₁_nd
    (fun u hu h ↦ T1.hPW₁_in u hu ((onOuter_congr_sameFace T1.hsf_b1 u).mpr h)) T1.hPW₁_ch
  have : Finite S₁.V' := S₁.finite'
  let E₂ : EmbedMap hBFS := T1.E₁.slitAlong T1.hsf_b1 T1.PW₁_1 S₁
    (bfs_closed_of_downPath T1.E₁ T1.hsf_b1 hrootB₁ hPW₁_1_map)
  have hE₂_dc : innerDartCount E₂.M E₂.d_out = innerDartCount R.E.M R.E.d_out := by
    change innerDartCount S₁.M' S₁.b_u' = _
    rw [innerDartCount_eq_natCard, S₁.innerDart_card]
    exact (Nat.card_congr
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (T1.hsf_b1.symm.trans h)⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (T1.hsf_b1.trans h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans T1.hE₁_dc
  have hE₂_in : E₂.innerVerts = T1.E₁.innerVerts \ { v : V | v ∈ D.P_V 1 } := by
    have h := slitAlong_innerVerts T1.E₁ T1.hsf_b1 S₁
      (bfs_closed_of_downPath T1.E₁ T1.hsf_b1 hrootB₁ hPW₁_1_map) hPW₁_1_map
    rwa [hPV₁_B₁] at h
  obtain ⟨M₁₂_2, M₂₀_2, M₀₁_2, hSD₁_eq, hM₁₂_2_len, hM₂₀_2_len, hM₀₁_2_len,
      hM₁₂_2_proj, hM₂₀_2_proj, hM₀₁_2_proj⟩ := slitPath_split3 S₁
  obtain ⟨f₀_2, hf₀_2_in, hf₀_2_p, hf₁_2_p, hf₂_2_p⟩ :=
    slitPath_lift_triangle S₁ (fun h ↦ T1.hf₀_1_in (T1.hsf_b1.trans h))
  let b₂_2 : S₁.G'.Dart := M₂₀_2[0]'(hM₂₀_2_len.symm ▸ T1.hM₂₀_pos)
  have hb₂_2_p : S₁.proj b₂_2.fst = T1.b₂_1.fst :=
    (hM₂₀_2_proj 0 T1.hM₂₀_pos).1.trans T1.hM₂₀_head
  have hb₂_1_ndup1 : T1.PW₁_1 ≠ [] → T1.b₂_1.fst ∉ T1.b₁_1.fst :: T1.PW₁_1.dropLast :=
      fun _ hm ↦ by
    rcases List.mem_cons.mp hm with h1 | h2
    · exact D.he_ne 1 2 (by decide)
        (T1.hb₁_φ.symm.trans ((congrArg T1.E₁.φ h1.symm).trans T1.hb₂_φ))
    · exact T1.hPW₁_in T1.b₂_1.fst (List.dropLast_subset _ h2) ⟨T1.b₂_1, T1.hsf_b2, rfl⟩
  have hlift₂_2 := slitPath_lift_disj_path S₁ (b_other := T1.b₂_1) (b_other' := b₂_2)
    (Q := T1.PW₂_1) hb₂_2_p hb₂_1_ndup1 T1.hPW₂_nd
    (fun u hu h ↦ T1.hPW₂_in u hu ((onOuter_congr_sameFace T1.hsf_b1 u).mpr h))
    T1.hPW_disj T1.hPW₂_ch
  let PW₂_2 : List S₁.V' := T1.PW₂_1.map S₁.lift
  let N₂₀ : List S₁.G'.Dart := M₂₀_2
  let N₀₁ : List S₁.G'.Dart := M₀₁_2 ++ S₁.D_down
  let N₁₂ : List S₁.G'.Dart := S₁.D_up ++ M₁₂_2
  have hN₂₀_pos : 0 < N₂₀.length := by simp only [N₂₀, hM₂₀_2_len]; exact T1.hM₂₀_pos
  have hN₀₁_pos : 0 < N₀₁.length := by simp [N₀₁, hM₀₁_2_len]; have := T1.hM₀₁_pos; omega
  have hN₁₂_pos : 0 < N₁₂.length := by simp [N₁₂, hM₁₂_2_len]; have := T1.hM₁₂_pos; omega
  have hcyc2_base : IsFaceCycle S₁.M' S₁.b_u' (N₂₀ ++ N₀₁ ++ N₁₂) := by
    have h1 : S₁.D_orig' ++ S₁.D_down ++ S₁.D_up =
        M₁₂_2 ++ (M₂₀_2 ++ M₀₁_2 ++ S₁.D_down ++ S₁.D_up) := by
      rw [hSD₁_eq]; simp [List.append_assoc]
    have h2 : IsFaceCycle S₁.M' S₁.b_u' ((M₂₀_2 ++ M₀₁_2 ++ S₁.D_down ++ S₁.D_up) ++ M₁₂_2) :=
      IsFaceCycle.rotate (h1 ▸ S₁.isFaceCycle)
    simpa [N₂₀, N₀₁, N₁₂, List.append_assoc] using h2
  have hsf_b2_2 : S₁.M'.SameFace S₁.b_u' b₂_2 :=
    (hcyc2_base.2.2.1 b₂_2).mp (by simp [N₂₀, b₂_2])
  have hcyc2 : IsFaceCycle S₁.M' b₂_2 (N₂₀ ++ N₀₁ ++ N₁₂) := hcyc2_base.change_base hsf_b2_2
  have hhead2 : (N₂₀ ++ N₀₁ ++ N₁₂).head? = some b₂_2 := by
    have hpos : 0 < (N₂₀ ++ N₀₁ ++ N₁₂).length := by
      simp [N₂₀, hM₂₀_2_len]; have := T1.hM₂₀_pos; omega
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    congr 1
    rw [List.getElem_append_left (by simp [N₂₀, hM₂₀_2_len]; have := T1.hM₂₀_pos; omega),
      List.getElem_append_left (by simp only [N₂₀, hM₂₀_2_len]; exact T1.hM₂₀_pos)]
  have hN₀₁_head : (N₀₁[0]'hN₀₁_pos).fst = f₀_2.snd := by
    have hN0 : N₀₁[0]'hN₀₁_pos = M₀₁_2[0]'(hM₀₁_2_len.symm ▸ T1.hM₀₁_pos) := by
      simp [N₀₁, List.getElem_append_left (hM₀₁_2_len.symm ▸ T1.hM₀₁_pos)]
    have hp : S₁.proj (N₀₁[0]'hN₀₁_pos).fst = T1.f₀_1.snd := by
      rw [hN0]; exact (hM₀₁_2_proj 0 T1.hM₀₁_pos).1.trans T1.hM₀₁_head
    exact (S₁.unique_preimage T1.f₀_1.snd T1.hnot_dup1_0 _ hp).trans
      (S₁.unique_preimage T1.f₀_1.snd T1.hnot_dup1_0 _ hf₀_2_p.2).symm
  have hN₁₂_head : (N₁₂[0]'hN₁₂_pos).fst = f₀_2.fst := by
    have hp : S₁.proj (N₁₂[0]'hN₁₂_pos).fst = T1.f₀_1.fst := by
      by_cases h1 : T1.PW₁_1 = []
      · have hup1 : S₁.D_up = [] := List.eq_nil_of_length_eq_zero (by rw [S₁.D_up_len, h1]; rfl)
        have hN0 : N₁₂[0]'hN₁₂_pos = M₁₂_2[0]'(hM₁₂_2_len.symm ▸ T1.hM₁₂_pos) := by simp [N₁₂, hup1]
        rw [hN0, (hM₁₂_2_proj 0 T1.hM₁₂_pos).1, T1.hM₁₂_head, T1.hPW₁_nil h1]
      · have hup_pos : 0 < S₁.D_up.length := by rw [S₁.D_up_len]; exact List.length_pos_of_ne_nil h1
        have hN0 : N₁₂[0]'hN₁₂_pos = S₁.D_up[0]'hup_pos := by
          simp [N₁₂, List.getElem_append_left hup_pos]
        rw [hN0, (S₁.D_up_proj 0 (S₁.D_up_len ▸ hup_pos)).1]
        have hgl := T1.hPW₁_last h1
        rw [List.getLast?_eq_some_getLast h1] at hgl
        rw [← Option.some.inj hgl, List.getLast_eq_getElem]; simp
    exact (S₁.unique_preimage T1.f₀_1.fst T1.hnot_dup1_1 _ hp).trans
      (S₁.unique_preimage T1.f₀_1.fst T1.hnot_dup1_1 _ hf₀_2_p.1).symm
  have hPW₂_2_nil : PW₂_2 = [] → b₂_2.fst = ((S₁.M'.facePerm ^ 2) f₀_2).fst := fun h ↦ by
    have h0 : T1.PW₂_1 = [] := List.map_eq_nil_iff.mp h
    exact (S₁.unique_preimage _ T1.hnot_dup1_2 _ (hb₂_2_p.trans (T1.hPW₂_nil h0))).trans
      (S₁.unique_preimage _ T1.hnot_dup1_2 _ hf₂_2_p.1).symm
  have hPW₂_2_last : PW₂_2 ≠ [] → PW₂_2.getLast? = some ((S₁.M'.facePerm ^ 2) f₀_2).fst :=
      fun h ↦ by
    have h0 : T1.PW₂_1 ≠ [] := fun hn ↦ h (by simp [PW₂_2, hn])
    rw [List.getLast?_eq_some_getLast h]; congr 1
    have hp : S₁.proj (PW₂_2.getLast h) = ((T1.E₁.M.facePerm ^ 2) T1.f₀_1).fst := by
      rw [List.getLast_eq_getElem]
      have hget : PW₂_2[PW₂_2.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) (by omega)) =
          S₁.lift (T1.PW₂_1[T1.PW₂_1.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil h0) (by omega))) := by simp [PW₂_2]
      rw [hget, S₁.proj_lift]
      have hgl := T1.hPW₂_last h0
      rw [List.getLast?_eq_some_getLast h0] at hgl
      rw [← Option.some.inj hgl, List.getLast_eq_getElem]
    exact (S₁.unique_preimage _ T1.hnot_dup1_2 _ hp).trans
      (S₁.unique_preimage _ T1.hnot_dup1_2 _ hf₂_2_p.1).symm
  have hnot_dup2 : ∀ (x : S₁.V') (y : T1.E₁.W), S₁.proj x = y →
      (T1.PW₂_1 ≠ [] → y ∉ T1.b₂_1.fst :: T1.PW₂_1.dropLast) →
      PW₂_2 ≠ [] → x ∉ b₂_2.fst :: PW₂_2.dropLast := fun x y hxy hy hne hm ↦ by
    have hne2 : T1.PW₂_1 ≠ [] := fun h ↦ hne (by simp [PW₂_2, h])
    rcases List.mem_cons.mp hm with h_eq | h2
    · rw [h_eq, hb₂_2_p] at hxy; exact hy hne2 (hxy ▸ List.mem_cons_self ..)
    · have hmp : PW₂_2.dropLast.map S₁.proj = T1.PW₂_1.dropLast := by
        rw [map_dropLast_eq, hlift₂_2.1]
      have h2' : S₁.proj x ∈ T1.PW₂_1.dropLast := hmp ▸ List.mem_map_of_mem h2
      rw [hxy] at h2'; exact hy hne2 (List.mem_cons_of_mem _ h2')
  have hDdown1_V : S₁.D_down.map (fun d ↦ E₂.φ d.fst) ++ [D.y 1] = [D.e_V 1] ++ D.P_V 1 := by
    have h1 := slitPath_D_down_proj_V S₁ T1.E₁.φ T1.hb₁_φ T1.hPW₁_map T1.hPW₁_nil T1.hPW₁_last
    rwa [T1.hf0_1_φ] at h1
  have hDup1_V : S₁.D_up.map (fun d ↦ E₂.φ d.fst) = (D.P_V 1).reverse :=
    slitPath_D_up_proj_V S₁ T1.E₁.φ T1.hPW₁_map
  have htake_succ1 : (R.U 1).take (D.idx 1) ++ [D.e_V 1] = (R.U 1).take (D.idx 1 + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem (D.hidx_lt 1), Option.toList_some, D.hidx_get 1]
  have hM₀₁_2_V : M₀₁_2.map (fun d ↦ E₂.φ d.fst) =
      (D.P_V 0).reverse ++ (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) := by
    have h1 : M₀₁_2.map (fun d ↦ E₂.φ d.fst) = T1.M₀₁.map (fun d ↦ T1.E₁.φ d.fst) :=
      map_proj_list_eq (fun d : S₁.G'.Dart ↦ S₁.proj d.fst) (fun d : T1.E₁.G.Dart ↦ d.fst) T1.E₁.φ
        M₀₁_2 T1.M₀₁ hM₀₁_2_len (fun i hi ↦ (hM₀₁_2_proj i hi).1)
    rw [h1, T1.hM₀₁_V]
  have hM₁₂_2_V : M₁₂_2.map (fun d ↦ E₂.φ d.fst) =
      (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) := by
    have h1 : M₁₂_2.map (fun d ↦ E₂.φ d.fst) = T1.M₁₂.map (fun d ↦ T1.E₁.φ d.fst) :=
      map_proj_list_eq (fun d : S₁.G'.Dart ↦ S₁.proj d.fst) (fun d : T1.E₁.G.Dart ↦ d.fst) T1.E₁.φ
        M₁₂_2 T1.M₁₂ hM₁₂_2_len (fun i hi ↦ (hM₁₂_2_proj i hi).1)
    rw [h1, T1.hM₁₂_V]
  have hM₂₀_2_V : M₂₀_2.map (fun d ↦ E₂.φ d.fst) ++ [D.y 0] =
      (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++ D.P_V 0 := by
    have h1 : M₂₀_2.map (fun d ↦ E₂.φ d.fst) = T1.M₂₀.map (fun d ↦ T1.E₁.φ d.fst) :=
      map_proj_list_eq (fun d : S₁.G'.Dart ↦ S₁.proj d.fst) (fun d : T1.E₁.G.Dart ↦ d.fst) T1.E₁.φ
        M₂₀_2 T1.M₂₀ hM₂₀_2_len (fun i hi ↦ (hM₂₀_2_proj i hi).1)
    rw [h1, T1.hM₂₀_V]
  have hrot0_2 : (D.y 1 :: N₀₁.map (fun d ↦ E₂.φ d.fst)).drop ((D.P_V 0).length + 1) ++
      (D.y 1 :: N₀₁.map (fun d ↦ E₂.φ d.fst)).take ((D.P_V 0).length + 1) =
      (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1 + 1) ++ (D.P_V 1 ++ (D.P_V 0).reverse) := by
    have hN01_V : N₀₁.map (fun d ↦ E₂.φ d.fst) =
        (D.P_V 0).reverse ++ ((R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) ++
          S₁.D_down.map (fun d ↦ E₂.φ d.fst)) := by
      simp [N₀₁, hM₀₁_2_V, List.append_assoc]
    rw [hN01_V]
    have hcons : D.y 1 :: ((D.P_V 0).reverse ++
        ((R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) ++
          S₁.D_down.map (fun d ↦ E₂.φ d.fst))) =
        (D.y 1 :: (D.P_V 0).reverse) ++
          ((R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) ++
            S₁.D_down.map (fun d ↦ E₂.φ d.fst)) := rfl
    have hlen : (D.y 1 :: (D.P_V 0).reverse).length = (D.P_V 0).length + 1 := by simp
    rw [hcons, ← hlen, List.drop_left, List.take_left]
    calc ((R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) ++
            S₁.D_down.map (fun d ↦ E₂.φ d.fst)) ++ (D.y 1 :: (D.P_V 0).reverse)
        = (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1) ++
            (S₁.D_down.map (fun d ↦ E₂.φ d.fst) ++ [D.y 1]) ++ (D.P_V 0).reverse := by
          simp [List.append_assoc]
      _ = (R.U 0).drop (D.idx 0) ++ ((R.U 1).take (D.idx 1) ++ [D.e_V 1]) ++
            (D.P_V 1 ++ (D.P_V 0).reverse) := by
          rw [hDdown1_V]; simp [List.append_assoc]
      _ = (R.U 0).drop (D.idx 0) ++ (R.U 1).take (D.idx 1 + 1) ++
            (D.P_V 1 ++ (D.P_V 0).reverse) := by rw [htake_succ1]
  have hN₁₂_V : N₁₂.map (fun d ↦ E₂.φ d.fst) =
      (D.P_V 1).reverse ++ (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) := by
    simp [N₁₂, hDup1_V, hM₁₂_2_V, List.append_assoc]
  refine ⟨{
    D := D
    E₂ := E₂
    N₂₀ := N₂₀
    N₀₁ := N₀₁
    N₁₂ := N₁₂
    hN₂₀_pos := hN₂₀_pos
    hN₀₁_pos := hN₀₁_pos
    hN₁₂_pos := hN₁₂_pos
    b₂_2 := b₂_2
    hsf_b2 := hsf_b2_2
    hcyc2 := hcyc2
    hhead2 := hhead2
    PW₂_2 := PW₂_2
    hPW₂_2_map := by
      rw [← T1.hPW₂_map]
      change PW₂_2.map (T1.E₁.φ ∘ S₁.proj) = T1.PW₂_1.map T1.E₁.φ
      rw [← List.map_map, hlift₂_2.1]
    hPW₂_2_nd := hlift₂_2.2.1
    hPW₂_2_in := hlift₂_2.2.2.1
    hPW₂_2_ch := hlift₂_2.2.2.2
    hE₂_dc := hE₂_dc
    hE₂_in := fun v ↦ by
      rw [hE₂_in]; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, T1.hE₁_in]; tauto
    f₀_2 := f₀_2
    hf₀_2_in := hf₀_2_in
    hf0_2_φ := (congrArg T1.E₁.φ hf₀_2_p.1).trans T1.hf0_1_φ
    hf0_2_snd_φ := (congrArg T1.E₁.φ hf₀_2_p.2).trans T1.hf0_1_snd_φ
    hf2_2_φ := (congrArg T1.E₁.φ hf₂_2_p.1).trans T1.hf2_1_φ
    hN₂₀_head := rfl
    hN₀₁_head := hN₀₁_head
    hN₁₂_head := hN₁₂_head
    hb₂_φ := (congrArg T1.E₁.φ hb₂_2_p).trans T1.hb₂_φ
    hPW₂_2_nil := hPW₂_2_nil
    hPW₂_2_last := hPW₂_2_last
    hnot_dup2_0 := hnot_dup2 f₀_2.snd T1.f₀_1.snd hf₀_2_p.2 T1.hnot_dup2_0
    hnot_dup2_1 := hnot_dup2 f₀_2.fst T1.f₀_1.fst hf₀_2_p.1 T1.hnot_dup2_1
    hnot_dup2_2 := hnot_dup2 ((S₁.M'.facePerm ^ 2) f₀_2).fst ((T1.E₁.M.facePerm ^ 2) T1.f₀_1).fst
      hf₂_2_p.1 T1.hnot_dup2_2
    hrot0_2 := hrot0_2
    hN₁₂_V := hN₁₂_V
    hN₂₀_V := hM₂₀_2_V
  }⟩

private theorem slit2_finish {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} {R : RegionState hBFS} (T2 : TwoSlitData R) :
    Nonempty (ThreeSlitData R) := by
  let D := T2.D
  have : Finite T2.E₂.W := T2.E₂.finiteW
  have : Finite T2.E₂.G.Dart := T2.E₂.M.finite_dart
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  have hrootB₂ : root ∈ (T2.E₂.innerVerts)ᶜ := by
    rintro ⟨z, hz, hr⟩; exact T2.E₂.root_not_in z hz hr
  have hPV₂_B₂ : bfsDownPath hBFS (T2.E₂.innerVerts)ᶜ hrootB₂ (D.y 2) = D.P_V 2 := by
    rw [D.hPV_eq 2]
    refine bfsDownPath_eq_of_subset_disj hBFS hrootB hrootB₂
      (fun v hv hv2 ↦ hv ((T2.hE₂_in v).mp hv2).1) (fun z hz hnot ↦ ?_)
    have hz_in : z ∈ R.E.innerVerts := by
      have := bfsDownPath_not_mem_B hBFS B hrootB hz; simpa [B] using this
    exact hnot ((T2.hE₂_in z).mpr ⟨hz_in,
      D.hPV_disj 2 0 (by decide) z (D.hPV_eq 2 ▸ hz),
      D.hPV_disj 2 1 (by decide) z (D.hPV_eq 2 ▸ hz)⟩)
  have hPW₂_2_map : T2.PW₂_2.map T2.E₂.φ = bfsDownPath hBFS (T2.E₂.innerVerts)ᶜ hrootB₂ (D.y 2) :=
    T2.hPW₂_2_map.trans hPV₂_B₂.symm
  obtain ⟨S₂⟩ := slitPath T2.E₂.conn T2.E₂.M T2.hcyc2 T2.hhead2 T2.PW₂_2 T2.hPW₂_2_nd
    (fun u hu h ↦ T2.hPW₂_2_in u hu ((onOuter_congr_sameFace T2.hsf_b2 u).mpr h)) T2.hPW₂_2_ch
  have : Finite S₂.V' := S₂.finite'
  let E₃_raw : EmbedMap hBFS := T2.E₂.slitAlong T2.hsf_b2 T2.PW₂_2 S₂
    (bfs_closed_of_downPath T2.E₂ T2.hsf_b2 hrootB₂ hPW₂_2_map)
  have hE₃_dc : innerDartCount E₃_raw.M E₃_raw.d_out = innerDartCount R.E.M R.E.d_out := by
    change innerDartCount S₂.M' S₂.b_u' = _
    rw [innerDartCount_eq_natCard, S₂.innerDart_card]
    exact (Nat.card_congr
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (T2.hsf_b2.symm.trans h)⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨d, fun h ↦ hd (T2.hsf_b2.trans h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans T2.hE₂_dc
  have hE₃_in : E₃_raw.innerVerts = T2.E₂.innerVerts \ { v : V | v ∈ D.P_V 2 } := by
    have h := slitAlong_innerVerts T2.E₂ T2.hsf_b2 S₂
      (bfs_closed_of_downPath T2.E₂ T2.hsf_b2 hrootB₂ hPW₂_2_map) hPW₂_2_map
    rwa [hPV₂_B₂] at h
  obtain ⟨N₂₀_3, N₀₁_3, N₁₂_3, hSD₂_eq, hN₂₀_3_len, hN₀₁_3_len, hN₁₂_3_len,
      hN₂₀_3_proj, hN₀₁_3_proj, hN₁₂_3_proj⟩ := slitPath_split3 S₂
  obtain ⟨f₀_3, hf₀_3_in, hf₀_3_p, hf₁_3_p, hf₂_3_p⟩ :=
    slitPath_lift_triangle S₂ (fun h ↦ T2.hf₀_2_in (T2.hsf_b2.trans h))
  let Arc₀₁ : List S₂.G'.Dart := N₀₁_3
  let Arc₁₂ : List S₂.G'.Dart := N₁₂_3 ++ S₂.D_down
  let Arc₂₀ : List S₂.G'.Dart := S₂.D_up ++ N₂₀_3
  have hArc₀₁_pos : 0 < Arc₀₁.length := by simp only [Arc₀₁, hN₀₁_3_len]; exact T2.hN₀₁_pos
  have hArc₁₂_pos : 0 < Arc₁₂.length := by
    simp only [Arc₁₂, List.length_append, hN₁₂_3_len]; have := T2.hN₁₂_pos; omega
  have hArc₂₀_pos : 0 < Arc₂₀.length := by
    simp only [Arc₂₀, List.length_append, hN₂₀_3_len]; have := T2.hN₂₀_pos; omega
  have hcyc3 : IsFaceCycle S₂.M' S₂.b_u' (Arc₀₁ ++ (Arc₁₂ ++ Arc₂₀)) := by
    have h1 : S₂.D_orig' ++ S₂.D_down ++ S₂.D_up =
        N₂₀_3 ++ (N₀₁_3 ++ N₁₂_3 ++ S₂.D_down ++ S₂.D_up) := by
      rw [hSD₂_eq]; simp [List.append_assoc]
    have h2 : IsFaceCycle S₂.M' S₂.b_u' ((N₀₁_3 ++ N₁₂_3 ++ S₂.D_down ++ S₂.D_up) ++ N₂₀_3) :=
      IsFaceCycle.rotate (h1 ▸ S₂.isFaceCycle)
    simpa [Arc₀₁, Arc₁₂, Arc₂₀, List.append_assoc] using h2
  have hd01_fst : (Arc₀₁[0]'hArc₀₁_pos).fst = f₀_3.snd := by
    have hp : S₂.proj (Arc₀₁[0]'hArc₀₁_pos).fst = T2.f₀_2.snd :=
      (hN₀₁_3_proj 0 T2.hN₀₁_pos).1.trans T2.hN₀₁_head
    exact (S₂.unique_preimage T2.f₀_2.snd T2.hnot_dup2_0 _ hp).trans
      (S₂.unique_preimage T2.f₀_2.snd T2.hnot_dup2_0 _ hf₀_3_p.2).symm
  have hd12_fst : (Arc₁₂[0]'hArc₁₂_pos).fst = f₀_3.fst := by
    have hA0 : Arc₁₂[0]'hArc₁₂_pos = N₁₂_3[0]'(hN₁₂_3_len.symm ▸ T2.hN₁₂_pos) := by
      simp [Arc₁₂, List.getElem_append_left (hN₁₂_3_len.symm ▸ T2.hN₁₂_pos)]
    have hp : S₂.proj (Arc₁₂[0]'hArc₁₂_pos).fst = T2.f₀_2.fst := by
      rw [hA0]; exact (hN₁₂_3_proj 0 T2.hN₁₂_pos).1.trans T2.hN₁₂_head
    exact (S₂.unique_preimage T2.f₀_2.fst T2.hnot_dup2_1 _ hp).trans
      (S₂.unique_preimage T2.f₀_2.fst T2.hnot_dup2_1 _ hf₀_3_p.1).symm
  have hd20_fst : (Arc₂₀[0]'hArc₂₀_pos).fst = ((S₂.M'.facePerm ^ 2) f₀_3).fst := by
    let w2 := ((T2.E₂.M.facePerm ^ 2) T2.f₀_2).fst
    have hp : S₂.proj (Arc₂₀[0]'hArc₂₀_pos).fst = w2 := by
      by_cases h2 : T2.PW₂_2 = []
      · have hup2 : S₂.D_up = [] := List.eq_nil_of_length_eq_zero (by rw [S₂.D_up_len, h2]; rfl)
        have hA0 : Arc₂₀[0]'hArc₂₀_pos = N₂₀_3[0]'(hN₂₀_3_len.symm ▸ T2.hN₂₀_pos) := by
          simp [Arc₂₀, hup2]
        rw [hA0, (hN₂₀_3_proj 0 T2.hN₂₀_pos).1, T2.hN₂₀_head, T2.hPW₂_2_nil h2]
      · have hup_pos : 0 < S₂.D_up.length := by rw [S₂.D_up_len]; exact List.length_pos_of_ne_nil h2
        have hA0 : Arc₂₀[0]'hArc₂₀_pos = S₂.D_up[0]'hup_pos := by
          simp [Arc₂₀, List.getElem_append_left hup_pos]
        rw [hA0, (S₂.D_up_proj 0 (S₂.D_up_len ▸ hup_pos)).1]
        have hgl := T2.hPW₂_2_last h2
        rw [List.getLast?_eq_some_getLast h2] at hgl
        dsimp only [w2]
        rw [← Option.some.inj hgl, List.getLast_eq_getElem]; simp
    exact (S₂.unique_preimage w2 T2.hnot_dup2_2 _ hp).trans
      (S₂.unique_preimage w2 T2.hnot_dup2_2 _ hf₂_3_p.1).symm
  have hDdown2_V : S₂.D_down.map (fun d ↦ E₃_raw.φ d.fst) ++ [D.y 2] = [D.e_V 2] ++ D.P_V 2 := by
    have h2 := slitPath_D_down_proj_V S₂ T2.E₂.φ T2.hb₂_φ T2.hPW₂_2_map T2.hPW₂_2_nil T2.hPW₂_2_last
    rwa [T2.hf2_2_φ] at h2
  have hDup2_V : S₂.D_up.map (fun d ↦ E₃_raw.φ d.fst) = (D.P_V 2).reverse :=
    slitPath_D_up_proj_V S₂ T2.E₂.φ T2.hPW₂_2_map
  have htake_succ2 : (R.U 2).take (D.idx 2) ++ [D.e_V 2] = (R.U 2).take (D.idx 2 + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem (D.hidx_lt 2), Option.toList_some, D.hidx_get 2]
  have hArc₀₁_V : Arc₀₁.map (fun d ↦ E₃_raw.φ d.fst) = T2.N₀₁.map (fun d ↦ T2.E₂.φ d.fst) :=
    map_proj_list_eq (fun d : S₂.G'.Dart ↦ S₂.proj d.fst) (fun d : T2.E₂.G.Dart ↦ d.fst) T2.E₂.φ
      N₀₁_3 T2.N₀₁ hN₀₁_3_len (fun i hi ↦ (hN₀₁_3_proj i hi).1)
  have hArc₁₂_V : Arc₁₂.map (fun d ↦ E₃_raw.φ d.fst) =
      (D.P_V 1).reverse ++ ((R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) ++
        S₂.D_down.map (fun d ↦ E₃_raw.φ d.fst)) := by
    have h1 : N₁₂_3.map (fun d ↦ E₃_raw.φ d.fst) = T2.N₁₂.map (fun d ↦ T2.E₂.φ d.fst) :=
      map_proj_list_eq (fun d : S₂.G'.Dart ↦ S₂.proj d.fst) (fun d : T2.E₂.G.Dart ↦ d.fst) T2.E₂.φ
        N₁₂_3 T2.N₁₂ hN₁₂_3_len (fun i hi ↦ (hN₁₂_3_proj i hi).1)
    simp only [Arc₁₂, List.map_append, h1, T2.hN₁₂_V, List.append_assoc, D]
  have hArc₂₀_V : Arc₂₀.map (fun d ↦ E₃_raw.φ d.fst) =
      (D.P_V 2).reverse ++ T2.N₂₀.map (fun d ↦ T2.E₂.φ d.fst) := by
    have h1 : N₂₀_3.map (fun d ↦ E₃_raw.φ d.fst) = T2.N₂₀.map (fun d ↦ T2.E₂.φ d.fst) :=
      map_proj_list_eq (fun d : S₂.G'.Dart ↦ S₂.proj d.fst) (fun d : T2.E₂.G.Dart ↦ d.fst) T2.E₂.φ
        N₂₀_3 T2.N₂₀ hN₂₀_3_len (fun i hi ↦ (hN₂₀_3_proj i hi).1)
    simp only [Arc₂₀, List.map_append, hDup2_V, h1]
  let E₃ : EmbedMap hBFS := E₃_raw.withCycle (E₃_raw.M.sameFace_refl E₃_raw.d_out) hcyc3
  refine ⟨{
    D := D
    E₃ := E₃
    Arc₀₁ := Arc₀₁
    Arc₁₂ := Arc₁₂
    Arc₂₀ := Arc₂₀
    hArc₀₁_pos := hArc₀₁_pos
    hArc₁₂_pos := hArc₁₂_pos
    hArc₂₀_pos := hArc₂₀_pos
    hE₃_L := rfl
    hE₃_dc := hE₃_dc
    hE₃_in := fun v ↦ by
      change v ∈ E₃_raw.innerVerts ↔ _
      rw [hE₃_in]; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, T2.hE₂_in]; tauto
    f₀_3 := f₀_3
    hf₀_3_in := hf₀_3_in
    hd01_fst := hd01_fst
    hd12_fst := hd12_fst
    hd20_fst := hd20_fst
    hf0_φ := (congrArg T2.E₂.φ hf₀_3_p.1).trans T2.hf0_2_φ
    hf0_snd_φ := (congrArg T2.E₂.φ hf₀_3_p.2).trans T2.hf0_2_snd_φ
    hf2_φ := (congrArg T2.E₂.φ hf₂_3_p.1).trans T2.hf2_2_φ
    hrot0 := by
      change (D.y 1 :: Arc₀₁.map (fun d ↦ E₃_raw.φ d.fst)).drop ((D.P_V 0).length + 1) ++
        (D.y 1 :: Arc₀₁.map (fun d ↦ E₃_raw.φ d.fst)).take ((D.P_V 0).length + 1) = _
      rw [hArc₀₁_V]; exact T2.hrot0_2
    hrot1 := by
      change (D.y 2 :: Arc₁₂.map (fun d ↦ E₃_raw.φ d.fst)).drop ((D.P_V 1).length + 1) ++
        (D.y 2 :: Arc₁₂.map (fun d ↦ E₃_raw.φ d.fst)).take ((D.P_V 1).length + 1) = _
      rw [hArc₁₂_V]
      have hcons : D.y 2 :: ((D.P_V 1).reverse ++
          ((R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) ++
            S₂.D_down.map (fun d ↦ E₃_raw.φ d.fst))) =
          (D.y 2 :: (D.P_V 1).reverse) ++
            ((R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) ++
              S₂.D_down.map (fun d ↦ E₃_raw.φ d.fst)) := rfl
      have hlen : (D.y 2 :: (D.P_V 1).reverse).length = (D.P_V 1).length + 1 := by simp
      rw [hcons, ← hlen, List.drop_left, List.take_left]
      calc ((R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) ++
              S₂.D_down.map (fun d ↦ E₃_raw.φ d.fst)) ++ (D.y 2 :: (D.P_V 1).reverse)
          = (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2) ++
              (S₂.D_down.map (fun d ↦ E₃_raw.φ d.fst) ++ [D.y 2]) ++ (D.P_V 1).reverse := by
            simp [List.append_assoc]
        _ = (R.U 1).drop (D.idx 1) ++ ((R.U 2).take (D.idx 2) ++ [D.e_V 2]) ++
              (D.P_V 2 ++ (D.P_V 1).reverse) := by
            rw [hDdown2_V]; simp [List.append_assoc]
        _ = (R.U 1).drop (D.idx 1) ++ (R.U 2).take (D.idx 2 + 1) ++
              (D.P_V 2 ++ (D.P_V 1).reverse) := by rw [htake_succ2]
    hrot2 := by
      change (D.y 0 :: Arc₂₀.map (fun d ↦ E₃_raw.φ d.fst)).drop ((D.P_V 2).length + 1) ++
        (D.y 0 :: Arc₂₀.map (fun d ↦ E₃_raw.φ d.fst)).take ((D.P_V 2).length + 1) = _
      rw [hArc₂₀_V]
      have hcons : D.y 0 :: ((D.P_V 2).reverse ++ T2.N₂₀.map (fun d ↦ T2.E₂.φ d.fst)) =
          (D.y 0 :: (D.P_V 2).reverse) ++ T2.N₂₀.map (fun d ↦ T2.E₂.φ d.fst) := rfl
      have hlen : (D.y 0 :: (D.P_V 2).reverse).length = (D.P_V 2).length + 1 := by simp
      rw [hcons, ← hlen, List.drop_left, List.take_left]
      calc T2.N₂₀.map (fun d ↦ T2.E₂.φ d.fst) ++ (D.y 0 :: (D.P_V 2).reverse)
          = (T2.N₂₀.map (fun d ↦ T2.E₂.φ d.fst) ++ [D.y 0]) ++ (D.P_V 2).reverse := by
            simp [List.append_assoc]
        _ = (R.U 2).drop (D.idx 2) ++ (R.U 0).take (D.idx 0 + 1) ++
              (D.P_V 0 ++ (D.P_V 2).reverse) := by rw [T2.hN₂₀_V]; simp [List.append_assoc, D]
  }⟩

/-! ### Stage 3: Three Sequential `extractArcChild` Calls and Assembly of `TripodStepResult` -/

private theorem extract_three_arcs {V : Type u} [Finite V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} {R : RegionState hBFS} (T : ThreeSlitData R) :
    Nonempty (TripodStepResult R) := by
  let D := T.D
  let E₃ := T.E₃
  have : Finite E₃.W := E₃.finiteW
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  -- Verify `Nodup` for all `3` child boundary lists.
  have hnodup_U := R.outer_nodup
  have hdisj01 : ∀ v ∈ R.U 0, v ∉ R.U 1 := fun v h0 h1 ↦
    (List.nodup_append.mp (List.nodup_append.mp hnodup_U).1).2.2 v h0 v h1 rfl
  have hdisj02 : ∀ v ∈ R.U 0, v ∉ R.U 2 := fun v h0 h2 ↦
    (List.nodup_append.mp hnodup_U).2.2 v (List.mem_append_left _ h0) v h2 rfl
  have hdisj12 : ∀ v ∈ R.U 1, v ∉ R.U 2 := fun v h1 h2 ↦
    (List.nodup_append.mp hnodup_U).2.2 v (List.mem_append_right _ h1) v h2 rfl
  have hPV_nd : ∀ s : Fin 3, (D.P_V s).Nodup := fun s ↦
    D.hPV_eq s ▸ bfsDownPath_nodup hBFS B hrootB (D.y s)
  have hPV_disj_out : ∀ (s : Fin 3) (u : V), u ∈ R.U 0 ++ R.U 1 ++ R.U 2 →
      ∀ v ∈ D.P_V s, u ≠ v := fun s u hu v hv heq ↦ by
    subst heq
    have := bfsDownPath_not_mem_B hBFS B hrootB (D.hPV_eq s ▸ hv)
    exact R.not_mem_inner_of_mem_outer hu (by simpa [B] using this)
  have hU_nd : ∀ (s : Fin 3) (A B_arc : List V),
      A.Nodup → B_arc.Nodup → (∀ u ∈ A, u ∈ R.U 0 ++ R.U 1 ++ R.U 2) →
      (∀ u ∈ B_arc, u ∈ R.U 0 ++ R.U 1 ++ R.U 2) → (∀ u ∈ A, u ∉ B_arc) →
      (A ++ B_arc ++ (D.P_V (s + 1) ++ (D.P_V s).reverse)).Nodup := by
    intro s A B_arc hA hB_a hAu hBu hAB
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hA, hB_a, fun x hx y' hy' hxy ↦ hAB x hx (hxy ▸ hy')⟩
    · rw [List.nodup_append]
      refine ⟨hPV_nd (s + 1), List.nodup_reverse.mpr (hPV_nd s), fun x hx y' hy' hxy ↦ ?_⟩
      exact D.hPV_disj (s + 1) s (by fin_cases s <;> decide) x hx
        (hxy ▸ List.mem_reverse.mp hy')
    · intro u hu v hv
      have hu_out : u ∈ R.U 0 ++ R.U 1 ++ R.U 2 := by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hAu u h1
        · exact hBu u h2
      rcases List.mem_append.mp hv with h1 | h2
      · exact hPV_disj_out (s + 1) u hu_out v h1
      · exact hPV_disj_out s u hu_out v (List.mem_reverse.mp h2)
  let U₀ : Fin 3 → List V :=
    ![(R.U 0).drop (D.idx 0), (R.U 1).take (D.idx 1 + 1), D.P_V 1 ++ (D.P_V 0).reverse]
  let U₁ : Fin 3 → List V :=
    ![(R.U 1).drop (D.idx 1), (R.U 2).take (D.idx 2 + 1), D.P_V 2 ++ (D.P_V 1).reverse]
  let U₂ : Fin 3 → List V :=
    ![(R.U 2).drop (D.idx 2), (R.U 0).take (D.idx 0 + 1), D.P_V 0 ++ (D.P_V 2).reverse]
  have hnd_U₀ : (U₀ 0 ++ U₀ 1 ++ U₀ 2).Nodup :=
    hU_nd 0 _ _ (List.nodup_append.mp (List.nodup_append.mp hnodup_U).1).1.drop
      (List.nodup_append.mp (List.nodup_append.mp hnodup_U).1).2.1.take
      (fun u hu ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop hu)))
      (fun u hu ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take hu)))
      (fun u hu hu' ↦ hdisj01 u (List.mem_of_mem_drop hu) (List.mem_of_mem_take hu'))
  have hnd_U₁ : (U₁ 0 ++ U₁ 1 ++ U₁ 2).Nodup :=
    hU_nd 1 _ _ (List.nodup_append.mp (List.nodup_append.mp hnodup_U).1).2.1.drop
      (List.nodup_append.mp hnodup_U).2.1.take
      (fun u hu ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop hu)))
      (fun u hu ↦ List.mem_append_right _ (List.mem_of_mem_take hu))
      (fun u hu hu' ↦ hdisj12 u (List.mem_of_mem_drop hu) (List.mem_of_mem_take hu'))
  have hnd_U₂ : (U₂ 0 ++ U₂ 1 ++ U₂ 2).Nodup :=
    hU_nd 2 _ _ (List.nodup_append.mp hnodup_U).2.1.drop
      (List.nodup_append.mp (List.nodup_append.mp hnodup_U).1).1.take
      (fun u hu ↦ List.mem_append_right _ (List.mem_of_mem_drop hu))
      (fun u hu ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hu)))
      (fun u hu hu' ↦ hdisj02 u (List.mem_of_mem_take hu') (List.mem_of_mem_drop hu))
  have hnodup_of_rot : ∀ (l : List V) (k : ℕ), (l.drop k ++ l.take k).Nodup → l.Nodup := by
    intro l k h
    have hperm : l.Perm (l.drop k ++ l.take k) := by
      conv_lhs => rw [← List.take_append_drop k l]
      exact List.perm_append_comm
    exact hperm.nodup_iff.mpr h
  -- Extract 0: `T.Arc₀₁` with `e_back = T.f₀_3`.
  let d01 : E₃.G.Dart := T.Arc₀₁[0]'T.hArc₀₁_pos
  let d12 : E₃.G.Dart := T.Arc₁₂[0]'T.hArc₁₂_pos
  let d20 : E₃.G.Dart := T.Arc₂₀[0]'T.hArc₂₀_pos
  have hd01_head : T.Arc₀₁.head? = some d01 := by
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos T.hArc₀₁_pos), List.head_eq_getElem_zero]
  have hd12_rest : (T.Arc₁₂ ++ T.Arc₂₀).head? = some d12 := by
    have hpos : 0 < (T.Arc₁₂ ++ T.Arc₂₀).length := by simp; have := T.hArc₁₂_pos; omega
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    congr 1; exact List.getElem_append_left T.hArc₁₂_pos
  have hnd0 : ((T.f₀_3.fst :: T.Arc₀₁.map (·.fst)).map E₃.φ).Nodup := by
    have heq : (T.f₀_3.fst :: T.Arc₀₁.map (·.fst)).map E₃.φ =
        D.y 1 :: T.Arc₀₁.map (fun d ↦ E₃.φ d.fst) := by
      rw [List.map_cons, List.map_map]; exact congrArg (· :: _) T.hf0_φ
    rw [heq]; exact hnodup_of_rot _ ((D.P_V 0).length + 1) (T.hrot0.symm ▸ hnd_U₀)
  obtain ⟨res₀⟩ := extractArcChild E₃ (Arc := T.Arc₀₁) (Rest := T.Arc₁₂ ++ T.Arc₂₀)
    (d_a := d01) (d_b := d12) (e_back := T.f₀_3) T.hE₃_L hd01_head hd12_rest
    T.hd12_fst.symm T.hd01_fst.symm T.hf₀_3_in hnd0
  -- Extract 1: `Arc₁₂'` from `res₀.rem` with `e_back₁ = (res₀.rem.M.facePerm ^ 2) res₀.e_rem.symm`.
  have : Finite res₀.rem.W := res₀.rem.finiteW
  have hrest0_len : res₀.rest_rem.length = T.Arc₁₂.length + T.Arc₂₀.length := by
    rw [res₀.rest_rem_len, List.length_append]
  let Arc₁₂' : List res₀.rem.G.Dart := res₀.rest_rem.take T.Arc₁₂.length
  let Arc₂₀' : List res₀.rem.G.Dart := res₀.rest_rem.drop T.Arc₁₂.length
  have hrest0_eq : res₀.rest_rem = Arc₁₂' ++ Arc₂₀' := (List.take_append_drop _ _).symm
  have hArc₁₂'_len : Arc₁₂'.length = T.Arc₁₂.length := by
    simp [Arc₁₂', Nat.min_eq_left (by omega : T.Arc₁₂.length ≤ res₀.rest_rem.length)]
  have hArc₂₀'_len : Arc₂₀'.length = T.Arc₂₀.length := by simp [Arc₂₀', hrest0_len]
  have hArc₁₂'_inj : ∀ (i : ℕ) (hi : i < T.Arc₁₂.length),
      res₀.rem_inj (Arc₁₂'[i]'(hArc₁₂'_len ▸ hi)).fst = (T.Arc₁₂[i]'hi).fst ∧
      res₀.rem_inj (Arc₁₂'[i]'(hArc₁₂'_len ▸ hi)).snd = (T.Arc₁₂[i]'hi).snd := fun i hi ↦ by
    have hi' : i < (T.Arc₁₂ ++ T.Arc₂₀).length := by simp only [List.length_append]; omega
    have h := res₀.rest_rem_inj i hi'
    have hl : res₀.rest_rem[i]'(res₀.rest_rem_len ▸ hi') = Arc₁₂'[i]'(hArc₁₂'_len ▸ hi) := by
      simp [Arc₁₂']
    have hr : (T.Arc₁₂ ++ T.Arc₂₀)[i]'hi' = T.Arc₁₂[i]'hi := List.getElem_append_left hi
    rw [hl, hr] at h; exact h
  have hArc₂₀'_inj : ∀ (i : ℕ) (hi : i < T.Arc₂₀.length),
      res₀.rem_inj (Arc₂₀'[i]'(hArc₂₀'_len ▸ hi)).fst = (T.Arc₂₀[i]'hi).fst ∧
      res₀.rem_inj (Arc₂₀'[i]'(hArc₂₀'_len ▸ hi)).snd = (T.Arc₂₀[i]'hi).snd := fun i hi ↦ by
    have hi' : T.Arc₁₂.length + i < (T.Arc₁₂ ++ T.Arc₂₀).length := by
      simp only [List.length_append]; omega
    have h := res₀.rest_rem_inj (T.Arc₁₂.length + i) hi'
    have hl : res₀.rest_rem[T.Arc₁₂.length + i]'(res₀.rest_rem_len ▸ hi') =
        Arc₂₀'[i]'(hArc₂₀'_len ▸ hi) := by simp [Arc₂₀']
    have hr : (T.Arc₁₂ ++ T.Arc₂₀)[T.Arc₁₂.length + i]'hi' = T.Arc₂₀[i]'hi := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    rw [hl, hr] at h; exact h
  have hcyc_rem0 : IsFaceCycle res₀.rem.M res₀.rem.d_out (Arc₁₂' ++ (Arc₂₀' ++ [res₀.e_rem])) := by
    have h1 : res₀.rem.L = [res₀.e_rem] ++ (Arc₁₂' ++ Arc₂₀') := by
      rw [res₀.rem_cycle_eq, hrest0_eq]; rfl
    have h2 := IsFaceCycle.rotate (h1 ▸ res₀.rem.isFaceCycle)
    simpa [List.append_assoc] using h2
  let E₄ : EmbedMap hBFS := res₀.rem.withCycle (res₀.rem.M.sameFace_refl _) hcyc_rem0
  let e_back₁ : res₀.rem.G.Dart := (res₀.rem.M.facePerm ^ 2) res₀.e_rem.symm
  have hnot_rem0_s : ¬ res₀.rem.M.SameFace res₀.rem.d_out res₀.e_rem.symm :=
    res₀.rem.isFaceCycle.not_sameFace_symm res₀.rem.conn (by rw [res₀.rem_cycle_eq]; simp)
  have hnot_eb1 : ¬ E₄.M.SameFace E₄.d_out e_back₁ := fun h ↦
    hnot_rem0_s (h.trans (SameCycle.symm ⟨2, by rfl⟩))
  let d12' : res₀.rem.G.Dart := Arc₁₂'[0]'(hArc₁₂'_len.symm ▸ T.hArc₁₂_pos)
  let d20' : res₀.rem.G.Dart := Arc₂₀'[0]'(hArc₂₀'_len.symm ▸ T.hArc₂₀_pos)
  have hd12'_head : Arc₁₂'.head? = some d12' := by
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (hArc₁₂'_len.symm ▸ T.hArc₁₂_pos)),
      List.head_eq_getElem_zero]
  have hd20'_rest : (Arc₂₀' ++ [res₀.e_rem]).head? = some d20' := by
    have hpos : 0 < (Arc₂₀' ++ [res₀.e_rem]).length := by simp
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    congr 1; exact List.getElem_append_left (hArc₂₀'_len.symm ▸ T.hArc₂₀_pos)
  have heb1_fst : e_back₁.fst = d20'.fst := by
    have h2 := res₀.rem_face_inj 2
    have h0 := hArc₂₀'_inj 0 T.hArc₂₀_pos
    exact res₀.rem_inj_injective (h2.1.trans (T.hd20_fst.symm.trans h0.1.symm))
  have heb1_snd : e_back₁.snd = d12'.fst := by
    have h2 := res₀.rem_face_inj 2
    have h0 := hArc₁₂'_inj 0 T.hArc₁₂_pos
    have htri3 : (E₃.M.facePerm ^ 3) T.f₀_3 = T.f₀_3 :=
      E₃.nearTri T.f₀_3 (fun h ↦ T.hf₀_3_in h.symm)
    have hf2_snd3 : ((E₃.M.facePerm ^ 2) T.f₀_3).snd = T.f₀_3.fst := by
      have h1 := (E₃.M.facePerm_fst ((E₃.M.facePerm ^ 2) T.f₀_3)).symm
      have h3 : E₃.M.facePerm ((E₃.M.facePerm ^ 2) T.f₀_3) = T.f₀_3 := by
        rw [← Perm.mul_apply, ← pow_succ', htri3]
      rwa [h3] at h1
    exact res₀.rem_inj_injective (h2.2.trans (hf2_snd3.trans (T.hd12_fst.symm.trans h0.1.symm)))
  have hArc₁₂'_φ : E₄.φ e_back₁.fst :: Arc₁₂'.map (fun d ↦ E₄.φ d.fst) =
      D.y 2 :: T.Arc₁₂.map (fun d ↦ E₃.φ d.fst) := by
    congr 1
    · change res₀.rem.φ e_back₁.fst = D.y 2
      rw [res₀.rem_φ_eq, (res₀.rem_face_inj 2).1]; exact T.hf2_φ
    · apply List.ext_getElem
      · simp [hArc₁₂'_len]
      · intro i hi1 hi2
        have hi : i < T.Arc₁₂.length := by simpa [hArc₁₂'_len] using hi1
        simp only [List.getElem_map]
        change res₀.rem.φ (Arc₁₂'[i]'(hArc₁₂'_len ▸ hi)).fst = E₃.φ (T.Arc₁₂[i]'hi).fst
        rw [res₀.rem_φ_eq, (hArc₁₂'_inj i hi).1]
  have hnd1 : ((e_back₁.fst :: Arc₁₂'.map (·.fst)).map E₄.φ).Nodup := by
    have heq : (e_back₁.fst :: Arc₁₂'.map (·.fst)).map E₄.φ =
        D.y 2 :: T.Arc₁₂.map (fun d ↦ E₃.φ d.fst) :=
      (congrArg₂ List.cons rfl List.map_map).trans hArc₁₂'_φ
    rw [heq]; exact hnodup_of_rot _ ((D.P_V 1).length + 1) (T.hrot1.symm ▸ hnd_U₁)
  obtain ⟨res₁⟩ := extractArcChild E₄ (Arc := Arc₁₂') (Rest := Arc₂₀' ++ [res₀.e_rem])
    (d_a := d12') (d_b := d20') (e_back := e_back₁) rfl hd12'_head hd20'_rest heb1_fst heb1_snd
    hnot_eb1 hnd1
  -- Extract 2: `Arc₂₀''` from `res₁.rem` with `e_back₂ = (fp ^ 2) res₁.e_rem.symm`.
  have : Finite res₁.rem.W := res₁.rem.finiteW
  have hrest1_len : res₁.rest_rem.length = T.Arc₂₀.length + 1 := by
    rw [res₁.rest_rem_len]
    change (Arc₂₀' ++ [res₀.e_rem]).length = _
    simp [hArc₂₀'_len]
  let Arc₂₀'' : List res₁.rem.G.Dart := res₁.rest_rem.dropLast
  let e_rem0' : res₁.rem.G.Dart := res₁.rest_rem.getLast (List.ne_nil_of_length_pos (by omega))
  have hrest1_eq : res₁.rest_rem = Arc₂₀'' ++ [e_rem0'] := (List.dropLast_append_getLast _).symm
  have hArc₂₀''_len : Arc₂₀''.length = T.Arc₂₀.length := by simp [Arc₂₀'', hrest1_len]
  have he_rem0'_inj : res₁.rem_inj e_rem0'.fst = res₀.e_rem.fst ∧
      res₁.rem_inj e_rem0'.snd = res₀.e_rem.snd := by
    have hi : Arc₂₀'.length < (Arc₂₀' ++ [res₀.e_rem] : List E₄.G.Dart).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have h := res₁.rest_rem_inj Arc₂₀'.length hi
    have hl : res₁.rest_rem[Arc₂₀'.length]'(res₁.rest_rem_len ▸ hi) = e_rem0' := by
      simp [e_rem0', List.getLast_eq_getElem, hrest1_len, hArc₂₀'_len]
    have hr : (Arc₂₀' ++ [res₀.e_rem])[Arc₂₀'.length]'(by simp) = res₀.e_rem := by simp
    rw [hl] at h
    exact ⟨h.1.trans (congrArg (·.fst) hr), h.2.trans (congrArg (·.snd) hr)⟩
  have hArc₂₀''_inj : ∀ (i : ℕ) (hi : i < T.Arc₂₀.length),
      res₁.rem_inj (Arc₂₀''[i]'(hArc₂₀''_len ▸ hi)).fst = (Arc₂₀'[i]'(hArc₂₀'_len ▸ hi)).fst ∧
      res₁.rem_inj (Arc₂₀''[i]'(hArc₂₀''_len ▸ hi)).snd = (Arc₂₀'[i]'(hArc₂₀'_len ▸ hi)).snd := by
    intro i hi
    have hi' : i < (Arc₂₀' ++ [res₀.e_rem] : List E₄.G.Dart).length := by
      simp only [List.length_append, List.length_singleton, hArc₂₀'_len]; omega
    have h := res₁.rest_rem_inj i hi'
    have hl : res₁.rest_rem[i]'(res₁.rest_rem_len ▸ hi') = Arc₂₀''[i]'(hArc₂₀''_len ▸ hi) := by
      simp [Arc₂₀'']
    have hr : (Arc₂₀' ++ [res₀.e_rem])[i]'(by simp [hArc₂₀'_len]; omega) =
        Arc₂₀'[i]'(hArc₂₀'_len ▸ hi) := List.getElem_append_left (hArc₂₀'_len.symm ▸ hi)
    rw [hl] at h
    exact ⟨h.1.trans (congrArg (·.fst) hr), h.2.trans (congrArg (·.snd) hr)⟩
  have hcyc_rem1 : IsFaceCycle res₁.rem.M res₁.rem.d_out (Arc₂₀'' ++ [e_rem0', res₁.e_rem]) := by
    have h1 : res₁.rem.L = [res₁.e_rem] ++ (Arc₂₀'' ++ [e_rem0']) := by
      rw [res₁.rem_cycle_eq, hrest1_eq]; rfl
    have h2 := IsFaceCycle.rotate (h1 ▸ res₁.rem.isFaceCycle)
    simpa [List.append_assoc] using h2
  let E₅ : EmbedMap hBFS := res₁.rem.withCycle (res₁.rem.M.sameFace_refl _) hcyc_rem1
  let e_back₂ : res₁.rem.G.Dart := (res₁.rem.M.facePerm ^ 2) res₁.e_rem.symm
  have hnot_rem1_s : ¬ res₁.rem.M.SameFace res₁.rem.d_out res₁.e_rem.symm :=
    res₁.rem.isFaceCycle.not_sameFace_symm res₁.rem.conn (by rw [res₁.rem_cycle_eq]; simp)
  have hnot_eb2 : ¬ E₅.M.SameFace E₅.d_out e_back₂ := fun h ↦
    hnot_rem1_s (h.trans (SameCycle.symm ⟨2, by rfl⟩))
  let d20'' : res₁.rem.G.Dart := Arc₂₀''[0]'(hArc₂₀''_len.symm ▸ T.hArc₂₀_pos)
  have hd20''_head : Arc₂₀''.head? = some d20'' := by
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (hArc₂₀''_len.symm ▸ T.hArc₂₀_pos)),
      List.head_eq_getElem_zero]
  have htri_rem0 : (res₀.rem.M.facePerm ^ 3) res₀.e_rem.symm = res₀.e_rem.symm :=
    res₀.rem.nearTri res₀.e_rem.symm (fun h ↦ hnot_rem0_s h.symm)
  have hE4_fp1 : E₄.M.facePerm e_back₁ = res₀.e_rem.symm := by
    change res₀.rem.M.facePerm ((res₀.rem.M.facePerm ^ 2) res₀.e_rem.symm) = res₀.e_rem.symm
    rw [← Perm.mul_apply, ← pow_succ', htri_rem0]
  have hE4_fp2 : (E₄.M.facePerm ^ 2) e_back₁ = res₀.rem.M.facePerm res₀.e_rem.symm := by
    change E₄.M.facePerm (E₄.M.facePerm e_back₁) = _
    rw [hE4_fp1]; rfl
  have hrem1_fp1 : res₁.rem.M.facePerm res₁.e_rem.symm = e_rem0'.symm := by
    have h1 := res₁.rem_face_inj 1
    simp only [pow_one, hE4_fp1] at h1
    apply Dart.ext; apply Prod.ext
    · exact res₁.rem_inj_injective (h1.1.trans he_rem0'_inj.2.symm)
    · exact res₁.rem_inj_injective (h1.2.trans he_rem0'_inj.1.symm)
  have heb2_fst : e_back₂.fst = e_rem0'.fst := by
    have h2 := res₁.rem_face_inj 2
    rw [hE4_fp2] at h2
    have hfp0 : (res₀.rem.M.facePerm res₀.e_rem.symm).fst = res₀.e_rem.fst :=
      res₀.rem.M.facePerm_fst res₀.e_rem.symm
    exact res₁.rem_inj_injective (h2.1.trans (hfp0.trans he_rem0'_inj.1.symm))
  have heb2_snd : e_back₂.snd = d20''.fst := by
    have h2 := res₁.rem_face_inj 2
    rw [hE4_fp2] at h2
    have h1 := res₀.rem_face_inj 1
    simp only [pow_one] at h1
    have h0' := hArc₂₀'_inj 0 T.hArc₂₀_pos
    have h0'' := hArc₂₀''_inj 0 T.hArc₂₀_pos
    have hf1_snd3 : (E₃.M.facePerm T.f₀_3).snd = ((E₃.M.facePerm ^ 2) T.f₀_3).fst := by
      have := (E₃.M.facePerm_fst (E₃.M.facePerm T.f₀_3)).symm
      rwa [show E₃.M.facePerm (E₃.M.facePerm T.f₀_3) = (E₃.M.facePerm ^ 2) T.f₀_3 by
        rw [pow_two, Perm.mul_apply]] at this
    apply res₁.rem_inj_injective
    apply res₀.rem_inj_injective
    rw [h2.2, h1.2, hf1_snd3, ← T.hd20_fst, h0''.1, h0'.1]
  have hArc₂₀''_φ : E₅.φ e_back₂.fst :: Arc₂₀''.map (fun d ↦ E₅.φ d.fst) =
      D.y 0 :: T.Arc₂₀.map (fun d ↦ E₃.φ d.fst) := by
    congr 1
    · change res₁.rem.φ e_back₂.fst = D.y 0
      rw [res₁.rem_φ_eq, heb2_fst, he_rem0'_inj.1]
      change res₀.rem.φ res₀.e_rem.fst = D.y 0
      rw [res₀.rem_φ_eq, res₀.e_rem_inj.1]; exact T.hf0_snd_φ
    · apply List.ext_getElem
      · simp [hArc₂₀''_len]
      · intro i hi1 hi2
        have hi : i < T.Arc₂₀.length := by simpa [hArc₂₀''_len] using hi1
        simp only [List.getElem_map]
        change res₁.rem.φ (Arc₂₀''[i]'(hArc₂₀''_len ▸ hi)).fst = E₃.φ (T.Arc₂₀[i]'hi).fst
        rw [res₁.rem_φ_eq, (hArc₂₀''_inj i hi).1]
        change res₀.rem.φ (Arc₂₀'[i]'(hArc₂₀'_len ▸ hi)).fst = E₃.φ (T.Arc₂₀[i]'hi).fst
        rw [res₀.rem_φ_eq, (hArc₂₀'_inj i hi).1]
  have hnd2 : ((e_back₂.fst :: Arc₂₀''.map (·.fst)).map E₅.φ).Nodup := by
    have heq : (e_back₂.fst :: Arc₂₀''.map (·.fst)).map E₅.φ =
        D.y 0 :: T.Arc₂₀.map (fun d ↦ E₃.φ d.fst) :=
      (congrArg₂ List.cons rfl List.map_map).trans hArc₂₀''_φ
    rw [heq]; exact hnodup_of_rot _ ((D.P_V 2).length + 1) (T.hrot2.symm ▸ hnd_U₂)
  obtain ⟨res₂⟩ := extractArcChild E₅ (Arc := Arc₂₀'') (Rest := [e_rem0', res₁.e_rem])
    (d_a := d20'') (d_b := e_rem0') (e_back := e_back₂) rfl hd20''_head rfl heb2_fst heb2_snd
    hnot_eb2 hnd2
  -- Close `res₂.rem.innerVerts = ∅` via `onOuter_of_triangle_outer_eq_inner`.
  have hrem2_empty : res₂.rem.innerVerts = ∅ := by
    have : Finite res₂.rem.W := res₂.rem.finiteW
    have hlen2 : res₂.rest_rem.length = 2 := by rw [res₂.rest_rem_len]; rfl
    let e0'' : res₂.rem.G.Dart := res₂.rest_rem[0]'(by omega)
    let e1' : res₂.rem.G.Dart := res₂.rest_rem[1]'(by omega)
    have hrest2_eq : res₂.rest_rem = [e0'', e1'] := by
      apply List.ext_getElem
      · simp [hlen2]
      · intro i hi1 hi2
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    have hcyc_fin : IsFaceCycle res₂.rem.M res₂.e_rem [res₂.e_rem, e0'', e1'] := by
      have := res₂.rem.isFaceCycle
      rw [res₂.rem_cycle_eq, hrest2_eq, res₂.rem_d_out_eq] at this; exact this
    have htri_rem1 : (res₁.rem.M.facePerm ^ 3) res₁.e_rem.symm = res₁.e_rem.symm :=
      res₁.rem.nearTri res₁.e_rem.symm (fun h ↦ hnot_rem1_s h.symm)
    have hE5_fp1 : E₅.M.facePerm e_back₂ = res₁.e_rem.symm := by
      change res₁.rem.M.facePerm ((res₁.rem.M.facePerm ^ 2) res₁.e_rem.symm) = res₁.e_rem.symm
      rw [← Perm.mul_apply, ← pow_succ', htri_rem1]
    have hE5_fp2 : (E₅.M.facePerm ^ 2) e_back₂ = e_rem0'.symm := by
      change E₅.M.facePerm (E₅.M.facePerm e_back₂) = e_rem0'.symm
      rw [hE5_fp1]; exact hrem1_fp1
    have hlt0 : 0 < ([e_rem0', res₁.e_rem] : List E₅.G.Dart).length := by change 0 < 2; omega
    have hlt1 : 1 < ([e_rem0', res₁.e_rem] : List E₅.G.Dart).length := by change 1 < 2; omega
    have he0''_inj := res₂.rest_rem_inj 0 hlt0
    have he1'_inj := res₂.rest_rem_inj 1 hlt1
    have hfp1 : res₂.rem.M.facePerm res₂.e_rem.symm = e1'.symm := by
      have h1 := res₂.rem_face_inj 1
      simp only [pow_one, hE5_fp1] at h1
      apply Dart.ext; apply Prod.ext
      · exact res₂.rem_inj_injective (h1.1.trans he1'_inj.2.symm)
      · exact res₂.rem_inj_injective (h1.2.trans he1'_inj.1.symm)
    have hfp2 : res₂.rem.M.facePerm e1'.symm = e0''.symm := by
      have h2 := res₂.rem_face_inj 2
      rw [pow_two, Perm.mul_apply, hfp1, hE5_fp2] at h2
      apply Dart.ext; apply Prod.ext
      · exact res₂.rem_inj_injective (h2.1.trans he0''_inj.2.symm)
      · exact res₂.rem_inj_injective (h2.2.trans he0''_inj.1.symm)
    have hnot_rem2 : ¬ res₂.rem.M.SameFace res₂.rem.d_out res₂.e_rem.symm :=
      res₂.rem.isFaceCycle.not_sameFace_symm res₂.rem.conn (by rw [res₂.rem_cycle_eq]; simp)
    have htri2 : (res₂.rem.M.facePerm ^ 3) res₂.e_rem.symm = res₂.e_rem.symm :=
      res₂.rem.nearTri res₂.e_rem.symm (fun h ↦ hnot_rem2 h.symm)
    have hfp3 : res₂.rem.M.facePerm e0''.symm = res₂.e_rem.symm := by
      rw [← hfp2, ← hfp1]
      change (res₂.rem.M.facePerm ^ 3) res₂.e_rem.symm = res₂.e_rem.symm
      exact htri2
    have hall := onOuter_of_triangle_outer_eq_inner res₂.rem.conn res₂.rem.M hcyc_fin
      ⟨hfp1, hfp2, hfp3⟩
    ext v
    simp only [EmbedMap.mem_innerVerts_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx
    exact (hx (res₂.rem_d_out_eq.symm ▸ hall x)).elim
  -- Build `ch₀, ch₁, ch₂` and assemble `TripodStepResult R`!
  have hU0_eq : (E₃.φ T.f₀_3.fst :: T.Arc₀₁.map (fun d ↦ E₃.φ d.fst)).drop ((D.P_V 0).length + 1) ++
      (E₃.φ T.f₀_3.fst :: T.Arc₀₁.map (fun d ↦ E₃.φ d.fst)).take ((D.P_V 0).length + 1) =
      U₀ 0 ++ U₀ 1 ++ U₀ 2 := by rw [T.hf0_φ]; exact T.hrot0
  have hU1_eq : (E₄.φ e_back₁.fst :: Arc₁₂'.map (fun d ↦ E₄.φ d.fst)).drop ((D.P_V 1).length + 1) ++
      (E₄.φ e_back₁.fst :: Arc₁₂'.map (fun d ↦ E₄.φ d.fst)).take ((D.P_V 1).length + 1) =
      U₁ 0 ++ U₁ 1 ++ U₁ 2 := by rw [hArc₁₂'_φ]; exact T.hrot1
  have hU2_eq :
      (E₅.φ e_back₂.fst :: Arc₂₀''.map (fun d ↦ E₅.φ d.fst)).drop ((D.P_V 2).length + 1) ++
      (E₅.φ e_back₂.fst :: Arc₂₀''.map (fun d ↦ E₅.φ d.fst)).take ((D.P_V 2).length + 1) =
      U₂ 0 ++ U₂ 1 ++ U₂ 2 := by rw [hArc₂₀''_φ]; exact T.hrot2
  let ch₀ := res₀.toChildRegion ((D.P_V 0).length + 1) U₀ hU0_eq
  let ch₁ := res₁.toChildRegion ((D.P_V 1).length + 1) U₁ hU1_eq
  let ch₂ := res₂.toChildRegion ((D.P_V 2).length + 1) U₂ hU2_eq
  have h2_eq_rem1 : res₂.childInnerVerts = res₁.rem.innerVerts := by
    have h := res₂.childInnerVerts_union_rem; rw [hrem2_empty, Set.union_empty] at h; exact h
  have h12_disj : Disjoint res₁.childInnerVerts res₂.childInnerVerts := by
    rw [h2_eq_rem1]; exact res₁.childInnerVerts_disjoint_rem
  have h12_union : res₁.childInnerVerts ∪ res₂.childInnerVerts = res₀.rem.innerVerts := by
    rw [h2_eq_rem1]; exact res₁.childInnerVerts_union_rem
  have h01_disj : Disjoint res₀.childInnerVerts res₁.childInnerVerts :=
    res₀.childInnerVerts_disjoint_rem.mono_right (h12_union ▸ Set.subset_union_left)
  have h02_disj : Disjoint res₀.childInnerVerts res₂.childInnerVerts :=
    res₀.childInnerVerts_disjoint_rem.mono_right (h12_union ▸ Set.subset_union_right)
  have h012_union : res₀.childInnerVerts ∪ (res₁.childInnerVerts ∪ res₂.childInnerVerts) =
      E₃.innerVerts := by rw [h12_union]; exact res₀.childInnerVerts_union_rem
  have hsub_E₃ : ∀ v ∈ E₃.innerVerts, v ∈ R.E.innerVerts := fun v hv ↦ (T.hE₃_in v).mp hv |>.1
  have hdisj_E₃ : ∀ (t : Fin 3) (v : V), v ∈ E₃.innerVerts → v ∉ D.P_V t := fun t v hv ↦ by
    have h := (T.hE₃_in v).mp hv
    fin_cases t
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have h0_sub_E3 : res₀.childInnerVerts ⊆ E₃.innerVerts := h012_union ▸ Set.subset_union_left
  have h1_sub_E3 : res₁.childInnerVerts ⊆ E₃.innerVerts :=
    h012_union ▸ Set.subset_union_of_subset_right Set.subset_union_left _
  have h2_sub_E3 : res₂.childInnerVerts ⊆ E₃.innerVerts :=
    h012_union ▸ Set.subset_union_of_subset_right Set.subset_union_right _
  refine ⟨{
    paths := D.P_V
    paths_sub_in := fun s v hv ↦ by
      have := bfsDownPath_not_mem_B hBFS B hrootB (D.hPV_eq s ▸ hv); simpa [B] using this
    paths_disjoint := D.hPV_disj
    paths_dist_inj := fun s {_ _} hu hv hd ↦
      bfsChain_dist_inj hBFS (bfsDownPath_subset_bfsChain hBFS B hrootB (D.hPV_eq s ▸ hu))
        (bfsDownPath_subset_bfsChain hBFS B hrootB (D.hPV_eq s ▸ hv)) hd
    no_crossing := D.hno_cross
    splitIdx := D.idx
    child := ![ch₀, ch₁, ch₂]
    child_dartCount := fun s R_s hcs ↦ by
      fin_cases s
      · exact (res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).2.1.trans_eq T.hE₃_dc
      · exact (res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).2.1.trans
          (res₀.rem_dartCount_le.trans_eq T.hE₃_dc)
      · exact (res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).2.1.trans
          (res₁.rem_dartCount_le.trans (res₀.rem_dartCount_le.trans_eq T.hE₃_dc))
    child_U0 := fun s R_s hcs ↦ by
      fin_cases s
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).1]; rfl
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).1]; rfl
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).1]; rfl
    child_U1 := fun s R_s hcs ↦ by
      fin_cases s
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).1]; rfl
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).1]; rfl
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).1]; rfl
    child_U2 := fun s R_s hcs ↦ by
      fin_cases s
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).1]; rfl
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).1]; rfl
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).1]; rfl
    child_inner_sub := fun s R_s hcs ↦ by
      fin_cases s
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).2.2]
        exact fun v hv ↦ hsub_E₃ v (h0_sub_E3 hv)
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).2.2]
        exact fun v hv ↦ hsub_E₃ v (h1_sub_E3 hv)
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).2.2]
        exact fun v hv ↦ hsub_E₃ v (h2_sub_E3 hv)
    child_inner_disj_paths := fun s t R_s hcs v hv ↦ by
      fin_cases s
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).2.2] at hv
        exact hdisj_E₃ t v (h0_sub_E3 hv)
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).2.2] at hv
        exact hdisj_E₃ t v (h1_sub_E3 hv)
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).2.2] at hv
        exact hdisj_E₃ t v (h2_sub_E3 hv)
    child_inner_disj_child := fun s t R_s R_t hst hcs hct ↦ by
      fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).2.2,
          (res₁.toChildRegion_eq_some _ U₁ hU1_eq hct).2.2]; exact h01_disj
      · rw [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hcs).2.2,
          (res₂.toChildRegion_eq_some _ U₂ hU2_eq hct).2.2]; exact h02_disj
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).2.2,
          (res₀.toChildRegion_eq_some _ U₀ hU0_eq hct).2.2]; exact h01_disj.symm
      · exact (hst rfl).elim
      · rw [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hcs).2.2,
          (res₂.toChildRegion_eq_some _ U₂ hU2_eq hct).2.2]; exact h12_disj
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).2.2,
          (res₀.toChildRegion_eq_some _ U₀ hU0_eq hct).2.2]; exact h02_disj.symm
      · rw [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hcs).2.2,
          (res₁.toChildRegion_eq_some _ U₁ hU1_eq hct).2.2]; exact h12_disj.symm
      · exact (hst rfl).elim
    inner_cover := fun v hv ↦ by
      by_cases hp0 : v ∈ D.P_V 0
      · exact Or.inl ⟨0, hp0⟩
      · by_cases hp1 : v ∈ D.P_V 1
        · exact Or.inl ⟨1, hp1⟩
        · by_cases hp2 : v ∈ D.P_V 2
          · exact Or.inl ⟨2, hp2⟩
          · have hv3 : v ∈ E₃.innerVerts := (T.hE₃_in v).mpr ⟨hv, hp0, hp1, hp2⟩
            rw [← h012_union] at hv3
            rcases hv3 with hv0 | (hv1 | hv2)
            · cases hch : ch₀ with
              | none => exact ((res₀.toChildRegion_eq_none _ U₀ hU0_eq hch) ▸ hv0).elim
              | some R0 =>
                refine Or.inr ⟨0, R0, rfl, ?_⟩
                rwa [(res₀.toChildRegion_eq_some _ U₀ hU0_eq hch).2.2]
            · cases hch : ch₁ with
              | none => exact ((res₁.toChildRegion_eq_none _ U₁ hU1_eq hch) ▸ hv1).elim
              | some R1 =>
                refine Or.inr ⟨1, R1, rfl, ?_⟩
                rwa [(res₁.toChildRegion_eq_some _ U₁ hU1_eq hch).2.2]
            · cases hch : ch₂ with
              | none => exact ((res₂.toChildRegion_eq_none _ U₂ hU2_eq hch) ▸ hv2).elim
              | some R2 =>
                refine Or.inr ⟨2, R2, rfl, ?_⟩
                rwa [(res₂.toChildRegion_eq_some _ U₂ hU2_eq hch).2.2]
  }⟩

/-! ### Public `3`-Arc Sperner Step and Unified `tripodStep` -/

/-- `3`-arc Sperner decomposition step: given a Wagner-planar ambient graph `H` and a
`RegionState R` with all three boundary arcs `U 0, U 1, U 2` nonempty, apply the oriented Sperner
lemma to locate an interior rainbow triangle `(y₁ → y₀ → y₂ → y₁)`, slit its `3` vertical BFS paths
sequentially, and extract up to `3` strictly smaller child `RegionState`s. -/
theorem tripodStep_threeArc {V : Type u} [Finite V] {H T_bfs : SimpleGraph V} {root : V}
    (hW : H.IsWagnerPlanar) {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS)
    (hU0 : R.U 0 ≠ []) (hU1 : R.U 1 ≠ []) (hU2 : R.U 2 ≠ []) :
    Nonempty (TripodStepResult R) := by
  obtain ⟨D⟩ := sperner_rainbow_data hW R hU0 hU1 hU2
  obtain ⟨T1⟩ := slit0_prepare D
  obtain ⟨T2⟩ := slit1_step T1
  obtain ⟨T⟩ := slit2_finish T2
  exact extract_three_arcs T

/-- Unified single recursive tripod decomposition step valid for every `RegionState R`
(`1`, `2`, or `3` nonempty boundary arcs). -/
theorem tripodStep {V : Type u} [Finite V] {H T_bfs : SimpleGraph V} {root : V}
    (hW : H.IsWagnerPlanar) {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) :
    Nonempty (TripodStepResult R) := by
  by_cases h2 : R.U 2 = []
  · exact tripodStep_twoArc R h2
  · by_cases h0 : R.U 0 = []
    · obtain ⟨res⟩ := tripodStep_twoArc R.rotateLeft (by simpa [RegionState.rotateLeft_U] using h0)
      exact ⟨res.unrotateLeft⟩
    · by_cases h1 : R.U 1 = []
      · obtain ⟨res⟩ := tripodStep_twoArc R.rotateLeft.rotateLeft
          (by simpa [RegionState.rotateLeft_U] using h1)
        exact ⟨res.unrotateLeft.unrotateLeft⟩
      · exact tripodStep_threeArc hW R h0 h1 h2

end Papers.arxiv_2106_08003
