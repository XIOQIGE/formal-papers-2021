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

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import Papers.arxiv_2106_08003.TripodSlitPath

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Geometric Primitives for Planar Near-Triangulation Regions

This module provides four planar-map primitives used by the recursive tripod decomposition
(`TripodDecomposition.lean`) for Section 4.3 (`sec:planar-refine`) of Bekos, Gronemann, and
Raftopoulou, *On the Queue Number of Planar Graphs* (`arXiv:2106.08003`):

## Main definitions

* `Papers.arxiv_2106_08003.innerDartCount`: the number of non-outer darts of a planar map.
* `Papers.arxiv_2106_08003.PullbackRegion`: transport of a `2`-connected near-triangulation along
  an injective homomorphism into an ambient graph `H`.

## Main results

* `Papers.arxiv_2106_08003.sperner_oriented_rainbow_triangle`: signed Sperner lemma on a
  `2`-connected near-triangulation returning an interior triangle with the exact cyclic color order
  `1 → 0 → 2 → 1`.
* `Papers.arxiv_2106_08003.chordSplit_outerCycles`: exact outer dart cycles, near-triangulation
  inheritance, and strict `innerDartCount` decrease (`+ 3 ≤`) for both pieces of a `ChordSplit`.
* `Papers.arxiv_2106_08003.pullbackRegion`: constructs a `PullbackRegion` via `PlanarMap.ofIso`.
* `Papers.arxiv_2106_08003.onOuter_of_triangle_outer_eq_inner`: if a `3`-cycle outer face shares
  all three edges with a single interior face, every vertex lies on the outer face.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

/-- Number of darts not lying on the outer face of `(G, M)` containing `d_out`. -/
@[expose] noncomputable def innerDartCount {W : Type u} {G : SimpleGraph W}
    (M : PlanarMap G) (d_out : G.Dart) : ℕ :=
  Nat.card { d : G.Dart // ¬ M.SameFace d_out d }

/-- Cardinality characterization of `innerDartCount`. -/
theorem innerDartCount_eq_natCard {W : Type u} {G : SimpleGraph W}
    (M : PlanarMap G) (d_out : G.Dart) :
    innerDartCount M d_out = Nat.card { d : G.Dart // ¬ M.SameFace d_out d } := rfl

/-! ### 1. Oriented Sperner Lemma on a Near-Triangulation -/

section OrientedSperner

/-- Signed Sperner weight of a dart under a `3`-coloring: `+1` on `0 → 1`, `-1` on `1 → 0`,
and `0` otherwise. -/
@[expose] def spernerWeight {W : Type u} {G : SimpleGraph W} (c : W → Fin 3) (d : G.Dart) : ℤ :=
  if c d.fst = 0 ∧ c d.snd = 1 then 1
  else if c d.fst = 1 ∧ c d.snd = 0 then -1
  else 0

/-- Sperner weight of a `0 → 1` dart is `+1`. -/
theorem spernerWeight_eq_one {W : Type u} {G : SimpleGraph W} {c : W → Fin 3} {d : G.Dart}
    (h0 : c d.fst = 0) (h1 : c d.snd = 1) : spernerWeight c d = 1 := by
  simp [spernerWeight, h0, h1]

/-- Sperner weight vanishes whenever neither `0 → 1` nor `1 → 0` holds. -/
theorem spernerWeight_eq_zero {W : Type u} {G : SimpleGraph W} {c : W → Fin 3} {d : G.Dart}
    (h01 : ¬ (c d.fst = 0 ∧ c d.snd = 1)) (h10 : ¬ (c d.fst = 1 ∧ c d.snd = 0)) :
    spernerWeight c d = 0 := by
  simp [spernerWeight, h01, h10]

private lemma spernerWeight_symm {W : Type u} {G : SimpleGraph W} (c : W → Fin 3) (d : G.Dart) :
    spernerWeight c d.symm = - spernerWeight c d := by
  dsimp only [spernerWeight]
  change (if c d.snd = 0 ∧ c d.fst = 1 then (1 : ℤ)
    else if c d.snd = 1 ∧ c d.fst = 0 then -1 else 0) = _
  split_ifs <;> simp_all

/-- **Oriented Sperner Lemma on a Near-Triangulation**: if the signed count of `0 → 1` minus
`1 → 0` outer darts equals `+1`, there exists an interior triangular face `(y₁ → y₀ → y₂ → y₁)`
carrying colors `1, 0, 2` in `M.facePerm` cyclic order. -/
theorem sperner_oriented_rainbow_triangle {W : Type u} [Finite W] {G : SimpleGraph W}
    (M : PlanarMap G) {d_out : G.Dart} {L : List G.Dart} (hL : IsFaceCycle M d_out L)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    (c : W → Fin 3)
    (hsum_outer : (L.map (spernerWeight c)).sum = 1) :
    ∃ f : G.Dart, ¬ M.SameFace d_out f ∧
      c f.fst = 1 ∧ c (M.facePerm f).fst = 0 ∧ c ((M.facePerm ^ 2) f).fst = 2 := by
  classical
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite G.Dart
  -- Total signed weight over all darts is `0` by dart reversal.
  have hsum_all : ∑ d : G.Dart, spernerWeight c d = 0 := by
    have hbij : ∑ d : G.Dart, spernerWeight c d.symm = ∑ d : G.Dart, spernerWeight c d :=
      Fintype.sum_equiv G.dartSymmPerm _ _ (fun _ ↦ rfl)
    have hneg : ∑ d : G.Dart, spernerWeight c d.symm = - ∑ d : G.Dart, spernerWeight c d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ spernerWeight_symm c d
    omega
  let Sout : Finset G.Dart := Finset.univ.filter fun d ↦ M.SameFace d_out d
  let Sin : Finset G.Dart := Finset.univ.filter fun d ↦ ¬ M.SameFace d_out d
  have hSout_eq : Sout = L.toFinset := by
    ext d; simp only [Sout, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (hL.2.2.1 d).symm
  have hsum_out : ∑ d ∈ Sout, spernerWeight c d = 1 := by
    rw [hSout_eq, List.sum_toFinset _ hL.2.1]
    simpa [List.map_map] using hsum_outer
  have hpart : ∑ d : G.Dart, spernerWeight c d =
      ∑ d ∈ Sout, spernerWeight c d + ∑ d ∈ Sin, spernerWeight c d := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d ↦ M.SameFace d_out d)]
  have hsum_in : ∑ d ∈ Sin, spernerWeight c d = -1 := by omega
  -- `M.facePerm` permutes `Sin`, so summing `w d + w (fp d) + w (fp^2 d)` over `Sin` gives `-3`.
  have hfp_sin : ∀ d, d ∈ Sin → M.facePerm d ∈ Sin := by
    intro d hd
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact fun h ↦ hd (h.trans (SameCycle.symm ⟨1, by simp⟩))
  have hsum_fp1 : ∑ d ∈ Sin, spernerWeight c (M.facePerm d) = ∑ d ∈ Sin, spernerWeight c d := by
    refine Finset.sum_bij (fun d _ ↦ M.facePerm d) (fun d hd ↦ hfp_sin d hd)
      (fun _ _ _ _ h ↦ M.facePerm.injective h) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
    refine ⟨M.facePerm⁻¹ d, ?_, by simp⟩
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact fun h ↦ hd (h.trans ⟨1, by simp⟩)
  have hsum_fp2 :
      ∑ d ∈ Sin, spernerWeight c ((M.facePerm ^ 2) d) = ∑ d ∈ Sin, spernerWeight c d := by
    have h1 : ∑ d ∈ Sin, spernerWeight c ((M.facePerm ^ 2) d) =
        ∑ d ∈ Sin, spernerWeight c (M.facePerm (M.facePerm d)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [pow_two, Perm.mul_apply]
    rw [h1]
    refine (Finset.sum_bij (fun d _ ↦ M.facePerm d) (fun d hd ↦ hfp_sin d hd)
      (fun _ _ _ _ h ↦ M.facePerm.injective h) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)).trans hsum_fp1
    refine ⟨M.facePerm⁻¹ d, ?_, by simp⟩
    simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact fun h ↦ hd (h.trans ⟨1, by simp⟩)
  have hsum_tri : ∑ d ∈ Sin,
      (spernerWeight c d + spernerWeight c (M.facePerm d) +
        spernerWeight c ((M.facePerm ^ 2) d)) = -3 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_fp1, hsum_fp2, hsum_in]
    omega
  have hex : ∃ d ∈ Sin,
      spernerWeight c d + spernerWeight c (M.facePerm d) +
        spernerWeight c ((M.facePerm ^ 2) d) < 0 := by
    by_contra hall
    push Not at hall
    have hge : 0 ≤ ∑ d ∈ Sin,
        (spernerWeight c d + spernerWeight c (M.facePerm d) +
          spernerWeight c ((M.facePerm ^ 2) d)) :=
      Finset.sum_nonneg hall
    omega
  obtain ⟨d, hd_in, hneg⟩ := hex
  have hnd : ¬ M.SameFace d_out d := (Finset.mem_filter.mp hd_in).2
  have h3 : (M.facePerm ^ 3) d = d := htri d (fun h ↦ hnd h.symm)
  set d₁ := M.facePerm d
  set d₂ := (M.facePerm ^ 2) d
  have hd_snd : d.snd = d₁.fst := (M.facePerm_fst d).symm
  have hd1_snd : d₁.snd = d₂.fst := by
    have := (M.facePerm_fst d₁).symm
    have heq : M.facePerm d₁ = d₂ := by dsimp only [d₁, d₂]; rw [pow_two, Perm.mul_apply]
    rwa [heq] at this
  have hd2_snd : d₂.snd = d.fst := by
    have := (M.facePerm_fst d₂).symm
    have heq : M.facePerm d₂ = d := by
      dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_succ', h3]
    rwa [heq] at this
  have hd1_fp : M.facePerm d₁ = d₂ := by dsimp only [d₁, d₂]; rw [pow_two, Perm.mul_apply]
  have hd2_fp : M.facePerm d₂ = d := by
    dsimp only [d₂]; rw [← Perm.mul_apply, ← pow_succ', h3]
  have hnd1 : ¬ M.SameFace d_out d₁ := fun h ↦ hnd (h.trans (SameCycle.symm ⟨1, by simp [d₁]⟩))
  have hnd2 : ¬ M.SameFace d_out d₂ := fun h ↦ hnd (h.trans (SameCycle.symm ⟨2, by simp [d₂]⟩))
  have hfp2_d1 : (M.facePerm ^ 2) d₁ = d := by rw [pow_two, Perm.mul_apply, hd1_fp, hd2_fp]
  have hfp2_d2 : (M.facePerm ^ 2) d₂ = d₁ := by rw [pow_two, Perm.mul_apply, hd2_fp]
  dsimp only [spernerWeight] at hneg
  rw [hd_snd, hd1_snd, hd2_snd] at hneg
  generalize hca : c d.fst = ca at hneg
  generalize hcb : c d₁.fst = cb at hneg
  generalize hcc : c d₂.fst = cc at hneg
  fin_cases ca <;> fin_cases cb <;> fin_cases cc <;> simp at hneg
  · exact ⟨d₂, hnd2, hcc, by rw [hd2_fp]; exact hca, by rw [hfp2_d2]; exact hcb⟩
  · exact ⟨d, hnd, hca, hcb, hcc⟩
  · exact ⟨d₁, hnd1, hcb, by rw [hd1_fp]; exact hcc, by rw [hfp2_d1]; exact hca⟩

end OrientedSperner

/-! ### 2. `ChordSplit` Outer Cycles and Strict `innerDartCount` Decrease -/

section ChordSplitCycles

/-- Every dart in the two arcs of a `ChordSplit` lifts to the respective induced subgraph,
forming exact `IsFaceCycle`s with `e₁` and `e₂`, inheriting near-triangulation, and strictly
decreasing `innerDartCount` by at least `3` on each side. -/
theorem chordSplit_outerCycles {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {b_u b_w e : G.Dart}
    {L₁ L₂ : List G.Dart}
    (hL : IsFaceCycle M b_u (L₁ ++ L₂))
    (hL₁_head : L₁.head? = some b_u) (hL₂_head : L₂.head? = some b_w)
    (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    (∃ L₁' : List (G.induce cs.V₁).Dart,
      L₁'.map (dartIncl G cs.V₁) = L₁ ∧
      IsFaceCycle cs.M₁ e₁ (e₁ :: L₁')) ∧
    (∃ L₂' : List (G.induce cs.V₂).Dart,
      L₂'.map (dartIncl G cs.V₂) = L₂ ∧
      IsFaceCycle cs.M₂ e₂ (e₂ :: L₂')) ∧
    innerDartCount cs.M₁ e₁ + 3 ≤ innerDartCount M b_u ∧
    innerDartCount cs.M₂ e₂ + 3 ≤ innerDartCount M b_u := by
  let _ : Finite G.Dart := M.finite_dart
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₁ e₂
  have hL₁_ne : L₁ ≠ [] := fun h ↦ by simp [h] at hL₁_head
  have hL₂_ne : L₂ ≠ [] := fun h ↦ by simp [h] at hL₂_head
  have hL₁_pos : 0 < L₁.length := List.length_pos_of_ne_nil hL₁_ne
  have hL₂_pos : 0 < L₂.length := List.length_pos_of_ne_nil hL₂_ne
  have hL₁_0 : L₁[0]'hL₁_pos = b_u := by
    cases L₁ with
    | nil => exact (hL₁_ne rfl).elim
    | cons _ _ => exact Option.some.inj hL₁_head
  have hL₂_0 : L₂[0]'hL₂_pos = b_w := by
    cases L₂ with
    | nil => exact (hL₂_ne rfl).elim
    | cons _ _ => exact Option.some.inj hL₂_head
  have hnd_fst := hL.fst_nodup h2
  -- Show that every dart in `L₁` lifts uniquely into `cs.M₁` (same face as `e₁`),
  -- and every dart in `L₂` lifts uniquely into `cs.M₂` (same face as `e₂`).
  have hnot_inter₁ : ∀ (i : ℕ) (hi : i < L₁.length), 0 < i →
      (L₁[i]'hi).fst ≠ e.fst ∧ (L₁[i]'hi).fst ≠ e.snd := by
    intro i hi hpos
    have hidx_len : L₁.length < (L₁ ++ L₂).length := by simp; omega
    constructor
    · intro h
      have h0 : ((L₁ ++ L₂).map (·.fst))[0]'(by simp; omega) = e.fst := by
        simp only [List.getElem_map, List.getElem_append_left hL₁_pos, hL₁_0, hu]
      have hi' : ((L₁ ++ L₂).map (·.fst))[i]'(by simp; omega) = e.fst := by
        simp only [List.getElem_map, List.getElem_append_left hi, h]
      have := (List.Nodup.getElem_inj_iff hnd_fst).mp (hi'.trans h0.symm)
      omega
    · intro h
      have h2' : ((L₁ ++ L₂).map (·.fst))[L₁.length]'(by simp; omega) = e.snd := by
        simp only [List.getElem_map, List.getElem_append_right le_rfl, Nat.sub_self, hL₂_0, hw]
      have hi' : ((L₁ ++ L₂).map (·.fst))[i]'(by simp; omega) = e.snd := by
        simp only [List.getElem_map, List.getElem_append_left hi, h]
      have := (List.Nodup.getElem_inj_iff hnd_fst).mp (hi'.trans h2'.symm)
      omega
  have hnot_inter₂ : ∀ (i : ℕ) (hi : i < L₂.length), 0 < i →
      (L₂[i]'hi).fst ≠ e.fst ∧ (L₂[i]'hi).fst ≠ e.snd := by
    intro i hi hpos
    constructor
    · intro h
      have h0 : ((L₁ ++ L₂).map (·.fst))[0]'(by simp; omega) = e.fst := by
        simp only [List.getElem_map, List.getElem_append_left hL₁_pos, hL₁_0, hu]
      have hi' : ((L₁ ++ L₂).map (·.fst))[L₁.length + i]'(by simp; omega) = e.fst := by
        simp only [List.getElem_map, List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, h]
      have := (List.Nodup.getElem_inj_iff hnd_fst).mp (hi'.trans h0.symm)
      omega
    · intro h
      have h2' : ((L₁ ++ L₂).map (·.fst))[L₁.length]'(by simp; omega) = e.snd := by
        simp only [List.getElem_map, List.getElem_append_right le_rfl, Nat.sub_self, hL₂_0, hw]
      have hi' : ((L₁ ++ L₂).map (·.fst))[L₁.length + i]'(by simp; omega) = e.snd := by
        simp only [List.getElem_map, List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, h]
      have := (List.Nodup.getElem_inj_iff hnd_fst).mp (hi'.trans h2'.symm)
      omega
  have hL₁_snd : ∀ (i : ℕ) (hi : i < L₁.length),
      (L₁[i]'hi).snd =
        if h : i + 1 < L₁.length then (L₁[i + 1]'h).fst else e.snd := by
    intro i hi
    have hstep := hL.snd_eq_next_fst i (by simp; omega)
    rw [List.getElem_append_left hi] at hstep
    split_ifs with hlt
    · have hmod : (i + 1) % (L₁ ++ L₂).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
      simpa only [hmod, List.getElem_append_left hlt] using hstep
    · have hi_eq : i + 1 = L₁.length := by omega
      have hmod : (i + 1) % (L₁ ++ L₂).length = L₁.length := by
        rw [hi_eq, Nat.mod_eq_of_lt (by simp; omega)]
      simp only [hmod, List.getElem_append_right le_rfl, Nat.sub_self, hL₂_0, hw] at hstep
      exact hstep
  have hL₂_snd : ∀ (i : ℕ) (hi : i < L₂.length),
      (L₂[i]'hi).snd =
        if h : i + 1 < L₂.length then (L₂[i + 1]'h).fst else e.fst := by
    intro i hi
    have hstep := hL.snd_eq_next_fst (L₁.length + i) (by simp; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hstep
    split_ifs with hlt
    · have hmod : (L₁.length + i + 1) % (L₁ ++ L₂).length = L₁.length + (i + 1) := by
        rw [Nat.add_assoc, Nat.mod_eq_of_lt (by simp; omega)]
      simp only [hmod, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hstep
      exact hstep
    · have hi_eq : L₁.length + i + 1 = (L₁ ++ L₂).length := by simp; omega
      have hmod : (L₁.length + i + 1) % (L₁ ++ L₂).length = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [hmod, List.getElem_append_left hL₁_pos, hL₁_0, hu] at hstep
      exact hstep
  -- Lift `L₁` inductively into `cs.M₁`.
  have hlift₁ : ∀ (i : ℕ) (hi : i < L₁.length),
      ∃ d₁ : (G.induce cs.V₁).Dart, dartIncl G cs.V₁ d₁ = L₁[i]'hi ∧ cs.M₁.SameFace d₁ e₁ ∧
        (i + 1 < L₁.length → (L₁[i]'hi).snd ∈ cs.V₁ ∧ (L₁[i]'hi).snd ∉ cs.V₂) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hsf : M.SameFace (L₁[0]'hi) b_u := by rw [hL₁_0]; exact M.sameFace_refl b_u
      rcases cs.outer_mem_or (L₁[0]'hi) hsf with ⟨d₁, hd₁, hsf₁⟩ | ⟨d₂, hd₂, _⟩
      · exact ⟨d₁, hd₁, hsf₁, fun _ ↦ by rw [hL₁_0]; exact cs.bu_snd_mem⟩
      · exfalso
        have hsnd : b_u.snd = d₂.snd.1 :=
          congrArg (fun d : G.Dart ↦ d.snd) (hL₁_0.symm.trans hd₂.symm)
        exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.2)
    | succ k ih =>
      intro hi
      obtain ⟨_, _, _, hprev⟩ := ih (by omega)
      have ⟨hv1, hv2⟩ := hprev hi
      have hfst_eq : (L₁[k + 1]'hi).fst = (L₁[k]'(by omega)).snd := by
        have h := hL₁_snd k (by omega)
        simp only [hi, ↓reduceDIte] at h
        exact h.symm
      have hsf : M.SameFace (L₁[k + 1]'hi) b_u :=
        ((hL.2.2.1 _).mp (List.mem_append_left _ (List.getElem_mem hi))).symm
      rcases cs.outer_mem_or (L₁[k + 1]'hi) hsf with ⟨d₁, hd₁, hsf₁⟩ | ⟨d₂, hd₂, _⟩
      · refine ⟨d₁, hd₁, hsf₁, fun hlt ↦ ?_⟩
        have hsnd1 : (L₁[k + 1]'hi).snd ∈ cs.V₁ := by
          rw [← hd₁]; exact d₁.snd.2
        refine ⟨hsnd1, fun hsnd2 ↦ ?_⟩
        have hinter : (L₁[k + 1]'hi).snd ∈ cs.V₁ ∩ cs.V₂ := ⟨hsnd1, hsnd2⟩
        rw [cs.inter_eq] at hinter
        have hns := hL₁_snd (k + 1) hi
        simp only [hlt, ↓reduceDIte] at hns
        rw [hns] at hinter
        have ⟨h1, h2'⟩ := hnot_inter₁ (k + 2) hlt (by omega)
        rcases hinter with h | h
        · exact h1 h
        · exact h2' h
      · exfalso
        have hmem2 : (L₁[k + 1]'hi).fst ∈ cs.V₂ := by
          rw [← hd₂]; exact d₂.fst.2
        exact hv2 (hfst_eq ▸ hmem2)
  -- Lift `L₂` inductively into `cs.M₂`.
  have hlift₂ : ∀ (i : ℕ) (hi : i < L₂.length),
      ∃ d₂ : (G.induce cs.V₂).Dart, dartIncl G cs.V₂ d₂ = L₂[i]'hi ∧ cs.M₂.SameFace d₂ e₂ ∧
        (i + 1 < L₂.length → (L₂[i]'hi).snd ∈ cs.V₂ ∧ (L₂[i]'hi).snd ∉ cs.V₁) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hsf : M.SameFace (L₂[0]'hi) b_u :=
        ((hL.2.2.1 _).mp (List.mem_append_right _ (List.getElem_mem hi))).symm
      rcases cs.outer_mem_or (L₂[0]'hi) hsf with ⟨d₁, hd₁, _⟩ | ⟨d₂, hd₂, hsf₂⟩
      · exfalso
        have hsnd : b_w.snd = d₁.snd.1 :=
          congrArg (fun d : G.Dart ↦ d.snd) (hL₂_0.symm.trans hd₁.symm)
        exact cs.bw_snd_mem.2 (hsnd ▸ d₁.snd.2)
      · exact ⟨d₂, hd₂, hsf₂, fun _ ↦ by rw [hL₂_0]; exact cs.bw_snd_mem⟩
    | succ k ih =>
      intro hi
      obtain ⟨_, _, _, hprev⟩ := ih (by omega)
      have ⟨hv2, hv1⟩ := hprev hi
      have hfst_eq : (L₂[k + 1]'hi).fst = (L₂[k]'(by omega)).snd := by
        have h := hL₂_snd k (by omega)
        simp only [hi, ↓reduceDIte] at h
        exact h.symm
      have hsf : M.SameFace (L₂[k + 1]'hi) b_u :=
        ((hL.2.2.1 _).mp (List.mem_append_right _ (List.getElem_mem hi))).symm
      rcases cs.outer_mem_or (L₂[k + 1]'hi) hsf with ⟨d₁, hd₁, _⟩ | ⟨d₂, hd₂, hsf₂⟩
      · exfalso
        have hmem1 : (L₂[k + 1]'hi).fst ∈ cs.V₁ := by
          rw [← hd₁]; exact d₁.fst.2
        exact hv1 (hfst_eq ▸ hmem1)
      · refine ⟨d₂, hd₂, hsf₂, fun hlt ↦ ?_⟩
        have hsnd2 : (L₂[k + 1]'hi).snd ∈ cs.V₂ := by
          rw [← hd₂]; exact d₂.snd.2
        refine ⟨hsnd2, fun hsnd1 ↦ ?_⟩
        have hinter : (L₂[k + 1]'hi).snd ∈ cs.V₁ ∩ cs.V₂ := ⟨hsnd1, hsnd2⟩
        rw [cs.inter_eq] at hinter
        have hns := hL₂_snd (k + 1) hi
        simp only [hlt, ↓reduceDIte] at hns
        rw [hns] at hinter
        have ⟨h1, h2'⟩ := hnot_inter₂ (k + 2) hlt (by omega)
        rcases hinter with h | h
        · exact h1 h
        · exact h2' h
  -- Note `2 ≤ L₁.length` and `2 ≤ L₂.length` because `b_u.snd ∉ V₂` and `b_w.snd ∉ V₁`.
  have hL₁_ge2 : 2 ≤ L₁.length := by
    by_contra hlt
    have h1 : L₁.length = 1 := by omega
    have hs := hL₁_snd 0 hL₁_pos
    simp only [show ¬ (0 + 1 < L₁.length) by omega, ↓reduceDIte, hL₁_0] at hs
    exact cs.bu_snd_mem.2 (hs ▸ cs.e_snd_mem₂)
  have hL₂_ge2 : 2 ≤ L₂.length := by
    by_contra hlt
    have h1 : L₂.length = 1 := by omega
    have hs := hL₂_snd 0 hL₂_pos
    simp only [show ¬ (0 + 1 < L₂.length) by omega, ↓reduceDIte, hL₂_0] at hs
    exact cs.bw_snd_mem.2 (hs ▸ cs.e_fst_mem₁)
  -- Build `L₁'` and prove `IsFaceCycle cs.M₁ e₁ (e₁ :: L₁')`.
  let L₁' : List (G.induce cs.V₁).Dart :=
    (List.finRange L₁.length).map fun i ↦ Classical.choose (hlift₁ i.1 i.2)
  have hL₁'_len : L₁'.length = L₁.length := by simp [L₁']
  have hL₁'_map : L₁'.map (dartIncl G cs.V₁) = L₁ := by
    apply List.ext_getElem
    · simp [hL₁'_len]
    · intro i hi1 hi2
      simp only [L₁', List.getElem_map, List.getElem_finRange]
      exact (Classical.choose_spec (hlift₁ i hi2)).1
  have hL₁'_sf : ∀ (i : ℕ) (hi : i < L₁'.length), cs.M₁.SameFace e₁ (L₁'[i]'hi) := fun i hi ↦ by
    have hi' : i < L₁.length := hL₁'_len ▸ hi
    simp only [L₁', List.getElem_map, List.getElem_finRange]
    exact (Classical.choose_spec (hlift₁ i hi')).2.1.symm
  have hL₁'_incl : ∀ (i : ℕ) (hi : i < L₁.length),
      dartIncl G cs.V₁ (L₁'[i]'(hL₁'_len ▸ hi)) = L₁[i]'hi := fun i hi ↦ by
    simp only [L₁', List.getElem_map, List.getElem_finRange]
    exact (Classical.choose_spec (hlift₁ i hi)).1
  have hC₁_step : ∀ (i : ℕ) (hi : i < (e₁ :: L₁').length),
      cs.M₁.facePerm ((e₁ :: L₁')[i]'hi) =
        (e₁ :: L₁')[(i + 1) % (e₁ :: L₁').length]'(Nat.mod_lt _ (by simp)) := by
    intro i hi
    have hlen : (e₁ :: L₁').length = L₁.length + 1 := by simp [hL₁'_len]
    cases i with
    | zero =>
      have hmod : (0 + 1) % (e₁ :: L₁').length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.getElem_cons_zero, hmod, List.getElem_cons_succ]
      apply cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
      · exact (SameCycle.symm ⟨1, by simp⟩).trans (hL₁'_sf 0 (by omega))
      · apply Subtype.ext
        rw [cs.M₁.facePerm_fst]
        change e.fst = (dartIncl G cs.V₁ (L₁'[0]'(by omega))).fst
        rw [hL₁'_incl 0 hL₁_pos, hL₁_0, hu]
    | succ k =>
      have hk : k < L₁.length := by simp [hL₁'_len] at hi; omega
      by_cases hlt : k + 1 < L₁.length
      · have hmod : (k + 1 + 1) % (e₁ :: L₁').length = k + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [List.getElem_cons_succ, hmod]
        apply cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
        · exact ((hL₁'_sf k (by omega)).trans ⟨1, by simp⟩).symm.trans (hL₁'_sf (k + 1) (by omega))
        · apply Subtype.ext
          rw [cs.M₁.facePerm_fst]
          change (dartIncl G cs.V₁ (L₁'[k]'(by omega))).snd =
            (dartIncl G cs.V₁ (L₁'[k + 1]'(by omega))).fst
          rw [hL₁'_incl k hk, hL₁'_incl (k + 1) hlt, hL₁_snd k hk]
          simp only [hlt, ↓reduceDIte]
      · have hk_eq : k + 1 = L₁.length := by omega
        have hmod : (k + 1 + 1) % (e₁ :: L₁').length = 0 := by
          rw [show k + 1 + 1 = (e₁ :: L₁').length by omega, Nat.mod_self]
        simp only [List.getElem_cons_succ, hmod, List.getElem_cons_zero]
        apply cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
        · exact ((hL₁'_sf k (by omega)).trans ⟨1, by simp⟩).symm
        · apply Subtype.ext
          rw [cs.M₁.facePerm_fst]
          change (dartIncl G cs.V₁ (L₁'[k]'(by omega))).snd = e.snd
          rw [hL₁'_incl k hk, hL₁_snd k hk]
          simp only [hlt, ↓reduceDIte]
  have hC₁_pow : ∀ k : ℕ, (cs.M₁.facePerm ^ k) e₁ =
      (e₁ :: L₁')[k % (e₁ :: L₁').length]'(Nat.mod_lt _ (by simp)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, hC₁_step _ _]
      congr 1; rw [Nat.mod_add_mod]
  have hL₁'_nodup : (e₁ :: L₁').Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      have hi' : i < L₁.length := hL₁'_len ▸ hi
      have h1 : (L₁[i]'hi').fst = e.snd := by
        rw [← hL₁'_incl i hi', heq]; rfl
      cases i with
      | zero => rw [hL₁_0, hu] at h1; exact e.adj.ne h1
      | succ k => exact (hnot_inter₁ (k + 1) hi' (by omega)).2 h1
    · exact List.Nodup.of_map (dartIncl G cs.V₁)
        (hL₁'_map.symm ▸ (List.nodup_append.mp hL.2.1).1)
  have hC₁_mem : ∀ d : (G.induce cs.V₁).Dart, d ∈ e₁ :: L₁' ↔ cs.M₁.SameFace e₁ d := by
    intro d
    constructor
    · intro hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hpow := hC₁_pow i
      simp only [Nat.mod_eq_of_lt hi] at hpow
      exact ⟨(i : ℤ), by rw [zpow_natCast, hpow]⟩
    · intro hsf
      obtain ⟨k, rfl⟩ := hsf.exists_nat_pow_eq
      rw [hC₁_pow k]
      exact List.getElem_mem _
  have hcyc₁ : IsFaceCycle cs.M₁ e₁ (e₁ :: L₁') :=
    ⟨by simp [hL₁'_len]; omega, hL₁'_nodup, hC₁_mem, hC₁_step⟩
  -- Build `L₂'` and prove `IsFaceCycle cs.M₂ e₂ (e₂ :: L₂')`.
  let L₂' : List (G.induce cs.V₂).Dart :=
    (List.finRange L₂.length).map fun i ↦ Classical.choose (hlift₂ i.1 i.2)
  have hL₂'_len : L₂'.length = L₂.length := by simp [L₂']
  have hL₂'_map : L₂'.map (dartIncl G cs.V₂) = L₂ := by
    apply List.ext_getElem
    · simp [hL₂'_len]
    · intro i hi1 hi2
      simp only [L₂', List.getElem_map, List.getElem_finRange]
      exact (Classical.choose_spec (hlift₂ i hi2)).1
  have hL₂'_sf : ∀ (i : ℕ) (hi : i < L₂'.length), cs.M₂.SameFace e₂ (L₂'[i]'hi) := fun i hi ↦ by
    have hi' : i < L₂.length := hL₂'_len ▸ hi
    simp only [L₂', List.getElem_map, List.getElem_finRange]
    exact (Classical.choose_spec (hlift₂ i hi')).2.1.symm
  have hL₂'_incl : ∀ (i : ℕ) (hi : i < L₂.length),
      dartIncl G cs.V₂ (L₂'[i]'(hL₂'_len ▸ hi)) = L₂[i]'hi := fun i hi ↦ by
    simp only [L₂', List.getElem_map, List.getElem_finRange]
    exact (Classical.choose_spec (hlift₂ i hi)).1
  have hC₂_step : ∀ (i : ℕ) (hi : i < (e₂ :: L₂').length),
      cs.M₂.facePerm ((e₂ :: L₂')[i]'hi) =
        (e₂ :: L₂')[(i + 1) % (e₂ :: L₂').length]'(Nat.mod_lt _ (by simp)) := by
    intro i hi
    have hlen : (e₂ :: L₂').length = L₂.length + 1 := by simp [hL₂'_len]
    cases i with
    | zero =>
      have hmod : (0 + 1) % (e₂ :: L₂').length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.getElem_cons_zero, hmod, List.getElem_cons_succ]
      apply cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
      · exact (SameCycle.symm ⟨1, by simp⟩).trans (hL₂'_sf 0 (by omega))
      · apply Subtype.ext
        rw [cs.M₂.facePerm_fst]
        change e.snd = (dartIncl G cs.V₂ (L₂'[0]'(by omega))).fst
        rw [hL₂'_incl 0 hL₂_pos, hL₂_0, hw]
    | succ k =>
      have hk : k < L₂.length := by simp [hL₂'_len] at hi; omega
      by_cases hlt : k + 1 < L₂.length
      · have hmod : (k + 1 + 1) % (e₂ :: L₂').length = k + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [List.getElem_cons_succ, hmod]
        apply cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
        · exact ((hL₂'_sf k (by omega)).trans ⟨1, by simp⟩).symm.trans (hL₂'_sf (k + 1) (by omega))
        · apply Subtype.ext
          rw [cs.M₂.facePerm_fst]
          change (dartIncl G cs.V₂ (L₂'[k]'(by omega))).snd =
            (dartIncl G cs.V₂ (L₂'[k + 1]'(by omega))).fst
          rw [hL₂'_incl k hk, hL₂'_incl (k + 1) hlt, hL₂_snd k hk]
          simp only [hlt, ↓reduceDIte]
      · have hk_eq : k + 1 = L₂.length := by omega
        have hmod : (k + 1 + 1) % (e₂ :: L₂').length = 0 := by
          rw [show k + 1 + 1 = (e₂ :: L₂').length by omega, Nat.mod_self]
        simp only [List.getElem_cons_succ, hmod, List.getElem_cons_zero]
        apply cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
        · exact ((hL₂'_sf k (by omega)).trans ⟨1, by simp⟩).symm
        · apply Subtype.ext
          rw [cs.M₂.facePerm_fst]
          change (dartIncl G cs.V₂ (L₂'[k]'(by omega))).snd = e.fst
          rw [hL₂'_incl k hk, hL₂_snd k hk]
          simp only [hlt, ↓reduceDIte]
  have hC₂_pow : ∀ k : ℕ, (cs.M₂.facePerm ^ k) e₂ =
      (e₂ :: L₂')[k % (e₂ :: L₂').length]'(Nat.mod_lt _ (by simp)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, hC₂_step _ _]
      congr 1; rw [Nat.mod_add_mod]
  have hL₂'_nodup : (e₂ :: L₂').Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      have hi' : i < L₂.length := hL₂'_len ▸ hi
      have h1 : (L₂[i]'hi').fst = e.fst := by
        rw [← hL₂'_incl i hi', heq]; rfl
      cases i with
      | zero => rw [hL₂_0, hw] at h1; exact e.adj.ne.symm h1
      | succ k => exact (hnot_inter₂ (k + 1) hi' (by omega)).1 h1
    · exact List.Nodup.of_map (dartIncl G cs.V₂)
        (hL₂'_map.symm ▸ (List.nodup_append.mp hL.2.1).2.1)
  have hC₂_mem : ∀ d : (G.induce cs.V₂).Dart, d ∈ e₂ :: L₂' ↔ cs.M₂.SameFace e₂ d := by
    intro d
    constructor
    · intro hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hpow := hC₂_pow i
      simp only [Nat.mod_eq_of_lt hi] at hpow
      exact ⟨(i : ℤ), by rw [zpow_natCast, hpow]⟩
    · intro hsf
      obtain ⟨k, rfl⟩ := hsf.exists_nat_pow_eq
      rw [hC₂_pow k]
      exact List.getElem_mem _
  have hcyc₂ : IsFaceCycle cs.M₂ e₂ (e₂ :: L₂') :=
    ⟨by simp [hL₂'_len]; omega, hL₂'_nodup, hC₂_mem, hC₂_step⟩
  -- Non-outer darts of `cs.M₁` and `cs.M₂` inject disjointly into non-outer darts of `M`.
  let _ := Fintype.ofFinite { d : (G.induce cs.V₁).Dart // ¬ cs.M₁.SameFace e₁ d }
  let _ := Fintype.ofFinite { d : (G.induce cs.V₂).Dart // ¬ cs.M₂.SameFace e₂ d }
  let _ := Fintype.ofFinite { d : G.Dart // ¬ M.SameFace b_u d }
  let inj : { d : (G.induce cs.V₁).Dart // ¬ cs.M₁.SameFace e₁ d } ⊕
      { d : (G.induce cs.V₂).Dart // ¬ cs.M₂.SameFace e₂ d } →
      { d : G.Dart // ¬ M.SameFace b_u d }
    | Sum.inl ⟨d₁, hd₁⟩ =>
      ⟨dartIncl G cs.V₁ d₁, fun h ↦ (cs.inner₁_pow_eq d₁ (fun h' ↦ hd₁ h'.symm)).1 h.symm⟩
    | Sum.inr ⟨d₂, hd₂⟩ =>
      ⟨dartIncl G cs.V₂ d₂, fun h ↦ (cs.inner₂_pow_eq d₂ (fun h' ↦ hd₂ h'.symm)).1 h.symm⟩
  have hinj : Function.Injective inj := by
    rintro (⟨d₁, hd₁⟩ | ⟨d₂, hd₂⟩) (⟨d₁', hd₁'⟩ | ⟨d₂', hd₂'⟩) heq
    · have := congrArg Subtype.val heq
      exact congrArg Sum.inl (Subtype.ext (dartIncl_injective G cs.V₁ this))
    · exfalso
      have hd_eq : dartIncl G cs.V₁ d₁ = dartIncl G cs.V₂ d₂' := congrArg Subtype.val heq
      have hfst : d₁.fst.1 ∈ cs.V₁ ∩ cs.V₂ :=
        ⟨d₁.fst.2, by rw [← dartIncl_fst G cs.V₁, hd_eq]; exact d₂'.fst.2⟩
      have hsnd : d₁.snd.1 ∈ cs.V₁ ∩ cs.V₂ :=
        ⟨d₁.snd.2, by rw [← dartIncl_snd G cs.V₁, hd_eq]; exact d₂'.snd.2⟩
      rw [cs.inter_eq] at hfst hsnd
      rcases hfst with h1 | h1 <;> rcases hsnd with h2' | h2'
      · exact d₁.adj.ne (Subtype.ext (h1.trans h2'.symm))
      · have h2e : d₂' = e₂ := by
          apply Dart.ext; apply Prod.ext <;> apply Subtype.ext
          · change (dartIncl G cs.V₂ d₂').fst = e.fst; rw [← hd_eq]; exact h1
          · change (dartIncl G cs.V₂ d₂').snd = e.snd; rw [← hd_eq]; exact h2'
        exact hd₂' (h2e ▸ cs.M₂.sameFace_refl e₂)
      · have h1e : d₁ = e₁ := by
          apply Dart.ext; apply Prod.ext <;> apply Subtype.ext
          · exact h1
          · exact h2'
        exact hd₁ (h1e ▸ cs.M₁.sameFace_refl e₁)
      · exact d₁.adj.ne (Subtype.ext (h1.trans h2'.symm))
    · exfalso
      have hd_eq : dartIncl G cs.V₂ d₂ = dartIncl G cs.V₁ d₁' := congrArg Subtype.val heq
      have hfst : d₁'.fst.1 ∈ cs.V₁ ∩ cs.V₂ :=
        ⟨d₁'.fst.2, by rw [← dartIncl_fst G cs.V₁, ← hd_eq]; exact d₂.fst.2⟩
      have hsnd : d₁'.snd.1 ∈ cs.V₁ ∩ cs.V₂ :=
        ⟨d₁'.snd.2, by rw [← dartIncl_snd G cs.V₁, ← hd_eq]; exact d₂.snd.2⟩
      rw [cs.inter_eq] at hfst hsnd
      rcases hfst with h1 | h1 <;> rcases hsnd with h2' | h2'
      · exact d₁'.adj.ne (Subtype.ext (h1.trans h2'.symm))
      · have h2e : d₂ = e₂ := by
          apply Dart.ext; apply Prod.ext <;> apply Subtype.ext
          · change (dartIncl G cs.V₂ d₂).fst = e.fst; rw [hd_eq]; exact h1
          · change (dartIncl G cs.V₂ d₂).snd = e.snd; rw [hd_eq]; exact h2'
        exact hd₂ (h2e ▸ cs.M₂.sameFace_refl e₂)
      · have h1e : d₁' = e₁ := by
          apply Dart.ext; apply Prod.ext <;> apply Subtype.ext
          · exact h1
          · exact h2'
        exact hd₁' (h1e ▸ cs.M₁.sameFace_refl e₁)
      · exact d₁'.adj.ne (Subtype.ext (h1.trans h2'.symm))
    · have := congrArg Subtype.val heq
      exact congrArg Sum.inr (Subtype.ext (dartIncl_injective G cs.V₂ this))
  have hsum_le : innerDartCount cs.M₁ e₁ + innerDartCount cs.M₂ e₂ ≤ innerDartCount M b_u := by
    have hle := Fintype.card_le_of_injective inj hinj
    rw [Fintype.card_sum] at hle
    simpa only [innerDartCount, Nat.card_eq_fintype_card] using hle
  have h3_1 : 3 ≤ innerDartCount cs.M₁ e₁ := hcyc₁.three_le_innerDartCount cs.conn₁
  have h3_2 : 3 ≤ innerDartCount cs.M₂ e₂ := hcyc₂.three_le_innerDartCount cs.conn₂
  exact ⟨⟨L₁', hL₁'_map, hcyc₁⟩, ⟨L₂', hL₂'_map, hcyc₂⟩, by omega, by omega⟩

/-- Near-triangulation inheritance for both pieces of a `ChordSplit`. -/
theorem chordSplit_nearTri {W : Type u} {G : SimpleGraph W} {M : PlanarMap G}
    {b_u b_w e : G.Dart} (cs : M.ChordSplit b_u b_w e)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d b_u → (M.facePerm ^ 3) d = d) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    (∀ d : (G.induce cs.V₁).Dart, ¬ cs.M₁.SameFace d e₁ → (cs.M₁.facePerm ^ 3) d = d) ∧
    (∀ d : (G.induce cs.V₂).Dart, ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d) := by
  intro e₁ e₂
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have ⟨hnot, hpow⟩ := cs.inner₁_pow_eq d hd
    apply dartIncl_injective G cs.V₁
    rw [hpow 3, htri _ hnot]
  · have ⟨hnot, hpow⟩ := cs.inner₂_pow_eq d hd
    apply dartIncl_injective G cs.V₂
    rw [hpow 3, htri _ hnot]

end ChordSplitCycles

/-! ### 3. Pullback of a `2`-Connected Near-Triangulation Along an Injective Homomorphism -/

section PullbackRegion

/-- Transport of a `2`-connected near-triangulation `(G_W, M_W, L_W)` along an injective graph
homomorphism `φ : W → V` into an ambient graph `H`, yielding a subgraph on `Set.range φ ⊆ V`. -/
structure PullbackRegion {V : Type u} (H : SimpleGraph V) (outerVerts : List V) where
  /-- Subset of ambient vertices spanned by the region. -/
  S : Set V
  /-- Graph on `S` embedded as a subgraph of `H.induce S`. -/
  G : SimpleGraph S
  hle : G ≤ H.induce S
  conn : G.IsVertexConnected 2
  /-- Planar map on `G`. -/
  M : PlanarMap G
  /-- Distinguished outer-face dart of `M`. -/
  d_out : G.Dart
  /-- Oriented dart list traversing the outer face of `M` starting at `d_out`. -/
  L : List G.Dart
  isFaceCycle : IsFaceCycle M d_out L
  nearTri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d
  outer_fst : L.map (fun d ↦ d.fst.1) = outerVerts
  /-- Every original vertex `w` maps into `S`, with preserved non-outer dart count. -/
  dartCount : ℕ
  innerDartCount_eq : innerDartCount M d_out = dartCount

/-- Construct a `PullbackRegion` from any `2`-connected near-triangulation `(G_W, M_W, L_W)` and
an injective homomorphism `φ : W → V` into `H`. -/
@[expose] noncomputable def pullbackRegion {V W : Type u} {H : SimpleGraph V}
    {G_W : SimpleGraph W} (h2 : G_W.IsVertexConnected 2) (M_W : PlanarMap G_W)
    {d_out : G_W.Dart} {L_W : List G_W.Dart} (hL : IsFaceCycle M_W d_out L_W)
    (htri : ∀ d : G_W.Dart, ¬ M_W.SameFace d d_out → (M_W.facePerm ^ 3) d = d)
    (φ : W → V) (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ ⦃x y : W⦄, G_W.Adj x y → H.Adj (φ x) (φ y)) :
    PullbackRegion H (L_W.map (fun d ↦ φ d.fst)) := by
  let S : Set V := Set.range φ
  let eV : W ≃ S := Equiv.ofInjective φ hφ_inj
  let G_S : SimpleGraph S :=
    { Adj := fun a b ↦ G_W.Adj (eV.symm a) (eV.symm b)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ G_W.loopless.irrefl _ h⟩ }
  let eG : G_W ≃g G_S :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} ↦ by simp [G_S] }
  let M_S : PlanarMap G_S := M_W.ofIso eG
  let d_out_S : G_S.Dart := PlanarMap.dartEquivOfIso eG d_out
  let L_S : List G_S.Dart := L_W.map (PlanarMap.dartEquivOfIso eG)
  have hL_S : IsFaceCycle M_S d_out_S L_S := by
    refine ⟨by simp only [L_S, List.length_map]; exact hL.1,
      hL.2.1.map (PlanarMap.dartEquivOfIso eG).injective,
      fun d ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨d₀, rfl⟩ := (PlanarMap.dartEquivOfIso eG).surjective d
      rw [PlanarMap.ofIso_sameFace_iff eG M_W d_out d₀, ← hL.2.2.1 d₀]
      simp [L_S]
    · have hi' : i < L_W.length := by simpa [L_S] using hi
      have hlen : L_S.length = L_W.length := by simp [L_S]
      simp only [L_S, List.getElem_map, hlen]
      rw [PlanarMap.ofIso_facePerm eG M_W, hL.2.2.2 i hi']
  have htri_S : ∀ d : G_S.Dart, ¬ M_S.SameFace d d_out_S → (M_S.facePerm ^ 3) d = d := by
    intro d hd
    obtain ⟨d₀, rfl⟩ := (PlanarMap.dartEquivOfIso eG).surjective d
    have hd₀ : ¬ M_W.SameFace d₀ d_out := fun h ↦
      hd ((PlanarMap.ofIso_sameFace_iff eG M_W d₀ d_out).mpr h)
    have hpow : ∀ n : ℕ, (M_S.facePerm ^ n) (PlanarMap.dartEquivOfIso eG d₀) =
        PlanarMap.dartEquivOfIso eG ((M_W.facePerm ^ n) d₀) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih,
          PlanarMap.ofIso_facePerm]
    rw [hpow 3, htri d₀ hd₀]
  have hcard : innerDartCount M_S d_out_S = innerDartCount M_W d_out := by
    refine Nat.card_congr
      { toFun := fun ⟨d, hd⟩ ↦ ⟨(PlanarMap.dartEquivOfIso eG).symm d, fun h ↦
          hd (by
            have h1 := (PlanarMap.ofIso_sameFace_iff eG M_W d_out
              ((PlanarMap.dartEquivOfIso eG).symm d)).mpr h
            simpa using h1)⟩
        invFun := fun ⟨d₀, hd₀⟩ ↦ ⟨PlanarMap.dartEquivOfIso eG d₀, fun h ↦
          hd₀ ((PlanarMap.ofIso_sameFace_iff eG M_W d_out d₀).mp h)⟩
        left_inv := fun ⟨d, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ d)
        right_inv := fun ⟨d₀, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ d₀) }
  exact
    { S := S
      G := G_S
      hle := fun a b hab ↦ by
        have h1 := hφ_adj hab
        have ha : φ (eV.symm a) = a.1 := congrArg Subtype.val (eV.apply_symm_apply a)
        have hb : φ (eV.symm b) = b.1 := congrArg Subtype.val (eV.apply_symm_apply b)
        rwa [ha, hb] at h1
      conn := eG.isVertexConnected_iff.mpr h2
      M := M_S
      d_out := d_out_S
      L := L_S
      isFaceCycle := hL_S
      nearTri := htri_S
      outer_fst := by
        simp only [L_S, List.map_map]
        refine List.map_congr_left fun d _ ↦ rfl
      dartCount := innerDartCount M_W d_out
      innerDartCount_eq := hcard }

end PullbackRegion

/-! ### 4. Degenerate Single-Triangle Map Characterization -/

section SingleTriangle

/-- If the outer face cycle `L` of a `2`-connected planar map `(G, M)` has length `3` and its
single interior triangle shares all three edges with `L`, then every vertex of `G` lies on the
outer face. -/
theorem onOuter_of_triangle_outer_eq_inner {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) {d₀ d₁ d₂ : G.Dart}
    (hL : IsFaceCycle M d₀ [d₀, d₁, d₂])
    (hin : M.facePerm d₀.symm = d₂.symm ∧ M.facePerm d₂.symm = d₁.symm ∧
      M.facePerm d₁.symm = d₀.symm) :
    ∀ v : W, onOuter M d₀ v := by
  let U : Set G.Dart := {d₀, d₁, d₂, d₀.symm, d₁.symm, d₂.symm}
  have hfp_0 : M.facePerm d₀ = d₁ := hL.2.2.2 0 (by simp)
  have hfp_1 : M.facePerm d₁ = d₂ := hL.2.2.2 1 (by simp)
  have hfp_2 : M.facePerm d₂ = d₀ := by simpa using hL.2.2.2 2 (by simp)
  have hU_symm : ∀ d ∈ U, d.symm ∈ U := by
    intro d hd
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hU_fp : ∀ d ∈ U, M.facePerm d ∈ U := by
    intro d hd
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hfp_0]
    · simp [hfp_1]
    · simp [hfp_2]
    · simp [hin.1]
    · simp [hin.2.2]
    · simp [hin.2.1]
  have hU_rot : ∀ d ∈ U, M.rot d ∈ U := by
    intro d hd
    have heq : M.rot d = M.facePerm d.symm := by
      change M.rot d = (M.rot * G.dartSymmPerm) d.symm
      simp
    rw [heq]
    exact hU_fp _ (hU_symm d hd)
  have hU_rot_pow : ∀ (k : ℕ) (d : G.Dart), d ∈ U → (M.rot ^ k) d ∈ U := by
    intro k
    induction k with
    | zero => intro d hd; simpa using hd
    | succ k ih =>
      intro d hd
      rw [pow_succ', Perm.mul_apply]
      exact hU_rot _ (ih d hd)
  let _ : Finite G.Dart := M.finite_dart
  have hU_all_out : ∀ d ∈ U, ∀ d' : G.Dart, d'.fst = d.fst → d' ∈ U := by
    intro d hd d' hfst
    obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d d' hfst.symm).exists_nat_pow_eq
    rw [← hk]
    exact hU_rot_pow k d hd
  have hwalk : ∀ {a b : W} (w : G.Walk a b),
      (∃ d ∈ U, d.fst = a) → ∃ d ∈ U, d.fst = b := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u v c huv _ ih =>
      rintro ⟨d, hdU, hdf⟩
      apply ih
      let d_uv : G.Dart := ⟨(u, v), huv⟩
      have hd_uv : d_uv ∈ U := hU_all_out d hdU d_uv hdf.symm
      exact ⟨d_uv.symm, hU_symm d_uv hd_uv, rfl⟩
  intro v
  obtain ⟨w⟩ := h2.connected (by decide) d₀.fst v
  obtain ⟨d, hdU, hdf⟩ := hwalk w ⟨d₀, by simp [U], rfl⟩
  have hsf_0 : M.SameFace d₀ d₀ := M.sameFace_refl d₀
  have hsf_1 : M.SameFace d₀ d₁ := (hL.2.2.1 d₁).mp (by simp)
  have hsf_2 : M.SameFace d₀ d₂ := (hL.2.2.1 d₂).mp (by simp)
  simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hdU
  rcases hdU with hdU | hdU | hdU | hdU | hdU | hdU <;> rw [hdU] at hdf
  · exact ⟨d₀, hsf_0, hdf⟩
  · exact ⟨d₁, hsf_1, hdf⟩
  · exact ⟨d₂, hsf_2, hdf⟩
  · exact ⟨d₁, hsf_1, by rw [← hdf, ← hfp_0]; exact M.facePerm_fst d₀⟩
  · exact ⟨d₂, hsf_2, by rw [← hdf, ← hfp_1]; exact M.facePerm_fst d₁⟩
  · exact ⟨d₀, hsf_0, by rw [← hdf, ← hfp_2]; exact M.facePerm_fst d₂⟩

end SingleTriangle

end Papers.arxiv_2106_08003
