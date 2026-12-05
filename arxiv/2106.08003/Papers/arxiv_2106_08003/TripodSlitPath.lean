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

public import Papers.arxiv_2106_08003.PlanarTriangulation

/-!
# Outer Face Cycles and Multi-Edge Path Slitting for Planar Maps

This module builds exact outer-face dart cycles (`IsFaceCycle`) and iterated multi-edge path
slitting (`SlitPath`, `slitPath`) on `2`-connected planar maps, used in the planar tripod
decomposition for Section 4.3 (`sec:planar-refine`) of Bekos, Gronemann, and Raftopoulou,
*On the Queue Number of Planar Graphs* (`arXiv:2106.08003`).

## Main definitions

* `Papers.arxiv_2106_08003.IsFaceCycle`: exact `M.facePerm` dart-cycle enumeration of a face.
* `Papers.arxiv_2106_08003.SlitPath`: data returned by slitting a `2`-connected planar map along
  a simple strictly interior path starting from an outer-face vertex.

## Main results

* `Papers.arxiv_2106_08003.exists_isFaceCycle`: existence of an exact face-cycle dart list.
* `Papers.arxiv_2106_08003.IsFaceCycle.three_le_innerDartCount`: every `2`-connected planar map
  has at least `3` non-outer darts.
* `Papers.arxiv_2106_08003.SlitOuterEdge.outerCycle`: exact outer dart cycle after one edge slit.
* `Papers.arxiv_2106_08003.slitPath`: multi-edge path slitting preserving `2`-connectivity,
  `PlanarMap`, triangular interior faces, exact non-outer dart count, outer-cycle order, and the
  left/right duplicate-preimage split.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

section SlitPath

universe u

/-- A dart list `L` enumerating the exact `M.facePerm` cycle of the face containing `d_out`. -/
@[expose] def IsFaceCycle {W : Type u} {G : SimpleGraph W} (M : PlanarMap G) (d_out : G.Dart)
    (L : List G.Dart) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧ (∀ d : G.Dart, d ∈ L ↔ M.SameFace d_out d) ∧
  ∀ (i : ℕ) (hi : i < L.length),
    M.facePerm (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))

theorem IsFaceCycle.pow_eq {W : Type u} {G : SimpleGraph W} {M : PlanarMap G} {d_out : G.Dart}
    {L : List G.Dart} (hL : IsFaceCycle M d_out L) (i : ℕ) (hi : i < L.length) (k : ℕ) :
    (M.facePerm ^ k) (L[i]'hi) = L[(i + k) % L.length]'(Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, hL.2.2.2 _ _]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem IsFaceCycle.change_base {W : Type u} {G : SimpleGraph W} {M : PlanarMap G}
    {d₁ d₂ : G.Dart} {L : List G.Dart} (hL : IsFaceCycle M d₁ L) (hsf : M.SameFace d₁ d₂) :
    IsFaceCycle M d₂ L :=
  ⟨hL.1, hL.2.1, fun d ↦ (hL.2.2.1 d).trans ⟨fun h ↦ hsf.symm.trans h, fun h ↦ hsf.trans h⟩,
    hL.2.2.2⟩

theorem IsFaceCycle.rotate {W : Type u} {G : SimpleGraph W} {M : PlanarMap G} {d_out : G.Dart}
    {L₁ L₂ : List G.Dart} (hL : IsFaceCycle M d_out (L₁ ++ L₂)) :
    IsFaceCycle M d_out (L₂ ++ L₁) := by
  have hlen : (L₂ ++ L₁).length = (L₁ ++ L₂).length := by simp [Nat.add_comm]
  have h3 : 3 ≤ (L₂ ++ L₁).length := hlen ▸ hL.1
  have hpos : 0 < (L₁ ++ L₂).length := by omega
  have hget : ∀ (j : ℕ) (hj : j < (L₂ ++ L₁).length),
      (L₂ ++ L₁)[j]'hj =
        (L₁ ++ L₂)[(j + L₁.length) % (L₁ ++ L₂).length]'(Nat.mod_lt _ hpos) := by
    intro j hj
    have hj' : j < L₂.length + L₁.length := by simpa using hj
    by_cases hlt : j < L₂.length
    · have hmod : (j + L₁.length) % (L₁ ++ L₂).length = L₁.length + j := by
        rw [List.length_append, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
      simp only [List.getElem_append_left hlt, hmod]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    · have hge : L₂.length ≤ j := not_lt.mp hlt
      have hmod : (j + L₁.length) % (L₁ ++ L₂).length = j - L₂.length := by
        rw [List.length_append]
        have heq : j + L₁.length = (j - L₂.length) + (L₁.length + L₂.length) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getElem_append_right hge, hmod]
      rw [List.getElem_append_left (by omega)]
  refine ⟨h3, ?_, fun d ↦ by simp [List.mem_append, or_comm, ← hL.2.2.1 d], fun i hi ↦ ?_⟩
  · have hnd := List.nodup_append.mp hL.2.1
    exact List.nodup_append.mpr ⟨hnd.2.1, hnd.1, fun x hx y hy hxy ↦ hnd.2.2 y hy x hx hxy.symm⟩
  · rw [hget i hi, hL.2.2.2 _ _, hget ((i + 1) % (L₂ ++ L₁).length) (Nat.mod_lt _ (by omega))]
    congr 1
    rw [hlen, Nat.mod_add_mod, Nat.add_right_comm]
    symm
    exact Nat.mod_add_mod _ _ _

theorem IsFaceCycle.fst_nodup {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    {L : List G.Dart} (hL : IsFaceCycle M d_out L) :
    (L.map (·.fst)).Nodup := by
  rw [List.nodup_map_iff_inj_on hL.2.1]
  intro d₁ hd₁ d₂ hd₂ hfst
  have hsf : M.SameFace d₁ d₂ :=
    ((hL.2.2.1 d₁).mp hd₁).symm.trans ((hL.2.2.1 d₂).mp hd₂)
  exact M.eq_of_sameFace_of_fst_eq h2 hsf hfst

theorem IsFaceCycle.snd_eq_next_fst {W : Type u} {G : SimpleGraph W} {M : PlanarMap G}
    {d_out : G.Dart} {L : List G.Dart} (hL : IsFaceCycle M d_out L)
    (i : ℕ) (hi : i < L.length) :
    (L[i]'hi).snd = (L[(i + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega))).fst := by
  rw [← hL.2.2.2 i hi, M.facePerm_fst]

theorem IsFaceCycle.not_sameFace_symm {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    {L : List G.Dart} (hL : IsFaceCycle M d_out L)
    {d : G.Dart} (hd : d ∈ L) : ¬ M.SameFace d_out d.symm := by
  intro hsym
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hsf_d : M.SameFace d_out (L[i]'hi) := (hL.2.2.1 _).mp (List.getElem_mem hi)
  have hsf_fp : M.SameFace d_out (M.facePerm (L[i]'hi)) :=
    hsf_d.trans ⟨1, by simp⟩
  have h1 : M.facePerm (L[i]'hi) = (L[i]'hi).symm :=
    M.eq_of_sameFace_of_fst_eq h2 (hsf_fp.symm.trans hsym) (by rw [M.facePerm_fst]; rfl)
  have hsf_fp2 : M.SameFace d_out (M.facePerm (L[i]'hi).symm) :=
    hsym.trans ⟨1, by simp⟩
  have h2_eq : M.facePerm (L[i]'hi).symm = L[i]'hi :=
    M.eq_of_sameFace_of_fst_eq h2 (hsf_fp2.symm.trans hsf_d) (by rw [M.facePerm_fst]; rfl)
  have hpow2 : (M.facePerm ^ 2) (L[i]'hi) = L[i]'hi := by
    rw [pow_two, Perm.mul_apply, h1, h2_eq]
  rw [hL.pow_eq i hi 2] at hpow2
  have hidx := (List.Nodup.getElem_inj_iff hL.2.1).mp hpow2
  have h3 := hL.1
  by_cases hlt : i + 2 < L.length
  · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
  · have hmod : (i + 2) % L.length = i + 2 - L.length := by
      have heq : i + 2 = (i + 2 - L.length) + L.length := by omega
      have hlt2 : i + 2 - L.length < L.length := by omega
      calc (i + 2) % L.length
          = ((i + 2 - L.length) + L.length) % L.length := by rw [← heq]
        _ = (i + 2 - L.length) % L.length := Nat.add_mod_right _ _
        _ = i + 2 - L.length := Nat.mod_eq_of_lt hlt2
    rw [hmod] at hidx; omega

theorem IsFaceCycle.three_le_innerDartCount {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {d_out : G.Dart}
    {L : List G.Dart} (hL : IsFaceCycle M d_out L) :
    3 ≤ Nat.card { d : G.Dart // ¬ M.SameFace d_out d } := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite { d : G.Dart // ¬ M.SameFace d_out d }
  let f : Fin L.length → { d : G.Dart // ¬ M.SameFace d_out d } :=
    fun i ↦ ⟨(L[i.1]'i.2).symm, hL.not_sameFace_symm h2 (List.getElem_mem i.2)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hsym : (L[i.1]'i.2).symm = (L[j.1]'j.2).symm := congrArg Subtype.val hij
    have hdart : L[i.1]'i.2 = L[j.1]'j.2 := by
      simpa [Dart.symm_symm] using congrArg Dart.symm hsym
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL.2.1).mp hdart)
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
  exact hL.1.trans hle

theorem exists_isFaceCycle {W : Type u} [Finite W] {G : SimpleGraph W} (h2 : G.IsVertexConnected 2)
    (M : PlanarMap G) (d_out : G.Dart) :
    ∃ L : List G.Dart, IsFaceCycle M d_out L ∧ L.head? = some d_out := by
  obtain ⟨m, hm3, hper, hinj, _, _, hsf⟩ := M.exists_faceCycle_enum h2 d_out
  let L : List G.Dart := (List.finRange m).map fun i : Fin m ↦ (M.facePerm ^ i.1) d_out
  have hlen : L.length = m := by simp [L]
  refine ⟨L, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.nodup_map_iff_inj_on (List.nodup_finRange m)]
    intro i _ j _ hij
    exact Fin.ext (hinj i.1 j.1 i.2 j.2 hij)
  · intro d
    rw [hsf d]
    simp only [L, List.mem_map, List.mem_finRange, true_and]
  · intro i hi
    have hi' : i < m := hlen ▸ hi
    simp only [L, List.getElem_map, List.getElem_finRange, hlen]
    change M.facePerm ((M.facePerm ^ i) d_out) = (M.facePerm ^ ((i + 1) % m)) d_out
    rw [← Perm.mul_apply, ← pow_succ']
    by_cases hlt : i + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i + 1 = m := by omega
      rw [heq, Nat.mod_self, pow_zero, Perm.one_apply, hper]
  · have hpos : 0 < L.length := by omega
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    simp [L]

/-- Walking `S.M'.facePerm` starting from `S.b_u'` reproduces the original outer cycle `L`
(with matching `S.proj` endpoints) followed by `S.e_in'` and `S.e_out'`. -/
theorem SlitOuterEdge.outerCycle {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) {M : PlanarMap G} {b_u e : G.Dart} (hu : b_u.fst = e.fst)
    (S : SlitOuterEdge M b_u e) {L : List G.Dart}
    (hL : IsFaceCycle M b_u L) (hhead : L.head? = some b_u) :
    ∃ (D_orig' : List S.G'.Dart) (hlen : D_orig'.length = L.length),
      D_orig'.head? = some S.b_u' ∧
      (∀ (i : ℕ) (hi : i < L.length),
        S.proj (D_orig'[i]'(hlen ▸ hi)).fst = (L[i]'hi).fst ∧
        S.proj (D_orig'[i]'(hlen ▸ hi)).snd = (L[i]'hi).snd) ∧
      IsFaceCycle S.M' S.b_u' (D_orig' ++ [S.e_in', S.e_out']) := by
  let _ : Finite S.G'.Dart := S.M'.finite_dart
  have hL_pos : 0 < L.length := by have := hL.1; omega
  have hL0 : L[0]'hL_pos = b_u := by
    cases L with
    | nil => simp at hL_pos
    | cons d tl => exact Option.some.inj hhead
  have hbu_ne_in : S.b_u' ≠ S.e_in' := fun h ↦ by
    have := congrArg (fun d : S.G'.Dart ↦ d.fst) h
    rw [S.b_u'_fst, S.e_in'_fst] at this; cases this
  have hbu_ne_out : S.b_u' ≠ S.e_out' := fun h ↦ by
    have := congrArg (fun d : S.G'.Dart ↦ d.fst) h
    rw [S.b_u'_fst, S.e_out'_fst] at this
    exact e.adj.ne (Option.some.inj this)
  have hin_ne_out : S.e_in' ≠ S.e_out' := fun h ↦ by
    have := congrArg (fun d : S.G'.Dart ↦ d.fst) h
    rw [S.e_in'_fst, S.e_out'_fst] at this; cases this
  have hstep : ∀ (k : ℕ) (hk : k < L.length),
      let dk' := (S.M'.facePerm ^ k) S.b_u'
      dk' ≠ S.e_in' ∧ dk' ≠ S.e_out' ∧
      S.proj dk'.fst = (L[k]'hk).fst ∧ S.proj dk'.snd = (L[k]'hk).snd := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hbu_ne_in, hbu_ne_out, ?_, ?_⟩
      · simp [S.b_u'_fst, S.proj_some, hL0, hu]
      · simp [S.b_u'_snd, S.proj_some, hL0]
    | succ k ih =>
      intro hk
      have hk' : k < L.length := by omega
      obtain ⟨hne1, hne2, hf, hs⟩ := ih hk'
      set dk' := (S.M'.facePerm ^ k) S.b_u'
      have hsf_k : S.M'.SameFace S.b_u' dk' := ⟨(k : ℤ), by rw [zpow_natCast]⟩
      obtain ⟨d, hd_sf, hdf, _, _, hne_bu⟩ := S.outer_step_proj dk' hsf_k hne1 hne2
      have hdk_sf : M.SameFace b_u (L[k]'hk') := (hL.2.2.1 _).mp (List.getElem_mem hk')
      have hd_eq : d = L[k]'hk' :=
        M.eq_of_sameFace_of_fst_eq h2 (hd_sf.symm.trans hdk_sf) (hdf.symm.trans hf)
      have hfp_eq : M.facePerm d = L[k + 1]'hk := by
        have h1 := hL.2.2.2 k hk'
        simp only [Nat.mod_eq_of_lt hk] at h1
        rw [hd_eq]; exact h1
      have hfp_ne : M.facePerm d ≠ b_u := by
        rw [hfp_eq, ← hL0]
        intro heq
        have := (List.Nodup.getElem_inj_iff hL.2.1).mp heq
        omega
      obtain ⟨h1, h2', h3, h4⟩ := hne_bu hfp_ne
      rw [hfp_eq] at h3 h4
      have hpow : (S.M'.facePerm ^ (k + 1)) S.b_u' = S.M'.facePerm dk' := by
        rw [pow_succ', Perm.mul_apply]
      rw [hpow]
      exact ⟨h1, h2', h3, h4⟩
  have hlast_step : S.M'.facePerm ((S.M'.facePerm ^ (L.length - 1)) S.b_u') = S.e_in' := by
    have hk : L.length - 1 < L.length := by omega
    obtain ⟨hne1, hne2, hf, _⟩ := hstep (L.length - 1) hk
    set dl' := (S.M'.facePerm ^ (L.length - 1)) S.b_u'
    have hsf_l : S.M'.SameFace S.b_u' dl' := ⟨((L.length - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    obtain ⟨d, hd_sf, hdf, _, heq_bu, _⟩ := S.outer_step_proj dl' hsf_l hne1 hne2
    have hdl_sf : M.SameFace b_u (L[L.length - 1]'hk) := (hL.2.2.1 _).mp (List.getElem_mem hk)
    have hd_eq : d = L[L.length - 1]'hk :=
      M.eq_of_sameFace_of_fst_eq h2 (hd_sf.symm.trans hdl_sf) (hdf.symm.trans hf)
    apply heq_bu
    rw [hd_eq, hL.2.2.2 (L.length - 1) hk]
    have hmod : (L.length - 1 + 1) % L.length = 0 := by
      rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    simp only [hmod, hL0]
  let D_orig' : List S.G'.Dart :=
    (List.finRange L.length).map fun i : Fin L.length ↦ (S.M'.facePerm ^ i.1) S.b_u'
  have hD_len : D_orig'.length = L.length := by simp [D_orig']
  have hD_head : D_orig'.head? = some S.b_u' := by
    have hpos : 0 < D_orig'.length := by omega
    rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), List.head_eq_getElem_zero]
    simp [D_orig']
  have hD_proj : ∀ (i : ℕ) (hi : i < L.length),
      S.proj (D_orig'[i]'(hD_len ▸ hi)).fst = (L[i]'hi).fst ∧
      S.proj (D_orig'[i]'(hD_len ▸ hi)).snd = (L[i]'hi).snd := fun i hi ↦ by
    simpa [D_orig'] using (hstep i hi).2.2
  let C := D_orig' ++ [S.e_in', S.e_out']
  have hC_len : C.length = L.length + 2 := by simp [C, hD_len]
  have hC_step : ∀ (i : ℕ) (hi : i < C.length),
      S.M'.facePerm (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hi' : i < L.length + 2 := hC_len ▸ hi
    by_cases hlt1 : i + 1 < L.length
    · have hi1 : i < D_orig'.length := by omega
      have hi2 : i + 1 < D_orig'.length := by omega
      have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [C, List.getElem_append_left hi1, hmod, List.getElem_append_left hi2]
      simp only [D_orig', List.getElem_map, List.getElem_finRange]
      change S.M'.facePerm ((S.M'.facePerm ^ i) S.b_u') = (S.M'.facePerm ^ (i + 1)) S.b_u'
      rw [pow_succ', Perm.mul_apply]
    · by_cases heq1 : i + 1 = L.length
      · have hi1 : i < D_orig'.length := by omega
        have hmod : (i + 1) % C.length = L.length := by rw [heq1, Nat.mod_eq_of_lt (by omega)]
        simp only [C, List.getElem_append_left hi1, hmod,
          List.getElem_append_right (le_of_eq hD_len)]
        simp only [hD_len, Nat.sub_self, List.getElem_cons_zero]
        simp only [D_orig', List.getElem_map, List.getElem_finRange]
        have hi_eq : i = L.length - 1 := by omega
        subst hi_eq
        exact hlast_step
      · by_cases heq2 : i = L.length
        · subst heq2
          have hmod : (L.length + 1) % C.length = L.length + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [C, List.getElem_append_right (le_of_eq hD_len), hmod,
            List.getElem_append_right (by omega : D_orig'.length ≤ L.length + 1)]
          simp only [hD_len, Nat.sub_self, show L.length + 1 - L.length = 1 by omega,
            List.getElem_cons_zero, List.getElem_cons_succ]
          exact S.facePerm_e_in'
        · have heq3 : i = L.length + 1 := by omega
          subst heq3
          have hmod : (L.length + 1 + 1) % C.length = 0 := by
            rw [show L.length + 1 + 1 = C.length by omega, Nat.mod_self]
          simp only [C, hmod, List.getElem_append_right (by omega : D_orig'.length ≤ L.length + 1),
            List.getElem_append_left (by omega : 0 < D_orig'.length)]
          simp only [hD_len, show L.length + 1 - L.length = 1 by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
          simp only [D_orig', List.getElem_map, List.getElem_finRange]
          change S.M'.facePerm S.e_out' = (S.M'.facePerm ^ 0) S.b_u'
          simp [S.facePerm_e_out']
  have hC_pow : ∀ k : ℕ,
      (S.M'.facePerm ^ k) S.b_u' = C[k % C.length]'(Nat.mod_lt _ (by omega)) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Perm.one_apply, Nat.zero_mod, C,
        List.getElem_append_left (by omega : 0 < D_orig'.length),
        D_orig', List.getElem_map, List.getElem_finRange]
      change S.b_u' = (S.M'.facePerm ^ 0) S.b_u'
      simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, hC_step _ _]
      congr 1; rw [Nat.mod_add_mod]
  have hD_nodup : D_orig'.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange L.length)]
    intro i _ j _ hij
    have h1 := (hstep i.1 i.2).2.2.1
    have h2' := (hstep j.1 j.2).2.2.1
    rw [hij] at h1
    have hfst : (L[i.1]'i.2).fst = (L[j.1]'j.2).fst := h1.symm.trans h2'
    have hnd_fst := hL.fst_nodup h2
    have hget : (L.map (·.fst))[i.1]'(by simp [i.2]) = (L.map (·.fst))[j.1]'(by simp [j.2]) := by
      simpa using hfst
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_fst).mp hget)
  have hC_nodup : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨hD_nodup, by simp [hin_ne_out], fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
    subst heq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd₁
    have hi' : i < L.length := hD_len ▸ hi
    simp only [D_orig', List.getElem_map, List.getElem_finRange] at hd₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd₂
    rcases hd₂ with h1 | h2'
    · exact (hstep i hi').1 h1
    · exact (hstep i hi').2.1 h2'
  have hC_mem : ∀ d' : S.G'.Dart, d' ∈ C ↔ S.M'.SameFace S.b_u' d' := by
    intro d'
    constructor
    · intro hd'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd'
      have hpow := hC_pow i
      simp only [Nat.mod_eq_of_lt hi] at hpow
      exact ⟨(i : ℤ), by rw [zpow_natCast, hpow]⟩
    · intro hsf
      obtain ⟨k, rfl⟩ := hsf.exists_nat_pow_eq
      rw [hC_pow k]
      exact List.getElem_mem _
  refine ⟨D_orig', hD_len, hD_head, hD_proj, ?_, hC_nodup, hC_mem, hC_step⟩
  have := hL.1
  change 3 ≤ C.length
  omega

/-- Data returned by slitting a `2`-connected planar map `(G, M)` along a simple strictly interior
path `P` (possibly empty) starting from an outer-face vertex `b_u.fst`. -/
structure SlitPath {W : Type u} {G : SimpleGraph W} (M : PlanarMap G) (b_u : G.Dart)
    (L : List G.Dart) (P : List W) where
  /-- Vertex carrier of the slit map. -/
  V' : Type u
  /-- Finiteness of the slit vertex carrier. -/
  finite' : Finite V'
  /-- The slit simple graph on `V'`. -/
  G' : SimpleGraph V'
  /-- The slit planar map on `G'`. -/
  M' : PlanarMap G'
  /-- The lifted outer dart corresponding to `b_u`. -/
  b_u' : G'.Dart
  /-- Canonical vertex lift `W → V'`. -/
  lift : W → V'
  /-- Vertex projection back to `W`. -/
  proj : V' → W
  proj_lift : ∀ w : W, proj (lift w) = w
  proj_adj : ∀ ⦃x y : V'⦄, G'.Adj x y → G.Adj (proj x) (proj y)
  /-- `G'` is `2`-vertex-connected. -/
  conn' : G'.IsVertexConnected 2
  /-- Original outer darts lifted to `M'`. -/
  D_orig' : List G'.Dart
  /-- Downward slit darts traversing the slit path from `b_u` into the interior. -/
  D_down : List G'.Dart
  /-- Upward slit darts returning from the slit tip back to the outer boundary. -/
  D_up : List G'.Dart
  D_orig'_len : D_orig'.length = L.length
  D_orig'_head : D_orig'.head? = some b_u'
  D_orig'_proj : ∀ (i : ℕ) (hi : i < L.length),
    proj (D_orig'[i]'(D_orig'_len ▸ hi)).fst = (L[i]'hi).fst ∧
    proj (D_orig'[i]'(D_orig'_len ▸ hi)).snd = (L[i]'hi).snd
  D_down_len : D_down.length = P.length
  D_up_len : D_up.length = P.length
  D_down_proj : ∀ (i : ℕ) (hi : i < P.length),
    proj (D_down[i]'(D_down_len ▸ hi)).fst = ((b_u.fst :: P)[i]'(by simp; omega)) ∧
    proj (D_down[i]'(D_down_len ▸ hi)).snd = P[i]'hi
  D_up_proj : ∀ (i : ℕ) (hi : i < P.length),
    proj (D_up[i]'(D_up_len ▸ hi)).fst = P[P.length - 1 - i]'(by omega) ∧
    proj (D_up[i]'(D_up_len ▸ hi)).snd = ((b_u.fst :: P)[P.length - 1 - i]'(by simp; omega))
  /-- Exact outer face cycle of `M'`. -/
  isFaceCycle : IsFaceCycle M' b_u' (D_orig' ++ D_down ++ D_up)
  /-- Outer vertices of `M'` are precisely preimages of original outer vertices and `P`. -/
  onOuter_proj : ∀ x : V',
    onOuter M' b_u' x ↔ onOuter M b_u (proj x) ∨ proj x ∈ P
  /-- Any two distinct vertices with equal projection split across `D_down.fst` and `D_up.snd`. -/
  dup_split : ∀ x₁ x₂ : V', x₁ ≠ x₂ → proj x₁ = proj x₂ →
    (x₁ ∈ D_down.map (·.fst) ∧ x₂ ∈ D_up.map (·.snd)) ∨
    (x₂ ∈ D_down.map (·.fst) ∧ x₁ ∈ D_up.map (·.snd))
  /-- Vertices outside the slit stem `b_u.fst :: P.dropLast` (or all vertices if `P = []`)
  have a unique preimage (`lift`). -/
  unique_preimage : ∀ w : W, (P ≠ [] → w ∉ b_u.fst :: P.dropLast) →
    ∀ x : V', proj x = w → x = lift w
  /-- Every non-duplicated vertex preserves all `G`-adjacencies at `lift w`. -/
  adj_lift_of_not_dup : ∀ w : W, (P ≠ [] → w ∉ b_u.fst :: P.dropLast) → ∀ z : W, G.Adj w z →
    ∃ x : V', proj x = z ∧ G'.Adj (lift w) x
  /-- Near-triangulation preservation. -/
  nearTri : (∀ d : G.Dart, ¬ M.SameFace d b_u → (M.facePerm ^ 3) d = d) →
    ∀ d' : G'.Dart, ¬ M'.SameFace d' b_u' → (M'.facePerm ^ 3) d' = d'
  /-- Exact non-outer dart count preservation. -/
  innerDart_card :
    Nat.card { d' : G'.Dart // ¬ M'.SameFace b_u' d' } =
      Nat.card { d : G.Dart // ¬ M.SameFace b_u d }
  /-- Forward lifting of interior face orbits. -/
  inner_lift : ∀ d : G.Dart, ¬ M.SameFace b_u d →
    ∃ d' : G'.Dart, ¬ M'.SameFace b_u' d' ∧
      ∀ n : ℕ, proj ((M'.facePerm ^ n) d').fst = ((M.facePerm ^ n) d).fst ∧
        proj ((M'.facePerm ^ n) d').snd = ((M.facePerm ^ n) d).snd
  /-- Backward projection of interior `facePerm` steps. -/
  inner_step_proj : ∀ d' : G'.Dart, ¬ M'.SameFace b_u' d' →
    ∃ d : G.Dart, ¬ M.SameFace b_u d ∧ proj d'.fst = d.fst ∧ proj d'.snd = d.snd ∧
      proj (M'.facePerm d').fst = (M.facePerm d).fst ∧
      proj (M'.facePerm d').snd = (M.facePerm d).snd

private theorem slitPath_aux : ∀ (n : ℕ) {W : Type u} [Finite W] {G : SimpleGraph W}
    (_ : G.IsVertexConnected 2) (M : PlanarMap G) {b_u : G.Dart} {L : List G.Dart}
    (_ : IsFaceCycle M b_u L) (_ : L.head? = some b_u)
    (P : List W) (_ : P.length = n) (_ : P.Nodup) (_ : ∀ w ∈ P, ¬ onOuter M b_u w)
    (_ : List.IsChain G.Adj (b_u.fst :: P)), Nonempty (SlitPath M b_u L P) := by
  intro n
  induction n with
  | zero =>
    intro W hFin G h2 M b_u L hL hhead P hlen _ _ _
    cases P with
    | cons _ _ => simp at hlen
    | nil =>
      exact ⟨{
        V' := W
        finite' := hFin
        G' := G
        M' := M
        b_u' := b_u
        lift := id
        proj := id
        proj_lift := fun _ ↦ rfl
        proj_adj := fun _ _ h ↦ h
        conn' := h2
        D_orig' := L
        D_down := []
        D_up := []
        D_orig'_len := rfl
        D_orig'_head := hhead
        D_orig'_proj := fun _ _ ↦ ⟨rfl, rfl⟩
        D_down_len := rfl
        D_up_len := rfl
        D_down_proj := fun _ hi ↦ by simp at hi
        D_up_proj := fun _ hi ↦ by simp at hi
        isFaceCycle := by simpa using hL
        onOuter_proj := fun x ↦ by simp
        dup_split := fun _ _ hne hproj ↦ (hne hproj).elim
        unique_preimage := fun _ _ _ h ↦ h
        adj_lift_of_not_dup := fun _ _ z hadj ↦ ⟨z, rfl, hadj⟩
        nearTri := fun h d' hd' ↦ h d' hd'
        innerDart_card := rfl
        inner_lift := fun d hd ↦ ⟨d, hd, fun _ ↦ ⟨rfl, rfl⟩⟩
        inner_step_proj := fun d' hd' ↦ ⟨d', hd', rfl, rfl, rfl, rfl⟩
      }⟩
  | succ k ih =>
    intro W hFin G h2 M b_u L hL hhead P hlen hnodup hout hchain
    cases P with
    | nil => simp at hlen
    | cons v rest =>
      have hv_out : ¬ onOuter M b_u v := hout v (List.mem_cons_self ..)
      have hv_ne_u : v ≠ b_u.fst := fun h ↦ hv_out (h ▸ ⟨b_u, M.sameFace_refl b_u, rfl⟩)
      have hadj_uv : G.Adj b_u.fst v := (List.isChain_cons_cons.mp hchain).1
      let e : G.Dart := ⟨(b_u.fst, v), hadj_uv⟩
      obtain ⟨S⟩ := slitOuterEdge h2 M (b_u := b_u) (e := e) rfl hv_out
      obtain ⟨D_orig₁, hD₁_len, hD₁_head, hD₁_proj, hD₁_cyc⟩ :=
        S.outerCycle h2 (b_u := b_u) (e := e) rfl hL hhead
      cases rest with
      | nil =>
        refine ⟨{
          V' := Option W
          finite' := inferInstance
          G' := S.G'
          M' := S.M'
          b_u' := S.b_u'
          lift := some
          proj := S.proj
          proj_lift := S.proj_some
          proj_adj := S.proj_adj
          conn' := S.conn'
          D_orig' := D_orig₁
          D_down := [S.e_in']
          D_up := [S.e_out']
          D_orig'_len := hD₁_len
          D_orig'_head := hD₁_head
          D_orig'_proj := hD₁_proj
          D_down_len := rfl
          D_up_len := rfl
          D_down_proj := fun i hi ↦ by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            exact ⟨by rw [List.getElem_cons_zero, S.e_in'_fst, S.proj_none]; rfl,
              by rw [List.getElem_cons_zero, S.e_in'_snd, S.proj_some]; rfl⟩
          D_up_proj := fun i hi ↦ by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            exact ⟨by rw [List.getElem_cons_zero, S.e_out'_fst, S.proj_some]; rfl,
              by rw [List.getElem_cons_zero, S.e_out'_snd, S.proj_some]; rfl⟩
          isFaceCycle := by simpa [List.append_assoc] using hD₁_cyc
          onOuter_proj := fun x ↦ by
            rw [S.onOuter_iff x]
            cases x with
            | none =>
              simp only [true_or, S.proj_none, true_iff]
              exact Or.inl ⟨b_u, M.sameFace_refl b_u, rfl⟩
            | some w =>
              simp only [S.proj_some, Option.some.injEq, List.mem_singleton, false_or, reduceCtorEq]
              constructor
              · rintro (rfl | ⟨w', rfl, hw⟩)
                · exact Or.inr rfl
                · exact Or.inl hw
              · rintro (hw | rfl)
                · exact Or.inr ⟨w, rfl, hw⟩
                · exact Or.inl rfl
          dup_split := fun x₁ x₂ hne hproj ↦ by
            cases x₁ with
            | none =>
              cases x₂ with
              | none => exact (hne rfl).elim
              | some w₂ =>
                rw [S.proj_none, S.proj_some] at hproj
                left
                exact ⟨by simp [S.e_in'_fst], by simp [S.e_out'_snd, hproj]⟩
            | some w₁ =>
              cases x₂ with
              | none =>
                rw [S.proj_some, S.proj_none] at hproj
                right
                exact ⟨by simp [S.e_in'_fst], by simp [S.e_out'_snd, hproj]⟩
              | some w₂ =>
                rw [S.proj_some, S.proj_some] at hproj
                exact (hne (congrArg some hproj)).elim
          unique_preimage := fun w hw x hpx ↦ by
            have hne_u : w ≠ b_u.fst := by simpa using hw (by simp)
            cases x with
            | none => rw [S.proj_none] at hpx; exact (hne_u hpx.symm).elim
            | some w' => rw [S.proj_some] at hpx; exact congrArg some hpx
          adj_lift_of_not_dup := fun w hw z hadj ↦
            S.adj_of_ne_u w (by simpa using hw (by simp)) z hadj
          nearTri := S.nearTri
          innerDart_card := S.innerDart_card
          inner_lift := S.inner_lift
          inner_step_proj := S.inner_step_proj
        }⟩
      | cons w tl =>
        let L₁ : List S.G'.Dart := [S.e_out'] ++ D_orig₁ ++ [S.e_in']
        have hsf_bu_out : S.M'.SameFace S.b_u' S.e_out' :=
          (hD₁_cyc.2.2.1 S.e_out').mp (by simp)
        have hL₁_cyc : IsFaceCycle S.M' S.e_out' L₁ := by
          have hrot : IsFaceCycle S.M' S.b_u' ([S.e_out'] ++ (D_orig₁ ++ [S.e_in'])) :=
            IsFaceCycle.rotate (L₁ := D_orig₁ ++ [S.e_in']) (L₂ := [S.e_out'])
              (by simpa [List.append_assoc] using hD₁_cyc)
          have hrot' : IsFaceCycle S.M' S.b_u' L₁ := by simpa [L₁, List.append_assoc] using hrot
          exact hrot'.change_base hsf_bu_out
        have hL₁_head : L₁.head? = some S.e_out' := rfl
        let P₁ : List (Option W) := (w :: tl).map some
        have hP₁_len : P₁.length = (w :: tl).length := by simp [P₁]
        have hP₁_k : P₁.length = k := by
          have h1 : (v :: w :: tl).length = (w :: tl).length + 1 := rfl
          omega
        have hP₁_nodup : P₁.Nodup :=
          (List.nodup_cons.mp hnodup).2.map (fun _ _ ↦ Option.some.inj)
        have hP₁_out : ∀ x ∈ P₁, ¬ onOuter S.M' S.e_out' x := by
          intro x hx
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
          rw [onOuter_congr_sameFace hsf_bu_out.symm, S.onOuter_iff]
          rintro (h1 | h2' | ⟨z', hz', hout_z'⟩)
          · cases h1
          · have hze : z = v := Option.some.inj h2'
            exact (List.nodup_cons.mp hnodup).1 (hze ▸ hz)
          · exact hout z (List.mem_cons_of_mem v hz) (Option.some.inj hz' ▸ hout_z')
        have hP₁_chain : List.IsChain S.G'.Adj (S.e_out'.fst :: P₁) := by
          have hch_v : List.IsChain G.Adj (v :: w :: tl) := (List.isChain_cons_cons.mp hchain).2
          rw [S.e_out'_fst]
          change List.IsChain S.G'.Adj ((v :: w :: tl).map some)
          rw [List.isChain_iff_getElem] at hch_v ⊢
          intro i hi
          have hi' : i + 1 < (v :: w :: tl).length := by simpa using hi
          simp only [List.getElem_map]
          have hab := hch_v i hi'
          have ha : (v :: w :: tl)[i]'(by omega) ∈ v :: w :: tl := List.getElem_mem _
          have hb : (v :: w :: tl)[i + 1]'hi' ∈ v :: w :: tl := List.getElem_mem _
          have ha_ne : (v :: w :: tl)[i]'(by omega) ≠ b_u.fst := fun h ↦
            hout _ ha (h ▸ ⟨b_u, M.sameFace_refl b_u, rfl⟩)
          have hb_ne : (v :: w :: tl)[i + 1]'hi' ≠ b_u.fst := fun h ↦
            hout _ hb (h ▸ ⟨b_u, M.sameFace_refl b_u, rfl⟩)
          obtain ⟨x, hpx, hadj'⟩ := S.adj_of_ne_u _ ha_ne _ hab
          cases x with
          | none => rw [S.proj_none] at hpx; exact (hb_ne hpx.symm).elim
          | some b' => rw [S.proj_some] at hpx; exact hpx ▸ hadj'
        obtain ⟨T⟩ := ih (W := Option W) S.conn' S.M' hL₁_cyc hL₁_head P₁ hP₁_k hP₁_nodup
          hP₁_out hP₁_chain
        have hTD_len : T.D_orig'.length = L.length + 2 := by
          rw [T.D_orig'_len]; simp [L₁, hD₁_len]
        have hL_pos : 0 < L.length := by have := hL.1; omega
        let e_out₂ : T.G'.Dart := T.D_orig'[0]'(by omega)
        let e_in₂ : T.G'.Dart := T.D_orig'[L.length + 1]'(by omega)
        let D_orig₂ : List T.G'.Dart := (T.D_orig'.tail).dropLast
        have hD₂_len : D_orig₂.length = L.length := by
          simp [D_orig₂, hTD_len]
        have hTD_split : T.D_orig' = [e_out₂] ++ D_orig₂ ++ [e_in₂] := by
          apply List.ext_getElem
          · simp [hTD_len, hD₂_len]
          · intro i hi1 hi2
            by_cases h0 : i = 0
            · subst h0; rfl
            · by_cases hlt : i < L.length + 1
              · have hi_m : i - 1 < D_orig₂.length := by omega
                have h1 : ([e_out₂] ++ D_orig₂ ++ [e_in₂])[i]'hi2 = D_orig₂[i - 1]'hi_m := by
                  rw [List.getElem_append_left (by simp [hD₂_len]; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp
                rw [h1]
                simp only [D_orig₂, List.getElem_dropLast, List.getElem_tail]
                congr 1; omega
              · have hi_eq : i = L.length + 1 := by omega
                subst hi_eq
                rw [List.getElem_append_right (by simp [hD₂_len])]
                simp [hD₂_len, e_in₂]
        let b_u₂ : T.G'.Dart := D_orig₂[0]'(by omega)
        have hD₂_head : D_orig₂.head? = some b_u₂ := by
          cases h : D_orig₂ with
          | nil => simp [h] at hD₂_len; omega
          | cons d tl' => simp [b_u₂, h]
        have hD₂_get : ∀ (i : ℕ) (hi : i < L.length),
            D_orig₂[i]'(hD₂_len ▸ hi) = T.D_orig'[i + 1]'(by omega) := fun i hi ↦ by
          simp only [D_orig₂, List.getElem_dropLast, List.getElem_tail]
        have hL₁_get : ∀ (i : ℕ) (hi : i < L.length),
            L₁[i + 1]'(by simp [L₁, hD₁_len]; omega) = D_orig₁[i]'(hD₁_len ▸ hi) := fun i hi ↦ by
          simp only [L₁]
          rw [List.getElem_append_left (by simp [hD₁_len]; omega),
            List.getElem_append_right (by simp)]
          simp
        have he_out₂_proj :
            T.proj e_out₂.fst = S.e_out'.fst ∧ T.proj e_out₂.snd = S.e_out'.snd := by
          simpa [e_out₂, L₁] using T.D_orig'_proj 0 (by simp [L₁, hD₁_len])
        have he_in₂_proj :
            T.proj e_in₂.fst = S.e_in'.fst ∧ T.proj e_in₂.snd = S.e_in'.snd := by
          have h := T.D_orig'_proj (L.length + 1) (by simp [L₁, hD₁_len])
          have hL₁_last : L₁[L.length + 1]'(by simp [L₁, hD₁_len]) = S.e_in' := by
            simp only [L₁]
            rw [List.getElem_append_right (by simp [hD₁_len])]
            simp [hD₁_len]
          rw [hL₁_last] at h
          exact h
        have hcyc_rot : IsFaceCycle T.M' T.b_u'
            (D_orig₂ ++ ([e_in₂] ++ T.D_down) ++ (T.D_up ++ [e_out₂])) := by
          have h1 : IsFaceCycle T.M' T.b_u'
              ([e_out₂] ++ (D_orig₂ ++ [e_in₂] ++ T.D_down ++ T.D_up)) := by
            have h := T.isFaceCycle
            rw [hTD_split] at h
            simpa [List.append_assoc] using h
          have h2' := IsFaceCycle.rotate h1
          simpa [List.append_assoc] using h2'
        have hsf_bu₂ : T.M'.SameFace T.b_u' b_u₂ :=
          (hcyc_rot.2.2.1 b_u₂).mp (by
            refine List.mem_append_left _ (List.mem_append_left _ ?_)
            exact List.getElem_mem _)
        have hcyc₂ : IsFaceCycle T.M' b_u₂
            (D_orig₂ ++ ([e_in₂] ++ T.D_down) ++ (T.D_up ++ [e_out₂])) :=
          hcyc_rot.change_base hsf_bu₂
        have hnone_not_dup : P₁ ≠ [] → (none : Option W) ∉ S.e_out'.fst :: P₁.dropLast := by
          intro _
          rw [S.e_out'_fst]
          simp only [List.mem_cons, reduceCtorEq, false_or]
          intro hmem
          have hsub := List.dropLast_subset P₁ hmem
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hsub
          cases hz
        have hbu_not_dup : P₁ ≠ [] → some b_u.fst ∉ S.e_out'.fst :: P₁.dropLast := by
          intro _
          rw [S.e_out'_fst]
          simp only [List.mem_cons, Option.some.injEq, not_or]
          refine ⟨hv_ne_u.symm, fun hmem ↦ ?_⟩
          have hsub := List.dropLast_subset P₁ hmem
          obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp hsub
          exact hout z (List.mem_cons_of_mem v hz)
            ((Option.some.inj hzeq) ▸ ⟨b_u, M.sameFace_refl b_u, rfl⟩)
        have hnot_dup_lift : ∀ z : W,
            ((v :: w :: tl) ≠ [] → z ∉ b_u.fst :: (v :: w :: tl).dropLast) →
            (P₁ ≠ [] → some z ∉ S.e_out'.fst :: P₁.dropLast) := by
          intro z hz _
          have hz' := hz (by simp)
          rw [S.e_out'_fst]
          simp only [List.mem_cons, Option.some.injEq, not_or]
          refine ⟨fun h ↦ hz' (List.mem_cons_of_mem _ (by
            rw [List.dropLast_cons_of_ne_nil (by simp)]; exact h ▸ List.mem_cons_self ..)),
            fun hmem ↦ ?_⟩
          have hdl : P₁.dropLast = (w :: tl).dropLast.map some := by
            simp [P₁, List.map_dropLast]
          rw [hdl] at hmem
          obtain ⟨z', hz'', hzeq⟩ := List.mem_map.mp hmem
          have : z ∈ (v :: w :: tl).dropLast := by
            rw [List.dropLast_cons_of_ne_nil (by simp)]
            exact List.mem_cons_of_mem v ((Option.some.inj hzeq) ▸ hz'')
          exact hz' (List.mem_cons_of_mem _ this)
        refine ⟨{
          V' := T.V'
          finite' := T.finite'
          G' := T.G'
          M' := T.M'
          b_u' := b_u₂
          lift := fun z ↦ T.lift (some z)
          proj := fun x ↦ S.proj (T.proj x)
          proj_lift := fun z ↦ by
            rw [T.proj_lift, S.proj_some]
          proj_adj := fun _ _ h ↦ S.proj_adj (T.proj_adj h)
          conn' := T.conn'
          D_orig' := D_orig₂
          D_down := [e_in₂] ++ T.D_down
          D_up := T.D_up ++ [e_out₂]
          D_orig'_len := hD₂_len
          D_orig'_head := hD₂_head
          D_orig'_proj := fun i hi ↦ by
            rw [hD₂_get i hi]
            have h1 := T.D_orig'_proj (i + 1) (by simp [L₁, hD₁_len]; omega)
            rw [hL₁_get i hi] at h1
            rw [h1.1, h1.2]
            exact hD₁_proj i hi
          D_down_len := by
            simp only [List.length_append, List.length_cons, List.length_nil, T.D_down_len, hP₁_len]
            omega
          D_up_len := by
            simp only [List.length_append, List.length_cons, List.length_nil, T.D_up_len, hP₁_len]
          D_down_proj := fun i hi ↦ by
            cases i with
            | zero =>
              simp only [List.cons_append, List.nil_append, List.getElem_cons_zero]
              rw [he_in₂_proj.1, he_in₂_proj.2, S.e_in'_fst, S.e_in'_snd, S.proj_none, S.proj_some]
              exact ⟨rfl, rfl⟩
            | succ j =>
              have hj : j < P₁.length := by simp [P₁] at hi ⊢; omega
              have h1 := T.D_down_proj j hj
              simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
              rw [h1.1, h1.2]
              have hfst_eq : (S.e_out'.fst :: P₁)[j]'(by simp; omega) =
                  some ((v :: w :: tl)[j]'(by simp [P₁] at hj; simp; omega)) := by
                cases j with
                | zero => simp [S.e_out'_fst]; rfl
                | succ j' => simp only [P₁, List.getElem_cons_succ, List.getElem_map]
              have hsnd_eq : P₁[j]'hj = some ((w :: tl)[j]'(hP₁_len ▸ hj)) := by
                simp only [P₁, List.getElem_map]
              rw [hfst_eq, hsnd_eq, S.proj_some, S.proj_some]
              exact ⟨rfl, rfl⟩
          D_up_proj := fun i hi ↦ by
            have hlen_u : T.D_up.length = (w :: tl).length := T.D_up_len.trans hP₁_len
            by_cases hlt : i < T.D_up.length
            · have hi' : i < P₁.length := T.D_up_len ▸ hlt
              have h1 := T.D_up_proj i hi'
              rw [List.getElem_append_left hlt, h1.1, h1.2]
              have hidx : (v :: w :: tl).length - 1 - i = (P₁.length - 1 - i) + 1 := by
                have hlen_v : (v :: w :: tl).length = P₁.length + 1 := by
                  rw [hP₁_len]; rfl
                omega
              have hfst_eq : P₁[P₁.length - 1 - i]'(by omega) =
                  some ((v :: w :: tl)[(v :: w :: tl).length - 1 - i]'(by omega)) := by
                simp only [hidx, List.getElem_cons_succ, P₁, List.getElem_map]
              have hsnd_eq : (S.e_out'.fst :: P₁)[P₁.length - 1 - i]'(by simp; omega) =
                  some ((b_u.fst :: v :: w :: tl)[(v :: w :: tl).length - 1 - i]'(by
                    simp; omega)) := by
                simp only [hidx, List.getElem_cons_succ, S.e_out'_fst]
                exact List.getElem_map (f := some) (l := v :: w :: tl) (i := P₁.length - 1 - i)
              rw [hfst_eq, hsnd_eq, S.proj_some, S.proj_some]
              exact ⟨rfl, rfl⟩
            · have hi_eq : i = T.D_up.length := by
                have hlen_v : (v :: w :: tl).length = T.D_up.length + 1 := by
                  rw [hlen_u]; rfl
                omega
              subst hi_eq
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              rw [he_out₂_proj.1, he_out₂_proj.2, S.e_out'_fst, S.e_out'_snd, S.proj_some,
                S.proj_some]
              have hsub0 : (v :: w :: tl).length - 1 - T.D_up.length = 0 := by
                rw [T.D_up_len, hP₁_len]; simp
              simp only [hsub0, List.getElem_cons_zero]
              exact ⟨rfl, rfl⟩
          isFaceCycle := hcyc₂
          onOuter_proj := fun x ↦ by
            rw [onOuter_congr_sameFace hsf_bu₂.symm, T.onOuter_proj x,
              onOuter_congr_sameFace hsf_bu_out.symm, S.onOuter_iff]
            cases hTx : T.proj x with
            | none =>
              simp only [S.proj_none, true_or, true_iff]
              exact Or.inl ⟨b_u, M.sameFace_refl b_u, rfl⟩
            | some z =>
              simp only [S.proj_some, P₁, List.mem_map, Option.some.injEq, exists_eq_right,
                reduceCtorEq, false_or, List.mem_cons]
              constructor
              · rintro ((rfl | ⟨z', rfl, hz'⟩) | hz)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl hz'
                · exact Or.inr (Or.inr hz)
              · rintro (hz | rfl | hz)
                · exact Or.inl (Or.inr ⟨z, rfl, hz⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr hz
          dup_split := fun x₁ x₂ hne hproj ↦ by
            by_cases hT : T.proj x₁ = T.proj x₂
            · rcases T.dup_split x₁ x₂ hne hT with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
              · left; exact ⟨by simp [h1], by simp [h2']⟩
              · right; exact ⟨by simp [h1], by simp [h2']⟩
            · have he_in_eq : e_in₂.fst = T.lift (none : Option W) :=
                T.unique_preimage none hnone_not_dup e_in₂.fst (he_in₂_proj.1.trans S.e_in'_fst)
              have he_out_eq : e_out₂.snd = T.lift (some b_u.fst) :=
                T.unique_preimage (some b_u.fst) hbu_not_dup e_out₂.snd
                  (he_out₂_proj.2.trans S.e_out'_snd)
              cases h1 : T.proj x₁ with
              | none =>
                cases h2' : T.proj x₂ with
                | none => exact (hT (h1.trans h2'.symm)).elim
                | some z₂ =>
                  rw [h1, h2', S.proj_none, S.proj_some] at hproj
                  have hx₁ : x₁ = e_in₂.fst :=
                    (T.unique_preimage none hnone_not_dup x₁ h1).trans he_in_eq.symm
                  have hx₂ : x₂ = e_out₂.snd :=
                    (T.unique_preimage (some b_u.fst) hbu_not_dup x₂
                      (h2'.trans (congrArg some hproj.symm))).trans he_out_eq.symm
                  left; exact ⟨by simp [hx₁], by simp [hx₂]⟩
              | some z₁ =>
                cases h2' : T.proj x₂ with
                | none =>
                  rw [h1, h2', S.proj_some, S.proj_none] at hproj
                  have hx₂ : x₂ = e_in₂.fst :=
                    (T.unique_preimage none hnone_not_dup x₂ h2').trans he_in_eq.symm
                  have hx₁ : x₁ = e_out₂.snd :=
                    (T.unique_preimage (some b_u.fst) hbu_not_dup x₁
                      (h1.trans (congrArg some hproj))).trans he_out_eq.symm
                  right; exact ⟨by simp [hx₂], by simp [hx₁]⟩
                | some z₂ =>
                  rw [h1, h2', S.proj_some, S.proj_some] at hproj
                  exact (hT (h1.trans (congrArg some hproj) |>.trans h2'.symm)).elim
          unique_preimage := fun z hz x hpx ↦ by
            have hz_u : z ≠ b_u.fst := fun h ↦ hz (by simp) (h ▸ List.mem_cons_self ..)
            have hTx : T.proj x = some z := by
              cases h : T.proj x with
              | none => rw [h, S.proj_none] at hpx; exact (hz_u hpx.symm).elim
              | some z' => rw [h, S.proj_some] at hpx; exact congrArg some hpx
            exact T.unique_preimage (some z) (hnot_dup_lift z hz) x hTx
          adj_lift_of_not_dup := fun z hz z' hadj ↦ by
            have hz_u : z ≠ b_u.fst := fun h ↦ hz (by simp) (h ▸ List.mem_cons_self ..)
            obtain ⟨y, hpy, hadj₁⟩ := S.adj_of_ne_u z hz_u z' hadj
            obtain ⟨x, hpx, hadj₂⟩ := T.adj_lift_of_not_dup (some z) (hnot_dup_lift z hz) y hadj₁
            exact ⟨x, by rw [hpx, hpy], hadj₂⟩
          nearTri := fun htri d' hnot ↦ by
            have hnot₁ : ¬ T.M'.SameFace d' T.b_u' := fun h ↦ hnot (h.trans hsf_bu₂)
            refine T.nearTri (fun d₁ hnotS ↦ S.nearTri htri d₁ (fun h ↦ ?_)) d' hnot₁
            exact hnotS (h.trans hsf_bu_out)
          innerDart_card := by
            have hc1 : Nat.card { d' : T.G'.Dart // ¬ T.M'.SameFace b_u₂ d' } =
                Nat.card { d' : T.G'.Dart // ¬ T.M'.SameFace T.b_u' d' } := by
              refine Nat.card_congr
                { toFun := fun ⟨d', hd'⟩ ↦ ⟨d', fun h ↦ hd' (hsf_bu₂.symm.trans h)⟩
                  invFun := fun ⟨d', hd'⟩ ↦ ⟨d', fun h ↦ hd' (hsf_bu₂.trans h)⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            have hc2 : Nat.card { d' : S.G'.Dart // ¬ S.M'.SameFace S.e_out' d' } =
                Nat.card { d' : S.G'.Dart // ¬ S.M'.SameFace S.b_u' d' } := by
              refine Nat.card_congr
                { toFun := fun ⟨d', hd'⟩ ↦ ⟨d', fun h ↦ hd' (hsf_bu_out.symm.trans h)⟩
                  invFun := fun ⟨d', hd'⟩ ↦ ⟨d', fun h ↦ hd' (hsf_bu_out.trans h)⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            rw [hc1, T.innerDart_card, hc2, S.innerDart_card]
          inner_lift := fun d hnd ↦ by
            obtain ⟨d₁, hnd₁, h1⟩ := S.inner_lift d hnd
            have hnd₁' : ¬ S.M'.SameFace S.e_out' d₁ := fun h ↦ hnd₁ (hsf_bu_out.trans h)
            obtain ⟨d₂, hnd₂, h2'⟩ := T.inner_lift d₁ hnd₁'
            refine ⟨d₂, fun h ↦ hnd₂ (hsf_bu₂.trans h), fun n ↦ ?_⟩
            rw [(h2' n).1, (h2' n).2]
            exact h1 n
          inner_step_proj := fun d' hnd' ↦ by
            have hnd₁' : ¬ T.M'.SameFace T.b_u' d' := fun h ↦ hnd' (hsf_bu₂.symm.trans h)
            obtain ⟨d₁, hnd₁, hf1, hs1, hfp1, hsp1⟩ := T.inner_step_proj d' hnd₁'
            have hndS : ¬ S.M'.SameFace S.b_u' d₁ := fun h ↦ hnd₁ (hsf_bu_out.symm.trans h)
            obtain ⟨d, hnd, hf, hs, hfp, hsp⟩ := S.inner_step_proj d₁ hndS
            exact ⟨d, hnd, by rw [hf1, hf], by rw [hs1, hs], by rw [hfp1, hfp], by rw [hsp1, hsp]⟩
        }⟩

/-- **Multi-Edge Path Slitting Theorem**: slitting a `2`-connected planar map `(G, M)` along any
simple strictly interior path `P` (possibly empty) starting from `b_u.fst` yields a `SlitPath`. -/
theorem slitPath {W : Type u} [Finite W] {G : SimpleGraph W}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) {b_u : G.Dart} {L : List G.Dart}
    (hL : IsFaceCycle M b_u L) (hhead : L.head? = some b_u)
    (P : List W) (hnodup : P.Nodup) (hout : ∀ w ∈ P, ¬ onOuter M b_u w)
    (hchain : List.IsChain G.Adj (b_u.fst :: P)) : Nonempty (SlitPath M b_u L P) :=
  slitPath_aux P.length h2 M hL hhead P rfl hnodup hout hchain

end SlitPath

end Papers.arxiv_2106_08003
