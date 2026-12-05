module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Cotree Dual-Tree Separator for Planar Triangulations

This module proves the purely combinatorial `ZMod 2` cotree dual-tree separator theorem
(`cotree_dual_tree_separator`) unconditionally under standard Lean axioms (zero megatheorems):

1. `empty_of_even_deg_sub_tree`: an even-degree subset of edges of a finite tree is empty.
2. `cotree_dual_tree_separator`: in any `2`-vertex-connected full planar triangulation `M` on `≥ 4`
   vertices with a rooted spanning tree `T` of radius `≤ radius`, the dual cotree `T*` is a tree,
   fundamental dual cuts equal fundamental cycles of `T` (by `ZMod 2` degree parity), and walking
   to a sink triangle `f*` yields a vertex separator `R` containing the root `r` with
   `#(R.erase r) ≤ 3 * radius` whose deletion leaves every connected component of weight `≤ W / 2`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

open SimpleGraph

/-! ### 1. `ZMod 2` Degree Parity in Trees -/

section TreeParity

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma even_iff_zmod2_eq_zero (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma card_filter_symmDiff_zmod2 {α : Type*} [DecidableEq α]
    (A B : Finset α) (p : α → Prop) [DecidablePred p] :
    (((symmDiff A B).filter p).card : ZMod 2) =
      ((A.filter p).card : ZMod 2) + ((B.filter p).card : ZMod 2) := by
  have hsub_eq : ∀ S : Finset α, S ⊆ A ∪ B →
      ((S.filter p).card : ZMod 2) = ∑ x ∈ A ∪ B, if x ∈ S ∧ p x then (1 : ZMod 2) else 0 := by
    intro S hS
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxS, hpx⟩ ↦ ⟨hS hxS, hxS, hpx⟩, fun ⟨_, hxS, hpx⟩ ↦ ⟨hxS, hpx⟩⟩
  rw [hsub_eq (symmDiff A B) (by
        intro x hx
        rcases Finset.mem_symmDiff.mp hx with ⟨hA, _⟩ | ⟨hB, _⟩
        · exact Finset.mem_union_left B hA
        · exact Finset.mem_union_right A hB),
      hsub_eq A Finset.subset_union_left,
      hsub_eq B Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hp : p x <;> by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [Finset.mem_symmDiff, hp, hA, hB, zmod2_add_self]

private lemma trail_edges_deg_zmod2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hnd : p.edges.Nodup) (v : V) :
    (((p.edges.toFinset).filter (fun e ↦ v ∈ e)).card : ZMod 2) =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then (1 : ZMod 2) else 0) := by
  induction p with
  | @nil a =>
    simp [zmod2_add_self]
  | @cons u w b huw rest ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    rw [Walk.edges_cons, List.toFinset_cons]
    have hnotmem : s(u, w) ∉ rest.edges.toFinset := by
      rw [List.mem_toFinset]; exact hnd.1
    have hfilt : ((insert s(u, w) rest.edges.toFinset).filter (fun e ↦ v ∈ e)).card =
        (if v ∈ s(u, w) then 1 else 0) + (rest.edges.toFinset.filter (fun e ↦ v ∈ e)).card := by
      by_cases hv : v ∈ s(u, w)
      · simp only [Finset.filter_insert, hv, ↓reduceIte,
          Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1), add_comm]
      · simp only [Finset.filter_insert, hv, ↓reduceIte, zero_add]
    rw [hfilt, Nat.cast_add, ih']
    have huw_ne : u ≠ w := G.ne_of_adj huw
    have hind : (((if v ∈ s(u, w) then (1 : ℕ) else 0) : ℕ) : ZMod 2) =
        (if v = u then (1 : ZMod 2) else 0) + (if v = w then (1 : ZMod 2) else 0) := by
      by_cases hvu : v = u
      · subst hvu; simp [huw_ne]
      · by_cases hvw : v = w
        · subst hvw; simp [Ne.symm huw_ne]
        · simp [Sym2.mem_iff, hvu, hvw]
    rw [hind, add_assoc]
    have hcancel : (if v = w then (1 : ZMod 2) else 0) +
        ((if v = w then (1 : ZMod 2) else 0) + (if v = b then (1 : ZMod 2) else 0)) =
        if v = b then (1 : ZMod 2) else 0 := by
      rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hcancel]

/-- Any edge subset of a finite tree with even degree at every vertex is empty. -/
private lemma empty_of_even_deg_sub_tree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (S : Finset (Sym2 V))
    (hST : S ⊆ T.edgeFinset) (heven : ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card) :
    S = ∅ := by
  classical
  have _ : Nonempty V := hT.connected.nonempty
  by_contra hne
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let GS : SimpleGraph V := fromEdgeSet (S : Set (Sym2 V))
  have hGS_le : GS ≤ T := by
    intro u v huv
    have hmem : s(u, v) ∈ S := huv.1
    exact mem_edgeFinset.mp (hST hmem)
  have hGS_acyc : GS.IsAcyclic := hT.isAcyclic.anti hGS_le
  have hGS_edges : GS.edgeFinset = S := by
    ext e
    rw [mem_edgeFinset]
    induction e using Sym2.ind with | _ x y =>
      simp only [GS, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, T.ne_of_adj (mem_edgeFinset.mp (hST h))⟩⟩
  have hex_max : ∃ (u v : V) (p : GS.Walk u v), p.IsPath ∧
      ∀ (u' v' : V) (q : GS.Walk u' v'), q.IsPath → q.length ≤ p.length := by
    let L : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
      ∃ (u v : V) (p : GS.Walk u v), p.IsPath ∧ p.length = k
    have hL_ne : L.Nonempty := by
      obtain ⟨v₀⟩ := hT.connected.nonempty
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩⟩
    let kmax := L.max' hL_ne
    obtain ⟨u, v, p, hp, hlen⟩ := (Finset.mem_filter.mp (L.max'_mem hL_ne)).2
    refine ⟨u, v, p, hp, fun u' v' q hq ↦ ?_⟩
    have hq_lt : q.length < Fintype.card V + 1 := by
      have hcard := hq.support_nodup.length_le_card
      rw [Walk.length_support] at hcard
      omega
    have hq_mem : q.length ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hq_lt, u', v', q, hq, rfl⟩
    rw [hlen]
    exact L.le_max' q.length hq_mem
  obtain ⟨u, v, p, hp, hmax⟩ := hex_max
  have he₀_edge : e₀ ∈ GS.edgeFinset := hGS_edges.symm ▸ he₀
  have hp_pos : 1 ≤ p.length := by
    induction e₀ using Sym2.ind with | _ x y =>
      have hxy : GS.Adj x y := mem_edgeFinset.mp he₀_edge
      have h1 := hmax x y (Walk.cons hxy .nil) (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
      simpa using h1
  have hp_not_nil : ¬ p.Nil := by
    intro hnil
    rw [Walk.length_eq_zero_iff.mpr hnil] at hp_pos
    omega
  have hdeg_eq : GS.degree u = (S.filter (fun e ↦ u ∈ e)).card := by
    rw [← GS.card_incidenceFinset_eq_degree u]
    congr 1
    ext e
    simp only [mem_incidenceFinset, Finset.mem_filter, ← hGS_edges, mem_edgeFinset]
    rfl
  have hdeg_pos : 1 ≤ GS.degree u := by
    rw [SimpleGraph.degree, Finset.one_le_card]
    exact ⟨p.snd, (mem_neighborFinset GS u _).mpr (p.adj_snd hp_not_nil)⟩
  have hdeg_ge2 : 2 ≤ GS.degree u := by
    obtain ⟨k, hk⟩ := hdeg_eq ▸ heven u
    omega
  have hex_other : ∃ w ∈ GS.neighborFinset u, w ≠ p.snd := by
    by_contra h
    push Not at h
    have hsub : GS.neighborFinset u ⊆ {p.snd} := fun w hw ↦
      Finset.mem_singleton.mpr (h w hw)
    have hle : (GS.neighborFinset u).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    rw [← SimpleGraph.degree] at hle
    omega
  obtain ⟨w, hw_nbr, hw_ne⟩ := hex_other
  have huw : GS.Adj u w := (mem_neighborFinset GS u w).mp hw_nbr
  by_cases hw_supp : w ∈ p.support
  · exact hw_ne (hGS_acyc.eq_snd_of_adj_start hp huw hw_supp)
  · have hlonger := hmax w v (Walk.cons huw.symm p)
      ((Walk.cons_isPath_iff huw.symm p).mpr ⟨hp, hw_supp⟩)
    rw [Walk.length_cons] at hlonger
    omega

end TreeParity

/-! ### 2. Combinatorial Cotree Dual-Tree Separator -/

section CotreeDualSeparator

private lemma exists_dart_of_edge {V : Type*} {H : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ H.edgeSet) : ∃ d : H.Dart, d.edge = e := by
  induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩

/-- For any finite graph `H` on `V`, `Fintype.card H.Dart = 2 * H.edgeFinset.card`. -/
private lemma card_dart_eq_two_mul_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype.card H.Dart = 2 * H.edgeFinset.card := by
  classical
  have h1 : Fintype.card H.Dart = ∑ v : V, H.degree v := by
    let e : H.Dart ≃ Σ v : V, H.neighborFinset v :=
      { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, (mem_neighborFinset H d.fst d.snd).mpr d.adj⟩⟩
        invFun := fun ⟨v, ⟨w, hw⟩⟩ ↦ ⟨(v, w), (mem_neighborFinset H v w).mp hw⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.card_coe, SimpleGraph.degree]
  rw [h1, H.sum_degrees_eq_twice_card_edges]

/-- The number of orbits of `H.dartSymmPerm` equals `H.edgeFinset.card`. -/
private lemma orbitCount_dartSymmPerm_eq_card_edges {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    TauCeti.orbitCount H.dartSymmPerm = H.edgeFinset.card := by
  classical
  have hsymm_cycle : ∀ d₁ d₂ : H.Dart,
      H.dartSymmPerm.SameCycle d₁ d₂ ↔ d₁.edge = d₂.edge := by
    intro d₁ d₂
    have hinv : H.dartSymmPerm⁻¹ = H.dartSymmPerm :=
      inv_eq_iff_mul_eq_one.mpr (by
        ext d
        · exact congrArg (fun x : H.Dart ↦ x.fst) d.symm_symm
        · exact congrArg (fun x : H.Dart ↦ x.snd) d.symm_symm)
    constructor
    · rintro ⟨k, hk⟩
      have hpow : ∀ n : ℤ, (H.dartSymmPerm ^ n) d₁ = d₁ ∨ (H.dartSymmPerm ^ n) d₁ = d₁.symm := by
        intro n
        refine Int.induction_on n (Or.inl (by simp)) ?_ ?_
        · intro m ih
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h | h
          · right; rw [h]; rfl
          · left; rw [h]; exact d₁.symm_symm
        · intro m ih
          rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, hinv]
          rcases ih with h | h
          · right; rw [h]; rfl
          · left; rw [h]; exact d₁.symm_symm
      rcases hpow k with h | h
      · rw [← hk, h]
      · rw [← hk, h, Dart.edge_symm]
    · intro hedge
      rw [dart_edge_eq_iff] at hedge
      rcases hedge with rfl | h
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by rw [zpow_one]; change d₁.symm = d₂; rw [h, Dart.symm_symm]⟩
  let φ : Quotient (Equiv.Perm.SameCycle.setoid H.dartSymmPerm) → H.edgeFinset :=
    Quotient.lift (fun d : H.Dart ↦ ⟨d.edge, mem_edgeFinset.mpr d.edge_mem⟩) fun d₁ d₂ h ↦
      Subtype.ext ((hsymm_cycle d₁ d₂).mp h)
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound ((hsymm_cycle d₁ d₂).mpr (congrArg Subtype.val h))
  have hsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := mem_edgeFinset.mp he
      exact ⟨Quotient.mk _ ⟨(u, v), huv⟩, rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Purely combinatorial `ZMod 2` cotree dual-tree separator for a full planar triangulation `M`
on `≥ 4` vertices with a rooted spanning tree `T` of bounded radius. -/
theorem cotree_dual_tree_separator {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (h4 : 4 ≤ Fintype.card V) (h2 : H.IsVertexConnected 2)
    (M : H.PlanarMap) (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    {T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (r : V) (radius : ℕ) (hrad : ∀ v : V, ∃ p : T.Walk r v, p.length ≤ radius)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ R : Finset V,
      r ∈ R ∧
      (R.erase r).card ≤ 3 * radius ∧
      ∀ (C : (H.induce ((R : Set V)ᶜ)).ConnectedComponent) (S : Finset V),
        (∀ v : V, v ∈ S ↔ ∃ hv : v ∉ R,
          (H.induce ((R : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) →
        ∑ v ∈ S, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v := by
  classical
  -- Step 1: Faces and elementary triangulation facts.
  let Face := Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)
  let faceOf : H.Dart → Face := fun d ↦ Quotient.mk _ d
  have hface_eq_iff : ∀ d₁ d₂ : H.Dart, faceOf d₁ = faceOf d₂ ↔ M.SameFace d₁ d₂ :=
    fun _ _ ↦ Quotient.eq
  have hface_perm : ∀ d : H.Dart, faceOf (M.facePerm d) = faceOf d := fun d ↦
    (hface_eq_iff _ _).mpr ⟨-1, by rw [zpow_neg_one]; exact M.facePerm.symm_apply_apply d⟩
  have hface_rot : ∀ d : H.Dart, faceOf (M.rot d) = faceOf d.symm := fun d ↦ by
    have h1 : M.rot d = M.facePerm d.symm := by rw [M.facePerm_apply, d.symm_symm]
    rw [h1, hface_perm]
  have hface_mem3 : ∀ d₁ d₂ : H.Dart, faceOf d₁ = faceOf d₂ →
      d₂ = d₁ ∨ d₂ = M.facePerm d₁ ∨ d₂ = (M.facePerm ^ 2) d₁ := by
    intro d₁ d₂ h
    obtain ⟨k, hk⟩ := ((hface_eq_iff d₁ d₂).mp h).exists_nat_pow_eq
    have hpow3 : ∀ q : ℕ, (M.facePerm ^ (3 * q)) d₁ = d₁ := by
      intro q
      induction q with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, htri, ih]
    have hk_mod : (M.facePerm ^ k) d₁ = (M.facePerm ^ (k % 3)) d₁ := by
      conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, Equiv.Perm.mul_apply]
      rw [show (M.facePerm ^ (3 * (k / 3))) ((M.facePerm ^ (k % 3)) d₁) =
            (M.facePerm ^ (k % 3)) ((M.facePerm ^ (3 * (k / 3))) d₁) by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm],
        hpow3]
    rw [← hk, hk_mod]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    match hmod : k % 3 with
    | 0 => left; simp
    | 1 => right; left; simp
    | 2 => right; right; rfl
    | n + 3 => omega
  have hface_ne_symm : ∀ d : H.Dart, faceOf d ≠ faceOf d.symm := by
    intro d hsame
    have hsf : M.SameFace (M.facePerm d) d.symm :=
      ((hface_eq_iff (M.facePerm d) d).mp (hface_perm d)).trans ((hface_eq_iff d d.symm).mp hsame)
    have h1 : M.facePerm d = d.symm :=
      M.eq_of_sameFace_of_fst_eq h2 hsf (by rw [M.facePerm_fst]; rfl)
    have hsf2 : M.SameFace (M.facePerm (M.facePerm d)) d :=
      ((hface_eq_iff _ _).mp (hface_perm (M.facePerm d))).trans
        ((hface_eq_iff _ _).mp (hface_perm d))
    have h2' : M.facePerm (M.facePerm d) = d :=
      M.eq_of_sameFace_of_fst_eq h2 hsf2 (by rw [h1, M.facePerm_fst]; rfl)
    have h3 : (M.facePerm ^ 3) d = M.facePerm d := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, pow_two, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, h2']
    rw [htri d, h1] at h3
    exact H.ne_of_adj d.adj (congrArg (fun x : H.Dart ↦ x.fst) h3)
  -- Step 2: No two distinct edges share the same pair of faces (since `|V| ≥ 4`).
  have hdart_eq_of_faces : ∀ d₁ d₂ : H.Dart,
      faceOf d₁ = faceOf d₂ → faceOf d₁.symm = faceOf d₂.symm → d₁ = d₂ := by
    intro d₁ d₂ hf1 hf2
    by_contra hne
    let a := d₁.fst
    let b := d₁.snd
    let c := (M.facePerm d₁).snd
    have hf1_snd : ((M.facePerm ^ 2) d₁).fst = c := by
      rw [pow_two, Equiv.Perm.mul_apply, M.facePerm_fst]
    have hf2_snd : ((M.facePerm ^ 2) d₁).snd = a := by
      have h := M.facePerm_fst ((M.facePerm ^ 2) d₁)
      have h3 : M.facePerm ((M.facePerm ^ 2) d₁) = d₁ := by
        simpa [pow_succ'] using htri d₁
      rw [h3] at h; exact h.symm
    let e₀ := d₁.symm
    let e₁ := M.facePerm e₀
    let e₂ := (M.facePerm ^ 2) e₀
    have he₁_fst : e₁.fst = a := by rw [M.facePerm_fst]; rfl
    have he₂_snd : e₂.snd = b := by
      have h := M.facePerm_fst e₂
      have h3 : M.facePerm e₂ = e₀ := by simpa [e₂, pow_succ'] using htri e₀
      rw [h3] at h; exact h.symm
    have hrev_c : e₁.snd = c := by
      rcases hface_mem3 d₁ d₂ hf1 with rfl | hd2 | hd2
      · exact (hne rfl).elim
      · have hsym_ne : d₂.symm ≠ e₀ := fun h ↦
          hne (by simpa [e₀] using (congrArg Dart.symm h).symm)
        rcases hface_mem3 e₀ d₂.symm hf2 with h0 | h1 | h2e
        · exact (hsym_ne h0).elim
        · have hfst : d₂.symm.fst = a := by rw [h1, he₁_fst]
          have hfst2 : d₂.symm.fst = c := by rw [hd2]; rfl
          have hac : c = a := hfst2.symm.trans hfst
          have hcyc : ((M.facePerm ^ 2) d₁).fst = d₁.fst := hf1_snd.trans hac
          have heq := M.eq_of_sameFace_of_fst_eq h2
            ((hface_eq_iff _ _).mp (by rw [pow_two, Equiv.Perm.mul_apply, hface_perm, hface_perm]))
            hcyc
          have h3 : M.facePerm ((M.facePerm ^ 2) d₁) = d₁ := by simpa [pow_succ'] using htri d₁
          have h1eq : d₁ = M.facePerm d₁ := h3.symm.trans (congrArg M.facePerm heq)
          exact (H.ne_of_adj d₁.adj
            ((congrArg (fun x : H.Dart ↦ x.fst) h1eq).trans (M.facePerm_fst d₁))).elim
        · have hfst : e₂.fst = c := by dsimp only [e₂]; rw [← h2e, hd2]; rfl
          have he2_fst : e₂.fst = e₁.snd := by
            rw [show e₂ = M.facePerm e₁ from by simp [e₂, e₁, pow_two], M.facePerm_fst]
          exact he2_fst.symm.trans hfst
      · have hsym_ne : d₂.symm ≠ e₀ := fun h ↦
          hne (by simpa [e₀] using (congrArg Dart.symm h).symm)
        rcases hface_mem3 e₀ d₂.symm hf2 with h0 | h1 | h2e
        · exact (hsym_ne h0).elim
        · dsimp only [e₁]; rw [← h1, hd2]; exact hf1_snd
        · have hsnd : d₂.symm.snd = b := by rw [h2e, he₂_snd]
          have hsnd2 : d₂.symm.snd = c := by rw [hd2]; exact hf1_snd
          have hcb : c = b := hsnd2.symm.trans hsnd
          have := M.facePerm_fst d₁
          exact (H.ne_of_adj (M.facePerm d₁).adj (this.trans hcb.symm)).elim
    let S : Set H.Dart := {d₁, M.facePerm d₁, (M.facePerm ^ 2) d₁, e₀, e₁, e₂}
    have hS_face : ∀ d ∈ S, M.facePerm d ∈ S := by
      intro d hd
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by simp [pow_two])))
      · exact Or.inl (by simpa [pow_succ'] using htri d₁)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [e₂, e₁, pow_two])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [e₂, pow_succ'] using htri e₀))))
    have he₁_eq : e₁ = ((M.facePerm ^ 2) d₁).symm := by
      apply Dart.ext; apply Prod.ext
      · exact he₁_fst.trans hf2_snd.symm
      · exact hrev_c.trans hf1_snd.symm
    have he₂_eq : e₂ = (M.facePerm d₁).symm := by
      apply Dart.ext; apply Prod.ext
      · have he2_fst : e₂.fst = e₁.snd := by
          rw [show e₂ = M.facePerm e₁ from by simp [e₂, e₁, pow_two], M.facePerm_fst]
        exact he2_fst.trans hrev_c
      · exact he₂_snd.trans (M.facePerm_fst d₁).symm
    have hS_symm : ∀ d ∈ S, d.symm ∈ S := by
      intro d hd
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he₂_eq.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he₁_eq.symm))))
      · exact Or.inl (by simp [e₀])
      · exact Or.inr (Or.inr (Or.inl (by rw [he₁_eq, Dart.symm_symm])))
      · exact Or.inr (Or.inl (by rw [he₂_eq, Dart.symm_symm]))
    have hS_rot : ∀ d ∈ S, M.rot d ∈ S := fun d hd ↦ by
      have h1 : M.rot d = M.facePerm d.symm := by rw [M.facePerm_apply, d.symm_symm]
      rw [h1]; exact hS_face _ (hS_symm d hd)
    have hS_rot_pow : ∀ (k : ℕ) (d : H.Dart), d ∈ S → (M.rot ^ k) d ∈ S := by
      intro k
      induction k with
      | zero => intro d hd; simpa using hd
      | succ n ih =>
        intro d hd
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hS_rot _ (ih d hd)
    have hS_snd : ∀ d ∈ S, d.snd ∈ ({a, b, c} : Finset V) := by
      intro d hd
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [b]
      · simp [c]
      · simp [hf2_snd]
      · simp [e₀, a]
      · simp [hrev_c]
      · simp [he₂_snd]
    have hU_has_dart : ∀ u ∈ ({a, b, c} : Finset V), ∃ d ∈ S, d.fst = u := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨d₁, Set.mem_insert _ _, rfl⟩
      · exact ⟨M.facePerm d₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _), M.facePerm_fst d₁⟩
      · exact ⟨(M.facePerm ^ 2) d₁,
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), hf1_snd⟩
    have hall : ∀ v : V, v ∈ ({a, b, c} : Finset V) := by
      intro v
      obtain ⟨w⟩ := (h2.connected (by decide)) a v
      have hstep : ∀ {x y : V} (p : H.Walk x y),
          x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons x z y hxz rest ih =>
          intro hx
          apply ih
          obtain ⟨d₀, hd₀S, hd₀_fst⟩ := hU_has_dart x hx
          let e : H.Dart := ⟨(x, z), hxz⟩
          obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₀ e hd₀_fst).exists_nat_pow_eq
          have heS : e ∈ S := hk ▸ hS_rot_pow k d₀ hd₀S
          exact hS_snd e heS
      exact hstep w (by simp)
    have hcard_le : Fintype.card V ≤ 3 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ ({a, b, c} : Finset V).card := Finset.card_le_card (fun v _ ↦ hall v)
        _ ≤ 3 := (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    omega
  have hedge_eq_of_faces : ∀ d₁ d₂ : H.Dart,
      s(faceOf d₁, faceOf d₁.symm) = s(faceOf d₂, faceOf d₂.symm) → d₁.edge = d₂.edge := by
    intro d₁ d₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · rw [hdart_eq_of_faces d₁ d₂ h1 h2']
    · have hEq := hdart_eq_of_faces d₁ d₂.symm h1 (by simpa using h2')
      rw [hEq, Dart.edge_symm]
  -- Step 3: Dual cotree graph `Tstar` on `Face` and its edge count.
  let Tstar : SimpleGraph Face :=
    { Adj := fun f₁ f₂ ↦ ∃ d : H.Dart, ¬ T.Adj d.fst d.snd ∧ faceOf d = f₁ ∧ faceOf d.symm = f₂
      symm := ⟨fun _ _ ⟨d, hnotT, h1, h2'⟩ ↦
        ⟨d.symm, fun h ↦ hnotT h.symm, h2', by simpa using h1⟩⟩
      loopless := ⟨fun _ ⟨d, _, h1, h2'⟩ ↦ hface_ne_symm d (h1.trans h2'.symm)⟩ }
  have hTstar_card : Tstar.edgeFinset.card = H.edgeFinset.card - T.edgeFinset.card := by
    have hsub : T.edgeFinset ⊆ H.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (edgeSet_mono hTH (mem_edgeFinset.mp he))
    rw [← Finset.card_sdiff_of_subset hsub]
    symm
    refine Finset.card_bij
      (fun e (he : e ∈ H.edgeFinset \ T.edgeFinset) ↦
        let d : H.Dart := (exists_dart_of_edge (mem_edgeFinset.mp
          (Finset.mem_sdiff.mp he).1)).choose
        s(faceOf d, faceOf d.symm)) ?_ ?_ ?_
    · intro e he
      set d := (exists_dart_of_edge (mem_edgeFinset.mp
        (Finset.mem_sdiff.mp he).1)).choose
      have hd_edge : d.edge = e := (exists_dart_of_edge (mem_edgeFinset.mp
        (Finset.mem_sdiff.mp he).1)).choose_spec
      rw [mem_edgeFinset]
      refine ⟨d, fun hTadj ↦ (Finset.mem_sdiff.mp he).2 ?_, rfl, rfl⟩
      rw [← hd_edge, mem_edgeFinset]
      exact hTadj
    · intro e₁ he₁ e₂ he₂ hEq
      set d₁ := (exists_dart_of_edge (mem_edgeFinset.mp
        (Finset.mem_sdiff.mp he₁).1)).choose
      have hd₁ : d₁.edge = e₁ := (exists_dart_of_edge (mem_edgeFinset.mp
        (Finset.mem_sdiff.mp he₁).1)).choose_spec
      set d₂ := (exists_dart_of_edge (mem_edgeFinset.mp
        (Finset.mem_sdiff.mp he₂).1)).choose
      have hd₂ : d₂.edge = e₂ := (exists_dart_of_edge (mem_edgeFinset.mp
        (Finset.mem_sdiff.mp he₂).1)).choose_spec
      rw [← hd₁, ← hd₂]
      exact hedge_eq_of_faces d₁ d₂ hEq
    · intro eF heF
      induction eF using Sym2.ind with | _ f₁ f₂ =>
        obtain ⟨d, hnotT, rfl, rfl⟩ := mem_edgeFinset.mp heF
        have hmem : d.edge ∈ H.edgeFinset \ T.edgeFinset := by
          rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
          exact ⟨d.edge_mem, hnotT⟩
        refine ⟨d.edge, hmem, ?_⟩
        set d' := (exists_dart_of_edge (mem_edgeFinset.mp
          (Finset.mem_sdiff.mp hmem).1)).choose
        have hd' : d'.edge = d.edge := (exists_dart_of_edge (mem_edgeFinset.mp
          (Finset.mem_sdiff.mp hmem).1)).choose_spec
        rw [dart_edge_eq_iff] at hd'
        change s(faceOf d', faceOf d'.symm) = s(faceOf d, faceOf d.symm)
        rcases hd' with h | h
        · rw [h]
        · rw [h, Dart.symm_symm, Sym2.eq_swap]
  have hTstar_card_eq : Tstar.edgeFinset.card + 1 = Fintype.card Face := by
    have heuler := M.dartEulerChar_eq_two
    rw [dartEulerChar_eq_sum_sub_card_mul_right] at heuler
    have hnoiso : ∀ v : V, ∃ u : V, H.Adj v u := fun v ↦
      (H.degree_pos_iff_exists_adj v).mp (by have := h2.two_le_degree_of_two v; omega)
    have hrot := M.orbitCount_rot_eq_card hnoiso
    have hsym := orbitCount_dartSymmPerm_eq_card_edges H
    have hdart := card_dart_eq_two_mul_edgeFinset H
    have hface_cnt : TauCeti.orbitCount (M.rot * H.dartSymmPerm) = Fintype.card Face := by
      rw [← M.facePerm_def, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    have hT_cnt : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hT_le_H : T.edgeFinset.card ≤ H.edgeFinset.card :=
      Finset.card_le_card fun e he ↦ mem_edgeFinset.mpr (edgeSet_mono hTH (mem_edgeFinset.mp he))
    rw [hrot, hsym, hface_cnt, hdart] at heuler
    omega
  -- Step 4: Dual cuts `cutEdges A` have even degree at every vertex and are nonempty on proper
  -- cuts.
  let cutEdges (A : Finset Face) : Finset (Sym2 V) :=
    H.edgeFinset.filter fun e ↦ ∃ d : H.Dart, d.edge = e ∧ faceOf d ∈ A ∧ faceOf d.symm ∉ A
  have hcut_mem_iff : ∀ (A : Finset Face) (d : H.Dart),
      d.edge ∈ cutEdges A ↔ (faceOf d ∈ A) ≠ (faceOf d.symm ∈ A) := by
    intro A d
    simp only [cutEdges, Finset.mem_filter, mem_edgeFinset, d.edge_mem, true_and]
    constructor
    · rintro ⟨d', hd', h1, h2'⟩
      rw [dart_edge_eq_iff] at hd'
      rcases hd' with rfl | rfl
      · simp [h1, h2']
      · rw [Dart.symm_symm] at h2'; simp [h1, h2']
    · intro hne
      by_cases h1 : faceOf d ∈ A
      · have h2' : faceOf d.symm ∉ A := fun h ↦ hne (by simp [h1, h])
        exact ⟨d, rfl, h1, h2'⟩
      · have h2' : faceOf d.symm ∈ A := by
          by_contra h2n; exact hne (by simp [h1, h2n])
        exact ⟨d.symm, Dart.edge_symm d, h2', by simpa using h1⟩
  have hcut_even : ∀ (A : Finset Face) (v : V),
    Even ((cutEdges A).filter (fun e ↦ v ∈ e)).card := by
    intro A v
    rw [even_iff_zmod2_eq_zero]
    let outDarts : Finset H.Dart := Finset.univ.filter fun d : H.Dart ↦ d.fst = v
    let χ : H.Dart → ZMod 2 := fun d ↦ if faceOf d ∈ A then 1 else 0
    have hbij_rot : ∑ d ∈ outDarts, χ (M.rot d) = ∑ d ∈ outDarts, χ d := by
      refine Finset.sum_bij (fun d _ ↦ M.rot d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro d hd
        simp only [outDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [M.rot_fst, hd]
      · intro _ _ _ _ h; exact M.rot.injective h
      · intro d hd
        refine ⟨M.rot⁻¹ d, ?_, M.rot.apply_symm_apply d⟩
        simp only [outDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        have := M.rot_fst (M.rot⁻¹ d)
        rw [show M.rot (M.rot⁻¹ d) = d from M.rot.apply_symm_apply d] at this
        exact this.symm.trans hd
    have hsum_zero : ∑ d ∈ outDarts, (χ d + χ (M.rot d)) = 0 := by
      rw [Finset.sum_add_distrib, hbij_rot, zmod2_add_self]
    have hcard_eq : ((cutEdges A).filter (fun e ↦ v ∈ e)).card =
        (outDarts.filter fun d ↦ d.edge ∈ cutEdges A).card := by
      symm
      refine Finset.card_bij (fun d _ ↦ d.edge) ?_ ?_ ?_
      · intro d hd
        obtain ⟨hd_out, hd_cut⟩ := Finset.mem_filter.mp hd
        have hv : d.fst = v := (Finset.mem_filter.mp hd_out).2
        exact Finset.mem_filter.mpr ⟨hd_cut, by rw [← hv]; exact Sym2.mem_mk_left _ _⟩
      · intro d₁ hd₁ d₂ hd₂ hEq
        have h1 : d₁.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
        have h2' : d₂.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
        rw [dart_edge_eq_iff] at hEq
        rcases hEq with rfl | h
        · rfl
        · exfalso
          have hfst : d₁.fst = d₂.snd := congrArg (fun x : H.Dart ↦ x.fst) h
          exact H.ne_of_adj d₂.adj (h2'.trans (h1.symm.trans hfst))
      · intro e he
        obtain ⟨he_cut, hve⟩ := Finset.mem_filter.mp he
        have heH : e ∈ H.edgeFinset := (Finset.mem_filter.mp he_cut).1
        induction e using Sym2.ind with | _ x y =>
          have hxy : H.Adj x y := mem_edgeFinset.mp heH
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · refine ⟨⟨(v, y), hxy⟩, Finset.mem_filter.mpr ⟨?_, he_cut⟩, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · refine ⟨⟨(v, x), hxy.symm⟩, Finset.mem_filter.mpr
              ⟨?_, by simpa [Sym2.eq_swap] using he_cut⟩, Sym2.eq_swap⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [hcard_eq]
    have hsum_filt : ((outDarts.filter fun d ↦ d.edge ∈ cutEdges A).card : ZMod 2) =
        ∑ d ∈ outDarts, (χ d + χ (M.rot d)) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases h1 : faceOf d ∈ A <;> by_cases h2' : faceOf d.symm ∈ A <;>
        simp [hcut_mem_iff, χ, hface_rot, h1, h2', zmod2_add_self]
    rw [hsum_filt, hsum_zero]
  have hcut_nonempty : ∀ (A : Finset Face) (d₁ d₂ : H.Dart),
      faceOf d₁ ∈ A → faceOf d₂ ∉ A → (cutEdges A).Nonempty := by
    intro A
    have hsame_fst : ∀ (d₁ d₂ : H.Dart), d₁.fst = d₂.fst →
        faceOf d₁ ∈ A → faceOf d₂ ∉ A → (cutEdges A).Nonempty := by
      intro d₁ d₂ hfst h1 h2'
      obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₁ d₂ hfst).exists_nat_pow_eq
      have hind : ∀ m : ℕ, faceOf ((M.rot ^ m) d₁) ∉ A → (cutEdges A).Nonempty := by
        intro m
        induction m with
        | zero => intro hm; rw [pow_zero, Equiv.Perm.one_apply] at hm; exact (hm h1).elim
        | succ n ih =>
          intro hsn
          by_cases hn : faceOf ((M.rot ^ n) d₁) ∈ A
          · refine ⟨((M.rot ^ n) d₁).edge, (hcut_mem_iff A _).mpr ?_⟩
            have hsym : faceOf ((M.rot ^ n) d₁).symm ∉ A := by
              rw [← hface_rot, ← Equiv.Perm.mul_apply, ← pow_succ']
              exact hsn
            simp [hn, hsym]
          · exact ih hn
      exact hind k (hk.symm ▸ h2')
    intro d₁ d₂ h1 h2'
    obtain ⟨w⟩ := (h2.connected (by decide)) d₁.fst d₂.fst
    have hwalk : ∀ {u v : V} (p : H.Walk u v) (du dv : H.Dart),
        du.fst = u → dv.fst = v → faceOf du ∈ A → faceOf dv ∉ A → (cutEdges A).Nonempty := by
      intro u v p
      induction p with
      | nil => intro du dv hdu hdv hA1 hA2; exact hsame_fst du dv (hdu.trans hdv.symm) hA1 hA2
      | @cons u x v hux rest ih =>
        intro du dv hdu hdv hA1 hA2
        let e : H.Dart := ⟨(u, x), hux⟩
        by_cases he : faceOf e ∈ A
        · by_cases hes : faceOf e.symm ∈ A
          · exact ih e.symm dv rfl hdv hes hA2
          · exact ⟨e.edge, (hcut_mem_iff A e).mpr (by simp [he, hes])⟩
        · exact hsame_fst du e hdu hA1 he
    exact hwalk w d₁ d₂ rfl rfl h1 h2'
  -- Step 5: `Tstar` is a tree.
  have hFace_ne : Nonempty Face := by
    have hdeg := h2.two_le_degree_of_two r
    obtain ⟨u, hu⟩ := (H.degree_pos_iff_exists_adj r).mp (by omega)
    exact ⟨faceOf ⟨(r, u), hu⟩⟩
  have hTstar_conn : Tstar.Connected := by
    have _ := hFace_ne
    obtain ⟨f₀⟩ := hFace_ne
    refine Connected.mk fun f₁ f₂ ↦ ?_
    have hreach_all : ∀ f : Face, Tstar.Reachable f₀ f := by
      let A : Finset Face := Finset.univ.filter fun f ↦ Tstar.Reachable f₀ f
      by_contra hnot
      push Not at hnot
      obtain ⟨f_out, hf_out⟩ := hnot
      have hf0A : f₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
      have hfoutA : f_out ∉ A := fun h ↦ hf_out (Finset.mem_filter.mp h).2
      obtain ⟨d₁, hd₁⟩ := Quotient.exists_rep f₀
      obtain ⟨d₂, hd₂⟩ := Quotient.exists_rep f_out
      have hcut_ne : (cutEdges A).Nonempty :=
        hcut_nonempty A d₁ d₂ (by dsimp only [faceOf]; rwa [hd₁])
          (by dsimp only [faceOf]; rwa [hd₂])
      have hnot_sub : ¬ cutEdges A ⊆ T.edgeFinset := fun hsub ↦
        Finset.nonempty_iff_ne_empty.mp hcut_ne (empty_of_even_deg_sub_tree hT _ hsub (hcut_even A))
      obtain ⟨e, he_cut, he_notT⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨_, d, hd_edge, hdA, hdsA⟩ := Finset.mem_filter.mp he_cut
      have hnotTadj : ¬ T.Adj d.fst d.snd := fun h ↦ he_notT (by
        rw [← hd_edge, mem_edgeFinset]; exact h)
      have hadj_star : Tstar.Adj (faceOf d) (faceOf d.symm) := ⟨d, hnotTadj, rfl, rfl⟩
      have hreach_sym : Tstar.Reachable f₀ (faceOf d.symm) :=
        ((Finset.mem_filter.mp hdA).2).trans hadj_star.reachable
      exact hdsA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_sym⟩)
    exact (hreach_all f₁).symm.trans (hreach_all f₂)
  have hTstar_tree : Tstar.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hTstar_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    exact hTstar_card_eq
  -- Step 6: Fundamental dual cut equals fundamental cycle for every edge of `Tstar`.
  let sideFaces (f₁ f₂ : Face) : Finset Face :=
    Finset.univ.filter fun f ↦ (Tstar.deleteEdges {s(f₁, f₂)}).Reachable f₂ f
  have hside_compl : ∀ {f₁ f₂ : Face}, Tstar.Adj f₁ f₂ →
      sideFaces f₁ f₂ = Finset.univ \ sideFaces f₂ f₁ := by
    intro f₁ f₂ hadj
    have hbr : Tstar.IsBridge s(f₁, f₂) :=
      (isAcyclic_iff_forall_adj_isBridge.mp hTstar_tree.isAcyclic) hadj
    have hnot_reach : ¬ (Tstar.deleteEdges {s(f₁, f₂)}).Reachable f₁ f₂ :=
      isBridge_iff.mp hbr
    ext f
    simp only [sideFaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Sym2.eq_swap (a := f₂) (b := f₁)]
    constructor
    · intro hf2 hf1
      exact hnot_reach (hf1.trans hf2.symm)
    · intro hnot1
      obtain ⟨p, hp⟩ := hTstar_tree.connected.exists_isPath f₂ f
      have hnot_in : s(f₁, f₂) ∉ p.edges := by
        intro hmem
        have hmem_v : f₁ ∈ p.support := Walk.fst_mem_support_of_mem_edges p hmem
        have hnot_tail : s(f₁, f₂) ∉ (p.dropUntil f₁ hmem_v).edges := by
          intro hmem2
          have hf2_in : f₂ ∈ (p.dropUntil f₁ hmem_v).support :=
            Walk.snd_mem_support_of_mem_edges _ hmem2
          have hf2_tail : f₂ ∈ (p.dropUntil f₁ hmem_v).support.tail := by
            cases hdrop : p.dropUntil f₁ hmem_v with
            | nil =>
              rw [hdrop, Walk.support_nil, List.mem_singleton] at hf2_in
              exact (hadj.ne hf2_in.symm).elim
            | cons _ rest =>
              rw [hdrop, Walk.support_cons, List.mem_cons] at hf2_in
              rcases hf2_in with hEq | hmem_r
              · exact (hadj.ne hEq.symm).elim
              · exact hmem_r
          have hsupp_eq : (p.takeUntil f₁ hmem_v).support ++
              (p.dropUntil f₁ hmem_v).support.tail = p.support := by
            rw [← Walk.support_append, Walk.take_spec]
          have hnd_s := hp.support_nodup
          rw [← hsupp_eq, List.nodup_append] at hnd_s
          exact hnd_s.2.2 f₂ (Walk.start_mem_support _) f₂ hf2_tail rfl
        exact hnot1 ⟨(p.dropUntil f₁ hmem_v).transfer _ fun e he ↦ by
          simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨(p.dropUntil f₁ hmem_v).edges_subset_edgeSet he, fun hEq ↦ hnot_tail (hEq ▸ he)⟩⟩
      exact ⟨p.transfer _ fun e he ↦ by
        simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨p.edges_subset_edgeSet he, fun hEq ↦ hnot_in (hEq ▸ he)⟩⟩
  have hfund_cut : ∀ {f₁ f₂ : Face} (hadj : Tstar.Adj f₁ f₂),
      ∀ (d₀ : H.Dart), ¬ T.Adj d₀.fst d₀.snd → faceOf d₀ = f₁ → faceOf d₀.symm = f₂ →
        ∀ (p₀ : T.Walk d₀.fst d₀.snd), p₀.IsPath →
          cutEdges (sideFaces f₁ f₂) = insert d₀.edge p₀.edges.toFinset := by
    intro f₁ f₂ hadj d₀ hnotT hf1 hf2 p₀ hp₀
    have hbr : Tstar.IsBridge s(f₁, f₂) :=
      (isAcyclic_iff_forall_adj_isBridge.mp hTstar_tree.isAcyclic) hadj
    have hnot_reach : ¬ (Tstar.deleteEdges {s(f₁, f₂)}).Reachable f₁ f₂ :=
      isBridge_iff.mp hbr
    have hf2_in : f₂ ∈ sideFaces f₁ f₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
    have hf1_out : f₁ ∉ sideFaces f₁ f₂ := fun h ↦
      hnot_reach (Finset.mem_filter.mp h).2.symm
    have hd0_in_cut : d₀.edge ∈ cutEdges (sideFaces f₁ f₂) :=
      (hcut_mem_iff _ d₀).mpr (by rw [hf1, hf2]; simp [hf1_out, hf2_in])
    have hcut_sub : cutEdges (sideFaces f₁ f₂) \ {d₀.edge} ⊆ T.edgeFinset := by
      intro e he
      obtain ⟨he_cut, he_ne⟩ := Finset.mem_sdiff.mp he
      rw [Finset.mem_singleton] at he_ne
      by_contra he_notT
      obtain ⟨_, d, hd_edge, hd_in, hds_out⟩ := Finset.mem_filter.mp he_cut
      have hnotT_d : ¬ T.Adj d.fst d.snd := fun h ↦
        he_notT (by rw [← hd_edge, mem_edgeFinset]; exact h)
      have hadj_d : Tstar.Adj (faceOf d) (faceOf d.symm) := ⟨d, hnotT_d, rfl, rfl⟩
      have hEq_star : s(faceOf d, faceOf d.symm) = s(f₁, f₂) := by
        by_contra hne_s
        have hadj' : (Tstar.deleteEdges {s(f₁, f₂)}).Adj (faceOf d) (faceOf d.symm) :=
          ⟨hadj_d, fun h ↦ hne_s h.1⟩
        exact hds_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hd_in).2.trans hadj'.reachable⟩)
      rw [← hf1, ← hf2] at hEq_star
      exact he_ne (hd_edge.symm.trans (hedge_eq_of_faces d d₀ hEq_star))
    have hP_sub : p₀.edges.toFinset ⊆ T.edgeFinset := fun e he ↦ by
      rw [List.mem_toFinset] at he
      exact mem_edgeFinset.mpr (p₀.edges_subset_edgeSet he)
    have hd0_notP : d₀.edge ∉ p₀.edges.toFinset := fun h ↦
      hnotT (mem_edgeFinset.mp (hP_sub h))
    let Δ := symmDiff (cutEdges (sideFaces f₁ f₂)) (insert d₀.edge p₀.edges.toFinset)
    have hΔ_sub : Δ ⊆ T.edgeFinset := by
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact hcut_sub (Finset.mem_sdiff.mpr ⟨h1, fun hEq ↦
          h2' (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hEq)))⟩)
      · rcases Finset.mem_insert.mp h1 with rfl | hP
        · exact (h2' hd0_in_cut).elim
        · exact hP_sub hP
    have hΔ_even : ∀ v : V, Even (Δ.filter (fun e ↦ v ∈ e)).card := by
      intro v
      rw [even_iff_zmod2_eq_zero, card_filter_symmDiff_zmod2,
        (even_iff_zmod2_eq_zero _).mp (hcut_even (sideFaces f₁ f₂) v), zero_add]
      have hins : ((insert d₀.edge p₀.edges.toFinset).filter (fun e ↦ v ∈ e)).card =
          (if v ∈ d₀.edge then 1 else 0) + (p₀.edges.toFinset.filter (fun e ↦ v ∈ e)).card := by
        by_cases hv : v ∈ d₀.edge
        · simp only [Finset.filter_insert, hv, ↓reduceIte,
            Finset.card_insert_of_notMem (fun h ↦ hd0_notP (Finset.mem_filter.mp h).1), add_comm]
        · simp only [Finset.filter_insert, hv, ↓reduceIte, zero_add]
      rw [hins, Nat.cast_add, trail_edges_deg_zmod2 p₀ hp₀.edges_nodup v]
      have hne_d0 : d₀.fst ≠ d₀.snd := H.ne_of_adj d₀.adj
      have hmem1 : d₀.fst ∈ d₀.edge := Sym2.mem_mk_left _ _
      have hmem2 : d₀.snd ∈ d₀.edge := Sym2.mem_mk_right _ _
      have hmem_d0 : v ∈ d₀.edge ↔ v = d₀.fst ∨ v = d₀.snd := Sym2.mem_iff
      have hind : (((if v ∈ d₀.edge then (1 : ℕ) else 0) : ℕ) : ZMod 2) =
          (if v = d₀.fst then (1 : ZMod 2) else 0) + (if v = d₀.snd then (1 : ZMod 2) else 0) := by
        by_cases h1 : v = d₀.fst
        · subst h1; simp [hmem1, hne_d0]
        · by_cases h2' : v = d₀.snd
          · subst h2'; simp [hmem2, Ne.symm hne_d0]
          · have hnot : v ∉ d₀.edge := fun h ↦ by
              rcases hmem_d0.mp h with ha | hb
              · exact h1 ha
              · exact h2' hb
            simp [hnot, h1, h2']
      rw [hind, zmod2_add_self]
    have hΔ_empty : Δ = ∅ := empty_of_even_deg_sub_tree hT Δ hΔ_sub hΔ_even
    exact symmDiff_eq_bot.mp hΔ_empty
  -- Step 7: Vertex sides `sideVerts` and non-crossing property.
  let treePath (u v : V) : T.Walk u v := (hT.existsUnique_path u v).choose
  have htreePath_isPath : ∀ u v : V, (treePath u v).IsPath :=
    fun u v ↦ (hT.existsUnique_path u v).choose_spec.1
  have htreePath_unique : ∀ {u v : V} (p : T.Walk u v), p.IsPath → p = treePath u v :=
    fun p hp ↦ (hT.existsUnique_path _ _).choose_spec.2 p hp
  have htreePath_len : ∀ v : V, (treePath r v).length ≤ radius := by
    intro v
    obtain ⟨p, hp_len⟩ := hrad v
    have hEq := htreePath_unique p.bypass p.bypass_isPath
    rw [← hEq]
    exact p.length_bypass_le_length.trans hp_len
  let sideVerts (f₁ f₂ : Face) (h : Tstar.Adj f₁ f₂) : Finset V :=
    let d₀ := h.choose
    let cyc := (treePath d₀.fst d₀.snd).support.toFinset
    Finset.univ.filter fun v ↦ v ∉ cyc ∧ ∀ d : H.Dart, d.fst = v → faceOf d ∈ sideFaces f₁ f₂
  have hsideVerts_disj : ∀ {f₁ f₂ : Face} (h : Tstar.Adj f₁ f₂),
      Disjoint (sideVerts f₁ f₂ h) (sideVerts f₂ f₁ h.symm) := by
    intro f₁ f₂ h
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hdeg := h2.two_le_degree_of_two v
    obtain ⟨u, hu⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
    let d : H.Dart := ⟨(v, u), hu⟩
    have h1 := (Finset.mem_filter.mp hv1).2.2 d rfl
    have h2' := (Finset.mem_filter.mp hv2).2.2 d rfl
    rw [hside_compl h, Finset.mem_sdiff] at h1
    exact h1.2 h2'
  have hsideVerts_const : ∀ {f₁ f₂ : Face} (h : Tstar.Adj f₁ f₂) (v : V),
      v ∉ (treePath h.choose.fst h.choose.snd).support.toFinset →
      ∀ d₁ d₂ : H.Dart, d₁.fst = v → d₂.fst = v →
        faceOf d₁ ∈ sideFaces f₁ f₂ → faceOf d₂ ∈ sideFaces f₁ f₂ := by
    intro f₁ f₂ h v hv_not d₁ d₂ hd1 hd2 h1
    have hcut_eq := hfund_cut h h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2
      (treePath h.choose.fst h.choose.snd) (htreePath_isPath _ _)
    have hnot_cut : ∀ d : H.Dart, d.fst = v → d.edge ∉ cutEdges (sideFaces f₁ f₂) := by
      intro d hd hmem
      rw [hcut_eq, Finset.mem_insert, List.mem_toFinset] at hmem
      rcases hmem with hEq | hEdge
      · have hv_mem : v ∈ d.edge := by rw [← hd]; exact Sym2.mem_mk_left _ _
        rw [hEq] at hv_mem
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · exact hv_not (List.mem_toFinset.mpr (Walk.start_mem_support _))
        · exact hv_not (List.mem_toFinset.mpr (Walk.end_mem_support _))
      · have hv_mem : v ∈ d.edge := by rw [← hd]; exact Sym2.mem_mk_left _ _
        exact hv_not (List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges hEdge hv_mem))
    obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₁ d₂ (hd1.trans hd2.symm)).exists_nat_pow_eq
    have hind : ∀ m : ℕ, ((M.rot ^ m) d₁).fst = v ∧ faceOf ((M.rot ^ m) d₁) ∈ sideFaces f₁ f₂ := by
      intro m
      induction m with
      | zero => simpa using ⟨hd1, h1⟩
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, hface_rot]
        refine ⟨ih.1, ?_⟩
        have hnc := hnot_cut ((M.rot ^ n) d₁) ih.1
        rw [hcut_mem_iff] at hnc
        by_contra hnot
        exact hnc (by simp [ih.2, hnot])
    exact hk ▸ (hind k).2
  have hsideVerts_step : ∀ {f₁ f₂ : Face} (h : Tstar.Adj f₁ f₂) {u v : V},
      H.Adj u v → u ∈ sideVerts f₁ f₂ h →
      v ∉ (treePath h.choose.fst h.choose.snd).support.toFinset → v ∈ sideVerts f₁ f₂ h := by
    intro f₁ f₂ h u v huv hu hv_not
    have hu_not : u ∉ (treePath h.choose.fst h.choose.snd).support.toFinset :=
      (Finset.mem_filter.mp hu).2.1
    have hcut_eq := hfund_cut h h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2
      (treePath h.choose.fst h.choose.snd) (htreePath_isPath _ _)
    let d : H.Dart := ⟨(u, v), huv⟩
    have hd_in : faceOf d ∈ sideFaces f₁ f₂ := (Finset.mem_filter.mp hu).2.2 d rfl
    have hd_not_cut : d.edge ∉ cutEdges (sideFaces f₁ f₂) := by
      intro hmem
      rw [hcut_eq, Finset.mem_insert, List.mem_toFinset] at hmem
      rcases hmem with hEq | hEdge
      · have hu_mem : u ∈ d.edge := Sym2.mem_mk_left _ _
        rw [hEq] at hu_mem
        rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
        · exact hu_not (List.mem_toFinset.mpr (Walk.start_mem_support _))
        · exact hu_not (List.mem_toFinset.mpr (Walk.end_mem_support _))
      · exact hu_not (List.mem_toFinset.mpr
          (Walk.mem_support_of_mem_edges hEdge (Sym2.mem_mk_left _ _)))
    have hds_in : faceOf d.symm ∈ sideFaces f₁ f₂ := by
      rw [hcut_mem_iff] at hd_not_cut
      by_contra hnot
      exact hd_not_cut (by simp [hd_in, hnot])
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not,
      fun d' hd' ↦ hsideVerts_const h v hv_not d.symm d' rfl hd' hds_in⟩
  -- Step 8: Orient `Tstar` toward heavy sides (`> W / 2`) and find a sink triangle `f*`.
  set W : ℝ := ∑ v : V, w v
  let dir (f₁ f₂ : Face) : Prop :=
    ∃ h : Tstar.Adj f₁ f₂, (1 / 2 : ℝ) * W < ∑ v ∈ sideVerts f₁ f₂ h, w v
  have hdir_asymm : ∀ f₁ f₂ : Face, dir f₁ f₂ → ¬ dir f₂ f₁ := by
    intro f₁ f₂ ⟨h1, hw1⟩ ⟨h2', hw2⟩
    have hdisj := hsideVerts_disj h1
    have hsum_le : ∑ v ∈ sideVerts f₁ f₂ h1, w v + ∑ v ∈ sideVerts f₂ f₁ h2', w v ≤ W := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg hw
    linarith
  have hex_sink : ∃ f_star : Face, ∀ f' : Face, ¬ dir f_star f' := by
    have hwalk : ∀ k : ℕ, (∃ f_star : Face, ∀ f' : Face, ¬ dir f_star f') ∨
        ∃ (f₀ f₁ : Face) (p : Tstar.Walk f₀ f₁), p.IsPath ∧ p.length = k ∧
          (p.Nil ∨ dir p.penultimate f₁) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨f₀⟩ := hFace_ne
        exact Or.inr ⟨f₀, f₀, .nil, Walk.IsPath.nil, rfl, Or.inl Walk.Nil.nil⟩
      | succ n ih =>
        rcases ih with hsink | ⟨f₀, f₁, p, hp, hlen, hlast⟩
        · exact Or.inl hsink
        · by_cases hex : ∃ f₂ : Face, dir f₁ f₂
          · obtain ⟨f₂, hdir12⟩ := hex
            have hadj12 : Tstar.Adj f₁ f₂ := hdir12.1
            have hf2_not : f₂ ∉ p.support := by
              intro hmem
              have hEq := hTstar_tree.isAcyclic.eq_penultimate_of_adj_end hp hadj12 hmem
              rcases hlast with hnil | hprev
              · cases hnil
                rw [Walk.support_nil, List.mem_singleton] at hmem
                exact hadj12.ne hmem.symm
              · rw [hEq] at hdir12
                exact hdir_asymm _ _ hprev hdir12
            refine Or.inr ⟨f₀, f₂, p.concat hadj12, hp.concat hf2_not hadj12, ?_, Or.inr ?_⟩
            · rw [Walk.length_concat, hlen]
            · rw [Walk.penultimate_concat]; exact hdir12
          · push Not at hex
            exact Or.inl ⟨f₁, hex⟩
    rcases hwalk (Fintype.card Face) with hsink | ⟨f₀, f₁, p, hp, hlen, _⟩
    · exact hsink
    · exfalso
      have hcard := hp.support_nodup.length_le_card
      rw [Walk.length_support, hlen] at hcard
      omega
  obtain ⟨f_star, hf_star_sink⟩ := hex_sink
  -- Step 9: Build `R` as the union of the 3 root-to-vertex `T`-paths of the sink triangle `f_star`.
  obtain ⟨d_star, hd_star⟩ := Quotient.exists_rep f_star
  let v₀ := d_star.fst
  let v₁ := (M.facePerm d_star).fst
  let v₂ := ((M.facePerm ^ 2) d_star).fst
  let R : Finset V :=
    (treePath r v₀).support.toFinset ∪ (treePath r v₁).support.toFinset ∪
      (treePath r v₂).support.toFinset
  have hr_mem : r ∈ R := by
    simp only [R, Finset.mem_union, List.mem_toFinset]
    exact Or.inl (Or.inl (Walk.start_mem_support _))
  have hpath_erase_le : ∀ v : V, ((treePath r v).support.toFinset.erase r).card ≤ radius := by
    intro v
    have h1 : (treePath r v).support.toFinset.card ≤ (treePath r v).length + 1 := by
      calc (treePath r v).support.toFinset.card ≤ (treePath r v).support.length :=
            List.toFinset_card_le _
        _ = (treePath r v).length + 1 := Walk.length_support _
    have hr_in : r ∈ (treePath r v).support.toFinset :=
      List.mem_toFinset.mpr (Walk.start_mem_support _)
    have h2' := Finset.card_erase_add_one hr_in
    have h3 := htreePath_len v
    omega
  have hR_erase_le : (R.erase r).card ≤ 3 * radius := by
    have hsub : R.erase r ⊆
        ((treePath r v₀).support.toFinset.erase r) ∪
        ((treePath r v₁).support.toFinset.erase r) ∪
        ((treePath r v₂).support.toFinset.erase r) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      simp only [R, Finset.mem_union, Finset.mem_erase] at hx ⊢
      tauto
    calc (R.erase r).card
        ≤ (((treePath r v₀).support.toFinset.erase r) ∪
            ((treePath r v₁).support.toFinset.erase r) ∪
            ((treePath r v₂).support.toFinset.erase r)).card := Finset.card_le_card hsub
      _ ≤ ((treePath r v₀).support.toFinset.erase r).card +
          ((treePath r v₁).support.toFinset.erase r).card +
          ((treePath r v₂).support.toFinset.erase r).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ radius + radius + radius :=
          Nat.add_le_add (Nat.add_le_add (hpath_erase_le v₀) (hpath_erase_le v₁))
            (hpath_erase_le v₂)
      _ = 3 * radius := by omega
  -- Step 10: Every component of `H.induce Rᶜ` lies inside `sideVerts f_star f'` for some `f'`.
  have hv_star : ∀ d : H.Dart, faceOf d = f_star → d.fst ∈ R ∧ d.snd ∈ R := by
    intro d hd
    have hmem3 := hface_mem3 d_star d (hd_star.trans hd.symm)
    have h0R : v₀ ∈ R := Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (Walk.end_mem_support _)))
    have h1R : v₁ ∈ R := Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (Walk.end_mem_support _)))
    have h2R : v₂ ∈ R := Finset.mem_union_right _
      (List.mem_toFinset.mpr (Walk.end_mem_support _))
    have hsnd0 : d_star.snd = v₁ := (M.facePerm_fst d_star).symm
    have hsnd1 : (M.facePerm d_star).snd = v₂ := by
      have := M.facePerm_fst (M.facePerm d_star)
      simpa [v₂, pow_two] using this.symm
    have hsnd2 : ((M.facePerm ^ 2) d_star).snd = v₀ := by
      have h := M.facePerm_fst ((M.facePerm ^ 2) d_star)
      have h3 : M.facePerm ((M.facePerm ^ 2) d_star) = d_star := by
        simpa [pow_succ'] using htri d_star
      rw [h3] at h; exact h.symm
    rcases hmem3 with rfl | rfl | rfl
    · exact ⟨h0R, hsnd0 ▸ h1R⟩
    · exact ⟨h1R, hsnd1 ▸ h2R⟩
    · exact ⟨h2R, hsnd2 ▸ h0R⟩
  have hcyc_sub_R : ∀ (x y : V), x ∈ ({v₀, v₁, v₂} : Finset V) → y ∈ ({v₀, v₁, v₂} : Finset V) →
      (treePath x y).support.toFinset ⊆ R := by
    intro x y hx hy
    let w_xy : T.Walk x y := (treePath r x).reverse.append (treePath r y)
    have hEq := htreePath_unique w_xy.toPath.1 w_xy.toPath.2
    intro z hz
    rw [List.mem_toFinset, ← hEq] at hz
    have hz_w := Walk.support_toPath_subset_support w_xy hz
    rw [Walk.support_append, List.mem_append] at hz_w
    have hsub_one : ∀ u ∈ ({v₀, v₁, v₂} : Finset V), (treePath r u).support.toFinset ⊆ R := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.subset_union_left.trans Finset.subset_union_left
      · exact Finset.subset_union_right.trans Finset.subset_union_left
      · exact Finset.subset_union_right
    rcases hz_w with h1 | h2'
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      exact hsub_one x hx (List.mem_toFinset.mpr h1)
    · exact hsub_one y hy (List.mem_toFinset.mpr (List.mem_of_mem_tail h2'))
  refine ⟨R, hr_mem, hR_erase_le, fun C compV hcompV ↦ ?_⟩
  by_cases hemp : compV = ∅
  · rw [hemp, Finset.sum_empty]
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ ↦ hw v
    linarith
  · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hu₀_notR, hu₀_mk⟩ := (hcompV u₀).mp hu₀
    have hdeg0 := h2.two_le_degree_of_two u₀
    obtain ⟨w₀, hw₀⟩ := (H.degree_pos_iff_exists_adj u₀).mp (by omega)
    let e₀ : H.Dart := ⟨(u₀, w₀), hw₀⟩
    have hf_ne : faceOf e₀ ≠ f_star := fun hEq ↦ hu₀_notR (hv_star e₀ hEq).1
    obtain ⟨q, hq⟩ := hTstar_tree.connected.exists_isPath f_star (faceOf e₀)
    have hq_not_nil : ¬ q.Nil := fun hnil ↦ by cases hnil; exact hf_ne rfl
    let f' : Face := q.snd
    have hadj_star : Tstar.Adj f_star f' := q.adj_snd hq_not_nil
    have hfe0_in : faceOf e₀ ∈ sideFaces f_star f' := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcons := Walk.cons_tail_eq q hq_not_nil
      have hnd := hq.edges_nodup
      rw [← hcons, Walk.edges_cons, List.nodup_cons] at hnd
      refine ⟨q.tail.transfer _ fun e he ↦ ?_⟩
      simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨q.tail.edges_subset_edgeSet he, fun hEq ↦ hnd.1 (hEq ▸ he)⟩
    have hcyc_sub : (treePath hadj_star.choose.fst hadj_star.choose.snd).support.toFinset ⊆ R := by
      have hd_star_mem := hface_mem3 d_star hadj_star.choose
        (hd_star.trans hadj_star.choose_spec.2.1.symm)
      have hsnd0 : d_star.snd = v₁ := (M.facePerm_fst d_star).symm
      have hsnd1 : (M.facePerm d_star).snd = v₂ := by
        simpa [v₂, pow_two] using (M.facePerm_fst (M.facePerm d_star)).symm
      have hsnd2 : ((M.facePerm ^ 2) d_star).snd = v₀ := by
        have h := M.facePerm_fst ((M.facePerm ^ 2) d_star)
        have h3 : M.facePerm ((M.facePerm ^ 2) d_star) = d_star := by
          simpa [pow_succ'] using htri d_star
        rw [h3] at h; exact h.symm
      have hfst_in : hadj_star.choose.fst ∈ ({v₀, v₁, v₂} : Finset V) := by
        rcases hd_star_mem with h | h | h <;> rw [h] <;> simp [v₀, v₁, v₂]
      have hsnd_in : hadj_star.choose.snd ∈ ({v₀, v₁, v₂} : Finset V) := by
        rcases hd_star_mem with h | h | h
        · rw [h, hsnd0]; simp
        · rw [h, hsnd1]; simp
        · rw [h, hsnd2]; simp
      exact hcyc_sub_R _ _ hfst_in hsnd_in
    have hu₀_in_side : u₀ ∈ sideVerts f_star f' hadj_star := by
      have hu₀_notC : u₀ ∉ (treePath hadj_star.choose.fst hadj_star.choose.snd).support.toFinset :=
        fun h ↦ hu₀_notR (hcyc_sub h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_notC,
        fun d hd ↦ hsideVerts_const hadj_star u₀ hu₀_notC e₀ d rfl hd hfe0_in⟩
    have hcomp_sub : compV ⊆ sideVerts f_star f' hadj_star := by
      intro v hv
      obtain ⟨hv_notR, hv_mk⟩ := (hcompV v).mp hv
      have hreach : (H.induce ((R : Set V)ᶜ)).Reachable ⟨u₀, hu₀_notR⟩ ⟨v, hv_notR⟩ :=
        ConnectedComponent.eq.mp (hu₀_mk.trans hv_mk.symm)
      obtain ⟨pw⟩ := hreach
      have hind : ∀ {a b : ((R : Set V)ᶜ : Set V)}
          (p : (H.induce ((R : Set V)ᶜ)).Walk a b),
          a.1 ∈ sideVerts f_star f' hadj_star → b.1 ∈ sideVerts f_star f' hadj_star := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a c b hac rest ih =>
          intro ha
          apply ih
          exact hsideVerts_step hadj_star hac ha (fun h ↦ c.2 (hcyc_sub h))
      exact hind pw hu₀_in_side
    have hsink_le : ∑ v ∈ sideVerts f_star f' hadj_star, w v ≤ (1 / 2 : ℝ) * W := by
      by_contra hgt
      exact hf_star_sink f' ⟨hadj_star, not_le.mp hgt⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub (fun v _ _ ↦ hw v)).trans hsink_le

end CotreeDualSeparator

end Papers.arxiv_2103_05931
