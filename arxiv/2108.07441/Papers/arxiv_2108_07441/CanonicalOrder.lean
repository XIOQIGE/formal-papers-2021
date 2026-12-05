module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Canonical Upper-Chain Ordering of Finite Planar Graphs

This module constructs a de Fraysseix–Pach–Pollack style canonical ordering
(`HasCanonicalUpperChain`) for every finite planar graph on at least `3` vertices, used in the
proof of **Observation 1** (`PlanarVVRes.lean`, `main.tex:153-161`) of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`).

## Main definitions and results

* `Papers.arxiv_2108_07441.HasCanonicalUpperChain`: inductive canonical vertex-addition sequence
  maintaining the ordered upper-boundary chain `B : List V` so that each added vertex `v_top`
  connects only to a contiguous slice `B'[l..r]` (`l < r`) of the preceding chain and replaces its
  interior `B'[l+1..r-1]`.
* `Papers.arxiv_2108_07441.exists_canonicalUpperChain_supergraph`: every finite topologically
  planar graph on `≥ 3` vertices embeds as a spanning subgraph of a graph admitting a canonical
  upper-chain ordering.
-/

open Equiv Equiv.Perm SimpleGraph

namespace Papers.arxiv_2108_07441

public section

universe u

/-! ### 1. Inductive Canonical Upper-Chain Construction -/

/-- A finite simple graph `H` on `V` admits a **canonical upper-chain construction** ending at
ordered boundary path `B : List V` (`2 ≤ B.length`, `B.Nodup`) if either `|V| = 2` with
`B = [u, v]`, or some vertex `v_top : V` can be added above a contiguous slice `B'[l..r]` (`l < r`)
of a canonical upper-chain construction of `H.induce ({v_top}ᶜ)`, replacing the interior slice
`B'[l+1..r-1]` with `[v_top]`. -/
inductive HasCanonicalUpperChain : ∀ {V : Type u}, SimpleGraph V → List V → Prop where
  | base {V : Type u} {H : SimpleGraph V} {u v : V} (huv : u ≠ v)
      (hcov : ∀ x : V, x = u ∨ x = v) :
      HasCanonicalUpperChain H [u, v]
  | step {V : Type u} {H : SimpleGraph V} {B : List V} (v_top : V)
      {B' : List ({v_top}ᶜ : Set V)} (l r : ℕ)
      (hlr : l < r) (hr : r < B'.length)
      (hB'_nd : B'.Nodup)
      (hstep : HasCanonicalUpperChain (H.induce ({v_top}ᶜ : Set V)) B')
      (hnbr : ∀ w : V, H.Adj v_top w →
        ∃ j : ℕ, l ≤ j ∧ j ≤ r ∧ ∃ hj : j < B'.length, (B'[j]'hj).1 = w)
      (hB_eq : B = (B'.map Subtype.val).take (l + 1) ++ [v_top] ++ (B'.map Subtype.val).drop r) :
      HasCanonicalUpperChain H B

/-! ### 2. Chordless Outer Vertex in a `2`-Connected Near-Triangulation -/

private lemma natCard_subtype_lt_of_notMem {V : Type u} [Finite V] (S : Set V) {x : V}
    (hx : x ∉ S) : Nat.card S < Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ S)) (by simp)]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ by
      have hmem : x ∈ Finset.univ.filter (· ∈ S) := by rw [h]; exact Finset.mem_univ x
      exact hx (Finset.mem_filter.mp hmem).2⟩)

/-- Every `2`-connected near-triangulation `(G, M, d_out)` has an outer-face dart `d_v` whose tail
`d_v.fst` avoids `{d_out.fst, d_out.snd}` and has no outer-face chord incident to it. -/
private theorem exists_chordless_outer_dart {V : Type u} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    ∃ d_v : G.Dart, M.SameFace d_out d_v ∧ d_v.fst ≠ d_out.fst ∧ d_v.fst ≠ d_out.snd ∧
      ∀ b : G.Dart, M.SameFace d_out b → ∀ e : G.Dart, e.fst = d_v.fst → e.snd = b.fst →
        M.SameFace d_out e ∨ M.SameFace d_out e.symm := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W = n → H.IsVertexConnected 2 →
      ∀ (MH : PlanarMap H) (d_outH : H.Dart),
      (∀ d : H.Dart, ¬ MH.SameFace d d_outH → (MH.facePerm ^ 3) d = d) →
      ∃ d_v : H.Dart, MH.SameFace d_outH d_v ∧ d_v.fst ≠ d_outH.fst ∧ d_v.fst ≠ d_outH.snd ∧
        ∀ b : H.Dart, MH.SameFace d_outH b → ∀ e : H.Dart, e.fst = d_v.fst → e.snd = b.fst →
          MH.SameFace d_outH e ∨ MH.SameFace d_outH e.symm from
    h (Nat.card V) rfl h2 M d_out htri
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hn h2H MH d_outH htriH
    by_cases hchord : ∃ a b : H.Dart, MH.SameFace d_outH a ∧ MH.SameFace d_outH b ∧
        ∃ e : H.Dart, e.fst = a.fst ∧ e.snd = b.fst ∧
          ¬ MH.SameFace d_outH e ∧ ¬ MH.SameFace d_outH e.symm
    · obtain ⟨a, b, ha_sf, hb_sf, e, he_fst, he_snd, hnot_e, hnot_es⟩ := hchord
      have hface_ab : MH.SameFace a b := ha_sf.symm.trans hb_sf
      have hnot_ea : ¬ MH.SameFace a e := fun hs ↦ hnot_e (ha_sf.trans hs)
      have hnot_esa : ¬ MH.SameFace a e.symm := fun hs ↦ hnot_es (ha_sf.trans hs)
      obtain ⟨cs⟩ := MH.splitAlongChord h2H hface_ab he_fst.symm he_snd.symm hnot_ea hnot_esa
      let e₁ : (H.induce cs.V₁).Dart :=
        ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
      let e₂ : (H.induce cs.V₂).Dart :=
        ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
      rcases cs.outer_mem_or d_outH ha_sf with ⟨d1, hd1_eq, _⟩ | ⟨d2, hd2_eq, _⟩
      · -- `d_outH` lies in `cs.V₁`: recurse on `cs.M₂` with outer dart `e₂`.
        have hdout_V1 : d_outH.fst ∈ cs.V₁ ∧ d_outH.snd ∈ cs.V₁ := by
          have hf : d1.fst.1 = d_outH.fst := congrArg (fun d : H.Dart ↦ d.fst) hd1_eq
          have hs : d1.snd.1 = d_outH.snd := congrArg (fun d : H.Dart ↦ d.snd) hd1_eq
          exact ⟨hf ▸ d1.fst.2, hs ▸ d1.snd.2⟩
        have hlt2 : Nat.card cs.V₂ < n :=
          hn ▸ natCard_subtype_lt_of_notMem cs.V₂ cs.bu_snd_mem.2
        have htri2 : ∀ d : (H.induce cs.V₂).Dart,
            ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d := by
          intro d hnd
          obtain ⟨hnot_a, hpow⟩ := cs.inner₂_pow_eq d hnd
          have hnot_out : ¬ MH.SameFace (dartIncl H cs.V₂ d) d_outH := fun hs ↦
            hnot_a (hs.trans ha_sf)
          apply dartIncl_injective H cs.V₂
          rw [hpow 3, htriH _ hnot_out]
        obtain ⟨d_v₂, hv2_sf, hv2_ne_fst, hv2_ne_snd, hv2_nc⟩ :=
          ih (Nat.card cs.V₂) hlt2 rfl cs.conn₂ cs.M₂ e₂ htri2
        set v : W := d_v₂.fst.1
        have hv_V2 : v ∈ cs.V₂ := d_v₂.fst.2
        have hv_ne_e1 : v ≠ e.fst := fun h ↦ hv2_ne_fst (Subtype.ext h)
        have hv_ne_e2 : v ≠ e.snd := fun h ↦ hv2_ne_snd (Subtype.ext h)
        have hv_not_V1 : v ∉ cs.V₁ := fun h1 ↦ by
          have hinter : v ∈ cs.V₁ ∩ cs.V₂ := ⟨h1, hv_V2⟩
          rw [cs.inter_eq] at hinter
          rcases hinter with h | h
          · exact hv_ne_e1 h
          · exact hv_ne_e2 h
        have hv_ne_out1 : v ≠ d_outH.fst := fun h ↦ hv_not_V1 (h ▸ hdout_V1.1)
        have hv_ne_out2 : v ≠ d_outH.snd := fun h ↦ hv_not_V1 (h ▸ hdout_V1.2)
        have hv_outer_a : onOuter MH a v :=
          (chordSplit_onOuter_iff₂ hface_ab he_fst.symm he_snd.symm cs d_v₂.fst).mp
            ⟨d_v₂, hv2_sf, rfl⟩
        obtain ⟨d_v, hdv_sf_a, hdv_fst⟩ := hv_outer_a
        have hdv_sf : MH.SameFace d_outH d_v := ha_sf.trans hdv_sf_a
        refine ⟨d_v, hdv_sf, hdv_fst.symm ▸ hv_ne_out1, hdv_fst.symm ▸ hv_ne_out2,
          fun b' hb'_sf e' he'_fst he'_snd ↦ ?_⟩
        have hb'_V2 : b'.fst ∈ cs.V₂ := by
          have hadj : H.Adj v b'.fst := by rw [← hdv_fst, ← he'_fst, ← he'_snd]; exact e'.adj
          rcases cs.adj_subset hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hv_not_V1 h1).elim
          · exact h2
        have hb'_outer2 : onOuter cs.M₂ e₂ ⟨b'.fst, hb'_V2⟩ :=
          (chordSplit_onOuter_iff₂ hface_ab he_fst.symm he_snd.symm cs ⟨b'.fst, hb'_V2⟩).mpr
            ⟨b', ha_sf.symm.trans hb'_sf, rfl⟩
        obtain ⟨b₂, hb2_sf, hb2_fst⟩ := hb'_outer2
        let e₂' : (H.induce cs.V₂).Dart :=
          ⟨(d_v₂.fst, ⟨b'.fst, hb'_V2⟩), by
            change H.Adj v b'.fst; rw [← hdv_fst, ← he'_fst, ← he'_snd]; exact e'.adj⟩
        have he2'_incl : dartIncl H cs.V₂ e₂' = e' := by
          apply Dart.ext; apply Prod.ext
          · exact (he'_fst.trans hdv_fst).symm
          · exact he'_snd.symm
        rcases hv2_nc b₂ hb2_sf e₂' rfl hb2_fst.symm with hs1 | hs2
        · left
          rcases cs.outer_mem_or d_v hdv_sf_a.symm with
            ⟨d1', hd1'_eq, _⟩ | ⟨dv2', hdv2'_eq, hdv2'_sf⟩
          · exfalso
            have : v ∈ cs.V₁ := by
              have hf : d1'.fst.1 = v := (congrArg (fun d : H.Dart ↦ d.fst) hd1'_eq).trans hdv_fst
              exact hf ▸ d1'.fst.2
            exact hv_not_V1 this
          · have hfst_eq : dv2'.fst = e₂'.fst := Subtype.ext
              ((congrArg (fun d : H.Dart ↦ d.fst) hdv2'_eq).trans hdv_fst)
            have heq_d : dv2' = e₂' :=
              cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hdv2'_sf.trans hs1) hfst_eq
            have he'_eq : e' = d_v := by rw [← he2'_incl, ← heq_d, hdv2'_eq]
            rwa [he'_eq]
        · right
          let d_prev := MH.facePerm⁻¹ d_v
          have hdprev_sf_a : MH.SameFace d_prev a :=
            (MH.sameFace_symm ⟨1, by simp [d_prev]⟩).symm.trans hdv_sf_a.symm
          have hdprev_snd : d_prev.snd = v := by
            rw [← MH.facePerm_fst d_prev]; simp [d_prev, hdv_fst]
          rcases cs.outer_mem_or d_prev hdprev_sf_a with ⟨d1', hd1'_eq, _⟩ | ⟨dp2, hdp2_eq, hdp2_sf⟩
          · exfalso
            have : v ∈ cs.V₁ := by
              have hs : d1'.snd.1 = v :=
                (congrArg (fun d : H.Dart ↦ d.snd) hd1'_eq).trans hdprev_snd
              exact hs ▸ d1'.snd.2
            exact hv_not_V1 this
          · have hfp_sf : cs.M₂.SameFace (cs.M₂.facePerm dp2) (cs.M₂.facePerm e₂'.symm) := by
              have hstep1 : cs.M₂.SameFace (cs.M₂.facePerm dp2) dp2 :=
                ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact Equiv.symm_apply_apply _ _⟩
              exact hstep1.trans ((hdp2_sf.trans hs2).trans ⟨1, by simp⟩)
            have hfp_fst : (cs.M₂.facePerm dp2).fst = (cs.M₂.facePerm e₂'.symm).fst := by
              rw [cs.M₂.facePerm_fst, cs.M₂.facePerm_fst]
              exact Subtype.ext ((congrArg (fun d : H.Dart ↦ d.snd) hdp2_eq).trans hdprev_snd)
            have hdp_eq : dp2 = e₂'.symm :=
              cs.M₂.facePerm.injective (cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hfp_sf hfp_fst)
            have he'_symm_eq : e'.symm = d_prev := by
              have h1 := congrArg (dartIncl H cs.V₂) hdp_eq.symm
              rw [hdp2_eq] at h1
              have h2 : dartIncl H cs.V₂ e₂'.symm = e'.symm := by
                apply Dart.ext; apply Prod.ext
                · exact he'_snd.symm
                · exact (he'_fst.trans hdv_fst).symm
              exact h2.symm.trans h1
            rw [he'_symm_eq]; exact ha_sf.trans hdprev_sf_a.symm
      · -- `d_outH` lies in `cs.V₂`: symmetrically recurse on `cs.M₁` with outer dart `e₁`.
        have hdout_V2 : d_outH.fst ∈ cs.V₂ ∧ d_outH.snd ∈ cs.V₂ := by
          have hf : d2.fst.1 = d_outH.fst := congrArg (fun d : H.Dart ↦ d.fst) hd2_eq
          have hs : d2.snd.1 = d_outH.snd := congrArg (fun d : H.Dart ↦ d.snd) hd2_eq
          exact ⟨hf ▸ d2.fst.2, hs ▸ d2.snd.2⟩
        have hlt1 : Nat.card cs.V₁ < n :=
          hn ▸ natCard_subtype_lt_of_notMem cs.V₁ cs.bw_snd_mem.2
        have htri1 : ∀ d : (H.induce cs.V₁).Dart,
            ¬ cs.M₁.SameFace d e₁ → (cs.M₁.facePerm ^ 3) d = d := by
          intro d hnd
          obtain ⟨hnot_a, hpow⟩ := cs.inner₁_pow_eq d hnd
          have hnot_out : ¬ MH.SameFace (dartIncl H cs.V₁ d) d_outH := fun hs ↦
            hnot_a (hs.trans ha_sf)
          apply dartIncl_injective H cs.V₁
          rw [hpow 3, htriH _ hnot_out]
        obtain ⟨d_v₁, hv1_sf, hv1_ne_fst, hv1_ne_snd, hv1_nc⟩ :=
          ih (Nat.card cs.V₁) hlt1 rfl cs.conn₁ cs.M₁ e₁ htri1
        set v : W := d_v₁.fst.1
        have hv_V1 : v ∈ cs.V₁ := d_v₁.fst.2
        have hv_ne_e2 : v ≠ e.snd := fun h ↦ hv1_ne_fst (Subtype.ext h)
        have hv_ne_e1 : v ≠ e.fst := fun h ↦ hv1_ne_snd (Subtype.ext h)
        have hv_not_V2 : v ∉ cs.V₂ := fun h2 ↦ by
          have hinter : v ∈ cs.V₁ ∩ cs.V₂ := ⟨hv_V1, h2⟩
          rw [cs.inter_eq] at hinter
          rcases hinter with h | h
          · exact hv_ne_e1 h
          · exact hv_ne_e2 h
        have hv_ne_out1 : v ≠ d_outH.fst := fun h ↦ hv_not_V2 (h ▸ hdout_V2.1)
        have hv_ne_out2 : v ≠ d_outH.snd := fun h ↦ hv_not_V2 (h ▸ hdout_V2.2)
        have hv_outer_a : onOuter MH a v :=
          (chordSplit_onOuter_iff₁ hface_ab he_fst.symm he_snd.symm cs d_v₁.fst).mp
            ⟨d_v₁, hv1_sf, rfl⟩
        obtain ⟨d_v, hdv_sf_a, hdv_fst⟩ := hv_outer_a
        have hdv_sf : MH.SameFace d_outH d_v := ha_sf.trans hdv_sf_a
        refine ⟨d_v, hdv_sf, hdv_fst.symm ▸ hv_ne_out1, hdv_fst.symm ▸ hv_ne_out2,
          fun b' hb'_sf e' he'_fst he'_snd ↦ ?_⟩
        have hb'_V1 : b'.fst ∈ cs.V₁ := by
          have hadj : H.Adj v b'.fst := by rw [← hdv_fst, ← he'_fst, ← he'_snd]; exact e'.adj
          rcases cs.adj_subset hadj with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact h1
          · exact (hv_not_V2 h2).elim
        have hb'_outer1 : onOuter cs.M₁ e₁ ⟨b'.fst, hb'_V1⟩ :=
          (chordSplit_onOuter_iff₁ hface_ab he_fst.symm he_snd.symm cs ⟨b'.fst, hb'_V1⟩).mpr
            ⟨b', ha_sf.symm.trans hb'_sf, rfl⟩
        obtain ⟨b₁, hb1_sf, hb1_fst⟩ := hb'_outer1
        let e₁' : (H.induce cs.V₁).Dart :=
          ⟨(d_v₁.fst, ⟨b'.fst, hb'_V1⟩), by
            change H.Adj v b'.fst; rw [← hdv_fst, ← he'_fst, ← he'_snd]; exact e'.adj⟩
        have he1'_incl : dartIncl H cs.V₁ e₁' = e' := by
          apply Dart.ext; apply Prod.ext
          · exact (he'_fst.trans hdv_fst).symm
          · exact he'_snd.symm
        rcases hv1_nc b₁ hb1_sf e₁' rfl hb1_fst.symm with hs1 | hs2
        · left
          rcases cs.outer_mem_or d_v hdv_sf_a.symm with
            ⟨dv1', hdv1'_eq, hdv1'_sf⟩ | ⟨d2', hd2'_eq, _⟩
          · have hfst_eq : dv1'.fst = e₁'.fst := Subtype.ext
              ((congrArg (fun d : H.Dart ↦ d.fst) hdv1'_eq).trans hdv_fst)
            have heq_d : dv1' = e₁' :=
              cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hdv1'_sf.trans hs1) hfst_eq
            have he'_eq : e' = d_v := by rw [← he1'_incl, ← heq_d, hdv1'_eq]
            rwa [he'_eq]
          · exfalso
            have : v ∈ cs.V₂ := by
              have hf : d2'.fst.1 = v := (congrArg (fun d : H.Dart ↦ d.fst) hd2'_eq).trans hdv_fst
              exact hf ▸ d2'.fst.2
            exact hv_not_V2 this
        · right
          let d_prev := MH.facePerm⁻¹ d_v
          have hdprev_sf_a : MH.SameFace d_prev a :=
            (MH.sameFace_symm ⟨1, by simp [d_prev]⟩).symm.trans hdv_sf_a.symm
          have hdprev_snd : d_prev.snd = v := by
            rw [← MH.facePerm_fst d_prev]; simp [d_prev, hdv_fst]
          rcases cs.outer_mem_or d_prev hdprev_sf_a with ⟨dp1, hdp1_eq, hdp1_sf⟩ | ⟨d2', hd2'_eq, _⟩
          · have hfp_sf : cs.M₁.SameFace (cs.M₁.facePerm dp1) (cs.M₁.facePerm e₁'.symm) := by
              have hstep1 : cs.M₁.SameFace (cs.M₁.facePerm dp1) dp1 :=
                ⟨(-1 : ℤ), by rw [zpow_neg_one]; exact Equiv.symm_apply_apply _ _⟩
              exact hstep1.trans ((hdp1_sf.trans hs2).trans ⟨1, by simp⟩)
            have hfp_fst : (cs.M₁.facePerm dp1).fst = (cs.M₁.facePerm e₁'.symm).fst := by
              rw [cs.M₁.facePerm_fst, cs.M₁.facePerm_fst]
              exact Subtype.ext ((congrArg (fun d : H.Dart ↦ d.snd) hdp1_eq).trans hdprev_snd)
            have hdp_eq : dp1 = e₁'.symm :=
              cs.M₁.facePerm.injective (cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hfp_sf hfp_fst)
            have he'_symm_eq : e'.symm = d_prev := by
              have h1 := congrArg (dartIncl H cs.V₁) hdp_eq.symm
              rw [hdp1_eq] at h1
              have h2 : dartIncl H cs.V₁ e₁'.symm = e'.symm := by
                apply Dart.ext; apply Prod.ext
                · exact he'_snd.symm
                · exact (he'_fst.trans hdv_fst).symm
              exact h2.symm.trans h1
            rw [he'_symm_eq]; exact ha_sf.trans hdprev_sf_a.symm
          · exfalso
            have : v ∈ cs.V₂ := by
              have hs : d2'.snd.1 = v :=
                (congrArg (fun d : H.Dart ↦ d.snd) hd2'_eq).trans hdprev_snd
              exact hs ▸ d2'.snd.2
            exact hv_not_V2 this
    · -- No outer-face chord at all: pick `d_v := MH.facePerm⁻¹ d_outH`.
      push Not at hchord
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := MH.exists_faceCycle_enum h2H d_outH
      let d_v := (MH.facePerm ^ (m - 1)) d_outH
      have hdv_sf : MH.SameFace d_outH d_v := ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
      have hne_fst : d_v.fst ≠ d_outH.fst := fun h ↦ by
        have hEq := congrArg Fin.val (@hc_inj ⟨m - 1, by omega⟩ ⟨0, by omega⟩
          (by simpa [d_v] using h))
        dsimp at hEq; omega
      have hne_snd : d_v.fst ≠ d_outH.snd := fun h ↦ by
        have hEq := congrArg Fin.val (@hc_inj ⟨m - 1, by omega⟩ ⟨1, by omega⟩
          (by dsimp only; rw [pow_one, MH.facePerm_fst]; exact h))
        dsimp at hEq; omega
      refine ⟨d_v, hdv_sf, hne_fst, hne_snd, fun b hb e he1 he2 ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      exact hnot.2 (hchord d_v b hdv_sf hb e he1 he2 hnot.1)

/-! ### 3. Peeling a Chordless Outer Vertex Preserves `2`-Connectivity and Updates the Outer Path -/

/-- Deleting a chordless outer vertex `v₂ := (M.facePerm⁻¹ d_ref).fst` from a `2`-connected
near-triangulation with `≥ 4` vertices leaves a `2`-connected graph (strengthening
`deleteVertex_outer_isVertexConnected_two` to require chordlessness only at `v₂`). -/
private theorem deleteVertex_chordless_outer_isVertexConnected_two {V : Type u} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Nat.card V)
    (M : PlanarMap G) (d_ref : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_ref → (M.facePerm ^ 3) d = d)
    (hnochord_v : ∀ b : G.Dart, M.SameFace d_ref b →
      ∀ e : G.Dart, e.fst = (M.facePerm⁻¹ d_ref).fst → e.snd = b.fst →
        M.SameFace d_ref e ∨ M.SameFace d_ref e.symm) :
    (G.induce ({(M.facePerm⁻¹ d_ref).fst}ᶜ : Set V)).IsVertexConnected 2 := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨m, hm3, hper, _, hc_inj, hc_adj, _⟩ := M.exists_faceCycle_enum h2 d_ref
  let c : Fin m → V := fun i ↦ ((M.facePerm ^ i.1) d_ref).fst
  let d_prev := (M.facePerm ^ (m - 1)) d_ref
  have hd_prev_eq : d_prev = M.facePerm⁻¹ d_ref := by
    apply M.facePerm.injective
    rw [show M.facePerm (M.facePerm⁻¹ d_ref) = d_ref by simp]
    dsimp only [d_prev]
    rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
    exact hper
  rw [← hd_prev_eq]
  let v₂ := d_prev.fst
  let d_prev2 := (M.facePerm ^ (m - 2)) d_ref
  have hfp_prev2 : M.facePerm d_prev2 = d_prev := by
    dsimp only [d_prev2, d_prev]
    rw [← Perm.mul_apply, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hfp_prev : M.facePerm d_prev = d_ref := by
    rw [hd_prev_eq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  let v₁ := d_ref.fst
  let v₃ := d_prev2.fst
  have hv₁_eq : d_prev.snd = v₁ := by rw [← M.facePerm_fst d_prev, hfp_prev]
  have hv₂_eq_snd : d_prev2.snd = v₂ := by rw [← M.facePerm_fst d_prev2, hfp_prev2]
  have hrot_dprev2 : M.rot d_prev2.symm = d_prev := by
    have hf : M.facePerm d_prev2 = M.rot d_prev2.symm := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply]; rfl
    rw [← hf, hfp_prev2]
  have hv₁_ne_v₃ : v₁ ≠ v₃ := fun heq ↦ by
    have hEq := congrArg Fin.val (@hc_inj ⟨0, by omega⟩ ⟨m - 2, by omega⟩
      (by simpa [v₁, v₃, d_prev2] using heq))
    dsimp at hEq; omega
  let deg := Function.minimalPeriod M.rot d_prev
  have hper_pt : d_prev ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts d_prev
  have hdeg_pos : 0 < deg := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hrot_per : (M.rot ^ deg) d_prev = d_prev := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hrot_inj : ∀ i j : ℕ, i < deg → j < deg →
      (M.rot ^ i) d_prev = (M.rot ^ j) d_prev → i = j := by
    intro i j hi hj heq
    have hmem : ∀ a b : ℕ, a < b → b < deg → (M.rot ^ a) d_prev = (M.rot ^ b) d_prev → False := by
      intro a b hab hbd hEq
      have hba : (M.rot ^ (b - a)) d_prev = d_prev := by
        apply (M.rot ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
        exact hEq.symm
      have hper_ba : Function.IsPeriodicPt M.rot (b - a) d_prev := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hba
      have hle : deg ≤ b - a := hper_ba.minimalPeriod_le (by omega)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hmem i j hlt hj heq).elim
    · rfl
    · exact (hmem j i hgt hi heq.symm).elim
  have hdeg_ge2 : 2 ≤ deg := by
    by_contra hlt
    have hd1 : deg = 1 := by omega
    have hfix : M.rot d_prev = d_prev := by simpa [hd1] using hrot_per
    have hEq : d_prev2.symm = d_prev := M.rot.injective (hrot_dprev2.trans hfix.symm)
    exact hv₁_ne_v₃ (hv₁_eq.symm.trans (congrArg (fun d : G.Dart ↦ d.snd) hEq.symm))
  have hrot_last : (M.rot ^ (deg - 1)) d_prev = d_prev2.symm := by
    apply M.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hrot_per, hrot_dprev2]
  have hrot_fst : ∀ k : ℕ, ((M.rot ^ k) d_prev).fst = v₂ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  have hnbr_idx : ∀ u : V, G.Adj v₂ u → ∃ i : ℕ, i < deg ∧ ((M.rot ^ i) d_prev).snd = u := by
    intro u hadj
    let e : G.Dart := ⟨(v₂, u), hadj⟩
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d_prev e rfl).exists_nat_pow_eq
    have hmod : ∀ q r : ℕ, (M.rot ^ (deg * q + r)) d_prev = (M.rot ^ r) d_prev := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show deg * (q + 1) + r = deg + (deg * q + r) by ring, pow_add, Perm.mul_apply, ih,
          ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hrot_per]
    refine ⟨n % deg, Nat.mod_lt n hdeg_pos, ?_⟩
    have hdiv := hmod (n / deg) (n % deg)
    rw [Nat.div_add_mod] at hdiv; rw [← hdiv, hn]
  have hrot_adj : ∀ i : ℕ, i + 1 < deg →
      G.Adj ((M.rot ^ i) d_prev).snd ((M.rot ^ (i + 1)) d_prev).snd := by
    intro i hi
    set ei := (M.rot ^ i) d_prev
    have hnot_out : ¬ M.SameFace ei.symm d_ref := by
      intro hsf
      have hfp_sf : M.SameFace d_ref (M.facePerm ei.symm) := hsf.symm.trans ⟨1, by simp⟩
      have hfp_fst : (M.facePerm ei.symm).fst = d_prev.fst := by
        rw [M.facePerm_fst]; exact hrot_fst i
      have hfp_eq : M.facePerm ei.symm = d_prev :=
        M.eq_of_sameFace_of_fst_eq h2
          (hfp_sf.symm.trans ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩) hfp_fst
      have hei : ei = d_prev2.symm := by
        have hs : ei.symm = d_prev2 := M.facePerm.injective (hfp_eq.trans hfp_prev2.symm)
        rw [← hs]; rfl
      have hEq := hrot_inj i (deg - 1) (by omega) (by omega) (hei.trans hrot_last.symm)
      omega
    have htri_ei := htri ei.symm hnot_out
    have hfp1 : M.facePerm ei.symm = (M.rot ^ (i + 1)) d_prev := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply, pow_succ', Perm.mul_apply]; rfl
    set f := M.facePerm ((M.rot ^ (i + 1)) d_prev)
    have hf_fst : f.fst = ((M.rot ^ (i + 1)) d_prev).snd := M.facePerm_fst _
    have hf_snd : f.snd = ei.snd := by
      rw [← M.facePerm_fst f]
      have h3 : M.facePerm f = (M.facePerm ^ 3) ei.symm := by
        dsimp only [f]
        rw [← hfp1, show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply,
          Perm.mul_apply]
      rw [h3, htri_ei]; rfl
    exact (hf_fst ▸ hf_snd ▸ f.adj).symm
  have hrot_snd_inj : ∀ i j : ℕ, i < deg → j < deg →
      ((M.rot ^ i) d_prev).snd = ((M.rot ^ j) d_prev).snd → i = j := fun i j hi hj hsnd ↦
    hrot_inj i j hi hj
      (by apply Dart.ext; exact Prod.ext ((hrot_fst i).trans (hrot_fst j).symm) hsnd)
  have hrot_not_outer : ∀ i : ℕ, 0 < i → i + 1 < deg →
      ¬ onOuter M d_ref ((M.rot ^ i) d_prev).snd := by
    intro i hi0 hi1 ⟨b, hb_sf, hb_fst⟩
    have hdprev_sf : M.SameFace d_ref d_prev := ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have he_fst : ((M.rot ^ i) d_prev).fst = (M.facePerm⁻¹ d_ref).fst := by
      rw [hrot_fst i, ← hd_prev_eq]
    rcases hnochord_v b hb_sf ((M.rot ^ i) d_prev) he_fst hb_fst.symm with hs1 | hs2
    · have hEq := M.eq_of_sameFace_of_fst_eq h2 (hdprev_sf.symm.trans hs1) (hrot_fst i).symm
      have hi0' := hrot_inj 0 i (by omega) (by omega) hEq; omega
    · have hfp_sf : M.SameFace d_ref (M.facePerm ((M.rot ^ i) d_prev).symm) :=
        hs2.trans ⟨1, by simp⟩
      have hfp_fst : (M.facePerm ((M.rot ^ i) d_prev).symm).fst = d_prev.fst := by
        rw [M.facePerm_fst]; exact hrot_fst i
      have hfp_eq : M.facePerm ((M.rot ^ i) d_prev).symm = d_prev :=
        M.eq_of_sameFace_of_fst_eq h2 (hfp_sf.symm.trans hdprev_sf) hfp_fst
      have hei : (M.rot ^ i) d_prev = d_prev2.symm := by
        have hs : ((M.rot ^ i) d_prev).symm = d_prev2 :=
          M.facePerm.injective (hfp_eq.trans hfp_prev2.symm)
        rw [← hs]; rfl
      have hEq := hrot_inj i (deg - 1) (by omega) (by omega) (hei.trans hrot_last.symm); omega
  rw [isVertexConnected_two_iff_card]
  have hcard_compl : 3 ≤ Fintype.card ({v₂}ᶜ : Set V) := by
    have hV : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    have h1 : Fintype.card ({v₂}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v₂) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  refine ⟨hcard_compl, fun z ↦ ?_⟩
  let S : Set ({v₂}ᶜ : Set V) := {z}ᶜ
  let liftS : ∀ w : V, w ≠ v₂ → w ≠ z.1 → S := fun w hw1 hw2 ↦
    ⟨⟨w, hw1⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
  have hpath_nbr : ∀ i j : ℕ, i ≤ j → j < deg →
      (∀ t : ℕ, i ≤ t → t ≤ j → ((M.rot ^ t) d_prev).snd ≠ z.1) →
      ∀ (hi_v : ((M.rot ^ i) d_prev).snd ≠ v₂) (hi_z : ((M.rot ^ i) d_prev).snd ≠ z.1)
        (hj_v : ((M.rot ^ j) d_prev).snd ≠ v₂) (hj_z : ((M.rot ^ j) d_prev).snd ≠ z.1),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable (liftS _ hi_v hi_z) (liftS _ hj_v hj_z) := by
    intro i j hij hjg havoid hi_v hi_z hj_v hj_z
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact .refl _
    | succ j ih =>
      by_cases hEq : i = j + 1
      · subst hEq; exact .refl _
      · have hj_v' : ((M.rot ^ j) d_prev).snd ≠ v₂ := by
          have h := ((M.rot ^ j) d_prev).adj.ne'; rwa [hrot_fst j] at h
        have hj_z' : ((M.rot ^ j) d_prev).snd ≠ z.1 := havoid j (by omega) (by omega)
        have hstep : ((G.induce ({v₂}ᶜ : Set V)).induce S).Adj
            (liftS _ hj_v' hj_z') (liftS _ hj_v hj_z) := hrot_adj j (by omega)
        exact (ih (by omega) (by omega) (fun t ht1 ht2 ↦ havoid t ht1 (by omega))
          hj_v' hj_z').trans hstep.reachable
  have hpath_out : ¬ onOuter M d_ref z.1 →
      ∀ (h1v : v₁ ≠ v₂) (h1z : v₁ ≠ z.1) (h3v : v₃ ≠ v₂) (h3z : v₃ ≠ z.1),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS v₁ h1v h1z) (liftS v₃ h3v h3z) := by
    intro hz_not h1v h1z h3v h3z
    have hseg : ∀ (k : ℕ) (hk : k ≤ m - 2) (hkv : c ⟨k, by omega⟩ ≠ v₂)
        (hkz : c ⟨k, by omega⟩ ≠ z.1),
        ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
          (liftS v₁ h1v h1z) (liftS (c ⟨k, by omega⟩) hkv hkz) := by
      intro k hk hkv hkz
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hkv' : c ⟨k, by omega⟩ ≠ v₂ := fun heq ↦ by
          have hEq := congrArg Fin.val
            (hc_inj (show c ⟨k, by omega⟩ = c ⟨m - 1, by omega⟩ from heq))
          dsimp at hEq; omega
        have hkz' : c ⟨k, by omega⟩ ≠ z.1 := fun heq ↦
          hz_not ⟨(M.facePerm ^ k) d_ref, ⟨(k : ℤ), by rw [zpow_natCast]⟩, heq⟩
        have hstep : ((G.induce ({v₂}ᶜ : Set V)).induce S).Adj
            (liftS (c ⟨k, by omega⟩) hkv' hkz') (liftS (c ⟨k + 1, by omega⟩) hkv hkz) := by
          simpa [c, Nat.mod_eq_of_lt (show k + 1 < m by omega)] using hc_adj ⟨k, by omega⟩
        exact (ih (by omega) hkv' hkz').trans hstep.reachable
    exact hseg (m - 2) le_rfl h3v h3z
  have hnbr_reach : ∀ (u w : V), G.Adj v₂ u → G.Adj v₂ w →
      ∀ (hu1 : u ≠ v₂) (hu2 : u ≠ z.1) (hw1 : w ≠ v₂) (hw2 : w ≠ z.1),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS u hu1 hu2) (liftS w hw1 hw2) := by
    intro u w hu hw hu1 hu2 hw1 hw2
    obtain ⟨iu, hiu, rfl⟩ := hnbr_idx u hu
    obtain ⟨iw, hiw, rfl⟩ := hnbr_idx w hw
    by_cases hz_nbr : ∃ iz : ℕ, 0 < iz ∧ iz + 1 < deg ∧ ((M.rot ^ iz) d_prev).snd = z.1
    · obtain ⟨iz, hiz0, hiz1, hiz_eq⟩ := hz_nbr
      have hz_not_out : ¬ onOuter M d_ref z.1 := hiz_eq ▸ hrot_not_outer iz hiz0 hiz1
      have h0v : ((M.rot ^ 0) d_prev).snd ≠ v₂ := by simpa [hv₁_eq] using d_prev.adj.ne'
      have h0z : ((M.rot ^ 0) d_prev).snd ≠ z.1 := fun h ↦ by
        rw [pow_zero, Perm.one_apply, hv₁_eq] at h; exact hz_not_out (h ▸ onOuter_fst M d_ref)
      have hlv : ((M.rot ^ (deg - 1)) d_prev).snd ≠ v₂ := by
        rw [hrot_last]; exact hv₂_eq_snd ▸ d_prev2.adj.ne
      have hlz : ((M.rot ^ (deg - 1)) d_prev).snd ≠ z.1 := fun h ↦ by
        rw [hrot_last] at h
        exact hz_not_out ⟨d_prev2, ⟨((m - 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩, h⟩
      have h0l : ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
          (liftS ((M.rot ^ 0) d_prev).snd h0v h0z)
          (liftS ((M.rot ^ (deg - 1)) d_prev).snd hlv hlz) := by
        have h1 : ((M.rot ^ 0) d_prev).snd = v₁ := hv₁_eq
        have h3 : ((M.rot ^ (deg - 1)) d_prev).snd = v₃ := by rw [hrot_last]; rfl
        have hr := hpath_out hz_not_out (h1 ▸ h0v) (h1 ▸ h0z) (h3 ▸ hlv) (h3 ▸ hlz)
        convert hr using 1 <;> (apply Subtype.ext; apply Subtype.ext; assumption)
      have hto0 : ∀ (i : ℕ) (hi : i < deg)
          (hiv : ((M.rot ^ i) d_prev).snd ≠ v₂) (hiz : ((M.rot ^ i) d_prev).snd ≠ z.1),
          ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
            (liftS _ hiv hiz) (liftS ((M.rot ^ 0) d_prev).snd h0v h0z) := by
        intro i hi hiv hiz
        rcases lt_or_gt_of_ne (show i ≠ iz from fun h ↦ hiz (by rw [h]; exact hiz_eq)) with
          hlt | hgt
        · exact (hpath_nbr 0 i (by omega) hi
            (fun t _ ht2 heq ↦ by
              have := hrot_snd_inj t iz (by omega) (by omega) (heq.trans hiz_eq.symm); omega)
            h0v h0z hiv hiz).symm
        · exact (hpath_nbr i (deg - 1) (by omega) (by omega)
            (fun t ht1 _ heq ↦ by
              have := hrot_snd_inj t iz (by omega) (by omega) (heq.trans hiz_eq.symm); omega)
            hiv hiz hlv hlz).trans h0l.symm
      exact (hto0 iu hiu hu1 hu2).trans (hto0 iw hiw hw1 hw2).symm
    · push Not at hz_nbr
      have havoid_pair : ∀ (a b : ℕ), a ≤ b → b < deg →
          ((M.rot ^ a) d_prev).snd ≠ z.1 → ((M.rot ^ b) d_prev).snd ≠ z.1 →
          ∀ t : ℕ, a ≤ t → t ≤ b → ((M.rot ^ t) d_prev).snd ≠ z.1 := by
        intro a b hab hb ha hb_z t ht1 ht2
        by_cases ht0 : t = 0
        · have : a = 0 := by omega
          subst ht0; subst this; exact ha
        · by_cases htl : t = deg - 1
          · have : b = deg - 1 := by omega
            subst htl; subst this; exact hb_z
          · exact hz_nbr t (by omega) (by omega)
      rcases le_total iu iw with hle | hle
      · exact hpath_nbr iu iw hle hiw (havoid_pair iu iw hle hiw hu2 hw2) hu1 hu2 hw1 hw2
      · exact (hpath_nbr iw iu hle hiu
          (havoid_pair iw iu hle hiu hw2 hu2) hw1 hw2 hu1 hu2).symm
  have hnonempty : Nonempty S := by
    obtain ⟨a, b, hab⟩ :=
      Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ({v₂}ᶜ : Set V))
    by_cases ha : a = z
    · exact ⟨⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩⟩
    · exact ⟨⟨a, ha⟩⟩
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, hnonempty⟩
  have hconn_z := ((isVertexConnected_two_iff_card G).mp h2).2 z.1
  obtain ⟨p⟩ := hconn_z.preconnected ⟨a.1.1, fun h ↦ a.2 (Subtype.ext h)⟩
    ⟨b.1.1, fun h ↦ b.2 (Subtype.ext h)⟩
  have hwalk : ∀ (len : ℕ) {x y : ({z.1}ᶜ : Set V)}
      (q : (G.induce ({z.1}ᶜ : Set V)).Walk x y), q.length = len →
      ∀ (hx : x.1 ≠ v₂) (hy : y.1 ≠ v₂),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS x.1 hx x.2) (liftS y.1 hy y.2) := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact .refl _
      | @cons _ w _ hxw q' =>
        by_cases hwv : w.1 = v₂
        · cases q' with
          | nil => exact (hy hwv).elim
          | @cons _ w' _ hww' q'' =>
            have hw'v : w'.1 ≠ v₂ := by rw [← hwv]; exact (show G.Adj w.1 w'.1 from hww').ne'
            have h1 : G.Adj v₂ x.1 := by rw [← hwv]; exact hxw.symm
            have h2' : G.Adj v₂ w'.1 := by rw [← hwv]; exact hww'
            exact (hnbr_reach x.1 w'.1 h1 h2' hx x.2 hw'v w'.2).trans
              (ih q''.length (by simp [← hlen]) q'' rfl hw'v hy)
        · exact (show ((G.induce ({v₂}ᶜ : Set V)).induce S).Adj
              (liftS x.1 hx x.2) (liftS w.1 hwv w.2) from hxw).reachable.trans
            (ih q'.length (by simp [← hlen]) q' rfl hwv hy)
  exact hwalk p.length p rfl a.1.2 b.1.2

/-! ### 4. Canonical Upper-Chain Construction for Every `2`-Connected Near-Triangulation -/

/-- Canonical outer-boundary path `[c 1, c 2, ..., c (m - 1), c 0]` of a `2`-connected planar map
`(M, d_out)` starting at `d_out.snd` and ending at `d_out.fst`. -/
private noncomputable def outerPathOf {V : Type u} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) : List V :=
  let m := Classical.choose (M.exists_faceCycle_enum h2 d_out)
  List.ofFn fun i : Fin m ↦ ((M.facePerm ^ (i.1 + 1)) d_out).fst

private theorem outerPathOf_spec {V : Type u} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) :
    let B := outerPathOf h2 M d_out
    3 ≤ B.length ∧ B.Nodup ∧
    (M.facePerm ^ B.length) d_out = d_out ∧
    (∀ i : ℕ, (hi : i < B.length) → B[i]'hi = ((M.facePerm ^ (i + 1)) d_out).fst) := by
  let hspec := Classical.choose_spec (M.exists_faceCycle_enum h2 d_out)
  set m := Classical.choose (M.exists_faceCycle_enum h2 d_out)
  have hlen : (outerPathOf h2 M d_out).length = m := by simp [outerPathOf, m]
  refine ⟨by rw [hlen]; exact hspec.1, ?_, by rw [hlen]; exact hspec.2.1, fun i hi ↦ ?_⟩
  · rw [outerPathOf, List.nodup_ofFn]
    intro i j hij
    have hm := hspec.1
    have hper := hspec.2.1
    have hinj := hspec.2.2.2.1
    have hpow : ∀ k : Fin m, ((M.facePerm ^ (k.1 + 1)) d_out).fst =
        ((M.facePerm ^ ((k.1 + 1) % m)) d_out).fst := fun k ↦ by
      by_cases hk : k.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hk]
      · have hkeq : k.1 + 1 = m := by omega
        rw [hkeq, Nat.mod_self, hper, pow_zero, Perm.one_apply]
    dsimp only at hij
    rw [hpow i, hpow j] at hij
    have hmod := congrArg Fin.val (@hinj
      ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ hij)
    dsimp at hmod
    have hi_lt := i.isLt; have hj_lt := j.isLt
    by_cases hi' : i.1 + 1 < m <;> by_cases hj' : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hi', show j.1 + 1 = m by omega, Nat.mod_self] at hmod; omega
    · rw [show i.1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hmod; omega
    · exact Fin.ext (by omega)
  · simp [outerPathOf]

/-- Every `2`-connected near-triangulation `(G, M, d_out)` admits a canonical upper-chain
construction ending at `outerPathOf h2 M d_out`. -/
private theorem exists_canonicalUpperChain_of_nearTriangulation {V : Type u} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    HasCanonicalUpperChain G (outerPathOf h2 M d_out) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W = n → ∀ (h2H : H.IsVertexConnected 2) (MH : PlanarMap H) (d_outH : H.Dart),
      (∀ d : H.Dart, ¬ MH.SameFace d d_outH → (MH.facePerm ^ 3) d = d) →
      HasCanonicalUpperChain H (outerPathOf h2H MH d_outH) from
    h (Nat.card V) rfl h2 M d_out htri
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hn h2H MH d_outH htriH
    classical
    let _ := Fintype.ofFinite W
    let _ : Finite H.Dart := MH.finite_dart
    obtain ⟨hB_len3, hB_nd, hB_per, hB_get⟩ := outerPathOf_spec h2H MH d_outH
    set B := outerPathOf h2H MH d_outH
    set m := B.length
    have hcard_ge3 : 3 ≤ n := by
      have : B.length ≤ Fintype.card W := hB_nd.length_le_card
      rw [← hn, Nat.card_eq_fintype_card]; omega
    by_cases hn3 : n = 3
    · -- Base case `|W| = 3`: `B = [c 1, c 2, c 0]`, peel `c 2` onto `[c 1, c 0]`.
      have hm3 : m = 3 := by
        have hle : m ≤ Fintype.card W := hB_nd.length_le_card
        rw [← Nat.card_eq_fintype_card, hn, hn3] at hle; omega
      let c0 : W := B[2]'(by omega)
      let c1 : W := B[0]'(by omega)
      let c2 : W := B[1]'(by omega)
      have hne01 : c1 ≠ c2 := fun h ↦ by
        have := (hB_nd.getElem_inj_iff (i := 0) (j := 1) (hi := by omega) (hj := by omega)).mp h
        omega
      have hne02 : c1 ≠ c0 := fun h ↦ by
        have := (hB_nd.getElem_inj_iff (i := 0) (j := 2) (hi := by omega) (hj := by omega)).mp h
        omega
      have hne12 : c2 ≠ c0 := fun h ↦ by
        have := (hB_nd.getElem_inj_iff (i := 1) (j := 2) (hi := by omega) (hj := by omega)).mp h
        omega
      have hcov3 : ∀ x : W, x = c1 ∨ x = c2 ∨ x = c0 := by
        have hcard_B : B.toFinset.card = Fintype.card W := by
          rw [List.toFinset_card_of_nodup hB_nd, ← Nat.card_eq_fintype_card, hn, hn3]; exact hm3
        have huniv : B.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_B
        intro x
        have hxB : x ∈ B := by rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ x
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxB
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      let B' : List ({c2}ᶜ : Set W) := [⟨c1, hne01⟩, ⟨c0, hne12.symm⟩]
      have hbase : HasCanonicalUpperChain (H.induce ({c2}ᶜ : Set W)) B' :=
        HasCanonicalUpperChain.base (fun h ↦ hne02 (congrArg Subtype.val h)) fun x ↦ by
          rcases hcov3 x.1 with h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact (x.2 h).elim
          · exact Or.inr (Subtype.ext h)
      refine HasCanonicalUpperChain.step c2 (B' := B') 0 1 (by omega) (by simp [B']) ?_ hbase ?_ ?_
      · simp [B', Subtype.ext_iff, hne02]
      · intro w hadj
        rcases hcov3 w with rfl | rfl | rfl
        · exact ⟨0, by omega, by omega, by simp [B'], rfl⟩
        · exact (hadj.ne rfl).elim
        · exact ⟨1, by omega, by omega, by simp [B'], rfl⟩
      · apply List.ext_getElem (by change m = _; rw [hm3]; rfl)
        intro i hi1 _
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl <;> simp [B', c0, c1, c2]
    · -- Inductive step `|W| ≥ 4`: find a chordless outer vertex `v_top ≠ d_outH.fst, d_outH.snd`,
      -- peel it via `MH.deleteVertex`, compute the updated outer path, and apply IH!
      have hn4 : 4 ≤ Nat.card W := by omega
      obtain ⟨d_v, hdv_sf, hdv_ne_fst, hdv_ne_snd, hdv_nc⟩ :=
        exists_chordless_outer_dart h2H MH d_outH htriH
      let v_top : W := d_v.fst
      let d_ref : H.Dart := MH.facePerm d_v
      have hd_prev_eq : MH.facePerm⁻¹ d_ref = d_v := Equiv.symm_apply_apply MH.facePerm d_v
      have href_sf : MH.SameFace d_outH d_ref := hdv_sf.trans ⟨1, by simp [d_ref]⟩
      have htri_ref : ∀ d : H.Dart, ¬ MH.SameFace d d_ref → (MH.facePerm ^ 3) d = d :=
        fun d hnd ↦ htriH d fun hs ↦ hnd (hs.trans href_sf)
      have hnc_ref : ∀ b : H.Dart, MH.SameFace d_ref b →
          ∀ e : H.Dart, e.fst = (MH.facePerm⁻¹ d_ref).fst → e.snd = b.fst →
            MH.SameFace d_ref e ∨ MH.SameFace d_ref e.symm := fun b hb e he1 he2 ↦ by
        rw [hd_prev_eq] at he1
        rcases hdv_nc b (href_sf.trans hb) e he1 he2 with h1 | h2
        · exact Or.inl (href_sf.symm.trans h1)
        · exact Or.inr (href_sf.symm.trans h2)
      have h2' : (H.induce ({v_top}ᶜ : Set W)).IsVertexConnected 2 := by
        have h := deleteVertex_chordless_outer_isVertexConnected_two
          h2H hn4 MH d_ref htri_ref hnc_ref
        rw [hd_prev_eq] at h; exact h
      let M' : PlanarMap (H.induce ({v_top}ᶜ : Set W)) := MH.deleteVertex h2H v_top
      let d_out' : (H.induce ({v_top}ᶜ : Set W)).Dart :=
        dartLiftCompl v_top d_outH hdv_ne_fst.symm hdv_ne_snd.symm
      have hdout'_incl : dartInclCompl v_top d_out' = d_outH := dartInclCompl_dartLiftCompl _ _ _ _
      -- Verify `d_out'` lies on the merged outer face of `M'` and all other faces are triangles.
      have hdout'_merged : M'.SameFace
          (dartLiftCompl v_top (MH.facePerm d_v)
            (MH.facePerm_disjoint_of_fst_eq h2H (e := d_v) rfl).1
            (MH.facePerm_disjoint_of_fst_eq h2H (e := d_v) rfl).2) d_out' := by
        refine (MH.deleteVertex_mem_merged_iff h2H (e := d_v) rfl d_out').mpr ⟨d_v, rfl, ?_⟩
        rw [hdout'_incl]; exact hdv_sf
      have htri' : ∀ d : (H.induce ({v_top}ᶜ : Set W)).Dart,
          ¬ M'.SameFace d d_out' → (M'.facePerm ^ 3) d = d := by
        have hchar := deleteVertex_outer_char h2H MH d_ref htri_ref
        intro d hnd
        have hnd_ref : ¬ M'.SameFace d
            (dartLiftCompl v_top (MH.facePerm d_v)
              (MH.facePerm_disjoint_of_fst_eq h2H (e := d_v) rfl).1
              (MH.facePerm_disjoint_of_fst_eq h2H (e := d_v) rfl).2) := fun hs ↦
          hnd (hs.trans hdout'_merged)
        have h3 := hchar.2.2.2
        rw [hd_prev_eq] at h3
        exact h3 d hnd_ref
      -- Apply IH to `M'`!
      have hlt' : Nat.card ({v_top}ᶜ : Set W) < n :=
        hn ▸ natCard_subtype_lt_of_notMem ({v_top}ᶜ : Set W) (fun h ↦ h rfl)
      have hIH : HasCanonicalUpperChain (H.induce ({v_top}ᶜ : Set W)) (outerPathOf h2' M' d_out') :=
        ih (Nat.card ({v_top}ᶜ : Set W)) hlt' rfl h2' M' d_out' htri'
      obtain ⟨hB'_len3, hB'_nd, hB'_per, hB'_get⟩ := outerPathOf_spec h2' M' d_out'
      set B' := outerPathOf h2' M' d_out'
      -- Locate `d_v = (MH.facePerm ^ p) d_outH` with `2 ≤ p ≤ m - 1`!
      have hspec_out := Classical.choose_spec (MH.exists_faceCycle_enum h2H d_outH)
      have hm_eq : m = Classical.choose (MH.exists_faceCycle_enum h2H d_outH) := by
        simp [m, B, outerPathOf]
      obtain ⟨p_fin, hp_eq⟩ := (hspec_out.2.2.2.2.2 d_v).mp hdv_sf
      set p := p_fin.1
      have hp_lt : p < m := by rw [hm_eq]; exact p_fin.isLt
      have hp_ge2 : 2 ≤ p := by
        by_contra hlt; have hp01 : p = 0 ∨ p = 1 := by omega
        rcases hp01 with hp0 | hp1
        · exact hdv_ne_fst (by rw [← hp_eq, hp0, pow_zero, Perm.one_apply])
        · exact hdv_ne_snd (by rw [← hp_eq, hp1, pow_one, MH.facePerm_fst])
      -- Enumerate the `deg ≥ 2` darts leaving `v_top` in `MH.rot`-order starting at `d_v`.
      let d_prev_v := (MH.facePerm ^ (p - 1)) d_outH
      have hfp_prev_v : MH.facePerm d_prev_v = d_v := by
        dsimp only [d_prev_v]
        rw [← Perm.mul_apply, ← pow_succ', show p - 1 + 1 = p by omega, hp_eq]
      have hrot_dprev_v : MH.rot d_prev_v.symm = d_v := by
        have hf : MH.facePerm d_prev_v = MH.rot d_prev_v.symm := by
          rw [PlanarMap.facePerm_def, Perm.mul_apply]; rfl
        rw [← hf, hfp_prev_v]
      let deg := Function.minimalPeriod MH.rot d_v
      have hdeg_pos : 0 < deg :=
        Function.minimalPeriod_pos_of_mem_periodicPts (MH.rot.injective.mem_periodicPts d_v)
      have hrot_per : (MH.rot ^ deg) d_v = d_v := by
        rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      have hrot_inj : ∀ i j : ℕ, i < deg → j < deg →
          (MH.rot ^ i) d_v = (MH.rot ^ j) d_v → i = j := by
        intro i j hi hj heq
        have hmem : ∀ a b : ℕ, a < b → b < deg → (MH.rot ^ a) d_v = (MH.rot ^ b) d_v → False := by
          intro a b hab hbd hEq
          have hba : (MH.rot ^ (b - a)) d_v = d_v := by
            apply (MH.rot ^ a).injective
            rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]; exact hEq.symm
          have hle : deg ≤ b - a :=
            (show Function.IsPeriodicPt MH.rot (b - a) d_v by
              rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
              exact hba).minimalPeriod_le (by omega)
          omega
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hmem i j hlt hj heq).elim
        · rfl
        · exact (hmem j i hgt hi heq.symm).elim
      have hrot_fst : ∀ k : ℕ, ((MH.rot ^ k) d_v).fst = v_top := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Perm.mul_apply, MH.rot_fst, ih]
      have hdeg_ge2 : 2 ≤ deg := by
        by_contra hlt
        have hd1 : deg = 1 := by omega
        have hfix : MH.rot d_v = d_v := by simpa [hd1] using hrot_per
        have hEq : d_prev_v.symm = d_v := MH.rot.injective (hrot_dprev_v.trans hfix.symm)
        have hc_eq : ((MH.facePerm ^ (p - 1)) d_outH).fst =
            ((MH.facePerm ^ ((p + 1) % m)) d_outH).fst := by
          have h1 : d_prev_v.fst = d_v.snd := congrArg (fun d : H.Dart ↦ d.snd) hEq
          have h2 : d_v.snd = ((MH.facePerm ^ ((p + 1) % m)) d_outH).fst := by
            rw [← MH.facePerm_fst d_v, ← hp_eq, ← Perm.mul_apply, ← pow_succ']
            by_cases hpm : p + 1 < m
            · rw [Nat.mod_eq_of_lt hpm]
            · rw [show p + 1 = m by omega, Nat.mod_self, hB_per, pow_zero, Perm.one_apply]
          exact h1.trans h2
        have hmod := congrArg Fin.val (@hspec_out.2.2.2.1
          ⟨p - 1, by omega⟩ ⟨(p + 1) % m, by rw [← hm_eq]; exact Nat.mod_lt _ (by omega)⟩ hc_eq)
        dsimp at hmod
        by_cases hpm : p + 1 < m
        · rw [Nat.mod_eq_of_lt hpm] at hmod; omega
        · rw [show p + 1 = m by omega, Nat.mod_self] at hmod; omega
      have hrot_last : (MH.rot ^ (deg - 1)) d_v = d_prev_v.symm := by
        apply MH.rot.injective
        rw [← Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hrot_per, hrot_dprev_v]
      have hnbr_idx : ∀ u : W, H.Adj v_top u → ∃ i : ℕ, i < deg ∧ ((MH.rot ^ i) d_v).snd = u := by
        intro u hadj
        let e : H.Dart := ⟨(v_top, u), hadj⟩
        obtain ⟨k, hk⟩ := (MH.sameCycle_of_fst_eq d_v e rfl).exists_nat_pow_eq
        have hmod : ∀ q r : ℕ, (MH.rot ^ (deg * q + r)) d_v = (MH.rot ^ r) d_v := by
          intro q r; induction q with
          | zero => simp
          | succ q ih =>
            rw [show deg * (q + 1) + r = deg + (deg * q + r) by ring, pow_add, Perm.mul_apply, ih,
              ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hrot_per]
        refine ⟨k % deg, Nat.mod_lt k hdeg_pos, ?_⟩
        have hdiv := hmod (k / deg) (k % deg); rw [Nat.div_add_mod] at hdiv; rw [← hdiv, hk]
      -- Trace `(M'.facePerm ^ j) d_out'` explicitly across the 3 segments of the new outer cycle!
      have hdart_ne_v : ∀ i : ℕ, i < m → i ≠ p - 1 → i ≠ p →
          ((MH.facePerm ^ i) d_outH).fst ≠ v_top ∧ ((MH.facePerm ^ i) d_outH).snd ≠ v_top := by
        intro i hi hne1 hne2
        constructor
        · intro heq
          have hEq := congrArg Fin.val (@hspec_out.2.2.2.1 ⟨i, by omega⟩ p_fin
            (heq.trans (congrArg (fun d : H.Dart ↦ d.fst) hp_eq.symm)))
          dsimp at hEq; omega
        · intro heq
          rw [← MH.facePerm_fst, ← Perm.mul_apply, ← pow_succ'] at heq
          have hheq : ((MH.facePerm ^ ((i + 1) % m)) d_outH).fst =
              ((MH.facePerm ^ p_fin.1) d_outH).fst := by
            by_cases hi1 : i + 1 < m
            · rw [Nat.mod_eq_of_lt hi1]
              exact heq.trans (congrArg (fun d : H.Dart ↦ d.fst) hp_eq.symm)
            · rw [show i + 1 = m by omega, Nat.mod_self, pow_zero, Perm.one_apply]
              rw [show i + 1 = m by omega, hB_per] at heq
              exact heq.trans (congrArg (fun d : H.Dart ↦ d.fst) hp_eq.symm)
          have hEq := congrArg Fin.val (@hspec_out.2.2.2.1
            ⟨(i + 1) % m, by rw [← hm_eq]; exact Nat.mod_lt _ (by omega)⟩ p_fin hheq)
          dsimp at hEq
          by_cases hi1 : i + 1 < m
          · rw [Nat.mod_eq_of_lt hi1] at hEq; omega
          · rw [show i + 1 = m by omega, Nat.mod_self] at hEq; omega
      -- Segment 1 (`0 ≤ j ≤ p - 2`): `(M'.facePerm ^ j) d_out'` lifts `(MH.facePerm ^ j) d_outH`.
      have hseg1 : ∀ j : ℕ, j ≤ p - 2 →
          dartInclCompl v_top ((M'.facePerm ^ j) d_out') = (MH.facePerm ^ j) d_outH := by
        intro j hj
        induction j with
        | zero => simp [hdout'_incl]
        | succ j ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply M'.facePerm, Perm.mul_apply MH.facePerm]
          have hsnd : (MH.facePerm
              (dartInclCompl v_top ((M'.facePerm ^ j) d_out'))).snd ≠ v_top := by
            rw [ih (by omega), ← Perm.mul_apply, ← pow_succ']
            exact (hdart_ne_v (j + 1) (by omega) (by omega) (by omega)).2
          rw [MH.deleteVertex_facePerm_of_snd_ne h2H hsnd, ih (by omega)]
      -- Interior triangle faces around `v_top`: for `1 ≤ k ≤ deg - 1`, define
      -- `f k := MH.facePerm ((MH.rot ^ k) d_v)`.
      have htri_rot : ∀ k : ℕ, k + 1 < deg → (MH.facePerm ^ 3) ((MH.rot ^ k) d_v).symm =
          ((MH.rot ^ k) d_v).symm := fun k hk ↦ by
        refine htriH _ fun hsf ↦ ?_
        have hfp_sf : MH.SameFace d_outH (MH.facePerm ((MH.rot ^ k) d_v).symm) :=
          hsf.symm.trans ⟨1, by simp⟩
        have hfp_fst : (MH.facePerm ((MH.rot ^ k) d_v).symm).fst = d_v.fst := by
          rw [MH.facePerm_fst]; exact hrot_fst k
        have hfp_eq : MH.facePerm ((MH.rot ^ k) d_v).symm = d_v :=
          MH.eq_of_sameFace_of_fst_eq h2H (hfp_sf.symm.trans hdv_sf) hfp_fst
        have heq_last : (MH.rot ^ k) d_v = d_prev_v.symm := by
          have hs : ((MH.rot ^ k) d_v).symm = d_prev_v :=
            MH.facePerm.injective (hfp_eq.trans hfp_prev_v.symm)
          rw [← hs]; rfl
        have := hrot_inj k (deg - 1) (by omega) (by omega) (heq_last.trans hrot_last.symm)
        omega
      have hf_step : ∀ k : ℕ, 1 ≤ k → k < deg →
          (MH.facePerm (MH.facePerm ((MH.rot ^ k) d_v))) = ((MH.rot ^ (k - 1)) d_v).symm := by
        intro k hk1 hk
        have hfp1 : MH.facePerm ((MH.rot ^ (k - 1)) d_v).symm = (MH.rot ^ k) d_v := by
          rw [PlanarMap.facePerm_def, Perm.mul_apply]
          change MH.rot ((MH.rot ^ (k - 1)) d_v) = (MH.rot ^ k) d_v
          rw [← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
        have h3 := htri_rot (k - 1) (by omega)
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
          hfp1] at h3
        exact h3
      -- Segment 2 (`0 ≤ t ≤ deg - 2`): `(M'.facePerm ^ (p - 1 + t)) d_out'` lifts
      -- `f (deg - 1 - t)`.
      have hseg2 : ∀ t : ℕ, t ≤ deg - 2 →
          dartInclCompl v_top ((M'.facePerm ^ (p - 1 + t)) d_out') =
            MH.facePerm ((MH.rot ^ (deg - 1 - t)) d_v) := by
        intro t ht
        induction t with
        | zero =>
          rw [add_zero, show p - 1 = (p - 2) + 1 by omega, pow_succ', Perm.mul_apply M'.facePerm]
          have hsnd : (MH.facePerm (dartInclCompl v_top ((M'.facePerm ^ (p - 2)) d_out'))).snd =
              v_top := by
            rw [hseg1 (p - 2) le_rfl, ← Perm.mul_apply, ← pow_succ',
              show p - 2 + 1 = p - 1 by omega]
            change d_prev_v.snd = v_top
            rw [← MH.facePerm_fst d_prev_v, hfp_prev_v]
          rw [MH.deleteVertex_facePerm_of_snd_eq h2H hsnd, hseg1 (p - 2) le_rfl,
            ← Perm.mul_apply, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
          change MH.facePerm d_prev_v.symm = MH.facePerm ((MH.rot ^ (deg - 1 - 0)) d_v)
          rw [Nat.sub_zero, hrot_last]
        | succ t ih =>
          rw [show p - 1 + (t + 1) = (p - 1 + t) + 1 by omega,
            pow_succ', Perm.mul_apply M'.facePerm]
          have hfp_eq := hf_step (deg - 1 - t) (by omega) (by omega)
          have hsnd : (MH.facePerm (dartInclCompl v_top ((M'.facePerm ^ (p - 1 + t)) d_out'))).snd =
              v_top := by
            rw [ih (by omega), hfp_eq]; exact hrot_fst (deg - 1 - t - 1)
          rw [MH.deleteVertex_facePerm_of_snd_eq h2H hsnd, ih (by omega), hfp_eq]
          change MH.facePerm ((MH.rot ^ (deg - 1 - t - 1)) d_v) =
            MH.facePerm ((MH.rot ^ (deg - 1 - (t + 1))) d_v)
          rw [show deg - 1 - t - 1 = deg - 1 - (t + 1) by omega]
      -- Step out of Segment 2 into Segment 3 (`j = p + deg - 2` lands on
      -- `(MH.facePerm ^ (p + 1)) d_outH`)!
      have hseg3 : ∀ s : ℕ, s ≤ m - 1 - p →
          dartInclCompl v_top ((M'.facePerm ^ (p + deg - 2 + s)) d_out') =
            (MH.facePerm ^ (p + 1 + s)) d_outH := by
        intro s hs
        induction s with
        | zero =>
          rw [add_zero, add_zero, show p + deg - 2 = (p - 1 + (deg - 2)) + 1 by omega,
            pow_succ', Perm.mul_apply M'.facePerm]
          have hfp1 := hf_step 1 (by omega) (by omega)
          have hsub1 : deg - 1 - (deg - 2) = 1 := by omega
          have hsnd : (MH.facePerm
              (dartInclCompl v_top ((M'.facePerm ^ (p - 1 + (deg - 2))) d_out'))).snd = v_top := by
            rw [hseg2 (deg - 2) le_rfl, hsub1, hfp1]; rfl
          rw [MH.deleteVertex_facePerm_of_snd_eq h2H hsnd, hseg2 (deg - 2) le_rfl, hsub1, hfp1]
          change MH.facePerm d_v = (MH.facePerm ^ (p + 1)) d_outH
          rw [← hp_eq, ← Perm.mul_apply, ← pow_succ']
        | succ s ih =>
          rw [show p + deg - 2 + (s + 1) = (p + deg - 2 + s) + 1 by omega,
            pow_succ', Perm.mul_apply M'.facePerm]
          have hsnd : (MH.facePerm
              (dartInclCompl v_top ((M'.facePerm ^ (p + deg - 2 + s)) d_out'))).snd ≠ v_top := by
            rw [ih (by omega), ← Perm.mul_apply, ← pow_succ']
            by_cases hlt : p + 1 + s + 1 < m
            · exact (hdart_ne_v (p + 1 + s + 1) hlt (by omega) (by omega)).2
            · rw [show p + 1 + s + 1 = m by omega, hB_per]
              exact hdv_ne_snd.symm
          rw [MH.deleteVertex_facePerm_of_snd_ne h2H hsnd, ih (by omega),
            ← Perm.mul_apply, ← pow_succ']
          congr 2
      -- Therefore `M'.facePerm ^ (m + deg - 3) d_out' = d_out'`, and all `m + deg - 3` darts are
      -- distinct, so `B'.length = m + deg - 3`!
      have hper' : (M'.facePerm ^ (m + deg - 3)) d_out' = d_out' := by
        apply dartInclCompl_injective v_top
        rw [show m + deg - 3 = p + deg - 2 + (m - 1 - p) by omega, hseg3 (m - 1 - p) le_rfl,
          show p + 1 + (m - 1 - p) = m by omega, hB_per, hdout'_incl]
      have hlen'_eq : B'.length = m + deg - 3 := by
        have hspec' := Classical.choose_spec (M'.exists_faceCycle_enum h2' d_out')
        have hB'_len_def : B'.length = Classical.choose (M'.exists_faceCycle_enum h2' d_out') := by
          simp [B', outerPathOf]
        have hle1 : B'.length ≤ m + deg - 3 := by
          by_contra hgt
          have hEq := hspec'.2.2.1 0 (m + deg - 3) (by omega) (by omega)
            (by rw [pow_zero, Perm.one_apply, hper'])
          omega
        have hle2 : m + deg - 3 ≤ B'.length := by
          by_contra hlt
          -- Show `(M'.facePerm ^ B'.length) d_out' = d_out'` contradicts `0 < B'.length < m+deg-3`
          -- by comparing `.fst` against `d_outH.fst`.
          have hfst_out : (dartInclCompl v_top ((M'.facePerm ^ B'.length) d_out')).fst =
              d_outH.fst := by rw [hB'_per, hdout'_incl]
          by_cases hc1 : B'.length ≤ p - 2
          · rw [hseg1 B'.length hc1] at hfst_out
            have hEq := congrArg Fin.val (@hspec_out.2.2.2.1
              ⟨B'.length, by omega⟩ ⟨0, by omega⟩ (by simpa using hfst_out))
            dsimp at hEq; omega
          · by_cases hc2 : B'.length ≤ p + deg - 3
            · set t := B'.length - (p - 1)
              have ht_eq : p - 1 + t = B'.length := by omega
              rw [← ht_eq, hseg2 t (by omega), MH.facePerm_fst] at hfst_out
              by_cases ht0 : t = 0
              · rw [ht0, Nat.sub_zero, hrot_last] at hfst_out
                have hEq := congrArg Fin.val (@hspec_out.2.2.2.1
                  ⟨p - 1, by omega⟩ ⟨0, by omega⟩ (by simpa [d_prev_v] using hfst_out))
                dsimp at hEq; omega
              · -- `1 ≤ t ≤ deg - 2`: `((MH.rot ^ (deg - 1 - t)) d_v).snd` is not on `M`'s
                -- outer face (by `hdv_nc`), contradicting `= d_outH.fst`!
                set k := deg - 1 - t
                have hk0 : 0 < k := by omega
                have hk1 : k + 1 < deg := by omega
                rcases hdv_nc d_outH (MH.sameFace_refl d_outH) ((MH.rot ^ k) d_v) (hrot_fst k)
                    hfst_out with hs1 | hs2
                · have hEq := MH.eq_of_sameFace_of_fst_eq h2H
                    (hdv_sf.symm.trans hs1) (hrot_fst k).symm
                  have := hrot_inj 0 k (by omega) (by omega) hEq; omega
                · have hfp_sf : MH.SameFace d_outH (MH.facePerm ((MH.rot ^ k) d_v).symm) :=
                    hs2.trans ⟨1, by simp⟩
                  have hfp_fst : (MH.facePerm ((MH.rot ^ k) d_v).symm).fst = d_v.fst := by
                    rw [MH.facePerm_fst]; exact hrot_fst k
                  have hfp_eq : MH.facePerm ((MH.rot ^ k) d_v).symm = d_v :=
                    MH.eq_of_sameFace_of_fst_eq h2H (hfp_sf.symm.trans hdv_sf) hfp_fst
                  have hei : (MH.rot ^ k) d_v = d_prev_v.symm := by
                    have hs : ((MH.rot ^ k) d_v).symm = d_prev_v :=
                      MH.facePerm.injective (hfp_eq.trans hfp_prev_v.symm)
                    rw [← hs]; rfl
                  have := hrot_inj k (deg - 1) (by omega) (by omega) (hei.trans hrot_last.symm)
                  omega
            · set s := B'.length - (p + deg - 2)
              have hs_eq : p + deg - 2 + s = B'.length := by omega
              rw [← hs_eq, hseg3 s (by omega)] at hfst_out
              have hEq := congrArg Fin.val (@hspec_out.2.2.2.1
                ⟨p + 1 + s, by omega⟩ ⟨0, by omega⟩ (by simpa using hfst_out))
              dsimp at hEq; omega
        omega
      -- Finally apply `HasCanonicalUpperChain.step` with `l = p - 2`, `r = p + deg - 3`!
      refine HasCanonicalUpperChain.step v_top (B' := B') (p - 2) (p + deg - 3)
        (by omega) (by omega) hB'_nd hIH ?_ ?_
      · intro w hadj
        obtain ⟨k, hk, hwk⟩ := hnbr_idx w hadj
        -- `w = ((MH.rot ^ k) d_v).snd` sits at index `j = p - 2 + (deg - 1 - k)` of `B'`!
        set j := p - 2 + (deg - 1 - k)
        have hj_lt : j < B'.length := by omega
        refine ⟨j, by omega, by omega, hj_lt, ?_⟩
        rw [hB'_get j hj_lt]
        change (dartInclCompl v_top ((M'.facePerm ^ (j + 1)) d_out')).fst = w
        by_cases hk0 : k = 0
        · have hj1 : j + 1 = p + deg - 2 + 0 := by omega
          rw [hj1, hseg3 0 (by omega), add_zero, pow_succ', Perm.mul_apply, hp_eq, MH.facePerm_fst]
          simpa [hk0] using hwk
        · have hj1 : j + 1 = p - 1 + (deg - 1 - k) := by omega
          rw [hj1, hseg2 (deg - 1 - k) (by omega), MH.facePerm_fst,
            show deg - 1 - (deg - 1 - k) = k by omega]
          exact hwk
      · apply List.ext_getElem
        · simp [List.length_take, List.length_drop, hlen'_eq]; omega
        · intro i hi1 _
          rw [hB_get i hi1]
          have htake_len : ((B'.map Subtype.val).take (p - 2 + 1)).length = p - 1 := by
            simp [hlen'_eq]; omega
          have hleft_len : (((B'.map Subtype.val).take (p - 2 + 1)) ++ [v_top]).length = p := by
            rw [List.length_append, htake_len, List.length_singleton]; omega
          by_cases hi_lt : i < p - 1
          · rw [List.getElem_append_left (by rw [hleft_len]; omega),
              List.getElem_append_left (by rw [htake_len]; omega),
              List.getElem_take, List.getElem_map, hB'_get i (by omega)]
            change ((MH.facePerm ^ (i + 1)) d_outH).fst =
              (dartInclCompl v_top ((M'.facePerm ^ (i + 1)) d_out')).fst
            by_cases hi_lt2 : i < p - 2
            · rw [hseg1 (i + 1) (by omega)]
            · have hi_p2 : i + 1 = p - 1 + 0 := by omega
              rw [hi_p2, hseg2 0 (by omega), Nat.sub_zero, MH.facePerm_fst, hrot_last]
              rfl
          · by_cases hi_eq : i = p - 1
            · subst hi_eq
              rw [List.getElem_append_left (by rw [hleft_len]; omega),
                List.getElem_append_right (by rw [htake_len])]
              simp only [htake_len, Nat.sub_self, List.getElem_cons_zero]
              rw [show p - 1 + 1 = p by omega, hp_eq]
            · rw [List.getElem_append_right (by rw [hleft_len]; omega),
                List.getElem_drop, List.getElem_map]
              have hidx : p + deg - 3 + (i - p) < B'.length := by omega
              simp only [hleft_len]
              rw [hB'_get (p + deg - 3 + (i - p)) hidx]
              change ((MH.facePerm ^ (i + 1)) d_outH).fst =
                (dartInclCompl v_top ((M'.facePerm ^ (p + deg - 3 + (i - p) + 1)) d_out')).fst
              have hs_eq : p + deg - 3 + (i - p) + 1 = p + deg - 2 + (i - p) := by omega
              rw [hs_eq, hseg3 (i - p) (by omega), show p + 1 + (i - p) = i + 1 by omega]

/-! ### 5. Main Export: Canonical Upper-Chain Supergraph for Any Finite Planar Graph -/

/-- Every finite topologically planar graph `G` on at least `3` vertices is a spanning subgraph of
a graph `H` admitting a canonical upper-chain construction (`HasCanonicalUpperChain H B`). -/
theorem exists_canonicalUpperChain_supergraph {V : Type u} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (hcard : 3 ≤ Nat.card V) :
    ∃ (H : SimpleGraph V) (B : List V),
      G ≤ H ∧ B.Nodup ∧ 2 ≤ B.length ∧ HasCanonicalUpperChain H B := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hcard3 : Nat.card V = 3
  · -- On `3` vertices, `G ≤ ⊤` (`K₃`) directly has a 1-step canonical upper-chain construction!
    let e : Fin 3 ≃ V := (Finite.equivFin V).symm.trans (Equiv.cast rfl) |>.symm |> fun _ ↦
      (Finite.equivFinOfCardEq hcard3).symm
    let v0 := e 0; let v1 := e 1; let v2 := e 2
    have h01 : v0 ≠ v1 := e.injective.ne (by decide)
    have h02 : v0 ≠ v2 := e.injective.ne (by decide)
    have h12 : v1 ≠ v2 := e.injective.ne (by decide)
    have hcov : ∀ x : V, x = v0 ∨ x = v1 ∨ x = v2 := fun x ↦ by
      have hx := e.apply_symm_apply x
      generalize hk : e.symm x = k
      rw [hk] at hx
      fin_cases k
      · exact Or.inl hx.symm
      · exact Or.inr (Or.inl hx.symm)
      · exact Or.inr (Or.inr hx.symm)
    let B' : List ({v1}ᶜ : Set V) := [⟨v0, h01⟩, ⟨v2, h12.symm⟩]
    have hbase : HasCanonicalUpperChain ((⊤ : SimpleGraph V).induce ({v1}ᶜ : Set V)) B' :=
      HasCanonicalUpperChain.base (fun h ↦ h02 (congrArg Subtype.val h)) fun x ↦ by
        rcases hcov x.1 with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact (x.2 h).elim
        · exact Or.inr (Subtype.ext h)
    refine ⟨⊤, [v0, v1, v2], le_top, by simp [h01, h02, h12], by simp, ?_⟩
    exact HasCanonicalUpperChain.step v1 (B' := B') 0 1 (by omega) (by simp [B'])
      (by simp [B', Subtype.ext_iff, h02]) hbase
      (fun w hadj ↦ by
        rcases hcov w with rfl | rfl | rfl
        · exact ⟨0, by omega, by omega, by simp [B'], rfl⟩
        · exact (hadj.ne rfl).elim
        · exact ⟨1, by omega, by omega, by simp [B'], rfl⟩)
      (by simp [B'])
  · have hcard4 : 4 ≤ Nat.card V := by omega
    have hK : G.IsKuratowskiPlanar := hplan.isKuratowskiPlanar
    obtain ⟨M, hGM, hMK, hmax⟩ := exists_maximal_isKuratowskiPlanar hK
    have h2M : M.IsVertexConnected 2 :=
      isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK hcard4 hmax
    have hWM : M.IsWagnerPlanar := hMK.isWagnerPlanar
    obtain ⟨H₁, hMH₁, _, h2₁, ⟨M₁⟩⟩ :=
      exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2M hWM
    -- Pick an arbitrary dart `d₁` of the `2`-connected graph `H₁`.
    have hex_edge : ∃ u v : V, H₁.Adj u v := by
      have hconn := ((isVertexConnected_two_iff_card H₁).mp h2₁).2
      have hV2 : 2 ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      have hV3 : 3 ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨z, hz⟩ : ∃ z : V, z ≠ x ∧ z ≠ y := by
        have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_univ]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz⟩
      obtain ⟨p⟩ := (hconn z).preconnected ⟨x, hz.1.symm⟩ ⟨y, hz.2.symm⟩
      cases p with
      | nil => exact (hxy rfl).elim
      | @cons _ w _ hxw _ => exact ⟨x, w.1, hxw⟩
    obtain ⟨u₁, v₁, huv₁⟩ := hex_edge
    let d₁ : H₁.Dart := ⟨(u₁, v₁), huv₁⟩
    obtain ⟨H, MH, d_out, hH₁H, h2H, _, _, _, htri⟩ := exists_nearTriangulation h2₁ M₁ d₁
    obtain ⟨hB3, hBnd, _, _⟩ := outerPathOf_spec h2H MH d_out
    exact ⟨H, outerPathOf h2H MH d_out, hGM.trans (hMH₁.trans hH₁H), hBnd, by omega,
      exists_canonicalUpperChain_of_nearTriangulation h2H MH d_out htri⟩

end

end Papers.arxiv_2108_07441
