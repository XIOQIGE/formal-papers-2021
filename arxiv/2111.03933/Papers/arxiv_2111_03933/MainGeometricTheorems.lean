module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Jiaxi Nie, Jacques
   Verstraëte, Alexandra Wesolek, "On Asymptotic Packing of Geometric Graphs", arXiv:2111.03933,
   https://arxiv.org/abs/2111.03933. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03933.PlanarTheta1Packing

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Theorems 1 and 3: Geometric and Convex Packability of Planar Hamiltonian Graphs

Formalizes Section 1.1 (`thm:GeometricGraphs`, Conjecture 2, `thm:ConvexGeometricGraphs`) and
Section 3 (`sec:geometric`) of Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of
Geometric Graphs*, `arXiv:2111.03933`) under standard Lean axioms:

- **Uniqueness of plane CGG realization (`areConvexIso_of_isPlaneCGG_of_graphIso`)**: Any two plane
  CGG realizations of a Hamiltonian graph on `k ≥ 3` vertices are convex-isomorphic.
- **Theorem 1 (`thm:GeometricGraphs`)**: `geometric_graphs_packable_classification` and
  `geometric_graphs_packable_positive` — for a planar Hamiltonian graph `G`, `P(G)` is not
  geometric-packable unless `G` is isomorphic to `C_3`, `C_4`, `Θ₁`, `Θ₂`, `Θ₃`, or `Θ₄`, and
  `P(G)` is geometric-packable when `G` is `C_3`, `C_4`, or `Θ₁`.
- **Conjecture 2 (`Conjecture1`)**: `Conjecture1` (`Prop`) asserting geometric-packability of
  `P(Θ₂)`, `P(Θ₃)`, and `P(Θ₄)`.
- **Theorem 3 (`thm:ConvexGeometricGraphs`)**: `convex_geometric_graphs_packable_iff` — for a
  Hamiltonian graph `G`, `P*(G)` is geometric-packable if and only if `G ≃g C_3`, proved via the
  3-arm drawing `threeArmPos m` of `K_{3m}`.

## Source correspondence

- Section 1.1 (`thm:GeometricGraphs`, Conjecture 2, `thm:ConvexGeometricGraphs`) and Section 3
  (`sec:geometric`) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Set Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Section 1: Uniqueness of Plane CGG Realizations of Hamiltonian Graphs -/

section PlaneHamiltonianUniqueness

/-- Planarity of CGGs is hereditary under subgraphs on the same vertex set. -/
theorem isPlaneCGG_of_le {k : ℕ} {H G : SimpleGraph (Fin k)}
    (hle : H ≤ G) (hG : IsPlaneCGG G) : IsPlaneCGG H :=
  fun _ _ _ _ huv hxy hne ↦ hG (hle huv) (hle hxy) hne

private lemma exists_adjacent_cross {P : ℕ → Prop} {a b : ℕ}
    (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ j, a ≤ j ∧ j < b ∧ P j ∧ ¬ P (j + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd
  clear hab
  induction d generalizing a with
  | zero => simp only [add_zero] at ha hb; exact absurd ha hb
  | succ d ih =>
    by_cases h1 : P (a + 1)
    · obtain ⟨j, hj1, hj2, hpj, hpj1⟩ :=
        ih h1 (by rw [show a + 1 + d = a + (d + 1) by omega]; exact hb)
      exact ⟨j, by omega, by omega, hpj, hpj1⟩
    · exact ⟨a, le_rfl, by omega, ha, h1⟩

private lemma cyclicLen_finShift_one {k : ℕ} (hk : 3 ≤ k) (x : Fin k) :
    cyclicLen x (finShift 1 x) = 1 := by
  rw [cyclicLen_def]
  have hcw1 : cwDist x (finShift 1 x) = 1 := by
    rw [cwDist_finShift_right, Nat.mod_eq_of_lt (by omega)]
  have hne : x ≠ finShift 1 x := by
    intro h; have := congrArg (cwDist x) h; rw [cwDist_self, hcw1] at this; omega
  have hsum := cwDist_add_cwDist_eq hne
  omega

/-- Every plane CGG on `Fin k` (`k ≥ 3`) that is abstractly isomorphic to `C_k` coincides with the
standard outer cycle `convexCycle k`. -/
theorem eq_convexCycle_of_isPlaneCGG_of_iso {k : ℕ} (hk : 3 ≤ k)
    {C : SimpleGraph (Fin k)} (hplane : IsPlaneCGG C) (iso : C ≃g convexCycle k) :
    C = convexCycle k := by
  classical
  by_contra hne
  have hnot_le : ¬ (C ≤ convexCycle k) := by
    intro hle
    have hsub : C.edgeFinset ⊆ (convexCycle k).edgeFinset := SimpleGraph.edgeFinset_mono hle
    have hcard : (convexCycle k).edgeFinset.card ≤ C.edgeFinset.card := by
      have hbij : C.edgeFinset.card = (convexCycle k).edgeFinset.card := by
        refine Finset.card_bij (fun e _ ↦ Sym2.map iso e) ?_ ?_ ?_
        · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ u v => exact iso.map_rel_iff.mpr he
        · intro _ _ _ _ h; exact Sym2.map.injective iso.injective h
        · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
          refine ⟨Sym2.map iso.symm e, ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ u v => exact iso.symm.map_rel_iff.mpr he
          · induction e using Sym2.ind with | _ u v => simp
      exact hbij.ge
    exact hne (SimpleGraph.edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub hcard))
  obtain ⟨u, v, huv, hnot_ext⟩ : ∃ u v : Fin k, C.Adj u v ∧ ¬ (convexCycle k).Adj u v := by
    by_contra hall; push Not at hall; exact hnot_le fun _ _ h ↦ hall _ _ h
  have huv_ne : u ≠ v := C.ne_of_adj huv
  have hlen_ne1 : cyclicLen u v ≠ 1 := by
    intro h1; exact hnot_ext ((convexCycle_adj_iff k u v).mpr ⟨by omega, huv_ne, h1⟩)
  have hlen_ne0 : cyclicLen u v ≠ 0 := by rwa [ne_eq, cyclicLen_eq_zero_iff]
  have hlen_ge2 : 2 ≤ cyclicLen u v := by omega
  have hcw_uv : 2 ≤ cwDist u v := hlen_ge2.trans (cyclicLen_le_cwDist u v)
  have hcw_vu : 2 ≤ cwDist v u := hlen_ge2.trans (cyclicLen_le_cwDist_swap u v)
  have hiso_adj : (convexCycle k).Adj (iso u) (iso v) := iso.map_rel_iff.mpr huv
  have hiso_len1 : cyclicLen (iso u) (iso v) = 1 :=
    ((convexCycle_adj_iff k (iso u) (iso v)).mp hiso_adj).2.2
  have hiso_dir : iso v = finShift 1 (iso u) ∨ iso u = finShift 1 (iso v) := by
    rw [cyclicLen_def] at hiso_len1
    rcases min_cases (cwDist (iso u) (iso v)) (cwDist (iso v) (iso u)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hiso_len1; left; rw [← hiso_len1, finShift_cwDist]
    · rw [h] at hiso_len1; right; rw [← hiso_len1, finShift_cwDist]
  have hex_eqv : ∃ e : Fin k ≃ Fin k,
      e ⟨0, by omega⟩ = u ∧ e ⟨1, by omega⟩ = v ∧
      ∀ j (hj : j + 1 < k), C.Adj (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
    rcases hiso_dir with hdir | hdir
    · let f : Fin k ≃ Fin k :=
        { toFun := fun j ↦ finShift j.val (iso u)
          invFun := fun y ↦ ⟨cwDist (iso u) y, cwDist_lt _ _⟩
          left_inv := fun j ↦ by
            ext; dsimp only; rw [cwDist_finShift_right, Nat.mod_eq_of_lt j.isLt]
          right_inv := fun y ↦ by dsimp only; exact finShift_cwDist _ _ }
      refine ⟨f.trans iso.symm.toEquiv, by simp [f], by simp [f, ← hdir], fun j hj ↦ ?_⟩
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
      rw [← iso.map_rel_iff, iso.apply_symm_apply, iso.apply_symm_apply]
      dsimp only [f]
      rw [convexCycle_adj_iff]
      have hstep : finShift (j + 1) (iso u) = finShift 1 (finShift j (iso u)) := by
        rw [finShift_add, Nat.add_comm]
      have hlen1 := cyclicLen_finShift_one hk (finShift j (iso u))
      rw [← hstep] at hlen1
      exact ⟨by omega, cyclicLen_pos_iff.mp
        (by change 0 < cyclicLen (finShift j (iso u)) (finShift (j + 1) (iso u))
            rw [hlen1]; omega), hlen1⟩
    · let f : Fin k ≃ Fin k :=
        { toFun := fun j ↦ finShift (k - j.val) (iso u)
          invFun := fun y ↦ ⟨cwDist y (iso u), cwDist_lt _ _⟩
          left_inv := fun j ↦ by
            ext; dsimp only
            by_cases hj0 : j.val = 0
            · simp [hj0, finShift_self]
            · have hpos : 0 < k - j.val := by omega
              have hlt : k - j.val < k := by omega
              have hne_s : finShift (k - j.val) (iso u) ≠ iso u := by
                intro h; have := congrArg (cwDist (iso u)) h
                rw [cwDist_finShift_right, Nat.mod_eq_of_lt hlt, cwDist_self] at this; omega
              have hsum := cwDist_add_cwDist_eq hne_s.symm
              rw [cwDist_finShift_right, Nat.mod_eq_of_lt hlt] at hsum; omega
          right_inv := fun y ↦ by
            dsimp only
            by_cases hy : y = iso u
            · subst hy; simp [finShift_self]
            · have hpos : 0 < cwDist y (iso u) := cwDist_pos_iff.mpr hy
              have hsum := cwDist_add_cwDist_eq (Ne.symm hy)
              rw [show k - cwDist y (iso u) = cwDist (iso u) y by omega, finShift_cwDist] }
      refine ⟨f.trans iso.symm.toEquiv, by simp [f, finShift_self], ?_, fun j hj ↦ ?_⟩
      · simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
        change iso.symm (finShift (k - 1) (iso u)) = v
        rw [hdir, finShift_add, show 1 + (k - 1) = k by omega, finShift_self, iso.symm_apply_apply]
      · simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
        rw [← iso.map_rel_iff, iso.apply_symm_apply, iso.apply_symm_apply]
        dsimp only [f]
        rw [convexCycle_adj_iff]
        have hstep : finShift (k - j) (iso u) = finShift 1 (finShift (k - (j + 1)) (iso u)) := by
          rw [finShift_add]; congr 1; omega
        have hlen1 := cyclicLen_finShift_one hk (finShift (k - (j + 1)) (iso u))
        rw [← hstep, cyclicLen_comm] at hlen1
        exact ⟨by omega, cyclicLen_pos_iff.mp
          (by change 0 < cyclicLen (finShift (k - j) (iso u)) (finShift (k - (j + 1)) (iso u))
              rw [hlen1]; omega), hlen1⟩
  obtain ⟨e, he0, he1, headj⟩ := hex_eqv
  have harc1 : InOpenCwArc u v (finShift 1 u) := by
    have hcw : cwDist u (finShift 1 u) = 1 := by
      rw [cwDist_finShift_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  have harc2 : InOpenCwArc v u (finShift 1 v) := by
    have hcw : cwDist v (finShift 1 v) = 1 := by
      rw [cwDist_finShift_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  obtain ⟨j₁, hj₁⟩ := e.surjective (finShift 1 u)
  obtain ⟨j₂, hj₂⟩ := e.surjective (finShift 1 v)
  have hj₁_ge2 : 2 ≤ j₁.val := by
    by_contra hlt; interval_cases h : j₁.val
    · have : j₁ = ⟨0, by omega⟩ := Fin.ext h
      exact inOpenCwArc_ne_left harc1 (hj₁.symm.trans (this ▸ he0))
    · have : j₁ = ⟨1, by omega⟩ := Fin.ext h
      exact inOpenCwArc_ne_right harc1 (hj₁.symm.trans (this ▸ he1))
  have hj₂_ge2 : 2 ≤ j₂.val := by
    by_contra hlt; interval_cases h : j₂.val
    · have : j₂ = ⟨0, by omega⟩ := Fin.ext h
      exact inOpenCwArc_ne_right harc2 (hj₂.symm.trans (this ▸ he0))
    · have : j₂ = ⟨1, by omega⟩ := Fin.ext h
      exact inOpenCwArc_ne_left harc2 (hj₂.symm.trans (this ▸ he1))
  have hpart_arc : ∀ j (hjk : j < k), 2 ≤ j →
      InOpenCwArc u v (e ⟨j, hjk⟩) ∨ InOpenCwArc v u (e ⟨j, hjk⟩) := by
    intro j hjk hj2
    have hne_u : e ⟨j, hjk⟩ ≠ u := by
      intro h; have := e.injective (h.trans he0.symm); simp [Fin.ext_iff] at this; omega
    have hne_v : e ⟨j, hjk⟩ ≠ v := by
      intro h; have := e.injective (h.trans he1.symm); simp [Fin.ext_iff] at this; omega
    have hsum1 := cwDist_add_cwDist_eq huv_ne
    have hsum2 := cwDist_add_cwDist_eq hne_u
    have hsum3 := cwDist_add_cwDist_eq hne_v
    have hp1 : 0 < cwDist u (e ⟨j, hjk⟩) := cwDist_pos_iff.mpr hne_u.symm
    have hp2 : 0 < cwDist v (e ⟨j, hjk⟩) := cwDist_pos_iff.mpr hne_v.symm
    have hp3 : 0 < cwDist (e ⟨j, hjk⟩) u := cwDist_pos_iff.mpr hne_u
    by_cases hlt : cwDist u (e ⟨j, hjk⟩) < cwDist u v
    · exact Or.inl ⟨hp1, hlt⟩
    · have hne_cw : cwDist u (e ⟨j, hjk⟩) ≠ cwDist u v := fun h ↦
        hne_v (cwDist_eq_cwDist_iff.mp h)
      have hgt : cwDist u v < cwDist u (e ⟨j, hjk⟩) := by omega
      have htri := cwDist_add_cwDist_of_le (u := u) (v := e ⟨j, hjk⟩) (x := v) (le_of_lt hgt)
      exact Or.inr ⟨hp2, show cwDist v (e ⟨j, hjk⟩) < cwDist v u by omega⟩
  let P : ℕ → Prop := fun j ↦ if hjk : j < k then InOpenCwArc u v (e ⟨j, hjk⟩) else False
  have hp_j1 : P j₁.val := by
    simp only [P, j₁.isLt, ↓reduceDIte, hj₁]; exact harc1
  have hnp_j2 : ¬ P j₂.val := by
    simp only [P, j₂.isLt, ↓reduceDIte, hj₂]
    intro h
    have hne1 := inOpenCwArc_ne_left h
    have hne2 := inOpenCwArc_ne_right h
    have hs1 := cwDist_add_cwDist_eq huv_ne
    have hs2 := cwDist_add_cwDist_eq hne1.symm
    have hs3 := cwDist_add_cwDist_eq hne2.symm
    have htri := cwDist_add_cwDist_of_le (le_of_lt h.2)
    have hpos3 : 0 < cwDist (finShift 1 v) u := cwDist_pos_iff.mpr hne1
    have h2' := harc2.2
    omega
  rcases Nat.lt_or_gt_of_ne (show j₁.val ≠ j₂.val by
      intro h; have := Fin.ext h; subst this; exact hnp_j2 hp_j1) with hlt | hlt
  · obtain ⟨j, hj_ge, hj_lt, hpj, hnpj1⟩ := exists_adjacent_cross (le_of_lt hlt) hp_j1 hnp_j2
    have hjk : j < k := lt_trans hj_lt j₂.isLt
    have hj1k : j + 1 < k := lt_of_le_of_lt hj_lt j₂.isLt
    dsimp [P] at hpj hnpj1; split_ifs at hpj hnpj1
    have harc_j1 : InOpenCwArc v u (e ⟨j + 1, hj1k⟩) :=
      (hpart_arc (j + 1) hj1k (by omega)).resolve_left hnpj1
    exact hplane huv (headj j hj1k) (Or.inl ⟨hpj, harc_j1⟩)
  · obtain ⟨j, hj_ge, hj_lt, hnpj, hpj1⟩ :=
      exists_adjacent_cross (P := fun r ↦ ¬ P r) (le_of_lt hlt) hnp_j2 (not_not.mpr hp_j1)
    rw [not_not] at hpj1
    have hjk : j < k := lt_trans hj_lt j₁.isLt
    have hj1k : j + 1 < k := lt_of_le_of_lt hj_lt j₁.isLt
    dsimp [P] at hnpj hpj1; split_ifs at hnpj hpj1
    have harc_j : InOpenCwArc v u (e ⟨j, hjk⟩) :=
      (hpart_arc j hjk (by omega)).resolve_left hnpj
    exact hplane huv (headj j hj1k) (Or.inr ⟨hpj1, harc_j⟩)

private lemma cyclicLen_triangle {k : ℕ} (x y z : Fin k) :
    cyclicLen x z ≤ cyclicLen x y + cyclicLen y z := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hyz : y = z
  · subst hyz; simp
  by_cases hxz : x = z
  · subst hxz; simp
  rw [cyclicLen_def, cyclicLen_def, cyclicLen_def]
  have h1 := cwDist_add_cwDist_eq hxy
  have h2 := cwDist_add_cwDist_eq hyz
  have h3 := cwDist_add_cwDist_eq hxz
  by_cases hle1 : cwDist x y ≤ cwDist x z
  · have htri := cwDist_add_cwDist_of_le hle1
    rcases min_cases (cwDist x y) (cwDist y x) with ⟨m1, _⟩ | ⟨m1, _⟩ <;>
    rcases min_cases (cwDist y z) (cwDist z y) with ⟨m2, _⟩ | ⟨m2, _⟩ <;>
    rcases min_cases (cwDist x z) (cwDist z x) with ⟨m3, _⟩ | ⟨m3, _⟩ <;> omega
  · have hle2 : cwDist x z ≤ cwDist x y := by omega
    have htri := cwDist_add_cwDist_of_le hle2
    rcases min_cases (cwDist x y) (cwDist y x) with ⟨m1, _⟩ | ⟨m1, _⟩ <;>
    rcases min_cases (cwDist y z) (cwDist z y) with ⟨m2, _⟩ | ⟨m2, _⟩ <;>
    rcases min_cases (cwDist x z) (cwDist z x) with ⟨m3, _⟩ | ⟨m3, _⟩ <;> omega

/-- Every automorphism of the outer cycle `convexCycle k` (`k ≥ 3`) preserves `cyclicLen`. -/
theorem cyclicLen_eq_of_convexCycle_iso {k : ℕ} (hk : 3 ≤ k)
    (e : convexCycle k ≃g convexCycle k) (x y : Fin k) :
    cyclicLen (e x) (e y) = cyclicLen x y := by
  have hle : ∀ (f : convexCycle k ≃g convexCycle k) (d : ℕ) (a b : Fin k),
      cwDist a b ≤ d → cyclicLen (f a) (f b) ≤ d := by
    intro f d
    induction d with
    | zero =>
      intro a b h
      have hab : a = b := cwDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      subst hab; simp
    | succ d ih =>
      intro a b h
      by_cases hd : cwDist a b ≤ d
      · exact (ih a b hd).trans (Nat.le_succ d)
      · have heq : cwDist a b = d + 1 := by omega
        let a' := finShift 1 a
        have ha'_dist : cwDist a' b = d := by
          dsimp only [a']
          have h1 : cwDist a (finShift 1 a) = 1 := by
            rw [cwDist_finShift_right, Nat.mod_eq_of_lt (by omega)]
          have htri := cwDist_add_cwDist_of_le (u := a) (v := b) (x := finShift 1 a)
            (by rw [h1, heq]; omega)
          omega
        have hlen1 : cyclicLen a a' = 1 := cyclicLen_finShift_one hk a
        have hne_aa' : a ≠ a' := cyclicLen_pos_iff.mp (by rw [hlen1]; omega)
        have hadj : (convexCycle k).Adj a a' :=
          (convexCycle_adj_iff k a a').mpr ⟨by omega, hne_aa', hlen1⟩
        have hfadj : cyclicLen (f a) (f a') = 1 :=
          ((convexCycle_adj_iff k (f a) (f a')).mp (f.map_rel_iff.mpr hadj)).2.2
        have htri := cyclicLen_triangle (f a) (f a') (f b)
        have ih_b := ih a' b (le_of_eq ha'_dist)
        omega
  have h1 : cyclicLen (e x) (e y) ≤ cyclicLen x y := by
    rcases min_cases (cwDist x y) (cwDist y x) with ⟨h, _⟩ | ⟨h, _⟩
    · calc cyclicLen (e x) (e y) ≤ cwDist x y := hle e _ x y le_rfl
        _ = cyclicLen x y := by rw [cyclicLen_def, h]
    · calc cyclicLen (e x) (e y) = cyclicLen (e y) (e x) := cyclicLen_comm _ _
        _ ≤ cwDist y x := hle e _ y x le_rfl
        _ = cyclicLen x y := by rw [cyclicLen_def, h]
  have h2 : cyclicLen x y ≤ cyclicLen (e x) (e y) := by
    have h := hle e.symm (cyclicLen (e x) (e y))
    rcases min_cases (cwDist (e x) (e y)) (cwDist (e y) (e x)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · have h' := h (e x) (e y) (by rw [cyclicLen_def]; omega)
      simp only [RelIso.symm_apply_apply] at h'; exact h'
    · have h' := h (e y) (e x) (by rw [cyclicLen_def]; omega)
      simp only [RelIso.symm_apply_apply] at h'; rwa [cyclicLen_comm] at h'
  exact le_antisymm h1 h2

/-- Any two plane CGG realizations of a Hamiltonian graph on `k ≥ 3` vertices are
convex-isomorphic. -/
theorem areConvexIso_of_isPlaneCGG_of_graphIso {k : ℕ} (hk : 3 ≤ k)
    {G₁ G₂ : SimpleGraph (Fin k)} (h1 : IsPlaneCGG G₁) (h2 : IsPlaneCGG G₂)
    (hham : ∃ σ : Fin k ≃ Fin k, convexCycle k ≤ G₁.comap σ) (iso : G₁ ≃g G₂) :
    AreConvexIso G₁ G₂ := by
  obtain ⟨σ, hσ⟩ := hham
  let C₁ : SimpleGraph (Fin k) := (convexCycle k).map σ.toEmbedding
  have hC₁_le : C₁ ≤ G₁ := by
    intro u v huv
    rcases (SimpleGraph.map_adj (f := σ.toEmbedding) (G := convexCycle k) u v).mp huv with
      ⟨a, b, hab, rfl, rfl⟩
    exact hσ hab
  have hC₁_iso : C₁ ≃g convexCycle k := (SimpleGraph.Iso.map σ (convexCycle k)).symm
  have hC₁_eq : C₁ = convexCycle k :=
    eq_convexCycle_of_isPlaneCGG_of_iso hk (isPlaneCGG_of_le hC₁_le h1) hC₁_iso
  have hcyc1 : convexCycle k ≤ G₁ := hC₁_eq ▸ hC₁_le
  let C₂ : SimpleGraph (Fin k) := (convexCycle k).map iso.toEquiv.toEmbedding
  have hC₂_le : C₂ ≤ G₂ := by
    intro u v huv
    rcases (SimpleGraph.map_adj (f := iso.toEquiv.toEmbedding) (G := convexCycle k) u v).mp huv
      with ⟨a, b, hab, rfl, rfl⟩
    exact iso.map_rel_iff.mpr (hcyc1 hab)
  have hC₂_iso : C₂ ≃g convexCycle k := (SimpleGraph.Iso.map iso.toEquiv (convexCycle k)).symm
  have hC₂_eq : C₂ = convexCycle k :=
    eq_convexCycle_of_isPlaneCGG_of_iso hk (isPlaneCGG_of_le hC₂_le h2) hC₂_iso
  let e_cyc : convexCycle k ≃g convexCycle k :=
    { toEquiv := iso.toEquiv
      map_rel_iff' := by
        intro a b; constructor
        · intro hab
          have hmem : C₂.Adj (iso a) (iso b) := by rw [hC₂_eq]; exact hab
          rcases (SimpleGraph.map_adj (f := iso.toEquiv.toEmbedding) (G := convexCycle k)
            (iso a) (iso b)).mp hmem with ⟨a', b', hab', ha', hb'⟩
          rw [iso.toEquiv.injective ha', iso.toEquiv.injective hb'] at hab'; exact hab'
        · intro hab
          rw [← hC₂_eq]
          exact (SimpleGraph.map_adj (f := iso.toEquiv.toEmbedding) (G := convexCycle k)
            (iso a) (iso b)).mpr ⟨a, b, hab, rfl, rfl⟩ }
  have hcyc_len := cyclicLen_eq_of_convexCycle_iso hk e_cyc
  exact ⟨⟨iso.toEquiv, fun x y ↦ hcyc_len x y, iso.map_rel_iff'⟩⟩

/-- Every convex isomorphism on `k ≥ 3` vertices preserves cyclic order up to reflection. -/
theorem isCyclicMono_of_convexIso {k : ℕ} (hk : 3 ≤ k)
    {G₁ G₂ : SimpleGraph (Fin k)} (ψ : ConvexIso G₁ G₂) :
    IsCyclicMono ψ.toEquiv := by
  have hcw_of_step1 : ∀ (f : Fin k ≃ Fin k),
      (∀ a b, cyclicLen (f a) (f b) = cyclicLen a b) →
      f ⟨1, by omega⟩ = finShift 1 (f ⟨0, by omega⟩) → IsCyclicCw f := by
    intro f hlen hstep1
    have hformula : ∀ j (hjk : j < k), f ⟨j, hjk⟩ = finShift j (f ⟨0, by omega⟩) := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hjk
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        rcases eq_or_ne j 1 with rfl | hj1
        · simpa using hstep1
        · let m := j - 1
          have hm_lt : m < j := by omega
          have hm_prev : m - 1 < k := by omega
          have hm_cur : m < k := by omega
          have hprev := ih (m - 1) (by omega) hm_prev
          have hcur := ih m hm_lt hm_cur
          have hj_eq : m + 1 = j := by omega
          have hlen_step : cyclicLen (f ⟨m, hm_cur⟩) (f ⟨j, hjk⟩) = 1 := by
            rw [hlen, cyclicLen_def]
            have hcw1 : cwDist (⟨m, hm_cur⟩ : Fin k) ⟨j, hjk⟩ = 1 := by
              rw [cwDist_of_le (by simp; omega)]; simp; omega
            have hsum := cwDist_add_cwDist_eq (show (⟨m, hm_cur⟩ : Fin k) ≠ ⟨j, hjk⟩ by
              simp [Fin.ext_iff]; omega)
            omega
          have hdir : f ⟨j, hjk⟩ = finShift 1 (f ⟨m, hm_cur⟩) ∨
              f ⟨m, hm_cur⟩ = finShift 1 (f ⟨j, hjk⟩) := by
            rw [cyclicLen_def] at hlen_step
            rcases min_cases (cwDist (f ⟨m, hm_cur⟩) (f ⟨j, hjk⟩))
              (cwDist (f ⟨j, hjk⟩) (f ⟨m, hm_cur⟩)) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h] at hlen_step; left
              conv_rhs => arg 1; rw [← hlen_step]
              exact (finShift_cwDist _ _).symm
            · rw [h] at hlen_step; right
              conv_rhs => arg 1; rw [← hlen_step]
              exact (finShift_cwDist _ _).symm
          rcases hdir with hfwd | hbwd
          · rw [hfwd, hcur, finShift_add, show m + 1 = j by omega]
          · exfalso
            have hcw_back : f ⟨j, hjk⟩ = f ⟨m - 1, hm_prev⟩ := by
              rw [hprev]; apply (finShift_injective 1)
              rw [← hbwd, hcur, finShift_add, show m - 1 + 1 = m by omega]
            have := f.injective hcw_back; simp [Fin.ext_iff] at this; omega
    have hshift_eq : (f : Fin k → Fin k) = finShift (f ⟨0, by omega⟩).val := by
      ext j; rw [hformula j.val j.isLt]; simp [finShift_def, Nat.add_comm]
    rw [hshift_eq]
    exact ⟨finShift_injective _, fun i j m h ↦ (inOpenCwArc_finShift _ i m j).mpr h⟩
  have hlen01 : cyclicLen (ψ.toEquiv ⟨0, by omega⟩) (ψ.toEquiv ⟨1, by omega⟩) = 1 := by
    rw [ψ.map_cyclicLen, cyclicLen_def]
    have hcw1 : cwDist (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ = 1 := by
      rw [cwDist_of_le (by simp)]; simp
    have hsum := cwDist_add_cwDist_eq (show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
      simp [Fin.ext_iff])
    omega
  have hdir01 : ψ.toEquiv ⟨1, by omega⟩ = finShift 1 (ψ.toEquiv ⟨0, by omega⟩) ∨
      ψ.toEquiv ⟨0, by omega⟩ = finShift 1 (ψ.toEquiv ⟨1, by omega⟩) := by
    rw [cyclicLen_def] at hlen01
    rcases min_cases (cwDist (ψ.toEquiv ⟨0, by omega⟩) (ψ.toEquiv ⟨1, by omega⟩))
      (cwDist (ψ.toEquiv ⟨1, by omega⟩) (ψ.toEquiv ⟨0, by omega⟩)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hlen01; left; conv_rhs => arg 1; rw [← hlen01]
      exact (finShift_cwDist _ _).symm
    · rw [h] at hlen01; right; conv_rhs => arg 1; rw [← hlen01]
      exact (finShift_cwDist _ _).symm
  rcases hdir01 with hfwd | hbwd
  · exact Or.inl (hcw_of_step1 ψ.toEquiv ψ.map_cyclicLen hfwd)
  · right
    let f : Fin k ≃ Fin k := (finReflectEquiv k).trans ψ.toEquiv
    have hf_len : ∀ a b, cyclicLen (f a) (f b) = cyclicLen a b := fun a b ↦ by
      simp [f, ψ.map_cyclicLen, cyclicLen_finReflect]
    have hf0 : f ⟨0, by omega⟩ = ψ.toEquiv ⟨0, by omega⟩ := by
      simp [f, finReflect_def]
    have hf1 : f ⟨1, by omega⟩ = ψ.toEquiv ⟨k - 1, by omega⟩ := by
      have hmod : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      simp [f, finReflect_def, hmod]
    have hlen_0_km1 : cyclicLen (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) = 1 := by
      rw [hf_len, cyclicLen_def]
      have hcw1 : cwDist (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ = 1 := by
        rw [cwDist_of_le (by simp)]; simp
      have hsum := cwDist_add_cwDist_eq (show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
        simp [Fin.ext_iff])
      omega
    have hdir_f : f ⟨1, by omega⟩ = finShift 1 (f ⟨0, by omega⟩) ∨
        f ⟨0, by omega⟩ = finShift 1 (f ⟨1, by omega⟩) := by
      rw [cyclicLen_def] at hlen_0_km1
      rcases min_cases (cwDist (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
        (cwDist (f ⟨1, by omega⟩) (f ⟨0, by omega⟩)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hlen_0_km1; left; conv_rhs => arg 1; rw [← hlen_0_km1]
        exact (finShift_cwDist _ _).symm
      · rw [h] at hlen_0_km1; right; conv_rhs => arg 1; rw [← hlen_0_km1]
        exact (finShift_cwDist _ _).symm
    rcases hdir_f with hfwd' | hbwd'
    · exact hcw_of_step1 f hf_len hfwd'
    · exfalso
      have heq_1 : ψ.toEquiv ⟨1, by omega⟩ = f ⟨1, by omega⟩ := by
        apply (finShift_injective 1); rw [← hbwd, ← hbwd', hf0]
      rw [hf1] at heq_1
      have := ψ.toEquiv.injective heq_1; simp [Fin.ext_iff] at this; omega

end PlaneHamiltonianUniqueness

/-! ### Section 2: Bridge from Geometric Packability of `P(G)` to Convex-Packability -/

section GeometricToConvexBridge

private lemma isPlaneCGG_of_parabolic_embedding_isPlane {k n : ℕ}
    {φ : Fin k → Fin n} (hφ : StrictMono φ) {G' : SimpleGraph (Fin k)}
    (hplane : (⟨parabolicPos n ∘ φ,
      (inGeneralPosition_parabolicPos n).comp_injective hφ.injective, G'⟩ :
        GeometricGraph k).IsPlane) :
    IsPlaneCGG G' := by
  intro u v x y huv hxy hcross
  have huv_ne : u ≠ v := G'.ne_of_adj huv
  have hxy_ne : x ≠ y := G'.ne_of_adj hxy
  have hne_edge : s(u, v) ≠ s(x, y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact cyclicCrosses_ne_fst_fst hcross rfl
    · exact cyclicCrosses_ne_fst_snd hcross rfl
  have hux : u ≠ x := cyclicCrosses_ne_fst_fst hcross
  have huy : u ≠ y := cyclicCrosses_ne_fst_snd hcross
  have hvx : v ≠ x := cyclicCrosses_ne_snd_fst hcross
  have hvy : v ≠ y := cyclicCrosses_ne_snd_snd hcross
  have haff : ∀ {a b c : Fin k}, a ≠ b → a ≠ c → b ≠ c →
      AffineIndependent ℝ
        ![(parabolicPos n ∘ φ) a, (parabolicPos n ∘ φ) b, (parabolicPos n ∘ φ) c] := by
    intro a b c hab hac hbc
    rw [← EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent]
    exact planarCross_ne_zero_of_inGeneralPosition
      ((inGeneralPosition_parabolicPos n).comp_injective hφ.injective) hab hac hbc
  have hgp4 := inGeneralPosition_fin_four_of_affineIndependent
    (haff huv_ne hux hvx) (haff huv_ne huy hvy)
    (haff hux huy hxy_ne) (haff hvx hvy hxy_ne)
  have hnot_cross : ¬ SegmentsCross (parabolicPos n (φ u)) (parabolicPos n (φ v))
      (parabolicPos n (φ x)) (parabolicPos n (φ y)) :=
    hplane huv hxy hne_edge
  have hside_neg : ∀ {a b c d : Fin k}, a ≠ b → c ≠ d → CyclicCrosses a b c d →
      EuclideanGeometry.planarCross ((parabolicPos n ∘ φ) b - (parabolicPos n ∘ φ) a)
        ((parabolicPos n ∘ φ) c - (parabolicPos n ∘ φ) a) *
      EuclideanGeometry.planarCross ((parabolicPos n ∘ φ) b - (parabolicPos n ∘ φ) a)
        ((parabolicPos n ∘ φ) d - (parabolicPos n ∘ φ) a) < 0 := by
    intro a b c d hab hcd hcr
    have hac : a ≠ c := cyclicCrosses_ne_fst_fst hcr
    have had : a ≠ d := cyclicCrosses_ne_fst_snd hcr
    have hbc : b ≠ c := cyclicCrosses_ne_snd_fst hcr
    have hbd : b ≠ d := cyclicCrosses_ne_snd_snd hcr
    have hpc : ∀ p q r : Fin k,
        EuclideanGeometry.planarCross ((parabolicPos n ∘ φ) q - (parabolicPos n ∘ φ) p)
          ((parabolicPos n ∘ φ) r - (parabolicPos n ∘ φ) p) =
        (((φ q).val : ℝ) - ((φ p).val : ℝ)) * (((φ r).val : ℝ) - ((φ q).val : ℝ)) *
          (((φ p).val : ℝ) - ((φ r).val : ℝ)) := by
      intro p q r; rw [EuclideanGeometry.planarCross_def]
      simp only [Function.comp_apply, PiLp.sub_apply, parabolicPos_apply_zero,
        parabolicPos_apply_one]; ring
    rw [hpc a b c, hpc a b d]
    set px := (((φ c).val : ℝ) - ((φ b).val : ℝ)) * (((φ a).val : ℝ) - ((φ c).val : ℝ))
    set py := (((φ d).val : ℝ) - ((φ b).val : ℝ)) * (((φ a).val : ℝ) - ((φ d).val : ℝ))
    have hbtw : ∀ z : Fin k, ((a < z ∧ z < b) ∨ (b < z ∧ z < a)) ↔
        0 < (((φ z).val : ℝ) - ((φ b).val : ℝ)) * (((φ a).val : ℝ) - ((φ z).val : ℝ)) := by
      intro z
      have h1 : a < z ↔ ((φ a).val : ℝ) < ((φ z).val : ℝ) := by
        rw [← hφ.lt_iff_lt, Fin.lt_def, Nat.cast_lt]
      have h2 : z < b ↔ ((φ z).val : ℝ) < ((φ b).val : ℝ) := by
        rw [← hφ.lt_iff_lt, Fin.lt_def, Nat.cast_lt]
      have h3 : b < z ↔ ((φ b).val : ℝ) < ((φ z).val : ℝ) := by
        rw [← hφ.lt_iff_lt, Fin.lt_def, Nat.cast_lt]
      have h4 : z < a ↔ ((φ z).val : ℝ) < ((φ a).val : ℝ) := by
        rw [← hφ.lt_iff_lt, Fin.lt_def, Nat.cast_lt]
      rw [h1, h2, h3, h4]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact mul_pos (by linarith) (by linarith)
      · intro hp; rcases mul_pos_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    have hxor : ((a < c ∧ c < b) ∨ (b < c ∧ c < a)) ↔
        ¬ ((a < d ∧ d < b) ∨ (b < d ∧ d < a)) := by
      rw [CyclicCrosses_def] at hcr
      rw [inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt] at hcr
      have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne had
      have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hbd
      simp only [Fin.lt_def] at hcr ⊢; omega
    have hpxy : px * py < 0 := by
      have hiff : 0 < px ↔ ¬ (0 < py) := (hbtw c).symm.trans (hxor.trans (not_congr (hbtw d)))
      have hpy_ne : py ≠ 0 := by
        dsimp [py]; exact mul_ne_zero
          (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (hφ.injective.ne hbd.symm))))
          (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (hφ.injective.ne had))))
      rcases lt_or_gt_of_ne hpy_ne with hpy_neg | hpy_pos
      · have hpx_pos : 0 < px := hiff.mpr (not_lt_of_gt hpy_neg)
        nlinarith
      · have hpx_neg : px < 0 := lt_of_not_ge fun h ↦ by
          have hpx_ne : px ≠ 0 := by
            dsimp [px]
            have h1 := (Nat.cast_injective (R := ℝ)).ne
              (Fin.val_ne_of_ne (hφ.injective.ne hbc.symm))
            have h2 := (Nat.cast_injective (R := ℝ)).ne
              (Fin.val_ne_of_ne (hφ.injective.ne hac))
            exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
          exact hiff.mp (lt_of_le_of_ne h hpx_ne.symm) hpy_pos
        nlinarith
    have hba_sq : 0 < (((φ b).val : ℝ) - ((φ a).val : ℝ)) ^ 2 := sq_pos_of_ne_zero
      (sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne
        (Fin.val_ne_of_ne (hφ.injective.ne hab.symm))))
    have hprod :
        ((((φ b).val : ℝ) - ((φ a).val : ℝ)) * (((φ c).val : ℝ) - ((φ b).val : ℝ)) *
          (((φ a).val : ℝ) - ((φ c).val : ℝ))) *
        ((((φ b).val : ℝ) - ((φ a).val : ℝ)) * (((φ d).val : ℝ) - ((φ b).val : ℝ)) *
          (((φ a).val : ℝ) - ((φ d).val : ℝ))) =
        (((φ b).val : ℝ) - ((φ a).val : ℝ)) ^ 2 * (px * py) := by
      dsimp [px, py]; ring
    rw [hprod]; nlinarith
  exact hnot_cross ((segmentsCross_iff_planarCross_neg hgp4).mpr
    ⟨hside_neg huv_ne hxy_ne hcross,
     hside_neg hxy_ne huv_ne ((cyclicCrosses_symm u v x y).mp hcross)⟩)

/-- If a planar Hamiltonian graph `G` has a plane CGG realization `G₀` and `P(G)` is
geometric-packable, then `G₀` is convex-packable. -/
theorem isConvexPackable_of_isGeometricPackable_planeDrawings {k e : ℕ} (hk : 3 ≤ k)
    {G G₀ : SimpleGraph (Fin k)} (hplane₀ : IsPlaneCGG G₀)
    (hham₀ : ∃ σ : Fin k ≃ Fin k, convexCycle k ≤ G₀.comap σ) (iso₀ : G₀ ≃g G)
    (hpack : IsGeometricPackable (planeDrawings G) e) :
    IsConvexPackable G₀ := by
  classical
  let H : ∀ n : ℕ, GeometricGraph n :=
    fun n ↦ GeometricGraph.complete (parabolicPos n) (inGeneralPosition_parabolicPos n)
  obtain ⟨he_all, he_pos, hlim⟩ := hpack H (fun _ ↦ rfl)
  have hD0 : (⟨parabolicPos k, inGeneralPosition_parabolicPos k, G₀⟩ :
      GeometricGraph k) ∈ planeDrawings G :=
    ⟨(cgg_mem_planeConvexDrawings_of_isPlaneCGG hplane₀).1, ⟨iso₀⟩⟩
  have he_eq : cggEdgeCount G₀ = e := he_all _ hD0
  have hle_num : ∀ n : ℕ,
      geometricPackingNum (H n) (planeDrawings G) ≤ cggPackingNum G₀ n := by
    intro n
    apply csSup_le ⟨0, isGeometricPackingSize_zero _ _⟩
    rintro s ⟨c, hmem, hdisj⟩
    have hcopy : ∀ i : Fin s, ∃ ci : CGGCopy G₀ n, ci.edgeFinset = (c i).edgeFinset := by
      intro i
      obtain ⟨D, hD, hcong⟩ := hmem i
      have hS_plane : (c i).toGeometricGraph.IsPlane := hcong.isPlane_iff.mpr hD.1
      obtain ⟨iso_cD⟩ := hcong.nonempty_iso
      obtain ⟨iso_DG⟩ := hD.2
      let S_img : Finset (Fin n) := Finset.univ.image (c i).emb
      have hS_card : S_img.card = k := by
        rw [Finset.card_image_of_injective _ (c i).emb.injective, Finset.card_fin]
      have ordIso : Fin k ≃o S_img := S_img.orderIsoOfFin hS_card
      let φ : Fin k → Fin n := fun x ↦ (ordIso x).1
      have hφ_mono : StrictMono φ := fun a b hab ↦ ordIso.lt_iff_lt.mpr hab
      have hmem_emb : ∀ x : Fin k, ∃ y : Fin k, (c i).emb y = φ x := fun x ↦ by
        rcases Finset.mem_image.mp (ordIso x).2 with ⟨y, _, hy⟩; exact ⟨y, hy⟩
      let τ_fun : Fin k → Fin k := fun x ↦ Classical.choose (hmem_emb x)
      have hτ_spec : ∀ x : Fin k, (c i).emb (τ_fun x) = φ x := fun x ↦
        Classical.choose_spec (hmem_emb x)
      have hτ_inj : Function.Injective τ_fun := fun a b hab ↦
        hφ_mono.injective (by rw [← hτ_spec a, ← hτ_spec b, hab])
      let τ : Fin k ≃ Fin k := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      let G' : SimpleGraph (Fin k) := (c i).graph.comap τ
      have hG'_plane_geom : (⟨parabolicPos n ∘ φ,
          (inGeneralPosition_parabolicPos n).comp_injective hφ_mono.injective, G'⟩ :
            GeometricGraph k).IsPlane := by
        intro u v x y huv hxy hne
        have huv' : (c i).graph.Adj (τ u) (τ v) := huv
        have hxy' : (c i).graph.Adj (τ x) (τ y) := hxy
        have hne' : s(τ u, τ v) ≠ s(τ x, τ y) := fun h ↦
          hne (Sym2.map.injective τ.injective (by simpa using h))
        have hp_eq : ∀ z : Fin k, (parabolicPos n ∘ φ) z = (c i).toGeometricGraph.pos (τ z) :=
          fun z ↦ congrArg (parabolicPos n) (hτ_spec z).symm
        change ¬ SegmentsCross ((parabolicPos n ∘ φ) u) ((parabolicPos n ∘ φ) v)
          ((parabolicPos n ∘ φ) x) ((parabolicPos n ∘ φ) y)
        rw [hp_eq u, hp_eq v, hp_eq x, hp_eq y]
        exact hS_plane huv' hxy' hne'
      have hG'_plane : IsPlaneCGG G' :=
        isPlaneCGG_of_parabolic_embedding_isPlane hφ_mono hG'_plane_geom
      have iso_G'_c : G' ≃g (c i).graph :=
        { toEquiv := τ
          map_rel_iff' := Iff.rfl }
      have iso_G0_G' : G₀ ≃g G' :=
        iso₀.trans (iso_DG.symm.trans (iso_cD.symm.trans iso_G'_c.symm))
      obtain ⟨ψ⟩ := areConvexIso_of_isPlaneCGG_of_graphIso hk hplane₀ hG'_plane hham₀ iso_G0_G'
      have hmono_copy : IsCyclicMono (φ ∘ ψ.toEquiv) := by
        rcases isCyclicMono_of_convexIso hk ψ with hcw | hrefl
        · exact Or.inl ((StrictMono.isCyclicCw hφ_mono).comp hcw)
        · right
          rw [Function.comp_assoc]
          exact (StrictMono.isCyclicCw hφ_mono).comp hrefl
      refine ⟨⟨⟨φ ∘ ψ.toEquiv, hφ_mono.injective.comp ψ.toEquiv.injective⟩, hmono_copy⟩, ?_⟩
      ext edge
      simp only [CGGCopy.edgeFinset_def, GeometricSubgraph.edgeFinset_def, Finset.mem_image,
        SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        induction a using Sym2.ind with
        | _ u v =>
          have hadj' : G'.Adj (ψ.toEquiv u) (ψ.toEquiv v) := ψ.map_adj_iff'.mpr ha
          refine ⟨s(τ (ψ.toEquiv u), τ (ψ.toEquiv v)), hadj', ?_⟩
          simp only [Sym2.map_mk, Sym2.eq_iff]
          exact Or.inl ⟨hτ_spec _, hτ_spec _⟩
      · rintro ⟨a, ha, rfl⟩
        induction a using Sym2.ind with
        | _ u v =>
          let u' := ψ.toEquiv.symm (τ.symm u)
          let v' := ψ.toEquiv.symm (τ.symm v)
          have hadj_G0 : G₀.Adj u' v' := by
            rw [← ψ.map_adj_iff']
            change (c i).graph.Adj (τ (ψ.toEquiv u')) (τ (ψ.toEquiv v'))
            simpa [u', v'] using ha
          refine ⟨s(u', v'), hadj_G0, ?_⟩
          simp only [Sym2.map_mk, Sym2.eq_iff]
          left
          change φ (ψ.toEquiv (ψ.toEquiv.symm (τ.symm u))) = (c i).emb u ∧
            φ (ψ.toEquiv (ψ.toEquiv.symm (τ.symm v))) = (c i).emb v
          rw [ψ.toEquiv.apply_symm_apply, ψ.toEquiv.apply_symm_apply]
          exact ⟨(hτ_spec (τ.symm u)).symm.trans (congrArg (c i).emb (τ.apply_symm_apply u)),
            (hτ_spec (τ.symm v)).symm.trans (congrArg (c i).emb (τ.apply_symm_apply v))⟩
    choose c' hc'_eq using hcopy
    refine le_cggPackingNum (G := G₀) ?_ ⟨c', fun i j hij ↦ ?_⟩
    · rw [he_eq]
      by_contra he0; push Not at he0
      have he0' : e = 0 := Nat.eq_zero_of_le_zero he0
      simp only [he0', Nat.mul_zero, Nat.cast_zero, zero_div] at hlim
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
    · dsimp only
      rw [hc'_eq i, hc'_eq j]
      exact hdisj hij
  rw [IsConvexPackable_def, he_eq]
  refine ⟨he_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)⟩
  · rw [(H n).edgeCount_eq_choose_two_of_graph_eq_top rfl]
    have hpos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    refine div_le_div_of_nonneg_right ?_ hpos.le
    exact_mod_cast Nat.mul_le_mul_right e (hle_num n)
  · have hpos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    refine div_le_one_of_le₀ ?_ hpos.le
    rw [← he_eq]
    exact_mod_cast cggPackingNum_mul_le G₀ n

end GeometricToConvexBridge

/-! ### Section 3: Theorem 1 (`thm:GeometricGraphs`) and Conjecture 2 -/

section TheoremOne

/-- Graph isomorphism preserves geometric packability of the family `P(G)` of plane drawings. -/
theorem isGeometricPackable_planeDrawings_of_iso {k k' e : ℕ}
    {G : SimpleGraph (Fin k)} {G' : SimpleGraph (Fin k')}
    (iso : G ≃g G') (h : IsGeometricPackable (planeDrawings G) e) :
    IsGeometricPackable (planeDrawings G') e := by
  have hk_eq : k = k' := by
    have := Fintype.card_congr iso.toEquiv
    simpa using this
  subst hk_eq
  have heq : planeDrawings G = planeDrawings G' := by
    ext D; simp only [planeDrawings_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, ⟨i⟩⟩ ↦ ⟨hp, ⟨i.trans iso⟩⟩, fun ⟨hp, ⟨i⟩⟩ ↦ ⟨hp, ⟨i.trans iso.symm⟩⟩⟩
  rwa [← heq]

private lemma notMem_convexHull_three_of_inStrictlyConvexPosition {k : ℕ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hconv : InStrictlyConvexPosition p)
    {i₀ a b c : Fin k} (ha : a ≠ i₀) (hb : b ≠ i₀) (hc : c ≠ i₀)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hwsum : w₀ + w₁ + w₂ = 1) (hcomb : w₀ • p a + w₁ • p b + w₂ • p c = p i₀) : False := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := p '' {j | j ≠ i₀}
  have hpa : p a ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨a, ha, rfl⟩
  have hpb : p b ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨b, hb, rfl⟩
  have hpc : p c ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨c, hc, rfl⟩
  have hmem : p i₀ ∈ convexHull ℝ S := by
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := le_antisymm (by linarith) hw₁
      have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
      have hw₀1 : w₀ = 1 := by linarith
      rw [← hcomb, hw₀1, hw₁0, hw₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact hpa
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let q : EuclideanSpace ℝ (Fin 2) := (w₁ / (w₁ + w₂)) • p b + (w₂ / (w₁ + w₂)) • p c
      have hq : q ∈ convexHull ℝ S :=
        (convex_convexHull ℝ S) hpb hpc (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le)
          (by field_simp)
      have hcomb' : w₀ • p a + (w₁ + w₂) • q = p i₀ := by
        rw [← hcomb]; dsimp [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
      rw [← hcomb']
      exact (convex_convexHull ℝ S) hpa hq hw₀ h12_pos.le (by linarith)
  exact hconv.2 i₀ hmem

private def insSorted {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp] (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys => if cmp x y then x :: y :: ys else y :: insSorted cmp x ys

private lemma insSorted_length {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp]
    (x : α) (xs : List α) : (insSorted cmp x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insSorted]; split_ifs <;> simp [ih]

private lemma mem_insSorted {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp]
    (x z : α) (xs : List α) : z ∈ insSorted cmp x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insSorted]
  | cons y ys ih => simp only [insSorted]; split_ifs <;> simp only [List.mem_cons, ih]; tauto

private lemma insSorted_nodup {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp]
    {x : α} {xs : List α} (hx : x ∉ xs) (hxs : xs.Nodup) :
    (insSorted cmp x xs).Nodup := by
  induction xs with
  | nil => simp [insSorted]
  | cons y ys ih =>
    simp only [insSorted]
    rcases List.nodup_cons.mp hxs with ⟨hy_ys, hys⟩
    split_ifs
    · exact List.nodup_cons.mpr ⟨hx, hxs⟩
    · exact List.nodup_cons.mpr ⟨fun h ↦ by
        rcases (mem_insSorted cmp x y ys).mp h with rfl | h'
        · exact hx (List.mem_cons_self ..)
        · exact hy_ys h',
        ih (fun h ↦ hx (List.mem_cons_of_mem _ h)) hys⟩

private lemma insSorted_pairwise {α : Type*} {P : α → Prop} {cmp : α → α → Prop}
    [DecidableRel cmp]
    (htot : ∀ a b, cmp a b ∨ cmp b a)
    (htrans : ∀ {a b c}, P a → P b → P c → cmp a b → cmp b c → cmp a c)
    {x : α} (hx : P x) {xs : List α} (hxs : ∀ y ∈ xs, P y) (hs : xs.Pairwise cmp) :
    (insSorted cmp x xs).Pairwise cmp := by
  induction xs with
  | nil => simp [insSorted]
  | cons y ys ih =>
    simp only [insSorted]
    have hy : P y := hxs y (by simp)
    have hys : ∀ z ∈ ys, P z := fun z hz ↦ hxs z (by simp [hz])
    rcases List.pairwise_cons.mp hs with ⟨hy_all, hys_pw⟩
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact htrans hx hy (hys z hz') hxy (hy_all z hz'), hs⟩
    · have hyx : cmp y x := (htot x y).resolve_left hxy
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hys hys_pw⟩
      rcases (mem_insSorted cmp x z ys).mp hz with rfl | hz'
      · exact hyx
      · exact hy_all z hz'

private def sortListBy {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp] : List α → List α
  | [] => []
  | x :: xs => insSorted cmp x (sortListBy cmp xs)

private lemma sortListBy_length {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp]
    (xs : List α) : (sortListBy cmp xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortListBy, insSorted_length, ih]

private lemma mem_sortListBy {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp]
    (z : α) (xs : List α) : z ∈ sortListBy cmp xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortListBy]
  | cons x xs ih => simp [sortListBy, mem_insSorted, ih]

private lemma sortListBy_nodup {α : Type*} (cmp : α → α → Prop) [DecidableRel cmp]
    {xs : List α} (hxs : xs.Nodup) : (sortListBy cmp xs).Nodup := by
  induction xs with
  | nil => simp [sortListBy]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hxs with ⟨hx, hxs'⟩
    exact insSorted_nodup cmp (fun h ↦ hx ((mem_sortListBy cmp x xs).mp h)) (ih hxs')

private lemma sortListBy_pairwise {α : Type*} {P : α → Prop} {cmp : α → α → Prop}
    [DecidableRel cmp]
    (htot : ∀ a b, cmp a b ∨ cmp b a)
    (htrans : ∀ {a b c}, P a → P b → P c → cmp a b → cmp b c → cmp a c)
    {xs : List α} (hxs : ∀ y ∈ xs, P y) :
    (sortListBy cmp xs).Pairwise cmp := by
  induction xs with
  | nil => simp [sortListBy]
  | cons x xs ih =>
    simp only [sortListBy]
    exact insSorted_pairwise htot htrans (hxs x (by simp))
      (fun y hy ↦ hxs y (by simp [(mem_sortListBy cmp y xs).mp hy]))
      (ih fun y hy ↦ hxs y (by simp [hy]))

/-- Every plane convex geometric graph on `k ≥ 3` vertices has a plane CGG realization on `Fin k`
obtained by sorting its vertices clockwise around the lexicographically minimal vertex. -/
theorem exists_isPlaneCGG_of_mem_planeConvexDrawings {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph (Fin k)} (hconv : (planeConvexDrawings G).Nonempty) :
    ∃ G₀ : SimpleGraph (Fin k), IsPlaneCGG G₀ ∧ Nonempty (G₀ ≃g G) := by
  classical
  obtain ⟨D₀, hD₀_plane, hD₀_conv, ⟨iso_DG⟩⟩ := hconv
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin k ↦ toLex (D₀.pos i 0, D₀.pos i 1)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let d : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ D₀.pos i - D₀.pos i₀
  have hhalf : ∀ {i : Fin k}, i ≠ i₀ → 0 < d i 0 ∨ (d i 0 = 0 ∧ 0 < d i 1) := by
    intro i hi
    have hle := hi₀_min i (Finset.mem_univ i)
    simp only [Prod.Lex.le_iff, ofLex_toLex] at hle
    have hpos_ne : D₀.pos i ≠ D₀.pos i₀ := (hD₀_conv.1.injective (by decide)).ne hi
    rcases hle with hx_lt | ⟨hx_eq, hy_le⟩
    · left
      change 0 < (D₀.pos i - D₀.pos i₀) 0
      rw [PiLp.sub_apply]; linarith
    · right
      have hy_ne : D₀.pos i 1 ≠ D₀.pos i₀ 1 := by
        intro hy_eq; apply hpos_ne; ext j; fin_cases j <;> simp [hx_eq, hy_eq]
      have hy_lt : D₀.pos i₀ 1 < D₀.pos i 1 := lt_of_le_of_ne hy_le hy_ne.symm
      change (D₀.pos i - D₀.pos i₀) 0 = 0 ∧ 0 < (D₀.pos i - D₀.pos i₀) 1
      rw [PiLp.sub_apply, PiLp.sub_apply]; exact ⟨by linarith, by linarith⟩
  let cmp : Fin k → Fin k → Prop := fun a b ↦ EuclideanGeometry.planarCross (d a) (d b) ≤ 0
  have hcmp_total : ∀ a b : Fin k, cmp a b ∨ cmp b a := fun a b ↦ by
    have hswap : EuclideanGeometry.planarCross (d b) (d a) =
        -EuclideanGeometry.planarCross (d a) (d b) := by
      rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]; ring
    dsimp [cmp]
    by_cases h : EuclideanGeometry.planarCross (d a) (d b) ≤ 0
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hcmp_trans : ∀ {a b c : Fin k}, a ≠ i₀ → b ≠ i₀ → c ≠ i₀ →
      cmp a b → cmp b c → cmp a c := fun {a b c} hxi hyi hzi hxy hyz ↦ by
    by_cases hxy_eq : a = b
    · subst hxy_eq; exact hyz
    by_cases hyz_eq : b = c
    · subst hyz_eq; exact hxy
    by_cases hxz_eq : a = c
    · subst hxz_eq; simp [cmp, EuclideanGeometry.planarCross_self]
    have hxy_lt : EuclideanGeometry.planarCross (d a) (d b) < 0 :=
      lt_of_le_of_ne hxy
        (planarCross_ne_zero_of_inGeneralPosition hD₀_conv.1 hxi.symm hyi.symm hxy_eq)
    have hyz_lt : EuclideanGeometry.planarCross (d b) (d c) < 0 :=
      lt_of_le_of_ne hyz
        (planarCross_ne_zero_of_inGeneralPosition hD₀_conv.1 hyi.symm hzi.symm hyz_eq)
    have hid : d b 0 * EuclideanGeometry.planarCross (d a) (d c) =
        d a 0 * EuclideanGeometry.planarCross (d b) (d c) +
        d c 0 * EuclideanGeometry.planarCross (d a) (d b) := by
      rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def,
        EuclideanGeometry.planarCross_def]; ring
    have hdx0 : 0 ≤ d a 0 := (hhalf hxi).elim le_of_lt (fun h ↦ le_of_eq h.1.symm)
    have hdy_pos : 0 < d b 0 := by
      rcases hhalf hyi with h | ⟨h0, h1⟩
      · exact h
      · exfalso
        have hcr : EuclideanGeometry.planarCross (d a) (d b) = d a 0 * d b 1 := by
          rw [EuclideanGeometry.planarCross_def, h0]; ring
        nlinarith
    have hdz_pos : 0 < d c 0 := by
      rcases hhalf hzi with h | ⟨h0, h1⟩
      · exact h
      · exfalso
        have hcr : EuclideanGeometry.planarCross (d b) (d c) = d b 0 * d c 1 := by
          rw [EuclideanGeometry.planarCross_def, h0]; ring
        nlinarith
    have hprod_neg : d b 0 * EuclideanGeometry.planarCross (d a) (d c) < 0 := by
      nlinarith
    dsimp [cmp]; nlinarith
  let S : Finset (Fin k) := Finset.univ.erase i₀
  have hS_card : S.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  let l : List (Fin k) := sortListBy cmp S.toList
  have hl_len : l.length = k - 1 := by
    rw [sortListBy_length, Finset.length_toList, hS_card]
  have hl_nodup : l.Nodup := sortListBy_nodup cmp (Finset.nodup_toList S)
  have hl_sorted : l.Pairwise cmp := sortListBy_pairwise hcmp_total hcmp_trans fun y hy ↦
    (Finset.mem_erase.mp (Finset.mem_toList.mp hy)).1
  let e_fun : Fin k → Fin k := fun j ↦
    if hj : j.val = 0 then i₀ else l[j.val - 1]'(by omega)
  have he_inj : Function.Injective e_fun := by
    intro j₁ j₂ heq
    dsimp [e_fun] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by omega)
    · exfalso
      have hmem := (mem_sortListBy cmp (l[j₂.val - 1]'(by omega)) S.toList).mp (List.getElem_mem _)
      exact (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 heq.symm
    · exfalso
      have hmem := (mem_sortListBy cmp (l[j₁.val - 1]'(by omega)) S.toList).mp (List.getElem_mem _)
      exact (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 heq
    · have hidx := (hl_nodup.getElem_inj_iff).mp heq
      exact Fin.ext (by omega)
  let e : Fin k ≃ Fin k := Equiv.ofBijective e_fun (Finite.injective_iff_bijective.mp he_inj)
  have he0 : e ⟨0, by omega⟩ = i₀ := by simp [e, e_fun]
  have he_ne_i0 : ∀ {j : Fin k}, 0 < j.val → e j ≠ i₀ := by
    intro j hj h; have := e.injective (h.trans he0.symm); simp [Fin.ext_iff] at this; omega
  have he_cross : ∀ {a b : Fin k}, 0 < a.val → a < b →
      EuclideanGeometry.planarCross (d (e a)) (d (e b)) < 0 := by
    intro a b ha hab
    have hab_val : a.val < b.val := hab
    have hr_ab : cmp (l[a.val - 1]'(by omega)) (l[b.val - 1]'(by omega)) :=
      (List.pairwise_iff_getElem.mp hl_sorted) (a.val - 1) (b.val - 1)
        (by omega) (by omega) (by omega)
    have hea : e a = l[a.val - 1]'(by omega) := by simp [e, e_fun, Nat.ne_of_gt ha]
    have heb : e b = l[b.val - 1]'(by omega) := by simp [e, e_fun, show b.val ≠ 0 by omega]
    rw [hea, heb]
    exact lt_of_le_of_ne hr_ab (planarCross_ne_zero_of_inGeneralPosition hD₀_conv.1
      (by rw [← hea]; exact (he_ne_i0 ha).symm)
      (by rw [← heb]; exact (he_ne_i0 (by omega)).symm)
      (by rw [← hea, ← heb]; exact e.injective.ne (ne_of_lt hab)))
  have hturn : ∀ {a b c : Fin k}, a < b → b < c →
      0 < EuclideanGeometry.planarCross (D₀.pos (e c) - D₀.pos (e a))
        (D₀.pos (e b) - D₀.pos (e a)) := by
    intro a b c hab hbc
    have hab_val : a.val < b.val := hab
    have hbc_val : b.val < c.val := hbc
    have hb_pos : 0 < b.val := by omega
    have hc_pos : 0 < c.val := by omega
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha_eq, he0]
      have hcr : EuclideanGeometry.planarCross (d (e b)) (d (e c)) < 0 := he_cross hb_pos hbc
      have hswap : EuclideanGeometry.planarCross (D₀.pos (e c) - D₀.pos i₀)
          (D₀.pos (e b) - D₀.pos i₀) =
          -EuclideanGeometry.planarCross (d (e b)) (d (e c)) := by
        dsimp [d]; rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]; ring
      linarith
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      set α := -EuclideanGeometry.planarCross (d (e b)) (d (e c))
      set β := -EuclideanGeometry.planarCross (d (e a)) (d (e b))
      set γ := -EuclideanGeometry.planarCross (d (e a)) (d (e c))
      have hα : 0 < α := neg_pos.mpr (he_cross hb_pos hbc)
      have hβ : 0 < β := neg_pos.mpr (he_cross ha_pos hab)
      have hγ : 0 < γ := neg_pos.mpr (he_cross ha_pos (lt_trans hab hbc))
      have hcramer : γ • d (e b) = α • d (e a) + β • d (e c) := by
        ext j; fin_cases j <;>
        · dsimp [α, β, γ, d]
          simp only [PiLp.sub_apply, EuclideanGeometry.planarCross_def]
          ring
      by_contra hle; push Not at hle
      have hdiff_id : EuclideanGeometry.planarCross (D₀.pos (e c) - D₀.pos (e a))
          (D₀.pos (e b) - D₀.pos (e a)) = α + β - γ := by
        dsimp [α, β, γ, d]
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def,
          EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]
        ring
      have hαβ_le : α + β ≤ γ := by linarith
      have hcomb_b : ((γ - α - β) / γ) • D₀.pos i₀ +
          (α / γ) • D₀.pos (e a) + (β / γ) • D₀.pos (e c) = D₀.pos (e b) := by
        have hγ_ne : γ ≠ 0 := ne_of_gt hγ
        apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hγ_ne
        calc γ • (((γ - α - β) / γ) • D₀.pos i₀ +
              (α / γ) • D₀.pos (e a) + (β / γ) • D₀.pos (e c))
            = (γ - α - β) • D₀.pos i₀ + α • D₀.pos (e a) + β • D₀.pos (e c) := by
                rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                  mul_div_cancel₀ _ hγ_ne, mul_div_cancel₀ _ hγ_ne, mul_div_cancel₀ _ hγ_ne]
          _ = γ • D₀.pos i₀ + (α • d (e a) + β • d (e c)) := by dsimp [d]; module
          _ = γ • D₀.pos i₀ + γ • d (e b) := by rw [hcramer]
          _ = γ • D₀.pos (e b) := by dsimp [d]; module
      exact notMem_convexHull_three_of_inStrictlyConvexPosition hD₀_conv
        (he_ne_i0 hb_pos).symm (e.injective.ne (ne_of_lt hab)) (e.injective.ne (ne_of_gt hbc))
        (div_nonneg (by linarith) hγ.le) (div_nonneg hα.le hγ.le)
        (div_nonneg hβ.le hγ.le) (by field_simp; ring) hcomb_b
  let G₀ : SimpleGraph (Fin k) := D₀.graph.comap e
  have iso_G0_D0 : G₀ ≃g D₀.graph :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  refine ⟨G₀, ?_, ⟨iso_G0_D0.trans iso_DG⟩⟩
  intro u v x y huv hxy hcross
  have hsorted_cross : ∀ {a b c d' : Fin k}, a < b → b < c → c < d' →
      SegmentsCross (D₀.pos (e a)) (D₀.pos (e c)) (D₀.pos (e b)) (D₀.pos (e d')) := by
    intro a b c d' hab hbc hcd'
    have hidx_inj : Function.Injective ![e a, e c, e b, e d'] := by
      have ha_c : e a ≠ e c := e.injective.ne (ne_of_lt (lt_trans hab hbc))
      have ha_b : e a ≠ e b := e.injective.ne (ne_of_lt hab)
      have ha_d : e a ≠ e d' := e.injective.ne (ne_of_lt (lt_trans (lt_trans hab hbc) hcd'))
      have hc_b : e c ≠ e b := e.injective.ne (ne_of_gt hbc)
      have hc_d : e c ≠ e d' := e.injective.ne (ne_of_lt hcd')
      have hb_d : e b ≠ e d' := e.injective.ne (ne_of_lt (lt_trans hbc hcd'))
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hvec_eq : (D₀.pos ∘ ![e a, e c, e b, e d']) =
        ![D₀.pos (e a), D₀.pos (e c), D₀.pos (e b), D₀.pos (e d')] := by
      ext i; fin_cases i <;> rfl
    have hgp4 : EuclideanSpace.InGeneralPosition
        ![D₀.pos (e a), D₀.pos (e c), D₀.pos (e b), D₀.pos (e d')] :=
      hvec_eq ▸ (hD₀_conv.1.comp_injective hidx_inj)
    rw [segmentsCross_iff_planarCross_neg hgp4]
    have h1 := hturn hab hbc
    have h2 := hturn (lt_trans hab hbc) hcd'
    have h2' : EuclideanGeometry.planarCross (D₀.pos (e c) - D₀.pos (e a))
        (D₀.pos (e d') - D₀.pos (e a)) < 0 := by
      have hswap : EuclideanGeometry.planarCross (D₀.pos (e c) - D₀.pos (e a))
          (D₀.pos (e d') - D₀.pos (e a)) =
          -EuclideanGeometry.planarCross (D₀.pos (e d') - D₀.pos (e a))
            (D₀.pos (e c) - D₀.pos (e a)) := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]; ring
      linarith
    have h3 := hturn hbc hcd'
    have h4 := hturn hab (lt_trans hbc hcd')
    have h4' : EuclideanGeometry.planarCross (D₀.pos (e d') - D₀.pos (e b))
        (D₀.pos (e a) - D₀.pos (e b)) < 0 := by
      have hid : EuclideanGeometry.planarCross (D₀.pos (e d') - D₀.pos (e b))
          (D₀.pos (e a) - D₀.pos (e b)) =
          -EuclideanGeometry.planarCross (D₀.pos (e d') - D₀.pos (e a))
            (D₀.pos (e b) - D₀.pos (e a)) := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]; ring
      linarith
    exact ⟨mul_neg_of_pos_of_neg h1 h2', mul_neg_of_neg_of_pos h4' h3⟩
  have hne_edge : s(e u, e v) ≠ s(e x, e y) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact cyclicCrosses_ne_fst_fst hcross (e.injective h1)
    · exact cyclicCrosses_ne_fst_snd hcross (e.injective h1)
  have hord_helper : ∀ {a b c d' : Fin k}, a < b → c < d' → CyclicCrosses a b c d' →
      SegmentsCross (D₀.pos (e a)) (D₀.pos (e b)) (D₀.pos (e c)) (D₀.pos (e d')) := by
    intro a b c d' hab hcd' hcr
    rcases (cyclicCrosses_iff_lt hab hcd').mp hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hsorted_cross h1 h2 h3
    · exact (segmentsCross_symm _ _ _ _).mp (hsorted_cross h1 h2 h3)
  have hseg : SegmentsCross (D₀.pos (e u)) (D₀.pos (e v)) (D₀.pos (e x)) (D₀.pos (e y)) := by
    rcases lt_or_gt_of_ne (cyclicCrosses_ne_left hcross) with huv_lt | hvu_lt <;>
    rcases lt_or_gt_of_ne (cyclicCrosses_ne_right hcross) with hxy_lt | hyx_lt
    · exact hord_helper huv_lt hxy_lt hcross
    · exact (segmentsCross_comm_right _ _ _ _).mp
        (hord_helper huv_lt hyx_lt ((cyclicCrosses_swap_right u v x y).mp hcross))
    · exact (segmentsCross_comm_left _ _ _ _).mp
        (hord_helper hvu_lt hxy_lt ((cyclicCrosses_swap_left u v x y).mp hcross))
    · exact (segmentsCross_comm_left _ _ _ _).mp ((segmentsCross_comm_right _ _ _ _).mp
        (hord_helper hvu_lt hyx_lt
          ((cyclicCrosses_swap_left u v y x).mp ((cyclicCrosses_swap_right u v x y).mp hcross))))
  exact hD₀_plane huv hxy hne_edge hseg

/-- **Theorem 1 (`thm:GeometricGraphs`, necessity)**: If `G` is a planar Hamiltonian graph on
`k ≥ 3` vertices and `P(G)` is geometric-packable, then `G` is isomorphic to `C_3`, `C_4`, `Θ₁`,
`Θ₂`, `Θ₃`, or `Θ₄`. -/
theorem geometric_graphs_packable_classification {k e : ℕ} {G : SimpleGraph (Fin k)}
    (hk : 3 ≤ k) (hplanar : (planeDrawings G).Nonempty)
    (hham : ∃ σ : Fin k ≃ Fin k, convexCycle k ≤ G.comap σ)
    (hpack : IsGeometricPackable (planeDrawings G) e) :
    Nonempty (G ≃g convexCycle 3) ∨
    Nonempty (G ≃g convexCycle 4) ∨
    Nonempty (G ≃g theta1) ∨
    Nonempty (G ≃g theta2) ∨
    Nonempty (G ≃g theta3) ∨
    Nonempty (G ≃g theta4) := by
  by_cases hconv : (planeConvexDrawings G).Nonempty
  · obtain ⟨G₀, hG₀_plane, ⟨iso_G0_G⟩⟩ := exists_isPlaneCGG_of_mem_planeConvexDrawings hk hconv
    obtain ⟨σ, hσ⟩ := hham
    let σ₀ : Fin k ≃ Fin k := σ.trans iso_G0_G.symm.toEquiv
    have hσ₀ : convexCycle k ≤ G₀.comap σ₀ := fun u v huv ↦ by
      change G₀.Adj (iso_G0_G.symm (σ u)) (iso_G0_G.symm (σ v))
      rw [← iso_G0_G.map_rel_iff, iso_G0_G.apply_symm_apply, iso_G0_G.apply_symm_apply]
      exact hσ huv
    let C₀ : SimpleGraph (Fin k) := (convexCycle k).map σ₀.toEmbedding
    have hC₀_le : C₀ ≤ G₀ := by
      intro u v huv; rw [SimpleGraph.map_adj] at huv
      rcases huv with ⟨a, b, hab, rfl, rfl⟩; exact hσ₀ hab
    have hC₀_iso : C₀ ≃g convexCycle k := (SimpleGraph.Iso.map σ₀ (convexCycle k)).symm
    have hcyc₀ : convexCycle k ≤ G₀ :=
      (eq_convexCycle_of_isPlaneCGG_of_iso hk (isPlaneCGG_of_le hC₀_le hG₀_plane) hC₀_iso) ▸ hC₀_le
    have hconv_pack : IsConvexPackable G₀ :=
      isConvexPackable_of_isGeometricPackable_planeDrawings hk hG₀_plane ⟨σ₀, hσ₀⟩ iso_G0_G hpack
    have toIso : ∀ {H : SimpleGraph (Fin k)}, ConvexIso G₀ H → G₀ ≃g H := fun ψ ↦
      { toEquiv := ψ.toEquiv, map_rel_iff' := ψ.map_adj_iff' }
    rcases plane_hamiltonian_cgg_classification hk hG₀_plane hcyc₀ hconv_pack with
      ⟨rfl, ⟨ψ⟩⟩ | ⟨rfl, ⟨ψ⟩⟩ | ⟨rfl, ⟨ψ⟩⟩ | ⟨rfl, ⟨ψ⟩⟩ | ⟨rfl, ⟨ψ⟩⟩ | ⟨rfl, ⟨ψ⟩⟩
    · exact Or.inl ⟨iso_G0_G.symm.trans (toIso ψ)⟩
    · exact Or.inr (Or.inl ⟨iso_G0_G.symm.trans (toIso ψ)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨iso_G0_G.symm.trans (toIso ψ)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨iso_G0_G.symm.trans (toIso ψ)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨iso_G0_G.symm.trans (toIso ψ)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨iso_G0_G.symm.trans (toIso ψ)⟩))))
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hconv
    let H : ∀ n : ℕ, GeometricGraph n :=
      fun n ↦ GeometricGraph.complete (parabolicPos n) (inGeneralPosition_parabolicPos n)
    have hzero : ∀ n : ℕ, geometricPackingNum (H n) (planeDrawings G) = 0 := by
      intro n
      apply Nat.eq_zero_of_le_zero
      apply csSup_le ⟨0, isGeometricPackingSize_zero _ _⟩
      rintro s ⟨c, hmem, _⟩
      by_contra hs0
      obtain ⟨D, hD, hcong⟩ := hmem ⟨0, by omega⟩
      have hsc_sub : InStrictlyConvexPosition ((H n).pos ∘ (c ⟨0, by omega⟩).emb) :=
        (inStrictlyConvexPosition_parabolicPos n).comp_injective (c ⟨0, by omega⟩).emb.injective
      have hsc_D : InStrictlyConvexPosition D.pos :=
        hcong.inStrictlyConvexPosition_iff.mp hsc_sub
      have hmem_conv : D ∈ planeConvexDrawings G := ⟨hD.1, hsc_D, hD.2⟩
      rw [hconv] at hmem_conv
      exact hmem_conv
    exact not_asymptoticallyPackedBy_of_le_const (c := 0) (by norm_num)
      (eventually_atTop.mpr ⟨0, fun m _ ↦ by simp [hzero m]⟩)
      (hpack H (fun _ ↦ rfl))

/-- **Theorem 1 (`thm:GeometricGraphs`, positive part)**: If `G` is isomorphic to `C_3`, `C_4`, or
`Θ₁`, then `P(G)` is geometric-packable. -/
theorem geometric_graphs_packable_positive {k : ℕ} {G : SimpleGraph (Fin k)}
    (h : Nonempty (G ≃g convexCycle 3) ∨ Nonempty (G ≃g convexCycle 4) ∨ Nonempty (G ≃g theta1)) :
    ∃ e : ℕ, IsGeometricPackable (planeDrawings G) e := by
  rcases h with h3 | h4 | h5
  · obtain ⟨iso⟩ := h3
    exact ⟨3,
      isGeometricPackable_planeDrawings_of_iso iso.symm isGeometricPackable_planeDrawings_C3⟩
  · obtain ⟨iso⟩ := h4
    exact ⟨4,
      isGeometricPackable_planeDrawings_of_iso iso.symm isGeometricPackable_planeDrawings_C4⟩
  · obtain ⟨iso⟩ := h5
    exact ⟨5,
      isGeometricPackable_planeDrawings_of_iso iso.symm isGeometricPackable_planeDrawings_theta1⟩

/-- **Conjecture 2** (`Conjecture1`, Cranston–Nie–Verstraëte–Wesolek, Section 1.1):
`P(G)` is geometric-packable
when `G` is any of `Θ₂`, `Θ₃`, and `Θ₄`. -/
def Conjecture1 : Prop :=
  (∃ e : ℕ, IsGeometricPackable (planeDrawings theta2) e) ∧
  (∃ e : ℕ, IsGeometricPackable (planeDrawings theta3) e) ∧
  (∃ e : ℕ, IsGeometricPackable (planeDrawings theta4) e)

end TheoremOne

end Papers.arxiv_2111_03933
