module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. M. Mynhardt, L. Neilson, "Lower Bound
   and Exact Values for the Boundary Independence Broadcast Number of a Tree", arXiv:2105.02312,
   https://arxiv.org/abs/2105.02312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2105_02312.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Maximal Boundary-Independent Broadcasts and Path/Spider Characterization

Characterization of maximal boundary-independent broadcasts via domination and private boundaries
or components after deleting uncovered edges, unique edge coverage, the spanning-tree upper bound
`α_bn(G) ≤ α_bn(T) ≤ n - 1`, and the characterization of graphs achieving `α_bn(G) = n - 1` as
paths and generalized spiders (equivalently, starlike trees).

## Main declarations

- **Maximality and coverage**: `isMaximalBnIndep_iff_isDominating_and`,
  `existsUnique_coversEdge_of_adj_deleteEdges`, `reachable_deleteEdges_of_mem_fNeighborhood`,
  `isMaximalBnIndep_iff_forall_component_uncoveredEdges`,
  `isMaximalBnIndep_iff_forall_component_ncard`.
- **Upper bound**: `IsBnIndep.of_le_of_connected`, `bnIndepBroadcastNum_le_spanningTree`,
  `IsBnIndep.broadcastWeight_le_card_edgeFinset`, `IsTree.bnIndepBroadcastNum_le_card_sub_one`,
  `bnIndepBroadcastNum_le_card_sub_one_of_connected`.
- **Equality characterization**: `iso_bnIndepBroadcastNum_eq`, `bnIndepBroadcastNum_spiderGraph`,
  `isStarlike_iff_path_or_spider`, `IsStarlike.bnIndepBroadcastNum_eq_card_sub_one`,
  `bnIndepBroadcastNum_eq_card_sub_one_iff_isStarlike`,
  `bnIndepBroadcastNum_eq_card_sub_one_iff_path_or_spider`.

## Source correspondence

Corresponds to `arXiv:2105.02312v1`, Section 3 (`Proposition 3.1`, `Observation 3.2`, and
`Proposition 3.3`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Walk Distances, Monotonicity, and Isomorphism Invariance -/

section Helpers

variable {V W : Type*}

private lemma dist_getVert_of_length_eq_dist {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, Nat.min_eq_left hi] at hsub
  exact hsub.symm

private lemma add_one_le_natCast_of_lt {a : ℕ∞} {n : ℕ} (h : a < (n : ℕ∞)) :
    a + 1 ≤ (n : ℕ∞) := by
  cases a with
  | top => exact absurd h (by simp)
  | coe k =>
    rw [Nat.cast_lt] at h
    exact_mod_cast (by omega : k + 1 ≤ n)

private lemma mem_fNeighborhood_iff_dist_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} {v u : V} : u ∈ fNeighborhood G f v ↔ G.dist v u ≤ f v := by
  rw [mem_fNeighborhood_iff, G.edist_comm, ← (hG v u).coe_dist_eq_edist, Nat.cast_le]

private lemma mem_fBoundary_iff_dist_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} {v u : V} : u ∈ fBoundary G f v ↔ G.dist v u = f v := by
  rw [mem_fBoundary_iff, G.edist_comm, ← (hG v u).coe_dist_eq_edist, Nat.cast_inj]

/-- Passing to a connected spanning subgraph preserves broadcasts. -/
theorem IsBroadcast.of_le_of_connected {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.Connected)
    {f : V → ℕ} (hf : IsBroadcast G f) : IsBroadcast T f := by
  rw [isBroadcast_iff] at hf ⊢
  intro v
  refine (hf v).trans ?_
  rw [compEccent_def, compEccent_def, iSup_le_iff]
  rintro ⟨w, _⟩
  exact (edist_anti hTG).trans (edist_le_compEccent_of_reachable (hT v w))

/-- Passing to a connected spanning subgraph preserves boundary independence. -/
theorem IsBnIndep.of_le_of_connected {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.Connected)
    {f : V → ℕ} (hf : IsBnIndep G f) : IsBnIndep T f := by
  rw [isBnIndep_iff] at hf ⊢
  refine ⟨hf.1.of_le_of_connected hTG hT, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
  rw [mem_fNeighborhood_iff] at hxu hxv
  have hmem := hf.2 u hu v hv huv ⟨(edist_anti hTG).trans hxu, (edist_anti hTG).trans hxv⟩
  rw [Set.mem_inter_iff, mem_fBoundary_iff, mem_fBoundary_iff] at hmem ⊢
  exact ⟨le_antisymm hxu (hmem.1.symm.le.trans (edist_anti hTG)),
    le_antisymm hxv (hmem.2.symm.le.trans (edist_anti hTG))⟩

/-- Graph isomorphisms preserve component eccentricity. -/
theorem iso_compEccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    compEccent H (e v) = compEccent G v := by
  rw [compEccent_def, compEccent_def]
  apply le_antisymm
  · rw [iSup_le_iff]; rintro ⟨w, hvw⟩
    have hr : G.Reachable v (e.symm w) := by
      simpa using (e.symm_apply_reachable.mpr hvw.symm).symm
    have hed : H.edist (e v) w = G.edist v (e.symm w) := by
      simpa using e.edist_eq v (e.symm w)
    rw [hed]
    exact edist_le_compEccent_of_reachable hr
  · rw [iSup_le_iff]; rintro ⟨w, hvw⟩
    have hr : H.Reachable (e v) (e w) := e.reachable_iff.mpr hvw
    rw [← e.edist_eq v w]
    exact edist_le_compEccent_of_reachable hr

/-- Graph isomorphisms preserve broadcasts. -/
theorem iso_isBroadcast_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {f : V → ℕ} :
    IsBroadcast H (f ∘ e.symm) ↔ IsBroadcast G f := by
  simp only [isBroadcast_iff]
  constructor
  · intro h v; simpa [iso_compEccent_eq e v] using h (e v)
  · intro h w
    have h1 := h (e.symm w)
    rw [← iso_compEccent_eq e (e.symm w), e.apply_symm_apply] at h1
    exact h1

/-- Graph isomorphisms preserve boundary independence. -/
theorem iso_isBnIndep_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {f : V → ℕ} :
    IsBnIndep H (f ∘ e.symm) ↔ IsBnIndep G f := by
  rw [isBnIndep_iff, isBnIndep_iff, iso_isBroadcast_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_,
      fun h u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
  · have hxmem : e x ∈ fNeighborhood H (f ∘ e.symm) (e u) ∩
        fNeighborhood H (f ∘ e.symm) (e v) :=
      ⟨by simpa [mem_fNeighborhood_iff, e.edist_eq] using hxu,
        by simpa [mem_fNeighborhood_iff, e.edist_eq] using hxv⟩
    have hmem := h (e u) (by simpa using hu) (e v) (by simpa using hv) (e.injective.ne huv) hxmem
    simpa [mem_fBoundary_iff, e.edist_eq] using hmem
  · rw [mem_fNeighborhood_iff] at hxu hxv
    have hxmem : e.symm x ∈ fNeighborhood G f (e.symm u) ∩ fNeighborhood G f (e.symm v) :=
      ⟨by rw [mem_fNeighborhood_iff, ← e.edist_eq]; simp only [e.apply_symm_apply]; exact hxu,
        by rw [mem_fNeighborhood_iff, ← e.edist_eq]; simp only [e.apply_symm_apply]; exact hxv⟩
    have hmem := h (e.symm u) hu (e.symm v) hv (e.symm.injective.ne huv) hxmem
    rw [Set.mem_inter_iff, mem_fBoundary_iff, mem_fBoundary_iff] at hmem ⊢
    rw [← e.edist_eq, ← e.edist_eq] at hmem
    simp only [e.apply_symm_apply, Function.comp_apply] at hmem ⊢
    exact hmem

/-- Graph isomorphisms preserve `broadcastWeight`. -/
theorem iso_broadcastWeight_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : V → ℕ) : broadcastWeight (f ∘ e.symm) = broadcastWeight f := by
  rw [broadcastWeight_def, broadcastWeight_def]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ fun _ ↦ rfl

/-- Graph isomorphisms preserve `bnIndepBroadcastNum`. -/
theorem iso_bnIndepBroadcastNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : bnIndepBroadcastNum G = bnIndepBroadcastNum H := by
  apply le_antisymm
  · obtain ⟨f, hf, hwt⟩ := exists_isAlphaBnBroadcast G
    rw [← hwt, ← iso_broadcastWeight_eq e f]
    exact ((iso_isBnIndep_iff e).mpr hf).broadcastWeight_le
  · obtain ⟨g, hg, hwt⟩ := exists_isAlphaBnBroadcast H
    have hcomp : IsBnIndep G (g ∘ e) := by
      have heq : (g ∘ e) ∘ e.symm = g := by ext w; simp
      exact (iso_isBnIndep_iff e).mp (by simpa [heq] using hg)
    have hwt' : broadcastWeight (g ∘ e) = broadcastWeight g := by
      have h1 := iso_broadcastWeight_eq e (g ∘ e)
      have heq : (g ∘ e) ∘ e.symm = g := by ext w; simp
      rw [heq] at h1
      exact h1.symm
    rw [← hwt, ← hwt']
    exact hcomp.broadcastWeight_le

end Helpers

/-! ### 2. Maximality and Edge Coverage -/

section MaximalityAndCoverage

variable {V : Type*}

private lemma isDominatingBroadcast_of_isMaximalBnIndep [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hmax : IsMaximalBnIndep G f) :
    IsDominatingBroadcast G f := by
  classical
  rw [isMaximalBnIndep_iff] at hmax
  rcases hmax with ⟨hf, hno⟩
  rw [isDominatingBroadcast_def, Set.eq_empty_iff_forall_notMem]
  refine ⟨hf.1, fun u hu ↦ ?_⟩
  rw [mem_unheardSet_iff] at hu
  have hfu0 : f u = 0 := by
    by_contra hne
    exact hu ⟨u, Hears.self_of_pos (Nat.pos_of_ne_zero hne)⟩
  let g := Function.update f u 1
  have hlt : f < g := Pi.lt_def.mpr ⟨fun v ↦ by
    by_cases hv : v = u
    · subst hv; simp [g, hfu0]
    · simp [g, hv], u, by simp [g, hfu0]⟩
  have hbc : IsBroadcast G g := by
    rw [isBroadcast_iff]
    intro v
    by_cases hv : v = u
    · subst hv; simpa [g] using one_le_compEccent_of_connected hG v
    · simpa [g, hv] using hf.1 v
  have hbn : IsBnIndep G g := by
    rw [isBnIndep_iff]
    refine ⟨hbc, fun a ha b hb hab x ⟨hxa, hxb⟩ ↦ ?_⟩
    rw [mem_posSet_iff] at ha hb
    rw [mem_fNeighborhood_iff] at hxa hxb
    have hstep : ∀ {w : V}, w ≠ u → 0 < f w → G.edist x u ≤ 1 →
        G.edist x w ≤ (f w : ℕ∞) → G.edist x u = 1 ∧ G.edist x w = (f w : ℕ∞) := by
      intro w hwu hfw hxu hxw
      have hne : x ≠ u := by
        rintro rfl
        exact hu ⟨w, hfw, hxw⟩
      have hx1 : G.edist x u = 1 :=
        le_antisymm hxu (Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hne))
      have hxb_eq : G.edist x w = (f w : ℕ∞) := by
        apply le_antisymm hxw
        by_contra hlt'
        push Not at hlt'
        have htri : G.edist u w ≤ G.edist u x + G.edist x w := G.edist_triangle
        rw [SimpleGraph.edist_comm (u := u) (v := x), hx1, add_comm] at htri
        exact hu ⟨w, hfw, htri.trans (add_one_le_natCast_of_lt hlt')⟩
      exact ⟨hx1, hxb_eq⟩
    by_cases hau : a = u
    · subst hau
      have hbu : b ≠ a := hab.symm
      have hfb : 0 < f b := by simpa [g, hbu] using hb
      have h1 : G.edist x a ≤ 1 := by simpa [g] using hxa
      have h2 : G.edist x b ≤ (f b : ℕ∞) := by simpa [g, hbu] using hxb
      obtain ⟨hxa1, hxb_eq⟩ := hstep hbu hfb h1 h2
      simpa [mem_fBoundary_iff, g, hbu] using And.intro hxa1 hxb_eq
    · by_cases hbu : b = u
      · subst hbu
        have hfa : 0 < f a := by simpa [g, hau] using ha
        have h1 : G.edist x b ≤ 1 := by simpa [g] using hxb
        have h2 : G.edist x a ≤ (f a : ℕ∞) := by simpa [g, hau] using hxa
        obtain ⟨hxb1, hxa_eq⟩ := hstep hau hfa h1 h2
        simpa [mem_fBoundary_iff, g, hau] using And.intro hxa_eq hxb1
      · have hfa : a ∈ posSet f := by simpa [mem_posSet_iff, g, hau] using ha
        have hfb : b ∈ posSet f := by simpa [mem_posSet_iff, g, hbu] using hb
        have hmem := hf.2 a hfa b hfb hab ⟨by simpa [mem_fNeighborhood_iff, g, hau] using hxa,
          by simpa [mem_fNeighborhood_iff, g, hbu] using hxb⟩
        simpa [mem_fBoundary_iff, g, hau, hbu] using hmem
  exact hno ⟨g, hbn, hlt⟩

private lemma boundary_sdiff_privateBoundary_nonempty_of_isMaximalBnIndep {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hmax : IsMaximalBnIndep G f)
    (hnonsing : ¬ ∃ v, posSet f = {v}) :
    ∀ v ∈ posSet f, (fBoundary G f v \ fPrivateBoundary G f v).Nonempty := by
  classical
  rw [isMaximalBnIndep_iff] at hmax
  rcases hmax with ⟨hf, hno⟩
  intro v hv
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hw_ex : ∃ w ∈ posSet f, w ≠ v := by
    by_contra hnone
    push Not at hnone
    exact hnonsing ⟨v, Set.ext fun z ↦ ⟨fun hz ↦ hnone z hz, fun hz ↦ hz ▸ hv⟩⟩
  obtain ⟨w, hw, hwv⟩ := hw_ex
  have hlt_vw : (f v : ℕ∞) < G.edist v w := by
    by_contra hle
    push Not at hle
    have hw_mem : w ∈ fNeighborhood G f v ∩ fNeighborhood G f w :=
      ⟨by rw [mem_fNeighborhood_iff, G.edist_comm]; exact hle, mem_fNeighborhood_self G f w⟩
    have hbd := (hf.2 v hv w hw hwv.symm hw_mem).2
    rw [mem_fBoundary_iff, G.edist_self] at hbd
    have hfw0 : f w = 0 := Nat.cast_eq_zero.mp hbd.symm
    rw [mem_posSet_iff] at hw
    omega
  have hlt_ecc : (f v + 1 : ℕ∞) ≤ compEccent G v :=
    (Order.add_one_le_of_lt hlt_vw).trans (edist_le_compEccent_of_reachable (hG v w))
  let g := Function.update f v (f v + 1)
  have hlt : f < g := Pi.lt_def.mpr ⟨fun x ↦ by
    by_cases hx : x = v
    · subst hx; simp [g]
    · simp [g, hx], v, by simp [g]⟩
  have hbc : IsBroadcast G g := by
    rw [isBroadcast_iff]
    intro x
    by_cases hx : x = v
    · subst hx; simpa [g] using hlt_ecc
    · simpa [g, hx] using hf.1 x
  have hbn : IsBnIndep G g := by
    rw [isBnIndep_iff]
    refine ⟨hbc, fun a ha b hb hab x ⟨hxa, hxb⟩ ↦ ?_⟩
    have ha' : a ∈ posSet f := by
      rw [mem_posSet_iff] at ha ⊢
      by_cases hav : a = v
      · subst hav; exact mem_posSet_iff.mp hv
      · simpa [g, hav] using ha
    have hb' : b ∈ posSet f := by
      rw [mem_posSet_iff] at hb ⊢
      by_cases hbv : b = v
      · subst hbv; exact mem_posSet_iff.mp hv
      · simpa [g, hbv] using hb
    have hstep : ∀ {b₀ : V}, b₀ ∈ posSet f → b₀ ≠ v →
        x ∈ fNeighborhood G g v → x ∈ fNeighborhood G f b₀ →
        x ∈ fBoundary G g v ∩ fBoundary G f b₀ := by
      intro b₀ hb₀ hbv hxv hxb₀
      dsimp only [g] at hxv
      rw [mem_fNeighborhood_iff, Function.update_self] at hxv
      rcases eq_or_lt_of_le hxv with hxeq | hxlt
      · have hxb₀_eq : G.edist x b₀ = (f b₀ : ℕ∞) := by
          apply le_antisymm (mem_fNeighborhood_iff.mp hxb₀)
          by_contra hltb
          push Not at hltb
          obtain ⟨p, hp⟩ := (hG v x).exists_walk_length_eq_dist
          have hdist_vx : G.dist v x = f v + 1 := by
            have hcoe : (G.dist v x : ℕ∞) = (f v + 1 : ℕ) := by
              rw [(hG v x).coe_dist_eq_edist, G.edist_comm, hxeq]
            exact Nat.cast_injective hcoe
          have hp_len : p.length = f v + 1 := hp.trans hdist_vx
          let y := p.getVert (f v)
          have hadj_yx : G.Adj y x := by
            have h := p.adj_getVert_succ (by omega : f v < p.length)
            rwa [show f v + 1 = p.length by omega, Walk.getVert_length] at h
          have hy_dist : G.dist v y = f v := dist_getVert_of_length_eq_dist hp (by omega)
          have hy_bd : y ∈ fBoundary G f v :=
            (mem_fBoundary_iff_dist_of_connected hG).mpr hy_dist
          have hy_priv : y ∈ fPrivateBoundary G f v := hemp hy_bd
          rw [mem_fPrivateBoundary_iff] at hy_priv
          apply hy_priv.2 ⟨b₀, ?_⟩
          rw [hears_iff, Function.update_of_ne hbv]
          refine ⟨hb₀, ?_⟩
          have htri : G.edist y b₀ ≤ G.edist y x + G.edist x b₀ := G.edist_triangle
          rw [edist_eq_one_iff_adj.mpr hadj_yx, add_comm] at htri
          exact htri.trans (add_one_le_natCast_of_lt hltb)
        dsimp only [g]
        rw [Set.mem_inter_iff, mem_fBoundary_iff, mem_fBoundary_iff, Function.update_self]
        exact ⟨by simpa using hxeq, hxb₀_eq⟩
      · have hxle : G.edist x v ≤ (f v : ℕ∞) := by
          cases hd : G.edist x v with
          | top => rw [hd] at hxlt; exact absurd hxlt (by simp)
          | coe d =>
            rw [hd, Nat.cast_lt] at hxlt
            rw [Nat.cast_le]; omega
        have hbd := hf.2 v hv b₀ hb₀ hbv.symm ⟨hxle, hxb₀⟩
        have hxpb := hemp hbd.1
        rw [mem_fPrivateBoundary_iff] at hxpb
        exfalso
        apply hxpb.2 ⟨b₀, ?_⟩
        rw [hears_iff, Function.update_of_ne hbv]
        exact ⟨hb₀, hxb₀⟩
    by_cases hav : a = v
    · subst hav
      have hmem := hstep hb' hab.symm hxa (by simpa [g, hab.symm] using hxb)
      simpa [g, hab.symm] using hmem
    · by_cases hbv : b = v
      · subst hbv
        have hmem := hstep ha' hab hxb (by simpa [g, hav] using hxa)
        exact ⟨by simpa [g, hav] using hmem.2, hmem.1⟩
      · have hmem := hf.2 a ha' b hb' hab ⟨by simpa [g, hav] using hxa,
          by simpa [g, hbv] using hxb⟩
        simpa [mem_fBoundary_iff, g, hav, hbv] using hmem
  exact hno ⟨g, hbn, hlt⟩

private lemma isMaximalBnIndep_of_isDominating_and {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} (hf : IsBnIndep G f) (hdom : IsDominatingBroadcast G f)
    (hdisj : (∃ v, posSet f = {v}) ∨
      ∀ v ∈ posSet f, (fBoundary G f v \ fPrivateBoundary G f v).Nonempty) :
    IsMaximalBnIndep G f := by
  classical
  rw [isMaximalBnIndep_iff]
  refine ⟨hf, ?_⟩
  rintro ⟨g, hg, hlt⟩
  obtain ⟨hle, z, hz⟩ := Pi.lt_def.mp hlt
  by_cases hcase : ∃ v ∈ posSet f, f v < g v
  · obtain ⟨v, hv, hfv⟩ := hcase
    rcases hdisj with ⟨v₀, hv₀⟩ | hall
    · have hv_eq : v = v₀ := by
        have hv' : v ∈ ({v₀} : Set V) := hv₀ ▸ hv
        exact Set.mem_singleton_iff.mp hv'
      subst hv_eq
      have hecc : compEccent G v ≤ (f v : ℕ∞) := by
        rw [compEccent_def, iSup_le_iff]
        rintro ⟨x, _⟩
        obtain ⟨w, hw⟩ := hdom.hears x
        have hw' : w ∈ ({v} : Set V) := hv₀ ▸ hw.pos
        rw [Set.mem_singleton_iff] at hw'
        subst hw'
        simpa [G.edist_comm] using hw.edist_le
      have hgv := (hg.1 v).trans hecc
      rw [Nat.cast_le] at hgv
      omega
    · obtain ⟨u, huB, huPB⟩ := hall v hv
      rw [mem_fPrivateBoundary_iff] at huPB
      have huN : u ∈ fNeighborhood G f v := fBoundary_subset_fNeighborhood G f v huB
      have hex : ∃ w, Hears G (Function.update f v (f v - 1)) u w := by
        by_contra hnot; exact huPB ⟨huN, hnot⟩
      obtain ⟨w, hw⟩ := hex
      have hwv : w ≠ v := by
        rintro rfl
        rw [hears_iff, Function.update_self, mem_fBoundary_iff.mp huB, Nat.cast_le] at hw
        rw [mem_posSet_iff] at hv
        omega
      rw [hears_iff, Function.update_of_ne hwv] at hw
      have hvw_mem : u ∈ fNeighborhood G g v ∩ fNeighborhood G g w :=
        ⟨(mem_fNeighborhood_iff.mp huN).trans (Nat.cast_le.mpr (hle v)),
          hw.2.trans (Nat.cast_le.mpr (hle w))⟩
      have hbd := (hg.2 v (lt_of_lt_of_le hv (hle v)) w (lt_of_lt_of_le hw.1 (hle w))
        hwv.symm hvw_mem).1
      rw [mem_fBoundary_iff, mem_fBoundary_iff.mp huB, Nat.cast_inj] at hbd
      omega
  · push Not at hcase
    have hnz : z ∉ posSet f := fun hz' ↦ absurd (hcase z hz') (not_le.mpr hz)
    have hfz0 : f z = 0 := by rw [mem_posSet_iff, not_lt, Nat.le_zero] at hnz; exact hnz
    have hgz_pos : 0 < g z := by omega
    obtain ⟨v, hv⟩ := hdom.hears z
    have hgv : g v = f v := Nat.le_antisymm (hcase v hv.pos) (hle v)
    have hzv : z ≠ v := by rintro rfl; omega
    have hgv_pos : v ∈ posSet g := by rw [mem_posSet_iff, hgv]; exact hv.pos
    rcases eq_or_lt_of_le hv.edist_le with heq | hlt_zv
    · have hdist_zv : G.dist z v = f v := by
        have hcoe : (G.dist z v : ℕ∞) = (f v : ℕ) := by
          rw [(hG z v).coe_dist_eq_edist, heq]
        exact Nat.cast_injective hcoe
      obtain ⟨p, hp⟩ := (hG z v).exists_walk_length_eq_dist
      have hp_pos : 0 < p.length := by
        rw [hp, hdist_zv]; exact hv.pos
      have hp_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hp_pos
      let x := p.snd
      have hadj_zx : G.Adj z x := p.adj_snd hp_nil
      have hx_dist_v : G.dist x v = f v - 1 := by
        have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_drop 1)
        change p.tail.length = G.dist x v at hsub
        have hl1 := p.length_tail_add_one hp_nil
        omega
      have hxv_edist : G.edist x v = ((f v - 1 : ℕ) : ℕ∞) := by
        rw [← (hG x v).coe_dist_eq_edist, hx_dist_v]
      have hxz_edist : G.edist x z = 1 := edist_eq_one_iff_adj.mpr hadj_zx.symm
      have hxv_le : G.edist x v ≤ (g v : ℕ∞) := by
        rw [hxv_edist, hgv, Nat.cast_le]; omega
      have hxz_le : G.edist x z ≤ (g z : ℕ∞) := by
        rw [hxz_edist]; exact_mod_cast hgz_pos
      have hbd := (hg.2 z hgz_pos v hgv_pos hzv ⟨hxz_le, hxv_le⟩).2
      rw [mem_fBoundary_iff, hxv_edist, hgv, Nat.cast_inj] at hbd
      have hfv_pos : 0 < f v := hv.pos
      omega
    · have hbd := (hg.2 z hgz_pos v hgv_pos hzv
        ⟨mem_fNeighborhood_self G g z, hlt_zv.le.trans (by rw [hgv])⟩).2
      rw [mem_fBoundary_iff, hgv] at hbd
      exact absurd (hbd ▸ hlt_zv) (lt_irrefl _)

/-- **Characterization of maximal boundary-independent broadcasts** on a nontrivial connected
graph: `f` is maximal boundary-independent iff `f` is dominating and either `posSet f` is a
singleton or every broadcasting vertex has a boundary vertex outside its private boundary. -/
theorem isMaximalBnIndep_iff_isDominating_and [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hf : IsBnIndep G f) :
    IsMaximalBnIndep G f ↔
      IsDominatingBroadcast G f ∧
        ((∃ v, posSet f = {v}) ∨
          ∀ v ∈ posSet f, (fBoundary G f v \ fPrivateBoundary G f v).Nonempty) := by
  refine ⟨fun hmax ↦ ?_, fun ⟨hdom, hdisj⟩ ↦ isMaximalBnIndep_of_isDominating_and hG hf hdom hdisj⟩
  have hdom := isDominatingBroadcast_of_isMaximalBnIndep hG hmax
  refine ⟨hdom, ?_⟩
  by_cases hsing : ∃ v, posSet f = {v}
  · exact Or.inl hsing
  · exact Or.inr (boundary_sdiff_privateBoundary_nonempty_of_isMaximalBnIndep hG hmax hsing)

/-- **Unique edge coverage**: under a boundary-independent broadcast, every edge remaining in
`G - uncoveredEdges G f` is covered by a unique vertex. -/
theorem existsUnique_coversEdge_of_adj_deleteEdges {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsBnIndep G f) {u v : V} (hadj : (G.deleteEdges (uncoveredEdges G f)).Adj u v) :
    ∃! x, CoversEdge G f x u v := by
  obtain ⟨x, hx⟩ := deleteEdges_uncoveredEdges_adj_iff.mp hadj
  exact ⟨x, hx, fun y hy ↦ hf.eq_of_coversEdge hy hx⟩

/-- Every vertex in `fNeighborhood G f v` (`v ∈ posSet f`) is reachable from `v` in the graph
obtained by deleting all uncovered edges. -/
theorem reachable_deleteEdges_of_mem_fNeighborhood {G : SimpleGraph V} {f : V → ℕ}
    {v u : V} (hv : v ∈ posSet f) (hu : u ∈ fNeighborhood G f v) :
    (G.deleteEdges (uncoveredEdges G f)).Reachable v u := by
  have hrvu : G.Reachable v u :=
    (G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu)).symm
  obtain ⟨p, hp⟩ := hrvu.exists_walk_length_eq_dist
  have hplen : p.length ≤ f v := by
    rw [hp]
    have hcoe : (G.dist v u : ℕ∞) ≤ (f v : ℕ∞) := by
      rwa [hrvu.coe_dist_eq_edist, G.edist_comm]
    exact Nat.cast_le.mp hcoe
  suffices hwalk : ∀ (k : ℕ), k ≤ p.length →
      (G.deleteEdges (uncoveredEdges G f)).Reachable v (p.getVert k) by
    simpa using hwalk p.length le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    refine (ih (by omega)).trans (Adj.reachable ?_)
    rw [deleteEdges_uncoveredEdges_adj_iff]
    have hm : m ≤ p.length := by omega
    have hrm : G.Reachable v (p.getVert m) := (p.take m).reachable
    have hrm1 : G.Reachable v (p.getVert (m + 1)) := (p.take (m + 1)).reachable
    have hdm : G.dist v (p.getVert m) = m := dist_getVert_of_length_eq_dist hp hm
    have hdm1 : G.dist v (p.getVert (m + 1)) = m + 1 := dist_getVert_of_length_eq_dist hp hk
    refine ⟨v, p.adj_getVert_succ (by omega), hv, ?_, ?_, ?_⟩
    · rw [mem_fNeighborhood_iff, G.edist_comm, ← hrm.coe_dist_eq_edist, hdm, Nat.cast_le]
      omega
    · rw [mem_fNeighborhood_iff, G.edist_comm, ← hrm1.coe_dist_eq_edist, hdm1, Nat.cast_le]
      omega
    · rintro ⟨hm_bd, _⟩
      rw [mem_fBoundary_iff, G.edist_comm, ← hrm.coe_dist_eq_edist, hdm, Nat.cast_inj] at hm_bd
      omega

private lemma boundary_sdiff_privateBoundary_nonempty_of_walk {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsBnIndep G f) {v w u : V} (hv : v ∈ posSet f)
    (q : (G.deleteEdges (uncoveredEdges G f)).Walk u w) (hw : w ∈ posSet f) (hwv : w ≠ v)
    (hu : u ∈ fNeighborhood G f v) :
    (fBoundary G f v \ fPrivateBoundary G f v).Nonempty := by
  classical
  induction q with
  | nil =>
    have hbd := (hf.2 v hv _ hw hwv.symm ⟨hu, mem_fNeighborhood_self G f _⟩).2
    rw [mem_fBoundary_iff, G.edist_self] at hbd
    have hfw0 : f _ = 0 := Nat.cast_eq_zero.mp hbd.symm
    rw [mem_posSet_iff] at hw
    omega
  | @cons u z w hadj q' ih =>
    obtain ⟨x, hcov⟩ := deleteEdges_uncoveredEdges_adj_iff.mp hadj
    by_cases hxv : x = v
    · subst hxv
      exact ih hw hwv hcov.2.2.2.1
    · have hbd := (hf.2 v hv x hcov.pos (Ne.symm hxv) ⟨hu, hcov.2.2.1⟩).1
      refine ⟨u, hbd, fun huPB ↦ ?_⟩
      rw [mem_fPrivateBoundary_iff] at huPB
      apply huPB.2 ⟨x, ?_⟩
      rw [hears_iff, Function.update_of_ne hxv]
      exact ⟨hcov.pos, mem_fNeighborhood_iff.mp hcov.2.2.1⟩

/-- **Component characterization of maximal boundary-independent broadcasts**: when `f` has at
least two broadcasting vertices on a connected graph `G`, `f` is maximal boundary-independent iff
every connected component of `G - uncoveredEdges G f` contains at least two broadcasting
vertices. -/
theorem isMaximalBnIndep_iff_forall_component_uncoveredEdges {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hf : IsBnIndep G f)
    (h2 : ∃ u ∈ posSet f, ∃ v ∈ posSet f, u ≠ v) :
    IsMaximalBnIndep G f ↔
      ∀ C : (G.deleteEdges (uncoveredEdges G f)).ConnectedComponent,
        ∃ u ∈ C.supp ∩ posSet f, ∃ v ∈ C.supp ∩ posSet f, u ≠ v := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := h2
  have : Nontrivial V := ⟨⟨u₀, v₀, huv₀⟩⟩
  have hnonsing : ¬ ∃ v, posSet f = {v} := by
    rintro ⟨v, hv⟩
    have hu' : u₀ = v := Set.mem_singleton_iff.mp (hv ▸ hu₀)
    have hv' : v₀ = v := Set.mem_singleton_iff.mp (hv ▸ hv₀)
    exact huv₀ (hu'.trans hv'.symm)
  rw [isMaximalBnIndep_iff_isDominating_and hG hf]
  simp only [hnonsing, false_or]
  let H := G.deleteEdges (uncoveredEdges G f)
  constructor
  · rintro ⟨hdom, hbd⟩ C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨v, hv⟩ := hdom.hears x
    have hv_reach : H.Reachable v x :=
      reachable_deleteEdges_of_mem_fNeighborhood hv.pos (mem_fNeighborhood_iff.mpr hv.edist_le)
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.sound hv_reach).trans ((ConnectedComponent.mem_supp_iff _ _).mp hx))
    obtain ⟨y, hyB, hyPB⟩ := hbd v hv.pos
    have hyN : y ∈ fNeighborhood G f v := fBoundary_subset_fNeighborhood G f v hyB
    have hy_reach : H.Reachable v y := reachable_deleteEdges_of_mem_fNeighborhood hv.pos hyN
    have hyC : y ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.sound hy_reach.symm).trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hvC))
    rw [mem_fPrivateBoundary_iff] at hyPB
    have hex : ∃ w, Hears G (Function.update f v (f v - 1)) y w := by
      by_contra hnot; exact hyPB ⟨hyN, hnot⟩
    obtain ⟨w, hw⟩ := hex
    have hwv : w ≠ v := by
      rintro rfl
      rw [hears_iff, Function.update_self, mem_fBoundary_iff.mp hyB, Nat.cast_le] at hw
      have := hv.pos
      omega
    rw [hears_iff, Function.update_of_ne hwv] at hw
    have hw_reach : H.Reachable w y :=
      reachable_deleteEdges_of_mem_fNeighborhood hw.1 (mem_fNeighborhood_iff.mpr hw.2)
    have hwC : w ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.sound hw_reach).trans ((ConnectedComponent.mem_supp_iff _ _).mp hyC))
    exact ⟨v, ⟨hvC, hv.pos⟩, w, ⟨hwC, hw.1⟩, hwv.symm⟩
  · intro hcomp
    have hdom : IsDominatingBroadcast G f := by
      rw [isDominatingBroadcast_def, Set.eq_empty_iff_forall_notMem]
      refine ⟨hf.1, fun u hu ↦ ?_⟩
      rw [mem_unheardSet_iff] at hu
      obtain ⟨v, ⟨hvC, hvpos⟩, _⟩ := hcomp (H.connectedComponentMk u)
      have hreach : H.Reachable u v :=
        ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hvC).symm
      obtain ⟨q⟩ := hreach
      cases q with
      | nil => exact hu ⟨u, Hears.self_of_pos hvpos⟩
      | @cons _ z _ hadj _ =>
        obtain ⟨x, hcov⟩ := deleteEdges_uncoveredEdges_adj_iff.mp hadj
        exact hu ⟨x, hcov.pos, mem_fNeighborhood_iff.mp hcov.2.2.1⟩
    refine ⟨hdom, fun v hv ↦ ?_⟩
    obtain ⟨a, ⟨haC, hapos⟩, b, ⟨hbC, hbpos⟩, hab⟩ := hcomp (H.connectedComponentMk v)
    obtain ⟨w, hwC, hwpos, hwv⟩ : ∃ w ∈ (H.connectedComponentMk v).supp, w ∈ posSet f ∧ w ≠ v := by
      by_cases hav : a = v
      · exact ⟨b, hbC, hbpos, hav ▸ hab.symm⟩
      · exact ⟨a, haC, hapos, hav⟩
    have hreach : H.Reachable v w :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hwC).symm
    obtain ⟨q⟩ := hreach
    exact boundary_sdiff_privateBoundary_nonempty_of_walk hf hv q hwpos hwv
      (mem_fNeighborhood_self G f v)

/-- `2 ≤ (posFinset f).card` iff `f` has at least two distinct broadcasting vertices. -/
theorem two_le_card_posFinset_iff [Fintype V] {f : V → ℕ} :
    2 ≤ (posFinset f).card ↔ ∃ u ∈ posSet f, ∃ v ∈ posSet f, u ≠ v := by
  rw [show (2 ≤ (posFinset f).card) ↔ 1 < (posFinset f).card by omega, Finset.one_lt_card]
  simp only [mem_posFinset]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, v, hv, huv⟩,
    fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, v, hv, huv⟩⟩

/-- Finite-graph cardinality version of the component maximality characterization: when
`2 ≤ (posFinset f).card`, `f` is maximal boundary-independent iff every connected component of
`G - uncoveredEdges G f` contains at least `2` broadcasting vertices. -/
theorem isMaximalBnIndep_iff_forall_component_ncard [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → ℕ} (hf : IsBnIndep G f) (h2 : 2 ≤ (posFinset f).card) :
    IsMaximalBnIndep G f ↔
      ∀ C : (G.deleteEdges (uncoveredEdges G f)).ConnectedComponent,
        2 ≤ (C.supp ∩ posSet f).ncard := by
  classical
  rw [isMaximalBnIndep_iff_forall_component_uncoveredEdges hG hf (two_le_card_posFinset_iff.mp h2)]
  refine forall_congr' fun C ↦ ?_
  rw [Set.ncard_eq_toFinset_card', show (2 ≤ (C.supp ∩ posSet f).toFinset.card) ↔
    1 < (C.supp ∩ posSet f).toFinset.card by omega, Finset.one_lt_card]
  simp only [Set.mem_toFinset]

end MaximalityAndCoverage

/-! ### 3. Spanning-Tree Upper Bound -/

section UpperBound

variable {V : Type*}

private noncomputable def coveredEdgeFinset [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
    (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ ∃ a b, e = s(a, b) ∧ CoversEdge G f v a b

private lemma mem_coveredEdgeFinset [Fintype V] {G : SimpleGraph V} {f : V → ℕ} {v : V}
    {e : Sym2 V} :
    e ∈ coveredEdgeFinset G f v ↔ ∃ a b, e = s(a, b) ∧ CoversEdge G f v a b := by
  classical
  simp [coveredEdgeFinset]

private lemma coveredEdgeFinset_subset_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (f : V → ℕ) (v : V) :
    coveredEdgeFinset G f v ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨a, b, rfl, hcov⟩ := mem_coveredEdgeFinset.mp he
  exact G.mem_edgeFinset.mpr hcov.adj

private lemma pairwiseDisjoint_coveredEdgeFinset [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsBnIndep G f) :
    (posFinset f : Set V).PairwiseDisjoint (coveredEdgeFinset G f) := by
  intro u _ v _ huv
  change Disjoint (coveredEdgeFinset G f u) (coveredEdgeFinset G f v)
  rw [Finset.disjoint_left]
  intro e heu hev
  obtain ⟨a, b, rfl, hcov_u⟩ := mem_coveredEdgeFinset.mp heu
  obtain ⟨c, d, hmk, hcov_v⟩ := mem_coveredEdgeFinset.mp hev
  rw [Sym2.eq_iff] at hmk
  have hcov_v' : CoversEdge G f v a b := by
    rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcov_v
    · exact hcov_v.symm
  exact huv (hf.eq_of_coversEdge hcov_u hcov_v')

private lemma le_card_coveredEdgeFinset [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hbc : IsBroadcast G f) {v : V} (hv : v ∈ posFinset f) :
    f v ≤ (coveredEdgeFinset G f v).card := by
  have hfin : Finite {u : V // G.Reachable v u} := inferInstance
  have hne : Nonempty {u : V // G.Reachable v u} := ⟨⟨v, Reachable.refl v⟩⟩
  obtain ⟨⟨z, hrz⟩, hmax⟩ := exists_eq_ciSup_of_finite (f := fun u : {u : V // G.Reachable v u} ↦
    G.edist v u.1)
  have hfv_le : f v ≤ G.dist v z := by
    have h1 := (isBroadcast_iff.mp hbc v).trans hmax.symm.le
    rw [← hrz.coe_dist_eq_edist, Nat.cast_le] at h1
    exact h1
  obtain ⟨p, hp, hplen⟩ := hrz.exists_path_of_dist
  have hfn_le : f v ≤ p.length := hfv_le.trans hplen.symm.le
  let g : Fin (f v) → Sym2 V := fun i ↦ p.edges[i.1]'(by rw [Walk.length_edges]; omega)
  have hinj : Function.Injective g := fun i j hij ↦ by
    have hnd := Walk.edges_nodup_of_support_nodup hp.support_nodup
    have hfin : (⟨i.1, by rw [Walk.length_edges]; omega⟩ : Fin p.edges.length) =
        ⟨j.1, by rw [Walk.length_edges]; omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hij
    exact Fin.ext (congrArg (Fin.val : Fin p.edges.length → ℕ) hfin)
  have hmem : ∀ i : Fin (f v), g i ∈ coveredEdgeFinset G f v := fun i ↦ by
    have hil : i.1 < p.length := by omega
    have hedges : g i = s(p.getVert i.1, p.getVert (i.1 + 1)) :=
      p.getElem_edges (by rw [Walk.length_edges]; exact hil)
    rw [hedges, mem_coveredEdgeFinset]
    have hrm : G.Reachable v (p.getVert i.1) := (p.take i.1).reachable
    have hrm1 : G.Reachable v (p.getVert (i.1 + 1)) := (p.take (i.1 + 1)).reachable
    have hdm : G.dist v (p.getVert i.1) = i.1 :=
      dist_getVert_of_length_eq_dist hplen (by omega)
    have hdm1 : G.dist v (p.getVert (i.1 + 1)) = i.1 + 1 :=
      dist_getVert_of_length_eq_dist hplen (by omega)
    refine ⟨p.getVert i.1, p.getVert (i.1 + 1), rfl, p.adj_getVert_succ hil,
      mem_posFinset.mp hv, ?_, ?_, ?_⟩
    · rw [mem_fNeighborhood_iff, G.edist_comm, ← hrm.coe_dist_eq_edist, hdm, Nat.cast_le]
      omega
    · rw [mem_fNeighborhood_iff, G.edist_comm, ← hrm1.coe_dist_eq_edist, hdm1, Nat.cast_le]
      omega
    · rintro ⟨hbd, _⟩
      rw [mem_fBoundary_iff, G.edist_comm, ← hrm.coe_dist_eq_edist, hdm, Nat.cast_inj] at hbd
      omega
  simpa using Fintype.card_le_of_injective (fun i : Fin (f v) ↦ (⟨g i, hmem i⟩ :
    ↥(coveredEdgeFinset G f v))) fun i j h ↦ hinj (congrArg Subtype.val h)

/-- On any finite graph, the weight of a boundary-independent broadcast is at most the number of
edges of the graph. -/
theorem IsBnIndep.broadcastWeight_le_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {f : V → ℕ} (hf : IsBnIndep G f) :
    broadcastWeight f ≤ G.edgeFinset.card := by
  classical
  calc
    broadcastWeight f = ∑ v ∈ posFinset f, f v := broadcastWeight_eq_sum_posFinset f
    _ ≤ ∑ v ∈ posFinset f, (coveredEdgeFinset G f v).card :=
      Finset.sum_le_sum fun v hv ↦ le_card_coveredEdgeFinset hf.1 hv
    _ = ((posFinset f).biUnion (coveredEdgeFinset G f)).card :=
      (Finset.card_biUnion (pairwiseDisjoint_coveredEdgeFinset hf)).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ ↦
      coveredEdgeFinset_subset_edgeFinset f v)

/-- For any spanning tree `T ≤ G` of a finite graph `G`, `α_bn(G) ≤ α_bn(T)`. -/
theorem bnIndepBroadcastNum_le_spanningTree [Fintype V] {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) : bnIndepBroadcastNum G ≤ bnIndepBroadcastNum T := by
  obtain ⟨f, hf, hwt⟩ := exists_isAlphaBnBroadcast G
  rw [← hwt]
  exact (hf.of_le_of_connected hTG hT.connected).broadcastWeight_le

/-- For any finite tree `T` of order `n`, `α_bn(T) ≤ n - 1`. -/
theorem IsTree.bnIndepBroadcastNum_le_card_sub_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : bnIndepBroadcastNum T ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨f, hf, hwt⟩ := exists_isAlphaBnBroadcast T
  have he := hT.card_edgeFinset
  have hle := hf.broadcastWeight_le_card_edgeFinset
  rw [hwt] at hle
  omega

/-- For any finite connected graph `G` of order `n`, `α_bn(G) ≤ n - 1`. -/
theorem bnIndepBroadcastNum_le_card_sub_one_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : bnIndepBroadcastNum G ≤ Fintype.card V - 1 := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (bnIndepBroadcastNum_le_spanningTree hTG hT).trans
    (IsTree.bnIndepBroadcastNum_le_card_sub_one hT)

end UpperBound

/-! ### 4. Equality Characterization: Paths and Generalized Spiders -/

section EqualityCharacterization

variable {V : Type*}

/-- Exact boundary independence broadcast number of a spider graph with positive arm lengths:
`α_bn(spiderGraph arms) = ∑ i, arms i`. -/
theorem bnIndepBroadcastNum_spiderGraph {ι : Type*} [Fintype ι] (arms : ι → ℕ)
    (hpos : ∀ i, 0 < arms i) :
    bnIndepBroadcastNum (spiderGraph arms) = ∑ i : ι, arms i := by
  classical
  let T := spiderGraph arms
  have hT : T.IsTree := isTree_spiderGraph arms
  have hle : bnIndepBroadcastNum T ≤ ∑ i : ι, arms i := by
    have := IsTree.bnIndepBroadcastNum_le_card_sub_one hT
    rwa [Fintype.card_option, Fintype.card_sigma,
      Finset.sum_congr rfl (fun i _ ↦ Fintype.card_fin (arms i)), Nat.add_sub_cancel] at this
  let f : Option (Σ i : ι, Fin (arms i)) → ℕ := fun
    | none => 0
    | some ⟨i, k⟩ => if k.1 + 1 = arms i then arms i else 0
  have hbc : IsBroadcast T f := by
    rw [isBroadcast_iff]
    rintro (none | ⟨i, k⟩)
    · simp [f]
    · by_cases htip : k.1 + 1 = arms i
      · have hdist : T.edist (some ⟨i, k⟩) none = (arms i : ℕ∞) := by
          rw [← (hT.connected (some ⟨i, k⟩) none).coe_dist_eq_edist,
            dist_spiderGraph_some_none, htip]
        have hcmp := hdist.symm.le.trans (edist_le_compEccent_of_reachable
          (hT.connected (some ⟨i, k⟩) none))
        simpa [f, htip] using hcmp
      · simp [f, htip]
  have hbn : IsBnIndep T f := by
    rw [isBnIndep_iff]
    refine ⟨hbc, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
    rcases u with none | ⟨i, k⟩
    · simp [mem_posSet_iff, f] at hu
    rcases v with none | ⟨j, l⟩
    · simp [mem_posSet_iff, f] at hv
    have hki : k.1 + 1 = arms i := by
      by_contra h; simp [mem_posSet_iff, f, h] at hu
    have hlj : l.1 + 1 = arms j := by
      by_contra h; simp [mem_posSet_iff, f, h] at hv
    have hij : i ≠ j := by
      rintro rfl
      apply huv
      congr 2
      exact Fin.ext (by omega)
    have hf_u : f (some ⟨i, k⟩) = arms i := by simp [f, hki]
    have hf_v : f (some ⟨j, l⟩) = arms j := by simp [f, hlj]
    rcases x with none | ⟨m, r⟩
    · rw [Set.mem_inter_iff, mem_fBoundary_iff_dist_of_connected hT.connected,
        mem_fBoundary_iff_dist_of_connected hT.connected, hf_u, hf_v,
        dist_spiderGraph_some_none, dist_spiderGraph_some_none]
      exact ⟨hki, hlj⟩
    · rw [mem_fNeighborhood_iff_dist_of_connected hT.connected, hf_u] at hxu
      rw [mem_fNeighborhood_iff_dist_of_connected hT.connected, hf_v] at hxv
      by_cases hmi : m = i
      · subst hmi
        rw [dist_spiderGraph_some_ne arms hij.symm l r] at hxv
        omega
      · rw [dist_spiderGraph_some_ne arms (Ne.symm hmi) k r] at hxu
        omega
  have hwt : broadcastWeight f = ∑ i : ι, arms i := by
    rw [broadcastWeight_def, Fintype.sum_option, Fintype.sum_sigma]
    have hzero : f none = 0 := rfl
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 0 < arms i := hpos i
    let tip : Fin (arms i) := ⟨arms i - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem tip (Finset.mem_univ tip)]
    · have htip : tip.1 + 1 = arms i := by simp [tip]; omega
      simp [f, htip]
    · intro k _ hk
      have hne : k.1 + 1 ≠ arms i := fun heq ↦ hk (Fin.ext (by simp [tip]; omega))
      simp [f, hne]
  exact le_antisymm hle (hwt ▸ hbn.broadcastWeight_le)

/-- A finite connected graph is starlike iff it is isomorphic to a path graph or a generalized
spider with at least `3` positive-length legs. -/
theorem isStarlike_iff_path_or_spider [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.IsStarlike ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        (∃ (k : ℕ) (_ : 3 ≤ k) (arms : Fin k → ℕ),
          (∀ i, 0 < arms i) ∧ Nonempty (G ≃g spiderGraph arms)) := by
  classical
  constructor
  · intro hS
    by_cases hne : G.branchVertexSet.Nonempty
    · obtain ⟨c, hc⟩ := hne
      have hnc : ∀ v : V, v ≠ c → ¬ G.IsBranchVertex v := fun v hv hbv ↦
        hv (hS.subsingleton_branchVertexSet hbv hc)
      obtain ⟨arms, hpos, e, _⟩ :=
        hS.isTree.exists_iso_spiderGraph_of_forall_ne_not_isBranchVertex c hnc
      have h3 : 3 ≤ Nat.card ↥(G.neighborSet c) := by
        rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
        exact isBranchVertex_iff_three_le_degree.mp (G.mem_branchVertexSet_iff.mp hc)
      exact Or.inr ⟨Nat.card ↥(G.neighborSet c), h3, arms, hpos, ⟨e⟩⟩
    · have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
        have hnb : ¬ G.IsBranchVertex v := fun hbv ↦ hne ⟨v, hbv⟩
        rw [isBranchVertex_iff_three_le_degree] at hnb
        omega
      exact Or.inl (hS.isTree.nonempty_iso_pathGraph_of_degree_le_two hdeg)
  · rintro (he | ⟨k, _, arms, _, he⟩)
    · obtain ⟨e⟩ := he
      have : Nonempty V := hG.nonempty
      exact e.isStarlike_iff.mpr (isStarlike_pathGraph Fintype.card_ne_zero)
    · obtain ⟨e⟩ := he
      exact e.isStarlike_iff.mpr (isStarlike_spiderGraph arms)

/-- Every finite starlike tree of order `n` has `α_bn(T) = n - 1`. -/
theorem IsStarlike.bnIndepBroadcastNum_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.IsStarlike) : bnIndepBroadcastNum G = Fintype.card V - 1 := by
  classical
  obtain ⟨r, arms, hpos, ⟨e⟩⟩ := hG.exists_iso_spiderGraph
  rw [iso_bnIndepBroadcastNum_eq e, bnIndepBroadcastNum_spiderGraph arms hpos,
    Fintype.card_congr e.toEquiv, Fintype.card_option, Fintype.card_sigma]
  simp

private lemma exists_path_fNeighborhood_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f : V → ℕ} (hf : IsBnIndep T f) {v : V} (hv : v ∈ posFinset f)
    (hcard : (coveredEdgeFinset T f v).card = f v) :
    ∃ (b : V) (p : T.Walk v b), p.IsPath ∧ p.length = f v ∧
      (∀ i ≤ f v, T.dist v (p.getVert i) = i) ∧
      fNeighborhood T f v = {x | ∃ i ≤ f v, x = p.getVert i} := by
  classical
  have hfin : Finite {u : V // T.Reachable v u} := inferInstance
  have hne : Nonempty {u : V // T.Reachable v u} := ⟨⟨v, Reachable.refl v⟩⟩
  obtain ⟨⟨z, hrz⟩, hmax⟩ := exists_eq_ciSup_of_finite (f := fun u : {u : V // T.Reachable v u} ↦
    T.edist v u.1)
  have hfv_le : f v ≤ T.dist v z := by
    have h1 := (isBroadcast_iff.mp hf.1 v).trans hmax.symm.le
    rw [← hrz.coe_dist_eq_edist, Nat.cast_le] at h1
    exact h1
  obtain ⟨q, _, hqlen⟩ := hrz.exists_path_of_dist
  have hfn_le : f v ≤ q.length := hfv_le.trans hqlen.symm.le
  let b := q.getVert (f v)
  let p := q.take (f v)
  have hplen : p.length = f v := by simp [p, hfn_le]
  have hp_dist : ∀ i ≤ f v, T.dist v (p.getVert i) = i := fun i hi ↦ by
    have h1 : p.getVert i = q.getVert i := by simp [p, hi]
    rw [h1]
    exact dist_getVert_of_length_eq_dist hqlen (hi.trans hfn_le)
  have hpb_dist : T.dist v b = f v := by
    simpa [b, p] using hp_dist (f v) le_rfl
  have hp : p.IsPath := p.isPath_of_length_eq_dist (hplen.trans hpb_dist.symm)
  let N : Finset V := (fNeighborhood T f v).toFinset
  let S : Finset V := (Finset.range (f v + 1)).image p.getVert
  have hSN : S ⊆ N := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    rw [Set.mem_toFinset, mem_fNeighborhood_iff_dist_of_connected hT.connected,
      hp_dist i (by omega)]
    omega
  have hS_card : S.card = f v + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
  have hvN : v ∈ N := Set.mem_toFinset.mpr (mem_fNeighborhood_self T f v)
  have hN_card_le : N.card ≤ f v + 1 := by
    choose pathOf hpathOf using fun x : V ↦ hT.connected.exists_isPath x v
    let edgeOf : V → Sym2 V := fun x ↦ s(x, (pathOf x).snd)
    have hmemE : ∀ x ∈ N.erase v, edgeOf x ∈ coveredEdgeFinset T f v := fun x hx ↦ by
      rw [Finset.mem_erase, Set.mem_toFinset,
        mem_fNeighborhood_iff_dist_of_connected hT.connected] at hx
      have hnil : ¬ (pathOf x).Nil := Walk.not_nil_of_ne hx.1
      have hadj : T.Adj x (pathOf x).snd := (pathOf x).adj_snd hnil
      have hdist_x : T.dist v x = (pathOf x).length := by
        rw [SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath (hpathOf x)]
      have hdist_y : T.dist v (pathOf x).snd + 1 = T.dist v x := by
        rw [SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath (hpathOf x).tail, hdist_x,
          Walk.length_tail_add_one hnil]
      rw [mem_coveredEdgeFinset]
      refine ⟨x, (pathOf x).snd, rfl, hadj, mem_posFinset.mp hv,
        (mem_fNeighborhood_iff_dist_of_connected hT.connected).mpr hx.2,
        (mem_fNeighborhood_iff_dist_of_connected hT.connected).mpr (by omega), fun ⟨_, hyB⟩ ↦ ?_⟩
      rw [mem_fBoundary_iff_dist_of_connected hT.connected] at hyB
      omega
    have hinjE : Set.InjOn edgeOf (N.erase v : Set V) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hx₁ hx₂
      have hnil₁ : ¬ (pathOf x₁).Nil := Walk.not_nil_of_ne hx₁.1
      have hnil₂ : ¬ (pathOf x₂).Nil := Walk.not_nil_of_ne hx₂.1
      have hd₁ : T.dist v (pathOf x₁).snd + 1 = T.dist v x₁ := by
        rw [SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath (hpathOf x₁).tail,
          SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath (hpathOf x₁),
          Walk.length_tail_add_one hnil₁]
      have hd₂ : T.dist v (pathOf x₂).snd + 1 = T.dist v x₂ := by
        rw [SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath (hpathOf x₂).tail,
          SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath (hpathOf x₂),
          Walk.length_tail_add_one hnil₂]
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨hx12, hx21⟩
      · rfl
      · exfalso
        have hd1' : T.dist v x₂ + 1 = T.dist v x₁ := hx21 ▸ hd₁
        have hd2' : T.dist v x₁ + 1 = T.dist v x₂ := hx12 ▸ hd₂
        omega
    have hle_er := Finset.card_le_card_of_injOn edgeOf hmemE hinjE
    rw [hcard, Finset.card_erase_of_mem hvN] at hle_er
    have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨v, hvN⟩
    omega
  have hSN_eq : S = N := Finset.eq_of_subset_of_card_le hSN (by omega)
  refine ⟨b, p, hp, hplen, hp_dist, ?_⟩
  ext x
  have hx := Finset.ext_iff.mp hSN_eq x
  simp only [S, N, Finset.mem_image, Finset.mem_range, Set.mem_toFinset] at hx
  change x ∈ fNeighborhood T f v ↔ ∃ i ≤ f v, x = p.getVert i
  rw [← hx]
  exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨i, by omega, hix.symm⟩, fun ⟨i, hi, hix⟩ ↦ ⟨i, by omega, hix.symm⟩⟩

private lemma isStarlike_of_bnIndepBroadcastNum_eq_card_sub_one [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (heq : bnIndepBroadcastNum G = Fintype.card V - 1) :
    G.IsStarlike := by
  classical
  have : Nonempty V := hG.nonempty
  by_cases hss : Subsingleton V
  · exact ⟨IsTree.of_subsingleton, Set.subsingleton_of_subsingleton⟩
  have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hss
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨f, hf, hwt⟩ := exists_isAlphaBnBroadcast G
  have hfT : IsBnIndep T f := hf.of_le_of_connected hTG hT.connected
  have hwtT : broadcastWeight f = T.edgeFinset.card := by
    have := hT.card_edgeFinset
    rw [hwt, heq]
    omega
  have hpos_ne : (posFinset f).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := broadcastWeight_eq_sum_posFinset f
    rw [hemp, Finset.sum_empty, hwt, heq] at h0
    omega
  let E := coveredEdgeFinset T f
  have hsum_le : ∑ v ∈ posFinset f, f v ≤ ∑ v ∈ posFinset f, (E v).card :=
    Finset.sum_le_sum fun v hv ↦ le_card_coveredEdgeFinset hfT.1 hv
  have hsum_E_le : ∑ v ∈ posFinset f, (E v).card ≤ T.edgeFinset.card := by
    rw [← Finset.card_biUnion (pairwiseDisjoint_coveredEdgeFinset hfT)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ ↦
      coveredEdgeFinset_subset_edgeFinset f v)
  have hsum_eq : ∑ v ∈ posFinset f, f v = ∑ v ∈ posFinset f, (E v).card := by
    have h1 := broadcastWeight_eq_sum_posFinset f
    omega
  have hcard_E : ∀ v ∈ posFinset f, (E v).card = f v := fun v hv ↦ by
    have h_all := (Finset.sum_eq_sum_iff_of_le fun w hw ↦
      le_card_coveredEdgeFinset hfT.1 hw).mp hsum_eq v hv
    exact h_all.symm
  have hcov_all : (posFinset f).biUnion E = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.biUnion_subset.mpr fun v _ ↦ coveredEdgeFinset_subset_edgeFinset f v
    · rw [Finset.card_biUnion (pairwiseDisjoint_coveredEdgeFinset hfT), ← hsum_eq,
        ← broadcastWeight_eq_sum_posFinset, hwtT]
  have h_adj_cov : ∀ a b : V, T.Adj a b → ∃ v ∈ posFinset f, CoversEdge T f v a b := by
    intro a b hab
    have he : s(a, b) ∈ (posFinset f).biUnion E := hcov_all ▸ T.mem_edgeFinset.mpr hab
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp he
    obtain ⟨c, d, hmk, hcov⟩ := mem_coveredEdgeFinset.mp hve
    rw [Sym2.eq_iff] at hmk
    refine ⟨v, hv, ?_⟩
    rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcov
    · exact hcov.symm
  have hex_path : ∀ v ∈ posFinset f,
      ∃ (b : V) (p : T.Walk v b), p.IsPath ∧ p.length = f v ∧
        (∀ i ≤ f v, T.dist v (p.getVert i) = i) ∧
        fNeighborhood T f v = {x | ∃ i ≤ f v, x = p.getVert i} :=
    fun v hv ↦ exists_path_fNeighborhood_eq hT hfT hv (hcard_E v hv)
  have hbd_unique : ∀ {v b : V} {p : T.Walk v b}, p.length = f v →
      (∀ i ≤ f v, T.dist v (p.getVert i) = i) →
      fNeighborhood T f v = {x | ∃ i ≤ f v, x = p.getVert i} →
      fBoundary T f v = {b} := by
    intro v b p hplen hp_dist hN_eq
    ext x
    rw [mem_fBoundary_iff_dist_of_connected hT.connected, Set.mem_singleton_iff]
    constructor
    · intro hdx
      have hxN : x ∈ fNeighborhood T f v :=
        (mem_fNeighborhood_iff_dist_of_connected hT.connected).mpr hdx.le
      rw [hN_eq] at hxN
      obtain ⟨i, hi, rfl⟩ := hxN
      rw [hp_dist i hi] at hdx
      subst hdx
      rw [← hplen, Walk.getVert_length]
    · rintro rfl
      have h1 := hp_dist (f v) le_rfl
      conv_lhs at h1 => rw [← hplen, Walk.getVert_length]
      exact h1
  obtain ⟨v₀, hv₀⟩ := hpos_ne
  obtain ⟨b₀, p₀, hp₀, hp₀_len, hp₀_dist, hN₀_eq⟩ := hex_path v₀ hv₀
  have hbd₀ : fBoundary T f v₀ = {b₀} := hbd_unique hp₀_len hp₀_dist hN₀_eq
  let S : Set V := {x | ∃ w ∈ posFinset f, b₀ ∈ fBoundary T f w ∧ x ∈ fNeighborhood T f w}
  have hv₀S : v₀ ∈ S := ⟨v₀, hv₀, hbd₀ ▸ Set.mem_singleton b₀, mem_fNeighborhood_self T f v₀⟩
  have hS_closed : ∀ x ∈ S, ∀ y : V, T.Adj x y → y ∈ S := by
    rintro x ⟨w, hw, hbw, hxw⟩ y hxy
    obtain ⟨b_w, pw, _, hpw_len, hpw_dist, hNw_eq⟩ := hex_path w hw
    have hbd_w : fBoundary T f w = {b_w} := hbd_unique hpw_len hpw_dist hNw_eq
    have hbw_eq : b₀ = b_w := Set.mem_singleton_iff.mp (hbd_w ▸ hbw)
    subst hbw_eq
    obtain ⟨u, hu, hcov⟩ := h_adj_cov x y hxy
    by_cases huw : u = w
    · subst huw
      exact ⟨u, hu, hbw, hcov.2.2.2.1⟩
    · have hbd_xu := hfT.2 w (mem_posFinset.mp hw) u (mem_posFinset.mp hu) (Ne.symm huw)
        ⟨hxw, hcov.2.2.1⟩
      have hx_eq : x = b₀ := Set.mem_singleton_iff.mp (hbd_w ▸ hbd_xu.1)
      exact ⟨u, hu, hx_eq ▸ hbd_xu.2, hcov.2.2.2.1⟩
  have hS_univ : ∀ z : V, z ∈ S := fun z ↦ by
    obtain ⟨q⟩ := hT.connected v₀ z
    suffices ∀ {a c : V} (r : T.Walk a c), a ∈ S → c ∈ S from this q hv₀S
    intro a c r ha
    induction r with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hS_closed _ ha _ hadj)
  have hall_bd : ∀ w ∈ posFinset f, fBoundary T f w = {b₀} := fun w hw ↦ by
    obtain ⟨u, hu, hbu, hwu⟩ := hS_univ w
    by_cases huw : u = w
    · subst huw
      obtain ⟨bw, pw, _, hpw_len, hpw_dist, hNw_eq⟩ := hex_path u hu
      have hbw_eq : fBoundary T f u = {bw} := hbd_unique hpw_len hpw_dist hNw_eq
      have heq' : b₀ = bw := Set.mem_singleton_iff.mp (hbw_eq ▸ hbu)
      exact heq' ▸ hbw_eq
    · exfalso
      have hbd := (hfT.2 w (mem_posFinset.mp hw) u (mem_posFinset.mp hu) (Ne.symm huw)
        ⟨mem_fNeighborhood_self T f w, hwu⟩).1
      rw [mem_fBoundary_iff, T.edist_self] at hbd
      have hfw0 : f w = 0 := Nat.cast_eq_zero.mp hbd.symm
      rw [mem_posFinset] at hw
      omega
  have hno_branch : ∀ w ∈ posFinset f, ∀ x ∈ fNeighborhood T f w, x ≠ b₀ →
      ¬ T.IsBranchVertex x := by
    intro w hw x hx hxb ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩
    obtain ⟨bw, pw, _, hpw_len, hpw_dist, hNw_eq⟩ := hex_path w hw
    have hbw_eq : bw = b₀ := by
      have h1' := hbd_unique hpw_len hpw_dist hNw_eq
      rw [hall_bd w hw] at h1'
      exact Set.mem_singleton_iff.mp (h1'.symm ▸ Set.mem_singleton bw)
    have hdx_lt : T.dist w x < f w := by
      have hle := (mem_fNeighborhood_iff_dist_of_connected hT.connected).mp hx
      have hne : T.dist w x ≠ f w := fun heq' ↦
        hxb (Set.mem_singleton_iff.mp (hall_bd w hw ▸
          (mem_fBoundary_iff_dist_of_connected hT.connected).mpr heq'))
      omega
    have mem_N : ∀ {u : V}, T.Adj x u → ∃ i ≤ f w, u = pw.getVert i ∧ T.dist w u = i := by
      intro u hxu
      have hdu : T.dist w u ≤ f w := (hT.connected.dist_triangle.trans (by
        rw [dist_eq_one_iff_adj.mpr hxu]; omega))
      have huN : u ∈ fNeighborhood T f w :=
        (mem_fNeighborhood_iff_dist_of_connected hT.connected).mpr hdu
      rw [hNw_eq] at huN
      obtain ⟨i, hi, rfl⟩ := huN
      exact ⟨i, hi, rfl, hpw_dist i hi⟩
    obtain ⟨i₁, _, hu₁, hdi₁⟩ := mem_N h1
    obtain ⟨i₂, _, hu₂, hdi₂⟩ := mem_N h2
    obtain ⟨i₃, _, hu₃, hdi₃⟩ := mem_N h3
    have hd₁ := hT.dist_eq_dist_add_one_of_adj w h1
    have hd₂ := hT.dist_eq_dist_add_one_of_adj w h2
    have hd₃ := hT.dist_eq_dist_add_one_of_adj w h3
    rw [hdi₁] at hd₁; rw [hdi₂] at hd₂; rw [hdi₃] at hd₃
    rcases hd₁ with h | h <;> rcases hd₂ with h' | h' <;> rcases hd₃ with h'' | h''
    · exact h12 (hu₁.trans (congrArg pw.getVert (by omega) |>.trans hu₂.symm))
    · exact h12 (hu₁.trans (congrArg pw.getVert (by omega) |>.trans hu₂.symm))
    · exact h13 (hu₁.trans (congrArg pw.getVert (by omega) |>.trans hu₃.symm))
    · exact h23 (hu₂.trans (congrArg pw.getVert (by omega) |>.trans hu₃.symm))
    · exact h23 (hu₂.trans (congrArg pw.getVert (by omega) |>.trans hu₃.symm))
    · exact h13 (hu₁.trans (congrArg pw.getVert (by omega) |>.trans hu₃.symm))
    · exact h12 (hu₁.trans (congrArg pw.getVert (by omega) |>.trans hu₂.symm))
    · exact h12 (hu₁.trans (congrArg pw.getVert (by omega) |>.trans hu₂.symm))
  have hT_starlike : T.IsStarlike := by
    refine ⟨hT, fun x hx y hy ↦ ?_⟩
    have eq_b0 : ∀ {z : V}, z ∈ T.branchVertexSet → z = b₀ := fun {z} hz ↦ by
      by_contra hzb
      obtain ⟨w, hw, _, hzw⟩ := hS_univ z
      exact hno_branch w hw z hzw hzb (T.mem_branchVertexSet_iff.mp hz)
    exact (eq_b0 hx).trans (eq_b0 hy).symm
  have hG_eq_T : G = T := by
    ext x y
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ hTG hxy⟩
    by_contra hnt_adj
    have hcaseA : ∀ {v : V}, v ∈ posFinset f → x ∈ fNeighborhood T f v →
        y ∈ fNeighborhood T f v → False := by
      intro v hv hxN hyN
      obtain ⟨bv, pv, _, hpv_len, hpv_dist, hNv_eq⟩ := hex_path v hv
      have hbv_eq : bv = b₀ := by
        have h1' := hbd_unique hpv_len hpv_dist hNv_eq
        rw [hall_bd v hv] at h1'
        exact Set.mem_singleton_iff.mp (h1'.symm ▸ Set.mem_singleton bv)
      subst bv
      rw [hNv_eq] at hxN hyN
      obtain ⟨i, hi, rfl⟩ := hxN
      obtain ⟨j, hj, rfl⟩ := hyN
      have hGdist_lt : G.dist v b₀ < f v := by
        have hne_ij : i ≠ j := by rintro rfl; exact G.ne_of_adj hxy rfl
        have hstep_lt : ∀ {a b : ℕ} (ha : a ≤ f v) (hb : b ≤ f v), a < b →
            G.Adj (pv.getVert a) (pv.getVert b) →
            ¬ T.Adj (pv.getVert a) (pv.getVert b) → G.dist v b₀ < f v := by
          intro a b ha hb hab hGab hTab
          have hab2 : a + 2 ≤ b := by
            by_contra hlt2
            have hba : b = a + 1 := by omega
            subst hba
            exact hTab (pv.adj_getVert_succ (by rw [hpv_len]; omega))
          let w₁ : G.Walk v (pv.getVert a) := (pv.take a).map (Hom.ofLE hTG)
          let w₂ : G.Walk (pv.getVert b) b₀ := (pv.drop b).map (Hom.ofLE hTG)
          let w : G.Walk v b₀ := w₁.append (hGab.toWalk.append w₂)
          have hw_len : w.length = a + 1 + (f v - b) := by
            dsimp only [w, w₁, w₂]
            rw [Walk.length_append, Walk.length_append, Walk.length_map, Walk.length_map,
              Adj.toWalk, Walk.length_cons, Walk.length_nil, Walk.take_length, Walk.drop_length,
              hpv_len, Nat.min_eq_left ha]
            omega
          exact (G.dist_le w).trans_lt (by rw [hw_len]; omega)
        rcases Nat.lt_or_gt_of_ne hne_ij with hij | hji
        · exact hstep_lt hi hj hij hxy hnt_adj
        · exact hstep_lt hj hi hji hxy.symm fun h ↦ hnt_adj h.symm
      by_cases hother : ∃ w ∈ posFinset f, w ≠ v
      · obtain ⟨w, hw, hwv⟩ := hother
        have hb₀_w : b₀ ∈ fBoundary T f w := by rw [hall_bd w hw]; exact Set.mem_singleton b₀
        have hb₀_Gw : b₀ ∈ fNeighborhood G f w := by
          rw [mem_fNeighborhood_iff]
          exact (edist_anti hTG).trans (mem_fBoundary_iff.mp hb₀_w).le
        have hb₀_Gv : b₀ ∈ fNeighborhood G f v := by
          rw [mem_fNeighborhood_iff_dist_of_connected hG]
          exact hGdist_lt.le
        have hbd := (hf.2 v (mem_posFinset.mp hv) w (mem_posFinset.mp hw) hwv.symm
          ⟨hb₀_Gv, hb₀_Gw⟩).1
        rw [mem_fBoundary_iff_dist_of_connected hG] at hbd
        omega
      · push Not at hother
        have hecc_lt : compEccent G v ≤ ((f v - 1 : ℕ) : ℕ∞) := by
          rw [compEccent_def, iSup_le_iff]
          rintro ⟨z, _⟩
          obtain ⟨u, hu, _, hzu⟩ := hS_univ z
          have huv : u = v := hother u hu
          subst u
          rw [hNv_eq] at hzu
          obtain ⟨k, hk, rfl⟩ := hzu
          have hdz : G.dist v (pv.getVert k) ≤ f v - 1 := by
            rcases eq_or_lt_of_le hk with rfl | hkt
            · have hk_eq : pv.getVert (f v) = b₀ := by rw [← hpv_len, Walk.getVert_length]
              rw [hk_eq]
              omega
            · have hleT : G.dist v (pv.getVert k) ≤ T.dist v (pv.getVert k) :=
                (hT.connected v (pv.getVert k)).dist_anti hTG
              rw [hpv_dist k hk] at hleT
              omega
          rw [← (hG v (pv.getVert k)).coe_dist_eq_edist, Nat.cast_le]
          exact hdz
        have hbc_v := (isBroadcast_iff.mp hf.1 v).trans hecc_lt
        rw [Nat.cast_le] at hbc_v
        have hfv_pos : 0 < f v := mem_posFinset.mp hv
        omega
    by_cases hxb0 : x = b₀
    · obtain ⟨w, hw, _, hyw⟩ := hS_univ y
      have hbw : b₀ ∈ fNeighborhood T f w :=
        fBoundary_subset_fNeighborhood T f w (by rw [hall_bd w hw]; exact Set.mem_singleton b₀)
      exact hcaseA hw (hxb0 ▸ hbw) hyw
    · by_cases hyb0 : y = b₀
      · obtain ⟨v, hv, _, hxv⟩ := hS_univ x
        have hbv : b₀ ∈ fNeighborhood T f v :=
          fBoundary_subset_fNeighborhood T f v (by rw [hall_bd v hv]; exact Set.mem_singleton b₀)
        exact hcaseA hv hxv (hyb0 ▸ hbv)
      · obtain ⟨v, hv, _, hxv⟩ := hS_univ x
        obtain ⟨w, hw, _, hyw⟩ := hS_univ y
        by_cases hvw : v = w
        · subst hvw; exact hcaseA hv hxv hyw
        · have hdx_lt : T.dist v x < f v := by
            have hle := (mem_fNeighborhood_iff_dist_of_connected hT.connected).mp hxv
            have hne : T.dist v x ≠ f v := fun h ↦ hxb0 (Set.mem_singleton_iff.mp
              (hall_bd v hv ▸ (mem_fBoundary_iff_dist_of_connected hT.connected).mpr h))
            omega
          have hdy_lt : T.dist w y < f w := by
            have hle := (mem_fNeighborhood_iff_dist_of_connected hT.connected).mp hyw
            have hne : T.dist w y ≠ f w := fun h ↦ hyb0 (Set.mem_singleton_iff.mp
              (hall_bd w hw ▸ (mem_fBoundary_iff_dist_of_connected hT.connected).mpr h))
            omega
          have hGy_v : y ∈ fNeighborhood G f v := by
            rw [mem_fNeighborhood_iff_dist_of_connected hG]
            have hGx : G.dist v x ≤ T.dist v x := (hT.connected v x).dist_anti hTG
            have htri : G.dist v y ≤ G.dist v x + G.dist x y := hG.dist_triangle
            rw [dist_eq_one_iff_adj.mpr hxy] at htri
            omega
          have hGy_w : y ∈ fNeighborhood G f w := by
            rw [mem_fNeighborhood_iff]
            exact (edist_anti hTG).trans (mem_fNeighborhood_iff.mp hyw)
          have hbd := (hf.2 v (mem_posFinset.mp hv) w (mem_posFinset.mp hw) hvw
            ⟨hGy_v, hGy_w⟩).2
          rw [mem_fBoundary_iff_dist_of_connected hG] at hbd
          have hGy : G.dist w y ≤ T.dist w y := (hT.connected w y).dist_anti hTG
          omega
  exact hG_eq_T ▸ hT_starlike

/-- **Equality characterization in the `n - 1` upper bound**: for a finite connected graph `G` of
order `n`, `α_bn(G) = n - 1` iff `G` is starlike. -/
theorem bnIndepBroadcastNum_eq_card_sub_one_iff_isStarlike [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : bnIndepBroadcastNum G = Fintype.card V - 1 ↔ G.IsStarlike :=
  ⟨isStarlike_of_bnIndepBroadcastNum_eq_card_sub_one hG,
    IsStarlike.bnIndepBroadcastNum_eq_card_sub_one⟩

/-- **Path-or-spider equality characterization**: for a finite connected graph `G` of order `n`,
`α_bn(G) = n - 1` iff `G` is a path graph or a generalized spider with at least `3` legs. -/
theorem bnIndepBroadcastNum_eq_card_sub_one_iff_path_or_spider [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    bnIndepBroadcastNum G = Fintype.card V - 1 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        (∃ (k : ℕ) (_ : 3 ≤ k) (arms : Fin k → ℕ),
          (∀ i, 0 < arms i) ∧ Nonempty (G ≃g spiderGraph arms)) :=
  (bnIndepBroadcastNum_eq_card_sub_one_iff_isStarlike hG).trans (isStarlike_iff_path_or_spider hG)

/-- Exact value of the boundary independence broadcast number of a finite nonempty path graph:
`α_bn(P_n) = n - 1`. -/
theorem bnIndepBroadcastNum_pathGraph {n : ℕ} (hn : n ≠ 0) :
    bnIndepBroadcastNum (pathGraph n) = n - 1 := by
  rw [IsStarlike.bnIndepBroadcastNum_eq_card_sub_one (isStarlike_pathGraph hn), Fintype.card_fin]

end EqualityCharacterization

end Papers.arxiv_2105_02312
