module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.FanGadget

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.GraphMinor.CliqueSum
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

/-!
# Wheel-Extended Outer-Face Planarity Infrastructure

This module develops the combinatorial and topological toolkit for outer-face plane graphs
(`IsOuterPlaneGraph G B`, defined as `B.Nodup ∧ (wheelExtend G B).IsTopologicallyPlanar`):

* `isOuterPlaneGraph_iff_wagner`: equivalence with `B.Nodup ∧ (wheelExtend G B).IsWagnerPlanar`.
* `IsOuterPlaneGraph.mono`, `IsOuterPlaneGraph.of_iso`: monotonicity and isomorphism invariance.
* `IsOuterPlaneGraph.of_boundary_minor`: permanence of outer-face planarity under any minor model
  that preserves the cyclic order of the surviving outer face vertices `B'`.
* `IsOuterPlaneGraph.no_crossing_paths`: no two vertex-disjoint walks in `G` (avoiding `B`
  internally) can connect alternating quadruples `(B[i₀], B[i₂])` and `(B[i₁], B[i₃])` along `B`
  (proved by constructing an explicit 5-branch-set $K_5$-minor in `wheelExtend G B`).
* `IsOuterPlaneGraph.replaceEdgeWithFan`: replacing an edge `s(u, v)` of `G` by `k` internally
  disjoint length-3 paths preserves `IsOuterPlaneGraph` (proved via 2-clique-sum invariance of
  Wagner planarity with a 4-vertex graph).
* `isOuterPlaneGraph_of_halfPlane_drawing`: any straight-line planar drawing of `G` in the closed
  lower half-plane `{Im z ≤ 0}` with boundary vertices `B` placed in strictly increasing order
  along the real axis `{Im z = 0}` yields `IsOuterPlaneGraph G B`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 1. Basic Permanence and Wagner Characterization -/

section BasicWheelPlanarity

variable {V W : Type*}

/-- On finite vertex types, `IsOuterPlaneGraph G B` is equivalent to `B.Nodup` together with
Wagner planarity of `wheelExtend G B`. -/
theorem isOuterPlaneGraph_iff_wagner [Finite V] (G : SimpleGraph V) (B : List V) :
    IsOuterPlaneGraph G B ↔ B.Nodup ∧ (wheelExtend G B).IsWagnerPlanar := by
  rw [isOuterPlaneGraph_iff, SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar]

/-- Spanning subgraphs preserve `IsOuterPlaneGraph`. -/
theorem IsOuterPlaneGraph.mono {H G : SimpleGraph V} {B : List V}
    (hle : H ≤ G) (hG : IsOuterPlaneGraph G B) : IsOuterPlaneGraph H B := by
  refine ⟨hG.1, hG.2.mono ?_⟩
  rintro (_ | u) (_ | v) h
  · exact h
  · exact h
  · exact h
  · exact ⟨h.1, h.2.elim (fun h1 ↦ Or.inl (hle h1)) Or.inr⟩

/-- Graph isomorphisms transport `IsOuterPlaneGraph`. -/
theorem IsOuterPlaneGraph.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {B : List V}
    (e : G ≃g H) (hG : IsOuterPlaneGraph G B) : IsOuterPlaneGraph H (B.map e) := by
  refine ⟨hG.1.map e.injective, ?_⟩
  let eOpt : wheelExtend G B ≃g wheelExtend H (B.map e) :=
    { toEquiv := Equiv.optionCongr e.toEquiv
      map_rel_iff' := by
        rintro (_ | u) (_ | v)
        · simp
        · simp [e.injective.eq_iff]
        · simp [e.injective.eq_iff]
        · change (wheelExtend H (B.map e)).Adj (some (e u)) (some (e v)) ↔
            (wheelExtend G B).Adj (some u) (some v)
          simp only [wheelExtend_adj_some_some, e.injective.ne_iff, e.map_rel_iff]
          refine and_congr_right fun _ ↦ or_congr_right ?_
          constructor
          · rintro ⟨i, h1 | h2⟩
            · refine ⟨⟨i.1, by simpa using i.2⟩, Or.inl ?_⟩
              have h1a : e (B[i.1]'(by simpa using i.2)) = e u := by simpa using h1.1
              have h1b : e (B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by
                  have := i.2; simp at this; omega))) = e v := by simpa using h1.2
              exact ⟨e.injective h1a, e.injective h1b⟩
            · refine ⟨⟨i.1, by simpa using i.2⟩, Or.inr ?_⟩
              have h2a : e (B[i.1]'(by simpa using i.2)) = e v := by simpa using h2.1
              have h2b : e (B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by
                  have := i.2; simp at this; omega))) = e u := by simpa using h2.2
              exact ⟨e.injective h2a, e.injective h2b⟩
          · rintro ⟨i, h1 | h2⟩
            · refine ⟨⟨i.1, by simp⟩, Or.inl ?_⟩
              exact ⟨by simpa using congrArg e h1.1, by simpa using congrArg e h1.2⟩
            · refine ⟨⟨i.1, by simp⟩, Or.inr ?_⟩
              exact ⟨by simpa using congrArg e h2.1, by simpa using congrArg e h2.2⟩ }
  exact (SimpleGraph.Iso.isTopologicallyPlanar_iff eOpt).mp hG.2

/-- Adding cyclic outer-face edges along `B` preserves `IsOuterPlaneGraph` (since they are already
present in `wheelExtend G B`). -/
theorem IsOuterPlaneGraph.add_cyclicEdges {G : SimpleGraph V} {B : List V}
    (hG : IsOuterPlaneGraph G B) :
    IsOuterPlaneGraph
      ({ Adj := fun u v ↦ u ≠ v ∧ (G.Adj u v ∨ CyclicAdjacent B u v)
         symm := ⟨fun _ _ ⟨hne, h⟩ ↦
           ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (cyclicAdjacent_symm h2))⟩⟩
         loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph V) B := by
  refine ⟨hG.1, ?_⟩
  convert hG.2 using 1
  ext (_ | u) (_ | v) <;> simp; tauto

/-- The cyclic arc of vertices of `B` starting at index `a` and stepping forward `len` times. -/
def cyclicArc (B : List V) (a : Fin B.length) (len : ℕ) : Set V :=
  {v : V | ∃ t : ℕ, t < len ∧ B[(a.1 + t) % B.length]'(Nat.mod_lt _ (Fin.pos a)) = v}

theorem mem_cyclicArc_self (B : List V) (a : Fin B.length) {len : ℕ} (hlen : 0 < len) :
    B[a] ∈ cyclicArc B a len :=
  ⟨0, hlen, by simp [Nat.mod_eq_of_lt a.2]⟩

/-- Any cyclic arc of length `len ≥ 1` induces a connected subgraph of `wheelExtend G B`
(lifted via `some`). -/
theorem connected_some_cyclicArc (G : SimpleGraph V) (B : List V) (_hnd : B.Nodup)
    (a : Fin B.length) {len : ℕ} (hlen : 0 < len) (_hle : len ≤ B.length) :
    ((wheelExtend G B).induce (some '' cyclicArc B a len)).Connected := by
  have hmem : ∀ t (ht : t < len),
      some (B[(a.1 + t) % B.length]'(Nat.mod_lt _ (Fin.pos a))) ∈
        some '' cyclicArc B a len :=
    fun t ht ↦ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hbase : some B[a] ∈ some '' cyclicArc B a len := ⟨B[a], mem_cyclicArc_self B a hlen, rfl⟩
  refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨some B[a], hbase⟩⟩
  have hreach_from_base : ∀ (t : ℕ) (ht : t < len),
      ((wheelExtend G B).induce (some '' cyclicArc B a len)).Reachable
        ⟨some B[a], hbase⟩
        ⟨some (B[(a.1 + t) % B.length]'(Nat.mod_lt _ (Fin.pos a))), hmem t ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hsub : (⟨some B[a], hbase⟩ : some '' cyclicArc B a len) =
          ⟨some (B[(a.1 + 0) % B.length]'(Nat.mod_lt _ (Fin.pos a))), hmem 0 ht⟩ :=
        Subtype.ext (by simp [Nat.mod_eq_of_lt a.2])
      rw [hsub]
    | succ t ih =>
      intro ht
      have ht' : t < len := Nat.lt_of_succ_lt ht
      refine (ih ht').trans ?_
      set idx1 : Fin B.length := ⟨(a.1 + t) % B.length, Nat.mod_lt _ (Fin.pos a)⟩
      set idx2 : Fin B.length := ⟨(a.1 + (t + 1)) % B.length, Nat.mod_lt _ (Fin.pos a)⟩
      have hidx2 : idx2.1 = (idx1.1 + 1) % B.length := by
        simp only [idx1, idx2]
        rw [Nat.mod_add_mod, add_assoc]
      by_cases heq_v : B[idx1] = B[idx2]
      · have hsub : (⟨some (B[(a.1 + t) % B.length]'(Nat.mod_lt _ (Fin.pos a))),
            hmem t ht'⟩ : some '' cyclicArc B a len) =
            ⟨some (B[(a.1 + (t + 1)) % B.length]'(Nat.mod_lt _ (Fin.pos a))),
              hmem (t + 1) ht⟩ :=
          Subtype.ext (congrArg some heq_v)
        rw [hsub]
      · refine SimpleGraph.Adj.reachable ?_
        change (wheelExtend G B).Adj (some B[idx1]) (some B[idx2])
        rw [wheelExtend_adj_some_some]
        refine ⟨heq_v, Or.inr ⟨idx1, Or.inl ⟨rfl, ?_⟩⟩⟩
        congr 1; exact Fin.ext hidx2.symm
  obtain ⟨_, ⟨tx, htx, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨ty, hty, rfl⟩, rfl⟩ := hy
  exact (hreach_from_base tx htx).symm.trans (hreach_from_base ty hty)

/-- Helper: cyclic distance `(b - a) mod n` when `a, b < n`. -/
def cyclicDist (n a b : ℕ) : ℕ :=
  if a < b then b - a else n - a + b

theorem cyclicDist_pos {n a b : ℕ} (ha : a < n) (_hb : b < n) (_hne : a ≠ b) :
    0 < cyclicDist n a b := by
  unfold cyclicDist
  split_ifs <;> omega

theorem cyclicDist_le {n a b : ℕ} (ha : a < n) (hb : b < n) :
    cyclicDist n a b ≤ n := by
  unfold cyclicDist
  split_ifs <;> omega

theorem add_cyclicDist_mod {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + cyclicDist n a b) % n = b := by
  unfold cyclicDist
  split_ifs with h
  · rw [Nat.add_sub_cancel' h.le, Nat.mod_eq_of_lt hb]
  · rw [show a + (n - a + b) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- **Universal Boundary-Preserving Minor Theorem**: if `IsOuterPlaneGraph G B` (on finite `V`),
`H` is a finite graph on `W` with nodup outer list `B'`, `M : W → Set V` is a minor model of `H`
in `G`, and `emb : Fin B'.length → Fin B.length` is strictly monotone (`StrictMono emb`) such that:
* for every `i : Fin B'.length`, `B[emb i] ∈ M B'[i]`, and
* no branch set `M w` meets any vertex of `B` outside `{B[emb i] | i}` (and `M w` meets `B[emb i]`
  only when `w = B'[i]`),
then `IsOuterPlaneGraph H B'`. -/
theorem IsOuterPlaneGraph.of_boundary_minor [Finite V] [Finite W]
    {G : SimpleGraph V} {B : List V} (hG : IsOuterPlaneGraph G B)
    {H : SimpleGraph W} {B' : List W} (hnd' : B'.Nodup)
    (M : W → Set V) (hM : IsMinorModel H G M)
    (emb : Fin B'.length → Fin B.length) (hemb : StrictMono emb)
    (hmem : ∀ i : Fin B'.length, B[emb i] ∈ M B'[i])
    (hdisjB : ∀ (w : W) (j : Fin B.length), B[j] ∈ M w →
      ∃ i : Fin B'.length, emb i = j ∧ w = B'[i]) :
    IsOuterPlaneGraph H B' := by
  classical
  rw [isOuterPlaneGraph_iff_wagner] at hG ⊢
  refine ⟨hnd', ?_⟩
  -- Build a minor model `M⁺` of `wheelExtend H B'` in `wheelExtend G B`.
  let nextIdx (i : Fin B'.length) : Fin B'.length :=
    ⟨(i.1 + 1) % B'.length, Nat.mod_lt _ (Fin.pos i)⟩
  let arcLen (i : Fin B'.length) : ℕ :=
    if h1 : B'.length = 1 then 1
    else cyclicDist B.length (emb i).1 (emb (nextIdx i)).1
  have harcLen_pos : ∀ i : Fin B'.length, 0 < arcLen i := by
    intro i
    unfold arcLen
    split_ifs with h1
    · omega
    · refine cyclicDist_pos (emb i).2 (emb (nextIdx i)).2 ?_
      intro heq
      have hi : i = nextIdx i := hemb.injective (Fin.ext heq)
      have hval := congrArg Fin.val hi
      simp only [nextIdx] at hval
      have hlt : i.1 < B'.length := i.2
      by_cases hlast : i.1 + 1 < B'.length
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have heq' : i.1 + 1 = B'.length := by omega
        rw [heq', Nat.mod_self] at hval
        omega
  have harcLen_le : ∀ i : Fin B'.length, arcLen i ≤ B.length := by
    intro i
    unfold arcLen
    split_ifs with h1
    · exact Nat.succ_le_of_lt (Fin.pos (emb i))
    · exact cyclicDist_le (emb i).2 (emb (nextIdx i)).2
  let arcOf (i : Fin B'.length) : Set V := cyclicArc B (emb i) (arcLen i)
  -- Helper: distinct arcs `arcOf i` and `arcOf i'` are disjoint!
  have harc_disj : ∀ (i₁ i₂ : Fin B'.length), i₁ ≠ i₂ → Disjoint (arcOf i₁) (arcOf i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro v ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hv2⟩
    have hidx : (emb i₁).1 + t₁ ≡ (emb i₂).1 + t₂ [MOD B.length] := by
      have := (List.Nodup.getElem_inj_iff hG.1).mp hv2.symm
      exact this
    have hmod : ((emb i₁).1 + t₁) % B.length = ((emb i₂).1 + t₂) % B.length := hidx
    have hnot1 : B'.length ≠ 1 := by
      intro h1; exact hne (Fin.ext (by omega))
    have ht1' : t₁ < cyclicDist B.length (emb i₁).1 (emb (nextIdx i₁)).1 := by
      simpa [arcLen, hnot1] using ht₁
    have ht2' : t₂ < cyclicDist B.length (emb i₂).1 (emb (nextIdx i₂)).1 := by
      simpa [arcLen, hnot1] using ht₂
    -- Check strictly monotone ordering of `emb` on the circle `Fin B.length`:
    -- For any `i`, `nextIdx i = i + 1` unless `i.1 + 1 = B'.length` (the unique wrap-around arc).
    -- In particular, for any `i` with `i.1 + 1 < B'.length`, `emb i < emb (nextIdx i)`, so
    -- `cyclicDist = emb (nextIdx i) - emb i` and `(emb i + t) % n = emb i + t ∈ [emb i, emb
    -- (i+1))`.
    -- For the wrap-around `i.1 + 1 = B'.length`, `nextIdx i = 0`, `emb 0 < emb i`, so
    -- `((emb i + t) % n)` lies in `[emb i, n) ∪ [0, emb 0)`.
    have hrange : ∀ (i : Fin B'.length) (t : ℕ),
        t < cyclicDist B.length (emb i).1 (emb (nextIdx i)).1 →
        (i.1 + 1 < B'.length ∧ (emb i).1 ≤ ((emb i).1 + t) % B.length ∧
          ((emb i).1 + t) % B.length < (emb (nextIdx i)).1) ∨
        (i.1 + 1 = B'.length ∧
          ((emb i).1 ≤ ((emb i).1 + t) % B.length ∨
            ((emb i).1 + t) % B.length < (emb ⟨0, Fin.pos i⟩).1)) := by
      intro i t ht
      by_cases hlast : i.1 + 1 < B'.length
      · left
        have hlt : (emb i).1 < (emb (nextIdx i)).1 := by
          have : i < nextIdx i := by
            change i.1 < (i.1 + 1) % B'.length
            rw [Nat.mod_eq_of_lt hlast]; omega
          exact hemb this
        have hcd : cyclicDist B.length (emb i).1 (emb (nextIdx i)).1 =
            (emb (nextIdx i)).1 - (emb i).1 := by
          simp [cyclicDist, hlt]
        rw [hcd] at ht
        have hltB : (emb i).1 + t < B.length := by have := (emb (nextIdx i)).2; omega
        rw [Nat.mod_eq_of_lt hltB]
        exact ⟨hlast, by omega, by omega⟩
      · right
        have heq : i.1 + 1 = B'.length := by omega
        have hnext0 : nextIdx i = ⟨0, Fin.pos i⟩ := Fin.ext (by simp [nextIdx, heq])
        have hlt : (emb ⟨0, Fin.pos i⟩).1 < (emb i).1 := by
          have : (⟨0, Fin.pos i⟩ : Fin B'.length) < i := by
            change 0 < i.1; omega
          exact hemb this
        have hcd : cyclicDist B.length (emb i).1 (emb (nextIdx i)).1 =
            B.length - (emb i).1 + (emb ⟨0, Fin.pos i⟩).1 := by
          rw [hnext0]; simp [cyclicDist, not_lt.mpr hlt.le]
        rw [hcd] at ht
        refine ⟨heq, ?_⟩
        by_cases hwrap : (emb i).1 + t < B.length
        · left; rw [Nat.mod_eq_of_lt hwrap]; omega
        · right
          have hsub : (emb i).1 + t - B.length < B.length := by
            have := (emb ⟨0, Fin.pos i⟩).2; omega
          have hmod_eq : ((emb i).1 + t) % B.length = (emb i).1 + t - B.length := by
            rw [Nat.mod_eq_sub_mod (not_lt.mp hwrap), Nat.mod_eq_of_lt hsub]
          rw [hmod_eq]; omega
    rcases hrange i₁ t₁ ht1' with ⟨h1l, h1a, h1b⟩ | ⟨h1e, h1r⟩ <;>
      rcases hrange i₂ t₂ ht2' with ⟨h2l, h2a, h2b⟩ | ⟨h2e, h2r⟩
    · rw [hmod] at h1a h1b
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : nextIdx i₁ ≤ i₂ := by
          change (i₁.1 + 1) % B'.length ≤ i₂.1
          rw [Nat.mod_eq_of_lt h1l]; omega
        have := hemb.monotone hle
        exact absurd (lt_of_lt_of_le h1b (le_trans this h2a)) (lt_irrefl _)
      · have hle : nextIdx i₂ ≤ i₁ := by
          change (i₂.1 + 1) % B'.length ≤ i₁.1
          rw [Nat.mod_eq_of_lt h2l]; omega
        have := hemb.monotone hle
        exact absurd (lt_of_lt_of_le h2b (le_trans this h1a)) (lt_irrefl _)
    · rw [hmod] at h1a h1b
      have hle_next : nextIdx i₁ ≤ i₂ := by
        change (i₁.1 + 1) % B'.length ≤ i₂.1
        rw [Nat.mod_eq_of_lt h1l]; omega
      have h0le : (⟨0, Fin.pos i₂⟩ : Fin B'.length) ≤ i₁ := Fin.mk_le_mk.mpr (Nat.zero_le _)
      rcases h2r with h2ge | h2lt
      · have hmon : (emb (nextIdx i₁)).1 ≤ (emb i₂).1 := hemb.monotone hle_next
        exact absurd (lt_of_lt_of_le h1b (le_trans hmon h2ge)) (lt_irrefl _)
      · have hmon : (emb ⟨0, Fin.pos i₂⟩).1 ≤ (emb i₁).1 := hemb.monotone h0le
        exact absurd (lt_of_le_of_lt (le_trans hmon h1a) h2lt) (lt_irrefl _)
    · rw [← hmod] at h2a h2b
      have hle_next : nextIdx i₂ ≤ i₁ := by
        change (i₂.1 + 1) % B'.length ≤ i₁.1
        rw [Nat.mod_eq_of_lt h2l]; omega
      have h0le : (⟨0, Fin.pos i₁⟩ : Fin B'.length) ≤ i₂ := Fin.mk_le_mk.mpr (Nat.zero_le _)
      rcases h1r with h1ge | h1lt
      · have hmon : (emb (nextIdx i₂)).1 ≤ (emb i₁).1 := hemb.monotone hle_next
        exact absurd (lt_of_lt_of_le h2b (le_trans hmon h1ge)) (lt_irrefl _)
      · have hmon : (emb ⟨0, Fin.pos i₁⟩).1 ≤ (emb i₂).1 := hemb.monotone h0le
        exact absurd (lt_of_le_of_lt (le_trans hmon h2a) h1lt) (lt_irrefl _)
    · exact hne (Fin.ext (by omega))
  -- Also `arcOf i` only meets `M w` when `w = B'[i]`!
  have harc_inter_M : ∀ (i : Fin B'.length) (w : W) (v : V),
      v ∈ arcOf i → v ∈ M w → w = B'[i] := by
    intro i w v ⟨t, ht, hvt⟩ hvw
    set j : Fin B.length := ⟨((emb i).1 + t) % B.length, Nat.mod_lt _ (Fin.pos (emb i))⟩
    obtain ⟨i', hi', rfl⟩ := hdisjB w j (hvt ▸ hvw)
    by_cases heq : i' = i
    · rw [heq]
    · exfalso
      have h1 : B[j] ∈ arcOf i := ⟨t, ht, rfl⟩
      have h2 : B[j] ∈ arcOf i' := hi' ▸ mem_cyclicArc_self B (emb i') (harcLen_pos i')
      exact (Set.disjoint_left.mp (harc_disj i i' (Ne.symm heq))) h1 h2
  -- Define the minor model `M⁺ : Option W → Set (Option V)`!
  let Mplus : Option W → Set (Option V)
    | none => {none}
    | some w =>
      if h : ∃ i : Fin B'.length, B'[i] = w then
        some '' (M w ∪ arcOf h.choose)
      else
        some '' (M w)
  have hMplus_B : ∀ i : Fin B'.length, Mplus (some B'[i]) = some '' (M B'[i] ∪ arcOf i) := by
    intro i
    have hex : ∃ j : Fin B'.length, B'[j] = B'[i] := ⟨i, rfl⟩
    simp only [Mplus, hex, ↓reduceDIte]
    have hch : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd').mp hex.choose_spec)
    rw [hch]
  have hminor : IsMinor (wheelExtend H B') (wheelExtend G B) := by
    rw [isMinor_iff]
    refine ⟨Mplus, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · -- Nonempty
      rintro (_ | w)
      · exact ⟨none, rfl⟩
      · obtain ⟨v, hv⟩ := hM.nonempty w
        by_cases hex : ∃ i : Fin B'.length, B'[i] = w
        · exact ⟨some v, by simp only [Mplus, hex, ↓reduceDIte]; exact ⟨v, Or.inl hv, rfl⟩⟩
        · exact ⟨some v, by simp only [Mplus, hex, ↓reduceDIte]; exact ⟨v, hv, rfl⟩⟩
    · -- Connected
      rintro (_ | w)
      · exact @SimpleGraph.Connected.mk _ _ (fun a b ↦ Subtype.ext (by
          have ha := Set.mem_singleton_iff.mp a.2
          have hb := Set.mem_singleton_iff.mp b.2
          exact ha.trans hb.symm) ▸ SimpleGraph.Reachable.refl a) ⟨⟨none, rfl⟩⟩
      · have hconnM : ((wheelExtend G B).induce (some '' M w)).Connected := by
          obtain ⟨v0, hv0⟩ := hM.nonempty w
          refine @SimpleGraph.Connected.mk _ _ (fun ⟨_, ⟨a, ha, rfl⟩⟩ ⟨_, ⟨b, hb, rfl⟩⟩ ↦ ?_)
            ⟨⟨some v0, ⟨v0, hv0, rfl⟩⟩⟩
          obtain ⟨p⟩ := (hM.connected w).preconnected ⟨a, ha⟩ ⟨b, hb⟩
          have liftWalk : ∀ {x y : M w}, (G.induce (M w)).Walk x y →
              ((wheelExtend G B).induce (some '' M w)).Reachable
                ⟨some x.1, ⟨x.1, x.2, rfl⟩⟩ ⟨some y.1, ⟨y.1, y.2, rfl⟩⟩ := by
            intro x y q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x z y hxz _ ih =>
              exact (SimpleGraph.Adj.reachable (G := (wheelExtend G B).induce (some '' M w))
                (u := ⟨some x.1, ⟨x.1, x.2, rfl⟩⟩) (v := ⟨some z.1, ⟨z.1, z.2, rfl⟩⟩)
                ⟨fun heq ↦ hxz.ne (Subtype.ext heq), Or.inl hxz⟩).trans ih
          exact liftWalk p
        by_cases hex : ∃ i : Fin B'.length, B'[i] = w
        · obtain ⟨i, rfl⟩ := hex
          rw [hMplus_B i, Set.image_union]
          have hconnA := connected_some_cyclicArc G B hG.1 (emb i) (harcLen_pos i) (harcLen_le i)
          have hshared : some B[emb i] ∈ (some '' M B'[i]) ∩ (some '' arcOf i) :=
            ⟨⟨B[emb i], hmem i, rfl⟩, ⟨B[emb i], mem_cyclicArc_self B (emb i) (harcLen_pos i), rfl⟩⟩
          -- Union of two connected induced subgraphs sharing a vertex is connected.
          set S₁ := some '' M B'[i]
          set S₂ := some '' arcOf i
          have hincl1 : ∀ {a b : Option V} (ha : a ∈ S₁) (hb : b ∈ S₁),
              ((wheelExtend G B).induce (S₁ ∪ S₂)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩ := by
            intro a b ha hb
            obtain ⟨p⟩ := hconnM.preconnected ⟨a, ha⟩ ⟨b, hb⟩
            have lift : ∀ {x y : S₁}, ((wheelExtend G B).induce S₁).Walk x y →
                ((wheelExtend G B).induce (S₁ ∪ S₂)).Reachable ⟨x.1, Or.inl x.2⟩
                  ⟨y.1, Or.inl y.2⟩ := by
              intro x y q
              induction q with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x z y h _ ih =>
                exact (SimpleGraph.Adj.reachable (G := (wheelExtend G B).induce (S₁ ∪ S₂))
                  (u := ⟨x.1, Or.inl x.2⟩) (v := ⟨z.1, Or.inl z.2⟩) h).trans ih
            exact lift p
          have hincl2 : ∀ {a b : Option V} (ha : a ∈ S₂) (hb : b ∈ S₂),
              ((wheelExtend G B).induce (S₁ ∪ S₂)).Reachable ⟨a, Or.inr ha⟩ ⟨b, Or.inr hb⟩ := by
            intro a b ha hb
            obtain ⟨p⟩ := hconnA.preconnected ⟨a, ha⟩ ⟨b, hb⟩
            have lift : ∀ {x y : S₂}, ((wheelExtend G B).induce S₂).Walk x y →
                ((wheelExtend G B).induce (S₁ ∪ S₂)).Reachable ⟨x.1, Or.inr x.2⟩
                  ⟨y.1, Or.inr y.2⟩ := by
              intro x y q
              induction q with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x z y h _ ih =>
                exact (SimpleGraph.Adj.reachable (G := (wheelExtend G B).induce (S₁ ∪ S₂))
                  (u := ⟨x.1, Or.inr x.2⟩) (v := ⟨z.1, Or.inr z.2⟩) h).trans ih
            exact lift p
          refine @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
            ⟨⟨some B[emb i], Or.inl hshared.1⟩⟩
          have h2base : ∀ x (hx : x ∈ S₁ ∪ S₂),
              ((wheelExtend G B).induce (S₁ ∪ S₂)).Reachable ⟨some B[emb i], Or.inl hshared.1⟩
                ⟨x, hx⟩ := by
            rintro x (hx | hx)
            · exact hincl1 hshared.1 hx
            · exact hincl2 hshared.2 hx
          exact (h2base a ha).symm.trans (h2base b hb)
        · have hEq : Mplus (some w) = some '' M w := by simp only [Mplus, hex, ↓reduceDIte]
          rw [hEq]
          exact hconnM
    · -- Pairwise disjoint
      rintro (_ | w₁) (_ | w₂) hne
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]
        rintro _ rfl h2
        by_cases hex : ∃ i : Fin B'.length, B'[i] = w₂ <;>
          simp only [Mplus, hex, ↓reduceDIte, Set.mem_image] at h2 <;>
          rcases h2 with ⟨_, _, h⟩ <;> simp at h
      · rw [Set.disjoint_left]
        rintro _ h1 rfl
        by_cases hex : ∃ i : Fin B'.length, B'[i] = w₁ <;>
          simp only [Mplus, hex, ↓reduceDIte, Set.mem_image] at h1 <;>
          rcases h1 with ⟨_, _, h⟩ <;> simp at h
      · have hw : w₁ ≠ w₂ := fun h ↦ hne (congrArg some h)
        rw [Set.disjoint_left]
        intro x hx1 hx2
        by_cases h1 : ∃ i : Fin B'.length, B'[i] = w₁ <;>
          by_cases h2 : ∃ j : Fin B'.length, B'[j] = w₂
        · obtain ⟨i, rfl⟩ := h1; obtain ⟨j, rfl⟩ := h2
          rw [hMplus_B i] at hx1; rw [hMplus_B j] at hx2
          obtain ⟨v, hv1, rfl⟩ := hx1
          obtain ⟨v', hv2, hvv⟩ := hx2
          rcases Option.some.inj hvv with rfl
          have hij : i ≠ j := fun h ↦ hw (by rw [h])
          rcases hv1 with hm1 | ha1 <;> rcases hv2 with hm2 | ha2
          · exact (Set.disjoint_left.mp (hM.disjoint hw)) hm1 hm2
          · exact hw (harc_inter_M j B'[i] v' ha2 hm1)
          · exact hw.symm (harc_inter_M i B'[j] v' ha1 hm2)
          · exact (Set.disjoint_left.mp (harc_disj i j hij)) ha1 ha2
        · obtain ⟨i, rfl⟩ := h1
          rw [hMplus_B i] at hx1
          simp only [Mplus, h2, ↓reduceDIte] at hx2
          obtain ⟨v, hv1, rfl⟩ := hx1
          obtain ⟨v', hv2, hvv⟩ := hx2
          rcases Option.some.inj hvv with rfl
          rcases hv1 with hm1 | ha1
          · exact (Set.disjoint_left.mp (hM.disjoint hw)) hm1 hv2
          · exact hw.symm (harc_inter_M i w₂ v' ha1 hv2)
        · obtain ⟨j, rfl⟩ := h2
          simp only [Mplus, h1, ↓reduceDIte] at hx1
          rw [hMplus_B j] at hx2
          obtain ⟨v, hv1, rfl⟩ := hx1
          obtain ⟨v', hv2, hvv⟩ := hx2
          rcases Option.some.inj hvv with rfl
          rcases hv2 with hm2 | ha2
          · exact (Set.disjoint_left.mp (hM.disjoint hw)) hv1 hm2
          · exact hw (harc_inter_M j w₁ v' ha2 hv1)
        · simp only [Mplus, h1, h2, ↓reduceDIte] at hx1 hx2
          obtain ⟨v, hv1, rfl⟩ := hx1
          obtain ⟨v', hv2, hvv⟩ := hx2
          rcases Option.some.inj hvv with rfl
          exact (Set.disjoint_left.mp (hM.disjoint hw)) hv1 hv2
    · -- Edges
      rintro (_ | w₁) (_ | w₂) hadj
      · exact hadj.elim
      · simp only [wheelExtend_adj_none_some] at hadj
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hadj
        let idx : Fin B'.length := ⟨i, hi⟩
        refine ⟨none, rfl, some B[emb idx], ?_, by simp⟩
        change some B[emb idx] ∈ Mplus (some B'[idx])
        rw [hMplus_B idx]
        exact ⟨B[emb idx], Or.inl (hmem idx), rfl⟩
      · simp only [wheelExtend_adj_some_none] at hadj
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hadj
        let idx : Fin B'.length := ⟨i, hi⟩
        refine ⟨some B[emb idx], ?_, none, rfl, by simp⟩
        change some B[emb idx] ∈ Mplus (some B'[idx])
        rw [hMplus_B idx]
        exact ⟨B[emb idx], Or.inl (hmem idx), rfl⟩
      · simp only [wheelExtend_adj_some_some] at hadj
        rcases hadj.2 with hH | hcyc
        · obtain ⟨u, hu, v, hv, huv⟩ := hM.2.2.2 hH
          refine ⟨some u, ?_, some v, ?_, ⟨huv.ne, Or.inl huv⟩⟩
          · by_cases hex : ∃ i : Fin B'.length, B'[i] = w₁
            · simp only [Mplus, hex, ↓reduceDIte]; exact ⟨u, Or.inl hu, rfl⟩
            · simp only [Mplus, hex, ↓reduceDIte]; exact ⟨u, hu, rfl⟩
          · by_cases hex : ∃ i : Fin B'.length, B'[i] = w₂
            · simp only [Mplus, hex, ↓reduceDIte]; exact ⟨v, Or.inl hv, rfl⟩
            · simp only [Mplus, hex, ↓reduceDIte]; exact ⟨v, hv, rfl⟩
        · -- Cyclic edge between `B'[i]` and `B'[nextIdx i]`: last vertex of `arcOf i` is
          -- cyclically adjacent in `B` to `B[emb (nextIdx i)]`!
          have hstep_edge : ∀ i : Fin B'.length, B'[i] ≠ B'[nextIdx i] →
              ∃ a ∈ Mplus (some B'[i]), ∃ b ∈ Mplus (some B'[nextIdx i]),
                (wheelExtend G B).Adj a b := by
            intro i hne_i
            have hnot1 : B'.length ≠ 1 := by
              intro h1
              have : i = nextIdx i := Fin.ext (by
                have := i.2; simp only [nextIdx, h1, Nat.mod_one]; omega)
              exact hne_i (congrArg (fun k ↦ B'[k]) this)
            have hlen_pos : 0 < arcLen i := harcLen_pos i
            set tLast := arcLen i - 1
            have htLast : tLast < arcLen i := Nat.sub_lt hlen_pos Nat.one_pos
            set idxLast : Fin B.length :=
              ⟨((emb i).1 + tLast) % B.length, Nat.mod_lt _ (Fin.pos (emb i))⟩
            have hnext_idx : (idxLast.1 + 1) % B.length = (emb (nextIdx i)).1 := by
              simp only [idxLast]
              have ht1 : tLast + 1 = cyclicDist B.length (emb i).1 (emb (nextIdx i)).1 := by
                have hpos' : 0 < cyclicDist B.length (emb i).1 (emb (nextIdx i)).1 := by
                  simpa [arcLen, hnot1] using hlen_pos
                simp only [tLast, arcLen, hnot1, ↓reduceDIte]
                omega
              rw [Nat.mod_add_mod, add_assoc, ht1]
              exact add_cyclicDist_mod (emb i).2 (emb (nextIdx i)).2
            have hv_ne : B[idxLast] ≠ B[emb (nextIdx i)] := by
              intro heq
              have h1 : B[idxLast] ∈ arcOf i := ⟨tLast, htLast, rfl⟩
              have h2 : B[idxLast] ∈ arcOf (nextIdx i) :=
                heq ▸ mem_cyclicArc_self B (emb (nextIdx i)) (harcLen_pos (nextIdx i))
              have hne_idx : i ≠ nextIdx i := fun h ↦ hne_i (congrArg (fun k ↦ B'[k]) h)
              exact (Set.disjoint_left.mp (harc_disj i (nextIdx i) hne_idx)) h1 h2
            refine ⟨some B[idxLast], ?_, some B[emb (nextIdx i)], ?_, ?_⟩
            · rw [hMplus_B i]
              exact ⟨B[idxLast], Or.inr ⟨tLast, htLast, rfl⟩, rfl⟩
            · rw [hMplus_B (nextIdx i)]
              exact ⟨B[emb (nextIdx i)], Or.inl (hmem (nextIdx i)), rfl⟩
            · rw [wheelExtend_adj_some_some]
              refine ⟨hv_ne, Or.inr ⟨idxLast, Or.inl ⟨rfl, ?_⟩⟩⟩
              congr 1; exact Fin.ext hnext_idx
          obtain ⟨i, h1 | h2⟩ := hcyc
          · rcases h1 with ⟨rfl, rfl⟩
            exact hstep_edge i hadj.1
          · rcases h2 with ⟨rfl, rfl⟩
            obtain ⟨a, ha, b, hb, hab⟩ := hstep_edge i hadj.1.symm
            exact ⟨b, hb, a, ha, hab.symm⟩
  exact ⟨fun h5 ↦ hG.2.1 (h5.trans hminor), fun h33 ↦ hG.2.2 (h33.trans hminor)⟩

end BasicWheelPlanarity

/-! ### 2. Non-Crossing Alternating Boundary Paths Obstruction -/

section NonCrossing

variable {V : Type*}

private theorem exists_trimmed_branch {G : SimpleGraph V}
    (S : Set V) (a b : V) (hS : (G.induce S).Connected) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ S' : Set V, S' ⊆ S ∧ a ∈ S' ∧ b ∉ S' ∧ (G.induce S').Connected ∧
      ∃ u ∈ S', G.Adj u b := by
  obtain ⟨w⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let T : Set V := S \ {b}
  have haT : a ∈ T := ⟨ha, hab⟩
  let S' : Set V := {x : V | ∃ hx : x ∈ T, (G.induce T).Reachable ⟨a, haT⟩ ⟨x, hx⟩}
  have hS'_sub_T : S' ⊆ T := fun _ ⟨hx, _⟩ ↦ hx
  have hS'_sub_S : S' ⊆ S := fun _ hx ↦ (hS'_sub_T hx).1
  have ha' : a ∈ S' := ⟨haT, SimpleGraph.Reachable.refl _⟩
  have hb' : b ∉ S' := fun hbS' ↦ (hS'_sub_T hbS').2 rfl
  have hconn' : (G.induce S').Connected := by
    have hreach_a : ∀ (x : S'), (G.induce S').Reachable ⟨a, ha'⟩ x := by
      rintro ⟨x, hxT, hrx⟩
      obtain ⟨q⟩ := hrx
      have hlift : ∀ {y z : T} (p : (G.induce T).Walk y z),
          (G.induce T).Reachable ⟨a, haT⟩ y →
          ∃ hy : y.1 ∈ S', ∃ hz : z.1 ∈ S',
            (G.induce S').Reachable ⟨y.1, hy⟩ ⟨z.1, hz⟩ := by
        intro y z p
        induction p with
        | @nil y => intro hry; exact ⟨⟨y.2, hry⟩, ⟨y.2, hry⟩, SimpleGraph.Reachable.refl _⟩
        | @cons y u z hyu _ ih =>
          intro hry
          have hru : (G.induce T).Reachable ⟨a, haT⟩ u :=
            hry.trans (SimpleGraph.Adj.reachable (G := G.induce T) hyu)
          obtain ⟨hu', hz', hruz⟩ := ih hru
          exact ⟨⟨y.2, hry⟩, hz',
            (SimpleGraph.Adj.reachable (G := G.induce S') (u := ⟨y.1, ⟨y.2, hry⟩⟩)
              (v := ⟨u.1, hu'⟩) hyu).trans hruz⟩
      obtain ⟨_, _, hres⟩ := hlift q (SimpleGraph.Reachable.refl _)
      exact hres
    exact @SimpleGraph.Connected.mk _ _
      (fun x y ↦ (hreach_a x).symm.trans (hreach_a y)) ⟨⟨a, ha'⟩⟩
  have hex_adj : ∀ {x z : S} (p : (G.induce S).Walk x z),
      z = ⟨b, hb⟩ → x.1 ∈ S' → ∃ u ∈ S', G.Adj u b := by
    intro x z p
    induction p with
    | nil => intro hz hx; subst hz; exact (hb' hx).elim
    | @cons x y z hxy q ih =>
      intro hz hx
      by_cases hyb : y.1 = b
      · exact ⟨x.1, hx, hyb ▸ hxy⟩
      · have hyT : y.1 ∈ T := ⟨y.2, hyb⟩
        have hy' : y.1 ∈ S' :=
          ⟨hyT, hx.2.trans (SimpleGraph.Adj.reachable (G := G.induce T) (u := ⟨x.1, hx.1⟩)
            (v := ⟨y.1, hyT⟩) hxy)⟩
        exact ih hz hy'
  exact ⟨S', hS'_sub_S, ha', hb', hconn', hex_adj w rfl ha'⟩

private def k4CrossingChords : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  symm := ⟨by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
  loopless := ⟨by intro a h; fin_cases a <;> simp at h⟩

private theorem not_isOuterPlaneGraph_k4CrossingChords :
    ¬ IsOuterPlaneGraph k4CrossingChords [0, 1, 2, 3] := by
  intro hH_plane
  let B4 : List (Fin 4) := [0, 1, 2, 3]
  have hW4 : (wheelExtend k4CrossingChords B4).IsWagnerPlanar :=
    (isOuterPlaneGraph_iff_wagner k4CrossingChords B4).mp hH_plane |>.2
  have hiso : completeGraph (Fin 5) ≃g wheelExtend k4CrossingChords B4 :=
    { toEquiv :=
        { toFun := fun k ↦ match k with
            | ⟨0, _⟩ => none
            | ⟨1, _⟩ => some 0
            | ⟨2, _⟩ => some 1
            | ⟨3, _⟩ => some 2
            | ⟨4, _⟩ => some 3
          invFun := fun o ↦ match o with
            | none => 0
            | some 0 => 1
            | some 1 => 2
            | some 2 => 3
            | some 3 => 4
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun o ↦ by
            rcases o with _ | k
            · rfl
            · fin_cases k <;> rfl }
      map_rel_iff' := by
        intro a b
        have hcyc : ∀ x y : Fin 4, x ≠ y → k4CrossingChords.Adj x y ∨ CyclicAdjacent B4 x y := by
          intro x y hxy
          fin_cases x <;> fin_cases y
          · exact absurd rfl hxy
          · exact Or.inr ⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr ⟨⟨3, by decide⟩, Or.inr ⟨by decide, by decide⟩⟩
          · exact Or.inr ⟨⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl hxy
          · exact Or.inr ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr ⟨⟨1, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl hxy
          · exact Or.inr ⟨⟨2, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨⟨3, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr ⟨⟨2, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd rfl hxy
        fin_cases a <;> fin_cases b <;> dsimp only [Equiv.coe_fn_mk]
        · exact ⟨fun h ↦ ((wheelExtend k4CrossingChords B4).loopless.irrefl none h).elim,
            fun h ↦ (h rfl).elim⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_none_some, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_none_some, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_none_some, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_none_some, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_some_none, B4]⟩
        · exact ⟨fun h ↦ ((wheelExtend k4CrossingChords B4).loopless.irrefl _ h).elim,
            fun h ↦ (h rfl).elim⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 0 1 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 0 2 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 0 3 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_some_none, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 1 0 (by decide)⟩⟩
        · exact ⟨fun h ↦ ((wheelExtend k4CrossingChords B4).loopless.irrefl _ h).elim,
            fun h ↦ (h rfl).elim⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 1 2 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 1 3 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_some_none, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 2 0 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 2 1 (by decide)⟩⟩
        · exact ⟨fun h ↦ ((wheelExtend k4CrossingChords B4).loopless.irrefl _ h).elim,
            fun h ↦ (h rfl).elim⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 2 3 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ by simp [wheelExtend_adj_some_none, B4]⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 3 0 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 3 1 (by decide)⟩⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦
            (wheelExtend_adj_some_some ..).mpr ⟨by decide, hcyc 3 2 (by decide)⟩⟩
        · exact ⟨fun h ↦ ((wheelExtend k4CrossingChords B4).loopless.irrefl _ h).elim,
            fun h ↦ (h rfl).elim⟩ }
  exact hW4.1 hiso.toCopy.isMinor

/-- **Alternating-Path Crossing Obstruction**: in a finite outer-face plane graph `(G, B)`,
no two vertex-disjoint walks (with internal vertices disjoint from `B`) can connect alternating
boundary vertices `B[i₀] → B[i₂]` and `B[i₁] → B[i₃]` (`i₀ < i₁ < i₂ < i₃`). Proved by
contracting onto `K_4` with boundary `[0, 1, 2, 3]` via `of_boundary_minor`, whose wheel extension
is isomorphic to `K_5`. -/
theorem IsOuterPlaneGraph.not_crossing_paths [Finite V]
    {G : SimpleGraph V} {B : List V} (hG : IsOuterPlaneGraph G B)
    {i₀ i₁ i₂ i₃ : Fin B.length} (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    {P Q : Set V}
    (hP_conn : (G.induce P).Connected) (hQ_conn : (G.induce Q).Connected)
    (hP0 : B[i₀] ∈ P) (hP2 : B[i₂] ∈ P)
    (hQ1 : B[i₁] ∈ Q) (hQ3 : B[i₃] ∈ Q)
    (hPQ : Disjoint P Q)
    (hPB : ∀ v ∈ P, v ∈ B → v = B[i₀] ∨ v = B[i₂])
    (hQB : ∀ v ∈ Q, v ∈ B → v = B[i₁] ∨ v = B[i₃]) : False := by
  classical
  have h02 : i₀ ≠ i₂ := ne_of_lt (lt_trans h01 h12)
  have h13 : i₁ ≠ i₃ := ne_of_lt (lt_trans h12 h23)
  have hB02 : B[i₀] ≠ B[i₂] := fun h ↦ h02 (Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp h))
  have hB13 : B[i₁] ≠ B[i₃] := fun h ↦ h13 (Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp h))
  obtain ⟨P', hP'_sub, hP'0, hP'2, hP'_conn, uP, huP, huP_adj⟩ :=
    exists_trimmed_branch P B[i₀] B[i₂] hP_conn hP0 hP2 hB02
  obtain ⟨Q', hQ'_sub, hQ'1, hQ'3, hQ'_conn, uQ, huQ, huQ_adj⟩ :=
    exists_trimmed_branch Q B[i₁] B[i₃] hQ_conn hQ1 hQ3 hB13
  let M : Fin 4 → Set V := ![P', Q', {B[i₂]}, {B[i₃]}]
  have hM : IsMinorModel k4CrossingChords G M := by
    rw [isMinorModel_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k
      · exact ⟨B[i₀], hP'0⟩
      · exact ⟨B[i₁], hQ'1⟩
      · exact ⟨B[i₂], rfl⟩
      · exact ⟨B[i₃], rfl⟩
    · intro k; fin_cases k
      · exact hP'_conn
      · exact hQ'_conn
      · exact @SimpleGraph.Connected.mk _ _
          (fun a b ↦ Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a)
          ⟨⟨B[i₂], rfl⟩⟩
      · exact @SimpleGraph.Connected.mk _ _
          (fun a b ↦ Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a)
          ⟨⟨B[i₃], rfl⟩⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      all_goals rw [Set.disjoint_left]; intro v hv1 hv2
      · exact Set.disjoint_left.mp hPQ (hP'_sub hv1) (hQ'_sub hv2)
      · exact hP'2 (hv2 ▸ hv1)
      · exact Set.disjoint_left.mp hPQ (hP'_sub hv1) (hv2 ▸ hQ3)
      · exact Set.disjoint_left.mp hPQ (hP'_sub hv2) (hQ'_sub hv1)
      · exact Set.disjoint_left.mp hPQ (hv2 ▸ hP2) (hQ'_sub hv1)
      · exact hQ'3 (hv2 ▸ hv1)
      · exact hP'2 (hv1 ▸ hv2)
      · exact Set.disjoint_left.mp hPQ (hv1 ▸ hP2) (hQ'_sub hv2)
      · exact Set.disjoint_left.mp hPQ (hv1 ▸ hP2) (hv2 ▸ hQ3)
      · exact Set.disjoint_left.mp hPQ (hP'_sub hv2) (hv1 ▸ hQ3)
      · exact hQ'3 (hv1 ▸ hv2)
      · exact Set.disjoint_left.mp hPQ (hv2 ▸ hP2) (hv1 ▸ hQ3)
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨uP, huP, B[i₂], rfl, huP_adj⟩
      · exact ⟨B[i₂], rfl, uP, huP, huP_adj.symm⟩
      · exact ⟨uQ, huQ, B[i₃], rfl, huQ_adj⟩
      · exact ⟨B[i₃], rfl, uQ, huQ, huQ_adj.symm⟩
  let B4 : List (Fin 4) := [0, 1, 2, 3]
  have hnd4 : B4.Nodup := by decide
  let emb : Fin B4.length → Fin B.length := ![i₀, i₁, i₂, i₃]
  have hemb : StrictMono emb := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      dsimp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at hab ⊢
    all_goals first
      | exact absurd hab (by decide)
      | exact h01 | exact h12 | exact h23
      | exact lt_trans h01 h12 | exact lt_trans h12 h23
      | exact lt_trans (lt_trans h01 h12) h23
  refine not_isOuterPlaneGraph_k4CrossingChords
    (hG.of_boundary_minor hnd4 M hM emb hemb ?_ ?_)
  · intro k; fin_cases k
    · exact hP'0
    · exact hQ'1
    · exact rfl
    · exact rfl
  · intro w j hBj
    have hmemB : B[j] ∈ B := List.getElem_mem j.2
    fin_cases w
    · rcases hPB B[j] (hP'_sub hBj) hmemB with heq | heq
      · exact ⟨0, Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp heq).symm, rfl⟩
      · exact (hP'2 (heq ▸ hBj)).elim
    · rcases hQB B[j] (hQ'_sub hBj) hmemB with heq | heq
      · exact ⟨1, Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp heq).symm, rfl⟩
      · exact (hQ'3 (heq ▸ hBj)).elim
    · exact ⟨2, Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp hBj).symm, rfl⟩
    · exact ⟨3, Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp hBj).symm, rfl⟩

end NonCrossing

/-! ### 3. Parallel Length-3 Fan Preserves Outer-Face Planarity -/

section FanPreservation

variable {V : Type*}

/-- Pull back a minor model of `H` in `cliqueSum g₁ g₂` onto an induced side `G₀ ↪g cliqueSum g₁ g₂`
when every branch set meets `Set.range e` and all edges exiting `Set.range e` leave via the
separator clique `hSumSep g₁ g₂`. -/
private lemma isMinor_of_cliqueSum_embedding {U V₁ V₂ W V₀ : Type*}
    {H : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₀ : SimpleGraph V₀}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    (B : W → Set (Quotient (amalgSetoid g₁ g₂)))
    (hB : IsMinorModel H (cliqueSum g₁ g₂) B)
    (e : G₀ ↪g cliqueSum g₁ g₂)
    (hbnd : ∀ ⦃c₁ c₂⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e →
      (cliqueSum g₁ g₂).Adj c₁ c₂ → c₁ ∈ hSumSep g₁ g₂)
    (hmeet : ∀ w : W, (B w ∩ Set.range e).Nonempty) : IsMinor H G₀ := by
  classical
  obtain ⟨_, hB_conn, hB_disj, hB_adj⟩ := (isMinorModel_iff _ _ _).mp hB
  let S := hSumSep g₁ g₂
  have hS_cl : (cliqueSum g₁ g₂).IsClique S := isClique_hSumSep_cliqueSum g₁ g₂
  have hfirst_exit : ∀ {T : Set (Quotient (amalgSetoid g₁ g₂))}
      {x y : T} (p : ((cliqueSum g₁ g₂).induce T).Walk x y)
      (u : V₀) (hu : e u = x.1) (hy : y.1 ∉ Set.range e),
      ∃ (a : V₀) (ha : a ∈ e ⁻¹' T), e a ∈ S ∧
        (G₀.induce (e ⁻¹' T)).Reachable ⟨u, by change e u ∈ T; rw [hu]; exact x.2⟩ ⟨a, ha⟩ := by
    intro T x y p
    induction p with
    | nil => intro u hu hy; exact (hy ⟨u, hu⟩).elim
    | @cons x z y hxz _ ih =>
      intro u hu hy
      by_cases hz : z.1 ∈ Set.range e
      · obtain ⟨v, hv⟩ := hz
        obtain ⟨a, ha, haS, hreach⟩ := ih v hv hy
        have huv : G₀.Adj u v := e.map_adj_iff.mp (by rw [hu, hv]; exact hxz)
        exact ⟨a, ha, haS,
          (SimpleGraph.Adj.reachable (G := G₀.induce (e ⁻¹' T))
            (u := ⟨u, by change e u ∈ T; rw [hu]; exact x.2⟩)
            (v := ⟨v, by change e v ∈ T; rw [hv]; exact z.2⟩) huv).trans hreach⟩
      · exact ⟨u, by change e u ∈ T; rw [hu]; exact x.2,
          hbnd ⟨u, rfl⟩ hz (by rw [hu]; exact hxz), SimpleGraph.Reachable.refl _⟩
  have hstay : ∀ {T : Set (Quotient (amalgSetoid g₁ g₂))}
      {x y : T} (p : ((cliqueSum g₁ g₂).induce T).Walk x y),
      (∀ z ∈ p.support, z.1 ∈ Set.range e) →
      ∀ (u v : V₀) (hu : e u = x.1) (hv : e v = y.1),
      (G₀.induce (e ⁻¹' T)).Reachable
        ⟨u, by change e u ∈ T; rw [hu]; exact x.2⟩
        ⟨v, by change e v ∈ T; rw [hv]; exact y.2⟩ := by
    intro T x y p
    induction p with
    | nil =>
      intro _ u v hu hv
      obtain rfl := e.injective (hu.trans hv.symm)
      exact SimpleGraph.Reachable.refl _
    | @cons x z y hxz q ih =>
      intro hall u v hu hv
      obtain ⟨w, hw⟩ := hall z (List.mem_cons_of_mem _ q.start_mem_support)
      have huw : G₀.Adj u w := e.map_adj_iff.mp (by rw [hu, hw]; exact hxz)
      exact (SimpleGraph.Adj.reachable (G := G₀.induce (e ⁻¹' T))
        (u := ⟨u, by change e u ∈ T; rw [hu]; exact x.2⟩)
        (v := ⟨w, by change e w ∈ T; rw [hw]; exact z.2⟩) huw).trans
        (ih (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht)) w v hw hv)
  have hhit : ∀ (w : W) (c : Quotient (amalgSetoid g₁ g₂)),
      c ∈ B w → c ∉ Set.range e → ∃ a ∈ e ⁻¹' B w, e a ∈ S := by
    intro w c hc hcN
    obtain ⟨_, hwB, u₀, rfl⟩ := hmeet w
    obtain ⟨p⟩ := (hB_conn w).preconnected ⟨e u₀, hwB⟩ ⟨c, hc⟩
    obtain ⟨a, ha, haS, _⟩ := hfirst_exit p u₀ rfl hcN
    exact ⟨a, ha, haS⟩
  rw [isMinor_iff]
  refine ⟨fun w ↦ e ⁻¹' B w, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w; obtain ⟨_, hwB, u, rfl⟩ := hmeet w; exact ⟨u, hwB⟩
  · intro w
    obtain ⟨_, hw₀, u₀, rfl⟩ := hmeet w
    refine @SimpleGraph.Connected.mk _ _ (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_) ⟨⟨u₀, hw₀⟩⟩
    obtain ⟨p⟩ := (hB_conn w).preconnected ⟨e u, hu⟩ ⟨e v, hv⟩
    by_cases hall : ∀ z ∈ p.support, z.1 ∈ Set.range e
    · exact hstay p hall u v rfl rfl
    · push Not at hall; obtain ⟨z, hz_mem, hz_not⟩ := hall
      obtain ⟨a, ha, haS, hra⟩ := hfirst_exit (p.takeUntil z hz_mem) u rfl hz_not
      obtain ⟨b, hb, hbS, hrb⟩ := hfirst_exit (p.dropUntil z hz_mem).reverse v rfl hz_not
      have hab : (G₀.induce (e ⁻¹' B w)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        if heq : a = b then heq ▸ SimpleGraph.Reachable.refl _
        else SimpleGraph.Adj.reachable (G := G₀.induce (e ⁻¹' B w))
          (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
          (e.map_adj_iff.mp (hS_cl haS hbS (e.injective.ne heq)))
      exact hra.trans (hab.trans hrb.symm)
  · intro w₁ w₂ hne
    exact Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ (hB_disj hne).le_bot ⟨h1, h2⟩
  · intro w₁ w₂ hadj
    obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := hB_adj hadj
    by_cases h1 : c₁ ∈ Set.range e <;> by_cases h2 : c₂ ∈ Set.range e
    · obtain ⟨u, rfl⟩ := h1; obtain ⟨v, rfl⟩ := h2
      exact ⟨u, hc₁, v, hc₂, e.map_adj_iff.mp hc12⟩
    · obtain ⟨u, rfl⟩ := h1; obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h2
      exact ⟨u, hc₁, b, hb, e.map_adj_iff.mp (hS_cl (hbnd ⟨u, rfl⟩ h2 hc12) hbS
        fun h ↦ (hB_disj hadj.ne).le_bot ⟨hc₁, h ▸ hb⟩)⟩
    · obtain ⟨v, rfl⟩ := h2; obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h1
      exact ⟨a, ha, v, hc₂, e.map_adj_iff.mp (hS_cl haS (hbnd ⟨v, rfl⟩ h1 hc12.symm)
        fun h ↦ (hB_disj hadj.ne).le_bot ⟨ha, h.symm ▸ hc₂⟩)⟩
    · obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h1; obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h2
      exact ⟨a, ha, b, hb, e.map_adj_iff.mp (hS_cl haS hbS
        fun h ↦ (hB_disj hadj.ne).le_bot ⟨ha, h ▸ hb⟩)⟩

/-- Any `3`-vertex-connected graph `H` that is a minor of `cliqueSum g₁ g₂` along a `2`-clique
(`Nat.card U ≤ 2`) is already a minor of `G₁` or of `G₂`. -/
private lemma isMinor_of_cliqueSum_two {U V₁ V₂ W : Type*}
    [Finite U]
    {H : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hH3 : H.IsVertexConnected 3) (hU : Nat.card U ≤ 2)
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    (hmin : IsMinor H (cliqueSum g₁ g₂)) :
    IsMinor H G₁ ∨ IsMinor H G₂ := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  obtain ⟨hB_ne, hB_conn, hB_disj, hB_adj⟩ := (isMinorModel_iff _ _ _).mp hB
  let eL := cliqueSumInlEmbedding g₁ g₂
  let eR := cliqueSumInrEmbedding g₁ g₂
  let L := Set.range eL
  let R := Set.range eR
  let S := hSumSep g₁ g₂
  have hS_card : S.encard ≤ 2 := by
    have heq : S = Set.range (fun u : U ↦ amalgInl g₁ g₂ (g₁ u)) := by
      ext c; simp [S, hSumSep_eq_image_range_left, Set.mem_image, Set.mem_range]
    rw [heq, ← Set.image_univ]
    calc ((fun u : U ↦ amalgInl g₁ g₂ (g₁ u)) '' Set.univ).encard
        ≤ (Set.univ : Set U).encard := Set.encard_image_le _ _
      _ = ENat.card U := Set.encard_univ U
      _ = (Nat.card U : ℕ∞) := by rw [ENat.card_eq_coe_natCard]
      _ ≤ 2 := by exact_mod_cast hU
  have hcov : ∀ c, c ∈ L ∨ c ∈ R := fun c ↦ by
    rcases exists_amalgInl_or_amalgInr (f₁ := g₁) (f₂ := g₂) c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩
    · exact Or.inr ⟨y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩
  have hbndL : ∀ ⦃c₁ c₂⦄, c₁ ∈ L → c₂ ∉ L → (cliqueSum g₁ g₂).Adj c₁ c₂ → c₁ ∈ S := by
    rintro _ c₂ ⟨x, rfl⟩ hc₂ hadj
    rcases exists_amalgInl_or_amalgInr (f₁ := g₁) (f₂ := g₂) c₂ with ⟨x', rfl⟩ | ⟨y, rfl⟩
    · exact (hc₂ ⟨x', cliqueSumInlEmbedding_apply g₁ g₂ x'⟩).elim
    · rw [cliqueSumInlEmbedding_apply] at hadj ⊢
      exact amalgInl_mem_hSumSep_iff.mpr (by_contra fun hx ↦ not_hSum_adj_of_notMem_range hx
        (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₁ u, by
          simp [eL, cliqueSumInlEmbedding_apply, ← hu, amalgInl_apply_f₁_eq_amalgInr]⟩) hadj)
  have hbndR : ∀ ⦃c₁ c₂⦄, c₁ ∈ R → c₂ ∉ R → (cliqueSum g₁ g₂).Adj c₁ c₂ → c₁ ∈ S := by
    rintro _ c₂ ⟨y, rfl⟩ hc₂ hadj
    rcases exists_amalgInl_or_amalgInr (f₁ := g₁) (f₂ := g₂) c₂ with ⟨x, rfl⟩ | ⟨y', rfl⟩
    · rw [cliqueSumInrEmbedding_apply] at hadj ⊢
      exact amalgInr_mem_hSumSep_iff.mpr (by_contra fun hy ↦ not_hSum_adj_of_notMem_range
        (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₂ u, by
          simp [eR, cliqueSumInrEmbedding_apply, ← hu, ← amalgInl_apply_f₁_eq_amalgInr]⟩)
        hy hadj.symm)
    · exact (hc₂ ⟨y', cliqueSumInrEmbedding_apply g₁ g₂ y'⟩).elim
  have hS_sub_L : S ⊆ L := by
    intro c hc
    dsimp only [S] at hc
    rw [hSumSep_eq_image_range_left] at hc
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hc
    exact ⟨g₁ u, cliqueSumInlEmbedding_apply g₁ g₂ (g₁ u)⟩
  have hS_sub_R : S ⊆ R := by
    intro c hc
    dsimp only [S] at hc
    rw [hSumSep_eq_image_range_right] at hc
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hc
    exact ⟨g₂ u, cliqueSumInrEmbedding_apply g₁ g₂ (g₂ u)⟩
  -- Every branch set meeting both `L` and `R` meets `S` (by walk first-exit).
  have hmeetS : ∀ w : W, (B w ∩ L).Nonempty → (B w ∩ R).Nonempty → (B w ∩ S).Nonempty := by
    intro w ⟨a, haB, haL⟩ ⟨b, hbB, hbR⟩
    by_cases hbL : b ∈ L
    · obtain ⟨x, rfl⟩ := hbL
      obtain ⟨y, hy⟩ := hbR
      have : eL x ∈ L ∩ R := ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hLR : L ∩ R = S := by
        have h1 : L = Set.range (amalgInl g₁ g₂) := by
          ext c; simp [L, eL, cliqueSumInlEmbedding_apply]
        have h2 : R = Set.range (amalgInr g₁ g₂) := by
          ext c; simp [R, eR, cliqueSumInrEmbedding_apply]
        rw [h1, h2]
        exact (hSumSep_eq_range_inter_range g₁ g₂).symm
      exact ⟨eL x, hbB, hLR ▸ this⟩
    · obtain ⟨p⟩ := (hB_conn w).preconnected ⟨a, haB⟩ ⟨b, hbB⟩
      have hex : ∀ {x y : B w} (q : ((cliqueSum g₁ g₂).induce (B w)).Walk x y),
          x.1 ∈ L → y.1 ∉ L → ∃ z : B w, z.1 ∈ S := by
        intro x y q
        induction q with
        | nil => intro h1 h2; exact (h2 h1).elim
        | @cons x u y hxu _ ih =>
          intro hxL hyNL
          by_cases huL : u.1 ∈ L
          · exact ih huL hyNL
          · exact ⟨x, hbndL hxL huL hxu⟩
      obtain ⟨z, hzS⟩ := hex p haL hbL
      exact ⟨z.1, z.2, hzS⟩
  -- Either all branch sets meet `L` or all branch sets meet `R`.
  have hor : (∀ w : W, (B w ∩ L).Nonempty) ∨ (∀ w : W, (B w ∩ R).Nonempty) := by
    by_contra h
    push Not at h
    obtain ⟨⟨wR, hwR⟩, ⟨wL, hwL⟩⟩ := h
    let K : Set W := {w : W | (B w ∩ S).Nonempty}
    have hK_card : K.encard ≤ 2 := by
      have hch : ∀ w : K, ∃ s : S, s.1 ∈ B w.1 := fun w ↦ by
        obtain ⟨s, hsB, hsS⟩ := w.2; exact ⟨⟨s, hsS⟩, hsB⟩
      choose f hf using hch
      have hinj : Function.Injective f := fun w₁ w₂ heq ↦ by
        by_contra hne
        have hne' : w₁.1 ≠ w₂.1 := fun h' ↦ hne (Subtype.ext h')
        exact Set.disjoint_left.mp (hB_disj hne') (hf w₁) (heq ▸ hf w₂)
      have h1 : K.encard = ENat.card K := (ENat.card_coe_set_eq K).symm
      have h2 : S.encard = ENat.card S := (ENat.card_coe_set_eq S).symm
      rw [h1]
      exact (ENat.card_le_card_of_injective hinj).trans (h2 ▸ hS_card)
    have hwL_notK : wL ∉ K := fun ⟨s, hsB, hsS⟩ ↦ by
      have : s ∈ B wL ∩ R := ⟨hsB, hS_sub_R hsS⟩
      rw [hwL] at this; exact this
    have hwR_notK : wR ∉ K := fun ⟨s, hsB, hsS⟩ ↦ by
      have : s ∈ B wR ∩ L := ⟨hsB, hS_sub_L hsS⟩
      rw [hwR] at this; exact this
    have hpre := (isVertexConnected_iff.mp hH3).2 (lt_of_le_of_lt hK_card (by decide))
    obtain ⟨p⟩ := hpre ⟨wL, hwL_notK⟩ ⟨wR, hwR_notK⟩
    have hside : ∀ w : (Kᶜ : Set W),
        (B w.1 ⊆ L ∧ Disjoint (B w.1) R) ∨ (B w.1 ⊆ R ∧ Disjoint (B w.1) L) := by
      intro w
      by_cases hL : (B w.1 ∩ L).Nonempty
      · left
        have hnoR : ¬ (B w.1 ∩ R).Nonempty := fun hR ↦ w.2 (hmeetS w.1 hL hR)
        refine ⟨fun c hc ↦ (hcov c).resolve_right (fun hcR ↦ hnoR ⟨c, hc, hcR⟩),
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnoR)⟩
      · right
        have hnoL : Disjoint (B w.1) L :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hL)
        exact ⟨fun c hc ↦ (hcov c).resolve_left (fun hcL ↦ Set.disjoint_left.mp hnoL hc hcL), hnoL⟩
    have hwL_L : B wL ⊆ L := fun c hc ↦ (hcov c).resolve_right fun hcR ↦ by
      have : c ∈ B wL ∩ R := ⟨hc, hcR⟩; rw [hwL] at this; exact this
    have hwR_R : Disjoint (B wR) L := Set.disjoint_iff_inter_eq_empty.mpr hwR
    have hstep : ∀ {x y : (Kᶜ : Set W)} (q : (H.induce Kᶜ).Walk x y),
        B x.1 ⊆ L → B y.1 ⊆ L := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x u y hxu _ ih =>
        intro hxL
        apply ih
        rcases hside u with ⟨huL, _⟩ | ⟨_, huNL⟩
        · exact huL
        · exfalso
          obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := hB_adj hxu
          have hc₁L : c₁ ∈ L := hxL hc₁
          have hc₂NL : c₂ ∉ L := fun h ↦ Set.disjoint_left.mp huNL hc₂ h
          exact x.2 ⟨c₁, hc₁, hbndL hc₁L hc₂NL hc12⟩
    have hwR_L := hstep p hwL_L
    obtain ⟨c, hc⟩ := hB_ne wR
    exact Set.disjoint_left.mp hwR_R hc (hwR_L hc)
  rcases hor with hL | hR
  · exact Or.inl (isMinor_of_cliqueSum_embedding g₁ g₂ B hB eL hbndL hL)
  · exact Or.inr (isMinor_of_cliqueSum_embedding g₁ g₂ B hB eR hbndR hR)

/-- Adding one length-3 path `u — 0 — 1 — v` in parallel with `(u, v)`. -/
private def addParallelPath3Graph (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 2) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr i => (a = u ∧ i = 0) ∨ (a = v ∧ i = 1)
    | Sum.inr i, Sum.inl a => (a = u ∧ i = 0) ∨ (a = v ∧ i = 1)
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G.loopless.irrefl a h
    · exact h rfl⟩

/-- Adding one length-3 path `u — a — b — v` in parallel with an existing edge `G.Adj u v`
preserves Wagner planarity. -/
private lemma isWagnerPlanar_addParallelPath3 {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) {u v : V} (huv : G.Adj u v) :
    (addParallelPath3Graph G u v).IsWagnerPlanar := by
  let K4 : SimpleGraph (Fin 4) := completeGraph (Fin 4)
  let g₁ : Copy (completeGraph (Fin 2)) G :=
    ⟨⟨fun i ↦ if i = 0 then u else v, fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa using huv
      · simpa using huv.symm
      · exact (hij rfl).elim⟩,
     fun i j h ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact (huv.ne (by simpa using h)).elim
      · exact (huv.ne' (by simpa using h)).elim
      · rfl⟩
  let g₂ : Copy (completeGraph (Fin 2)) K4 :=
    ⟨⟨fun i ↦ if i = 0 then 0 else 1, fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [K4] at hij ⊢⟩,
     fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  let toQ : V ⊕ Fin 2 → Quotient (amalgSetoid g₁ g₂)
    | Sum.inl a => amalgInl g₁ g₂ a
    | Sum.inr 0 => amalgInr g₁ g₂ 2
    | Sum.inr 1 => amalgInr g₁ g₂ 3
  have hinj : Function.Injective toQ := by
    rintro (a | i) (b | j) h
    · exact congrArg Sum.inl (amalgInl_injective g₁.injective g₂.injective h)
    · exfalso
      fin_cases j
      · obtain ⟨k, _, hk2⟩ := (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp h
        fin_cases k <;> simp [g₂] at hk2
      · obtain ⟨k, _, hk3⟩ := (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp h
        fin_cases k <;> simp [g₂] at hk3
    · exfalso
      fin_cases i
      · obtain ⟨k, _, hk2⟩ := (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp h.symm
        fin_cases k <;> simp [g₂] at hk2
      · obtain ⟨k, _, hk3⟩ := (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp h.symm
        fin_cases k <;> simp [g₂] at hk3
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (amalgInr_injective g₁.injective g₂.injective h) (by decide)
      · exact absurd (amalgInr_injective g₁.injective g₂.injective h) (by decide)
      · rfl
  have hcopy : Copy (addParallelPath3Graph G u v) (cliqueSum g₁ g₂) :=
    ⟨⟨toQ, by
      rintro (a | i) (b | j) h
      · change (cliqueSum g₁ g₂).Adj (amalgInl g₁ g₂ a) (amalgInl g₁ g₂ b)
        rw [← cliqueSumInlEmbedding_apply, ← cliqueSumInlEmbedding_apply]
        exact (cliqueSumInlEmbedding g₁ g₂).map_adj_iff.mpr h
      · fin_cases j <;> rcases h with ⟨ha, h0⟩ | ⟨ha, h1⟩
        · have hu : amalgInl g₁ g₂ u = amalgInr g₁ g₂ 0 :=
            amalgInl_apply_f₁_eq_amalgInr g₁ g₂ 0
          change (cliqueSum g₁ g₂).Adj (amalgInl g₁ g₂ a) (amalgInr g₁ g₂ 2)
          rw [ha, hu, ← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (show K4.Adj 0 2 by decide)
        · simp at h1
        · simp at h0
        · have hv : amalgInl g₁ g₂ v = amalgInr g₁ g₂ 1 :=
            amalgInl_apply_f₁_eq_amalgInr g₁ g₂ 1
          change (cliqueSum g₁ g₂).Adj (amalgInl g₁ g₂ a) (amalgInr g₁ g₂ 3)
          rw [ha, hv, ← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (show K4.Adj 1 3 by decide)
      · fin_cases i <;> rcases h with ⟨hb, h0⟩ | ⟨hb, h1⟩
        · have hu : amalgInl g₁ g₂ u = amalgInr g₁ g₂ 0 :=
            amalgInl_apply_f₁_eq_amalgInr g₁ g₂ 0
          change (cliqueSum g₁ g₂).Adj (amalgInr g₁ g₂ 2) (amalgInl g₁ g₂ b)
          rw [hb, hu, ← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (show K4.Adj 2 0 by decide)
        · simp at h1
        · simp at h0
        · have hv : amalgInl g₁ g₂ v = amalgInr g₁ g₂ 1 :=
            amalgInl_apply_f₁_eq_amalgInr g₁ g₂ 1
          change (cliqueSum g₁ g₂).Adj (amalgInr g₁ g₂ 3) (amalgInl g₁ g₂ b)
          rw [hb, hv, ← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (show K4.Adj 3 1 by decide)
      · fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
        · change (cliqueSum g₁ g₂).Adj (amalgInr g₁ g₂ 2) (amalgInr g₁ g₂ 3)
          rw [← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (show K4.Adj 2 3 by decide)
        · change (cliqueSum g₁ g₂).Adj (amalgInr g₁ g₂ 3) (amalgInr g₁ g₂ 2)
          rw [← cliqueSumInrEmbedding_apply, ← cliqueSumInrEmbedding_apply]
          exact (cliqueSumInrEmbedding g₁ g₂).map_adj_iff.mpr (show K4.Adj 3 2 by decide)⟩, hinj⟩
  have hK5_3 : (completeGraph (Fin 5)).IsVertexConnected 3 := by
    rw [isVertexConnected_iff]
    refine ⟨by norm_num, fun {S} _ a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; rfl
    · exact SimpleGraph.Adj.reachable (fun h ↦ hab (Subtype.ext h))
  have hK33_3 : (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 3 := by
    classical
    rw [isVertexConnected_iff]
    refine ⟨by norm_num, fun {S} hS ↦ ?_⟩
    have hcard : S.toFinset.card < 3 := by
      have : (S.toFinset.card : ℕ∞) < 3 := by
        simpa [Set.encard_eq_coe_toFinset_card] using hS
      exact_mod_cast this
    have hex_l : ∃ kl : Fin 3, Sum.inl kl ∉ S := by
      by_contra h; push Not at h
      have hsub : (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)) ⊆ S.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Set.mem_toFinset.mpr (h k)
      have h3 : 3 ≤ S.toFinset.card := by
        simpa [Finset.card_image_of_injective _ Sum.inl_injective] using Finset.card_le_card hsub
      omega
    have hex_r : ∃ kr : Fin 3, Sum.inr kr ∉ S := by
      by_contra h; push Not at h
      have hsub : (Finset.univ.image (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) ⊆ S.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Set.mem_toFinset.mpr (h k)
      have h3 : 3 ≤ S.toFinset.card := by
        simpa [Finset.card_image_of_injective _ Sum.inr_injective] using Finset.card_le_card hsub
      omega
    obtain ⟨kl, hkl⟩ := hex_l
    obtain ⟨kr, hkr⟩ := hex_r
    intro a b
    rcases a with ⟨a1 | a2, ha⟩ <;> rcases b with ⟨b1 | b2, hb⟩
    · exact (SimpleGraph.Adj.reachable (G := (completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ)
        (u := ⟨Sum.inl a1, ha⟩) (v := ⟨Sum.inr kr, hkr⟩) (by simp)).trans
        (SimpleGraph.Adj.reachable (G := (completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ)
          (u := ⟨Sum.inr kr, hkr⟩) (v := ⟨Sum.inl b1, hb⟩) (by simp))
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact (SimpleGraph.Adj.reachable (G := (completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ)
        (u := ⟨Sum.inr a2, ha⟩) (v := ⟨Sum.inl kl, hkl⟩) (by simp)).trans
        (SimpleGraph.Adj.reachable (G := (completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ)
          (u := ⟨Sum.inl kl, hkl⟩) (v := ⟨Sum.inr b2, hb⟩) (by simp))
  have hK4_W : K4.IsWagnerPlanar := isWagnerPlanar_of_card_le_four K4 (by simp)
  constructor
  · intro h5
    rcases isMinor_of_cliqueSum_two hK5_3 (by simp) g₁ g₂ (h5.trans hcopy.isMinor) with h1 | h2
    · exact hW.1 h1
    · exact hK4_W.1 h2
  · intro h33
    rcases isMinor_of_cliqueSum_two hK33_3 (by simp) g₁ g₂ (h33.trans hcopy.isMinor) with h1 | h2
    · exact hW.2 h1
    · exact hK4_W.2 h2

/-- **Parallel Length-3 Fan Preserves Outer-Face Planarity**: replacing any edge `s(u, v)` of a
finite outer-face plane graph `(G, B)` by `k` internally disjoint length-3 paths
`u — (i, 0) — (i, 1) — v` preserves `IsOuterPlaneGraph` (with outer face `B.map Sum.inl`). -/
theorem IsOuterPlaneGraph.replaceEdgeWithFan [Finite V] {G : SimpleGraph V} {B : List V}
    (hG : IsOuterPlaneGraph G B) {u v : V} (huv : G.Adj u v) (k : ℕ) :
    IsOuterPlaneGraph (replaceEdgeWithFan G u v k) (B.map Sum.inl) := by
  rw [isOuterPlaneGraph_iff_wagner] at hG ⊢
  refine ⟨hG.1.map Sum.inl_injective, ?_⟩
  let withFan : (k : ℕ) → SimpleGraph (Option V ⊕ Fin k × Fin 2) := fun k ↦
    { Adj := fun x y ↦ match x, y with
        | Sum.inl a, Sum.inl b => (wheelExtend G B).Adj a b
        | Sum.inl a, Sum.inr (_, b) => (a = some u ∧ b = 0) ∨ (a = some v ∧ b = 1)
        | Sum.inr (_, b), Sum.inl a => (a = some u ∧ b = 0) ∨ (a = some v ∧ b = 1)
        | Sum.inr (i, b), Sum.inr (j, c) => i = j ∧ b ≠ c
      symm := ⟨by
        rintro (a | ⟨i, b⟩) (c | ⟨j, d⟩) h
        · exact h.symm
        · exact h
        · exact h
        · exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨by
        rintro (a | ⟨i, b⟩) h
        · exact (wheelExtend G B).loopless.irrefl a h
        · exact h.2 rfl⟩ }
  have hW_fan : ∀ m : ℕ, (withFan m).IsWagnerPlanar := by
    intro m
    induction m with
    | zero =>
      let iso : withFan 0 ≃g wheelExtend G B :=
        { toEquiv :=
            { toFun := fun x ↦ match x with | Sum.inl a => a | Sum.inr p => p.1.elim0
              invFun := Sum.inl
              left_inv := by
                rintro (a | ⟨i, _⟩)
                · rfl
                · exact i.elim0
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := by
            rintro (a | ⟨i, _⟩) (b | ⟨j, _⟩)
            · rfl
            · exact j.elim0
            · exact i.elim0
            · exact i.elim0 }
      exact (SimpleGraph.Iso.isWagnerPlanar_iff iso).mpr hG.2
    | succ m ih =>
      have huv_m : (withFan m).Adj (Sum.inl (some u)) (Sum.inl (some v)) :=
        ⟨huv.ne, Or.inl huv⟩
      have hstep := isWagnerPlanar_addParallelPath3 ih huv_m
      let eVert : (Option V ⊕ Fin (m + 1) × Fin 2) ≃ ((Option V ⊕ Fin m × Fin 2) ⊕ Fin 2) :=
        { toFun := fun x ↦ match x with
            | Sum.inl a => Sum.inl (Sum.inl a)
            | Sum.inr (i, b) =>
              if h : i.1 < m then Sum.inl (Sum.inr (⟨i.1, h⟩, b)) else Sum.inr b
          invFun := fun y ↦ match y with
            | Sum.inl (Sum.inl a) => Sum.inl a
            | Sum.inl (Sum.inr (i, b)) => Sum.inr (i.castSucc, b)
            | Sum.inr b => Sum.inr (Fin.last m, b)
          left_inv := by
            rintro (a | ⟨i, b⟩)
            · rfl
            · by_cases h : i.1 < m
              · simp [h, Fin.castSucc]
              · have hi : i = Fin.last m :=
                  Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
                simp [hi]
          right_inv := by
            rintro ((a | ⟨i, b⟩) | b)
            · rfl
            · simp [i.2]
            · simp }
      have hcopy : Copy (withFan (m + 1))
          (addParallelPath3Graph (withFan m) (Sum.inl (some u)) (Sum.inl (some v))) :=
        ⟨⟨eVert, by
          rintro (a | ⟨i, b⟩) (c | ⟨j, d⟩) h
          · exact h
          · by_cases hj : j.1 < m <;>
              simpa [eVert, hj, withFan, addParallelPath3Graph] using h
          · by_cases hi : i.1 < m <;>
              simpa [eVert, hi, withFan, addParallelPath3Graph] using h
          · rcases h with ⟨rfl, hbd⟩
            by_cases hi : i.1 < m <;>
              simp [eVert, hi, withFan, addParallelPath3Graph, hbd]⟩, eVert.injective⟩
      exact ⟨fun h5 ↦ hstep.1 (h5.trans hcopy.isMinor),
        fun h33 ↦ hstep.2 (h33.trans hcopy.isMinor)⟩
  let emb : Option (V ⊕ Fin k × Fin 2) → Option V ⊕ Fin k × Fin 2
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr p) => Sum.inr p
  have hinj : Function.Injective emb := by
    rintro (_ | (a | p)) (_ | (b | q)) h <;> simp [emb] at h <;> simp [h]
  have hcopy : Copy
      (wheelExtend (Papers.arxiv_2108_12879.replaceEdgeWithFan G u v k) (B.map Sum.inl))
      (withFan k) :=
    ⟨⟨emb, by
      rintro (_ | (a | ⟨i, b⟩)) (_ | (c | ⟨j, d⟩)) h
      · exact h.elim
      · simp only [wheelExtend_adj_none_some, List.mem_map] at h
        obtain ⟨x, hx, hxa⟩ := h
        exact Sum.inl_injective hxa ▸ hx
      · simp only [wheelExtend_adj_none_some, List.mem_map] at h
        obtain ⟨_, _, hp⟩ := h; simp at hp
      · simp only [wheelExtend_adj_some_none, List.mem_map] at h
        obtain ⟨x, hx, hxa⟩ := h
        exact Sum.inl_injective hxa ▸ hx
      · simp only [wheelExtend_adj_some_some] at h
        refine ⟨fun heq ↦ h.1 (congrArg Sum.inl heq), ?_⟩
        rcases h.2 with h1 | h2
        · exact Or.inl h1.1
        · right
          obtain ⟨idx, h1 | h2⟩ := h2
          · refine ⟨⟨idx.1, by simpa using idx.2⟩, Or.inl ?_⟩
            have h1a : Sum.inl (B[idx.1]'(by simpa using idx.2)) =
                (Sum.inl a : V ⊕ Fin k × Fin 2) := by simpa using h1.1
            have h1c : Sum.inl (B[(idx.1 + 1) % B.length]'(Nat.mod_lt _ (by
                have := idx.2; simp at this; omega))) =
                (Sum.inl c : V ⊕ Fin k × Fin 2) := by simpa using h1.2
            exact ⟨Sum.inl_injective h1a, Sum.inl_injective h1c⟩
          · refine ⟨⟨idx.1, by simpa using idx.2⟩, Or.inr ?_⟩
            have h2c : Sum.inl (B[idx.1]'(by simpa using idx.2)) =
                (Sum.inl c : V ⊕ Fin k × Fin 2) := by simpa using h2.1
            have h2a : Sum.inl (B[(idx.1 + 1) % B.length]'(Nat.mod_lt _ (by
                have := idx.2; simp at this; omega))) =
                (Sum.inl a : V ⊕ Fin k × Fin 2) := by simpa using h2.2
            exact ⟨Sum.inl_injective h2c, Sum.inl_injective h2a⟩
      · simp only [wheelExtend_adj_some_some] at h
        rcases h.2 with h1 | h2
        · simpa [replaceEdgeWithFan_adj_inl_inr, withFan, emb] using h1
        · exfalso
          obtain ⟨idx, h1 | h2⟩ := h2
          · have h1r : Sum.inl (B[(idx.1 + 1) % B.length]'(Nat.mod_lt _ (by
                have := idx.2; simp at this; omega))) =
                (Sum.inr (j, d) : V ⊕ Fin k × Fin 2) := by simpa using h1.2
            exact Sum.inl_ne_inr h1r
          · have h2l : Sum.inl (B[idx.1]'(by simpa using idx.2)) =
                (Sum.inr (j, d) : V ⊕ Fin k × Fin 2) := by simpa using h2.1
            exact Sum.inl_ne_inr h2l
      · simp only [wheelExtend_adj_some_none, List.mem_map] at h
        obtain ⟨_, _, hp⟩ := h; simp at hp
      · simp only [wheelExtend_adj_some_some] at h
        rcases h.2 with h1 | h2
        · simpa [replaceEdgeWithFan_adj_inr_inl, withFan, emb] using h1
        · exfalso
          obtain ⟨idx, h1 | h2⟩ := h2
          · have h1l : Sum.inl (B[idx.1]'(by simpa using idx.2)) =
                (Sum.inr (i, b) : V ⊕ Fin k × Fin 2) := by simpa using h1.1
            exact Sum.inl_ne_inr h1l
          · have h2r : Sum.inl (B[(idx.1 + 1) % B.length]'(Nat.mod_lt _ (by
                have := idx.2; simp at this; omega))) =
                (Sum.inr (i, b) : V ⊕ Fin k × Fin 2) := by simpa using h2.2
            exact Sum.inl_ne_inr h2r
      · simp only [wheelExtend_adj_some_some] at h
        rcases h.2 with h1 | h2
        · exact h1
        · exfalso
          obtain ⟨idx, h1 | h2⟩ := h2
          · have h1l : Sum.inl (B[idx.1]'(by simpa using idx.2)) =
                (Sum.inr (i, b) : V ⊕ Fin k × Fin 2) := by simpa using h1.1
            exact Sum.inl_ne_inr h1l
          · have h2l : Sum.inl (B[idx.1]'(by simpa using idx.2)) =
                (Sum.inr (j, d) : V ⊕ Fin k × Fin 2) := by simpa using h2.1
            exact Sum.inl_ne_inr h2l⟩, hinj⟩
  exact ⟨fun h5 ↦ (hW_fan k).1 (h5.trans hcopy.isMinor),
    fun h33 ↦ (hW_fan k).2 (h33.trans hcopy.isMinor)⟩

end FanPreservation

end Papers.arxiv_2108_12879
