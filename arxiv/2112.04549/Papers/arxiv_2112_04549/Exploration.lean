module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.ConfigurationModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BFS Configuration Exploration, Interesting Vertices, and Dispensable Edges

Formalizes the deterministic phase-by-phase BFS edge-exposure process of Bollobás (1982) and
Section 3.2 of Mathieu and Zhou (`arXiv:2112.04549`), together with:

* `ell`, `U_le`, `card_U_le_mul_le`: distance `\ell(x) = min(δ(x, v), δ(x, w))` to `{v, w}` and
  the neighborhood volume bound (`main.tex:358-360, 522`).
* `ExploreState`, `exploreState`, `exploreFinal`: deterministic BFS edge-exposure state machine
  whose next-half-edge choice depends solely on previously exposed arcs (`main.tex:362-375`).
* **Fact 2**: `exploreFinal_pred_left`, `exploreFinal_pred_right`,
  `exploreFinal_ell_eq_add_one_of_pred`, and `exploreFinal_indisp_pred` (`main.tex:377-382`).
* **Definition 1 & Lemma 4**:
  `IsAllIndispensable`, `IsInteresting`, `interestingSet`, and
  `interestingSet_union_subset_distinguishers` (`main.tex:386-400, 411-481`).
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2112_04549

/-! ### Distance to `{v, w}` and neighborhood growth (`main.tex:358-360, 522`) -/

section DistanceAndShells

/-- Extended distance `\ell(x) = min(δ(x, v), δ(x, w))` in `C.toSimpleGraph` (`main.tex:358`). -/
noncomputable def ell {n Δ : ℕ} (C : Config n Δ) (v w x : Fin n) : ℕ∞ :=
  min (C.toSimpleGraph.edist v x) (C.toSimpleGraph.edist w x)

/-- Neighborhood `U_{≤ L} = { x | \ell(x) ≤ L }` (`main.tex:360`). -/
noncomputable def U_le {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ ell C v w x ≤ (L : ℕ∞)

theorem mem_U_le {n Δ : ℕ} {C : Config n Δ} {v w x : Fin n} {L : ℕ} :
    x ∈ U_le C v w L ↔ ell C v w x ≤ (L : ℕ∞) := by
  classical
  simp [U_le]

theorem ell_le_edist_left {n Δ : ℕ} (C : Config n Δ) (v w x : Fin n) :
    ell C v w x ≤ C.toSimpleGraph.edist v x := min_le_left _ _

theorem ell_le_edist_right {n Δ : ℕ} (C : Config n Δ) (v w x : Fin n) :
    ell C v w x ≤ C.toSimpleGraph.edist w x := min_le_right _ _

theorem ell_left {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) : ell C v w v = 0 := by
  simp [ell]

theorem ell_right {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) : ell C v w w = 0 := by
  simp [ell]

theorem ell_comm {n Δ : ℕ} (C : Config n Δ) (v w x : Fin n) :
    ell C v w x = ell C w v x := min_comm _ _

theorem ell_adj_le_add_one {n Δ : ℕ} {C : Config n Δ} {v w x y : Fin n}
    (hadj : C.toSimpleGraph.Adj x y) : ell C v w y ≤ ell C v w x + 1 := by
  unfold ell
  have h1 : C.toSimpleGraph.edist v y ≤ C.toSimpleGraph.edist v x + 1 := by
    rw [SimpleGraph.edist_comm (u := v), SimpleGraph.edist_comm (u := v) (v := x)]
    exact hadj.symm.edist_le_edist_add_one v
  have h2 : C.toSimpleGraph.edist w y ≤ C.toSimpleGraph.edist w x + 1 := by
    rw [SimpleGraph.edist_comm (u := w), SimpleGraph.edist_comm (u := w) (v := x)]
    exact hadj.symm.edist_le_edist_add_one w
  rcases le_total (C.toSimpleGraph.edist v x) (C.toSimpleGraph.edist w x) with hle | hle
  · rw [min_eq_left hle]; exact (min_le_left _ _).trans h1
  · rw [min_eq_right hle]; exact (min_le_right _ _).trans h2

/-- If `ell C v w x = k + 1`, there exists an adjacent vertex `u` with `ell C v w u = k`. -/
theorem exists_adj_ell_eq_of_ell_eq_add_one {n Δ : ℕ} {C : Config n Δ} {v w x : Fin n} {k : ℕ}
    (hx : ell C v w x = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ u : Fin n, C.toSimpleGraph.Adj u x ∧ ell C v w u = (k : ℕ∞) := by
  have hcast : ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
  rcases min_choice (C.toSimpleGraph.edist v x) (C.toSimpleGraph.edist w x) with h | h
  · have hvx : C.toSimpleGraph.edist v x = (k : ℕ∞) + 1 := by
      unfold ell at hx; rw [h] at hx; rw [hx, hcast]
    obtain ⟨u, hux, hvu⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hvx
    refine ⟨u, hux, le_antisymm ((ell_le_edist_left C v w u).trans hvu.le) ?_⟩
    have hstep := ell_adj_le_add_one hux (v := v) (w := w)
    rw [hx, hcast] at hstep
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hstep
  · have hwx : C.toSimpleGraph.edist w x = (k : ℕ∞) + 1 := by
      unfold ell at hx; rw [h] at hx; rw [hx, hcast]
    obtain ⟨u, hux, hwu⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hwx
    refine ⟨u, hux, le_antisymm ((ell_le_edist_right C v w u).trans hwu.le) ?_⟩
    have hstep := ell_adj_le_add_one hux (v := v) (w := w)
    rw [hx, hcast] at hstep
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hstep

/-- Degree of every vertex in `C.toSimpleGraph` is at most `Δ`. -/
theorem degree_config_toSimpleGraph_le {n Δ : ℕ} (C : Config n Δ) (u : Fin n) :
    (Finset.univ.filter fun x : Fin n ↦ C.toSimpleGraph.Adj u x).card ≤ Δ := by
  classical
  have hsub : (Finset.univ.filter fun x : Fin n ↦ C.toSimpleGraph.Adj u x) ⊆
      Finset.univ.image (fun i : Fin Δ ↦ (C.val (u, i)).1) := by
    intro x hx
    obtain ⟨_, i, hi⟩ := (Config.toSimpleGraph_adj_iff C).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))

/-- **Neighborhood growth bound (`main.tex:522`)**: for `Δ ≥ 3`,
`(Δ - 2) * |U_{≤ L}| ≤ 2 * Δ * (Δ - 1) ^ L`. -/
theorem card_U_le_mul_le {n Δ : ℕ} (hΔ : 3 ≤ Δ) (C : Config n Δ) (v w : Fin n) (L : ℕ) :
    (Δ - 2) * (U_le C v w L).card ≤ 2 * Δ * (Δ - 1) ^ L := by
  classical
  let U : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun x ↦ ell C v w x = (k : ℕ∞)
  have hU0 : (U 0).card ≤ 2 := by
    have hsub : U 0 ⊆ ({v, w} : Finset (Fin n)) := by
      intro x hx
      have h0 : ell C v w x = 0 := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      unfold ell at h0
      rcases min_choice (C.toSimpleGraph.edist v x) (C.toSimpleGraph.edist w x) with h | h
      · rw [h] at h0
        exact Or.inl (SimpleGraph.edist_eq_zero_iff.mp h0).symm
      · rw [h] at h0
        exact Or.inr (SimpleGraph.edist_eq_zero_iff.mp h0).symm
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  have hU1 : (U 1).card ≤ 2 * Δ := by
    have hsub : U 1 ⊆ (U 0).biUnion fun u ↦ Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x := by
      intro x hx
      have h1 : ell C v w x = ((0 + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hx).2
      obtain ⟨u, hux, hu0⟩ := exists_adj_ell_eq_of_ell_eq_add_one h1
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩
    calc (U 1).card
        ≤ ((U 0).biUnion fun u ↦ Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U 0, (Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U 0, Δ := Finset.sum_le_sum fun u _ ↦ degree_config_toSimpleGraph_le C u
      _ = (U 0).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * Δ := Nat.mul_le_mul_right Δ hU0
  have hUstep : ∀ k : ℕ, 1 ≤ k → (U (k + 1)).card ≤ (Δ - 1) * (U k).card := by
    intro k hk
    have hsub : U (k + 1) ⊆ (U k).biUnion fun u ↦
        (Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x ∧
          ell C v w x = ((k + 1 : ℕ) : ℕ∞)) := by
      intro x hx
      have hkx : ell C v w x = ((k + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hx).2
      obtain ⟨u, hux, hu_ell⟩ := exists_adj_ell_eq_of_ell_eq_add_one hkx
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ell⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hkx⟩⟩
    have hdeg_out : ∀ u ∈ U k,
        (Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x ∧
          ell C v w x = ((k + 1 : ℕ) : ℕ∞)).card ≤ Δ - 1 := by
      intro u hu
      have huk : ell C v w u = (((k - 1) + 1 : ℕ) : ℕ∞) := by
        rw [Nat.sub_add_cancel hk]; exact (Finset.mem_filter.mp hu).2
      obtain ⟨z, hzu, hz_ell⟩ := exists_adj_ell_eq_of_ell_eq_add_one huk
      have hsub' : (Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x ∧
            ell C v w x = ((k + 1 : ℕ) : ℕ∞)) ⊆
          (Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x).erase z := by
        intro x hx
        obtain ⟨hux, hxl⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩
        rintro rfl
        rw [hz_ell] at hxl
        have : k - 1 = k + 1 := ENat.natCast_inj.mp hxl
        omega
      have hz_mem : z ∈ Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu.symm⟩
      calc _ ≤ ((Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x).erase z).card :=
            Finset.card_le_card hsub'
        _ = (Finset.univ.filter fun x ↦ C.toSimpleGraph.Adj u x).card - 1 :=
            Finset.card_erase_of_mem hz_mem
        _ ≤ Δ - 1 := Nat.sub_le_sub_right (degree_config_toSimpleGraph_le C u) 1
    calc (U (k + 1)).card
        ≤ ((U k).biUnion fun u ↦ Finset.univ.filter fun x ↦
            C.toSimpleGraph.Adj u x ∧ ell C v w x = ((k + 1 : ℕ) : ℕ∞)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U k, (Finset.univ.filter fun x ↦
            C.toSimpleGraph.Adj u x ∧ ell C v w x = ((k + 1 : ℕ) : ℕ∞)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U k, (Δ - 1) := Finset.sum_le_sum hdeg_out
      _ = (Δ - 1) * (U k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hUk : ∀ k : ℕ, 1 ≤ k → (U k).card ≤ 2 * Δ * (Δ - 1) ^ (k - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simpa using hU1
      · calc (U (k + 1)).card
            ≤ (Δ - 1) * (U k).card := hUstep k hpos
          _ ≤ (Δ - 1) * (2 * Δ * (Δ - 1) ^ (k - 1)) := Nat.mul_le_mul_left _ (ih hpos)
          _ = 2 * Δ * (Δ - 1) ^ k := by
              have hpow : (Δ - 1) * (Δ - 1) ^ (k - 1) = (Δ - 1) ^ k := by
                rw [← pow_succ', Nat.sub_add_cancel hpos]
              rw [← hpow]; ring
  have hU_le_sub : U_le C v w L ⊆ (Finset.range (L + 1)).biUnion U := by
    intro x hx
    have hle : ell C v w x ≤ (L : ℕ∞) := (Finset.mem_filter.mp hx).2
    have hne : ell C v w x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top L) hle
    rcases ENat.ne_top_iff_exists.mp hne with ⟨k, hk⟩
    have hkL : k ≤ L := by rw [← hk] at hle; exact_mod_cast hle
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  have hsum : (U_le C v w L).card ≤ 2 + ∑ j ∈ Finset.range L, 2 * Δ * (Δ - 1) ^ j := by
    calc (U_le C v w L).card
        ≤ ((Finset.range (L + 1)).biUnion U).card := Finset.card_le_card hU_le_sub
      _ ≤ ∑ k ∈ Finset.range (L + 1), (U k).card := Finset.card_biUnion_le
      _ = (U 0).card + ∑ j ∈ Finset.range L, (U (j + 1)).card :=
          (Finset.sum_range_succ' (fun k ↦ (U k).card) L).trans (Nat.add_comm _ _)
      _ ≤ 2 + ∑ j ∈ Finset.range L, 2 * Δ * (Δ - 1) ^ j :=
          Nat.add_le_add hU0 (Finset.sum_le_sum fun j _ ↦ hUk (j + 1) (Nat.succ_pos j))
  have hgeom : ∀ M : ℕ, (Δ - 2) * ∑ j ∈ Finset.range M, (Δ - 1) ^ j + 1 = (Δ - 1) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, add_right_comm, ih, pow_succ]
      have h1 : Δ - 1 = (Δ - 2) + 1 := by omega
      calc (Δ - 1) ^ M + (Δ - 2) * (Δ - 1) ^ M
          = (Δ - 1) ^ M * ((Δ - 2) + 1) := by ring
        _ = (Δ - 1) ^ M * (Δ - 1) := by rw [← h1]
  calc (Δ - 2) * (U_le C v w L).card
      ≤ (Δ - 2) * (2 + ∑ j ∈ Finset.range L, 2 * Δ * (Δ - 1) ^ j) :=
        Nat.mul_le_mul_left _ hsum
    _ = 2 * (Δ - 2) + 2 * Δ * ((Δ - 2) * ∑ j ∈ Finset.range L, (Δ - 1) ^ j) := by
        rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * Δ + 2 * Δ * ((Δ - 2) * ∑ j ∈ Finset.range L, (Δ - 1) ^ j) := by omega
    _ = 2 * Δ * ((Δ - 2) * ∑ j ∈ Finset.range L, (Δ - 1) ^ j + 1) := by ring
    _ = 2 * Δ * (Δ - 1) ^ L := by rw [hgeom L]

end DistanceAndShells

/-! ### Deterministic BFS edge-exposure state machine (`main.tex:362-382`) -/

section BFSStateMachine

/-- State of the deterministic phase-by-phase BFS exploration from `{v, w}`. -/
structure ExploreState (n Δ : ℕ) where
  /-- Half-edges already paired by the exposed edges so far. -/
  used : Finset (Fin n × Fin Δ)
  /-- Vertices discovered so far (always contains `{v, w}`). -/
  seen : Finset (Fin n)
  /-- BFS level assigned to each discovered vertex upon first discovery. -/
  lvl : Fin n → ℕ
  /-- Unique predecessor assigned upon first discovery (`none` for `{v, w}` and unseen vertices). -/
  pred : Fin n → Option (Fin n)
  /-- Half-edges belonging to dispensable edges exposed so far. -/
  dispEdges : Finset (Fin n × Fin Δ)
  /-- Count of dispensable edges exposed so far. -/
  dispCount : ℕ

/-- Initial BFS exploration state from `{v, w}`. -/
def ExploreState.init {n Δ : ℕ} (v w : Fin n) : ExploreState n Δ where
  used := ∅
  seen := {v, w}
  lvl := fun _ ↦ 0
  pred := fun _ ↦ none
  dispEdges := ∅
  dispCount := 0

theorem ExploreState.used_init {n Δ : ℕ} (v w : Fin n) :
    (ExploreState.init (Δ := Δ) v w).used = ∅ := by rfl

theorem ExploreState.seen_init {n Δ : ℕ} (v w : Fin n) :
    (ExploreState.init (Δ := Δ) v w).seen = {v, w} := by rfl

theorem ExploreState.dispCount_init {n Δ : ℕ} (v w : Fin n) :
    (ExploreState.init (Δ := Δ) v w).dispCount = 0 := by rfl

/-- Unexposed half-edges incident to currently seen vertices. -/
def ExploreState.avail {n Δ : ℕ} (st : ExploreState n Δ) : Finset (Fin n × Fin Δ) :=
  Finset.univ.filter fun p ↦ p.1 ∈ st.seen ∧ p ∉ st.used

theorem ExploreState.mem_avail {n Δ : ℕ} {st : ExploreState n Δ} {p : Fin n × Fin Δ} :
    p ∈ st.avail ↔ p.1 ∈ st.seen ∧ p ∉ st.used := by
  simp [ExploreState.avail]

/-- Injective priority key on `Fin n × Fin Δ` ordering by `(st.lvl p.1, p.1.1, p.2.1)`. -/
def ExploreState.key {n Δ : ℕ} (st : ExploreState n Δ) (p : Fin n × Fin Δ) : ℕ :=
  (st.lvl p.1 * n + p.1.1) * Δ + p.2.1

theorem ExploreState.lvl_le_of_key_le {n Δ : ℕ} (st : ExploreState n Δ) {p q : Fin n × Fin Δ}
    (h : st.key p ≤ st.key q) : st.lvl p.1 ≤ st.lvl q.1 := by
  unfold ExploreState.key at h
  have hp1 : p.1.1 < n := p.1.2
  have hq1 : q.1.1 < n := q.1.2
  have hp2 : p.2.1 < Δ := p.2.2
  have hq2 : q.2.1 < Δ := q.2.2
  by_contra hgt
  push Not at hgt
  have h1 : st.lvl q.1 + 1 ≤ st.lvl p.1 := hgt
  have h2 : st.lvl q.1 * n + q.1.1 + 1 ≤ st.lvl p.1 * n + p.1.1 := by
    have : (st.lvl q.1 + 1) * n ≤ st.lvl p.1 * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, one_mul] at this
    omega
  have h3 : ((st.lvl q.1 * n + q.1.1) + 1) * Δ ≤ (st.lvl p.1 * n + p.1.1) * Δ :=
    Nat.mul_le_mul_right Δ h2
  rw [Nat.add_mul, one_mul] at h3
  omega

/-- Deterministic next half-edge to expose: minimizes `(st.lvl p.1, p.1.1, p.2.1)` over `st.avail`.
Depends ONLY on `st`, never on unexposed pairings of `C`. -/
noncomputable def ExploreState.nextHalfEdge {n Δ : ℕ} (st : ExploreState n Δ)
    (h : st.avail.Nonempty) : Fin n × Fin Δ :=
  (Finset.exists_min_image st.avail st.key h).choose

theorem ExploreState.nextHalfEdge_mem {n Δ : ℕ} (st : ExploreState n Δ)
    (h : st.avail.Nonempty) : st.nextHalfEdge h ∈ st.avail :=
  (Finset.exists_min_image st.avail st.key h).choose_spec.1

theorem ExploreState.nextHalfEdge_lvl_min {n Δ : ℕ} (st : ExploreState n Δ)
    (h : st.avail.Nonempty) {q : Fin n × Fin Δ} (hq : q ∈ st.avail) :
    st.lvl (st.nextHalfEdge h).1 ≤ st.lvl q.1 :=
  st.lvl_le_of_key_le ((Finset.exists_min_image st.avail st.key h).choose_spec.2 q hq)

/-- Advance `st` by exposing the matched half-edge pair `(p, q)`. -/
def ExploreState.stepWith {n Δ : ℕ} (st : ExploreState n Δ) (p q : Fin n × Fin Δ) :
    ExploreState n Δ :=
  if q.1 ∈ st.seen then
    { used := insert q (insert p st.used)
      seen := st.seen
      lvl := st.lvl
      pred := st.pred
      dispEdges := insert q (insert p st.dispEdges)
      dispCount := st.dispCount + 1 }
  else
    { used := insert q (insert p st.used)
      seen := insert q.1 st.seen
      lvl := Function.update st.lvl q.1 (st.lvl p.1 + 1)
      pred := Function.update st.pred q.1 (some p.1)
      dispEdges := st.dispEdges
      dispCount := st.dispCount }

theorem ExploreState.used_stepWith {n Δ : ℕ} (st : ExploreState n Δ) (p q : Fin n × Fin Δ) :
    (st.stepWith p q).used = insert q (insert p st.used) := by
  unfold ExploreState.stepWith; split_ifs <;> rfl

theorem ExploreState.seen_stepWith_of_mem {n Δ : ℕ} (st : ExploreState n Δ) {p q : Fin n × Fin Δ}
    (hq : q.1 ∈ st.seen) : (st.stepWith p q).seen = st.seen := by
  unfold ExploreState.stepWith; simp only [hq, ↓reduceIte]

theorem ExploreState.seen_stepWith_of_notMem {n Δ : ℕ} (st : ExploreState n Δ)
    {p q : Fin n × Fin Δ} (hq : q.1 ∉ st.seen) :
    (st.stepWith p q).seen = insert q.1 st.seen := by
  unfold ExploreState.stepWith; simp only [hq, ↓reduceIte]

theorem ExploreState.dispCount_stepWith_of_mem {n Δ : ℕ} (st : ExploreState n Δ)
    {p q : Fin n × Fin Δ} (hq : q.1 ∈ st.seen) :
    (st.stepWith p q).dispCount = st.dispCount + 1 := by
  unfold ExploreState.stepWith; simp only [hq, ↓reduceIte]

theorem ExploreState.dispCount_stepWith_of_notMem {n Δ : ℕ} (st : ExploreState n Δ)
    {p q : Fin n × Fin Δ} (hq : q.1 ∉ st.seen) :
    (st.stepWith p q).dispCount = st.dispCount := by
  unfold ExploreState.stepWith; simp only [hq, ↓reduceIte]

/-- One step of the BFS exploration on configuration `C`. -/
noncomputable def exploreStep {n Δ : ℕ} (C : Config n Δ) (st : ExploreState n Δ) :
    ExploreState n Δ :=
  if h : st.avail.Nonempty then
    let p := st.nextHalfEdge h
    st.stepWith p (C.val p)
  else st

theorem exploreStep_of_nonempty {n Δ : ℕ} (C : Config n Δ) {st : ExploreState n Δ}
    (h : st.avail.Nonempty) :
    exploreStep C st = st.stepWith (st.nextHalfEdge h) (C.val (st.nextHalfEdge h)) := by
  unfold exploreStep; simp only [h, ↓reduceDIte]

theorem exploreStep_of_not_nonempty {n Δ : ℕ} (C : Config n Δ) {st : ExploreState n Δ}
    (h : ¬ st.avail.Nonempty) : exploreStep C st = st := by
  unfold exploreStep; simp only [h, ↓reduceDIte]

/-- State after `t` steps of BFS exploration of `C` starting from `{v, w}`. -/
noncomputable def exploreState {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (t : ℕ) :
    ExploreState n Δ :=
  (exploreStep C)^[t] (ExploreState.init v w)

theorem exploreState_eq_iterate {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (t : ℕ) :
    exploreState C v w t = (exploreStep C)^[t] (ExploreState.init v w) := by rfl

/-- Completed BFS exploration of the components of `v` and `w` in `C`. -/
noncomputable def exploreFinal {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) : ExploreState n Δ :=
  exploreState C v w (Δ * n)

/-- Structural invariants preserved at every step of the BFS exploration. -/
private structure ExploreInv {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (st : ExploreState n Δ) :
    Prop where
  vw_seen : v ∈ st.seen ∧ w ∈ st.seen
  vw_lvl : st.lvl v = 0 ∧ st.lvl w = 0
  vw_pred : st.pred v = none ∧ st.pred w = none
  used_symm : ∀ x ∈ st.used, C.val x ∈ st.used
  used_seen : ∀ x ∈ st.used, x.1 ∈ st.seen
  disp_sub : st.dispEdges ⊆ st.used
  disp_symm : ∀ x ∈ st.dispEdges, C.val x ∈ st.dispEdges
  disp_card : st.dispEdges.card = 2 * st.dispCount
  pred_some : ∀ a b : Fin n, st.pred b = some a →
    a ∈ st.seen ∧ b ∈ st.seen ∧ st.lvl b = st.lvl a + 1 ∧ C.toSimpleGraph.Adj a b
  pred_none_of_not_seen : ∀ x : Fin n, x ∉ st.seen → st.pred x = none
  seen_lvl_eq_ell : ∀ x ∈ st.seen, (st.lvl x : ℕ∞) = ell C v w x
  indisp_pred : ∀ p ∈ st.used, p ∉ st.dispEdges →
    st.pred (C.val p).1 = some p.1 ∨ st.pred p.1 = some (C.val p).1
  indisp_inj : ∀ p₁ ∈ st.used, ∀ p₂ ∈ st.used, p₁ ∉ st.dispEdges → p₂ ∉ st.dispEdges →
    p₁.1 = p₂.1 → (C.val p₁).1 = (C.val p₂).1 → p₁ = p₂

private theorem exploreInv_init {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) :
    ExploreInv C v w (ExploreState.init v w) where
  vw_seen := by simp [ExploreState.init]
  vw_lvl := by simp [ExploreState.init]
  vw_pred := by simp [ExploreState.init]
  used_symm := by simp [ExploreState.init]
  used_seen := by simp [ExploreState.init]
  disp_sub := by simp [ExploreState.init]
  disp_symm := by simp [ExploreState.init]
  disp_card := by simp [ExploreState.init]
  pred_some := by simp [ExploreState.init]
  pred_none_of_not_seen := by simp [ExploreState.init]
  seen_lvl_eq_ell := by
    intro x hx
    simp only [ExploreState.init, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · simp [ell_left]
    · simp [ell_right]
  indisp_pred := by simp [ExploreState.init]
  indisp_inj := by simp [ExploreState.init]

/-- Key BFS optimality step: if every seen vertex with `lvl < L` already has all its half-edges in
`st.used`, then every vertex with `ell ≤ L` is in `st.seen`. -/
private theorem mem_seen_of_ell_le {n Δ : ℕ} {C : Config n Δ} {v w : Fin n}
    {st : ExploreState n Δ} (hinv : ExploreInv C v w st) {L : ℕ}
    (hmin : ∀ u ∈ st.seen, st.lvl u < L → ∀ i : Fin Δ, (u, i) ∈ st.used) :
    ∀ k : ℕ, k ≤ L → ∀ x : Fin n, ell C v w x = (k : ℕ∞) → x ∈ st.seen := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    unfold ell at hx
    rcases min_choice (C.toSimpleGraph.edist v x) (C.toSimpleGraph.edist w x) with h | h
    · rw [h] at hx
      have hxv : x = v := (SimpleGraph.edist_eq_zero_iff.mp hx).symm
      exact hxv ▸ hinv.vw_seen.1
    · rw [h] at hx
      have hxw : x = w := (SimpleGraph.edist_eq_zero_iff.mp hx).symm
      exact hxw ▸ hinv.vw_seen.2
  | succ k ih =>
    intro hkL x hx
    obtain ⟨u, hux, hu_ell⟩ := exists_adj_ell_eq_of_ell_eq_add_one hx
    have hu_seen : u ∈ st.seen := ih (by omega) u hu_ell
    have hu_lvl : st.lvl u = k := by
      have h1 := hinv.seen_lvl_eq_ell u hu_seen
      rw [hu_ell] at h1
      exact ENat.natCast_inj.mp h1
    obtain ⟨_, i, hi⟩ := (Config.toSimpleGraph_adj_iff C).mp hux
    have hui_used : (u, i) ∈ st.used := hmin u hu_seen (by omega) i
    have hcx_used : C.val (u, i) ∈ st.used := hinv.used_symm (u, i) hui_used
    have hx_seen := hinv.used_seen (C.val (u, i)) hcx_used
    rwa [hi] at hx_seen

private theorem exploreInv_step {n Δ : ℕ} (C : Config n Δ) (v w : Fin n)
    {st : ExploreState n Δ} (hinv : ExploreInv C v w st) :
    ExploreInv C v w (exploreStep C st) := by
  by_cases hav : st.avail.Nonempty
  · rw [exploreStep_of_nonempty C hav]
    set p := st.nextHalfEdge hav with hp_def
    have hp_av : p ∈ st.avail := st.nextHalfEdge_mem hav
    obtain ⟨hp_seen, hp_nused⟩ := (Finset.mem_filter.mp hp_av).2
    set q := C.val p with hq_def
    have hq_nused : q ∉ st.used := fun hq ↦ hp_nused (by
      have := hinv.used_symm q hq; rwa [hq_def, C.apply_apply] at this)
    have hpq : p ≠ q := (C.apply_ne p).symm
    have hmin : ∀ u ∈ st.seen, st.lvl u < st.lvl p.1 → ∀ i : Fin Δ, (u, i) ∈ st.used := by
      intro u hu hlt i
      by_contra hni
      have hmem : (u, i) ∈ st.avail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hni⟩
      have hle : st.lvl p.1 ≤ st.lvl u := st.nextHalfEdge_lvl_min hav hmem
      omega
    unfold ExploreState.stepWith
    by_cases hq_seen : q.1 ∈ st.seen
    · simp only [hq_seen, ↓reduceIte]
      refine ⟨hinv.vw_seen, hinv.vw_lvl, hinv.vw_pred, ?_, ?_, ?_, ?_, ?_, hinv.pred_some,
        hinv.pred_none_of_not_seen, hinv.seen_lvl_eq_ell, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact Or.inr (Or.inl (C.apply_apply p))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hinv.used_symm x hx))
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact hq_seen
        · exact hp_seen
        · exact hinv.used_seen x hx
      · intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hinv.disp_sub hx))
      · intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact Or.inr (Or.inl (C.apply_apply p))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hinv.disp_symm x hx))
      · dsimp only
        have hp_nd : p ∉ st.dispEdges := fun h ↦ hp_nused (hinv.disp_sub h)
        have hq_nd : q ∉ st.dispEdges := fun h ↦ hq_nused (hinv.disp_sub h)
        have hq_ni : q ∉ insert p st.dispEdges := by
          rw [Finset.mem_insert]; push Not; exact ⟨hpq.symm, hq_nd⟩
        rw [Finset.card_insert_of_notMem hq_ni, Finset.card_insert_of_notMem hp_nd, hinv.disp_card]
        omega
      · intro x hx hnd
        simp only [Finset.mem_insert, not_or] at hx hnd
        rcases hx with rfl | rfl | hx
        · exact absurd rfl hnd.1
        · exact absurd rfl hnd.2.1
        · exact hinv.indisp_pred x hx hnd.2.2
      · intro p₁ hp₁ p₂ hp₂ hnd₁ hnd₂ h1 h2
        simp only [Finset.mem_insert, not_or] at hp₁ hp₂ hnd₁ hnd₂
        rcases hp₁ with rfl | rfl | hp₁
        · exact absurd rfl hnd₁.1
        · exact absurd rfl hnd₁.2.1
        · rcases hp₂ with rfl | rfl | hp₂
          · exact absurd rfl hnd₂.1
          · exact absurd rfl hnd₂.2.1
          · exact hinv.indisp_inj p₁ hp₁ p₂ hp₂ hnd₁.2.2 hnd₂.2.2 h1 h2
    · simp only [hq_seen, ↓reduceIte]
      have hq_ne_v : q.1 ≠ v := fun h ↦ hq_seen (h ▸ hinv.vw_seen.1)
      have hq_ne_w : q.1 ≠ w := fun h ↦ hq_seen (h ▸ hinv.vw_seen.2)
      have hq_ne_p : q.1 ≠ p.1 := fun h ↦ hq_seen (h ▸ hp_seen)
      have hadj_pq : C.toSimpleGraph.Adj p.1 q.1 :=
        (Config.toSimpleGraph_adj_iff C).mpr ⟨hq_ne_p.symm, p.2, rfl⟩
      refine ⟨⟨Finset.mem_insert_of_mem hinv.vw_seen.1, Finset.mem_insert_of_mem hinv.vw_seen.2⟩,
        ⟨by dsimp only; rw [Function.update_of_ne hq_ne_v.symm, hinv.vw_lvl.1],
         by dsimp only; rw [Function.update_of_ne hq_ne_w.symm, hinv.vw_lvl.2]⟩,
        ⟨by dsimp only; rw [Function.update_of_ne hq_ne_v.symm, hinv.vw_pred.1],
         by dsimp only; rw [Function.update_of_ne hq_ne_w.symm, hinv.vw_pred.2]⟩,
        ?_, ?_, ?_, hinv.disp_symm, hinv.disp_card, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact Or.inr (Or.inl (C.apply_apply p))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hinv.used_symm x hx))
      · intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact Or.inl rfl
        · exact Or.inr hp_seen
        · exact Or.inr (hinv.used_seen x hx)
      · intro x hx
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hinv.disp_sub hx))
      · intro a b hab
        dsimp only at hab ⊢
        by_cases hbq : b = q.1
        · subst hbq
          rw [Function.update_self] at hab
          have hap : p.1 = a := Option.some.inj hab
          rw [← hap]
          refine ⟨Finset.mem_insert_of_mem hp_seen, Finset.mem_insert_self _ _, ?_, hadj_pq⟩
          rw [Function.update_self, Function.update_of_ne hq_ne_p.symm]
        · rw [Function.update_of_ne hbq] at hab
          obtain ⟨ha_s, hb_s, hlv, hadj⟩ := hinv.pred_some a b hab
          have haq : a ≠ q.1 := fun h ↦ hq_seen (h ▸ ha_s)
          refine ⟨Finset.mem_insert_of_mem ha_s, Finset.mem_insert_of_mem hb_s, ?_, hadj⟩
          rw [Function.update_of_ne hbq, Function.update_of_ne haq, hlv]
      · intro x hx
        dsimp only at hx ⊢
        simp only [Finset.mem_insert, not_or] at hx
        rw [Function.update_of_ne hx.1]
        exact hinv.pred_none_of_not_seen x hx.2
      · intro x hx
        dsimp only at hx ⊢
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · rw [Function.update_self]
          have hle : ell C v w q.1 ≤ ((st.lvl p.1 + 1 : ℕ) : ℕ∞) := by
            calc ell C v w q.1 ≤ ell C v w p.1 + 1 := ell_adj_le_add_one hadj_pq
              _ = (st.lvl p.1 : ℕ∞) + 1 := by rw [← hinv.seen_lvl_eq_ell p.1 hp_seen]
              _ = ((st.lvl p.1 + 1 : ℕ) : ℕ∞) := by push_cast; rfl
          have hge : ((st.lvl p.1 + 1 : ℕ) : ℕ∞) ≤ ell C v w q.1 := by
            have hne : ell C v w q.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
            rcases ENat.ne_top_iff_exists.mp hne with ⟨k, hk⟩
            rw [← hk]
            by_contra hlt
            have hk_le : k ≤ st.lvl p.1 := by
              have : ¬ st.lvl p.1 + 1 ≤ k := by exact_mod_cast hlt
              omega
            exact hq_seen (mem_seen_of_ell_le hinv hmin k hk_le q.1 hk.symm)
          exact le_antisymm hge hle
        · have hxq : x ≠ q.1 := fun h ↦ hq_seen (h ▸ hx)
          rw [Function.update_of_ne hxq]
          exact hinv.seen_lvl_eq_ell x hx
      · intro x hx hnd
        dsimp only at hx hnd ⊢
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · right
          rw [hq_def, C.apply_apply, Function.update_self]
        · left
          rw [← hq_def, Function.update_self]
        · have hx1 : x.1 ≠ q.1 := fun h ↦ hq_seen (h ▸ hinv.used_seen x hx)
          have hcx1 : (C.val x).1 ≠ q.1 := fun h ↦
            hq_seen (h ▸ hinv.used_seen (C.val x) (hinv.used_symm x hx))
          rw [Function.update_of_ne hcx1, Function.update_of_ne hx1]
          exact hinv.indisp_pred x hx hnd
      · intro p₁ hp₁ p₂ hp₂ hnd₁ hnd₂ h1 h2
        dsimp only at hp₁ hp₂ hnd₁ hnd₂
        simp only [Finset.mem_insert] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | hp₁
        · rcases hp₂ with rfl | rfl | hp₂
          · rfl
          · exact absurd h1 hq_ne_p
          · exact absurd (h1 ▸ hinv.used_seen p₂ hp₂) hq_seen
        · rcases hp₂ with rfl | rfl | hp₂
          · exact absurd h1.symm hq_ne_p
          · rfl
          · exact absurd (h2 ▸ hinv.used_seen (C.val p₂) (hinv.used_symm p₂ hp₂)) hq_seen
        · rcases hp₂ with rfl | rfl | hp₂
          · exact absurd (h1.symm ▸ hinv.used_seen p₁ hp₁) hq_seen
          · exact absurd (h2.symm ▸ hinv.used_seen (C.val p₁) (hinv.used_symm p₁ hp₁)) hq_seen
          · exact hinv.indisp_inj p₁ hp₁ p₂ hp₂ hnd₁ hnd₂ h1 h2
  · rw [exploreStep_of_not_nonempty C hav]
    exact hinv

private theorem exploreInv_state {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (t : ℕ) :
    ExploreInv C v w (exploreState C v w t) := by
  induction t with
  | zero => exact exploreInv_init C v w
  | succ t ih =>
    rw [exploreState, Function.iterate_succ_apply']
    exact exploreInv_step C v w ih

/-- Monotonicity of `used`, `seen`, `dispEdges`, and freezing of `dispEdges` on already-used
half-edges across steps. -/
private theorem exploreStep_mono {n Δ : ℕ} (C : Config n Δ) {v w : Fin n} {st : ExploreState n Δ}
    (hinv : ExploreInv C v w st) :
    st.used ⊆ (exploreStep C st).used ∧
    st.seen ⊆ (exploreStep C st).seen ∧
    st.dispEdges ⊆ (exploreStep C st).dispEdges ∧
    (∀ p ∈ st.used, p ∈ (exploreStep C st).dispEdges ↔ p ∈ st.dispEdges) ∧
    (st.avail.Nonempty → st.used.card + 2 = (exploreStep C st).used.card) := by
  by_cases hav : st.avail.Nonempty
  · rw [exploreStep_of_nonempty C hav]
    set p := st.nextHalfEdge hav
    have hp_av : p ∈ st.avail := st.nextHalfEdge_mem hav
    have hp_nu : p ∉ st.used := (Finset.mem_filter.mp hp_av).2.2
    have hq_nu : C.val p ∉ st.used := fun hq ↦ hp_nu (by
      have := hinv.used_symm _ hq; rwa [C.apply_apply] at this)
    have hpq : C.val p ≠ p := C.apply_ne p
    have hq_ni : C.val p ∉ insert p st.used := by
      rw [Finset.mem_insert]; push Not; exact ⟨hpq, hq_nu⟩
    unfold ExploreState.stepWith
    split_ifs with hq_seen
    · refine ⟨fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), subset_rfl,
        fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), ?_, fun _ ↦ ?_⟩
      · intro x hx
        simp only [Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (h1 ▸ hx) hq_nu)
          (fun h2 ↦ h2.elim (fun h3 ↦ absurd (h3 ▸ hx) hp_nu) id),
          fun h ↦ Or.inr (Or.inr h)⟩
      · rw [Finset.card_insert_of_notMem hq_ni, Finset.card_insert_of_notMem hp_nu]
    · refine ⟨fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
        fun x hx ↦ Finset.mem_insert_of_mem hx, subset_rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ ?_⟩
      rw [Finset.card_insert_of_notMem hq_ni, Finset.card_insert_of_notMem hp_nu]
  · rw [exploreStep_of_not_nonempty C hav]
    exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ Iff.rfl, fun h ↦ absurd h hav⟩

private theorem exploreState_mono {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) :
    (exploreState C v w t₁).used ⊆ (exploreState C v w t₂).used ∧
    (exploreState C v w t₁).seen ⊆ (exploreState C v w t₂).seen ∧
    (exploreState C v w t₁).dispEdges ⊆ (exploreState C v w t₂).dispEdges ∧
    (∀ p ∈ (exploreState C v w t₁).used,
      p ∈ (exploreState C v w t₂).dispEdges ↔ p ∈ (exploreState C v w t₁).dispEdges) := by
  induction hle with
  | refl => exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ Iff.rfl⟩
  | @step m hlm ih =>
    have hm := exploreStep_mono C (exploreInv_state C v w m)
    have hstep : exploreState C v w (m + 1) = exploreStep C (exploreState C v w m) :=
      Function.iterate_succ_apply' _ _ _
    rw [Nat.succ_eq_add_one, hstep]
    refine ⟨ih.1.trans hm.1, ih.2.1.trans hm.2.1, ih.2.2.1.trans hm.2.2.1, fun p hp ↦ ?_⟩
    exact (hm.2.2.2.1 p (ih.1 hp)).trans (ih.2.2.2 p hp)

/-- At `t = Δ * n`, the BFS exploration has completely exhausted the components of `v` and `w`. -/
theorem exploreFinal_avail_eq_empty {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) :
    (exploreFinal C v w).avail = ∅ := by
  by_contra hne
  have hav_end : (exploreState C v w (Δ * n)).avail.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hav_all : ∀ s ≤ Δ * n, (exploreState C v w s).avail.Nonempty := by
    intro s hs
    by_contra hns
    have hemp : (exploreState C v w s).avail = ∅ := Finset.not_nonempty_iff_eq_empty.mp hns
    have hfix : ∀ r : ℕ, exploreState C v w (s + r) = exploreState C v w s := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [← Nat.add_assoc, exploreState, Function.iterate_succ_apply', ← exploreState, ih]
        rw [exploreStep_of_not_nonempty C (Finset.not_nonempty_iff_eq_empty.mpr hemp)]
    have heq := hfix (Δ * n - s)
    rw [Nat.add_sub_cancel' hs] at heq
    rw [heq, hemp] at hav_end
    exact Finset.not_nonempty_empty hav_end
  have hcard : ∀ s ≤ Δ * n, (exploreState C v w s).used.card = 2 * s := by
    intro s hs
    induction s with
    | zero => simp [exploreState, ExploreState.init]
    | succ s ih =>
      have hm := exploreStep_mono C (exploreInv_state C v w s)
      have h1 := hm.2.2.2.2 (hav_all s (by omega))
      rw [exploreState, Function.iterate_succ_apply', ← exploreState]
      have h2 := ih (by omega)
      omega
  have hle : (exploreState C v w (Δ * n)).used.card ≤ Δ * n := by
    calc (exploreState C v w (Δ * n)).used.card
        ≤ Fintype.card (Fin n × Fin Δ) := Finset.card_le_univ _
      _ = Δ * n := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have h2 := hcard (Δ * n) le_rfl
  obtain ⟨p, _⟩ := hav_end
  have hpos : 0 < Δ * n := Nat.mul_pos (Nat.pos_of_ne_zero (Fin.pos p.2).ne')
    (Nat.pos_of_ne_zero (Fin.pos p.1).ne')
  omega

/-- Every half-edge incident to a vertex in `(exploreFinal C v w).seen` is in `used`. -/
theorem exploreFinal_mem_used {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {u : Fin n}
    (hu : u ∈ (exploreFinal C v w).seen) (i : Fin Δ) :
    (u, i) ∈ (exploreFinal C v w).used := by
  by_contra hnu
  have hmem : (u, i) ∈ (exploreFinal C v w).avail :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hnu⟩
  rw [exploreFinal_avail_eq_empty] at hmem
  exact Finset.notMem_empty _ hmem

/-- `x ∈ (exploreFinal C v w).seen` iff `ell C v w x ≠ ⊤` (reachable from `v` or `w`). -/
theorem exploreFinal_mem_seen_iff {n Δ : ℕ} (C : Config n Δ) (v w x : Fin n) :
    x ∈ (exploreFinal C v w).seen ↔ ell C v w x ≠ ⊤ := by
  have hinv := exploreInv_state C v w (Δ * n)
  constructor
  · intro hx
    rw [← hinv.seen_lvl_eq_ell x hx]
    exact ENat.natCast_ne_top _
  · intro hne
    rcases ENat.ne_top_iff_exists.mp hne with ⟨k, hk⟩
    exact mem_seen_of_ell_le hinv (fun u hu _ i ↦ exploreFinal_mem_used C v w hu i) k le_rfl x
      hk.symm

/-- **Fact 2 (`\label{fact:dispensable}`, `main.tex:377-382`)**: neither `v` nor `w` has a
predecessor, every predecessor relation increases `\ell` by `1`, and every indispensable edge has
one endpoint as the unique predecessor of the other. -/
theorem exploreFinal_pred_left {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) :
    (exploreFinal C v w).pred v = none :=
  (exploreInv_state C v w (Δ * n)).vw_pred.1

theorem exploreFinal_pred_right {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) :
    (exploreFinal C v w).pred w = none :=
  (exploreInv_state C v w (Δ * n)).vw_pred.2

theorem exploreFinal_vw_seen {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) :
    v ∈ (exploreFinal C v w).seen ∧ w ∈ (exploreFinal C v w).seen :=
  (exploreInv_state C v w (Δ * n)).vw_seen

theorem exploreFinal_lvl_eq_ell {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {x : Fin n}
    (hx : x ∈ (exploreFinal C v w).seen) :
    ((exploreFinal C v w).lvl x : ℕ∞) = ell C v w x :=
  (exploreInv_state C v w (Δ * n)).seen_lvl_eq_ell x hx

theorem exploreFinal_ell_eq_add_one_of_pred {n Δ : ℕ} (C : Config n Δ) (v w : Fin n)
    {a b : Fin n} (hpred : (exploreFinal C v w).pred b = some a) :
    ell C v w b = ell C v w a + 1 := by
  have hinv := exploreInv_state C v w (Δ * n)
  obtain ⟨ha, hb, hlv, _⟩ := hinv.pred_some a b hpred
  rw [← hinv.seen_lvl_eq_ell b hb, ← hinv.seen_lvl_eq_ell a ha, hlv]
  push_cast; rfl

theorem exploreFinal_pred_some {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {a b : Fin n}
    (hpred : (exploreFinal C v w).pred b = some a) :
    a ∈ (exploreFinal C v w).seen ∧ b ∈ (exploreFinal C v w).seen ∧
      (exploreFinal C v w).lvl b = (exploreFinal C v w).lvl a + 1 ∧ C.toSimpleGraph.Adj a b :=
  (exploreInv_state C v w (Δ * n)).pred_some a b hpred

theorem exploreFinal_indisp_pred {n Δ : ℕ} (C : Config n Δ) (v w : Fin n)
    {p : Fin n × Fin Δ} (hp_u : p ∈ (exploreFinal C v w).used)
    (hp_nd : p ∉ (exploreFinal C v w).dispEdges) :
    (exploreFinal C v w).pred (C.val p).1 = some p.1 ∨
      (exploreFinal C v w).pred p.1 = some (C.val p).1 :=
  (exploreInv_state C v w (Δ * n)).indisp_pred p hp_u hp_nd

theorem exploreFinal_indisp_inj {n Δ : ℕ} (C : Config n Δ) (v w : Fin n)
    {p₁ p₂ : Fin n × Fin Δ}
    (hp₁ : p₁ ∈ (exploreFinal C v w).used) (hp₂ : p₂ ∈ (exploreFinal C v w).used)
    (hnd₁ : p₁ ∉ (exploreFinal C v w).dispEdges) (hnd₂ : p₂ ∉ (exploreFinal C v w).dispEdges)
    (h1 : p₁.1 = p₂.1) (h2 : (C.val p₁).1 = (C.val p₂).1) : p₁ = p₂ :=
  (exploreInv_state C v w (Δ * n)).indisp_inj p₁ hp₁ p₂ hp₂ hnd₁ hnd₂ h1 h2

theorem exploreFinal_disp_symm {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {p : Fin n × Fin Δ}
    (hp : p ∈ (exploreFinal C v w).dispEdges) : C.val p ∈ (exploreFinal C v w).dispEdges :=
  (exploreInv_state C v w (Δ * n)).disp_symm p hp

theorem exploreFinal_used_symm {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {p : Fin n × Fin Δ}
    (hp : p ∈ (exploreFinal C v w).used) : C.val p ∈ (exploreFinal C v w).used :=
  (exploreInv_state C v w (Δ * n)).used_symm p hp

theorem exploreFinal_used_seen {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) {p : Fin n × Fin Δ}
    (hp : p ∈ (exploreFinal C v w).used) : p.1 ∈ (exploreFinal C v w).seen :=
  (exploreInv_state C v w (Δ * n)).used_seen p hp

theorem exploreFinal_disp_sub {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) :
    (exploreFinal C v w).dispEdges ⊆ (exploreFinal C v w).used :=
  (exploreInv_state C v w (Δ * n)).disp_sub

/-- **Level-`L` prefix containment (`main.tex:528-529`)**: every half-edge incident to a vertex in
`U_{≤ L}` is already exposed within the first `t = Δ * |U_{≤ L}|` steps (hence within any `f ≥ t`
steps). -/
theorem U_le_halfEdges_subset_used {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L f : ℕ)
    (hf : Δ * (U_le C v w L).card ≤ f) :
    ∀ u ∈ U_le C v w L, ∀ i : Fin Δ, (u, i) ∈ (exploreState C v w f).used := by
  classical
  let P : Finset (Fin n × Fin Δ) := U_le C v w L ×ˢ Finset.univ
  have hP_card : P.card = Δ * (U_le C v w L).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  suffices hsub : P ⊆ (exploreState C v w f).used by
    intro u hu i; exact hsub (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩)
  by_contra hnsub
  have hnot_at : ∀ s ≤ f, ¬ P ⊆ (exploreState C v w s).used := fun s hs hsub_s ↦
    hnsub (hsub_s.trans (exploreState_mono C v w hs).1)
  have hstep_inc : ∀ s < f,
      (P ∩ (exploreState C v w s).used).card + 1 ≤
        (P ∩ (exploreState C v w (s + 1)).used).card := by
    intro s hs
    have hinv := exploreInv_state C v w s
    have hnot_s := hnot_at s (by omega)
    rw [Finset.not_subset] at hnot_s
    obtain ⟨q₀, hq₀P, hq₀nu⟩ := hnot_s
    let remV : Finset (Fin n) := (U_le C v w L).filter fun u ↦
      ∃ i : Fin Δ, (u, i) ∉ (exploreState C v w s).used
    have hrem_ne : remV.Nonempty := ⟨q₀.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp hq₀P).1, q₀.2, hq₀nu⟩⟩
    have hell_nat : ∀ u ∈ U_le C v w L, ∃ k ≤ L, ell C v w u = (k : ℕ∞) := by
      intro u hu
      have hle : ell C v w u ≤ (L : ℕ∞) := (Finset.mem_filter.mp hu).2
      have hne := ne_top_of_le_ne_top (ENat.natCast_ne_top L) hle
      rcases ENat.ne_top_iff_exists.mp hne with ⟨k, hk⟩
      have hkL : k ≤ L := by rw [← hk] at hle; exact_mod_cast hle
      exact ⟨k, hkL, hk.symm⟩
    obtain ⟨u₀, hu₀_rem, hu₀_min⟩ :=
      Finset.exists_min_image remV (fun u ↦ (ell C v w u).toNat) hrem_ne
    obtain ⟨hu₀U, i₀, hi₀_nu⟩ := Finset.mem_filter.mp hu₀_rem
    obtain ⟨k₀, hk₀L, hu₀_ell⟩ := hell_nat u₀ hu₀U
    have hu₀_seen : u₀ ∈ (exploreState C v w s).seen := by
      refine mem_seen_of_ell_le hinv ?_ k₀ le_rfl u₀ hu₀_ell
      intro u hu hlt i
      by_contra hni
      have hu_ell : ell C v w u = ((exploreState C v w s).lvl u : ℕ∞) :=
        (hinv.seen_lvl_eq_ell u hu).symm
      have hu_U : u ∈ U_le C v w L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hu_ell]; exact_mod_cast (by omega : (exploreState C v w s).lvl u ≤ L)⟩
      have hu_rem : u ∈ remV := Finset.mem_filter.mpr ⟨hu_U, i, hni⟩
      have hmin_le := hu₀_min u hu_rem
      rw [hu₀_ell, hu_ell, ENat.toNat_natCast, ENat.toNat_natCast] at hmin_le
      omega
    have hav : (exploreState C v w s).avail.Nonempty :=
      ⟨(u₀, i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_seen, hi₀_nu⟩⟩
    set p := (exploreState C v w s).nextHalfEdge hav
    have hp_av := (exploreState C v w s).nextHalfEdge_mem hav
    obtain ⟨hp_seen, hp_nu⟩ := (Finset.mem_filter.mp hp_av).2
    have hp_lvl_le : (exploreState C v w s).lvl p.1 ≤ k₀ := by
      have h1 : (exploreState C v w s).lvl p.1 ≤ (exploreState C v w s).lvl u₀ :=
        (exploreState C v w s).nextHalfEdge_lvl_min hav
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_seen, hi₀_nu⟩)
      have h2 := hinv.seen_lvl_eq_ell u₀ hu₀_seen
      rw [hu₀_ell] at h2
      have h3 : (exploreState C v w s).lvl u₀ = k₀ := ENat.natCast_inj.mp h2
      omega
    have hp_P : p ∈ P := by
      refine Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [← hinv.seen_lvl_eq_ell p.1 hp_seen]
      exact_mod_cast (by omega : (exploreState C v w s).lvl p.1 ≤ L)
    have hp_in_next : p ∈ (exploreState C v w (s + 1)).used := by
      rw [exploreState, Function.iterate_succ_apply', ← exploreState]
      rw [exploreStep_of_nonempty C hav, ExploreState.used_stepWith]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsub_ins : insert p (P ∩ (exploreState C v w s).used) ⊆
        P ∩ (exploreState C v w (s + 1)).used := by
      have hstep : exploreState C v w (s + 1) = exploreStep C (exploreState C v w s) :=
        Function.iterate_succ_apply' _ _ _
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_inter] at hx ⊢
      rcases hx with rfl | ⟨hxP, hxU⟩
      · exact ⟨hp_P, hp_in_next⟩
      · exact ⟨hxP, hstep.symm ▸ (exploreStep_mono C hinv).1 hxU⟩
    have hp_nmem : p ∉ P ∩ (exploreState C v w s).used := fun h ↦ hp_nu (Finset.mem_inter.mp h).2
    calc (P ∩ (exploreState C v w s).used).card + 1
        = (insert p (P ∩ (exploreState C v w s).used)).card :=
          (Finset.card_insert_of_notMem hp_nmem).symm
      _ ≤ (P ∩ (exploreState C v w (s + 1)).used).card := Finset.card_le_card hsub_ins
  have hge : ∀ s ≤ f, s ≤ (P ∩ (exploreState C v w s).used).card := by
    intro s hs
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      have h1 := ih (by omega)
      have h2 := hstep_inc s (by omega)
      omega
  have hfull : P.card ≤ (P ∩ (exploreState C v w f).used).card := by
    have := hge f le_rfl; omega
  have hEq : P ∩ (exploreState C v w f).used = P :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left hfull
  exact hnsub (hEq ▸ Finset.inter_subset_right)

/-- Every dispensable half-edge incident to `U_{≤ L}` in `exploreFinal` is already in
`(exploreState C v w f).dispEdges` whenever `Δ * |U_{≤ L}| ≤ f`. -/
theorem dispEdges_incident_U_le_subset {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L f : ℕ)
    (hf : Δ * (U_le C v w L).card ≤ f) :
    ((exploreFinal C v w).dispEdges.filter fun p ↦
        p.1 ∈ U_le C v w L ∨ (C.val p).1 ∈ U_le C v w L) ⊆
      (exploreState C v w f).dispEdges := by
  intro p hp
  obtain ⟨hp_d, hor⟩ := Finset.mem_filter.mp hp
  have hf_le : f ≤ Δ * n ∨ Δ * n ≤ f := le_total f (Δ * n)
  rcases hf_le with hle | hge
  · have hmono := exploreState_mono C v w hle
    rcases hor with hpU | hcpU
    · have hp_used : p ∈ (exploreState C v w f).used :=
        U_le_halfEdges_subset_used C v w L f hf p.1 hpU p.2
      exact (hmono.2.2.2 p hp_used).mp hp_d
    · have hcp_used : C.val p ∈ (exploreState C v w f).used :=
        U_le_halfEdges_subset_used C v w L f hf (C.val p).1 hcpU (C.val p).2
      have hcp_d : C.val p ∈ (exploreFinal C v w).dispEdges := exploreFinal_disp_symm C v w hp_d
      have hcp_df : C.val p ∈ (exploreState C v w f).dispEdges :=
        (hmono.2.2.2 _ hcp_used).mp hcp_d
      have hinv_f := exploreInv_state C v w f
      simpa [C.apply_apply] using hinv_f.disp_symm (C.val p) hcp_df
  · exact (exploreState_mono C v w hge).2.2.1 hp_d

/-- Number of dispensable half-edges incident to `U_{≤ L}` is at most
`2 * (exploreState C v w f).dispCount` whenever `Δ * |U_{≤ L}| ≤ f`. -/
theorem card_dispEdges_incident_U_le_le {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) (L f : ℕ)
    (hf : Δ * (U_le C v w L).card ≤ f) :
    ((exploreFinal C v w).dispEdges.filter fun p ↦
      p.1 ∈ U_le C v w L ∨ (C.val p).1 ∈ U_le C v w L).card ≤
      2 * (exploreState C v w f).dispCount := by
  calc _ ≤ (exploreState C v w f).dispEdges.card :=
        Finset.card_le_card (dispEdges_incident_U_le_subset C v w L f hf)
    _ = 2 * (exploreState C v w f).dispCount := (exploreInv_state C v w f).disp_card

end BFSStateMachine

/-! ### Interesting vertices and Lemma 4 -/

section InterestingVertices

/-- A vertex `z` has all incident edges indispensable in the BFS exploration from `{v, w}`
(`main.tex:388`). -/
def IsAllIndispensable {n Δ : ℕ} (C : Config n Δ) (v w z : Fin n) : Prop :=
  z ∈ (exploreFinal C v w).seen ∧ ∀ i : Fin Δ, (z, i) ∉ (exploreFinal C v w).dispEdges

theorem isAllIndispensable_iff {n Δ : ℕ} {C : Config n Δ} {v w z : Fin n} :
    IsAllIndispensable C v w z ↔
      z ∈ (exploreFinal C v w).seen ∧ ∀ i : Fin Δ, (z, i) ∉ (exploreFinal C v w).dispEdges := by
  rfl

/-- **Definition 1 (`\label{def:interesting}`, `main.tex:386-390`)**: vertex `x` is
`root`-interesting (for `root ∈ {v, w}`) if every vertex `z ≠ root` on any shortest `root`-to-`x`
path has all incident edges indispensable. -/
def IsInteresting {n Δ : ℕ} (C : Config n Δ) (v w root x : Fin n) : Prop :=
  ∀ z : Fin n, z ≠ root →
    C.toSimpleGraph.edist root z + C.toSimpleGraph.edist z x = C.toSimpleGraph.edist root x →
    IsAllIndispensable C v w z

theorem isInteresting_iff {n Δ : ℕ} {C : Config n Δ} {v w root x : Fin n} :
    IsInteresting C v w root x ↔
      ∀ z : Fin n, z ≠ root →
        C.toSimpleGraph.edist root z + C.toSimpleGraph.edist z x = C.toSimpleGraph.edist root x →
        IsAllIndispensable C v w z := by
  rfl

/-- `I_k(root)` (`main.tex:391`): the set of `root`-interesting vertices at distance `k` from
`root`. -/
noncomputable def interestingSet {n Δ : ℕ} (C : Config n Δ) (v w root : Fin n) (k : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦
    C.toSimpleGraph.edist root x = (k : ℕ∞) ∧ IsInteresting C v w root x

theorem mem_interestingSet {n Δ : ℕ} {C : Config n Δ} {v w root x : Fin n} {k : ℕ} :
    x ∈ interestingSet C v w root k ↔
      C.toSimpleGraph.edist root x = (k : ℕ∞) ∧ IsInteresting C v w root x := by
  classical
  simp [interestingSet]

/-- Every edge incident to an `IsAllIndispensable` vertex `z` is indispensable, so one endpoint
is the predecessor of the other. -/
theorem pred_or_pred_of_isAllIndispensable_adj {n Δ : ℕ} {C : Config n Δ} {v w z y : Fin n}
    (hz : IsAllIndispensable C v w z) (hzy : C.toSimpleGraph.Adj z y) :
    (exploreFinal C v w).pred y = some z ∨ (exploreFinal C v w).pred z = some y := by
  obtain ⟨_, i, hi⟩ := (Config.toSimpleGraph_adj_iff C).mp hzy
  have hused : (z, i) ∈ (exploreFinal C v w).used := exploreFinal_mem_used C v w hz.1 i
  have hnd : (z, i) ∉ (exploreFinal C v w).dispEdges := hz.2 i
  have h := exploreFinal_indisp_pred C v w hused hnd
  rwa [hi] at h

/-- Distances along any shortest path of length `d` from `u` to `x`. -/
private theorem edist_along_shortest_path {n : ℕ} {G : SimpleGraph (Fin n)} {u x : Fin n} {d : ℕ}
    (hd : G.edist u x = (d : ℕ∞)) (a : Fin (d + 1) → Fin n)
    (ha0 : a 0 = u) (had : a ⟨d, Nat.lt_succ_self d⟩ = x)
    (hadj : ∀ i : Fin d, G.Adj (a i.castSucc) (a i.succ)) :
    ∀ j : Fin (d + 1), G.edist u (a j) = (j.1 : ℕ∞) ∧ G.edist (a j) x = ((d - j.1 : ℕ) : ℕ∞) := by
  have hle_left : ∀ j : Fin (d + 1), G.edist u (a j) ≤ (j.1 : ℕ∞) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have h0 : (⟨0, hj⟩ : Fin (d + 1)) = 0 := rfl
      rw [h0, ha0]; simp
    | succ j ih =>
      have hstep : G.edist u (a ⟨j + 1, hj⟩) ≤ G.edist u (a ⟨j, by omega⟩) + 1 := by
        rw [SimpleGraph.edist_comm (u := u), SimpleGraph.edist_comm (u := u) (v := a ⟨j, by omega⟩)]
        exact (hadj ⟨j, by omega⟩).symm.edist_le_edist_add_one u
      calc G.edist u (a ⟨j + 1, hj⟩)
          ≤ G.edist u (a ⟨j, by omega⟩) + 1 := hstep
        _ ≤ (j : ℕ∞) + 1 := add_le_add (ih (by omega)) le_rfl
        _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hle_right : ∀ j : Fin (d + 1), G.edist (a j) x ≤ ((d - j.1 : ℕ) : ℕ∞) := by
    intro ⟨j, hj⟩
    have hdesc : ∀ r : ℕ, (hr : r ≤ d) → G.edist (a ⟨d - r, by omega⟩) x ≤ (r : ℕ∞) := by
      intro r
      induction r with
      | zero => intro _; simp [had]
      | succ r ih =>
        intro hr
        have hstep := (hadj ⟨d - (r + 1), by omega⟩).edist_le_edist_add_one x
        have hsucc : (⟨d - (r + 1), by omega⟩ : Fin d).succ = ⟨d - r, by omega⟩ := by
          apply Fin.ext; dsimp only [Fin.succ]; omega
        rw [hsucc] at hstep
        calc G.edist (a ⟨d - (r + 1), by omega⟩) x
            ≤ G.edist (a ⟨d - r, by omega⟩) x + 1 := hstep
          _ ≤ (r : ℕ∞) + 1 := add_le_add (ih (by omega)) le_rfl
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    have := hdesc (d - j) (by omega)
    have heq : d - (d - j) = j := by omega
    simpa [heq] using this
  intro j
  have htri : (d : ℕ∞) ≤ G.edist u (a j) + G.edist (a j) x := hd ▸ SimpleGraph.edist_triangle
  have hL := hle_left j
  have hR := hle_right j
  have hneL : G.edist u (a j) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hL
  have hneR : G.edist (a j) x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hR
  rcases ENat.ne_top_iff_exists.mp hneL with ⟨dL, hdL⟩
  rcases ENat.ne_top_iff_exists.mp hneR with ⟨dR, hdR⟩
  rw [← hdL] at hL htri ⊢
  rw [← hdR] at hR htri ⊢
  have h1 : dL ≤ j.1 := by exact_mod_cast hL
  have h2 : dR ≤ d - j.1 := by exact_mod_cast hR
  have h3 : d ≤ dL + dR := by exact_mod_cast htri
  have hj : j.1 ≤ d := Nat.le_of_lt_succ j.2
  exact ⟨by exact_mod_cast (by omega : dL = j.1), by exact_mod_cast (by omega : dR = d - j.1)⟩

/-- Along any shortest path `a_0 = root, a_1, ..., a_k = x` for `x ∈ I_k(root)` (`root ∈ {v, w}`),
for every `1 ≤ i ≤ k`, `a_{i-1}` is the predecessor of `a_i` and `\ell(a_i) = i`
(`main.tex:421-435`). -/
private theorem shortest_path_pred_and_ell {n Δ : ℕ} {C : Config n Δ} {v w root x : Fin n}
    (hroot : root = v ∨ root = w) {k : ℕ} (_hk : 1 ≤ k)
    (hx : x ∈ interestingSet C v w root k)
    (a : Fin (k + 1) → Fin n)
    (ha0 : a 0 = root) (hak : a ⟨k, Nat.lt_succ_self k⟩ = x)
    (hadj : ∀ i : Fin k, C.toSimpleGraph.Adj (a i.castSucc) (a i.succ)) :
    ∀ i : Fin k,
      (exploreFinal C v w).pred (a i.succ) = some (a i.castSucc) ∧
        ell C v w (a i.succ) = ((i.1 + 1 : ℕ) : ℕ∞) := by
  obtain ⟨hedist_x, hint⟩ := mem_interestingSet.mp hx
  have hdist_a := edist_along_shortest_path hedist_x a ha0 hak hadj
  have hindisp_a : ∀ i : Fin k, IsAllIndispensable C v w (a i.succ) := by
    intro i
    have hda := hdist_a i.succ
    have hne : a i.succ ≠ root := by
      intro heq
      rw [heq, SimpleGraph.edist_self] at hda
      have : 0 = i.1 + 1 := ENat.natCast_inj.mp hda.1
      omega
    refine hint (a i.succ) hne ?_
    rw [hda.1, hda.2, hedist_x]
    have hi : i.1 + 1 ≤ k := i.2
    norm_cast; omega
  have hroot_pred : (exploreFinal C v w).pred root = none := by
    rcases hroot with h | h
    · rw [h]; exact exploreFinal_pred_left C v w
    · rw [h]; exact exploreFinal_pred_right C v w
  have hroot_ell : ell C v w root = 0 := by
    rcases hroot with h | h
    · rw [h]; exact ell_left C v w
    · rw [h]; exact ell_right C v w
  intro ⟨i, hi⟩
  induction i with
  | zero =>
    have h1 := pred_or_pred_of_isAllIndispensable_adj (hindisp_a ⟨0, hi⟩) (hadj ⟨0, hi⟩).symm
    rcases h1 with hpred_root | hpred_1
    · exfalso
      have h0eq : (⟨0, hi⟩ : Fin k).castSucc = 0 := rfl
      rw [h0eq, ha0, hroot_pred] at hpred_root
      cases hpred_root
    · refine ⟨hpred_1, ?_⟩
      rw [exploreFinal_ell_eq_add_one_of_pred C v w hpred_1]
      have h0eq : (⟨0, hi⟩ : Fin k).castSucc = 0 := rfl
      rw [h0eq, ha0, hroot_ell]
      simp
  | succ i ih =>
    have hprev := ih (by omega)
    have h1 :=
      pred_or_pred_of_isAllIndispensable_adj (hindisp_a ⟨i + 1, hi⟩) (hadj ⟨i + 1, hi⟩).symm
    have hcast_eq : (⟨i + 1, hi⟩ : Fin k).castSucc = (⟨i, by omega⟩ : Fin k).succ := rfl
    rcases h1 with hpred_back | hpred_fwd
    · exfalso
      rw [hcast_eq, hprev.1] at hpred_back
      have hEq : a (⟨i, by omega⟩ : Fin k).castSucc = a (⟨i + 1, hi⟩ : Fin k).succ :=
        Option.some.inj hpred_back
      have hd1 := (hdist_a (⟨i, by omega⟩ : Fin k).castSucc).1
      have hd2 := (hdist_a (⟨i + 1, hi⟩ : Fin k).succ).1
      rw [hEq, hd2] at hd1
      have : i + 1 + 1 = i := ENat.natCast_inj.mp hd1
      omega
    · refine ⟨hpred_fwd, ?_⟩
      rw [exploreFinal_ell_eq_add_one_of_pred C v w hpred_fwd, hcast_eq, hprev.2]
      push_cast; rfl

/-- Extract an explicit shortest path of length `d` as a function `Fin (d + 1) → Fin n`. -/
theorem exists_shortest_path_fn {n : ℕ} {G : SimpleGraph (Fin n)} {u x : Fin n} {d : ℕ}
    (hd : G.edist u x = (d : ℕ∞)) :
    ∃ a : Fin (d + 1) → Fin n, a 0 = u ∧ a ⟨d, Nat.lt_succ_self d⟩ = x ∧
      ∀ i : Fin d, G.Adj (a i.castSucc) (a i.succ) := by
  have hreach : G.Reachable u x :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (hd ▸ ENat.natCast_ne_top d)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hplen : p.length = d := by
    have h1 : (p.length : ℕ∞) = (d : ℕ∞) := by
      rw [hp, hreach.coe_dist_eq_edist, hd]
    exact ENat.natCast_inj.mp h1
  refine ⟨fun i ↦ p.getVert i.1, by simp, ?_, fun i ↦ ?_⟩
  · simp [← hplen]
  · exact p.adj_getVert_succ (hplen.symm ▸ i.2)

/-- Every `x ∈ I_k(root)` (`root ∈ {v, w}`, `1 ≤ k`) satisfies `\ell(x) = k` and `x ∈ seen`. -/
theorem ell_eq_of_mem_interestingSet {n Δ : ℕ} {C : Config n Δ} {v w root x : Fin n}
    (hroot : root = v ∨ root = w) {k : ℕ} (hk : 1 ≤ k)
    (hx : x ∈ interestingSet C v w root k) :
    ell C v w x = (k : ℕ∞) ∧ x ∈ (exploreFinal C v w).seen := by
  obtain ⟨a, ha0, hak, hadj⟩ := exists_shortest_path_fn (mem_interestingSet.mp hx).1
  have h := shortest_path_pred_and_ell hroot hk hx a ha0 hak hadj ⟨k - 1, by omega⟩
  have hlast : (⟨k - 1, by omega⟩ : Fin k).succ = ⟨k, Nat.lt_succ_self k⟩ := by
    apply Fin.ext; dsimp only [Fin.succ]; omega
  rw [hlast, hak] at h
  have hell : ell C v w x = (k : ℕ∞) := by
    rw [h.2]; dsimp only; congr 1; omega
  exact ⟨hell, (exploreFinal_mem_seen_iff C v w x).mpr (hell ▸ ENat.natCast_ne_top k)⟩

/-- Helper for Lemma 4: `I_k(root) ⊆ D(v, w)` for `root ∈ {v, w}` when `δ(v, w) ≥ 2` and `k ≥ 1`. -/
private theorem interestingSet_subset_distinguishers_one {n Δ : ℕ} {C : Config n Δ}
    {v w root other : Fin n}
    (hpair : (root = v ∧ other = w) ∨ (root = w ∧ other = v))
    (hvw : 2 ≤ C.toSimpleGraph.edist v w) {k : ℕ} (hk : 1 ≤ k) :
    interestingSet C v w root k ⊆ distinguishers C.toSimpleGraph v w := by
  intro x hx
  have hroot_or : root = v ∨ root = w := hpair.imp And.left And.left
  obtain ⟨hedist_x, hint⟩ := mem_interestingSet.mp hx
  suffices hdist_other : ((k + 2 : ℕ) : ℕ∞) ≤ C.toSimpleGraph.edist other x by
    rw [mem_distinguishers, distinguishes_iff]
    have hlt : C.toSimpleGraph.edist root x + 1 < C.toSimpleGraph.edist other x := by
      rw [hedist_x]
      have h1 : (k : ℕ∞) + 1 < ((k + 2 : ℕ) : ℕ∞) := by norm_cast; omega
      exact lt_of_lt_of_le h1 hdist_other
    rcases hpair with ⟨hr, ho⟩ | ⟨hr, ho⟩
    · left
      rw [hr, ho] at hlt
      rw [SimpleGraph.edist_comm (u := x), SimpleGraph.edist_comm (u := x) (v := w)]
      exact hlt
    · right
      rw [hr, ho] at hlt
      rw [SimpleGraph.edist_comm (u := x), SimpleGraph.edist_comm (u := x) (v := v)]
      exact hlt
  by_cases htop : C.toSimpleGraph.edist other x = ⊤
  · rw [htop]; exact le_top
  rcases ENat.ne_top_iff_exists.mp htop with ⟨k', hk'⟩
  rw [← hk']
  obtain ⟨a, ha0, hak, ha_adj⟩ := exists_shortest_path_fn hedist_x
  obtain ⟨b, hb0, hbk, hb_adj⟩ := exists_shortest_path_fn hk'.symm
  have hpred_a := shortest_path_pred_and_ell hroot_or hk hx a ha0 hak ha_adj
  have hda := edist_along_shortest_path hedist_x a ha0 hak ha_adj
  have hdb := edist_along_shortest_path hk'.symm b hb0 hbk hb_adj
  have hle_k : k ≤ k' := by
    have h1 := (ell_eq_of_mem_interestingSet hroot_or hk hx).1
    have h2 : ell C v w x ≤ (k' : ℕ∞) := by
      rcases hpair with ⟨_, ho⟩ | ⟨_, ho⟩
      · exact (ell_le_edist_right C v w x).trans (ho ▸ hk'.symm.le)
      · exact (ell_le_edist_left C v w x).trans (ho ▸ hk'.symm.le)
    rw [h1] at h2
    exact_mod_cast h2
  classical
  let matchSet : Finset ℕ := (Finset.Iic k).filter fun i ↦
    ∀ j ≤ i, a ⟨k - j, by omega⟩ = b ⟨k' - j, by omega⟩
  have h0_mem : 0 ∈ matchSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le k), fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [hak, hbk]
  let iStar : ℕ := matchSet.max' ⟨0, h0_mem⟩
  have hiStar_mem : iStar ∈ matchSet := Finset.max'_mem matchSet ⟨0, h0_mem⟩
  have hiStar_le : iStar ≤ k := Finset.mem_Iic.mp (Finset.mem_filter.mp hiStar_mem).1
  have hiStar_eq : ∀ j ≤ iStar, a ⟨k - j, by omega⟩ = b ⟨k' - j, by omega⟩ :=
    (Finset.mem_filter.mp hiStar_mem).2
  have hother_root : 2 ≤ C.toSimpleGraph.edist other root := by
    rcases hpair with ⟨hr, ho⟩ | ⟨hr, ho⟩
    · rw [hr, ho, SimpleGraph.edist_comm]; exact hvw
    · rw [hr, ho]; exact hvw
  by_cases hik : iStar = k
  · have hbr : b ⟨k' - k, by omega⟩ = root := by
      have h1 := hiStar_eq k (by omega)
      have h2 : k - k = 0 := Nat.sub_self k
      have h3 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext h2
      rw [h3, ha0] at h1
      exact h1.symm
    have hdb_r := (hdb ⟨k' - k, by omega⟩).1
    rw [hbr] at hdb_r
    have h2le : 2 ≤ k' - k := by
      rw [hdb_r] at hother_root
      exact_mod_cast hother_root
    exact_mod_cast (by omega : k + 2 ≤ k')
  · have hik_lt : iStar < k := by omega
    have hkm_pos : 1 ≤ k' - iStar := by
      by_contra h0
      have heq0 : k' - iStar = 0 := by omega
      have hbw : b ⟨k' - iStar, by omega⟩ = other := by
        have : (⟨k' - iStar, by omega⟩ : Fin (k' + 1)) = 0 := Fin.ext heq0
        rw [this, hb0]
      have hz_eq := hiStar_eq iStar le_rfl
      rw [hbw] at hz_eq
      have hz_ell := (hpred_a ⟨k - iStar - 1, by omega⟩).2
      have hsucc_eq : (⟨k - iStar - 1, by omega⟩ : Fin k).succ = ⟨k - iStar, by omega⟩ := by
        apply Fin.ext; dsimp only [Fin.succ]; omega
      rw [hsucc_eq, hz_eq] at hz_ell
      have hother_ell : ell C v w other = 0 := by
        rcases hpair with ⟨_, ho⟩ | ⟨_, ho⟩
        · rw [ho]; exact ell_right C v w
        · rw [ho]; exact ell_left C v w
      rw [hother_ell] at hz_ell
      have : 0 = k - iStar - 1 + 1 := ENat.natCast_inj.mp hz_ell
      omega
    let z : Fin n := a ⟨k - iStar, by omega⟩
    let y : Fin n := b ⟨k' - iStar - 1, by omega⟩
    have hz_eq_b : z = b ⟨k' - iStar, by omega⟩ := hiStar_eq iStar le_rfl
    have hzy_adj : C.toSimpleGraph.Adj z y := by
      rw [hz_eq_b]
      have h := hb_adj ⟨k' - iStar - 1, by omega⟩
      have hsucc : (⟨k' - iStar - 1, by omega⟩ : Fin k').succ = ⟨k' - iStar, by omega⟩ := by
        apply Fin.ext; dsimp only [Fin.succ]; omega
      rw [hsucc] at h
      exact h.symm
    have hz_indisp : IsAllIndispensable C v w z := by
      have hdz : C.toSimpleGraph.edist root z = ((k - iStar : ℕ) : ℕ∞) ∧
          C.toSimpleGraph.edist z x = ((k - (k - iStar) : ℕ) : ℕ∞) := hda ⟨k - iStar, by omega⟩
      have hne : z ≠ root := by
        intro h
        rw [h, SimpleGraph.edist_self] at hdz
        have : 0 = k - iStar := ENat.natCast_inj.mp hdz.1
        omega
      refine hint z hne ?_
      rw [hdz.1, hdz.2, hedist_x]
      norm_cast; omega
    have hpred_z_and_ell := hpred_a ⟨k - iStar - 1, by omega⟩
    have hsucc_z : (⟨k - iStar - 1, by omega⟩ : Fin k).succ = ⟨k - iStar, by omega⟩ := by
      apply Fin.ext; dsimp only [Fin.succ]; omega
    rw [hsucc_z] at hpred_z_and_ell
    dsimp only at hpred_z_and_ell
    have hy_ne_prev : y ≠ a (⟨k - iStar - 1, by omega⟩ : Fin k).castSucc := by
      intro hy_eq
      have hmem_succ : iStar + 1 ∈ matchSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), fun j hj ↦ ?_⟩
        by_cases hjle : j ≤ iStar
        · exact hiStar_eq j hjle
        · have hj_eq : j = iStar + 1 := by omega
          subst hj_eq
          have h1 : (⟨k - (iStar + 1), by omega⟩ : Fin (k + 1)) =
              (⟨k - iStar - 1, by omega⟩ : Fin k).castSucc := by apply Fin.ext; simp; omega
          have h2 : (⟨k' - (iStar + 1), by omega⟩ : Fin (k' + 1)) =
              ⟨k' - iStar - 1, by omega⟩ := by apply Fin.ext; simp; omega
          rw [h1, h2]
          exact hy_eq.symm
      have hle_max := Finset.le_max' matchSet (iStar + 1) hmem_succ
      omega
    have hpred_y : (exploreFinal C v w).pred y = some z := by
      rcases pred_or_pred_of_isAllIndispensable_adj hz_indisp hzy_adj with h | h
      · exact h
      · exfalso
        rw [hpred_z_and_ell.1] at h
        exact hy_ne_prev (Option.some.inj h).symm
    have hy_ell : ell C v w y = ((k - iStar + 1 : ℕ) : ℕ∞) := by
      rw [exploreFinal_ell_eq_add_one_of_pred C v w hpred_y, hpred_z_and_ell.2]
      norm_cast; omega
    have hle_ell_y : ell C v w y ≤ C.toSimpleGraph.edist other y := by
      rcases hpair with ⟨_, ho⟩ | ⟨_, ho⟩
      · rw [ho]; exact ell_le_edist_right C v w y
      · rw [ho]; exact ell_le_edist_left C v w y
    rw [hy_ell, (hdb ⟨k' - iStar - 1, by omega⟩).1] at hle_ell_y
    have hnat : k - iStar + 1 ≤ k' - iStar - 1 := by exact_mod_cast hle_ell_y
    exact_mod_cast (by omega : k + 2 ≤ k')

/-- **Lemma 4 (`\label{lem:interesting-distinguish}`, `main.tex:397-400`)**: for any vertex pair
`{v, w}` with `δ(v, w) ≥ 2` and any `k ≥ 1`, `I_k(v) ∪ I_k(w) ⊆ D(v, w)`. -/
theorem interestingSet_union_subset_distinguishers {n Δ : ℕ} {C : Config n Δ} {v w : Fin n}
    (hvw : 2 ≤ C.toSimpleGraph.edist v w) {k : ℕ} (hk : 1 ≤ k) :
    interestingSet C v w v k ∪ interestingSet C v w w k ⊆ distinguishers C.toSimpleGraph v w :=
  Finset.union_subset
    (interestingSet_subset_distinguishers_one (Or.inl ⟨rfl, rfl⟩) hvw hk)
    (interestingSet_subset_distinguishers_one (Or.inr ⟨rfl, rfl⟩) hvw hk)

end InterestingVertices

end Papers.arxiv_2112_04549
