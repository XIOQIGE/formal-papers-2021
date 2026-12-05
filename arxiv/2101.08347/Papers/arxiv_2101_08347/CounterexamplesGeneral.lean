module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bodini, Matthieu Latapy,
   "Generalized Tilings with Height Functions", arXiv:2101.08347,
   https://arxiv.org/abs/2101.08347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08347.Zonotopes
public import Papers.arxiv_2101_08347.FlipGraph
public import Papers.arxiv_2101_08347.Lattice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Generalized Tilings with Height Functions: General Counterexamples

Genuine-carrier counterexamples witnessing three statement discrepancies in Olivier Bodini and
Matthieu Latapy, *"Generalized Tilings with Height Functions"* (`arXiv:2101.08347`; Morfismos,
Vol. 7, No. 1, 2003), documented in `Papers/arxiv-2101.08347/README.md`
(`## Formalization Notes`), with Formalization Notes #2 and #4 in `CounterexamplesDomino.lean`
and Formalization Notes #5 and #7 in `CounterexamplesRhombus.lean`:

- **Formalization Note #1 (`potential1.tex:444-450`)**: `literalFlipFlow` leaves
  `square2x2VertTiling` unchanged (`= tilingFlow 4 square2x2VertTiling ≠
  tilingFlow 4 square2x2HorizTiling`), whereas flipping decreases `φ_Q(x)` by `k`
  (`square2x2_literalFlipFlow_counterexample`).
- **Formalization Note #3 (`potential1.tex:632-638`)**: `Polycell.peelMinimalTiling` on
  `square2x2Polyomino` terminates with `square2x2VertTiling`, which is not maximal
  (`square2x2HorizTiling` is the unique maximal tiling;
  `square2x2_peelMinimalTiling_counterexample`).
- **Formalization Note #6 (`potential1.tex:766-791`)**: EFG with only `ν₀` frozen on
  `square2x2Polyomino` allows firing boundary sink `(1, 0)` in `π(square2x2HorizTiling)` to an
  orientation outside `Set.range tilingOrientation` (`square2x2_efg_single_root_counterexample`).
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Shared helpers for `square2x2Polyomino` and circuit walk heights -/

private lemma sq_edges_even {i j : ℤ} (hpar : (i + j) % 2 = 0) :
    (dominoSquareCell i j).edges =
      {((i, j), (i + 1, j)), ((i + 1, j), (i + 1, j + 1)),
       ((i + 1, j + 1), (i, j + 1)), ((i, j + 1), (i, j))} := by
  have hlen : (dominoSquareCell i j).verts.length = 4 := dominoSquareCell_length i j
  ext e; rw [DirectedCircuit.mem_edges_iff]; simp only [mem_insert, mem_singleton]; constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
    interval_cases k <;> simp [dominoSquareCell_verts_def, hpar]
  · rintro (rfl | rfl | rfl | rfl) <;>
      [refine ⟨⟨0, by omega⟩, ?_⟩; refine ⟨⟨1, by omega⟩, ?_⟩;
       refine ⟨⟨2, by omega⟩, ?_⟩; refine ⟨⟨3, by omega⟩, ?_⟩] <;>
      simp [dominoSquareCell_verts_def, hpar]

private lemma sq_edges_odd {i j : ℤ} (hpar : (i + j) % 2 ≠ 0) :
    (dominoSquareCell i j).edges =
      {((i, j), (i, j + 1)), ((i, j + 1), (i + 1, j + 1)),
       ((i + 1, j + 1), (i + 1, j)), ((i + 1, j), (i, j))} := by
  have hlen : (dominoSquareCell i j).verts.length = 4 := dominoSquareCell_length i j
  ext e; rw [DirectedCircuit.mem_edges_iff]; simp only [mem_insert, mem_singleton]; constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
    interval_cases k <;> simp [dominoSquareCell_verts_def, hpar]
  · rintro (rfl | rfl | rfl | rfl) <;>
      [refine ⟨⟨0, by omega⟩, ?_⟩; refine ⟨⟨1, by omega⟩, ?_⟩;
       refine ⟨⟨2, by omega⟩, ?_⟩; refine ⟨⟨3, by omega⟩, ?_⟩] <;>
      simp [dominoSquareCell_verts_def, hpar]

private lemma sq_c00_e : (dominoSquareCell 0 0).edges =
    {((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 0))} :=
  sq_edges_even (by norm_num)
private lemma sq_c10_e : (dominoSquareCell 1 0).edges =
    {((1, 0), (1, 1)), ((1, 1), (2, 1)), ((2, 1), (2, 0)), ((2, 0), (1, 0))} :=
  sq_edges_odd (by norm_num)
private lemma sq_c01_e : (dominoSquareCell 0 1).edges =
    {((0, 1), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (1, 1)), ((1, 1), (0, 1))} :=
  sq_edges_odd (by norm_num)
private lemma sq_c11_e : (dominoSquareCell 1 1).edges =
    {((1, 1), (2, 1)), ((2, 1), (2, 2)), ((2, 2), (1, 2)), ((1, 2), (1, 1))} :=
  sq_edges_even (by norm_num)

private lemma sq_cells_mem {c : DirectedCircuit dominoGridDigraph} :
    c ∈ square2x2Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 := by
  rw [square2x2Polyomino_def, dominoPolyomino_cells]
  simp only [mem_image, mem_insert, mem_singleton]
  exact ⟨by rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨(_, _), by simp, rfl⟩⟩

private lemma sq_edges_mem {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ square2x2Polyomino.edges ↔
      e = ((0, 0), (1, 0)) ∨ e = ((1, 0), (1, 1)) ∨ e = ((1, 1), (0, 1)) ∨
      e = ((0, 1), (0, 0)) ∨ e = ((1, 1), (2, 1)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 0), (1, 0)) ∨ e = ((0, 1), (0, 2)) ∨ e = ((0, 2), (1, 2)) ∨
      e = ((1, 2), (1, 1)) ∨ e = ((2, 1), (2, 2)) ∨ e = ((2, 2), (1, 2)) := by
  rw [Polycell.mem_edges_iff]
  have he : ∀ c, c ∈ square2x2Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 := fun _ ↦ sq_cells_mem
  simp only [he, exists_eq_or_imp, exists_eq_left, sq_c00_e, sq_c10_e, sq_c01_e, sq_c11_e,
    mem_insert, mem_singleton]; tauto

private lemma sq_bdry_mem {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ square2x2Polyomino.boundary ↔
      e = ((0, 0), (1, 0)) ∨ e = ((2, 0), (1, 0)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 1), (2, 2)) ∨ e = ((2, 2), (1, 2)) ∨ e = ((0, 2), (1, 2)) ∨
      e = ((0, 1), (0, 2)) ∨ e = ((0, 1), (0, 0)) := by
  rw [square2x2Polyomino_def, dominoPolyomino_boundary_def, mem_filter, ← square2x2Polyomino_def]
  have mc {i j : ℤ} (h : (i, j) = (0, 0) ∨ (i, j) = (1, 0) ∨ (i, j) = (0, 1) ∨
      (i, j) = (1, 1)) : dominoSquareCell i j ∈ square2x2Polyomino.cells :=
    sq_cells_mem.mpr (by rcases h with h | h | h | h <;> cases h <;> simp)
  constructor
  · rintro ⟨he, hcard⟩
    have h2 (i₁ j₁ i₂ j₂ : ℤ) (hne : (i₁, j₁) ≠ (i₂, j₂))
        (h1 : dominoSquareCell i₁ j₁ ∈ square2x2Polyomino.cells)
        (h2 : dominoSquareCell i₂ j₂ ∈ square2x2Polyomino.cells)
        (he1 : e ∈ (dominoSquareCell i₁ j₁).edges) (he2 : e ∈ (dominoSquareCell i₂ j₂).edges) :
        False := by
      have : 1 < (square2x2Polyomino.tile e).card := Finset.one_lt_card.mpr
        ⟨_, (Polycell.mem_tile_iff _).mpr ⟨h1, he1⟩, _, (Polycell.mem_tile_iff _).mpr ⟨h2, he2⟩,
         fun h ↦ hne (@dominoSquareCell_injective (i₁, j₁) (i₂, j₂) h)⟩
      omega
    rcases sq_edges_mem.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp; done)
    · exact False.elim (h2 0 0 1 0 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [sq_c00_e]; simp) (by rw [sq_c10_e]; simp))
    · exact False.elim (h2 0 0 0 1 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [sq_c00_e]; simp) (by rw [sq_c01_e]; simp))
    · exact False.elim (h2 1 0 1 1 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [sq_c10_e]; simp) (by rw [sq_c11_e]; simp))
    · exact False.elim (h2 0 1 1 1 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [sq_c01_e]; simp) (by rw [sq_c11_e]; simp))
  · intro h
    have htile (i j : ℤ) (h0 : dominoSquareCell i j ∈ square2x2Polyomino.cells)
        (he0 : e ∈ (dominoSquareCell i j).edges)
        (hu : ∀ c ∈ square2x2Polyomino.cells, e ∈ c.edges → c = dominoSquareCell i j) :
        e ∈ square2x2Polyomino.edges ∧ (square2x2Polyomino.tile e).card = 1 := by
      have ht : square2x2Polyomino.tile e = {dominoSquareCell i j} := by
        ext c; simp only [Polycell.mem_tile_iff, mem_singleton]
        exact ⟨fun ⟨hc, hce⟩ ↦ hu c hc hce, fun hc' ↦ hc' ▸ ⟨h0, he0⟩⟩
      exact ⟨(Polycell.mem_edges_iff _).mpr ⟨_, h0, he0⟩, by rw [ht, card_singleton]⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 8 => refine htile 0 0 (mc (by simp)) (by rw [sq_c00_e]; simp) ?_
    on_goal 7 => refine htile 0 1 (mc (by simp)) (by rw [sq_c01_e]; simp) ?_
    on_goal 6 => refine htile 0 1 (mc (by simp)) (by rw [sq_c01_e]; simp) ?_
    on_goal 5 => refine htile 1 1 (mc (by simp)) (by rw [sq_c11_e]; simp) ?_
    on_goal 4 => refine htile 1 1 (mc (by simp)) (by rw [sq_c11_e]; simp) ?_
    on_goal 3 => refine htile 1 0 (mc (by simp)) (by rw [sq_c10_e]; simp) ?_
    on_goal 2 => refine htile 1 0 (mc (by simp)) (by rw [sq_c10_e]; simp) ?_
    on_goal 1 => refine htile 0 0 (mc (by simp)) (by rw [sq_c00_e]; simp) ?_
    all_goals (intro c hc hce; rcases sq_cells_mem.mp hc with rfl | rfl | rfl | rfl <;>
      first | (simp [sq_c00_e, sq_c10_e, sq_c01_e, sq_c11_e] at hce; done) |
              (simp [sq_c00_e, sq_c10_e, sq_c01_e, sq_c11_e] at hce; rfl))

private lemma sq_int_mem {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ square2x2Polyomino.interiorEdges ↔
      e = ((1, 0), (1, 1)) ∨ e = ((1, 2), (1, 1)) ∨
      e = ((1, 1), (0, 1)) ∨ e = ((1, 1), (2, 1)) := by
  rw [Polycell.mem_interiorEdges_iff, sq_edges_mem, sq_bdry_mem]
  refine ⟨fun ⟨he, hnb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply hnb; simp; done) | simp
  · rcases h with rfl | rfl | rfl | rfl <;> constructor <;> simp

/-- Membership in `square2x2Polyomino.boundaryVertices`. -/
lemma sq_bverts_mem {v : ℤ × ℤ} :
    v ∈ square2x2Polyomino.boundaryVertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (2, 1) ∨
      v = (2, 2) ∨ v = (1, 2) ∨ v = (0, 2) ∨ v = (0, 1) := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;>
      rcases sq_bdry_mem.mp he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨((0, 0), (1, 0)), sq_bdry_mem.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 0), (1, 0)), sq_bdry_mem.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 1), (2, 0)), sq_bdry_mem.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 1), (2, 0)), sq_bdry_mem.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 2), (1, 2)), sq_bdry_mem.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 2), (1, 2)), sq_bdry_mem.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((0, 1), (0, 2)), sq_bdry_mem.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 1), (0, 2)), sq_bdry_mem.mpr (by simp), Or.inr rfl⟩

private lemma sq_vert_tilingEdges :
    square2x2VertTiling.tilingEdges = {((1, 1), (0, 1)), ((1, 1), (2, 1))} := by
  let ν₀ : square2x2Polyomino.boundaryVertices := ⟨(0, 0), sq_bverts_mem.mpr (by simp)⟩
  obtain ⟨hx11, _⟩ := square2x2_flip_vert_eq_horiz ν₀
  obtain ⟨hout, hin⟩ := (square2x2Polyomino.isLocalMaxVertex_iff_edges dominoGridDigraph_isOriented
    square2x2_isKRegular square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected
    ν₀ square2x2VertTiling ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩).mp
      ((square2x2Polyomino.isFlippableVertex_def _ _ _ _ _).mp hx11).2
  have hm01 : ((1, 1), (0, 1)) ∈ square2x2VertTiling.tilingEdges := by
    have hflow := hout ⟨(0, 1), square2x2_mem_vertices.mpr (by simp)⟩
      (sq_edges_mem.mpr (by simp))
    by_contra hnot
    have h1 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2VertTiling
      (sq_edges_mem.mpr (by simp)) hnot
    dsimp only at h1 hflow; omega
  have hm21 : ((1, 1), (2, 1)) ∈ square2x2VertTiling.tilingEdges := by
    have hflow := hout ⟨(2, 1), square2x2_mem_vertices.mpr (by simp)⟩
      (sq_edges_mem.mpr (by simp))
    by_contra hnot
    have h1 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2VertTiling
      (sq_edges_mem.mpr (by simp)) hnot
    dsimp only at h1 hflow; omega
  have hnm10 : ((1, 0), (1, 1)) ∉ square2x2VertTiling.tilingEdges := fun hm ↦ by
    have h1 := hin ⟨(1, 0), square2x2_mem_vertices.mpr (by simp)⟩ (sq_edges_mem.mpr (by simp))
    have h2 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2VertTiling hm
    dsimp only at h1 h2; omega
  have hnm12 : ((1, 2), (1, 1)) ∉ square2x2VertTiling.tilingEdges := fun hm ↦ by
    have h1 := hin ⟨(1, 2), square2x2_mem_vertices.mpr (by simp)⟩ (sq_edges_mem.mpr (by simp))
    have h2 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2VertTiling hm
    dsimp only at h1 h2; omega
  ext e; simp only [mem_insert, mem_singleton]; constructor
  · intro he
    rcases sq_int_mem.mp (square2x2VertTiling.tilingEdges_subset_interiorEdges he) with
      rfl | rfl | rfl | rfl
    · exact absurd he hnm10
    · exact absurd he hnm12
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> assumption

private lemma sq_horiz_tilingEdges :
    square2x2HorizTiling.tilingEdges = {((1, 0), (1, 1)), ((1, 2), (1, 1))} := by
  let ν₀ : square2x2Polyomino.boundaryVertices := ⟨(0, 0), sq_bverts_mem.mpr (by simp)⟩
  obtain ⟨hx11, hflip_eq⟩ := square2x2_flip_vert_eq_horiz ν₀
  have hflow_eq : ∀ u v : square2x2Polyomino.vertices, (u.1, v.1) ∈ square2x2Polyomino.edges →
      square2x2Polyomino.tilingFlow 4 square2x2HorizTiling u.1 v.1 =
        if u = ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩ then 1
        else if v = ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩ then -3
        else square2x2Polyomino.tilingFlow 4 square2x2VertTiling u.1 v.1 := by
    intro u v huv
    rw [← hflip_eq]
    simpa using square2x2Polyomino.tilingFlow_flipTiling dominoGridDigraph_isOriented
      square2x2_isKRegular square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected
      ν₀ square2x2VertTiling ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩ hx11 huv
  have hm10 : ((1, 0), (1, 1)) ∈ square2x2HorizTiling.tilingEdges := by
    have h := hflow_eq ⟨(1, 0), square2x2_mem_vertices.mpr (by simp)⟩
      ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩ (sq_edges_mem.mpr (by simp))
    have hval :
        square2x2Polyomino.tilingFlow 4 square2x2HorizTiling (1, 0) (1, 1) = -3 := by
      split_ifs at h with h1 h2
      · simp at h1
      · exact h
      · exact absurd rfl h2
    by_contra hnot
    have h1 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2HorizTiling
      (e := ((1, 0), (1, 1))) (sq_edges_mem.mpr (by simp)) hnot
    dsimp only at h1; omega
  have hm12 : ((1, 2), (1, 1)) ∈ square2x2HorizTiling.tilingEdges := by
    have h := hflow_eq ⟨(1, 2), square2x2_mem_vertices.mpr (by simp)⟩
      ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩ (sq_edges_mem.mpr (by simp))
    have hval :
        square2x2Polyomino.tilingFlow 4 square2x2HorizTiling (1, 2) (1, 1) = -3 := by
      split_ifs at h with h1 h2
      · simp at h1
      · exact h
      · exact absurd rfl h2
    by_contra hnot
    have h1 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2HorizTiling
      (e := ((1, 2), (1, 1))) (sq_edges_mem.mpr (by simp)) hnot
    dsimp only at h1; omega
  have hnm01 : ((1, 1), (0, 1)) ∉ square2x2HorizTiling.tilingEdges := fun hm ↦ by
    have h := hflow_eq ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩
      ⟨(0, 1), square2x2_mem_vertices.mpr (by simp)⟩ (sq_edges_mem.mpr (by simp))
    have hval :
        square2x2Polyomino.tilingFlow 4 square2x2HorizTiling (1, 1) (0, 1) = 1 := by
      split_ifs at h with h1 h2 <;> [exact h; exact absurd rfl h1; exact absurd rfl h1]
    have h1 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2HorizTiling hm
    dsimp only at h1; omega
  have hnm21 : ((1, 1), (2, 1)) ∉ square2x2HorizTiling.tilingEdges := fun hm ↦ by
    have h := hflow_eq ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩
      ⟨(2, 1), square2x2_mem_vertices.mpr (by simp)⟩ (sq_edges_mem.mpr (by simp))
    have hval :
        square2x2Polyomino.tilingFlow 4 square2x2HorizTiling (1, 1) (2, 1) = 1 := by
      split_ifs at h with h1 h2 <;> [exact h; exact absurd rfl h1; exact absurd rfl h1]
    have h1 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2HorizTiling hm
    dsimp only at h1; omega
  ext e; simp only [mem_insert, mem_singleton]; constructor
  · intro he
    rcases sq_int_mem.mp (square2x2HorizTiling.tilingEdges_subset_interiorEdges he) with
      rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd he hnm01
    · exact absurd he hnm21
  · rintro (rfl | rfl) <;> assumption

private def sqHeightPot (a : ℤ) (v : ℤ × ℤ) : ℤ :=
  if v = (1, 1) then a else if v = (1, 0) ∨ v = (1, 2) then 1
  else if v = (0, 1) ∨ v = (2, 1) then -1 else 0

private lemma sq_heightFn_eq (ν₀ : square2x2Polyomino.boundaryVertices)
    (hν₀ : ν₀.1 = (0, 0)) (a : ℤ) (Q : square2x2Polyomino.Tiling)
    (h11 : square2x2Polyomino.tilingFlow 4 Q (1, 0) (1, 1) = a - 1) :
    ∀ v : square2x2Polyomino.vertices,
      square2x2Polyomino.heightFn square2x2_isConnected ν₀ 4 Q v = sqHeightPot a v.1 := by
  let ψ : square2x2Polyomino.vertices → ℤ := fun v ↦ sqHeightPot a v.1
  have hroot : ψ (square2x2Polyomino.boundaryToVertex ν₀) = 0 := by
    dsimp only [ψ]; rw [square2x2Polyomino.boundaryToVertex_val, hν₀]; simp [sqHeightPot]
  have hgrad : ∀ u v : square2x2Polyomino.vertices, (u.1, v.1) ∈ square2x2Polyomino.edges →
      square2x2Polyomino.tilingFlow 4 Q u.1 v.1 = ψ v - ψ u := by
    intro u v huv
    have h00 := square2x2Polyomino.cellFlux_tilingFlow_eq_zero square2x2_isKRegular
      square2x2_uniqueTileEdge Q (c := dominoSquareCell 0 0) (sq_cells_mem.mpr (by simp))
    have h10 := square2x2Polyomino.cellFlux_tilingFlow_eq_zero square2x2_isKRegular
      square2x2_uniqueTileEdge Q (c := dominoSquareCell 1 0) (sq_cells_mem.mpr (by simp))
    have h01 := square2x2Polyomino.cellFlux_tilingFlow_eq_zero square2x2_isKRegular
      square2x2_uniqueTileEdge Q (c := dominoSquareCell 0 1) (sq_cells_mem.mpr (by simp))
    rw [cellFlux_def, sq_c00_e] at h00
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h00
    rw [cellFlux_def, sq_c10_e] at h10
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h10
    rw [cellFlux_def, sq_c01_e] at h01
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h01
    dsimp only at h00 h10 h01
    have hb (p q : ℤ × ℤ) (hpq : (p, q) ∈ square2x2Polyomino.boundary) :
        square2x2Polyomino.tilingFlow 4 Q p q = 1 :=
      square2x2Polyomino.tilingFlow_of_mem_boundary 4 Q hpq
    have hb1 := hb (0, 0) (1, 0) (sq_bdry_mem.mpr (by simp))
    have hb2 := hb (0, 1) (0, 0) (sq_bdry_mem.mpr (by simp))
    have hb3 := hb (2, 1) (2, 0) (sq_bdry_mem.mpr (by simp))
    have hb4 := hb (2, 0) (1, 0) (sq_bdry_mem.mpr (by simp))
    have hb5 := hb (0, 1) (0, 2) (sq_bdry_mem.mpr (by simp))
    have hb6 := hb (0, 2) (1, 2) (sq_bdry_mem.mpr (by simp))
    have hb7 := hb (2, 1) (2, 2) (sq_bdry_mem.mpr (by simp))
    have hb8 := hb (2, 2) (1, 2) (sq_bdry_mem.mpr (by simp))
    have h01_e : square2x2Polyomino.tilingFlow 4 Q (1, 1) (0, 1) = -1 - a := by linarith
    have h21_e : square2x2Polyomino.tilingFlow 4 Q (1, 1) (2, 1) = -1 - a := by linarith
    have h12_e : square2x2Polyomino.tilingFlow 4 Q (1, 2) (1, 1) = a - 1 := by linarith
    rcases sq_edges_mem.mp huv with
      h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have hu1 := congrArg Prod.fst h; have hv1 := congrArg Prod.snd h;
       dsimp only at hu1 hv1; dsimp only [ψ]; rw [hu1, hv1])
    · rw [hb1]; simp [sqHeightPot]
    · rw [h11]; simp [sqHeightPot]
    · rw [h01_e]; simp [sqHeightPot]
    · rw [hb2]; simp [sqHeightPot]
    · rw [h21_e]; simp [sqHeightPot]
    · rw [hb3]; simp [sqHeightPot]
    · rw [hb4]; simp [sqHeightPot]
    · rw [hb5]; simp [sqHeightPot]
    · rw [hb6]; simp [sqHeightPot]
    · rw [h12_e]; simp [sqHeightPot]
    · rw [hb7]; simp [sqHeightPot]
    · rw [hb8]; simp [sqHeightPot]
  rw [Polycell.heightFn_def]
  exact congrFun (square2x2Polyomino.potential_eq_of_gradient dominoGridDigraph_isOriented
    square2x2_isConnected ν₀ _ ψ hroot hgrad)

private lemma sq_heightFn_vert (ν₀ : square2x2Polyomino.boundaryVertices)
    (hν₀ : ν₀.1 = (0, 0)) (v : square2x2Polyomino.vertices) :
    square2x2Polyomino.heightFn square2x2_isConnected ν₀ 4 square2x2VertTiling v =
      sqHeightPot 2 v.1 := by
  refine sq_heightFn_eq ν₀ hν₀ 2 square2x2VertTiling ?_ v
  have h1 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2VertTiling
    (e := ((1, 0), (1, 1))) (sq_edges_mem.mpr (by simp)) (by rw [sq_vert_tilingEdges]; simp)
  dsimp only at h1; omega

private lemma sq_heightFn_horiz (ν₀ : square2x2Polyomino.boundaryVertices)
    (hν₀ : ν₀.1 = (0, 0)) (v : square2x2Polyomino.vertices) :
    square2x2Polyomino.heightFn square2x2_isConnected ν₀ 4 square2x2HorizTiling v =
      sqHeightPot (-2) v.1 := by
  refine sq_heightFn_eq ν₀ hν₀ (-2) square2x2HorizTiling ?_ v
  have h1 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2HorizTiling
    (e := ((1, 0), (1, 1))) (by rw [sq_horiz_tilingEdges]; simp)
  dsimp only at h1; omega

/-! ### Note #1: Literal flip edge formula -/

/-- Literal edge formula from `potential1.tex:444-450` (sets outgoing edges of `x` to `1 - k` and
incoming edges of `x` to `1`, which leaves a maximal vertex unchanged). -/
def literalFlipFlow {V : Type*} [DecidableEq V] {D : Digraph V} (P : Polycell D) (k : ℕ)
    (Q : P.Tiling) (x : V) (u v : V) : ℤ :=
  if (u, v) ∈ P.edges then
    if u = x then 1 - (k : ℤ) else if v = x then 1 else P.tilingFlow k Q u v
  else 0

/-- **Formalization Note #1 disproof (`potential1.tex:444-450`)**: at the flippable center vertex
`(1, 1)` of `square2x2VertTiling`, the literal formula `literalFlipFlow` equals
`tilingFlow 4 square2x2VertTiling` (a no-op), rather than the flipped tiling `square2x2HorizTiling`
(where `(1, 0) → (1, 1)` becomes `-3`, not `1`). -/
theorem square2x2_literalFlipFlow_counterexample :
    let ν₀ : square2x2Polyomino.boundaryVertices := ⟨(0, 0), sq_bverts_mem.mpr (by simp)⟩
    let x₁₁ : square2x2Polyomino.vertices := ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩
    (∃ hx : square2x2Polyomino.IsFlippableVertex square2x2_isConnected ν₀ 4 square2x2VertTiling x₁₁,
      square2x2Polyomino.flipTiling dominoGridDigraph_isOriented square2x2_isKRegular
        square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected ν₀
        square2x2VertTiling x₁₁ hx = square2x2HorizTiling) ∧
    literalFlipFlow square2x2Polyomino 4 square2x2VertTiling (1, 1) =
      square2x2Polyomino.tilingFlow 4 square2x2VertTiling ∧
    literalFlipFlow square2x2Polyomino 4 square2x2VertTiling (1, 1) ≠
      square2x2Polyomino.tilingFlow 4 square2x2HorizTiling := by
  intro ν₀ x₁₁
  have hflip := square2x2_flip_vert_eq_horiz ν₀
  have heq : literalFlipFlow square2x2Polyomino 4 square2x2VertTiling (1, 1) =
      square2x2Polyomino.tilingFlow 4 square2x2VertTiling := by
    funext u v
    by_cases huv : (u, v) ∈ square2x2Polyomino.edges
    · have h1 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2VertTiling
        (e := ((1, 1), (0, 1))) (by rw [sq_vert_tilingEdges]; simp)
      have h2 := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2VertTiling
        (e := ((1, 1), (2, 1))) (by rw [sq_vert_tilingEdges]; simp)
      have h3 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2VertTiling
        (e := ((1, 0), (1, 1))) (sq_edges_mem.mpr (by simp)) (by rw [sq_vert_tilingEdges]; simp)
      have h4 := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2VertTiling
        (e := ((1, 2), (1, 1))) (sq_edges_mem.mpr (by simp)) (by rw [sq_vert_tilingEdges]; simp)
      dsimp only at h1 h2 h3 h4
      simp only [literalFlipFlow, huv, ↓reduceIte]
      rcases sq_edges_mem.mp huv with h | h | h | h | h | h | h | h | h | h | h | h <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [h1, h2, h3, h4])
    · simp only [literalFlipFlow, huv, ↓reduceIte]
      exact (square2x2Polyomino.tilingFlow_of_not_mem_edges 4 square2x2VertTiling huv).symm
  refine ⟨hflip, heq, fun hne ↦ ?_⟩
  exact square2x2VertTiling_ne_horiz
    (square2x2Polyomino.tilingFlow_injective dominoGridDigraph_isOriented square2x2_isKRegular
      square2x2_isContractible square2x2_uniqueTileEdge (heq.symm.trans hne))

/-! ### Note #3: Literal min-height / incoming-edge peeling in Algorithm 1 -/

private lemma circuitWalkHeight_of_grad {V : Type*} [DecidableEq V] {D : Digraph V}
    (c : DirectedCircuit D) (tens : V × V → ℤ) (φ : V → ℤ)
    (hgrad : ∀ e ∈ c.edges, tens e = φ e.2 - φ e.1)
    {v u : V} (hv_in : v ∈ c.vertices) (hu_in : u ∈ c.vertices) {hv : ℤ} (hv_eq : hv = φ v) :
    Polycell.circuitWalkHeight c tens v hv u = φ u := by
  rw [Polycell.circuitWalkHeight_def]
  dsimp only
  set i₀ := c.verts.idxOf v
  set i₁ := c.verts.idxOf u
  set n := c.verts.length
  set steps := if i₀ ≤ i₁ then i₁ - i₀ else n + i₁ - i₀
  have hv_mem : v ∈ c.verts := (c.mem_vertices_iff).mp hv_in
  have hu_mem : u ∈ c.verts := (c.mem_vertices_iff).mp hu_in
  have hi₀ : i₀ < n := List.idxOf_lt_length_of_mem hv_mem
  have hi₁ : i₁ < n := List.idxOf_lt_length_of_mem hu_mem
  have hget₀ : c.verts[i₀]'hi₀ = v := List.getElem_idxOf hi₀
  have hget₁ : c.verts[i₁]'hi₁ = u := List.getElem_idxOf hi₁
  let g : ℕ → ℤ := fun r ↦ φ (c.verts[(i₀ + r) % n]'(Nat.mod_lt _ c.length_pos))
  have hsum : ∑ r ∈ Finset.range steps,
      tens (c.verts[(i₀ + r) % n]'(Nat.mod_lt _ c.length_pos),
        c.verts[(i₀ + r + 1) % n]'(Nat.mod_lt _ c.length_pos)) =
      ∑ r ∈ Finset.range steps, (g (r + 1) - g r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let idx : Fin n := ⟨(i₀ + r) % n, Nat.mod_lt _ c.length_pos⟩
    have hmod : (idx.1 + 1) % c.verts.length = (i₀ + r + 1) % n := by
      dsimp [idx]; rw [Nat.add_mod ((i₀ + r) % n) 1 n, Nat.mod_mod, ← Nat.add_mod]
    have he : (c.verts[idx], c.verts[(i₀ + r + 1) % n]'(Nat.mod_lt _ c.length_pos)) ∈
        c.edges := by refine (c.mem_edges_iff).mpr ⟨idx, ?_⟩; simp only [hmod]
    exact hgrad _ he
  rw [hsum, Finset.sum_range_sub g steps]
  have hg0 : g 0 = φ v := by
    dsimp [g]; have h0 : i₀ % n = i₀ := Nat.mod_eq_of_lt hi₀
    rw [← hget₀]; simp only [h0]
  have hgs : g steps = φ u := by
    dsimp [g]
    have hs : (i₀ + steps) % n = i₁ := by
      dsimp [steps]; split_ifs with hle
      · rw [show i₀ + (i₁ - i₀) = i₁ by omega, Nat.mod_eq_of_lt hi₁]
      · rw [show i₀ + (n + i₁ - i₀) = n + i₁ by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi₁]
    rw [← hget₁]; simp only [hs]
  rw [hg0, hgs, hv_eq]; ring

private lemma sq_peel_vert_mem_c {i j : ℤ} {v : ℤ × ℤ} :
    v ∈ (dominoSquareCell i j).vertices ↔
      v = (i, j) ∨ v = (i + 1, j) ∨ v = (i + 1, j + 1) ∨ v = (i, j + 1) := by
  rw [DirectedCircuit.mem_vertices_iff, dominoSquareCell_verts_def]
  (split_ifs <;> simp [List.mem_cons]); tauto

private lemma sq_cell_inj {i₁ j₁ i₂ j₂ : ℤ}
    (h : dominoSquareCell i₁ j₁ = dominoSquareCell i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (@dominoSquareCell_injective (i₁, j₁) (i₂, j₂) h)

private lemma sq_peel_step_case (s₀ : Polycell.PeelState dominoGridDigraph)
    (v₀ v₁ : ℤ × ℤ) (S₀ S₁ : Finset (DirectedCircuit dominoGridDigraph))
    (hpart : s₀.rem = S₀ ∪ S₁) (hdisj : Disjoint S₀ S₁)
    (hrv₀ : s₀.rem.filter (fun c ↦ v₀ ∈ c.vertices) = S₀)
    (hS₀_sub : S₀ ⊆ square2x2Polyomino.cells) (hS₁_sub : S₁ ⊆ square2x2Polyomino.cells)
    (h11_mem : (1, 1) ∈ S₀.biUnion DirectedCircuit.vertices)
    (hv₀_b : v₀ ∈ square2x2Polyomino.boundaryVertices) (hv₀_in : ∀ c ∈ S₀, v₀ ∈ c.vertices)
    (hgrad₀ : ∀ c ∈ S₀, ∀ e ∈ c.edges,
      (if e.2 = v₀ then (-3 : ℤ) else 1) = sqHeightPot 2 e.2 - sqHeightPot 2 e.1)
    (hv₁_b : v₁ ∈ square2x2Polyomino.boundaryVertices) (hv₁_in : ∀ c ∈ S₁, v₁ ∈ c.vertices)
    (hS₁_ne : S₁.Nonempty)
    (hv₁_min : ∀ c ∈ S₁, ∀ u ∈ c.vertices,
      sqHeightPot 2 v₁ ≤ sqHeightPot 2 u ∧ (sqHeightPot 2 u = sqHeightPot 2 v₁ → u = v₁))
    (htens_final : ∀ e ∈ square2x2Polyomino.edges,
      (if e ∈ S₁.biUnion DirectedCircuit.edges then
         if e.2 = v₁ then (-3 : ℤ) else 1
       else if e ∈ S₀.biUnion DirectedCircuit.edges then
         if e.2 = v₀ then (-3 : ℤ) else 1
       else if e ∈ square2x2Polyomino.boundary then 1 else 0) =
         square2x2Polyomino.tilingFlow 4 square2x2VertTiling e.1 e.2)
    (hknown : s₀.known = square2x2Polyomino.boundaryVertices)
    (hh : ∀ v ∈ square2x2Polyomino.boundaryVertices, s₀.height v = sqHeightPot 2 v)
    (htens : ∀ e, s₀.tension e = if e ∈ square2x2Polyomino.boundary then 1 else 0)
    (hcand : (s₀.known ∩ s₀.rem.biUnion DirectedCircuit.vertices).Nonempty)
    (hv₀ : (Finset.exists_min_image (s₀.known ∩ s₀.rem.biUnion DirectedCircuit.vertices)
      s₀.height hcand).choose = v₀) :
    (Polycell.peelMinimalLoop 4 (Polycell.peelMinimalStep 4 s₀)).rem = ∅ ∧
      ∀ e, (Polycell.peelMinimalLoop 4 (Polycell.peelMinimalStep 4 s₀)).tension e =
        square2x2Polyomino.tilingFlow 4 square2x2VertTiling e.1 e.2 := by
  set s₁ := Polycell.peelMinimalStep 4 s₀
  have hsdiff : s₀.rem \ S₀ = S₁ := by
    rw [hpart]; exact Finset.union_sdiff_cancel_left hdisj
  have hs₁_eq : s₁ = {
      rem := S₁,
      known := s₀.known ∪ S₀.biUnion DirectedCircuit.vertices,
      height := fun u ↦ if hu : u ∈ S₀.biUnion DirectedCircuit.vertices ∧ u ∉ s₀.known then
        Polycell.circuitWalkHeight (mem_biUnion.mp hu.1).choose
          (fun e ↦ if e ∈ S₀.biUnion DirectedCircuit.edges then
            if e.2 = v₀ then -3 else 1 else s₀.tension e)
          v₀ (s₀.height v₀) u
        else s₀.height u,
      tension := fun e ↦ if e ∈ S₀.biUnion DirectedCircuit.edges then
        if e.2 = v₀ then -3 else 1 else s₀.tension e } := by
    dsimp only [s₁]; rw [Polycell.peelMinimalStep_def]; simp only [hcand, ↓reduceDIte, hv₀]
    simp only [hrv₀, hsdiff]; norm_num
  have hs₁_rem : s₁.rem = S₁ := by rw [hs₁_eq]
  have hs₁_bknown : square2x2Polyomino.boundaryVertices ⊆ s₁.known := by
    intro u hu; rw [hs₁_eq]; exact mem_union_left _ (hknown ▸ hu)
  have h11_h : s₁.height (1, 1) = 2 := by
    rw [hs₁_eq]; dsimp only
    have hcond : (1, 1) ∈ S₀.biUnion DirectedCircuit.vertices ∧ (1, 1) ∉ s₀.known := by
      refine ⟨h11_mem, ?_⟩; rw [hknown, sq_bverts_mem]; simp
    simp only [hcond]
    set c := (mem_biUnion.mp hcond.1).choose
    have hc_mem : c ∈ S₀ := (mem_biUnion.mp hcond.1).choose_spec.1
    have hgrad : ∀ e ∈ c.edges,
        (if e ∈ S₀.biUnion DirectedCircuit.edges then
          if e.2 = v₀ then (-3 : ℤ) else 1 else s₀.tension e) =
          sqHeightPot 2 e.2 - sqHeightPot 2 e.1 := fun e he ↦ by
      have hbiu : e ∈ S₀.biUnion DirectedCircuit.edges := mem_biUnion.mpr ⟨c, hc_mem, he⟩
      simp only [hbiu, ↓reduceIte]
      exact hgrad₀ c hc_mem e he
    exact (circuitWalkHeight_of_grad c _ (sqHeightPot 2) hgrad
      (hv₀_in c hc_mem) (mem_biUnion.mp hcond.1).choose_spec.2 (hh v₀ hv₀_b)).trans
      (by simp [sqHeightPot])
  have hs₁_h : ∀ v ∈ square2x2Polyomino.vertices, s₁.height v = sqHeightPot 2 v := by
    intro v hv
    by_cases hv11 : v = (1, 1)
    · rw [hv11, h11_h]; simp [sqHeightPot]
    · have hvb : v ∈ square2x2Polyomino.boundaryVertices := by
        rw [square2x2_mem_vertices] at hv; rw [sq_bverts_mem]
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hv11 | simp
      rw [hs₁_eq]; dsimp only
      have hnot : ¬ (v ∈ S₀.biUnion DirectedCircuit.vertices ∧ v ∉ s₀.known) :=
        fun ⟨_, hnk⟩ ↦ hnk (hknown ▸ hvb)
      simp only [hnot, ↓reduceDIte]
      exact hh v hvb
  have hcand₁ : (s₁.known ∩ s₁.rem.biUnion DirectedCircuit.vertices).Nonempty := by
    obtain ⟨c₁, hc₁⟩ := hS₁_ne
    exact ⟨v₁, mem_inter.mpr ⟨hs₁_bknown hv₁_b,
      by rw [hs₁_rem]; exact mem_biUnion.mpr ⟨c₁, hc₁, hv₁_in c₁ hc₁⟩⟩⟩
  have hv₁ : (Finset.exists_min_image (s₁.known ∩ s₁.rem.biUnion DirectedCircuit.vertices)
      s₁.height hcand₁).choose = v₁ := by
    set cand₁ := s₁.known ∩ s₁.rem.biUnion DirectedCircuit.vertices
    have hspec := (Finset.exists_min_image cand₁ s₁.height hcand₁).choose_spec
    obtain ⟨c₁, hc₁⟩ := hS₁_ne
    have hv₁_cand : v₁ ∈ cand₁ := mem_inter.mpr ⟨hs₁_bknown hv₁_b,
      by rw [hs₁_rem]; exact mem_biUnion.mpr ⟨c₁, hc₁, hv₁_in c₁ hc₁⟩⟩
    have hle' := hspec.2 v₁ hv₁_cand
    have hmem_rem := (mem_inter.mp hspec.1).2
    rw [hs₁_rem] at hmem_rem
    obtain ⟨c, hc_mem, hvc⟩ := mem_biUnion.mp hmem_rem
    have hvc_P : _ ∈ square2x2Polyomino.vertices :=
      (square2x2Polyomino.mem_vertices_iff).mpr ⟨c, hS₁_sub hc_mem, hvc⟩
    have hv₁_P : v₁ ∈ square2x2Polyomino.vertices :=
      square2x2Polyomino.boundaryVertices_subset_vertices hv₁_b
    rw [hs₁_h _ hvc_P, hs₁_h _ hv₁_P] at hle'
    have hmin := hv₁_min c hc_mem _ hvc
    exact hmin.2 (le_antisymm hle' hmin.1)
  set s₂ := Polycell.peelMinimalStep 4 s₁
  have hrv₁ : s₁.rem.filter (fun c ↦ v₁ ∈ c.vertices) = S₁ := by
    rw [hs₁_rem]; ext c; simp only [mem_filter]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hv₁_in c h⟩⟩
  have hs₂_rem : s₂.rem = ∅ := by
    dsimp only [s₂]; rw [Polycell.peelMinimalStep_def]; simp only [hcand₁, ↓reduceDIte, hv₁]
    rw [hrv₁, hs₁_rem, sdiff_self]; rfl
  have hcand₂ : ¬ (s₂.known ∩ s₂.rem.biUnion DirectedCircuit.vertices).Nonempty := by
    rw [hs₂_rem]; simp
  have hloop : Polycell.peelMinimalLoop 4 s₁ = s₂ := by
    rw [Polycell.peelMinimalLoop_eq]; simp only [hcand₁, ↓reduceIte]
    change Polycell.peelMinimalLoop 4 s₂ = s₂
    rw [Polycell.peelMinimalLoop_eq]; simp only [hcand₂, ↓reduceIte]
  rw [hloop]
  refine ⟨hs₂_rem, fun e ↦ ?_⟩
  dsimp only [s₂]; rw [Polycell.peelMinimalStep_def]; simp only [hcand₁, ↓reduceDIte, hv₁]
  rw [hrv₁, hs₁_eq]; dsimp only
  by_cases heP : e ∈ square2x2Polyomino.edges
  · rw [← htens_final e heP, htens e]
    split_ifs <;> rfl
  · have hnb : e ∉ square2x2Polyomino.boundary :=
      fun h ↦ heP (square2x2Polyomino.boundary_subset_edges h)
    have hnot1 : e ∉ S₁.biUnion DirectedCircuit.edges := by
      intro hm; obtain ⟨c, hc, hec⟩ := mem_biUnion.mp hm
      exact heP ((square2x2Polyomino.mem_edges_iff).mpr ⟨c, hS₁_sub hc, hec⟩)
    have hnot0 : e ∉ S₀.biUnion DirectedCircuit.edges := by
      intro hm; obtain ⟨c, hc, hec⟩ := mem_biUnion.mp hm
      exact heP ((square2x2Polyomino.mem_edges_iff).mpr ⟨c, hS₀_sub hc, hec⟩)
    simp only [hnot1, hnot0, htens e, hnb, ↓reduceIte]
    exact (square2x2Polyomino.tilingFlow_of_not_mem_edges 4 square2x2VertTiling heP).symm

/-- **Formalization Note #3 disproof (`potential1.tex:632-638`)**: executing the literal
min-height / incoming-edge peeling loop (`Polycell.peelMinimalTiling`) on `square2x2Polyomino`
with root `ν₀ = (0, 0)` terminates with `rem = ∅` and produces the tension of
`square2x2VertTiling`, which is NOT a maximal tiling (`square2x2HorizTiling ≠ square2x2VertTiling`
is the unique maximal tiling of `square2x2Polyomino`). -/
theorem square2x2_peelMinimalTiling_counterexample :
    let ν₀ : square2x2Polyomino.boundaryVertices := ⟨(0, 0), sq_bverts_mem.mpr (by simp)⟩
    let s := square2x2Polyomino.peelMinimalTiling square2x2_isFull ν₀ 4
    s.rem = ∅ ∧
      (∀ u v : ℤ × ℤ, s.tension (u, v) = square2x2Polyomino.tilingFlow 4 square2x2VertTiling u v) ∧
      ¬ square2x2Polyomino.IsMaximalTiling square2x2_isConnected ν₀ 4 square2x2VertTiling ∧
      square2x2Polyomino.IsMaximalTiling square2x2_isConnected ν₀ 4 square2x2HorizTiling ∧
      square2x2HorizTiling ≠ square2x2VertTiling := by
  intro ν₀ s
  set s₀ := square2x2Polyomino.peelInit square2x2_isFull ν₀
  have hrem : s₀.rem = {dominoSquareCell 0 0, dominoSquareCell 1 0,
      dominoSquareCell 0 1, dominoSquareCell 1 1} := by
    dsimp only [s₀]; rw [Polycell.peelInit_def]
    ext c; simp only [mem_insert, mem_singleton, sq_cells_mem]
  have hknown : s₀.known = square2x2Polyomino.boundaryVertices := by
    dsimp only [s₀]; rw [Polycell.peelInit_def]
  have hh : ∀ v ∈ square2x2Polyomino.boundaryVertices, s₀.height v = sqHeightPot 2 v := by
    intro v hv; dsimp only [s₀]; rw [Polycell.peelInit_def]; dsimp only
    simp only [hv, ↓reduceDIte]
    rw [square2x2Polyomino.boundaryHeight_eq_heightFn dominoGridDigraph_isOriented
      square2x2_isKRegular square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected
      square2x2_isFull ν₀ square2x2VertTiling ⟨v, hv⟩,
      sq_heightFn_vert ν₀ rfl (square2x2Polyomino.boundaryToVertex ⟨v, hv⟩),
      square2x2Polyomino.boundaryToVertex_val]
  have htens : ∀ e, s₀.tension e = if e ∈ square2x2Polyomino.boundary then 1 else 0 := by
    intro e; dsimp only [s₀]; rw [Polycell.peelInit_def]
  have hcand : (s₀.known ∩ s₀.rem.biUnion DirectedCircuit.vertices).Nonempty :=
    ⟨(0, 1), mem_inter.mpr ⟨by rw [hknown]; exact sq_bverts_mem.mpr (by simp),
      mem_biUnion.mpr ⟨dominoSquareCell 0 0, by rw [hrem]; simp,
        sq_peel_vert_mem_c.mpr (by simp)⟩⟩⟩
  set v₀ := (Finset.exists_min_image (s₀.known ∩ s₀.rem.biUnion DirectedCircuit.vertices)
    s₀.height hcand).choose
  have hv₀_spec := (Finset.exists_min_image (s₀.known ∩ s₀.rem.biUnion DirectedCircuit.vertices)
    s₀.height hcand).choose_spec
  have hv₀_or : v₀ = (0, 1) ∨ v₀ = (2, 1) := by
    have h01_cand : (0, 1) ∈ s₀.known ∩ s₀.rem.biUnion DirectedCircuit.vertices :=
      mem_inter.mpr ⟨by rw [hknown]; exact sq_bverts_mem.mpr (by simp),
        mem_biUnion.mpr ⟨dominoSquareCell 0 0, by rw [hrem]; simp,
          sq_peel_vert_mem_c.mpr (by simp)⟩⟩
    have hle := hv₀_spec.2 (0, 1) h01_cand
    have hv₀_b : v₀ ∈ square2x2Polyomino.boundaryVertices := hknown ▸ (mem_inter.mp hv₀_spec.1).1
    rw [hh v₀ hv₀_b, hh (0, 1) (sq_bverts_mem.mpr (by simp))] at hle
    rcases sq_bverts_mem.mp hv₀_b with h | h | h | h | h | h | h | h <;> rw [h] at hle ⊢ <;>
      first | (left; rfl) | (right; rfl) | simp [sqHeightPot] at hle
  have hloop_eq : s = Polycell.peelMinimalLoop 4 (Polycell.peelMinimalStep 4 s₀) := by
    dsimp only [s]; rw [Polycell.peelMinimalTiling_def]
    change Polycell.peelMinimalLoop 4 s₀ = _
    rw [Polycell.peelMinimalLoop_eq]; simp only [hcand, ↓reduceIte]
  have hpeel : s.rem = ∅ ∧
      ∀ u v : ℤ × ℤ, s.tension (u, v) =
        square2x2Polyomino.tilingFlow 4 square2x2VertTiling u v := by
    rw [hloop_eq]
    have htf {a b : ℤ × ℤ} (hmem : (a, b) ∈ square2x2Polyomino.edges) :
        square2x2Polyomino.tilingFlow 4 square2x2VertTiling a b =
          if (a, b) = ((1, 1), (0, 1)) ∨ (a, b) = ((1, 1), (2, 1)) then -3 else 1 := by
      split_ifs with h1
      · have h := square2x2Polyomino.tilingFlow_of_mem_tilingEdges 4 square2x2VertTiling
          (e := (a, b)) (by
            rw [sq_vert_tilingEdges]
            rcases h1 with h1 | h1 <;> rw [h1] <;> simp)
        dsimp only at h; omega
      · have h := square2x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 square2x2VertTiling
          (e := (a, b)) hmem (fun hm ↦ h1 (by
            rw [sq_vert_tilingEdges, mem_insert, mem_singleton] at hm; exact hm))
        dsimp only at h; omega
    rcases hv₀_or with hv₀ | hv₀
    · refine (fun h ↦ ⟨h.1, fun u v ↦ h.2 (u, v)⟩)
        (sq_peel_step_case s₀ (0, 1) (2, 1)
          {dominoSquareCell 0 0, dominoSquareCell 0 1}
          {dominoSquareCell 1 0, dominoSquareCell 1 1} ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          hknown hh htens hcand hv₀)
      · rw [hrem]; ext c; simp only [mem_union, mem_insert, mem_singleton]; tauto
      · rw [Finset.disjoint_left]; intro c h1 h2
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
          exact absurd (sq_cell_inj h2) (by decide)
      · ext c; simp only [mem_filter, hrem, mem_insert, mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hvc⟩ <;>
            first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; rw [sq_peel_vert_mem_c] at hvc; simp at hvc)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, sq_peel_vert_mem_c.mpr (by simp)⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), sq_peel_vert_mem_c.mpr (by simp)⟩
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_cells_mem.mpr (by simp)
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_cells_mem.mpr (by simp)
      · exact mem_biUnion.mpr ⟨dominoSquareCell 0 0, mem_insert_self _ _,
          sq_peel_vert_mem_c.mpr (by simp)⟩
      · exact sq_bverts_mem.mpr (by simp)
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_peel_vert_mem_c.mpr (by simp)
      · intro c hc e he; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · rw [sq_c00_e] at he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> simp [sqHeightPot]
        · rw [sq_c01_e] at he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> simp [sqHeightPot]
      · exact sq_bverts_mem.mpr (by simp)
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_peel_vert_mem_c.mpr (by simp)
      · exact ⟨dominoSquareCell 1 0, mem_insert_self _ _⟩
      · intro c hc u hu; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> rw [sq_peel_vert_mem_c] at hu <;>
          rcases hu with rfl | rfl | rfl | rfl <;> simp [sqHeightPot]
      · intro e he; rw [htf he]
        rcases sq_edges_mem.mp he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
          simp [mem_insert, mem_singleton, sq_c00_e, sq_c10_e, sq_c01_e, sq_c11_e]
    · refine (fun h ↦ ⟨h.1, fun u v ↦ h.2 (u, v)⟩)
        (sq_peel_step_case s₀ (2, 1) (0, 1)
          {dominoSquareCell 1 0, dominoSquareCell 1 1}
          {dominoSquareCell 0 0, dominoSquareCell 0 1} ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          hknown hh htens hcand hv₀)
      · rw [hrem]; ext c; simp only [mem_union, mem_insert, mem_singleton]; tauto
      · rw [Finset.disjoint_left]; intro c h1 h2
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
          exact absurd (sq_cell_inj h2) (by decide)
      · ext c; simp only [mem_filter, hrem, mem_insert, mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hvc⟩ <;>
            first | exact Or.inl rfl | exact Or.inr rfl |
              (exfalso; rw [sq_peel_vert_mem_c] at hvc; simp at hvc)
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), sq_peel_vert_mem_c.mpr (by simp)⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), sq_peel_vert_mem_c.mpr (by simp)⟩
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_cells_mem.mpr (by simp)
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_cells_mem.mpr (by simp)
      · exact mem_biUnion.mpr ⟨dominoSquareCell 1 0, mem_insert_self _ _,
          sq_peel_vert_mem_c.mpr (by simp)⟩
      · exact sq_bverts_mem.mpr (by simp)
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_peel_vert_mem_c.mpr (by simp)
      · intro c hc e he; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · rw [sq_c10_e] at he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> simp [sqHeightPot]
        · rw [sq_c11_e] at he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> simp [sqHeightPot]
      · exact sq_bverts_mem.mpr (by simp)
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact sq_peel_vert_mem_c.mpr (by simp)
      · exact ⟨dominoSquareCell 0 0, mem_insert_self _ _⟩
      · intro c hc u hu; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> rw [sq_peel_vert_mem_c] at hu <;>
          rcases hu with rfl | rfl | rfl | rfl <;> simp [sqHeightPot]
      · intro e he; rw [htf he]
        rcases sq_edges_mem.mp he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
          simp [mem_insert, mem_singleton, sq_c00_e, sq_c10_e, sq_c01_e, sq_c11_e]
  obtain ⟨hx11, _⟩ := square2x2_flip_vert_eq_horiz ν₀
  have hnotmax : ¬ square2x2Polyomino.IsMaximalTiling square2x2_isConnected ν₀ 4
      square2x2VertTiling :=
    fun hm ↦ (Polycell.isMaximalTiling_def _ _ _ _ _).mp hm _ hx11
  have hmaxH : square2x2Polyomino.IsMaximalTiling square2x2_isConnected ν₀ 4
      square2x2HorizTiling := by
    rw [Polycell.isMaximalTiling_def]
    intro x hxf
    obtain ⟨hxB, hloc⟩ := (square2x2Polyomino.isFlippableVertex_def _ _ _ _ _).mp hxf
    have hx11_eq : x.1 = (1, 1) := by
      rcases square2x2_mem_vertices.mp x.2 with h | h | h | h | h | h | h | h | h
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact h
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
      · exact absurd (h ▸ sq_bverts_mem.mpr (by simp)) hxB
    have hadj : square2x2Polyomino.undirectedGraph.Adj x
        ⟨(1, 0), square2x2_mem_vertices.mpr (by simp)⟩ :=
      (square2x2Polyomino.undirectedGraph_adj _ _).mpr
        ⟨fun h ↦ by have hv := congrArg Subtype.val h; simp [hx11_eq] at hv,
          Or.inr (sq_edges_mem.mpr (by simp [hx11_eq]))⟩
    have hlt := ((square2x2Polyomino.isLocalMaxVertex_def _ _ _ _ _).mp hloc) _ hadj
    rw [sq_heightFn_horiz ν₀ rfl, sq_heightFn_horiz ν₀ rfl] at hlt
    simp [hx11_eq, sqHeightPot] at hlt
  exact ⟨hpeel.1, hpeel.2, hnotmax, hmaxH, square2x2VertTiling_ne_horiz.symm⟩

/-! ### Note #6: Literal single-root Edge Firing Game vs freezing `∂P` -/

/-- **Formalization Note #6 disproof (`potential1.tex:766-791`)**: if only the single
distinguished vertex `ν₀ = (0, 0)` is frozen in the Edge Firing Game on
`square2x2Polyomino.undirectedGraph`, then `(1, 0) ≠ ν₀` is a sink of `π(square2x2HorizTiling)`
whose EFG step produces an orientation `O'` not in
`Set.range (square2x2Polyomino.tilingOrientation square2x2_isConnected ν₀ 4)` (reversing the
boundary edge `((0, 0), (1, 0))`). -/
theorem square2x2_efg_single_root_counterexample :
    let ν₀ : square2x2Polyomino.boundaryVertices := ⟨(0, 0), sq_bverts_mem.mpr (by simp)⟩
    let ν' : square2x2Polyomino.vertices := square2x2Polyomino.boundaryToVertex ν₀
    let x₁₀ : square2x2Polyomino.vertices := ⟨(1, 0), square2x2_mem_vertices.mpr (by simp)⟩
    let O := square2x2Polyomino.tilingOrientation square2x2_isConnected ν₀ 4 square2x2HorizTiling
    let O' := Polycell.efgFire O x₁₀
    square2x2Polyomino.efgStep {ν'} O O' ∧
      O'.Adj x₁₀ ν' ∧
      ∀ Q : square2x2Polyomino.Tiling,
        square2x2Polyomino.tilingOrientation square2x2_isConnected ν₀ 4 Q ≠ O' := by
  intro ν₀ ν' x₁₀ O O'
  have hne : x₁₀ ≠ ν' := by
    intro h; have h1 := congrArg Subtype.val h
    rw [square2x2Polyomino.boundaryToVertex_val] at h1; simp [x₁₀, ν₀] at h1
  have hsink : square2x2Polyomino.IsEfgSink O x₁₀ := by
    rw [Polycell.isEfgSink_def]; intro y hadj
    rw [Polycell.tilingOrientation_adj]; refine ⟨hadj.symm, ?_⟩
    rw [sq_heightFn_horiz ν₀ rfl, sq_heightFn_horiz ν₀ rfl]
    rcases ((square2x2Polyomino.undirectedGraph_adj x₁₀ y).mp hadj).2 with hxy | hyx
    · rcases sq_edges_mem.mp hxy with h | h | h | h | h | h | h | h | h | h | h | h <;>
        (have hf := congrArg Prod.fst h; have hs := congrArg Prod.snd h;
         dsimp only [x₁₀] at hf hs ⊢;
         first | (exfalso; simp only [Prod.mk.injEq] at hf; omega) | (rw [hs]; simp [sqHeightPot]))
    · rcases sq_edges_mem.mp hyx with h | h | h | h | h | h | h | h | h | h | h | h <;>
        (have hf := congrArg Prod.fst h; have hs := congrArg Prod.snd h;
         dsimp only [x₁₀] at hf hs ⊢;
         first | (exfalso; simp only [Prod.mk.injEq] at hs; omega) | (rw [hf]; simp [sqHeightPot]))
  have hadj01 : square2x2Polyomino.undirectedGraph.Adj ν' x₁₀ :=
    (square2x2Polyomino.undirectedGraph_adj _ _).mpr ⟨hne.symm, Or.inl (by
      rw [square2x2Polyomino.boundaryToVertex_val]; exact sq_edges_mem.mpr (by simp [ν₀, x₁₀]))⟩
  have hO' : O'.Adj x₁₀ ν' := by
    dsimp only [O']; rw [Polycell.efgFire_adj]; left
    refine ⟨Or.inl rfl, ((square2x2Polyomino.isEfgSink_def _ _).mp hsink) ν' hadj01.symm⟩
  refine ⟨(square2x2Polyomino.efgStep_def _ _ _).mpr ⟨x₁₀, hne, hsink, rfl⟩, hO', fun Q hQ ↦ ?_⟩
  have hQ_adj : (square2x2Polyomino.tilingOrientation square2x2_isConnected ν₀ 4 Q).Adj x₁₀ ν' :=
    hQ.symm ▸ hO'
  rw [Polycell.tilingOrientation_adj] at hQ_adj
  have hdiff := square2x2Polyomino.heightFn_edge dominoGridDigraph_isOriented square2x2_isKRegular
    square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected ν₀ Q
    (u := ν') (v := x₁₀) (by
      rw [square2x2Polyomino.boundaryToVertex_val]; exact sq_edges_mem.mpr (by simp [ν₀, x₁₀]))
  have hbd := square2x2Polyomino.tilingFlow_of_mem_boundary 4 Q
    (sq_bdry_mem (e := ((0, 0), (1, 0))).mpr (by simp))
  have hv1 : ν'.1 = (0, 0) := square2x2Polyomino.boundaryToVertex_val ν₀
  dsimp only [x₁₀] at hdiff hQ_adj hbd
  rw [hv1] at hdiff
  omega

end

end Papers.arxiv_2101_08347
