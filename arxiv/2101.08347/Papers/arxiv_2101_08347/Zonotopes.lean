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

public import Papers.arxiv_2101_08347.Applications
public import Papers.arxiv_2101_08347.PlanarComplexes
public import PaperLib.Geometry.Convex.ConstrainedZonotope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Tilings with Height Functions: Codimension-One Rhombus Zonotopes

Completes Section 4.2 of Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height
Functions"* (`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003), `potential1.tex:848-931`:

- `rhombusCenteredZonotope`, `rhombusZonotope_eq_centeredZonotope_toSet`,
  `convex_rhombusZonotope`, `isCompact_rhombusZonotope`, `rhombusZonotope_eq_translate_zonotope`:
  canonical `Convex.CenteredZonotope` and `Convex.zonotope` representations proving convexity and
  compactness of `Z_{d,d}^α`.
- `rhombusArcEquivZonotopeIndex`: bijection between directed arcs of `rhombusGridDigraph d`
  (`2 ≤ d`) and integer-translated codimension-one zonotope indices `(x, α)`.
- `rhombusPolycell`, `rhombusPolycell_isKRegular`, `card_rhombusPolycell_tile_eq_factorial`,
  `rhombusPolycell_uniqueTileEdge`, `hexagonRhombusPolycell_eq_rhombusPolycell`.
- Universal Section 4.2 repaired contractibility theorem
  `rhombusPolycell_isContractible_of_hasBalancedBoundary` (`2 ≤ d`, arbitrary finite `S`) and
  general Section 3 corollaries (`rhombusPolycell_unique_tmax`,
  `rhombusPolycell_connected_and_distribLattice`,
  `rhombusPolycell_peelMaximalTiling_decides_tilability`) with non-vacuity witnesses in `d = 2`
  (`hexagonRhombusPolycell_connected_and_distribLattice`) and `d = 3`
  (`rhombusCube3D`, `rhombusCube3D_isContractible`, `rhombusCube3D_connected_and_distribLattice`).
-/

namespace Papers.arxiv_2101_08347

open Finset
open scoped Pointwise

public section

/-- The codimension-one zonotope `Z_{d,d}^α` represented as a `Convex.CenteredZonotope` in
`EuclideanSpace ℝ (Fin d)` (`potential1.tex:855-861`). -/
noncomputable def rhombusCenteredZonotope (d : ℕ) (α : Fin (d + 1)) :
    Convex.CenteredZonotope (Fin d) (Fin (d + 1)) where
  center := 0
  gen := Matrix.of fun i j ↦ if j = α then 0 else rhombusBasisVec d j i

/-- `rhombusZonotope d α` equals `(rhombusCenteredZonotope d α).toSet`. -/
theorem rhombusZonotope_eq_centeredZonotope_toSet (d : ℕ) (α : Fin (d + 1)) :
    rhombusZonotope d α = (rhombusCenteredZonotope d α).toSet := by
  ext x
  rw [rhombusZonotope_def, Convex.CenteredZonotope.mem_toSet_iff]
  simp only [rhombusCenteredZonotope, zero_add, Convex.mem_unitBox_iff]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam, fun j ↦ abs_le.mpr (hlam j), ?_⟩
    ext i
    change ((WithLp.toLp 2 (Matrix.mulVec
        (Matrix.of (fun i j ↦ if j = α then 0 else rhombusBasisVec d j i)) lam)) i) =
      (∑ j ∈ Finset.univ.erase α, lam j • rhombusBasisVec d j) i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum : ∀ s : Finset (Fin (d + 1)),
        (∑ j ∈ s, lam j • rhombusBasisVec d j) i = ∑ j ∈ s, lam j * rhombusBasisVec d j i := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ α := (Finset.mem_erase.mp hj).1
    simp [hne, mul_comm]
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, fun j ↦ abs_le.mp (hβ j), ?_⟩
    ext i
    change ((WithLp.toLp 2 (Matrix.mulVec
        (Matrix.of (fun i j ↦ if j = α then 0 else rhombusBasisVec d j i)) β)) i) =
      (∑ j ∈ Finset.univ.erase α, β j • rhombusBasisVec d j) i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum : ∀ s : Finset (Fin (d + 1)),
        (∑ j ∈ s, β j • rhombusBasisVec d j) i = ∑ j ∈ s, β j * rhombusBasisVec d j i := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ α := (Finset.mem_erase.mp hj).1
    simp [hne, mul_comm]

/-- Every codimension-one zonotope `rhombusZonotope d α` is convex. -/
theorem convex_rhombusZonotope (d : ℕ) (α : Fin (d + 1)) :
    Convex ℝ (rhombusZonotope d α) := by
  rw [rhombusZonotope_eq_centeredZonotope_toSet]
  exact (rhombusCenteredZonotope d α).convex_toSet

/-- Every codimension-one zonotope `rhombusZonotope d α` is compact. -/
theorem isCompact_rhombusZonotope (d : ℕ) (α : Fin (d + 1)) :
    IsCompact (rhombusZonotope d α) := by
  rw [rhombusZonotope_eq_centeredZonotope_toSet]
  exact (rhombusCenteredZonotope d α).isCompact_toSet

/-- Bridge expressing `rhombusZonotope d α` as a translated `[0, 1]`-weighted `Convex.zonotope`. -/
theorem rhombusZonotope_eq_translate_zonotope (d : ℕ) (α : Fin (d + 1)) :
    rhombusZonotope d α =
      ({(rhombusCenteredZonotope d α).center -
          ∑ j : Fin (d + 1), WithLp.toLp 2 (fun i ↦ (rhombusCenteredZonotope d α).gen i j)} :
          Set (EuclideanSpace ℝ (Fin d))) +
        Convex.zonotope Finset.univ (fun j : Fin (d + 1) ↦
          (2 : ℝ) • WithLp.toLp 2 (fun i ↦ (rhombusCenteredZonotope d α).gen i j)) := by
  rw [rhombusZonotope_eq_centeredZonotope_toSet]
  exact (rhombusCenteredZonotope d α).toSet_eq_translate_zonotope

private lemma coordStep_injective {d : ℕ} : Function.Injective (coordStep d) := by
  intro j₁ j₂ h
  have hval := congrFun h j₁
  simp only [coordStep_apply, ↓reduceIte] at hval
  split_ifs at hval with h'
  · exact h'
  · omega

private lemma coordStep_ne_diagStep_of_ge {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    coordStep d j ≠ diagStep d := by
  intro h
  let k : Fin d := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hjk : j ≠ k := by
    intro heq; have := congrArg Fin.val heq
    by_cases hj : j.1 = 0 <;> simp [k, hj] at this
  have h0 := congrFun h k
  simp [coordStep_apply, diagStep_apply, hjk.symm] at h0

/-- Explicit bijection between the directed edges of `rhombusGridDigraph d` (`2 ≤ d`) and
integer-translated codimension-one zonotope indices `(x, α) : (Fin d → ℤ) × Fin (d + 1)`
(`potential1.tex:912-914`). -/
noncomputable def rhombusArcEquivZonotopeIndex {d : ℕ} (hd : 2 ≤ d) :
    {e : (Fin d → ℤ) × (Fin d → ℤ) // (rhombusGridDigraph d).Adj e.1 e.2} ≃
      (Fin d → ℤ) × Fin (d + 1) where
  toFun e :=
    (e.1.1,
      if h : ∃ j : Fin d, e.1.2 = e.1.1 + coordStep d j then h.choose.castSucc else Fin.last d)
  invFun p :=
    if h : p.2.1 < d then
      ⟨(p.1, p.1 + coordStep d ⟨p.2.1, h⟩),
        (rhombusGridDigraph_adj d _ _).mpr (Or.inl ⟨⟨p.2.1, h⟩, rfl⟩)⟩
    else
      ⟨(p.1, p.1 - diagStep d),
        (rhombusGridDigraph_adj d _ _).mpr (Or.inr rfl)⟩
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, hadj⟩
    dsimp only
    by_cases h : ∃ j : Fin d, v = u + coordStep d j
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, h.choose.2, Fin.eta]
      exact Subtype.ext (Prod.ext rfl h.choose_spec.symm)
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      rcases (rhombusGridDigraph_adj d u v).mp hadj with ⟨j, rfl⟩ | rfl
      · exact False.elim (h ⟨j, rfl⟩)
      · rfl
  right_inv p := by
    rcases p with ⟨x, α⟩
    dsimp only
    by_cases h : α.1 < d
    · simp only [h, ↓reduceDIte]
      have hex : ∃ j : Fin d, x + coordStep d ⟨α.1, h⟩ = x + coordStep d j := ⟨⟨α.1, h⟩, rfl⟩
      simp only [hex, ↓reduceDIte]
      refine Prod.ext rfl (Fin.ext ?_)
      have hch := coordStep_injective (add_left_cancel hex.choose_spec)
      simpa using congrArg Fin.val hch.symm
    · simp only [h, ↓reduceDIte]
      have hnex : ¬ ∃ j : Fin d, x - diagStep d = x + coordStep d j := by
        rintro ⟨j, hj⟩
        apply coordStep_ne_diagStep_of_ge hd j
        ext m; have hm := congrFun hj m
        simp only [Pi.sub_apply, Pi.add_apply, coordStep_apply, diagStep_apply] at hm
        by_cases hmj : m = j
        · simp [hmj] at hm; omega
        · simp [hmj] at hm ⊢
      simp only [hnex, ↓reduceDIte]
      refine Prod.ext rfl (Fin.ext ?_)
      simp only [Fin.val_last]
      omega

/-- The `d`-dimensional rhombus polycell associated to a finite set `S` of pairs `(x, σ)`
(`potential1.tex:915-922`), whose boundary is the set of edges not belonging to `d!` cells. -/
def rhombusPolycell {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d))) : Polycell (rhombusGridDigraph d) :=
  let C := S.image fun p ↦ rhombusCircuit hd p.1 p.2
  { cells := C
    boundary := (C.biUnion DirectedCircuit.edges).filter
      fun e ↦ (C.filter fun c ↦ e ∈ c.edges).card ≠ d.factorial
    boundary_sub := Finset.filter_subset _ (C.biUnion DirectedCircuit.edges) }

/-- Definitional unfolding of `(rhombusPolycell hd S).cells`. -/
@[simp] lemma rhombusPolycell_cells {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d))) :
    (rhombusPolycell hd S).cells = S.image fun p ↦ rhombusCircuit hd p.1 p.2 := by rfl

/-- Definitional unfolding of `(rhombusPolycell hd S).boundary`. -/
lemma rhombusPolycell_boundary_def {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d))) :
    (rhombusPolycell hd S).boundary =
      (rhombusPolycell hd S).edges.filter
        fun e ↦ ((rhombusPolycell hd S).tile e).card ≠ d.factorial := by
  simp only [Polycell.edges_def, Polycell.tile_def]; rfl

/-- Every `d`-dimensional rhombus polycell is `(d + 1)`-regular (`potential1.tex:915-917`). -/
theorem rhombusPolycell_isKRegular {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d))) :
    (rhombusPolycell hd S).IsKRegular (d + 1) := by
  rw [Polycell.isKRegular_def]
  intro c hc
  rw [rhombusPolycell_cells, mem_image] at hc
  obtain ⟨⟨x, σ⟩, _, rfl⟩ := hc
  exact rhombusCircuit_length hd x σ

/-- Every interior edge of `rhombusPolycell hd S` belongs to exactly `d!` cells
(`potential1.tex:917-919`). -/
theorem card_rhombusPolycell_tile_eq_factorial {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)))
    {e : (Fin d → ℤ) × (Fin d → ℤ)} (he : e ∈ (rhombusPolycell hd S).interiorEdges) :
    ((rhombusPolycell hd S).tile e).card = d.factorial := by
  obtain ⟨he_edges, he_nb⟩ := ((rhombusPolycell hd S).mem_interiorEdges_iff).mp he
  by_contra hne
  exact he_nb (by rw [rhombusPolycell_boundary_def]; exact mem_filter.mpr ⟨he_edges, hne⟩)

/-- Every `rhombusPolycell` (`2 ≤ d`) satisfies `UniqueTileEdge` (`potential1.tex:915-922`). -/
theorem rhombusPolycell_uniqueTileEdge {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d))) :
    (rhombusPolycell hd S).UniqueTileEdge := by
  rw [Polycell.uniqueTileEdge_def]
  intro e he e' _ hcommon
  have he_edges : e ∈ (rhombusPolycell hd S).edges :=
    ((rhombusPolycell hd S).mem_interiorEdges_iff).mp he |>.1
  have hadj : (rhombusGridDigraph d).Adj e.1 e.2 :=
    (rhombusPolycell hd S).adj_of_mem_edges he_edges
  have hcard_tile : ((rhombusPolycell hd S).tile e).card = d.factorial :=
    card_rhombusPolycell_tile_eq_factorial hd S he
  have hcard_all : Nat.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } = d.factorial :=
    card_rhombusCircuits_containing_arc hd hadj
  have hpos : 0 < Nat.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } := by
    rw [hcard_all]; exact Nat.factorial_pos d
  have hfin : Finite { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } := Nat.finite_of_card_ne_zero hpos.ne'
  let S_e := S.filter fun p ↦ e ∈ (rhombusCircuit hd p.1 p.2).edges
  have him : S_e.image (fun p ↦ rhombusCircuit hd p.1 p.2) = (rhombusPolycell hd S).tile e := by
    ext c
    simp only [Polycell.mem_tile_iff, rhombusPolycell_cells, mem_image, S_e, mem_filter]
    constructor
    · rintro ⟨p, ⟨hpS, hep⟩, rfl⟩; exact ⟨⟨p, hpS, rfl⟩, hep⟩
    · rintro ⟨⟨p, hpS, rfl⟩, hec⟩; exact ⟨p, ⟨hpS, hec⟩, rfl⟩
  have hS_card : S_e.card = d.factorial := by
    rw [← hcard_tile, ← him, Finset.card_image_of_injective _ (rhombusCircuit_injective hd)]
  let f : S_e → { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } :=
    fun p ↦ ⟨p.1, (mem_filter.mp p.2).2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (congrArg Subtype.val h : a = b)
  have hf_bij : Function.Bijective f := by
    classical
    let _ := Fintype.ofFinite { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges }
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
    rw [Fintype.card_coe, hS_card, ← Nat.card_eq_fintype_card, hcard_all]
  refine rhombusTile_unique_common_edge hd hadj fun x σ hxσ ↦ ?_
  obtain ⟨⟨p, hp⟩, hp_eq⟩ := hf_bij.2 ⟨(x, σ), hxσ⟩
  have hp_val : p = (x, σ) := congrArg Subtype.val hp_eq
  have hc_mem : rhombusCircuit hd x σ ∈ (rhombusPolycell hd S).tile e := by
    rw [← him, mem_image]
    exact ⟨p, hp, congrArg (fun q : (Fin d → ℤ) × Equiv.Perm (Fin d) ↦ rhombusCircuit hd q.1 q.2)
      hp_val⟩
  exact hcommon _ hc_mem

private lemma polycell_eq_of_cells_boundary_eq {V : Type*} [DecidableEq V] {D : Digraph V}
    {P Q : Polycell D} (hc : P.cells = Q.cells) (hb : P.boundary = Q.boundary) : P = Q := by
  cases P; cases Q; simp only at hc hb; subst hc; subst hb; rfl

/-- `hexagonRhombusPolycell` coincides with `rhombusPolycell` on its six generating pairs. -/
theorem hexagonRhombusPolycell_eq_rhombusPolycell :
    hexagonRhombusPolycell =
      rhombusPolycell (d := 2) le_rfl
        {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
         (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)} := by
  have hcells : hexagonRhombusPolycell.cells =
      (rhombusPolycell (d := 2) le_rfl
        {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
         (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}).cells := by
    rw [hexagonRhombusPolycell_cells, rhombusPolycell_cells]
    simp
  have hedges : hexagonRhombusPolycell.edges =
      (rhombusPolycell (d := 2) le_rfl
        {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
         (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}).edges := by
    rw [Polycell.edges_def, Polycell.edges_def, hcells]
  have htile : ∀ e, hexagonRhombusPolycell.tile e =
      (rhombusPolycell (d := 2) le_rfl
        {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
         (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}).tile e :=
    fun e ↦ by rw [Polycell.tile_def, Polycell.tile_def, hcells]
  have hbdry : hexagonRhombusPolycell.boundary =
      (rhombusPolycell (d := 2) le_rfl
        {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
         (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}).boundary := by
    rw [hexagonRhombusPolycell_boundary_def, rhombusPolycell_boundary_def, hedges,
      Nat.factorial_two]
    ext e; simp [htile e]
  exact polycell_eq_of_cells_boundary_eq hcells hbdry

/-! ### Universal Section 4.2 Contractibility Theorem (`d ≥ 2`, arbitrary finite `S`) -/

private lemma cellFlux_eq_sum_fin {V : Type*} [DecidableEq V] {D : Digraph V}
    (G : V → V → ℤ) (c : DirectedCircuit D) :
    cellFlux G c = ∑ i : Fin c.verts.length,
      G c.verts[i] (c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
  rw [cellFlux_def, DirectedCircuit.edges_def, List.sum_toFinset _ c.edgeList_nodup,
    DirectedCircuit.edgeList_def, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma cellFlux_sub_eq_zero {V : Type*} [DecidableEq V] {D : Digraph V}
    (c : DirectedCircuit D) (f : V → ℤ) :
    cellFlux (fun u v ↦ f v - f u) c = 0 := by
  rw [cellFlux_eq_sum_fin]
  let n := c.verts.length
  let g : ℕ → ℤ := fun k ↦ f (c.verts[k % n]'(Nat.mod_lt _ c.length_pos))
  have hsum :
      (∑ i : Fin n,
          (f (c.verts[(i.1 + 1) % n]'(Nat.mod_lt _ c.length_pos)) - f c.verts[i])) =
        ∑ k ∈ Finset.range n, (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g, Nat.mod_eq_of_lt i.2, Fin.getElem_fin]
  rw [hsum, Finset.sum_range_sub g n]
  simp only [g, Nat.mod_self, Nat.zero_mod, sub_self]

private lemma rhombusVertex_next_eq' {d : ℕ} (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (r : Fin d) :
    rhombusVertex d x σ ((r.1 + 2) % (d + 1)) =
      rhombusVertex d x σ (r.1 + 1) + coordStep d (σ r) := by
  by_cases hlast : r.1 + 1 = d
  · have hmod : (r.1 + 2) % (d + 1) = 0 := by
      rw [show r.1 + 2 = d + 1 by omega, Nat.mod_self]
    rw [hmod, rhombusVertex_zero, rhombusVertex_succ, add_assoc,
      ← rhombusPartialSum_succ σ r.2, hlast, rhombusPartialSum_self]
    ext m; simp only [Pi.sub_apply, Pi.add_apply]; omega
  · have hmod : (r.1 + 2) % (d + 1) = r.1 + 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show r.1 + 2 = (r.1 + 1) + 1 by omega, rhombusVertex_succ, rhombusVertex_succ,
      rhombusPartialSum_succ σ r.2, add_assoc]

private lemma cellFlux_rhombusCircuit {d : ℕ} (hd : 2 ≤ d)
    (G : (Fin d → ℤ) → (Fin d → ℤ) → ℤ) (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    cellFlux G (rhombusCircuit hd x σ) =
      G x (x - diagStep d) +
        ∑ r : Fin d,
          G (x - diagStep d + rhombusPartialSum d σ r.1)
            (x - diagStep d + rhombusPartialSum d σ r.1 + coordStep d (σ r)) := by
  rw [cellFlux_eq_sum_fin]
  have hlen : (rhombusCircuit hd x σ).verts.length = d + 1 := rhombusCircuit_length hd x σ
  have hre :
      (∑ i : Fin (rhombusCircuit hd x σ).verts.length,
          G (rhombusCircuit hd x σ).verts[i]
            ((rhombusCircuit hd x σ).verts[(i.1 + 1) % (rhombusCircuit hd x σ).verts.length]'(
              Nat.mod_lt _ (rhombusCircuit hd x σ).length_pos))) =
        ∑ k : Fin (d + 1),
          G (rhombusVertex d x σ k.1) (rhombusVertex d x σ ((k.1 + 1) % (d + 1))) := by
    refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun i _ ↦ ?_
    simp only [rhombusCircuit_verts_def, Fin.getElem_fin, List.getElem_ofFn, List.length_ofFn,
      finCongr_apply, Fin.val_cast]
  rw [hre, Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < d + 1),
      rhombusVertex_zero]
    rw [show (1 : ℕ) = 0 + 1 from rfl, rhombusVertex_succ, rhombusPartialSum_zero, add_zero]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fin.val_succ, show r.1 + 1 + 1 = r.1 + 2 by omega, rhombusVertex_next_eq',
      rhombusVertex_succ]

private def intSum (f : ℤ → ℤ) (n : ℤ) : ℤ :=
  if 0 ≤ n then ∑ k ∈ Finset.range n.toNat, f (k : ℤ)
  else - ∑ k ∈ Finset.range (-n).toNat, f (-(k : ℤ) - 1)

private lemma intSum_zero (f : ℤ → ℤ) : intSum f 0 = 0 := by simp [intSum]

private lemma intSum_succ (f : ℤ → ℤ) (n : ℤ) : intSum f (n + 1) - intSum f n = f n := by
  by_cases hn0 : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [intSum, hn0, hn1, ↓reduceIte]
    rw [show (n + 1).toNat = n.toNat + 1 by omega, Finset.sum_range_succ,
      show (n.toNat : ℤ) = n by omega]; ring
  · by_cases hm1 : n = -1
    · subst hm1; simp [intSum]
    · have hn1 : ¬ (0 ≤ n + 1) := by omega
      simp only [intSum, hn0, hn1, ↓reduceIte]
      rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ,
        show -(((-(n + 1)).toNat : ℤ)) - 1 = n by omega]; ring

private lemma intSum_sub (f g : ℤ → ℤ) (n : ℤ) :
    intSum f n - intSum g n = intSum (fun k ↦ f k - g k) n := by
  by_cases hn : 0 ≤ n <;> simp only [intSum, hn, ↓reduceIte, Finset.sum_sub_distrib]; ring

private lemma intSum_telescope (g : ℤ → ℤ) (n : ℤ) :
    intSum (fun k ↦ g (k + 1) - g k) n = g n - g 0 := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    clear hn
    induction m with
    | zero => simp [intSum_zero]
    | succ k ih =>
      have h1 := intSum_succ (fun k ↦ g (k + 1) - g k) (k : ℤ)
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]; linarith
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    rw [show n = -(m : ℤ) by omega]
    clear hn hm
    induction m with
    | zero => simp [intSum_zero]
    | succ k ih =>
      have h1 := intSum_succ (fun k ↦ g (k + 1) - g k) (-(k : ℤ) - 1)
      rw [show -(((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by omega]
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at h1; linarith

private def truncCoord {d : ℕ} (k : ℕ) (p : Fin d → ℤ) : Fin d → ℤ :=
  fun m ↦ if m.1 < k then p m else 0

private lemma truncCoord_self {d : ℕ} (p : Fin d → ℤ) : truncCoord d p = p := by
  ext m; simp [truncCoord, m.2]

private lemma truncCoord_succ {d : ℕ} (k : Fin d) (p : Fin d → ℤ) :
    truncCoord (k.1 + 1) p = truncCoord k.1 p + p k • coordStep d k := by
  ext m
  simp only [truncCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordStep_apply]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hne : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
    have hiff : m.1 < k.1 + 1 ↔ m.1 < k.1 := by omega
    simp [hmk, hiff]

private lemma truncCoord_add_coordStep_of_le {d : ℕ} {k j : Fin d} (hkj : k.1 ≤ j.1)
    (p : Fin d → ℤ) : truncCoord k.1 (p + coordStep d j) = truncCoord k.1 p := by
  ext m; simp only [truncCoord, Pi.add_apply, coordStep_apply]
  split_ifs with h1 h2
  · subst h2; omega
  · simp
  · rfl

private lemma truncCoord_add_coordStep_of_lt {d : ℕ} {k j : Fin d} (hjk : j.1 < k.1)
    (p : Fin d → ℤ) :
    truncCoord k.1 (p + coordStep d j) = truncCoord k.1 p + coordStep d j := by
  ext m; simp only [truncCoord, Pi.add_apply, coordStep_apply]
  by_cases hmj : m = j
  · subst hmj; simp [hjk]
  · simp [hmj]

private lemma rhombusGridDigraph_square_id {d : ℕ} (hd : 2 ≤ d)
    (G : (Fin d → ℤ) → (Fin d → ℤ) → ℤ)
    (hcells : ∀ x σ, cellFlux G (rhombusCircuit hd x σ) = 0)
    (y : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) :
    G y (y + coordStep d i) + G (y + coordStep d i) (y + coordStep d i + coordStep d j) =
      G y (y + coordStep d j) + G (y + coordStep d j) (y + coordStep d i + coordStep d j) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let τ₁ : Equiv.Perm (Fin d) := Equiv.swap i0 i
  let k : Fin d := τ₁.symm j
  have hki0 : i0 ≠ k := by
    intro heq
    have : τ₁ i0 = j := by rw [heq]; exact τ₁.apply_symm_apply j
    exact hij ((Equiv.swap_apply_left i0 i).symm.trans this)
  let σ : Equiv.Perm (Fin d) := τ₁ * Equiv.swap i1 k
  have hσ0 : σ i0 = i := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi01 hki0, τ₁,
      Equiv.swap_apply_left]
  have hσ1 : σ i1 = j := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, k, Equiv.apply_symm_apply]
  let σ' : Equiv.Perm (Fin d) := σ * Equiv.swap i0 i1
  have hσ'0 : σ' i0 = j := by simp [σ', hσ1]
  have hσ'1 : σ' i1 = i := by simp [σ', hσ0]
  have hσ'_eq : ∀ r : Fin d, r ≠ i0 → r ≠ i1 → σ' r = σ r := fun r hr0 hr1 ↦ by
    simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
  have hps1 : rhombusPartialSum d σ 1 = coordStep d i := by
    change rhombusPartialSum d σ (0 + 1) = _
    rw [rhombusPartialSum_succ σ (by omega), rhombusPartialSum_zero, zero_add]
    exact congrArg (coordStep d) hσ0
  have hps1' : rhombusPartialSum d σ' 1 = coordStep d j := by
    change rhombusPartialSum d σ' (0 + 1) = _
    rw [rhombusPartialSum_succ σ' (by omega), rhombusPartialSum_zero, zero_add]
    exact congrArg (coordStep d) hσ'0
  have hps2 : ∀ s : ℕ, 2 ≤ s → rhombusPartialSum d σ' s = rhombusPartialSum d σ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      change rhombusPartialSum d σ' (1 + 1) = rhombusPartialSum d σ (1 + 1)
      rw [rhombusPartialSum_succ σ' (by omega), rhombusPartialSum_succ σ (by omega), hps1', hps1]
      change coordStep d j + coordStep d (σ' i1) = coordStep d i + coordStep d (σ i1)
      rw [hσ'1, hσ1, add_comm]
    | succ m hm ih =>
      simp only [rhombusPartialSum_def, Finset.sum_range_succ]
      rw [← rhombusPartialSum_def, ← rhombusPartialSum_def, ih]
      congr 1
      split_ifs with hmd
      · have hne0 : (⟨m, hmd⟩ : Fin d) ≠ i0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i0] at this; omega
        have hne1 : (⟨m, hmd⟩ : Fin d) ≠ i1 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i1] at this; omega
        rw [hσ'_eq ⟨m, hmd⟩ hne0 hne1]
      · rfl
  let F (τ : Equiv.Perm (Fin d)) (r : Fin d) : ℤ :=
    G (y + rhombusPartialSum d τ r.1) (y + rhombusPartialSum d τ r.1 + coordStep d (τ r))
  have hsub : y + diagStep d - diagStep d = y := by ext m; simp
  have h1 := hcells (y + diagStep d) σ
  have h2 := hcells (y + diagStep d) σ'
  rw [cellFlux_rhombusCircuit, hsub] at h1 h2
  change G (y + diagStep d) y + ∑ r : Fin d, F σ r = 0 at h1
  change G (y + diagStep d) y + ∑ r : Fin d, F σ' r = 0 at h2
  have hsum_eq : ∑ r : Fin d, (F σ r - F σ' r) = 0 := by
    rw [Finset.sum_sub_distrib]; omega
  have hpair : ∑ r ∈ ({i0, i1} : Finset (Fin d)), (F σ r - F σ' r) =
      ∑ r : Fin d, (F σ r - F σ' r) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    simp only [mem_insert, mem_singleton, not_or] at hr
    have hge : 2 ≤ r.1 := by
      have h0 : r.1 ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
      have h1' : r.1 ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
      omega
    simp only [F, hps2 r.1 hge, hσ'_eq r hr.1 hr.2, sub_self]
  rw [hsum_eq, Finset.sum_pair hi01] at hpair
  simp only [F, i0, i1, rhombusPartialSum_zero, add_zero, hps1, hps1', hσ0, hσ1, hσ'0, hσ'1]
    at hpair
  rw [add_right_comm y (coordStep d j) (coordStep d i)] at hpair
  omega

private lemma rhombusGridDigraph_potential_of_cellFlux_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (G : (Fin d → ℤ) → (Fin d → ℤ) → ℤ)
    (hcells : ∀ x σ, cellFlux G (rhombusCircuit hd x σ) = 0) :
    ∃ φ : (Fin d → ℤ) → ℤ, ∀ u v : Fin d → ℤ, (rhombusGridDigraph d).Adj u v →
      G u v = φ v - φ u := by
  let step (k : Fin d) (q : Fin d → ℤ) (t : ℤ) : ℤ :=
    G (q + t • coordStep d k) (q + (t + 1) • coordStep d k)
  let φ (p : Fin d → ℤ) : ℤ :=
    ∑ k : Fin d, intSum (step k (truncCoord k.1 p)) (p k)
  have hcoord : ∀ (p : Fin d → ℤ) (j : Fin d), φ (p + coordStep d j) - φ p =
      G p (p + coordStep d j) := by
    intro p j
    let Δ (k : Fin d) : ℤ :=
      intSum (step k (truncCoord k.1 (p + coordStep d j))) ((p + coordStep d j) k) -
        intSum (step k (truncCoord k.1 p)) (p k)
    let H (s : ℕ) : ℤ := G (truncCoord s p) (truncCoord s p + coordStep d j)
    have hΔ_lt : ∀ k : Fin d, k.1 < j.1 → Δ k = 0 := by
      intro k hkj
      have hne : k ≠ j := fun h ↦ by subst h; omega
      have htr := truncCoord_add_coordStep_of_le (le_of_lt hkj) p
      simp only [Δ, htr, Pi.add_apply, coordStep_apply, hne, ↓reduceIte, add_zero, sub_self]
    have hΔ_eq : Δ j = H (j.1 + 1) := by
      have htr := truncCoord_add_coordStep_of_le (le_refl j.1) p
      simp only [Δ, htr, Pi.add_apply, coordStep_apply, ↓reduceIte, intSum_succ, step, H]
      rw [truncCoord_succ j p, add_smul, one_smul, add_assoc]
    have hΔ_gt : ∀ k : Fin d, j.1 < k.1 → Δ k = H (k.1 + 1) - H k.1 := by
      intro k hjk
      have hne : k ≠ j := fun h ↦ by subst h; omega
      have htr := truncCoord_add_coordStep_of_lt hjk p
      simp only [Δ, htr, Pi.add_apply, coordStep_apply, hne, ↓reduceIte, add_zero, intSum_sub]
      let g : ℤ → ℤ := fun t ↦
        G (truncCoord k.1 p + t • coordStep d k)
          (truncCoord k.1 p + t • coordStep d k + coordStep d j)
      have hfun : (fun t ↦ step k (truncCoord k.1 p + coordStep d j) t -
            step k (truncCoord k.1 p) t) = fun t ↦ g (t + 1) - g t := by
        funext t
        let y := truncCoord k.1 p + t • coordStep d k
        have hsq := rhombusGridDigraph_square_id hd G hcells y hne.symm
        have h1 : truncCoord k.1 p + coordStep d j + t • coordStep d k = y + coordStep d j :=
          add_right_comm _ _ _
        have h3 : truncCoord k.1 p + (t + 1) • coordStep d k = y + coordStep d k := by
          simp only [y, add_smul, one_smul, add_assoc]
        have h2 : truncCoord k.1 p + coordStep d j + (t + 1) • coordStep d k =
            y + coordStep d j + coordStep d k := by
          rw [add_right_comm, h3, add_right_comm]
        simp only [step, g, h1, h2, h3]
        change G (y + coordStep d j) (y + coordStep d j + coordStep d k) - G y (y + coordStep d k) =
          G (y + coordStep d k) (y + coordStep d k + coordStep d j) - G y (y + coordStep d j)
        rw [add_right_comm y (coordStep d k) (coordStep d j)]
        omega
      rw [hfun, intSum_telescope]
      simp only [g, zero_smul, add_zero, H, ← truncCoord_succ k p]
    have hphi_sub : φ (p + coordStep d j) - φ p =
        ∑ m ∈ Finset.range d, if hm : m < d then Δ ⟨m, hm⟩ else 0 := by
      simp only [φ, ← Finset.sum_sub_distrib]
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < d then Δ ⟨m, hm⟩ else 0)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2, Δ]
    have hpart : ∀ n : ℕ, j.1 + 1 ≤ n → n ≤ d →
        (∑ m ∈ Finset.range n, if hm : m < d then Δ ⟨m, hm⟩ else 0) = H n := by
      intro n hjn hnd
      induction n, hjn using Nat.le_induction with
      | base =>
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · simp only [j.2, ↓reduceDIte, Fin.eta, hΔ_eq]
        · intro m hm
          have hmj : m < j.1 := Finset.mem_range.mp hm
          have hmd : m < d := lt_trans hmj j.2
          simp only [hmd, ↓reduceDIte, hΔ_lt ⟨m, hmd⟩ hmj]
      | succ m hm ih =>
        have hmd : m < d := by omega
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [hmd, ↓reduceDIte, hΔ_gt ⟨m, hmd⟩ (by dsimp; omega)]; ring
    rw [hphi_sub, hpart d j.2 le_rfl]
    simp only [H, truncCoord_self]
  refine ⟨φ, fun u v huv ↦ ?_⟩
  rcases (rhombusGridDigraph_adj d u v).mp huv with ⟨j, rfl⟩ | rfl
  · exact (hcoord u j).symm
  · have hcell := hcells u 1
    rw [cellFlux_rhombusCircuit] at hcell
    let g : ℕ → ℤ := fun s ↦ φ (u - diagStep d + rhombusPartialSum d 1 s)
    have hsum :
        (∑ r : Fin d,
            G (u - diagStep d + rhombusPartialSum d 1 r.1)
              (u - diagStep d + rhombusPartialSum d 1 r.1 +
                coordStep d ((1 : Equiv.Perm (Fin d)) r))) =
          φ u - φ (u - diagStep d) := by
      have h1 :
          (∑ r : Fin d,
              G (u - diagStep d + rhombusPartialSum d 1 r.1)
                (u - diagStep d + rhombusPartialSum d 1 r.1 +
                  coordStep d ((1 : Equiv.Perm (Fin d)) r))) =
            ∑ s ∈ Finset.range d, (g (s + 1) - g s) := by
        rw [← Fin.sum_univ_eq_sum_range (fun s ↦ g (s + 1) - g s)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hcoord _ ((1 : Equiv.Perm (Fin d)) r)]
        simp only [g, rhombusPartialSum_succ (1 : Equiv.Perm (Fin d)) r.2, add_assoc]
      rw [h1, Finset.sum_range_sub g d]
      simp only [g, rhombusPartialSum_self, rhombusPartialSum_zero, add_zero, sub_add_cancel]
    linarith

private lemma mem_of_mem_rhombusCircuit_of_mem_interiorEdges {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)))
    {e : (Fin d → ℤ) × (Fin d → ℤ)} (he : e ∈ (rhombusPolycell hd S).interiorEdges)
    {x : Fin d → ℤ} {σ : Equiv.Perm (Fin d)}
    (hxσ : e ∈ (rhombusCircuit hd x σ).edges) : (x, σ) ∈ S := by
  have hadj : (rhombusGridDigraph d).Adj e.1 e.2 :=
    (rhombusPolycell hd S).adj_of_mem_edges (((rhombusPolycell hd S).mem_interiorEdges_iff).mp he).1
  have hcard_all : Nat.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } = d.factorial :=
    card_rhombusCircuits_containing_arc hd hadj
  have hfin : Finite { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } :=
    Nat.finite_of_card_ne_zero (by rw [hcard_all]; exact (Nat.factorial_pos d).ne')
  let S_e := S.filter fun p ↦ e ∈ (rhombusCircuit hd p.1 p.2).edges
  have him : S_e.image (fun p ↦ rhombusCircuit hd p.1 p.2) = (rhombusPolycell hd S).tile e := by
    ext c; simp only [Polycell.mem_tile_iff, rhombusPolycell_cells, mem_image, S_e, mem_filter]
    exact ⟨fun ⟨p, ⟨hpS, hep⟩, h⟩ ↦ ⟨⟨p, hpS, h⟩, h ▸ hep⟩,
      fun ⟨⟨p, hpS, h⟩, hec⟩ ↦ ⟨p, ⟨hpS, h.symm ▸ hec⟩, h⟩⟩
  have hS_card : S_e.card = d.factorial := by
    rw [← card_rhombusPolycell_tile_eq_factorial hd S he, ← him,
      Finset.card_image_of_injective _ (rhombusCircuit_injective hd)]
  let f : S_e → { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges } := fun p ↦ ⟨p.1, (mem_filter.mp p.2).2⟩
  have hf_bij : Function.Bijective f := by
    classical
    let _ := Fintype.ofFinite { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      e ∈ (rhombusCircuit hd p.1 p.2).edges }
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun ⟨a, _⟩ ⟨b, _⟩ h ↦
      Subtype.ext (congrArg Subtype.val h : a = b), ?_⟩
    rw [Fintype.card_coe, hS_card, ← Nat.card_eq_fintype_card, hcard_all]
  obtain ⟨⟨p, hp⟩, hp_eq⟩ := hf_bij.2 ⟨(x, σ), hxσ⟩
  have hp_val : p = (x, σ) := congrArg Subtype.val hp_eq
  exact hp_val ▸ (mem_filter.mp hp).1

/-- **Balanced boundary implies contractibility for codimension-one rhombus polycells**
(`potential1.tex:924-929`, repaired from the literal `IsFull → IsContractible` statement):
for every dimension `d ≥ 2` and every finite cell set `S`, if `rhombusPolycell hd S` has a
balanced boundary, then `rhombusPolycell hd S` is contractible. -/
theorem rhombusPolycell_isContractible_of_hasBalancedBoundary {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)))
    (hb : (rhombusPolycell hd S).HasBalancedBoundary) :
    (rhombusPolycell hd S).IsContractible := by
  rw [Polycell.isContractible_def]
  refine ⟨hb, fun C hCb ↦ ⟨fun hT c hc ↦
    (rhombusPolycell hd S).cellFlux_eq_zero_of_isTension (rhombusGridDigraph_isOriented hd) hT hc,
    fun hcells ↦ ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := boundary_potential_of_hasBalancedBoundary (rhombusGridDigraph_isOriented hd)
    (rhombusPolycell hd S) hb
  let psiExt (v : Fin d → ℤ) : ℤ :=
    if hv : v ∈ (rhombusPolycell hd S).boundaryVertices then ψ ⟨v, hv⟩ else 0
  have hpsiExt : ∀ e ∈ (rhombusPolycell hd S).boundary, psiExt e.2 - psiExt e.1 = 1 := by
    intro e he
    have h1 := (Polycell.mem_boundaryVertices_iff _).mpr ⟨e, he, Or.inl rfl⟩
    have h2 := (Polycell.mem_boundaryVertices_iff _).mpr ⟨e, he, Or.inr rfl⟩
    simp only [psiExt, h1, h2, ↓reduceDIte]
    exact hψ e he
  let G (u v : Fin d → ℤ) : ℤ :=
    if (u, v) ∈ (rhombusPolycell hd S).edges then C u v else psiExt v - psiExt u
  have hG_cells : ∀ x σ, cellFlux G (rhombusCircuit hd x σ) = 0 := by
    intro x σ
    by_cases hxσ : (x, σ) ∈ S
    · have hcP : rhombusCircuit hd x σ ∈ (rhombusPolycell hd S).cells := by
        rw [rhombusPolycell_cells]; exact mem_image_of_mem _ hxσ
      have heq : cellFlux G (rhombusCircuit hd x σ) = cellFlux C (rhombusCircuit hd x σ) := by
        rw [cellFlux_def, cellFlux_def]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heP : e ∈ (rhombusPolycell hd S).edges :=
          ((rhombusPolycell hd S).mem_edges_iff).mpr ⟨_, hcP, he⟩
        simp only [G, heP, ↓reduceIte]
      rw [heq, hcells _ hcP]
    · have hgrad : ∀ e ∈ (rhombusCircuit hd x σ).edges, G e.1 e.2 = psiExt e.2 - psiExt e.1 := by
        intro e he
        by_cases heP : e ∈ (rhombusPolycell hd S).edges
        · have heB : e ∈ (rhombusPolycell hd S).boundary := by
            by_contra hnb
            have heInt : e ∈ (rhombusPolycell hd S).interiorEdges :=
              ((rhombusPolycell hd S).mem_interiorEdges_iff).mpr ⟨heP, hnb⟩
            exact hxσ (mem_of_mem_rhombusCircuit_of_mem_interiorEdges hd S heInt he)
          simp only [G, heP, ↓reduceIte, hCb e heB, (hpsiExt e heB).symm]
        · simp only [G, heP, ↓reduceIte]
      rw [cellFlux_def, Finset.sum_congr rfl hgrad]
      exact (cellFlux_def (fun u v ↦ psiExt v - psiExt u) (rhombusCircuit hd x σ)).symm.trans
        (cellFlux_sub_eq_zero (rhombusCircuit hd x σ) psiExt)
  obtain ⟨φ, hφ⟩ := rhombusGridDigraph_potential_of_cellFlux_eq_zero hd G hG_cells
  refine (rhombusPolycell hd S).isTension_of_potential (rhombusGridDigraph_isOriented hd) C
    (fun v ↦ φ v.1) fun u v huv ↦ ?_
  have hadj : (rhombusGridDigraph d).Adj u.1 v.1 := (rhombusPolycell hd S).adj_of_mem_edges huv
  have h1 := hφ u.1 v.1 hadj
  dsimp only [G] at h1
  simp only [huv, ↓reduceIte] at h1
  exact h1

/-! ### General Section 3 Corollaries for `rhombusPolycell hd S` (`d ≥ 2`) -/

/-- Unique maximal tiling for any connected, full, balanced-boundary, tilable `d`-dimensional
codimension-one rhombus polycell (`potential1.tex:573-585, 924-929`). -/
@[instance_reducible]
noncomputable def rhombusPolycell_unique_tmax {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)))
    (hconn : (rhombusPolycell hd S).IsConnected)
    (hfull : (rhombusPolycell hd S).IsFull)
    (hb : (rhombusPolycell hd S).HasBalancedBoundary)
    (ν : (rhombusPolycell hd S).boundaryVertices)
    (htil : (rhombusPolycell hd S).IsTilable) :
    Unique ((rhombusPolycell hd S).Tmax hconn ν (d + 1)) :=
  (rhombusPolycell hd S).unique_tmax_of_isFull (rhombusGridDigraph_isOriented hd)
    (rhombusPolycell_isKRegular hd S)
    (rhombusPolycell_isContractible_of_hasBalancedBoundary hd S hb)
    (rhombusPolycell_uniqueTileEdge hd S) hconn hfull ν htil

/-- Connectedness of `Ā_P` and order-faithful distributive-lattice structure for any connected,
full, balanced-boundary, tilable `d`-dimensional codimension-one rhombus polycell
(`potential1.tex:573-585, 738-751, 924-929`). -/
theorem rhombusPolycell_connected_and_distribLattice {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)))
    (hconn : (rhombusPolycell hd S).IsConnected)
    (hfull : (rhombusPolycell hd S).IsFull)
    (hb : (rhombusPolycell hd S).HasBalancedBoundary)
    (ν : (rhombusPolycell hd S).boundaryVertices)
    (htil : (rhombusPolycell hd S).IsTilable) :
    ((rhombusPolycell hd S).undirectedFlipGraph (rhombusGridDigraph_isOriented hd)
        (rhombusPolycell_isKRegular hd S)
        (rhombusPolycell_isContractible_of_hasBalancedBoundary hd S hb)
        (rhombusPolycell_uniqueTileEdge hd S) hconn ν).Connected ∧
      ∃ L : DistribLattice (rhombusPolycell hd S).Tiling,
        ∀ Q₁ Q₂, @LE.le _ L.toLE Q₁ Q₂ ↔
          (rhombusPolycell hd S).flipLe (rhombusGridDigraph_isOriented hd)
            (rhombusPolycell_isKRegular hd S)
            (rhombusPolycell_isContractible_of_hasBalancedBoundary hd S hb)
            (rhombusPolycell_uniqueTileEdge hd S) hconn ν Q₁ Q₂ := by
  have hC := rhombusPolycell_isContractible_of_hasBalancedBoundary hd S hb
  exact ⟨(rhombusPolycell hd S).connected_undirectedFlipGraph_of_isFull
      (rhombusGridDigraph_isOriented hd) (rhombusPolycell_isKRegular hd S) hC
      (rhombusPolycell_uniqueTileEdge hd S) hconn hfull ν htil,
    (rhombusPolycell hd S).fullFlipDistribLattice (rhombusGridDigraph_isOriented hd)
      (rhombusPolycell_isKRegular hd S) hC (rhombusPolycell_uniqueTileEdge hd S) hconn hfull ν,
    fun Q₁ Q₂ ↦ (rhombusPolycell hd S).fullFlipDistribLattice_le_iff
      (rhombusGridDigraph_isOriented hd) (rhombusPolycell_isKRegular hd S) hC
      (rhombusPolycell_uniqueTileEdge hd S) hconn hfull ν Q₁ Q₂⟩

/-- Algorithm 1 decides tilability for any connected, full, balanced-boundary `d`-dimensional
codimension-one rhombus polycell (`potential1.tex:605-609, 924-929`). -/
theorem rhombusPolycell_peelMaximalTiling_decides_tilability {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ((Fin d → ℤ) × Equiv.Perm (Fin d)))
    (hconn : (rhombusPolycell hd S).IsConnected)
    (hfull : (rhombusPolycell hd S).IsFull)
    (hb : (rhombusPolycell hd S).HasBalancedBoundary)
    (ν : (rhombusPolycell hd S).boundaryVertices) :
    (let E := (rhombusPolycell hd S).interiorEdges.filter fun e ↦
        ((rhombusPolycell hd S).peelMaximalTiling hfull ν (d + 1)).tension e =
          1 - ((d + 1 : ℕ) : ℤ)
     ∀ c ∈ (rhombusPolycell hd S).cells, (c.edges ∩ E).card = 1) ↔
      (rhombusPolycell hd S).IsTilable :=
  (rhombusPolycell hd S).peelMaximalTiling_decides_tilability (rhombusGridDigraph_isOriented hd)
    (rhombusPolycell_isKRegular hd S)
    (rhombusPolycell_isContractible_of_hasBalancedBoundary hd S hb)
    (rhombusPolycell_uniqueTileEdge hd S) hconn hfull ν

/-! ### Non-vacuity witnesses (`d = 2` hexagon and `d = 3` 6-cell cube witness) -/

/-- Non-vacuity specialization of `rhombusPolycell_connected_and_distribLattice` to
`hexagonRhombusPolycell` (`d = 2`). -/
theorem hexagonRhombusPolycell_connected_and_distribLattice
    (ν : (rhombusPolycell (d := 2) le_rfl
      {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
       (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}).boundaryVertices) :
    let S : Finset ((Fin 2 → ℤ) × Equiv.Perm (Fin 2)) :=
      {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
       (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}
    let hconn : (rhombusPolycell le_rfl S).IsConnected :=
      hexagonRhombusPolycell_eq_rhombusPolycell ▸ hexagon_isConnected
    let hb : (rhombusPolycell le_rfl S).HasBalancedBoundary :=
      (Polycell.isContractible_def _).mp
        (hexagonRhombusPolycell_eq_rhombusPolycell ▸ hexagon_isContractible) |>.1
    ((rhombusPolycell le_rfl S).undirectedFlipGraph (rhombusGridDigraph_isOriented le_rfl)
        (rhombusPolycell_isKRegular le_rfl S)
        (rhombusPolycell_isContractible_of_hasBalancedBoundary le_rfl S hb)
        (rhombusPolycell_uniqueTileEdge le_rfl S) hconn ν).Connected ∧
      ∃ L : DistribLattice (rhombusPolycell le_rfl S).Tiling,
        ∀ Q₁ Q₂, @LE.le _ L.toLE Q₁ Q₂ ↔
          (rhombusPolycell le_rfl S).flipLe (rhombusGridDigraph_isOriented le_rfl)
            (rhombusPolycell_isKRegular le_rfl S)
            (rhombusPolycell_isContractible_of_hasBalancedBoundary le_rfl S hb)
            (rhombusPolycell_uniqueTileEdge le_rfl S) hconn ν Q₁ Q₂ := by
  let S : Finset ((Fin 2 → ℤ) × Equiv.Perm (Fin 2)) :=
    {(0, 1), (0, Equiv.swap 0 1), (coordStep 2 0, Equiv.swap 0 1),
     (coordStep 2 1, 1), (diagStep 2, 1), (diagStep 2, Equiv.swap 0 1)}
  exact rhombusPolycell_connected_and_distribLattice le_rfl S
    (hexagonRhombusPolycell_eq_rhombusPolycell ▸ hexagon_isConnected)
    (hexagonRhombusPolycell_eq_rhombusPolycell ▸ hexagon_isFull)
    ((Polycell.isContractible_def _).mp
      (hexagonRhombusPolycell_eq_rhombusPolycell ▸ hexagon_isContractible) |>.1)
    ν (hexagonRhombusPolycell_eq_rhombusPolycell ▸ hexagon_isTilable)

/-- Generating pairs `(diagStep 3, σ)` (`σ ∈ S_3`) for the 6-cell `d = 3` cube rhombus
polycell. -/
noncomputable def rhombusCube3DIndices : Finset ((Fin 3 → ℤ) × Equiv.Perm (Fin 3)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 3))).image fun σ ↦ (diagStep 3, σ)

/-- Genuine non-empty `d = 3` codimension-one rhombus polycell formed by all `6` length-`4` cells
sharing the central diagonal arc `(diagStep 3, 0)` in `ℤ^3`. -/
noncomputable def rhombusCube3D : Polycell (rhombusGridDigraph 3) :=
  rhombusPolycell (d := 3) (by omega) rhombusCube3DIndices

private lemma mem_rhombusCube3DIndices_iff {p : (Fin 3 → ℤ) × Equiv.Perm (Fin 3)} :
    p ∈ rhombusCube3DIndices ↔ p.1 = diagStep 3 := by
  rw [rhombusCube3DIndices, mem_image]
  exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨p.2, mem_univ _, Prod.ext h.symm rfl⟩⟩

private lemma mem_rhombusCube3D_cells_iff {c : DirectedCircuit (rhombusGridDigraph 3)} :
    c ∈ rhombusCube3D.cells ↔
      ∃ σ : Equiv.Perm (Fin 3), c = rhombusCircuit (by omega) (diagStep 3) σ := by
  rw [rhombusCube3D, rhombusPolycell_cells, mem_image]
  constructor
  · rintro ⟨⟨x, σ⟩, hp, rfl⟩
    exact ⟨σ, by rw [mem_rhombusCube3DIndices_iff.mp hp]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨(diagStep 3, σ), mem_rhombusCube3DIndices_iff.mpr rfl, rfl⟩

private lemma diag_mem_rhombusCube3D_interiorEdges :
    (diagStep 3, (0 : Fin 3 → ℤ)) ∈ rhombusCube3D.interiorEdges := by
  have hedges : (diagStep 3, (0 : Fin 3 → ℤ)) ∈ rhombusCube3D.edges := by
    rw [Polycell.mem_edges_iff]
    refine ⟨rhombusCircuit (by omega) (diagStep 3) 1, mem_rhombusCube3D_cells_iff.mpr ⟨1, rfl⟩, ?_⟩
    simpa [sub_self] using
      (mem_rhombusCircuit_edges_diag (by omega) (diagStep 3) (diagStep 3) 1).mpr rfl
  have htile : rhombusCube3D.tile (diagStep 3, (0 : Fin 3 → ℤ)) =
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).image fun σ ↦
        rhombusCircuit (by omega) (diagStep 3) σ := by
    ext c
    rw [Polycell.mem_tile_iff, mem_rhombusCube3D_cells_iff, mem_image]
    constructor
    · rintro ⟨⟨σ, rfl⟩, _⟩; exact ⟨σ, mem_univ _, rfl⟩
    · rintro ⟨σ, _, rfl⟩
      refine ⟨⟨σ, rfl⟩, ?_⟩
      simpa [sub_self] using
        (mem_rhombusCircuit_edges_diag (by omega) (diagStep 3) (diagStep 3) σ).mpr rfl
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin 3) ↦
      rhombusCircuit (by omega) (diagStep 3) σ) := fun σ₁ σ₂ h ↦
    congrArg Prod.snd (@rhombusCircuit_injective 3 (by omega) (diagStep 3, σ₁) (diagStep 3, σ₂) h)
  have hcard : (rhombusCube3D.tile (diagStep 3, (0 : Fin 3 → ℤ))).card = 6 := by
    rw [htile, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hcard' : (rhombusCube3D.tile (diagStep 3, (0 : Fin 3 → ℤ))).card = Nat.factorial 3 :=
    hcard.trans (by decide)
  rw [Polycell.mem_interiorEdges_iff]
  refine ⟨hedges, fun hb ↦ ?_⟩
  change (diagStep 3, (0 : Fin 3 → ℤ)) ∈
    (rhombusPolycell (d := 3) (by omega) rhombusCube3DIndices).boundary at hb
  change ((rhombusPolycell (d := 3) (by omega) rhombusCube3DIndices).tile
    (diagStep 3, (0 : Fin 3 → ℤ))).card = Nat.factorial 3 at hcard'
  rw [rhombusPolycell_boundary_def, mem_filter] at hb
  exact hb.2 hcard'

private lemma rhombusCube3D_boundary_coord {e : (Fin 3 → ℤ) × (Fin 3 → ℤ)}
    (he : e ∈ rhombusCube3D.boundary) : ∃ j : Fin 3, e.2 = e.1 + coordStep 3 j := by
  have hed := rhombusCube3D.boundary_subset_edges he
  rcases (rhombusGridDigraph_adj 3 e.1 e.2).mp (rhombusCube3D.adj_of_mem_edges hed) with h | h
  · exact h
  · exfalso
    obtain ⟨c, hc, hec⟩ := (rhombusCube3D.mem_edges_iff).mp hed
    obtain ⟨σ, rfl⟩ := mem_rhombusCube3D_cells_iff.mp hc
    have hdiag : diagStep 3 = e.1 :=
      (mem_rhombusCircuit_edges_diag (by omega) (diagStep 3) e.1 σ).mp (by rw [← h]; exact hec)
    have he_eq : e = (diagStep 3, (0 : Fin 3 → ℤ)) :=
      Prod.ext hdiag.symm (by rw [h, ← hdiag, sub_self])
    exact ((rhombusCube3D.mem_interiorEdges_iff).mp
      (he_eq ▸ diag_mem_rhombusCube3D_interiorEdges)).2 he

private lemma rhombusCube3D_edges_coord_mem_boundary {y : Fin 3 → ℤ} {j : Fin 3}
    (he : (y, y + coordStep 3 j) ∈ rhombusCube3D.edges) :
    (y, y + coordStep 3 j) ∈ rhombusCube3D.boundary := by
  by_contra hnb
  have heInt : (y, y + coordStep 3 j) ∈ rhombusCube3D.interiorEdges :=
    (rhombusCube3D.mem_interiorEdges_iff).mpr ⟨he, hnb⟩
  let k : Fin 3 := if j.1 = 0 then 1 else 0
  have hjk : j ≠ k := by
    intro h; have := congrArg Fin.val h; by_cases hj : j.1 = 0 <;> simp [k, hj] at this
  have h1 := mem_of_mem_rhombusCircuit_of_mem_interiorEdges (d := 3) (by omega)
    rhombusCube3DIndices heInt ((mem_rhombusCircuit_edges_coord (by omega) _ y j 1).mpr rfl)
  have h2 := mem_of_mem_rhombusCircuit_of_mem_interiorEdges (d := 3) (by omega)
    rhombusCube3DIndices heInt
    ((mem_rhombusCircuit_edges_coord (by omega) _ y j (Equiv.swap j k)).mpr rfl)
  rw [mem_rhombusCube3DIndices_iff] at h1 h2
  have hy1 : y = rhombusPartialSum 3 1 ((1 : Equiv.Perm (Fin 3)).symm j).1 := by
    ext m; have hm := congrFun h1 m; simp only [Pi.sub_apply, Pi.add_apply] at hm; omega
  have hy2 : y = rhombusPartialSum 3 (Equiv.swap j k) ((Equiv.swap j k).symm j).1 := by
    ext m; have hm := congrFun h2 m; simp only [Pi.sub_apply, Pi.add_apply] at hm; omega
  have ev1 := congrFun hy1 k
  have ev2 := congrFun hy2 ((Equiv.swap j k) j)
  rw [show k = (1 : Equiv.Perm (Fin 3)) k from rfl,
    rhombusPartialSum_apply 3 1 (Nat.le_of_lt ((1 : Equiv.Perm (Fin 3)).symm j).2) k] at ev1
  rw [rhombusPartialSum_apply 3 (Equiv.swap j k)
      (Nat.le_of_lt ((Equiv.swap j k).symm j).2) j, Equiv.swap_apply_left j k] at ev2
  rw [show (1 : Equiv.Perm (Fin 3)).symm j = j from rfl] at ev1
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.symm_swap, Equiv.swap_apply_left] at ev1 ev2
  have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
  rw [ev1] at ev2; split_ifs at ev2 <;> omega

private def mkPerm3 (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.Perm (Fin 3) where
  toFun i := if i = 0 then x else if i = 1 then y else z
  invFun k := if k = x then 0 else if k = y then 1 else 2
  left_inv i := by fin_cases i <;> simp [hxy.symm, hxz.symm, hyz.symm]
  right_inv k := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases k <;>
      first | exact (hxy rfl).elim | exact (hxz rfl).elim | exact (hyz rfl).elim | rfl

private lemma mkPerm3_zero (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    mkPerm3 x y z hxy hxz hyz 0 = x := by simp [mkPerm3]

private lemma mkPerm3_one (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    mkPerm3 x y z hxy hxz hyz 1 = y := by simp [mkPerm3]

private lemma mkPerm3_two (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    mkPerm3 x y z hxy hxz hyz 2 = z := by simp [mkPerm3]

private lemma cube3D_coord_mem_boundary {y : Fin 3 → ℤ} (hy : ∀ i : Fin 3, y i = 0 ∨ y i = 1)
    {j : Fin 3} (hyj : y j = 0) : (y, y + coordStep 3 j) ∈ rhombusCube3D.boundary := by
  refine rhombusCube3D_edges_coord_mem_boundary ?_
  rw [rhombusCube3D.mem_edges_iff]
  let a : Fin 3 := ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let b : Fin 3 := ⟨(j.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hja : j ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega
  have hjb : j ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hmem_of_perm (σ : Equiv.Perm (Fin 3))
      (hy_eq : y = rhombusPartialSum 3 σ (σ.symm j).1) :
      ∃ c ∈ rhombusCube3D.cells, (y, y + coordStep 3 j) ∈ c.edges :=
    ⟨rhombusCircuit (by omega) (diagStep 3) σ, mem_rhombusCube3D_cells_iff.mpr ⟨σ, rfl⟩,
      (mem_rhombusCircuit_edges_coord (by omega) (diagStep 3) y j σ).mpr (by rw [hy_eq]; ring)⟩
  have hcheck (σ : Equiv.Perm (Fin 3)) (r : Fin 3) (hr : σ r = j)
      (h0 : y (σ 0) = if (0 : ℕ) < r.1 then 1 else 0)
      (h1 : y (σ 1) = if (1 : ℕ) < r.1 then 1 else 0)
      (h2 : y (σ 2) = if (2 : ℕ) < r.1 then 1 else 0) :
      ∃ c ∈ rhombusCube3D.cells, (y, y + coordStep 3 j) ∈ c.edges := by
    refine hmem_of_perm σ ?_
    ext m
    have hrs : σ.symm j = r := σ.symm_apply_eq.mpr hr.symm
    rw [hrs]
    let t := σ.symm m
    have hm : m = σ t := (σ.apply_symm_apply m).symm
    rw [hm, rhombusPartialSum_apply 3 σ (Nat.le_of_lt r.2) t]
    have htv : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
    rcases htv with h | h | h
    · rw [show t = 0 from Fin.ext h]; exact h0
    · rw [show t = 1 from Fin.ext h]; exact h1
    · rw [show t = 2 from Fin.ext h]; exact h2
  rcases hy a with ha0 | ha1 <;> rcases hy b with hb0 | hb1
  · refine hcheck (mkPerm3 j a b hja hjb hab) 0 (mkPerm3_zero _ _ _ _ _ _) ?_ ?_ ?_
    · rw [mkPerm3_zero]; simp [hyj]
    · rw [mkPerm3_one]; simp [ha0]
    · rw [mkPerm3_two]; simp [hb0]
  · refine hcheck (mkPerm3 b j a hjb.symm hab.symm hja) 1 (mkPerm3_one _ _ _ _ _ _) ?_ ?_ ?_
    · rw [mkPerm3_zero]; simp [hb1]
    · rw [mkPerm3_one]; simp [hyj]
    · rw [mkPerm3_two]; simp [ha0]
  · refine hcheck (mkPerm3 a j b hja.symm hab hjb) 1 (mkPerm3_one _ _ _ _ _ _) ?_ ?_ ?_
    · rw [mkPerm3_zero]; simp [ha1]
    · rw [mkPerm3_one]; simp [hyj]
    · rw [mkPerm3_two]; simp [hb0]
  · refine hcheck (mkPerm3 a b j hab hja.symm hjb.symm) 2 (mkPerm3_two _ _ _ _ _ _) ?_ ?_ ?_
    · rw [mkPerm3_zero]; simp [ha1]
    · rw [mkPerm3_one]; simp [hb1]
    · rw [mkPerm3_two]; simp [hyj]

private lemma cube3D_zero_one_of_mem_vertices {v : Fin 3 → ℤ}
    (hv : v ∈ rhombusCube3D.vertices) : ∀ i : Fin 3, v i = 0 ∨ v i = 1 := by
  rw [Polycell.mem_vertices_iff] at hv
  obtain ⟨c, hc, hvc⟩ := hv
  obtain ⟨σ, rfl⟩ := mem_rhombusCube3D_cells_iff.mp hc
  obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem ((DirectedCircuit.mem_vertices_iff _).mp hvc)
  have hklt : k < 4 := by simpa [rhombusCircuit_verts_def, List.length_ofFn] using hk
  simp only [rhombusCircuit_verts_def, List.getElem_ofFn] at hvk
  rw [← hvk]
  cases k with
  | zero => rw [rhombusVertex_zero]; intro i; simp
  | succ r =>
    rw [rhombusVertex_succ, sub_self, zero_add]
    intro i
    rw [show i = σ (σ.symm i) from (σ.apply_symm_apply i).symm,
      rhombusPartialSum_apply 3 σ (by omega) (σ.symm i)]
    split_ifs <;> simp

private lemma cube3D_mem_boundaryVertices_of_zero_one {v : Fin 3 → ℤ}
    (hv : ∀ i : Fin 3, v i = 0 ∨ v i = 1) : v ∈ rhombusCube3D.boundaryVertices := by
  rw [Polycell.mem_boundaryVertices_iff]
  by_cases h0 : ∃ j : Fin 3, v j = 0
  · obtain ⟨j, hj⟩ := h0
    exact ⟨(v, v + coordStep 3 j), cube3D_coord_mem_boundary hv hj, Or.inl rfl⟩
  · have hv1 : ∀ j : Fin 3, v j = 1 := fun j ↦ by
      rcases hv j with h | h
      · exact absurd ⟨j, h⟩ h0
      · exact h
    let u : Fin 3 → ℤ := fun j ↦ if j = 0 then 0 else 1
    have hu : ∀ j : Fin 3, u j = 0 ∨ u j = 1 := fun j ↦ by
      by_cases hj : j = 0 <;> simp [u, hj]
    have huv : u + coordStep 3 0 = v := by
      ext j; by_cases hj : j = 0
      · subst hj; simp [u, hv1 0]
      · simp [u, hj, hv1 j]
    exact ⟨(u, v), huv ▸ cube3D_coord_mem_boundary hu (by simp [u]), Or.inr rfl⟩

/-- `rhombusCube3D` is `4`-regular. -/
theorem rhombusCube3D_isKRegular : rhombusCube3D.IsKRegular 4 :=
  rhombusPolycell_isKRegular (d := 3) (by omega) rhombusCube3DIndices

/-- `rhombusCube3D` satisfies `UniqueTileEdge`. -/
theorem rhombusCube3D_uniqueTileEdge : rhombusCube3D.UniqueTileEdge :=
  rhombusPolycell_uniqueTileEdge (d := 3) (by omega) rhombusCube3DIndices

/-- `rhombusCube3D` has balanced boundary (`potential1.tex:924-929`). -/
theorem rhombusCube3D_hasBalancedBoundary : rhombusCube3D.HasBalancedBoundary := by
  rw [Polycell.hasBalancedBoundary_def]
  intro v p
  let ψ : rhombusCube3D.boundaryVertices → ℤ := fun w ↦ w.1 0 + w.1 1 + w.1 2
  have hpot : ∀ a b : rhombusCube3D.boundaryVertices,
      rhombusCube3D.boundaryDigraph.Adj a b → (1 : ℤ) = ψ b - ψ a := by
    intro a b hab
    rw [Polycell.boundaryDigraph_adj] at hab
    obtain ⟨j, hj⟩ := rhombusCube3D_boundary_coord hab
    have hb0 := congrFun hj 0; have hb1 := congrFun hj 1; have hb2 := congrFun hj 2
    simp only [Pi.add_apply, coordStep_apply] at hb0 hb1 hb2
    fin_cases j <;> simp only [ψ] <;> omega
  rw [Polycell.boundaryFlux_def,
    walkFlux_of_potential (rhombusCube3D.boundaryDigraph_isOriented
      (rhombusGridDigraph_isOriented (by omega))) _ ψ hpot p, sub_self]

/-- `rhombusCube3D` is contractible (`potential1.tex:924-929`). -/
theorem rhombusCube3D_isContractible : rhombusCube3D.IsContractible :=
  rhombusPolycell_isContractible_of_hasBalancedBoundary (d := 3) (by omega)
    rhombusCube3DIndices rhombusCube3D_hasBalancedBoundary

/-- `rhombusCube3D` is full (its undirected boundary graph on `{0, 1}^3` is connected). -/
theorem rhombusCube3D_isFull : rhombusCube3D.IsFull := by
  rw [Polycell.isFull_def]
  let b0 : rhombusCube3D.boundaryVertices :=
    ⟨0, cube3D_mem_boundaryVertices_of_zero_one fun _ ↦ Or.inl rfl⟩
  have hreach : ∀ v : rhombusCube3D.boundaryVertices,
      rhombusCube3D.boundaryGraph.Reachable b0 v := by
    intro v
    have hv01 : ∀ i : Fin 3, v.1 i = 0 ∨ v.1 i = 1 :=
      cube3D_zero_one_of_mem_vertices (rhombusCube3D.boundaryVertices_subset_vertices v.2)
    let w : ℕ → Fin 3 → ℤ := fun k i ↦ if i.1 < k then v.1 i else 0
    have hw01 : ∀ k : ℕ, ∀ i : Fin 3, w k i = 0 ∨ w k i = 1 := fun k i ↦ by
      by_cases hik : i.1 < k
      · simpa [w, hik] using hv01 i
      · simp [w, hik]
    let wb (k : ℕ) : rhombusCube3D.boundaryVertices :=
      ⟨w k, cube3D_mem_boundaryVertices_of_zero_one (hw01 k)⟩
    have hstep : ∀ k : Fin 3, rhombusCube3D.boundaryGraph.Reachable (wb k.1) (wb (k.1 + 1)) := by
      intro k
      rcases hv01 k with hvk0 | hvk1
      · have heq : wb (k.1 + 1) = wb k.1 := by
          apply Subtype.ext; ext i
          simp only [wb, w]
          by_cases hik : i = k
          · subst hik; simp [hvk0]
          · have : i.1 < k.1 + 1 ↔ i.1 < k.1 := by
              have hne : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
              omega
            simp [this]
        rw [heq]
      · have hne : wb k.1 ≠ wb (k.1 + 1) := by
          intro h
          have hk := congrFun (congrArg Subtype.val h) k
          simp only [wb, w, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, hvk1] at hk
          omega
        have hadd : (wb (k.1 + 1)).1 = (wb k.1).1 + coordStep 3 k := by
          ext i
          simp only [wb, w, Pi.add_apply, coordStep_apply]
          by_cases hik : i = k
          · subst hik; simp [hvk1]
          · have hne' : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
            have : i.1 < k.1 + 1 ↔ i.1 < k.1 := by omega
            simp [hik, this]
        refine SimpleGraph.Adj.reachable
          ((rhombusCube3D.boundaryGraph_adj _ _).mpr ⟨hne, Or.inl ?_⟩)
        rw [hadd]
        exact cube3D_coord_mem_boundary (hw01 k.1) (by simp [w])
    have hw0 : wb 0 = b0 := Subtype.ext (by ext i; simp [wb, w, b0])
    have hw3 : wb 3 = v := Subtype.ext (by ext i; simp [wb, w, i.2])
    rw [← hw0, ← hw3]
    exact ((hstep 0).trans (hstep 1)).trans (hstep 2)
  have _ : Nonempty rhombusCube3D.boundaryVertices := ⟨b0⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

/-- `rhombusCube3D` is connected. -/
theorem rhombusCube3D_isConnected : rhombusCube3D.IsConnected := by
  rw [Polycell.isConnected_def]
  have hmem : ∀ v : rhombusCube3D.vertices, v.1 ∈ rhombusCube3D.boundaryVertices := fun v ↦
    cube3D_mem_boundaryVertices_of_zero_one (cube3D_zero_one_of_mem_vertices v.2)
  let v0 : rhombusCube3D.boundaryVertices :=
    ⟨0, cube3D_mem_boundaryVertices_of_zero_one fun _ ↦ Or.inl rfl⟩
  have _ : Nonempty rhombusCube3D.vertices := ⟨rhombusCube3D.boundaryToVertex v0⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  let uB : rhombusCube3D.boundaryVertices := ⟨u.1, hmem u⟩
  let vB : rhombusCube3D.boundaryVertices := ⟨v.1, hmem v⟩
  have hu : rhombusCube3D.boundaryGraphHom uB = u :=
    Subtype.ext ((congrArg Subtype.val (Polycell.boundaryGraphHom_apply _ _)).trans
      (Polycell.boundaryToVertex_val _ _))
  have hv : rhombusCube3D.boundaryGraphHom vB = v :=
    Subtype.ext ((congrArg Subtype.val (Polycell.boundaryGraphHom_apply _ _)).trans
      (Polycell.boundaryToVertex_val _ _))
  rw [← hu, ← hv]
  exact (rhombusCube3D_isFull.connected uB vB).map rhombusCube3D.boundaryGraphHom

/-- `rhombusCube3D` is tilable (witnessed by the central diagonal edge `{(diagStep 3, 0)}`). -/
theorem rhombusCube3D_isTilable : rhombusCube3D.IsTilable := by
  let E : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := {(diagStep 3, (0 : Fin 3 → ℤ))}
  have hsub : E ⊆ rhombusCube3D.interiorEdges := by
    intro e he
    rw [mem_singleton.mp he]
    exact diag_mem_rhombusCube3D_interiorEdges
  have hcard : ∀ c ∈ rhombusCube3D.cells, (c.edges ∩ E).card = 1 := by
    intro c hc
    obtain ⟨σ, rfl⟩ := mem_rhombusCube3D_cells_iff.mp hc
    have hdiag : (diagStep 3, (0 : Fin 3 → ℤ)) ∈
        (rhombusCircuit (by omega) (diagStep 3) σ).edges := by
      simpa [sub_self] using
        (mem_rhombusCircuit_edges_diag (by omega) (diagStep 3) (diagStep 3) σ).mpr rfl
    have hinter : (rhombusCircuit (by omega) (diagStep 3) σ).edges ∩ E = E := by
      ext e; simp only [E, mem_inter, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hdiag, h⟩⟩
    rw [hinter]; simp [E]
  exact (rhombusCube3D.isTilable_def).mpr
    ⟨(rhombusCube3D.tilingEquivValidEdgeSet rhombusCube3D_uniqueTileEdge).symm ⟨E, hsub, hcard⟩⟩

/-- Non-vacuity specialization of `rhombusPolycell_connected_and_distribLattice` to the genuine
non-empty `6`-cell `d = 3` cube polycell `rhombusCube3D`. -/
theorem rhombusCube3D_connected_and_distribLattice (ν : rhombusCube3D.boundaryVertices) :
    (rhombusCube3D.undirectedFlipGraph (rhombusGridDigraph_isOriented (by omega))
        rhombusCube3D_isKRegular rhombusCube3D_isContractible
        rhombusCube3D_uniqueTileEdge rhombusCube3D_isConnected ν).Connected ∧
      ∃ L : DistribLattice rhombusCube3D.Tiling,
        ∀ Q₁ Q₂, @LE.le _ L.toLE Q₁ Q₂ ↔
          rhombusCube3D.flipLe (rhombusGridDigraph_isOriented (by omega))
            rhombusCube3D_isKRegular rhombusCube3D_isContractible
            rhombusCube3D_uniqueTileEdge rhombusCube3D_isConnected ν Q₁ Q₂ :=
  rhombusPolycell_connected_and_distribLattice (d := 3) (by omega) rhombusCube3DIndices
    rhombusCube3D_isConnected rhombusCube3D_isFull rhombusCube3D_hasBalancedBoundary ν
    rhombusCube3D_isTilable

end

end Papers.arxiv_2101_08347
