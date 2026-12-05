module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.StripRepresentations
public import Papers.arxiv_2105_07808.ChordedCycles

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hexagonal Periodic-Strip Connectedness, Orbit Reduction, and Affine Distance Engine

Hexagonal periodic-strip connectedness, base-edge orbit reduction, fiber-counting lemmas, and
piecewise-affine unrolled distance certification (`HexAffineTable`) for Section 4.2 of Shahbaz
Ali, Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of
rotationally symmetric planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`,
formalized in Lean with standard Lean axioms.

## Main declarations

* **Connectedness & cyclic invariance**: `iso_connected_iff`, `iso_isBipartite_iff`,
  `hexStep_mono`, `unrolledStripGraph_mono`, `connected_unrolledStrip_cycle6`,
  `connected_unrolledStrip_of_cycle6_le`, `connected_unrolledStrip_hex`,
  `connected_periodicStrip_hex`, `connected_rotSymm_hex`, `card_rotSymm_hex`,
  `exists_adj_rotSymm_hex`.
* **Base-edge orbit reduction & fiber counting**: `hexBaseEdges`, `hexBaseEdges_adj`,
  `exists_hexBaseEdge_card_eq`, `hexStrip_minLocalResolvingCard_eq`, `hexStrip_dist_eq_min`,
  `hexStrip_dist_pair_eq_min`, `card_localResolvingFinset_periodicStrip_eq_sum`,
  `card_filter_fin_eq_range`, `card_range_filter_split`, `card_Ico_filter_le`,
  `card_Ico_filter_ge`, `card_Ico_filter_eq`.
* **Affine distance table & Bellman certification**: `HexAffineTable`, `cNegAt`, `cPosAt`,
  `midAt`, `evalHexDist`, `evalHexDist_eq_of_ray`, `hexStepList`, `isValidFor`,
  `isValidFor_parts`, `hexDist_eq_of_isValidFor`, `connected_unrolledStrip_of_isValidFor`,
  `connected_periodicStrip_of_isValidFor`, `hexStrip_dist_eq_min_of_isValidFor`,
  `hexStrip_dist_pair_eq_min_of_isValidFor`.

## Source correspondence

Supports Section 4.2 (``, ``, and Appendices ``--``)
of `main.tex` (`arXiv:2105.07808v1`).

## Formalization Notes

None in this engine module; per-family errata are recorded in downstream Section 4.2 modules.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Graph Isomorphism, Monotonicity, and Connectedness Helpers -/

section StripConnectedness

/-- Graph isomorphisms preserve connectedness. -/
theorem iso_connected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.Connected ↔ H.Connected := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have : Nonempty W := ⟨f hG.nonempty.some⟩
    exact ⟨fun x y ↦ by
      rw [← f.apply_symm_apply x, ← f.apply_symm_apply y]
      exact (hG (f.symm x) (f.symm y)).map f.toHom⟩
  · have : Nonempty V := ⟨f.symm hH.nonempty.some⟩
    exact ⟨fun x y ↦ by
      rw [← f.symm_apply_apply x, ← f.symm_apply_apply y]
      exact (hH (f x) (f y)).map f.symm.toHom⟩

/-- Graph isomorphisms preserve bipartiteness. -/
theorem iso_isBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨SimpleGraph.Coloring.mk (c ∘ f.symm) fun hadj ↦
      c.valid (f.symm.map_adj_iff.mpr hadj)⟩,
    fun ⟨c⟩ ↦ ⟨SimpleGraph.Coloring.mk (c ∘ f) fun hadj ↦ c.valid (f.map_adj_iff.mpr hadj)⟩⟩

/-- Subgraph monotonicity lifts from `Fin 6` graphs to `hexStep`. -/
theorem hexStep_mono {G₁ G₂ : SimpleGraph (Fin 6)} (h : G₁ ≤ G₂) {a b : Fin 4} {δ : ℤ} :
    hexStep G₁ a b δ → hexStep G₂ a b δ := by
  rw [hexStep_iff, hexStep_iff]
  rintro ⟨i, j, hadj, hi, hj, hδ⟩; exact ⟨i, j, h hadj, hi, hj, hδ⟩

/-- Stepwise implication lifts to subgraph inclusion of unrolled strip graphs. -/
theorem unrolledStripGraph_mono {r : ℕ} {s₁ s₂ : Fin r → Fin r → ℤ → Prop}
    (h : ∀ a b δ, s₁ a b δ → s₂ a b δ) : unrolledStripGraph s₁ ≤ unrolledStripGraph s₂ := by
  intro x y hxy; rw [unrolledStripGraph_adj] at hxy ⊢
  exact ⟨hxy.1, hxy.2.elim (fun hs ↦ Or.inl (h _ _ _ hs)) (fun hs ↦ Or.inr (h _ _ _ hs))⟩

private def cycle6Pot (w : ℤ × Fin 4) : ℕ :=
  let (z, a) := w
  if z = 0 then match a.1 with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1
  else if 0 < z then match a.1 with
    | 0 => 2 * z.natAbs | 1 => 2 * z.natAbs + 1
    | 2 => 2 * z.natAbs | _ => 2 * z.natAbs - 1
  else match a.1 with
    | 0 => 2 * z.natAbs | 1 => 2 * z.natAbs + 3
    | 2 => 2 * z.natAbs + 2 | _ => 2 * z.natAbs + 1

private lemma cycle6_step_table :
    hexStep (SimpleGraph.cycleGraph 6) 0 3 0 ∧ hexStep (SimpleGraph.cycleGraph 6) 3 2 0 ∧
    hexStep (SimpleGraph.cycleGraph 6) 2 1 0 ∧ hexStep (SimpleGraph.cycleGraph 6) 0 3 1 ∧
    hexStep (SimpleGraph.cycleGraph 6) 3 0 (-1) ∧ hexStep (SimpleGraph.cycleGraph 6) 3 0 0 ∧
    hexStep (SimpleGraph.cycleGraph 6) 2 3 0 ∧ hexStep (SimpleGraph.cycleGraph 6) 1 2 0 ∧
    hexStep (SimpleGraph.cycleGraph 6) 1 2 1 := by decide

private lemma cycle6_adj_mk {a b : Fin 4} {z w : ℤ}
    (h : hexStep (SimpleGraph.cycleGraph 6) a b (w - z)) :
    (unrolledStripGraph (hexStep (SimpleGraph.cycleGraph 6))).Adj (z, a) (w, b) :=
  ((isSymmStep_hexStep _).unrolledStripGraph_adj_iff (z, a) (w, b)).mpr h

/-- The unrolled strip graph of `SimpleGraph.cycleGraph 6` is connected. -/
theorem connected_unrolledStrip_cycle6 :
    (unrolledStripGraph (hexStep (SimpleGraph.cycleGraph 6))).Connected := by
  refine connected_of_bellman (0, 0) (f := cycle6Pot) fun ⟨z, a⟩ hne ↦ ?_
  have ht := cycle6_step_table
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hneg : ¬ (0 < z) := by omega
    have hnz : z ≠ 0 := by omega
    fin_cases a
    · refine ⟨(z + 1, 3), cycle6_adj_mk (by simpa [sub_eq_add_neg] using ht.2.2.2.2.1), ?_⟩
      rcases eq_or_ne z (-1) with rfl | hz1
      · simp [cycle6Pot]
      · simp [cycle6Pot, hneg, hnz, show z + 1 ≠ 0 by omega, show ¬ (0 < z + 1) by omega]; omega
    · exact ⟨(z, 2), cycle6_adj_mk (by simpa using ht.2.2.1), by simp [cycle6Pot, hneg, hnz]⟩
    · exact ⟨(z, 3), cycle6_adj_mk (by simpa using ht.2.1), by simp [cycle6Pot, hneg, hnz]⟩
    · exact ⟨(z, 0), cycle6_adj_mk (by simpa using ht.1), by simp [cycle6Pot, hneg, hnz]⟩
  · fin_cases a
    · exact absurd rfl hne
    · exact ⟨(0, 2), cycle6_adj_mk (by simpa using ht.2.2.1), by simp [cycle6Pot]⟩
    · exact ⟨(0, 3), cycle6_adj_mk (by simpa using ht.2.1), by simp [cycle6Pot]⟩
    · exact ⟨(0, 0), cycle6_adj_mk (by simpa using ht.1), by simp [cycle6Pot]⟩
  · have hnz : z ≠ 0 := by omega
    fin_cases a
    · refine ⟨(z, 3), cycle6_adj_mk (by simpa using ht.2.2.2.2.2.1), ?_⟩
      simp [cycle6Pot, hz, hnz]; omega
    · exact ⟨(z, 2), cycle6_adj_mk (by simpa using ht.2.2.1), by simp [cycle6Pot, hz, hnz]⟩
    · refine ⟨(z, 3), cycle6_adj_mk (by simpa using ht.2.1), ?_⟩
      simp [cycle6Pot, hz, hnz]; omega
    · refine ⟨(z - 1, 0), cycle6_adj_mk (by simpa [sub_eq_add_neg] using ht.2.2.2.1), ?_⟩
      rcases eq_or_ne z 1 with rfl | hz1
      · simp [cycle6Pot]
      · simp [cycle6Pot, hz, hnz, show z - 1 ≠ 0 by omega]; omega

/-- Any `Fin 6` graph containing `SimpleGraph.cycleGraph 6` has a connected unrolled strip. -/
theorem connected_unrolledStrip_of_cycle6_le {G : SimpleGraph (Fin 6)}
    (h : SimpleGraph.cycleGraph 6 ≤ G) : (unrolledStripGraph (hexStep G)).Connected :=
  connected_unrolledStrip_cycle6.mono (unrolledStripGraph_mono fun _ _ _ ↦ hexStep_mono h)

/-- The unrolled strip graph of every hexagonal chorded cycle `hexChordedCycle i` is connected. -/
theorem connected_unrolledStrip_hex (i : Fin 17) :
    (unrolledStripGraph (hexStep (hexChordedCycle i))).Connected :=
  connected_unrolledStrip_of_cycle6_le (cycleGraph_lt_hexChordedCycle i).le

/-- The periodic strip graph of every `hexChordedCycle i` is connected for `2 ≤ m`. -/
theorem connected_periodicStrip_hex (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) :
    (periodicStripGraph (hexStep (hexChordedCycle i)) m).Connected :=
  periodicStripGraph_connected hm hexStep_abs_le_one (connected_unrolledStrip_hex i)

/-- The rotationally symmetric graph $\mathcal{G}^m(H_i)$ is connected for all `2 ≤ m`. -/
theorem connected_rotSymm_hex (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).Connected :=
  (iso_connected_iff (rotSymmSixIsoStrip (hexChordedCycle i) hm)).mpr
    (connected_periodicStrip_hex i hm)

/-- Vertex count `Fintype.card (RotSymmVert 6 m) = 4 * m` for `2 ≤ m`. -/
theorem card_rotSymm_hex {m : ℕ} (hm : 2 ≤ m) : Fintype.card (RotSymmVert 6 m) = 4 * m := by
  rw [card_rotSymmVert (by decide : 5 ≤ 6) hm]; omega

/-- Existence of at least one edge in $\mathcal{G}^m(H_i)$ for all `2 ≤ m`. -/
theorem exists_adj_rotSymm_hex (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) :
    ∃ u v : RotSymmVert 6 m, (rotSymmGraph (hexChordedCycle i) m).Adj u v := by
  have hcard : 1 < Fintype.card (RotSymmVert 6 m) := by rw [card_rotSymm_hex hm]; omega
  have : Nontrivial (RotSymmVert 6 m) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨u, v, huv⟩ := exists_pair_ne (RotSymmVert 6 m)
  obtain ⟨p⟩ := connected_rotSymm_hex i hm u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons hadj _ => exact ⟨u, _, hadj⟩

end StripConnectedness

/-! ### 2. Base-Edge Orbit Reduction and Periodic-Strip Distances -/

section BaseEdgesAndDistances

/-- Canonical finite list of base-copy edge representatives `(a, b, δ)` (`δ ∈ {0, 1}`) covering
every edge orbit of `periodicStripGraph (hexStep G) m` up to copy shifts and endpoint swaps. -/
@[expose] def hexBaseEdges (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    List (Fin 4 × Fin 4 × Fin 2) :=
  ((List.finRange 4).flatMap fun a ↦
    (List.finRange 4).filterMap fun b ↦
      if a < b ∧ hexStep G a b 0 then some (a, b, 0) else none) ++
  ((List.finRange 4).flatMap fun a ↦
    (List.finRange 4).filterMap fun b ↦
      if hexStep G a b 1 then some (a, b, 1) else none)

/-- Membership characterization for `hexBaseEdges`. -/
lemma mem_hexBaseEdges_iff {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {e : Fin 4 × Fin 4 × Fin 2} :
    e ∈ hexBaseEdges G ↔
      ((e.2.2 = 0 ∧ e.1 < e.2.1 ∧ hexStep G e.1 e.2.1 0) ∨
       (e.2.2 = 1 ∧ hexStep G e.1 e.2.1 1)) := by
  rcases e with ⟨a, b, δ⟩
  simp only [hexBaseEdges, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and]
  constructor
  · rintro (⟨x, y, h⟩ | ⟨x, y, h⟩)
    · split_ifs at h with hxy
      · cases h; exact Or.inl ⟨rfl, hxy.1, hxy.2⟩
    · split_ifs at h with hxy
      · cases h; exact Or.inr ⟨rfl, hxy⟩
  · rintro (⟨rfl, hlt, hs⟩ | ⟨rfl, hs⟩)
    · exact Or.inl ⟨a, b, by rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hlt, hs⟩).elim]⟩
    · exact Or.inr ⟨a, b, by rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]⟩

/-- Every element of `hexBaseEdges G` defines an edge in `periodicStripGraph (hexStep G) m`. -/
theorem hexBaseEdges_adj {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) {e : Fin 4 × Fin 4 × Fin 2} (he : e ∈ hexBaseEdges G) :
    (periodicStripGraph (hexStep G) m).Adj (⟨0, by omega⟩, e.1) (⟨e.2.2.val, by omega⟩, e.2.1) := by
  rw [periodicStripGraph_adj]
  rcases mem_hexBaseEdges_iff.mp he with ⟨h0, hlt, hs⟩ | ⟨h1, hs⟩
  · refine ⟨fun heq ↦ hlt.ne (Prod.mk.inj heq).2, 0, Or.inl ?_⟩; simpa [h0] using hs
  · refine ⟨fun heq ↦ ?_, 0, Or.inl ?_⟩
    · have := congrArg (fun x : Fin m × Fin 4 ↦ x.1.val) heq
      dsimp at this; rw [h1] at this; omega
    · simpa [h1] using hs

private lemma card_localResolvingFinset_shift {G : SimpleGraph (Fin 6)} {m : ℕ} (hm : 2 ≤ m)
    {x y : Fin m × Fin 4} {d : Fin 2} (q : ℤ)
    (hd : (y.1.val : ℤ) - (x.1.val : ℤ) + q * (m : ℤ) = (d.val : ℤ)) :
    ((periodicStripGraph (hexStep G) m).localResolvingFinset s(x, y)).card =
      ((periodicStripGraph (hexStep G) m).localResolvingFinset
        s((⟨0, by omega⟩, x.2), (⟨d.val, by omega⟩, y.2))).card := by
  have hm0 : 0 < m := by omega
  let f := periodicStripShiftIso (hexStep G) hm0 (-(x.1 : ℤ))
  have hfx : f x = (⟨0, hm0⟩, x.2) := by
    rw [periodicStripShiftIso_apply]; simp [add_neg_cancel, intModFin_zero]
  have hfy : f y = (⟨d.val, by omega⟩, y.2) := by
    rw [periodicStripShiftIso_apply,
      show (y.1 : ℤ) + (-(x.1 : ℤ)) = (d.val : ℤ) + (-q) * (m : ℤ) by linarith,
      intModFin_add_mul]
    congr 1; ext; have hc := coe_intModFin hm0 (d.val : ℤ); rw [← Int.natCast_emod] at hc
    exact (Int.ofNat.inj hc).trans (Nat.mod_eq_of_lt (by have := d.isLt; omega))
  exact (Iso.card_localResolvingFinset_eq f x y).symm.trans (by rw [hfx, hfy])

/-- Every edge of `periodicStripGraph (hexStep G) m` shifts (up to endpoint order) to an edge in
`hexBaseEdges G` with equal local resolving neighborhood cardinality. -/
theorem exists_hexBaseEdge_card_eq {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) {u v : Fin m × Fin 4}
    (hadj : (periodicStripGraph (hexStep G) m).Adj u v) :
    ∃ e ∈ hexBaseEdges G,
      ((periodicStripGraph (hexStep G) m).localResolvingFinset s(u, v)).card =
        ((periodicStripGraph (hexStep G) m).localResolvingFinset
          s((⟨0, by omega⟩, e.1), (⟨e.2.2.val, by omega⟩, e.2.1))).card := by
  have hsymm_ax := (isSymmStep_iff (hexStep G)).mp (isSymmStep_hexStep G)
  rw [periodicStripGraph_adj] at hadj
  obtain ⟨hne, q, hrel⟩ := hadj
  have hsymm : ∃ q' : ℤ, hexStep G u.2 v.2 ((v.1 : ℤ) - (u.1 : ℤ) + q' * (m : ℤ)) :=
    hrel.elim (fun h ↦ ⟨q, h⟩) fun h ↦ ⟨-q, (hsymm_ax.1 _ _ _).mpr (by convert h using 1; ring)⟩
  obtain ⟨q', hstep⟩ := hsymm
  have hbd := abs_le.mp (hexStep_abs_le_one _ _ _ hstep)
  rcases (by omega : ((v.1 : ℤ) - (u.1 : ℤ) + q' * (m : ℤ) = -1) ∨
      ((v.1 : ℤ) - (u.1 : ℤ) + q' * (m : ℤ) = 0) ∨
      ((v.1 : ℤ) - (u.1 : ℤ) + q' * (m : ℤ) = 1)) with hd | hd | hd
  · have hstep' : hexStep G v.2 u.2 1 := (hsymm_ax.1 _ _ _).mpr (by simpa [hd] using hstep)
    refine ⟨(v.2, u.2, 1), mem_hexBaseEdges_iff.mpr (Or.inr ⟨rfl, hstep'⟩), ?_⟩
    rw [localResolvingFinset_comm]
    exact card_localResolvingFinset_shift hm (d := 1) (-q') (by simp; linarith)
  · have huv2 : u.2 ≠ v.2 := fun heq ↦ hne (Prod.ext (Fin.ext (by
      have hu := u.1.isLt; have hv := v.1.isLt
      rcases (by omega : q' ≤ -1 ∨ q' = 0 ∨ 1 ≤ q') with hq | rfl | hq <;> nlinarith)) heq)
    rcases lt_or_gt_of_ne huv2 with hlt | hlt
    · refine ⟨(u.2, v.2, 0), mem_hexBaseEdges_iff.mpr (Or.inl ⟨rfl, hlt, by rwa [← hd]⟩), ?_⟩
      exact card_localResolvingFinset_shift hm (d := 0) q' (by simp; linarith)
    · have hstep' : hexStep G v.2 u.2 0 := (hsymm_ax.1 _ _ _).mpr (by simpa [hd] using hstep)
      refine ⟨(v.2, u.2, 0), mem_hexBaseEdges_iff.mpr (Or.inl ⟨rfl, hlt, hstep'⟩), ?_⟩
      rw [localResolvingFinset_comm]
      exact card_localResolvingFinset_shift hm (d := 0) (-q') (by simp; linarith)
  · refine ⟨(u.2, v.2, 1), mem_hexBaseEdges_iff.mpr (Or.inr ⟨rfl, by rwa [← hd]⟩), ?_⟩
    exact card_localResolvingFinset_shift hm (d := 1) q' (by simp; linarith)

/-- Reduces `(rotSymmGraph G m).minLocalResolvingCard` for any `6`-vertex graph `G` and `2 ≤ m`
to checking the finitely many base-copy edges in `hexBaseEdges G`. -/
theorem hexStrip_minLocalResolvingCard_eq (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) {L : ℕ}
    (hge : ∀ e ∈ hexBaseEdges G,
      L ≤ ((periodicStripGraph (hexStep G) m).localResolvingFinset
        s((⟨0, by omega⟩, e.1), (⟨e.2.2.val, by omega⟩, e.2.1))).card)
    (hle : ∃ e ∈ hexBaseEdges G,
      ((periodicStripGraph (hexStep G) m).localResolvingFinset
        s((⟨0, by omega⟩, e.1), (⟨e.2.2.val, by omega⟩, e.2.1))).card = L) :
    (rotSymmGraph G m).minLocalResolvingCard = L := by
  rw [Iso.minLocalResolvingCard_eq (rotSymmSixIsoStrip G hm)]
  obtain ⟨e₀, he₀, hcard₀⟩ := hle
  have hadj₀ := hexBaseEdges_adj hm he₀
  refine le_antisymm ((minLocalResolvingCard_le_of_adj hadj₀).trans_eq hcard₀)
    (le_minLocalResolvingCard_of_forall ⟨_, _, hadj₀⟩ fun u v hadj ↦ ?_)
  obtain ⟨e, he, hcard⟩ := exists_hexBaseEdge_card_eq hm hadj
  rw [hcard]; exact hge e he

/-- Reduces periodic-strip distances from copy `0` to the two-sheet unrolled minimum. -/
theorem hexStrip_dist_eq_min {G : SimpleGraph (Fin 6)}
    (hconn : (unrolledStripGraph (hexStep G)).Connected)
    {d : Fin 4 → Fin 4 → ℤ → ℕ}
    (hd : ∀ a b z, (unrolledStripGraph (hexStep G)).dist (0, a) (z, b) = d a b z)
    (hpos : ∀ a b, ∀ z : ℤ, 1 ≤ z → d a b z ≤ d a b (z + 1))
    (hneg : ∀ a b, ∀ z : ℤ, z ≤ -1 → d a b z ≤ d a b (z - 1))
    (h02 : ∀ a b, d a b 0 ≤ d a b 2)
    {m : ℕ} (hm : 2 ≤ m) (a b : Fin 4) (k : Fin m) :
    (periodicStripGraph (hexStep G) m).dist (⟨0, by omega⟩, a) (k, b) =
      min (d a b (k.val : ℤ)) (d a b ((k.val : ℤ) - (m : ℤ))) := by
  have h := periodicStripGraph_dist_eq_min_of_strip_mono hm hexStep_abs_le_one hconn a b k
    (fun z hz ↦ by rw [hd, hd]; exact hpos a b z hz)
    (fun z hz ↦ by rw [hd, hd]; exact hneg a b z hz)
    (by rw [hd, hd]; exact h02 a b)
  rwa [hd, hd] at h

/-- Reduces periodic-strip distances between arbitrary vertices via rotational shift invariance. -/
theorem hexStrip_dist_pair_eq_min {G : SimpleGraph (Fin 6)}
    (hconn : (unrolledStripGraph (hexStep G)).Connected)
    {d : Fin 4 → Fin 4 → ℤ → ℕ}
    (hd : ∀ a b z, (unrolledStripGraph (hexStep G)).dist (0, a) (z, b) = d a b z)
    (hpos : ∀ a b, ∀ z : ℤ, 1 ≤ z → d a b z ≤ d a b (z + 1))
    (hneg : ∀ a b, ∀ z : ℤ, z ≤ -1 → d a b z ≤ d a b (z - 1))
    (h02 : ∀ a b, d a b 0 ≤ d a b 2)
    {m : ℕ} (hm : 2 ≤ m) (u v : Fin m × Fin 4) :
    (periodicStripGraph (hexStep G) m).dist u v =
      let k := intModFin (by omega : 0 < m) ((v.1.val : ℤ) - (u.1.val : ℤ))
      min (d u.2 v.2 (k.val : ℤ)) (d u.2 v.2 ((k.val : ℤ) - (m : ℤ))) := by
  rw [periodicStripGraph_dist_shift (by omega : 0 < m) u v]
  exact hexStrip_dist_eq_min hconn hd hpos hneg h02 hm u.2 v.2 _

end BaseEdgesAndDistances

/-! ### 3. Fiber-Counting Helpers on `Fin m` and `Finset.Ico` -/

section FiberCounting

/-- Splits `localResolvingFinset` cardinality on `Fin m × Fin 4` into the four fibers
`c : Fin 4` when `periodicStripGraph (hexStep G) m` is connected. -/
theorem card_localResolvingFinset_periodicStrip_eq_sum {G : SimpleGraph (Fin 6)} {m : ℕ}
    (hconn : (periodicStripGraph (hexStep G) m).Connected) (u v : Fin m × Fin 4) :
    ((periodicStripGraph (hexStep G) m).localResolvingFinset s(u, v)).card =
      ∑ c : Fin 4,
        ((Finset.univ : Finset (Fin m)).filter fun k ↦
          (periodicStripGraph (hexStep G) m).dist u (k, c) ≠
            (periodicStripGraph (hexStep G) m).dist v (k, c)).card := by
  classical
  let mkEmb : Fin 4 → Fin m ↪ Fin m × Fin 4 :=
    fun c ↦ ⟨fun k ↦ (k, c), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hmap : (periodicStripGraph (hexStep G) m).localResolvingFinset s(u, v) =
      (Finset.univ : Finset (Fin 4)).biUnion fun c ↦
        ((Finset.univ : Finset (Fin m)).filter fun k ↦
          (periodicStripGraph (hexStep G) m).dist u (k, c) ≠
            (periodicStripGraph (hexStep G) m).dist v (k, c)).map (mkEmb c) := by
    ext ⟨k, c⟩
    simp only [mem_localResolvingFinset_iff_dist hconn, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_map, Finset.mem_filter, Prod.ext_iff, mkEmb]
    exact ⟨fun h ↦ ⟨c, k, h, rfl, rfl⟩, fun ⟨_, _, hk, h1, h2⟩ ↦ h1 ▸ h2 ▸ hk⟩
  rw [hmap, Finset.card_biUnion]
  · simp [Finset.card_map]
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mkEmb] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, hmk⟩ := hx₂
    exact hne (Prod.mk.inj hmk).2.symm

/-- Rewrites a `Fin m` filter cardinality as a `Finset.range m` filter cardinality. -/
theorem card_filter_fin_eq_range (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin m)).filter fun k ↦ P k.val).card =
      ((Finset.range m).filter P).card := by
  refine Finset.card_nbij (fun k ↦ k.val) ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [Finset.mem_range, k.isLt, hk]
  · intro k₁ _ k₂ _ h; exact Fin.ext h
  · intro n hn; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩

/-- Splits `Finset.range m` into `range 4`, `Ico 4 (m - 3)`, and `Ico (m - 3) m` when `10 ≤ m`. -/
theorem card_range_filter_split {m : ℕ} (hm : 10 ≤ m) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range m).filter P).card =
      ((Finset.range 4).filter P).card +
        ((Finset.Ico 4 (m - 3)).filter P).card +
          ((Finset.Ico (m - 3) m).filter P).card := by
  have hunion : Finset.range m =
      Finset.range 4 ∪ (Finset.Ico 4 (m - 3) ∪ Finset.Ico (m - 3) m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range 4) (Finset.Ico 4 (m - 3) ∪ Finset.Ico (m - 3) m) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
  have hd2 : Disjoint (Finset.Ico 4 (m - 3)) (Finset.Ico (m - 3) m) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  have hf1 : Disjoint ((Finset.range 4).filter P)
      (((Finset.Ico 4 (m - 3)).filter P) ∪ ((Finset.Ico (m - 3) m).filter P)) := by
    rw [← Finset.filter_union]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd1
  have hf2 : Disjoint ((Finset.Ico 4 (m - 3)).filter P) ((Finset.Ico (m - 3) m).filter P) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd2
  rw [hunion, Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint hf1,
    Finset.card_union_of_disjoint hf2, add_assoc]

/-- Cardinality of `(Finset.Ico lo hi).filter (· ≤ U)`. -/
theorem card_Ico_filter_le (lo hi U : ℕ) :
    ((Finset.Ico lo hi).filter (· ≤ U)).card = min hi (U + 1) - lo := by
  have heq : (Finset.Ico lo hi).filter (· ≤ U) = Finset.Ico lo (min hi (U + 1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]; omega
  rw [heq, Nat.card_Ico]

/-- Cardinality of `(Finset.Ico lo hi).filter (L ≤ ·)`. -/
theorem card_Ico_filter_ge (lo hi L : ℕ) :
    ((Finset.Ico lo hi).filter (L ≤ ·)).card = hi - max lo L := by
  have heq : (Finset.Ico lo hi).filter (L ≤ ·) = Finset.Ico (max lo L) hi := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff]; omega
  rw [heq, Nat.card_Ico]

/-- Cardinality of `(Finset.Ico lo hi).filter (· = x)`. -/
theorem card_Ico_filter_eq (lo hi x : ℕ) :
    ((Finset.Ico lo hi).filter (· = x)).card = if lo ≤ x ∧ x < hi then 1 else 0 := by
  split_ifs with h
  · have : (Finset.Ico lo hi).filter (· = x) = {x} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [this, Finset.card_singleton]
  · have : (Finset.Ico lo hi).filter (· = x) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      intro ⟨hk, rfl⟩; exact h hk
    rw [this, Finset.card_empty]

end FiberCounting

/-! ### 4. Piecewise-Affine Hexagonal Distance Table and Bellman Certification -/

section HexDistEngine

/-- Piecewise-affine unrolled distance table `(slope, cNeg, cPos, mid)` for a hexagonal strip
graph: asymptotic slope `T.1`, negative/positive ray offset matrices `cNeg`/`cPos` on
`z ≤ -3` and `3 ≤ z`, and exact lookup table `mid` on `z ∈ {-2, -1, 0, 1, 2}`. -/
abbrev HexAffineTable : Type :=
  ℕ × Vector (Vector ℤ 4) 4 × Vector (Vector ℤ 4) 4 × Vector (Vector (Vector ℕ 5) 4) 4

/-- Lookup of the negative-ray affine offset `cNeg(a, b)` in `T : HexAffineTable`. -/
@[expose] def cNegAt (T : HexAffineTable) (a b : Fin 4) : ℤ := (T.2.1[a.1])[b.1]

/-- Lookup of the positive-ray affine offset `cPos(a, b)` in `T : HexAffineTable`. -/
@[expose] def cPosAt (T : HexAffineTable) (a b : Fin 4) : ℤ := (T.2.2.1[a.1])[b.1]

/-- Lookup of the core table entry `mid(a, b, i)` (`i : Fin 5` representing `z = i - 2`). -/
@[expose] def midAt (T : HexAffineTable) (a b : Fin 4) (i : Fin 5) : ℕ :=
  ((T.2.2.2[a.1])[b.1])[i.1]

/-- Evaluation formula for `cNegAt`. -/
lemma cNegAt_apply (T : HexAffineTable) (a b : Fin 4) :
    cNegAt T a b = (T.2.1[a.1])[b.1] := by rfl

/-- Evaluation formula for `cPosAt`. -/
lemma cPosAt_apply (T : HexAffineTable) (a b : Fin 4) :
    cPosAt T a b = (T.2.2.1[a.1])[b.1] := by rfl

/-- Evaluation formula for `midAt`. -/
lemma midAt_apply (T : HexAffineTable) (a b : Fin 4) (i : Fin 5) :
    midAt T a b i = ((T.2.2.2[a.1])[b.1])[i.1] := by rfl

/-- Evaluates the candidate unrolled strip distance `(0, a) → (z, b)` given by `T`. -/
@[expose] def evalHexDist (T : HexAffineTable) (a b : Fin 4) (z : ℤ) : ℕ :=
  if hz1 : z ≤ -3 then ((T.1 : ℤ) * (-z) + cNegAt T a b).toNat
  else if hz2 : 3 ≤ z then ((T.1 : ℤ) * z + cPosAt T a b).toNat
  else midAt T a b ⟨(z + 2).toNat, by omega⟩

/-- Positive-ray closed form for `evalHexDist` when `3 ≤ z`. -/
lemma evalHexDist_pos_eq {T : HexAffineTable} {a b : Fin 4} {z : ℤ} (hz : 3 ≤ z) :
    evalHexDist T a b z = ((T.1 : ℤ) * z + cPosAt T a b).toNat := by
  dsimp [evalHexDist]; split_ifs <;> first | rfl | omega

/-- Negative-ray closed form for `evalHexDist` when `z ≤ -3`. -/
lemma evalHexDist_neg_eq {T : HexAffineTable} {a b : Fin 4} {z : ℤ} (hz : z ≤ -3) :
    evalHexDist T a b z = ((T.1 : ℤ) * (-z) + cNegAt T a b).toNat := by
  dsimp [evalHexDist]; split_ifs; rfl

/-- Matches `evalHexDist T` against a closed-form function `f` by checking the finite core window
`[-2, -1, 0, 1, 2]` and the two asymptotic rays `z ≥ 3` and `z ≤ -3`. -/
theorem evalHexDist_eq_of_ray {T : HexAffineTable} {f : Fin 4 → Fin 4 → ℤ → ℕ}
    (hmid : ∀ a b : Fin 4, ∀ z ∈ ([-2, -1, 0, 1, 2] : List ℤ), evalHexDist T a b z = f a b z)
    (hpos : ∀ a b : Fin 4, ∀ z : ℤ, 3 ≤ z → f a b z = ((T.1 : ℤ) * z + cPosAt T a b).toNat)
    (hneg : ∀ a b : Fin 4, ∀ z : ℤ, z ≤ -3 →
      f a b z = ((T.1 : ℤ) * (-z) + cNegAt T a b).toNat)
    (a b : Fin 4) (z : ℤ) : evalHexDist T a b z = f a b z := by
  rcases (by omega : z ≤ -3 ∨ (-2 ≤ z ∧ z ≤ 2) ∨ 3 ≤ z) with hz | hz | hz
  · rw [evalHexDist_neg_eq hz, hneg a b z hz]
  · exact hmid a b z (by rcases (by omega : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2) with
      rfl | rfl | rfl | rfl | rfl <;> simp)
  · rw [evalHexDist_pos_eq hz, hpos a b z hz]

/-- Finite list of nonzero-step edge triples `(b, c, δ)` (`δ ∈ {-1, 0, 1}`) of `hexStep G`. -/
@[expose] def hexStepList (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    List (Fin 4 × Fin 4 × ℤ) :=
  (List.finRange 4).flatMap fun b ↦ (List.finRange 4).flatMap fun c ↦
    ([-1, 0, 1] : List ℤ).filterMap fun δ ↦ if hexStep G b c δ then some (b, c, δ) else none

private lemma mem_hexStepList_iff {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj] {b c : Fin 4}
    {δ : ℤ} : (b, c, δ) ∈ hexStepList G ↔ (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧ hexStep G b c δ := by
  simp only [hexStepList, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, y, d, hd, hs⟩; split_ifs at hs with hst; cases hs; exact ⟨hd, hst⟩
  · rintro ⟨hd, hs⟩; exact ⟨b, c, δ, hd, by rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]⟩

private lemma hexStep_in_list {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {b c : Fin 4} {δ : ℤ} (h : hexStep G b c δ) : (b, c, δ) ∈ hexStepList G :=
  mem_hexStepList_iff.mpr ⟨by have := abs_le.mp (hexStep_abs_le_one b c δ h); omega, h⟩

private lemma mem_coreZs_of_bounds {z : ℤ} (h1 : -4 ≤ z) (h2 : z ≤ 4) :
    z ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ) := by
  rcases (by omega : z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨
      z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

/-- Checks Bellman optimality, ray monotonicity, `d 0 ≤ d 2`, boundary cutoffs at `m = 10`, and
linear-regime bounds at `m = 14` for `T` against `G`. -/
@[expose] def isValidFor (T : HexAffineTable) (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] : Bool :=
  let steps := hexStepList G; let fin4 := List.finRange 4
  decide (0 < T.1) && fin4.all (fun a ↦ midAt T a a 2 == 0) &&
  fin4.all (fun a ↦ fin4.all fun b ↦
    decide (0 ≤ (T.1 : ℤ) * 3 + cPosAt T a b ∧ 0 ≤ (T.1 : ℤ) * 3 + cNegAt T a b)) &&
  fin4.all (fun a ↦ steps.all fun ⟨b, c, δ⟩ ↦
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).all
        (fun z ↦ decide (evalHexDist T a c (z + δ) ≤ evalHexDist T a b z + 1)) &&
    decide ((T.1 : ℤ) * δ + cPosAt T a c ≤ cPosAt T a b + 1) &&
    decide ((T.1 : ℤ) * (-δ) + cNegAt T a c ≤ cNegAt T a b + 1)) &&
  fin4.all (fun a ↦ fin4.all fun b ↦
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).all (fun z ↦
      if z == 0 && a == b then true
      else steps.any fun ⟨c, b', δ⟩ ↦
        b' == b && decide (evalHexDist T a b z = evalHexDist T a c (z - δ) + 1)) &&
    steps.any (fun ⟨c, b', δ⟩ ↦
      b' == b && decide ((T.1 : ℤ) * δ + cPosAt T a b = cPosAt T a c + 1)) &&
    steps.any (fun ⟨c, b', δ⟩ ↦
      b' == b && decide ((T.1 : ℤ) * (-δ) + cNegAt T a b = cNegAt T a c + 1))) &&
  fin4.all (fun a ↦ fin4.all fun b ↦
    ([1, 2] : List ℤ).all (fun z ↦ decide (evalHexDist T a b z ≤ evalHexDist T a b (z + 1))) &&
    ([-2, -1] : List ℤ).all (fun z ↦ decide (evalHexDist T a b z ≤ evalHexDist T a b (z - 1))) &&
    decide (evalHexDist T a b 0 ≤ evalHexDist T a b 2)) &&
  fin4.all (fun a ↦ fin4.all fun c ↦
    ([0, 1, 2, 3] : List ℤ).all (fun k ↦
      decide ((evalHexDist T a c k : ℤ) ≤ (T.1 : ℤ) * (10 - k) + cNegAt T a c)) &&
    ([1, 2, 3, 4] : List ℤ).all (fun j ↦
      decide ((evalHexDist T a c (-j) : ℤ) ≤ (T.1 : ℤ) * (10 - j) + cPosAt T a c))) &&
  fin4.all (fun a ↦ fin4.all fun b ↦ fin4.all fun c ↦
    ([0, 1] : List ℕ).all fun δ ↦
      let A₁ := cPosAt T a c; let B₁ := cNegAt T a c
      let A₂ := cPosAt T b c - (T.1 : ℤ) * (δ : ℤ)
      let B₂ := cNegAt T b c + (T.1 : ℤ) * (δ : ℤ)
      ([B₁ - A₁, B₂ - A₁, B₁ - A₂, B₂ - A₂] : List ℤ).all fun D ↦
        ([0, 1] : List ℕ).all fun r ↦
          let n0z := (T.1 : ℤ) * ((14 + r : ℕ) : ℤ) + D
          decide (0 ≤ n0z ∧ 4 ≤ n0z.toNat / (2 * T.1) ∧
            n0z.toNat / (2 * T.1) + 1 ≤ 11 + r ∧
            (n0z.toNat + 2 * T.1 - 1) / (2 * T.1) ≤ 11 + r))

/-- Unpacks all verified conditions from `isValidFor T G = true`. -/
theorem isValidFor_parts {T : HexAffineTable} {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (h : isValidFor T G = true) :
    0 < T.1 ∧
    (∀ a, midAt T a a 2 = 0) ∧
    (∀ a b, 0 ≤ (T.1 : ℤ) * 3 + cPosAt T a b ∧ 0 ≤ (T.1 : ℤ) * 3 + cNegAt T a b) ∧
    (∀ a : Fin 4, ∀ t ∈ hexStepList G,
      (∀ z ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ),
        evalHexDist T a t.2.1 (z + t.2.2) ≤ evalHexDist T a t.1 z + 1) ∧
      (T.1 : ℤ) * t.2.2 + cPosAt T a t.2.1 ≤ cPosAt T a t.1 + 1 ∧
      (T.1 : ℤ) * (-t.2.2) + cNegAt T a t.2.1 ≤ cNegAt T a t.1 + 1) ∧
    (∀ a b : Fin 4,
      (∀ z ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ), (if z = 0 ∧ a = b then true else
        (hexStepList G).any fun t ↦ t.2.1 == b &&
          decide (evalHexDist T a b z = evalHexDist T a t.1 (z - t.2.2) + 1)) = true) ∧
      (∃ t ∈ hexStepList G, t.2.1 = b ∧
        (T.1 : ℤ) * t.2.2 + cPosAt T a b = cPosAt T a t.1 + 1) ∧
      (∃ t ∈ hexStepList G, t.2.1 = b ∧
        (T.1 : ℤ) * (-t.2.2) + cNegAt T a b = cNegAt T a t.1 + 1)) ∧
    (∀ a b : Fin 4,
      (∀ z ∈ ([1, 2] : List ℤ), evalHexDist T a b z ≤ evalHexDist T a b (z + 1)) ∧
      (∀ z ∈ ([-2, -1] : List ℤ), evalHexDist T a b z ≤ evalHexDist T a b (z - 1)) ∧
      evalHexDist T a b 0 ≤ evalHexDist T a b 2) ∧
    (∀ a c : Fin 4,
      (∀ k ∈ ([0, 1, 2, 3] : List ℤ),
        (evalHexDist T a c k : ℤ) ≤ (T.1 : ℤ) * (10 - k) + cNegAt T a c) ∧
      (∀ j ∈ ([1, 2, 3, 4] : List ℤ),
        (evalHexDist T a c (-j) : ℤ) ≤ (T.1 : ℤ) * (10 - j) + cPosAt T a c)) ∧
    (∀ a b c : Fin 4, ∀ δ ∈ ([0, 1] : List ℕ),
      ∀ D ∈ ([cNegAt T a c - cPosAt T a c,
          cNegAt T b c + (T.1 : ℤ) * (δ : ℤ) - cPosAt T a c,
          cNegAt T a c - (cPosAt T b c - (T.1 : ℤ) * (δ : ℤ)),
          cNegAt T b c + (T.1 : ℤ) * (δ : ℤ) -
            (cPosAt T b c - (T.1 : ℤ) * (δ : ℤ))] : List ℤ),
        ∀ r ∈ ([0, 1] : List ℕ),
          let n0z := (T.1 : ℤ) * ((14 + r : ℕ) : ℤ) + D
          0 ≤ n0z ∧ 4 ≤ n0z.toNat / (2 * T.1) ∧
            n0z.toNat / (2 * T.1) + 1 ≤ 11 + r ∧
            (n0z.toNat + 2 * T.1 - 1) / (2 * T.1) ≤ 11 + r) := by
  dsimp only [isValidFor] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, h0⟩, hnonneg⟩, hlip⟩, hpred⟩, hmono⟩, hbdy⟩, hlin⟩ := h
  refine ⟨hs, h0, hnonneg, ?_, ?_, ?_, hbdy, hlin⟩
  · intro a t ht; exact ⟨(hlip a t ht).1.1, (hlip a t ht).1.2, (hlip a t ht).2⟩
  · intro a b; exact ⟨(hpred a b).1.1, (hpred a b).1.2, (hpred a b).2⟩
  · intro a b; exact ⟨(hmono a b).1.1, (hmono a b).1.2, (hmono a b).2⟩

private lemma isValidFor_bellman {T : HexAffineTable} {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (h : isValidFor T G = true) :
    0 < T.1 ∧
    (∀ a, evalHexDist T a a 0 = 0) ∧
    (∀ a b, 0 ≤ (T.1 : ℤ) * 3 + cPosAt T a b ∧ 0 ≤ (T.1 : ℤ) * 3 + cNegAt T a b) ∧
    (∀ a b c : Fin 4, ∀ z δ : ℤ, hexStep G b c δ →
      ((-4 ≤ z ∧ z ≤ 4) → evalHexDist T a c (z + δ) ≤ evalHexDist T a b z + 1) ∧
      (T.1 : ℤ) * δ + cPosAt T a c ≤ cPosAt T a b + 1 ∧
      (T.1 : ℤ) * (-δ) + cNegAt T a c ≤ cNegAt T a b + 1) ∧
    (∀ a : Fin 4, ∀ w : ℤ × Fin 4, w ≠ (0, a) →
      ∃ w' : ℤ × Fin 4, (unrolledStripGraph (hexStep G)).Adj w' w ∧
        evalHexDist T a w.2 w.1 = evalHexDist T a w'.2 w'.1 + 1) := by
  obtain ⟨hs, h0, hnonneg, hlip, hpred, _, _, _⟩ := isValidFor_parts h
  refine ⟨hs, fun a ↦ h0 a, hnonneg, fun a b c z δ hst ↦ ?_, fun a ⟨z₁, b₁⟩ hne ↦ ?_⟩
  · have hL := hlip a (b, c, δ) (hexStep_in_list hst)
    exact ⟨fun hz ↦ hL.1 z (mem_coreZs_of_bounds hz.1 hz.2), hL.2.1, hL.2.2⟩
  · rcases (by omega : z₁ ≤ -5 ∨ (-4 ≤ z₁ ∧ z₁ ≤ 4) ∨ 5 ≤ z₁) with hz | hz | hz
    · obtain ⟨⟨c, b', δ⟩, hmem, hb', heq⟩ := (hpred a b₁).2.2; dsimp at hb' heq; subst hb'
      have hst := (mem_hexStepList_iff.mp hmem).2
      have hbd := abs_le.mp (hexStep_abs_le_one c b' δ hst)
      refine ⟨(z₁ - δ, c),
        ((isSymmStep_hexStep G).unrolledStripGraph_adj_iff _ _).mpr (by simpa using hst), ?_⟩
      rw [evalHexDist_neg_eq (by omega), evalHexDist_neg_eq (by omega)]
      have h1 := (hnonneg a b').2; have h2 := (hnonneg a c).2
      have ha1 : 0 ≤ (T.1 : ℤ) * (-z₁) + cNegAt T a b' := by nlinarith
      have ha2 : 0 ≤ (T.1 : ℤ) * (-(z₁ - δ)) + cNegAt T a c := by nlinarith
      have hmul : (T.1 : ℤ) * (-(z₁ - δ)) + cNegAt T a c + 1 =
          (T.1 : ℤ) * (-z₁) + cNegAt T a b' := by ring_nf at *; linarith
      apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      rw [Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg ha2]; linarith
    · have hP := (hpred a b₁).1 z₁ (mem_coreZs_of_bounds hz.1 hz.2)
      rw [ite_eq_right_iff.mpr fun hcond ↦ absurd (Prod.ext hcond.1 hcond.2.symm) hne] at hP
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hP
      obtain ⟨⟨c, b', δ⟩, hmem, hb', heq⟩ := hP; dsimp at hb' heq; subst hb'
      exact ⟨(z₁ - δ, c), ((isSymmStep_hexStep G).unrolledStripGraph_adj_iff _ _).mpr
        (by simpa using (mem_hexStepList_iff.mp hmem).2), heq⟩
    · obtain ⟨⟨c, b', δ⟩, hmem, hb', heq⟩ := (hpred a b₁).2.1; dsimp at hb' heq; subst hb'
      have hst := (mem_hexStepList_iff.mp hmem).2
      have hbd := abs_le.mp (hexStep_abs_le_one c b' δ hst)
      refine ⟨(z₁ - δ, c),
        ((isSymmStep_hexStep G).unrolledStripGraph_adj_iff _ _).mpr (by simpa using hst), ?_⟩
      rw [evalHexDist_pos_eq (by omega), evalHexDist_pos_eq (by omega)]
      have h1 := (hnonneg a b').1; have h2 := (hnonneg a c).1
      have ha1 : 0 ≤ (T.1 : ℤ) * z₁ + cPosAt T a b' := by nlinarith
      have ha2 : 0 ≤ (T.1 : ℤ) * (z₁ - δ) + cPosAt T a c := by nlinarith
      have hmul : (T.1 : ℤ) * (z₁ - δ) + cPosAt T a c + 1 =
          (T.1 : ℤ) * z₁ + cPosAt T a b' := by ring_nf at *; linarith
      apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      rw [Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg ha2]; linarith

/-- Proves exact unrolled strip distances `(unrolledStripGraph (hexStep G)).dist (0, a) (z, b)`
via Bellman optimality whenever `isValidFor T G = true`. -/
theorem hexDist_eq_of_isValidFor {T : HexAffineTable} {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (h : isValidFor T G = true) (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep G)).dist (0, a) (z, b) = evalHexDist T a b z := by
  obtain ⟨hs, h0, hnonneg, hlip, hpred⟩ := isValidFor_bellman h
  refine dist_eq_of_bellman (u := (0, a)) (f := fun w ↦ evalHexDist T a w.2 w.1) (h0 a)
    ?_ (hpred a) (z, b)
  rintro ⟨z₁, b₁⟩ ⟨z₂, b₂⟩ hadj
  rw [(isSymmStep_hexStep G).unrolledStripGraph_adj_iff] at hadj
  set δ := z₂ - z₁; have hzd : z₂ = z₁ + δ := by omega
  have hbd := abs_le.mp (hexStep_abs_le_one b₁ b₂ δ hadj); rw [hzd]
  rcases (by omega : z₁ ≤ -5 ∨ (-4 ≤ z₁ ∧ z₁ ≤ 4) ∨ 5 ≤ z₁) with hz | hz | hz
  · rw [evalHexDist_neg_eq (by omega), evalHexDist_neg_eq (by omega)]
    have h1 := (hnonneg a b₁).2; have h2 := (hnonneg a b₂).2
    have hL := (hlip a b₁ b₂ z₁ δ hadj).2.2
    have ha1 : 0 ≤ (T.1 : ℤ) * (-z₁) + cNegAt T a b₁ := by nlinarith
    have ha2 : 0 ≤ (T.1 : ℤ) * (-(z₁ + δ)) + cNegAt T a b₂ := by nlinarith
    rw [← Int.ofNat_le]; push_cast
    rw [Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg ha2]; ring_nf at *; linarith
  · exact (hlip a b₁ b₂ z₁ δ hadj).1 hz
  · rw [evalHexDist_pos_eq (by omega), evalHexDist_pos_eq (by omega)]
    have h1 := (hnonneg a b₁).1; have h2 := (hnonneg a b₂).1
    have hL := (hlip a b₁ b₂ z₁ δ hadj).2.1
    have ha1 : 0 ≤ (T.1 : ℤ) * z₁ + cPosAt T a b₁ := by nlinarith
    have ha2 : 0 ≤ (T.1 : ℤ) * (z₁ + δ) + cPosAt T a b₂ := by nlinarith
    rw [← Int.ofNat_le]; push_cast
    rw [Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg ha2]; ring_nf at *; linarith

/-- Transfers connectedness of `unrolledStripGraph (hexStep G)` from `isValidFor T G = true`. -/
theorem connected_unrolledStrip_of_isValidFor {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true) :
    (unrolledStripGraph (hexStep G)).Connected :=
  connected_of_bellman (0, 0) ((isValidFor_bellman h).2.2.2.2 0)

/-- Transfers connectedness of `periodicStripGraph (hexStep G) m` from `isValidFor T G = true` for
all `2 ≤ m`. -/
theorem connected_periodicStrip_of_isValidFor {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true) {m : ℕ} (hm : 2 ≤ m) :
    (periodicStripGraph (hexStep G) m).Connected :=
  periodicStripGraph_connected hm hexStep_abs_le_one (connected_unrolledStrip_of_isValidFor h)

private lemma isValidFor_strip_mono {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true) :
    (∀ a b, ∀ z : ℤ, 1 ≤ z → evalHexDist T a b z ≤ evalHexDist T a b (z + 1)) ∧
    (∀ a b, ∀ z : ℤ, z ≤ -1 → evalHexDist T a b z ≤ evalHexDist T a b (z - 1)) ∧
    (∀ a b, evalHexDist T a b 0 ≤ evalHexDist T a b 2) := by
  obtain ⟨hs, _, hnonneg, _, _, hmono, _, _⟩ := isValidFor_parts h
  refine ⟨fun x y z hz ↦ ?_, fun x y z hz ↦ ?_, fun x y ↦ (hmono x y).2.2⟩
  · rcases (by omega : z = 1 ∨ z = 2 ∨ 3 ≤ z) with rfl | rfl | hz3
    · exact (hmono x y).1 1 (by simp)
    · exact (hmono x y).1 2 (by simp)
    · rw [evalHexDist_pos_eq hz3, evalHexDist_pos_eq (by omega)]
      have hx := (hnonneg x y).1
      have ha1 : 0 ≤ (T.1 : ℤ) * z + cPosAt T x y := by nlinarith
      have ha2 : 0 ≤ (T.1 : ℤ) * (z + 1) + cPosAt T x y := by nlinarith
      rw [← Int.ofNat_le, Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg ha2]; nlinarith
  · rcases (by omega : z = -1 ∨ z = -2 ∨ z ≤ -3) with rfl | rfl | hz3
    · exact (hmono x y).2.1 (-1) (by simp)
    · exact (hmono x y).2.1 (-2) (by simp)
    · rw [evalHexDist_neg_eq hz3, evalHexDist_neg_eq (by omega)]
      have hx := (hnonneg x y).2
      have ha1 : 0 ≤ (T.1 : ℤ) * (-z) + cNegAt T x y := by nlinarith
      have ha2 : 0 ≤ (T.1 : ℤ) * (-(z - 1)) + cNegAt T x y := by nlinarith
      rw [← Int.ofNat_le, Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg ha2]; nlinarith

/-- Periodic-strip distance formula induced by `isValidFor T G = true` for all `2 ≤ m`. -/
theorem hexStrip_dist_eq_min_of_isValidFor {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true)
    {m : ℕ} (hm : 2 ≤ m) (a b : Fin 4) (k : Fin m) :
    (periodicStripGraph (hexStep G) m).dist (⟨0, by omega⟩, a) (k, b) =
      min (evalHexDist T a b (k.val : ℤ)) (evalHexDist T a b ((k.val : ℤ) - (m : ℤ))) :=
  have ⟨hpos, hneg, h02⟩ := isValidFor_strip_mono h
  hexStrip_dist_eq_min (connected_unrolledStrip_of_isValidFor h)
    (hexDist_eq_of_isValidFor h) hpos hneg h02 hm a b k

/-- Pairwise periodic-strip distance formula induced by `isValidFor T G = true` for `2 ≤ m`. -/
theorem hexStrip_dist_pair_eq_min_of_isValidFor {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true)
    {m : ℕ} (hm : 2 ≤ m) (u v : Fin m × Fin 4) :
    (periodicStripGraph (hexStep G) m).dist u v =
      let k := intModFin (by omega : 0 < m) ((v.1.val : ℤ) - (u.1.val : ℤ))
      min (evalHexDist T u.2 v.2 (k.val : ℤ)) (evalHexDist T u.2 v.2 ((k.val : ℤ) - (m : ℤ))) :=
  have ⟨hpos, hneg, h02⟩ := isValidFor_strip_mono h
  hexStrip_dist_pair_eq_min (connected_unrolledStrip_of_isValidFor h)
    (hexDist_eq_of_isValidFor h) hpos hneg h02 hm u v

end HexDistEngine

end Papers.arxiv_2105_07808
