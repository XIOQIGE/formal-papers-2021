module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krzyziński, Paweł Rzążewski, Szymon
   Tur, "Coloring squares of planar graphs with small maximum degree", arXiv:2105.11235,
   https://arxiv.org/abs/2105.11235. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Core Definitions for Distance-2 Coloring of Planar Graphs (`arXiv:2105.11235v1`)

Defines the distance-2 adjacency characterization (`distLeTwo`), minimal counterexamples to
$\chi_2(G) \le 3\Delta + 4$ (`IsMinimalCounterexample`), face-degree and vertex-type predicates
from Sections 2–3 (`faceLen`, `IsThreeFace`, `IsFourFace`, `IsFourPlusFace`, `IsFivePlusFace`,
`IsWeirdFace`, `IsBadNeighbor`, `IsVeryBadNeighbor`), and initial and final charges under
discharging rules `R1`–`R6` (`initChargeV`, `initChargeF`, `finalChargeV`, `finalChargeF`).

## Main declarations

* `distLeTwo`, `graphPower_two_adj_iff_distLeTwo`, `IsMinimalCounterexample`.
* `FaceOrbit`, `faceLen`, `faceOrbitLen`, `IsThreeFace`, `IsFourFace`, `IsFourPlusFace`,
  `IsFivePlusFace`, `IsWeirdFace`, `IsWeirdFaceOrbit`, `IncidentVF`, `IsBadNeighbor`,
  `IsVeryBadNeighbor`.
* `initChargeV`, `initChargeF`, `transferVF`, `transferFV`, `transferVV`, `finalChargeV`,
  `finalChargeF`.

## Source correspondence

Corresponds to `preliminaries.tex`, `main.tex` (Section 3),
`forbidden_configurations.tex`, and `discharging.tex` (`arXiv:2105.11235v1`):
* `preliminaries.tex` — `distLeTwo`, `faceLen`, `IsThreeFace`, `IsFourFace`, `IsFourPlusFace`,
  `IsFivePlusFace`, `IncidentVF`.
* `main.tex` (Section 3) — `IsMinimalCounterexample`.
* `forbidden_configurations.tex` — `IsWeirdFace`, `IsBadNeighbor`, `IsVeryBadNeighbor`.
* `discharging.tex` — `initChargeV`, `initChargeF`, `transferVF`, `transferFV`, `transferVV`,
  `finalChargeV`, `finalChargeF`.

## Formalization notes

None.
-/

@[expose] public section

open Equiv Equiv.Perm SimpleGraph

namespace Papers.arxiv_2105_11235

/-! ### 1. Distance-at-Most-2 Characterization and Minimal Counterexamples -/

section DistanceTwo

variable {V : Type*}

/-- Two vertices `u` and `v` in `G` are at graph distance at most `2` if they are equal, adjacent,
or share a common neighbor. -/
def distLeTwo (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v

/-- Definitional expansion of `distLeTwo`. -/
lemma distLeTwo_def (G : SimpleGraph V) (u v : V) :
    distLeTwo G u v = (u = v ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v) := rfl

@[simp]
theorem distLeTwo_self (G : SimpleGraph V) (u : V) : distLeTwo G u u :=
  Or.inl rfl

theorem distLeTwo.symm {G : SimpleGraph V} {u v : V} (h : distLeTwo G u v) :
    distLeTwo G v u := by
  rcases h with rfl | hadj | ⟨w, huw, hwv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hadj.symm)
  · exact Or.inr (Or.inr ⟨w, hwv.symm, huw.symm⟩)

theorem distLeTwo_comm (G : SimpleGraph V) (u v : V) :
    distLeTwo G u v ↔ distLeTwo G v u :=
  ⟨distLeTwo.symm, distLeTwo.symm⟩

/-- Extended distance `G.edist u v ≤ 2` holds if and only if `distLeTwo G u v`. -/
theorem edist_le_two_iff_distLeTwo (G : SimpleGraph V) (u v : V) :
    G.edist u v ≤ 2 ↔ distLeTwo G u v := by
  constructor
  · intro h
    have hr : G.Reachable u v := G.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) h)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hdist : G.dist u v ≤ 2 := by
      have hcoe : (G.dist u v : ℕ∞) ≤ (2 : ℕ) := by
        rw [hr.coe_dist_eq_edist]
        exact h
      exact ENat.natCast_le_natCast.mp hcoe
    rw [← hp] at hdist
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ b _ hab q =>
      cases q with
      | nil => exact Or.inr (Or.inl hab)
      | @cons _ c _ hbc r =>
        cases r with
        | nil => exact Or.inr (Or.inr ⟨b, hab, hbc⟩)
        | cons _ _ => simp at hdist
  · rintro (rfl | hadj | ⟨w, huw, hwv⟩)
    · simp
    · exact (Walk.edist_le hadj.toWalk).trans (by simp)
    · exact (Walk.edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans (by simp)

/-- Adjacency in `G.graphPower 2` holds iff `u ≠ v` and `distLeTwo G u v`. -/
theorem graphPower_two_adj_iff_distLeTwo (G : SimpleGraph V) (u v : V) :
    (G.graphPower 2).Adj u v ↔ u ≠ v ∧ distLeTwo G u v := by
  rw [SimpleGraph.graphPower_adj, Nat.cast_ofNat, edist_le_two_iff_distLeTwo]

/-- A finite simple graph `G` with `G.maxDegree ≤ Δ` is a **minimal counterexample** to
$\chi_2(G) \le 3\Delta + 4$ if `G` is Wagner-planar, `(G.graphPower 2)` is not
`(3 * Δ + 4)`-colorable, and every Wagner-planar graph `H` on a finite vertex set with
`H.maxDegree ≤ Δ` and strictly smaller `|V(H)| + |E(H)|` admits a `(3 * Δ + 4)`-coloring of
`H.graphPower 2`. -/
def IsMinimalCounterexample (Δ : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsWagnerPlanar ∧ G.maxDegree ≤ Δ ∧ ¬ (G.graphPower 2).Colorable (3 * Δ + 4) ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsWagnerPlanar → H.maxDegree ≤ Δ →
        Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
        (H.graphPower 2).Colorable (3 * Δ + 4)

/-- Definitional expansion of `IsMinimalCounterexample`. -/
lemma isMinimalCounterexample_def (Δ : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMinimalCounterexample Δ G =
      (G.IsWagnerPlanar ∧ G.maxDegree ≤ Δ ∧ ¬ (G.graphPower 2).Colorable (3 * Δ + 4) ∧
        ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          H.IsWagnerPlanar → H.maxDegree ≤ Δ →
            Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
            (H.graphPower 2).Colorable (3 * Δ + 4)) := rfl

/-- Universe-polymorphic minimality specialization for `IsMinimalCounterexample`. -/
theorem IsMinimalCounterexample.colorable_of_lt {Δ : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsWagnerPlanar) (hΔ : H.maxDegree ≤ Δ)
    (hlt : Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card) :
    (H.graphPower 2).Colorable (3 * Δ + 4) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  have hIso : H ≃g H' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [H', SimpleGraph.map_adj]
        exact ⟨fun ⟨_, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
          fun hadj ↦ ⟨a, b, hadj, rfl, rfl⟩⟩ }
  have hH' : H'.IsWagnerPlanar := (hIso.isWagnerPlanar_iff).mp hH
  have hΔ' : H'.maxDegree ≤ Δ := by rw [← hIso.maxDegree_eq]; exact hΔ
  have hcardE : H'.edgeFinset.card = H.edgeFinset.card := hIso.symm.card_edgeFinset_eq
  have hlt' : Fintype.card (Fin (Fintype.card W)) + H'.edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
    rw [Fintype.card_fin, hcardE]; exact hlt
  obtain ⟨c'⟩ := hG.2.2.2 (Fin (Fintype.card W)) H' hH' hΔ' hlt'
  exact ⟨c'.comp (SimpleGraph.Iso.graphPower hIso 2).toHom⟩

end DistanceTwo

/-! ### 2. Faces, Boundary Degrees, Weird Faces, and Bad / Very Bad Neighbors -/

section FacesAndNeighbors

variable {V : Type*}

/-- The set of faces of a combinatorial planar rotation system `P`, realized as the quotient of
darts by `P.facePerm`-cycles. -/
abbrev FaceOrbit {G : SimpleGraph V} (P : PlanarRotation G) : Type _ :=
  Quotient (SameCycle.setoid P.facePerm)

/-- The boundary walk length (degree) of the face cycle containing dart `d`. -/
noncomputable def faceLen {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) : ℕ :=
  Function.minimalPeriod P.facePerm d

/-- Definitional expansion of `faceLen`. -/
lemma faceLen_def {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    faceLen P d = Function.minimalPeriod P.facePerm d := rfl

/-- Advancing one step along `P.facePerm` preserves `faceLen`. -/
theorem faceLen_facePerm [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    faceLen P (P.facePerm d) = faceLen P d := by
  have : Finite G.Dart := Finite.of_injective (fun x : G.Dart ↦ x.toProd) Dart.ext
  exact Function.minimalPeriod_apply (P.facePerm.injective.mem_periodicPts d)

/-- Stepping backward one step along `P.facePerm` preserves `faceLen`. -/
theorem faceLen_facePerm_inv [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    faceLen P (P.facePerm⁻¹ d) = faceLen P d := by
  have h := faceLen_facePerm P (P.facePerm⁻¹ d)
  rw [Perm.inv_def, P.facePerm.apply_symm_apply] at h
  exact h.symm

private theorem faceLen_zpow [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) (k : ℤ)
    (d : G.Dart) : faceLen P ((P.facePerm ^ k) d) = faceLen P d := by
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, ih, faceLen_facePerm]
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih, faceLen_facePerm_inv]

/-- Two darts in the same `P.facePerm`-cycle have equal `faceLen`. -/
theorem faceLen_congr [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) {d₁ d₂ : G.Dart}
    (h : P.facePerm.SameCycle d₁ d₂) : faceLen P d₁ = faceLen P d₂ := by
  obtain ⟨k, rfl⟩ := h
  exact (faceLen_zpow P k d₁).symm

/-- The boundary length (degree) of a face orbit `f : FaceOrbit P`. -/
noncomputable def faceOrbitLen [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) :
    FaceOrbit P → ℕ :=
  Quotient.lift (faceLen P) fun _ _ h ↦ faceLen_congr P h

@[simp]
theorem faceOrbitLen_mk [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    faceOrbitLen P (Quotient.mk _ d) = faceLen P d := rfl

/-- A dart `d` lies on a `3`-face if its face cycle has length `3`. -/
def IsThreeFace {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) : Prop :=
  faceLen P d = 3

/-- A dart `d` lies on a `4`-face if its face cycle has length `4`. -/
def IsFourFace {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) : Prop :=
  faceLen P d = 4

/-- A dart `d` lies on a `4⁺`-face if its face cycle has length at least `4`. -/
def IsFourPlusFace {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) : Prop :=
  4 ≤ faceLen P d

/-- A dart `d` lies on a `5⁺`-face if its face cycle has length at least `5`. -/
def IsFivePlusFace {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) : Prop :=
  5 ≤ faceLen P d

/-- A `3`-face is **weird** if its three boundary vertices consist of one `4`-vertex and two
`6⁺`-vertices. -/
def IsWeirdFace [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (d : G.Dart) : Prop :=
  IsThreeFace P d ∧
    let u := d.fst
    let v := (P.facePerm d).fst
    let w := (P.facePerm (P.facePerm d)).fst
    (G.degree u = 4 ∧ 6 ≤ G.degree v ∧ 6 ≤ G.degree w) ∨
      (6 ≤ G.degree u ∧ G.degree v = 4 ∧ 6 ≤ G.degree w) ∨
      (6 ≤ G.degree u ∧ 6 ≤ G.degree v ∧ G.degree w = 4)

/-- `IsWeirdFace` is invariant under advancing one step along `P.facePerm`. -/
theorem isWeirdFace_facePerm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (d : G.Dart) :
    IsWeirdFace G P (P.facePerm d) ↔ IsWeirdFace G P d := by
  have hlen : IsThreeFace P (P.facePerm d) ↔ IsThreeFace P d := by
    simp only [IsThreeFace, faceLen_facePerm]
  refine ⟨fun ⟨h3, hdeg⟩ ↦ ?_, fun ⟨h3, hdeg⟩ ↦ ?_⟩
  · have h3' := hlen.mp h3
    have hfix : P.facePerm (P.facePerm (P.facePerm d)) = d := by
      have h := Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
      rw [← faceLen_def, h3'] at h
      simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using h
    refine ⟨h3', ?_⟩
    dsimp only at hdeg ⊢
    rw [hfix] at hdeg
    tauto
  · have hfix : P.facePerm (P.facePerm (P.facePerm d)) = d := by
      have h := Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
      rw [← faceLen_def, h3] at h
      simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using h
    refine ⟨hlen.mpr h3, ?_⟩
    dsimp only at hdeg ⊢
    rw [hfix]
    tauto

/-- `IsWeirdFace` is invariant under stepping backward one step along `P.facePerm`. -/
theorem isWeirdFace_facePerm_inv [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (d : G.Dart) :
    IsWeirdFace G P (P.facePerm⁻¹ d) ↔ IsWeirdFace G P d := by
  have h := isWeirdFace_facePerm G P (P.facePerm⁻¹ d)
  rw [Perm.inv_def, P.facePerm.apply_symm_apply] at h
  exact h.symm

private theorem isWeirdFace_zpow [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (k : ℤ) (d : G.Dart) :
    IsWeirdFace G P ((P.facePerm ^ k) d) ↔ IsWeirdFace G P d := by
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, ih, isWeirdFace_facePerm]
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih, isWeirdFace_facePerm_inv]

/-- `IsWeirdFace` is constant along `P.facePerm`-cycles. -/
theorem isWeirdFace_congr [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) {d₁ d₂ : G.Dart} (h : P.facePerm.SameCycle d₁ d₂) :
    IsWeirdFace G P d₁ ↔ IsWeirdFace G P d₂ := by
  obtain ⟨k, rfl⟩ := h
  exact (isWeirdFace_zpow G P k d₁).symm

/-- Face-orbit predicate for weird `3`-faces. -/
def IsWeirdFaceOrbit [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) : FaceOrbit P → Prop :=
  Quotient.lift (IsWeirdFace G P) fun _ _ h ↦ propext (isWeirdFace_congr G P h)

@[simp]
theorem isWeirdFaceOrbit_mk [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (d : G.Dart) :
    IsWeirdFaceOrbit G P (Quotient.mk _ d) ↔ IsWeirdFace G P d := Iff.rfl

/-- Vertex `v` is incident to face orbit `f` if some dart in `f` has tail `v`. -/
def IncidentVF {G : SimpleGraph V} (P : PlanarRotation G) (v : V) (f : FaceOrbit P) : Prop :=
  ∃ d : G.Dart, d.fst = v ∧ Quotient.mk _ d = f

/-- A neighbor `u` of `v` is a **bad neighbor of `v`** if `deg(u) = 5`, `u` is incident to four
`3`-faces and one `4⁺`-face `f`, and `v` and `u` are consecutive along the boundary of `f`. -/
def IsBadNeighbor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (v u : V) : Prop :=
  G.Adj v u ∧ G.degree u = 5 ∧
    ∃ d : G.Dart, d.fst = u ∧ ((P.facePerm d).fst = v ∨ (P.facePerm⁻¹ d).fst = v) ∧
      IsFourPlusFace P d ∧ ∀ d' : G.Dart, d'.fst = u → ¬ P.facePerm.SameCycle d' d →
        IsThreeFace P d'

/-- A neighbor `u` of `v` is a **very bad neighbor of `v`** if `deg(u) = 5` and all faces
incident to `u` are `3`-faces. -/
def IsVeryBadNeighbor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (v u : V) : Prop :=
  G.Adj v u ∧ G.degree u = 5 ∧ ∀ d : G.Dart, d.fst = u → IsThreeFace P d

end FacesAndNeighbors

/-! ### 3. Initial Charges, Discharging Rules `R1`–`R6`, and Final Charges -/

section DischargingDefs

variable {V : Type*} [Fintype V]

/-- Initial vertex charge `w(v) = deg(v) - 4`. -/
def initChargeV (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  (G.degree v : ℚ) - 4

/-- Initial face charge `w(f) = deg(f) - 4`. -/
noncomputable def initChargeF {G : SimpleGraph V} (P : PlanarRotation G) (f : FaceOrbit P) : ℚ :=
  (faceOrbitLen P f : ℚ) - 4

/-- Charge sent from vertex `u` to face `f` under rules `R1` and `R2`:
`5⁺`-vertices send `1/3` to each incident `3`-face (`R1`), and `6⁺`-vertices send an additional
`1/6` to each incident weird `3`-face (`R2`). -/
noncomputable def transferVF (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (u : V) (f : FaceOrbit P) : ℚ := by
  classical
  exact if IncidentVF P u f then
    (if 5 ≤ G.degree u ∧ faceOrbitLen P f = 3 then (1 / 3 : ℚ) else 0) +
      (if 6 ≤ G.degree u ∧ IsWeirdFaceOrbit G P f then (1 / 6 : ℚ) else 0)
  else 0

/-- Charge sent from face `f` to vertex `u` under rule `R3`:
every `5⁺`-face sends `1/2` to each incident `3`-vertex. -/
noncomputable def transferFV (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) (u : V) : ℚ := by
  classical
  exact if IncidentVF P u f ∧ 5 ≤ faceOrbitLen P f ∧ G.degree u = 3 then (1 / 2 : ℚ) else 0

/-- Charge sent from vertex `u` to vertex `v` under rules `R4`, `R5`, and `R6`:
`6`-vertices send `1/6` to each bad neighbor (`R4`), `7⁺`-vertices send `1/3` to each bad
neighbor (`R5`), and `7⁺`-vertices send `1/6` to each very bad neighbor (`R6`). -/
noncomputable def transferVV (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (u v : V) : ℚ := by
  classical
  exact (if G.degree u = 6 ∧ IsBadNeighbor G P u v then (1 / 6 : ℚ) else 0) +
    (if 7 ≤ G.degree u ∧ IsBadNeighbor G P u v then (1 / 3 : ℚ) else 0) +
    (if 7 ≤ G.degree u ∧ IsVeryBadNeighbor G P u v then (1 / 6 : ℚ) else 0)

/-- Final vertex charge `w'(v)` after applying discharging rules `R1`–`R6`. -/
noncomputable def finalChargeV (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (v : V) : ℚ := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  exact initChargeV G v +
    (∑ f : FaceOrbit P, transferFV G P f v) +
    (∑ u : V, transferVV G P u v) -
    (∑ f : FaceOrbit P, transferVF G P v f) -
    (∑ w : V, transferVV G P v w)

/-- Final face charge `w'(f)` after applying discharging rules `R1`–`R6`. -/
noncomputable def finalChargeF (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) : ℚ := by
  classical
  exact initChargeF P f +
    (∑ u : V, transferVF G P u f) -
    (∑ u : V, transferFV G P f u)

end DischargingDefs

end Papers.arxiv_2105_11235
