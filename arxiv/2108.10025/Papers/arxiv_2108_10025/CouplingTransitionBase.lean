module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.ClusterProps

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Axis-Aligned Box Infrastructure, Edge-Disjointness, and Independent Trial Partitions

This module supplies the shared geometric, parity, and probabilistic primitives used in
`CouplingTransition.lean`:
- Axis-aligned rectangular boxes `bccAxisBox d a blo bhi clo chi` and finite `Finset` counterparts
  `bccAxisFinBox`, together with penultimate-coordinate reflection `bccSpatialFlipPenult`.
- Vertex-disjointness and coordinate-threshold edge-disjointness for `bccVertexEdges`.
- Parity inheritance on `BCCVertex d` and modular vertical-height selection.
- Local oriented-box probabilities `case1Alpha`, `case2Alpha` (with positivity and parameter
  existence `exists_case1_mStar_nStar`, `exists_case2_mStar_nStar`).
- General independent-trial bound `measureReal_ge_of_separated_trials`, height-ascending
  first-match partitioning `measureReal_gt_of_firstHeightPartition`, and finite-box
  continuity/monotonicity `exists_delta_of_strict_coupling_at_p`.

## Main declarations

- `bccAxisBox`, `bccAxisFinBox`, `bccSpatialFlipPenult`: axis-aligned boxes and penultimate
  coordinate reflection.
- `disjoint_bccVertexEdges_of_disjoint`, `disjoint_bccVertexEdges_lastCoord_le_ge`,
  `disjoint_bccVertexEdges_coord_le_ge`, `disjoint_bccLInfDist_ball_of_sep`: edge-disjointness
  lemmas.
- `case1Alpha`, `case2Alpha`, `exists_case1_mStar_nStar`, `exists_case2_mStar_nStar`: oriented-box
  coupling constants.
- `measureReal_ge_of_separated_trials`, `heightSortedList`,
  `measureReal_gt_of_firstHeightPartition`, `exists_delta_of_strict_coupling_at_p`: reusable
  probabilistic partition and perturbation lemmas.

## Source correspondence

Supports Appendix A.2–A.5 and Appendix A.7 of Pinaki Mandal and Souvik Roy, *"On percolation in
a generalized backbend process"*, `arXiv:2108.10025v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Axis-Aligned Boxes and Penultimate Coordinate Reflection -/

section AxisBoxesAndSymmetries

/-- Lower integer endpoint vector for axis-aligned box
$B([-a, a]^{d - 2} \times [\mathrm{blo}, \mathrm{bhi}] \times [\mathrm{clo}, \mathrm{chi}])$. -/
def bccAxisLo (d : ℕ) (a blo clo : ℤ) : Fin d → ℤ := fun i ↦
  if i.1 < d - 2 then -a else if i.1 < d - 1 then blo else clo

theorem bccAxisLo_def (d : ℕ) (a blo clo : ℤ) :
    bccAxisLo d a blo clo =
      fun i ↦ if i.1 < d - 2 then -a else if i.1 < d - 1 then blo else clo := (rfl)

@[simp, grind =]
theorem bccAxisLo_apply (d : ℕ) (a blo clo : ℤ) (i : Fin d) :
    bccAxisLo d a blo clo i =
      if i.1 < d - 2 then -a else if i.1 < d - 1 then blo else clo := (rfl)

/-- Upper integer endpoint vector for axis-aligned box
$B([-a, a]^{d - 2} \times [\mathrm{blo}, \mathrm{bhi}] \times [\mathrm{clo}, \mathrm{chi}])$. -/
def bccAxisHi (d : ℕ) (a bhi chi : ℤ) : Fin d → ℤ := fun i ↦
  if i.1 < d - 2 then a else if i.1 < d - 1 then bhi else chi

theorem bccAxisHi_def (d : ℕ) (a bhi chi : ℤ) :
    bccAxisHi d a bhi chi =
      fun i ↦ if i.1 < d - 2 then a else if i.1 < d - 1 then bhi else chi := (rfl)

@[simp, grind =]
theorem bccAxisHi_apply (d : ℕ) (a bhi chi : ℤ) (i : Fin d) :
    bccAxisHi d a bhi chi i =
      if i.1 < d - 2 then a else if i.1 < d - 1 then bhi else chi := (rfl)

/-- Axis-aligned box
$B([-a, a]^{d - 2} \times [\mathrm{blo}, \mathrm{bhi}] \times [\mathrm{clo}, \mathrm{chi}])
\subseteq \mathbb{V}$ (for $d \ge 2$). -/
def bccAxisBox (d : ℕ) (a blo bhi clo chi : ℤ) : Set (BCCVertex d) :=
  {x | (∀ i : Fin d, i.1 < d - 2 → |x.1 i| ≤ a) ∧
    (∀ _ : 2 ≤ d, blo ≤ x.1 ⟨d - 2, by omega⟩ ∧ x.1 ⟨d - 2, by omega⟩ ≤ bhi) ∧
    clo ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ chi}

theorem bccAxisBox_def (d : ℕ) (a blo bhi clo chi : ℤ) :
    bccAxisBox d a blo bhi clo chi =
      {x | (∀ i : Fin d, i.1 < d - 2 → |x.1 i| ≤ a) ∧
        (∀ _ : 2 ≤ d, blo ≤ x.1 ⟨d - 2, by omega⟩ ∧ x.1 ⟨d - 2, by omega⟩ ≤ bhi) ∧
        clo ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ chi} := (rfl)

@[simp, grind =]
theorem mem_bccAxisBox_iff {d : ℕ} {a blo bhi clo chi : ℤ} {x : BCCVertex d} :
    x ∈ bccAxisBox d a blo bhi clo chi ↔
      (∀ i : Fin d, i.1 < d - 2 → |x.1 i| ≤ a) ∧
        (∀ _ : 2 ≤ d, blo ≤ x.1 ⟨d - 2, by omega⟩ ∧ x.1 ⟨d - 2, by omega⟩ ≤ bhi) ∧
        clo ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ chi := (Iff.rfl)

/-- Finite `Finset` corresponding to `bccAxisBox d a blo bhi clo chi` for $d \ge 2$. -/
def bccAxisFinBox (d : ℕ) (a blo bhi clo chi : ℤ) : Finset (BCCVertex d) :=
  bccFinBox (bccAxisLo d a blo clo) (bccAxisHi d a bhi chi)

theorem bccAxisFinBox_def (d : ℕ) (a blo bhi clo chi : ℤ) :
    bccAxisFinBox d a blo bhi clo chi =
      bccFinBox (bccAxisLo d a blo clo) (bccAxisHi d a bhi chi) := (rfl)

@[simp, grind =]
theorem mem_bccAxisFinBox_iff {d : ℕ} {a blo bhi clo chi : ℤ} {x : BCCVertex d} :
    x ∈ bccAxisFinBox d a blo bhi clo chi ↔
      ∀ i : Fin d, bccAxisLo d a blo clo i ≤ x.1 i ∧ x.1 i ≤ bccAxisHi d a bhi chi i := by
  rw [bccAxisFinBox_def, mem_bccFinBox_iff]

theorem bccAxisBox_eq_bccRectBox {d : ℕ} (hd : 2 ≤ d) (a blo bhi clo chi : ℤ) :
    bccAxisBox d a blo bhi clo chi =
      bccRectBox (bccAxisLo d a blo clo) (bccAxisHi d a bhi chi) := by
  ext x
  rw [mem_bccAxisBox_iff, mem_bccRectBox_iff]
  constructor
  · rintro ⟨hsp, hpen, hclo, hchi⟩ i
    by_cases hi1 : i.1 < d - 2
    · simpa [hi1] using abs_le.mp (hsp i hi1)
    · by_cases hi2 : i.1 < d - 1
      · have hieq : i = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt1 : ¬(d - 2 < d - 2) := Nat.lt_irrefl _
        have hlt2 : d - 2 < d - 1 := by omega
        have hxpen := hpen hd
        rw [hieq]; simpa [hlt1, hlt2] using hxpen
      · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt1 : ¬(d - 1 < d - 2) := by omega
        have hlt2 : ¬(d - 1 < d - 1) := Nat.lt_irrefl _
        rw [bccLastCoord_of_pos (by omega)] at hclo hchi
        rw [hieq]; simpa [hlt1, hlt2] using And.intro hclo hchi
  · intro h
    refine ⟨fun i hi ↦ abs_le.mpr (by simpa [hi] using h i), fun _ ↦ ?_, ?_⟩
    · have hlt1 : ¬(d - 2 < d - 2) := Nat.lt_irrefl _
      have hlt2 : d - 2 < d - 1 := by omega
      simpa [hlt1, hlt2] using h ⟨d - 2, by omega⟩
    · have hlt1 : ¬(d - 1 < d - 2) := by omega
      have hlt2 : ¬(d - 1 < d - 1) := Nat.lt_irrefl _
      rw [bccLastCoord_of_pos (by omega)]
      simpa [hlt1, hlt2] using h ⟨d - 1, by omega⟩

theorem coe_bccAxisFinBox {d : ℕ} (hd : 2 ≤ d) (a blo bhi clo chi : ℤ) :
    (bccAxisFinBox d a blo bhi clo chi : Set (BCCVertex d)) =
      bccAxisBox d a blo bhi clo chi := by
  rw [bccAxisFinBox_def, coe_bccFinBox, bccAxisBox_eq_bccRectBox hd]

theorem finite_bccAxisBox {d : ℕ} (hd : 2 ≤ d) (a blo bhi clo chi : ℤ) :
    (bccAxisBox d a blo bhi clo chi).Finite := by
  rw [← coe_bccAxisFinBox hd]; exact Finset.finite_toSet _

theorem bccAxisBox_mono {d : ℕ} {a₁ a₂ blo₁ blo₂ bhi₁ bhi₂ clo₁ clo₂ chi₁ chi₂ : ℤ}
    (ha : a₁ ≤ a₂) (hblo : blo₂ ≤ blo₁) (hbhi : bhi₁ ≤ bhi₂) (hclo : clo₂ ≤ clo₁)
    (hchi : chi₁ ≤ chi₂) :
    bccAxisBox d a₁ blo₁ bhi₁ clo₁ chi₁ ⊆ bccAxisBox d a₂ blo₂ bhi₂ clo₂ chi₂ :=
  fun _ hx ↦ ⟨fun i hi ↦ (hx.1 i hi).trans ha,
    fun hd ↦ ⟨hblo.trans (hx.2.1 hd).1, (hx.2.1 hd).2.trans hbhi⟩,
    hclo.trans hx.2.2.1, hx.2.2.2.trans hchi⟩

theorem bccCylBox_eq_bccAxisBox {d : ℕ} (hd : 2 ≤ d) (l t : ℕ) :
    bccCylBox d l t = bccAxisBox d (l : ℤ) (-(l : ℤ)) (l : ℤ) 0 (t : ℤ) := by
  ext x
  rw [mem_bccCylBox_iff, mem_bccAxisBox_iff]
  refine ⟨fun ⟨hsp, h0, ht⟩ ↦ ⟨fun i hi ↦ hsp i (by omega),
      fun _ ↦ abs_le.mp (hsp ⟨d - 2, by omega⟩ (by dsimp; omega)), h0, ht⟩,
    fun ⟨hsp, hpen, h0, ht⟩ ↦ ⟨fun i hi ↦ ?_, h0, ht⟩⟩
  by_cases hi2 : i.1 < d - 2
  · exact hsp i hi2
  · have hieq : i = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq]; exact abs_le.mpr (hpen hd)

theorem bccSeedBox_subset_bccAxisBox {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    bccSeedBox d r ⊆ bccAxisBox d (r : ℤ) (-(r : ℤ)) (r : ℤ) 0 0 := by
  rw [bccSeedBox_eq_bccCylBox_zero, bccCylBox_eq_bccAxisBox hd]; rfl

theorem add_mem_bccAxisBox {d : ℕ} {a₁ a₂ blo₁ blo₂ bhi₁ bhi₂ clo₁ clo₂ chi₁ chi₂ : ℤ}
    {u v : BCCVertex d} (hu : u ∈ bccAxisBox d a₁ blo₁ bhi₁ clo₁ chi₁)
    (hv : v ∈ bccAxisBox d a₂ blo₂ bhi₂ clo₂ chi₂) :
    u + v ∈ bccAxisBox d (a₁ + a₂) (blo₁ + blo₂) (bhi₁ + bhi₂) (clo₁ + clo₂) (chi₁ + chi₂) := by
  refine mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun hd ↦ ?_, ?_, ?_⟩
  · rw [BCCVertex.add_val_apply]
    exact (abs_add_le _ _).trans (add_le_add (hu.1 i hi) (hv.1 i hi))
  · rw [BCCVertex.add_val_apply]
    exact ⟨add_le_add (hu.2.1 hd).1 (hv.2.1 hd).1, add_le_add (hu.2.1 hd).2 (hv.2.1 hd).2⟩
  · rw [map_add]; exact add_le_add hu.2.2.1 hv.2.2.1
  · rw [map_add]; exact add_le_add hu.2.2.2 hv.2.2.2

theorem bccTranslateSet_bccAxisBox_subset {d : ℕ}
    {a₁ a₂ blo₁ blo₂ bhi₁ bhi₂ clo₁ clo₂ chi₁ chi₂ : ℤ} {v : BCCVertex d}
    (hv : v ∈ bccAxisBox d a₂ blo₂ bhi₂ clo₂ chi₂) :
    bccTranslateSet (bccAxisBox d a₁ blo₁ bhi₁ clo₁ chi₁) v ⊆
      bccAxisBox d (a₁ + a₂) (blo₁ + blo₂) (bhi₁ + bhi₂) (clo₁ + clo₂) (chi₁ + chi₂) := by
  intro y hy
  rw [mem_bccTranslateSet_iff] at hy
  simpa [sub_add_cancel] using add_mem_bccAxisBox hy hv

theorem bccTranslateSet_bccAxisBox_eq {d : ℕ} (hd : 2 ≤ d) (a blo bhi clo chi : ℤ)
    (v : BCCVertex d) (hv : ∀ i : Fin d, i.1 < d - 2 → v.1 i = 0) :
    bccTranslateSet (bccAxisBox d a blo bhi clo chi) v =
      bccAxisBox d a (blo + v.1 ⟨d - 2, by omega⟩) (bhi + v.1 ⟨d - 2, by omega⟩)
        (clo + bccLastCoord d v) (chi + bccLastCoord d v) := by
  ext y
  rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff, mem_bccAxisBox_iff]
  constructor
  · rintro ⟨hsp, hpen, hclo, hchi⟩
    refine ⟨fun i hi ↦ ?_, fun hd' ↦ ?_, ?_, ?_⟩
    · simpa [hv i hi] using hsp i hi
    · have h := hpen hd'
      simp only [BCCVertex.sub_val_apply] at h
      exact ⟨by omega, by omega⟩
    · rw [map_sub] at hclo; omega
    · rw [map_sub] at hchi; omega
  · rintro ⟨hsp, hpen, hclo, hchi⟩
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · simpa [hv i hi] using hsp i hi
    · have h := hpen hd
      simp only [BCCVertex.sub_val_apply]
      exact ⟨by omega, by omega⟩
    · rw [map_sub]; omega
    · rw [map_sub]; omega

/-- Graph automorphism flipping only the penultimate coordinate $d - 2$ (for $d \ge 2$). -/
def bccSpatialFlipPenult (d : ℕ) : bccGraph d ≃g bccGraph d :=
  bccSpatialFlipIso (fun i ↦ decide (i.1 = d - 2))

theorem bccSpatialFlipPenult_def (d : ℕ) :
    bccSpatialFlipPenult d = bccSpatialFlipIso (fun i ↦ decide (i.1 = d - 2)) := (rfl)

@[simp]
theorem bccSpatialFlipPenult_symm (d : ℕ) :
    (bccSpatialFlipPenult d).symm = bccSpatialFlipPenult d := by
  rw [bccSpatialFlipPenult_def, bccSpatialFlipIso_symm]

@[simp]
theorem bccSpatialFlipPenult_involutive (d : ℕ) (x : BCCVertex d) :
    bccSpatialFlipPenult d (bccSpatialFlipPenult d x) = x :=
  bccSpatialFlipIso_involutive _ x

@[simp]
theorem bccLastCoord_bccSpatialFlipPenult (d : ℕ) (x : BCCVertex d) :
    bccLastCoord d (bccSpatialFlipPenult d x) = bccLastCoord d x :=
  bccLastCoord_bccSpatialFlipIso _ x

@[simp]
theorem bccSpatialFlipPenult_val_penult {d : ℕ} (hd : 2 ≤ d) (x : BCCVertex d) :
    (bccSpatialFlipPenult d x).1 ⟨d - 2, by omega⟩ = -x.1 ⟨d - 2, by omega⟩ := by
  rw [bccSpatialFlipPenult_def, bccSpatialFlipIso_val_apply]
  split_ifs with h1 h2
  · rfl
  · simp at h2
  · dsimp at h1; omega

@[simp]
theorem bccSpatialFlipPenult_val_of_ne {d : ℕ} (x : BCCVertex d) {i : Fin d}
    (hne : i.1 ≠ d - 2) : (bccSpatialFlipPenult d x).1 i = x.1 i := by
  rw [bccSpatialFlipPenult_def, bccSpatialFlipIso_val_apply]
  split_ifs with h1 h2
  · exact False.elim (hne (of_decide_eq_true h2))
  · rfl
  · rfl

theorem bccSpatialFlipIso_add {d : ℕ} (sgn : Fin (d - 1) → Bool) (x y : BCCVertex d) :
    bccSpatialFlipIso sgn (x + y) = bccSpatialFlipIso sgn x + bccSpatialFlipIso sgn y := by
  ext i
  rw [BCCVertex.add_val_apply, bccSpatialFlipIso_val_apply, bccSpatialFlipIso_val_apply,
    bccSpatialFlipIso_val_apply, BCCVertex.add_val_apply]
  split_ifs <;> ring

theorem bccSpatialFlipIso_image_bccTranslateSet {d : ℕ} (sgn : Fin (d - 1) → Bool)
    (S : Set (BCCVertex d)) (v : BCCVertex d) :
    (bccSpatialFlipIso sgn) '' bccTranslateSet S v =
      bccTranslateSet ((bccSpatialFlipIso sgn) '' S) (bccSpatialFlipIso sgn v) := by
  ext y
  rw [Set.mem_image, mem_bccTranslateSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_bccTranslateSet_iff] at hx
    refine ⟨x - v, hx, ?_⟩
    apply eq_sub_of_add_eq
    rw [← bccSpatialFlipIso_add, sub_add_cancel]
  · rintro ⟨x, hx, heq⟩
    refine ⟨x + v, by simpa using hx, ?_⟩
    rw [bccSpatialFlipIso_add, heq, sub_add_cancel]

theorem bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox (d r : ℕ) (v : BCCVertex d) :
    (bccSpatialFlipPenult d) '' bccTranslateSet (bccSeedBox d r) v =
      bccTranslateSet (bccSeedBox d r) (bccSpatialFlipPenult d v) := by
  rw [bccSpatialFlipPenult_def, bccSpatialFlipIso_image_bccTranslateSet,
    bccSpatialFlipIso_image_bccSeedBox]

theorem bccSpatialFlipPenult_image_bccAxisBox {d : ℕ} (hd : 2 ≤ d) (a blo bhi clo chi : ℤ) :
    (bccSpatialFlipPenult d) '' bccAxisBox d a blo bhi clo chi =
      bccAxisBox d a (-bhi) (-blo) clo chi := by
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_bccAxisBox_iff] at hx ⊢
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_⟩
    · rw [bccSpatialFlipPenult_val_of_ne x (by omega)]; exact hx.1 i hi
    · rw [bccSpatialFlipPenult_val_penult hd x]; have := hx.2.1 hd; omega
    · simpa using hx.2.2
  · intro hy
    refine ⟨bccSpatialFlipPenult d y, ?_, bccSpatialFlipPenult_involutive d y⟩
    rw [mem_bccAxisBox_iff] at hy ⊢
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_⟩
    · rw [bccSpatialFlipPenult_val_of_ne y (by omega)]; exact hy.1 i hi
    · rw [bccSpatialFlipPenult_val_penult hd y]; have := hy.2.1 hd; omega
    · simpa using hy.2.2

end AxisBoxesAndSymmetries

/-! ### 2. Edge-Disjointness and Parity Helpers -/

section EdgeDisjointnessAndParity

theorem disjoint_bccVertexEdges_of_disjoint {d : ℕ} {V₁ V₂ : Set (BCCVertex d)}
    (hdisj : Disjoint V₁ V₂) : Disjoint (bccVertexEdges V₁) (bccVertexEdges V₂) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ x y =>
    have hadj : (bccGraph d).Adj x y := (bccGraph d).mem_edgeSet.mp hs
    have hx₁ : x ∈ V₁ := ((mem_bccVertexEdges_iff hadj).mp he₁).1
    have hx₂ : x ∈ V₂ := ((mem_bccVertexEdges_iff hadj).mp he₂).1
    exact Set.disjoint_left.mp hdisj hx₁ hx₂

theorem disjoint_bccVertexEdges_coord_le_ge {d : ℕ} (c : Fin d) (h : ℤ) :
    Disjoint (bccVertexEdges {u : BCCVertex d | u.1 c ≤ h})
      (bccVertexEdges {u : BCCVertex d | h ≤ u.1 c}) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ x y =>
    have hadj : (bccGraph d).Adj x y := (bccGraph d).mem_edgeSet.mp hs
    have hstep := (bccGraph_adj.mp hadj).2 c
    rcases (mem_bccVertexEdges_iff hadj).mp he₁ with ⟨hx₁, hy₁⟩
    rcases (mem_bccVertexEdges_iff hadj).mp he₂ with ⟨hx₂, hy₂⟩
    change x.1 c ≤ h at hx₁
    change y.1 c ≤ h at hy₁
    change h ≤ x.1 c at hx₂
    change h ≤ y.1 c at hy₂
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hstep with hlt | hgt <;> omega

theorem disjoint_bccVertexEdges_lastCoord_le_ge {d : ℕ} (hd : 1 ≤ d) (h : ℤ) :
    Disjoint (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ h})
      (bccVertexEdges {u : BCCVertex d | h ≤ bccLastCoord d u}) := by
  have heq1 : {u : BCCVertex d | bccLastCoord d u ≤ h} =
      {u : BCCVertex d | u.1 ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤ h} := by
    ext u; simp [bccLastCoord_of_pos hd]
  have heq2 : {u : BCCVertex d | h ≤ bccLastCoord d u} =
      {u : BCCVertex d | h ≤ u.1 ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩} := by
    ext u; simp [bccLastCoord_of_pos hd]
  rw [heq1, heq2]
  exact disjoint_bccVertexEdges_coord_le_ge ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ h

theorem disjoint_bccLInfDist_ball_of_sep {d R : ℕ} {y₁ y₂ : BCCVertex d}
    (hsep : 2 * R + 1 ≤ bccLInfDist y₁ y₂) :
    Disjoint {u : BCCVertex d | bccLInfDist u y₁ ≤ R}
      {u : BCCVertex d | bccLInfDist u y₂ ≤ R} := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  have h1 : bccLInfDist y₁ u ≤ R := by simpa [bccLInfDist_comm] using hu₁
  have h2 : bccLInfDist u y₂ ≤ R := hu₂
  have htri := bccLInfDist_triangle y₁ u y₂
  omega

theorem even_of_mem_bccSubgroup_coord_even {d : ℕ} (x : BCCVertex d) (i : Fin d)
    (hi : (2 : ℤ) ∣ x.1 i) (j : Fin d) : (2 : ℤ) ∣ x.1 j := by
  have hmod := mem_bccSubgroup.mp x.2 i j
  omega

theorem even_bccLastCoord_of_mem_bccPosSideOrthant_translate {d k l t a : ℕ} (hd : 2 ≤ d)
    (hl : 2 * k ∣ l) {v : Fin (d - 2) → Bool} {x y : BCCVertex d}
    (hx : x ∈ bccAxisBox d a 0 0 0 0) (hy : y ∈ bccTranslateSet (bccPosSideOrthant v l t) x) :
    (2 : ℤ) ∣ bccLastCoord d y := by
  rw [mem_bccTranslateSet_iff, mem_bccPosSideOrthant_iff, mem_bccPosSideFace_iff] at hy
  have hy0_pen : (y - x).1 ⟨d - 2, by omega⟩ = (l : ℤ) := by
    simpa [hd] using hy.1.2
  have hx_pen : x.1 ⟨d - 2, by omega⟩ = 0 := by
    have h := (mem_bccAxisBox_iff.mp hx).2.1 hd; omega
  have hy_pen : y.1 ⟨d - 2, by omega⟩ = (l : ℤ) := by
    simp only [BCCVertex.sub_val_apply] at hy0_pen; omega
  have hl2 : (2 : ℤ) ∣ (l : ℤ) := by
    rcases hl with ⟨m, rfl⟩
    exact ⟨(k * m : ℕ), by push_cast; ring⟩
  rw [bccLastCoord_of_pos (by omega)]
  exact even_of_mem_bccSubgroup_coord_even y ⟨d - 2, by omega⟩ (hy_pen ▸ hl2) _

theorem exists_even_mul_in_Ioc {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∃ t₀ : ℕ, (2 * k) ∣ t₀ ∧ 0 < t₀ ∧ m < t₀ ∧ t₀ ≤ m + 2 * k := by
  let q : ℕ := m / (2 * k) + 1
  refine ⟨2 * k * q, ⟨q, rfl⟩, Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.succ_pos _), ?_, ?_⟩
  · have hdiv := Nat.div_add_mod m (2 * k)
    have hmod := Nat.mod_lt m (Nat.mul_pos (by decide : 0 < 2) hk)
    dsimp only [q]
    nlinarith
  · dsimp only [q]
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le m (2 * k)) (2 * k)

end EdgeDisjointnessAndParity

/-! ### 3. Local Oriented-Box Probabilities $\alpha^*$ and Trial Parameter Choice -/

section AlphaConstants

/-- First local oriented-box event probability in Case 1: every vertex in
$B([-r^*, r^*]^{d - 1} \times [2 r^*, 2 r^* + 2 \hat{k}])$ is strict-top oriented-reachable
from $0$ inside $B([-r^*, r^*]^{d - 1} \times [0, 2 r^* + 2 \hat{k}])$. -/
noncomputable def case1AlphaCenter (d kHat rStar : ℕ) (p : unitInterval) : ℝ :=
  ((bccGraph d).bondMeasure p).real
    {ω | ∀ z ∈ bccAxisBox d rStar (-(rStar : ℤ)) rStar (2 * rStar) (2 * rStar + 2 * kHat),
      z ∈ bccStrictTopCluster ω orientedBackbend
        (bccAxisBox d rStar (-(rStar : ℤ)) rStar 0 (2 * rStar + 2 * kHat)) {0}}

theorem case1AlphaCenter_def (d kHat rStar : ℕ) (p : unitInterval) :
    case1AlphaCenter d kHat rStar p = ((bccGraph d).bondMeasure p).real
      {ω | ∀ z ∈ bccAxisBox d rStar (-(rStar : ℤ)) rStar (2 * rStar) (2 * rStar + 2 * kHat),
        z ∈ bccStrictTopCluster ω orientedBackbend
          (bccAxisBox d rStar (-(rStar : ℤ)) rStar 0 (2 * rStar + 2 * kHat)) {0}} := (rfl)

/-- Second local oriented-box event probability in Case 1: every vertex in
$B([-r^*, r^*]^{d - 2} \times [0, 2 r^*] \times [2 r^*, 2 r^* + 2 \hat{k}])$ is strict-top
oriented-reachable from $0$ inside
$B([-r^*, r^*]^{d - 2} \times [0, 2 r^*] \times [0, 2 r^* + 2 \hat{k}])$. -/
noncomputable def case1AlphaSide (d kHat rStar : ℕ) (p : unitInterval) : ℝ :=
  ((bccGraph d).bondMeasure p).real
    {ω | ∀ z ∈ bccAxisBox d rStar 0 (2 * rStar) (2 * rStar) (2 * rStar + 2 * kHat),
      z ∈ bccStrictTopCluster ω orientedBackbend
        (bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 2 * kHat)) {0}}

theorem case1AlphaSide_def (d kHat rStar : ℕ) (p : unitInterval) :
    case1AlphaSide d kHat rStar p = ((bccGraph d).bondMeasure p).real
      {ω | ∀ z ∈ bccAxisBox d rStar 0 (2 * rStar) (2 * rStar) (2 * rStar + 2 * kHat),
        z ∈ bccStrictTopCluster ω orientedBackbend
          (bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 2 * kHat)) {0}} := (rfl)

/-- Minimum oriented-box success probability $\alpha^*$ for Case 1. -/
noncomputable def case1Alpha (d kHat rStar : ℕ) (p : unitInterval) : ℝ :=
  min (case1AlphaCenter d kHat rStar p) (case1AlphaSide d kHat rStar p)

theorem case1Alpha_def (d kHat rStar : ℕ) (p : unitInterval) :
    case1Alpha d kHat rStar p =
      min (case1AlphaCenter d kHat rStar p) (case1AlphaSide d kHat rStar p) := (rfl)

/-- Local oriented-box event probability $\alpha^*$ for Case 2: every vertex in
$B([-r^*, r^*]^{d - 2} \times [0, 2 r^*] \times [2 r^* + 2 \hat{k}, 2 r^* + 4 \hat{k}])$ is
strict-top oriented-reachable from $0$ inside
$B([-r^*, r^*]^{d - 2} \times [0, 2 r^*] \times [0, 2 r^* + 4 \hat{k}])$. -/
noncomputable def case2Alpha (d kHat rStar : ℕ) (p : unitInterval) : ℝ :=
  ((bccGraph d).bondMeasure p).real
    {ω | ∀ z ∈ bccAxisBox d rStar 0 (2 * rStar) (2 * rStar + 2 * kHat) (2 * rStar + 4 * kHat),
      z ∈ bccStrictTopCluster ω orientedBackbend
        (bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 4 * kHat)) {0}}

theorem case2Alpha_def (d kHat rStar : ℕ) (p : unitInterval) :
    case2Alpha d kHat rStar p = ((bccGraph d).bondMeasure p).real
      {ω | ∀ z ∈ bccAxisBox d rStar 0 (2 * rStar) (2 * rStar + 2 * kHat) (2 * rStar + 4 * kHat),
        z ∈ bccStrictTopCluster ω orientedBackbend
          (bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 4 * kHat)) {0}} := (rfl)

private lemma oriented_allStrictTop_of_allEdgesOpen {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r)
    {blo bhi clo chi : ℤ} (hblo_ge : -(2 * (r : ℤ)) ≤ blo) (hblo_le : blo ≤ 0)
    (hbhi_ge : 0 ≤ bhi) (hbhi_le : bhi ≤ 2 * (r : ℤ)) (hlohi : blo < bhi)
    (hclo_ge : 2 * (r : ℤ) ≤ clo)
    {ω : BCCBondConfig d}
    (hopen : ∀ e ∈ bccInducedEdges (bccAxisFinBox d r blo bhi 0 chi), ω e = true) :
    ∀ z ∈ bccAxisBox d r blo bhi clo chi,
      z ∈ bccStrictTopCluster ω orientedBackbend (bccAxisBox d r blo bhi 0 chi) {0} := by
  intro z hz
  have hz_in : z ∈ bccAxisBox d r blo bhi 0 chi :=
    bccAxisBox_mono le_rfl le_rfl le_rfl (by omega) le_rfl hz
  rw [bccAxisBox_eq_bccRectBox hd] at hz_in
  have hsp : ∀ i : Fin d, i.1 < d - 1 →
      -(2 * (r : ℤ)) ≤ bccAxisLo d r blo 0 i ∧ bccAxisLo d r blo 0 i ≤ 0 ∧
        0 ≤ bccAxisHi d r bhi chi i ∧ bccAxisHi d r bhi chi i ≤ 2 * (r : ℤ) ∧
        bccAxisLo d r blo 0 i < bccAxisHi d r bhi chi i := by
    intro i hi
    by_cases hi2 : i.1 < d - 2
    · simp only [bccAxisLo_apply, bccAxisHi_apply, hi2, ↓reduceIte]; omega
    · simp only [bccAxisLo_apply, bccAxisHi_apply, hi2, hi, ↓reduceIte]
      exact ⟨hblo_ge, hblo_le, hbhi_ge, hbhi_le, hlohi⟩
  have hvert0 : bccAxisLo d r blo 0 ⟨d - 1, by omega⟩ ≤ 0 := by
    have hlt1 : ¬(d - 1 < d - 2) := by omega
    simp [hlt1]
  have hzr : 2 * (r : ℤ) ≤ bccLastCoord d z := hclo_ge.trans (mem_bccAxisBox_iff.mp hz).2.2.1
  obtain ⟨π, hback, hst⟩ :=
    exists_orientedPath_in_bccRectBox_of_width_le (by omega : 1 ≤ d) hsp hvert0 hz_in hzr
  have hopen' : ∀ e ∈ bccInducedEdges (bccAxisFinBox d r blo bhi 0 chi), ω e = true := hopen
  have hpath_fin : IsBCCPath (bccAxisFinBox d r blo bhi 0 chi : Set (BCCVertex d)) π := by
    rw [coe_bccAxisFinBox hd, bccAxisBox_eq_bccRectBox hd]
    exact (isBackbendPathFromTo_iff.mp hback).2.1
  have hopen_path : IsOpenBCCPath ω (bccAxisBox d r blo bhi 0 chi) π := by
    rw [← coe_bccAxisFinBox hd]
    exact isOpenBCCPath_of_forall_bccInducedEdges hopen' hpath_fin
  rw [bccAxisBox_eq_bccRectBox hd] at hopen_path
  refine mem_bccStrictTopCluster_iff.mpr ⟨0, Set.mem_singleton 0, π, ?_⟩
  rw [bccAxisBox_eq_bccRectBox hd]
  exact isStrictTopOpenBackbendPath_iff.mpr
    ⟨isOpenBackbendPathFromTo_iff.mpr ⟨hback, hopen_path⟩, hst⟩

theorem measurableSet_allStrictTop_box {d : ℕ} (hd : 2 ≤ d) (a blo bhi clo chi : ℤ)
    (V : Set (BCCVertex d)) :
    MeasurableSet
      {ω : BCCBondConfig d | ∀ z ∈ bccAxisBox d a blo bhi clo chi,
        z ∈ bccStrictTopCluster ω orientedBackbend V {0}} := by
  have heq : {ω : BCCBondConfig d | ∀ z ∈ bccAxisBox d a blo bhi clo chi,
      z ∈ bccStrictTopCluster ω orientedBackbend V {0}} =
      ⋂ z ∈ bccAxisBox d a blo bhi clo chi,
        {ω : BCCBondConfig d | z ∈ bccStrictTopCluster ω orientedBackbend V {0}} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.biInter (finite_bccAxisBox hd a blo bhi clo chi).countable fun z _ ↦
    measurableSet_mem_bccStrictTopCluster orientedBackbend V {0} z

theorem dependsOnEdges_allStrictTop_box {d : ℕ} (a blo bhi clo chi : ℤ) (V : Set (BCCVertex d)) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | ∀ z ∈ bccAxisBox d a blo bhi clo chi,
        z ∈ bccStrictTopCluster ω orientedBackbend V {0}} := by
  have heq : {ω : BCCBondConfig d | ∀ z ∈ bccAxisBox d a blo bhi clo chi,
      z ∈ bccStrictTopCluster ω orientedBackbend V {0}} =
      ⋂ z ∈ bccAxisBox d a blo bhi clo chi,
        {ω : BCCBondConfig d | z ∈ bccStrictTopCluster ω orientedBackbend V {0}} := by
    ext ω; simp
  rw [heq]
  exact DependsOnEdges.iInter fun z ↦ DependsOnEdges.iInter fun _ ↦
    dependsOnEdges_mem_bccStrictTopCluster orientedBackbend V {0} z

private lemma bondMeasure_real_allStrictTop_pos {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r)
    {blo bhi clo chi : ℤ} (hblo_ge : -(2 * (r : ℤ)) ≤ blo) (hblo_le : blo ≤ 0)
    (hbhi_ge : 0 ≤ bhi) (hbhi_le : bhi ≤ 2 * (r : ℤ)) (hlohi : blo < bhi)
    (hclo_ge : 2 * (r : ℤ) ≤ clo) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < ((bccGraph d).bondMeasure p).real
      {ω | ∀ z ∈ bccAxisBox d r blo bhi clo chi,
        z ∈ bccStrictTopCluster ω orientedBackbend (bccAxisBox d r blo bhi 0 chi) {0}} := by
  have hsub : {ω : BCCBondConfig d | ∀ e ∈ bccInducedEdges (bccAxisFinBox d r blo bhi 0 chi),
      ω e = true} ⊆
      {ω | ∀ z ∈ bccAxisBox d r blo bhi clo chi,
        z ∈ bccStrictTopCluster ω orientedBackbend (bccAxisBox d r blo bhi 0 chi) {0}} :=
    fun _ hω ↦ oriented_allStrictTop_of_allEdgesOpen hd hr hblo_ge hblo_le hbhi_ge hbhi_le
      hlohi hclo_ge hω
  exact lt_of_lt_of_le (bondMeasure_real_allEdgesOpen_bccFinBox_pos _ _ hp)
    (measureReal_mono hsub (measure_ne_top _ _))

theorem case1Alpha_pos {d kHat rStar : ℕ} (hd : 2 ≤ d) (hr : 0 < rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) : 0 < case1Alpha d kHat rStar p := by
  refine lt_min ?_ ?_
  · exact bondMeasure_real_allStrictTop_pos hd hr (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hp
  · exact bondMeasure_real_allStrictTop_pos hd hr (by omega) le_rfl (by omega) (by omega)
      (by omega) (by omega) hp

theorem case1Alpha_le_one (d kHat rStar : ℕ) (p : unitInterval) :
    case1Alpha d kHat rStar p ≤ 1 :=
  min_le_of_left_le measureReal_le_one

theorem case2Alpha_pos {d kHat rStar : ℕ} (hd : 2 ≤ d) (hr : 0 < rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) : 0 < case2Alpha d kHat rStar p :=
  bondMeasure_real_allStrictTop_pos hd hr (by omega) le_rfl (by omega) (by omega)
    (by omega) (by omega) hp

theorem case2Alpha_le_one (d kHat rStar : ℕ) (p : unitInterval) :
    case2Alpha d kHat rStar p ≤ 1 := measureReal_le_one

theorem exists_case1_mStar_nStar {d kHat rStar : ℕ} (hd : 2 ≤ d) (hr : 0 < rStar)
    {p : unitInterval} (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps : 0 < epsStar) :
    ∃ mStar nStar : ℕ, 0 < mStar ∧ (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5 ∧
      mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar := by
  have hpos := case1Alpha_pos (kHat := kHat) hd hr hp
  have hle := case1Alpha_le_one d kHat rStar p
  have hlt1 : (1 - case1Alpha d kHat rStar p : ℝ) < 1 := by linarith
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < epsStar / 5) hlt1
  let mStar : ℕ := max 1 m₀
  have hpow : (1 - case1Alpha d kHat rStar p) ^ mStar ≤ (1 - case1Alpha d kHat rStar p) ^ m₀ :=
    pow_le_pow_of_le_one (by linarith) hlt1.le (le_max_right 1 m₀)
  exact ⟨mStar, mStar * (8 * rStar + 8 * kHat + 1) ^ d, by omega, hpow.trans_lt hm₀, le_rfl⟩

theorem exists_case2_mStar_nStar {d kHat rStar : ℕ} (hd : 2 ≤ d) (hr : 0 < rStar)
    {p : unitInterval} (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps : 0 < epsStar) :
    ∃ mStar nStar : ℕ, 0 < mStar ∧ (1 - case2Alpha d kHat rStar p) ^ mStar < epsStar / 2 ∧
      mStar * (8 * rStar + 16 * kHat + 1) ^ d ≤ nStar := by
  have hpos := case2Alpha_pos (kHat := kHat) hd hr hp
  have hle := case2Alpha_le_one d kHat rStar p
  have hlt1 : (1 - case2Alpha d kHat rStar p : ℝ) < 1 := by linarith
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < epsStar / 2) hlt1
  let mStar : ℕ := max 1 m₀
  have hpow : (1 - case2Alpha d kHat rStar p) ^ mStar ≤ (1 - case2Alpha d kHat rStar p) ^ m₀ :=
    pow_le_pow_of_le_one (by linarith) hlt1.le (le_max_right 1 m₀)
  exact ⟨mStar, mStar * (8 * rStar + 16 * kHat + 1) ^ d, by omega, hpow.trans_lt hm₀, le_rfl⟩

end AlphaConstants

/-! ### 4. Separated Independent Trials, Height Partitions, and Continuity Perturbation -/

section TrialPartitionAndPerturbation

/-- **Separated independent-trials lower bound**: if $A_1$ guarantees a subset $S \subseteq U$ of
at least $m^*$ $(2 R + 1)$-separated vertices where $R_{\mathrm{ev}}(y)$ holds, and each $y \in U$
has an independent trial event $T(y)$ depending on edges inside $L^\infty$-ball $R$ around $y$
(disjoint from $E_1$) with $\mathbb{P}_p(T(y)) \ge \alpha$, then
$(1 - (1 - \alpha)^{m^*})\,\mathbb{P}_p(A_1) \le \mathbb{P}_p(\exists y \in U,\,
R_{\mathrm{ev}}(y) \cap T(y))$. -/
theorem measureReal_ge_of_separated_trials {d mStar R : ℕ} {p : unitInterval}
    {U : Finset (BCCVertex d)} {E₁ : Set (bccGraph d).edgeSet}
    {A₁ : Set (BCCBondConfig d)} {R_ev T : BCCVertex d → Set (BCCBondConfig d)}
    {V : BCCVertex d → Set (BCCVertex d)} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA₁_meas : MeasurableSet A₁) (hA₁_dep : DependsOnEdges E₁ A₁)
    (hR_meas : ∀ y ∈ U, MeasurableSet (R_ev y))
    (hR_dep : ∀ y ∈ U, DependsOnEdges E₁ (R_ev y))
    (hT_meas : ∀ y ∈ U, MeasurableSet (T y))
    (hT_dep : ∀ y ∈ U, DependsOnEdges (bccVertexEdges (V y)) (T y))
    (hV_ball : ∀ y ∈ U, ∀ u ∈ V y, bccLInfDist u y ≤ R)
    (hdisj : ∀ y ∈ U, Disjoint E₁ (bccVertexEdges (V y)))
    (hT_prob : ∀ y ∈ U, α ≤ ((bccGraph d).bondMeasure p).real (T y))
    (hA₁_sub : ∀ ω ∈ A₁, ∃ S ⊆ U, mStar ≤ S.card ∧ (∀ y ∈ S, ω ∈ R_ev y) ∧
      ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → 2 * R + 1 ≤ bccLInfDist y₁ y₂) :
    (1 - (1 - α) ^ mStar) * ((bccGraph d).bondMeasure p).real A₁ ≤
      ((bccGraph d).bondMeasure p).real {ω | ∃ y ∈ U, ω ∈ R_ev y ∧ ω ∈ T y} := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let ℱ : Finset (Finset (BCCVertex d)) :=
    U.powerset.filter fun S ↦ mStar ≤ S.card ∧
      ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → 2 * R + 1 ≤ bccLInfDist y₁ y₂
  let L : List (Finset (BCCVertex d)) := ℱ.toList
  have hL_spec : ∀ k : Fin L.length, L[k.1] ⊆ U ∧ mStar ≤ L[k.1].card ∧
      ∀ y₁ ∈ L[k.1], ∀ y₂ ∈ L[k.1], y₁ ≠ y₂ → 2 * R + 1 ≤ bccLInfDist y₁ y₂ := by
    intro k
    have hk : L[k.1] ∈ ℱ := Finset.mem_toList.mp (List.getElem_mem k.2)
    rw [Finset.mem_filter, Finset.mem_powerset] at hk
    exact ⟨hk.1, hk.2.1, hk.2.2⟩
  let Good (S : Finset (BCCVertex d)) : Set (BCCBondConfig d) := ⋂ y ∈ S, R_ev y
  have hGood_meas : ∀ S, S ⊆ U → MeasurableSet (Good S) := fun S hS ↦
    MeasurableSet.biInter S.countable_toSet fun y hy ↦ hR_meas y (hS hy)
  have hGood_dep : ∀ S, S ⊆ U → DependsOnEdges E₁ (Good S) := fun S hS ↦
    DependsOnEdges.iInter fun y ↦ DependsOnEdges.iInter fun hy ↦ hR_dep y (hS hy)
  let Part (k : Fin L.length) : Set (BCCBondConfig d) :=
    A₁ ∩ Good L[k.1] ∩ ⋂ j : {j : Fin L.length // j.1 < k.1}, (Good L[j.1.1])ᶜ
  have hPart_meas : ∀ k : Fin L.length, MeasurableSet (Part k) := fun k ↦
    (hA₁_meas.inter (hGood_meas _ (hL_spec k).1)).inter
      (MeasurableSet.iInter fun j ↦ (hGood_meas _ (hL_spec j.1).1).compl)
  have hPart_dep : ∀ k : Fin L.length, DependsOnEdges E₁ (Part k) := fun k ↦
    (hA₁_dep.inter (hGood_dep _ (hL_spec k).1)).inter
      (DependsOnEdges.iInter fun j ↦ (hGood_dep _ (hL_spec j.1).1).compl)
  have hPart_disj :
      ((Finset.univ : Finset (Fin L.length)) : Set (Fin L.length)).PairwiseDisjoint Part := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · have hnot := (Set.mem_iInter.mp h₂.2) ⟨k₁, hlt⟩
      exact hnot h₁.1.2
    · exact hne (Fin.ext heq)
    · have hnot := (Set.mem_iInter.mp h₁.2) ⟨k₂, hgt⟩
      exact hnot h₂.1.2
  have hA₁_eq : A₁ = ⋃ k ∈ (Finset.univ : Finset (Fin L.length)), Part k := by
    ext ω
    refine ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
    · obtain ⟨S, hSU, hm, hRS, hsep⟩ := hA₁_sub ω hω
      have hS_mem : S ∈ L := Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hm, hsep⟩)
      obtain ⟨k₀, hk₀, hLk₀⟩ := List.getElem_of_mem hS_mem
      have hex : ∃ n : ℕ, ∃ hn : n < L.length, ω ∈ Good L[n] :=
        ⟨k₀, hk₀, Set.mem_iInter₂.mpr fun y hy ↦ hRS y (hLk₀ ▸ hy)⟩
      let k : ℕ := Nat.find hex
      have hk_spec : ∃ hk : k < L.length, ω ∈ Good L[k] := Nat.find_spec hex
      obtain ⟨hk_lt, hk_mem⟩ := hk_spec
      refine Set.mem_iUnion₂.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, ⟨⟨hω, hk_mem⟩, ?_⟩⟩
      refine Set.mem_iInter.mpr fun ⟨j, hj⟩ hmem ↦ ?_
      exact Nat.find_min hex hj ⟨j.2, hmem⟩
    · obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hω
      exact hk.1.1
  let Target : Set (BCCBondConfig d) := {ω | ∃ y ∈ U, ω ∈ R_ev y ∧ ω ∈ T y}
  have hTarget_meas : MeasurableSet Target := by
    have hTarget_eq : Target = ⋃ y ∈ U, (R_ev y ∩ T y) := by
      ext ω
      simp only [Target, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    rw [hTarget_eq]
    exact MeasurableSet.biUnion U.countable_toSet fun y hy ↦ (hR_meas y hy).inter (hT_meas y hy)
  have hpart_le : ∀ k ∈ (Finset.univ : Finset (Fin L.length)),
      (1 - (1 - α) ^ mStar) * μ.real (Part k) ≤ μ.real (Target ∩ Part k) := fun k _ ↦ by
    let S := L[k.1]
    have hSU : S ⊆ U := (hL_spec k).1
    have hSm : mStar ≤ S.card := (hL_spec k).2.1
    have hSsep := (hL_spec k).2.2
    let AnyT : Set (BCCBondConfig d) := ⋃ y ∈ S, T y
    have hAnyT_sub : AnyT ∩ Part k ⊆ Target ∩ Part k := by
      rintro ω ⟨hTω, hkω⟩
      obtain ⟨y, hyS, hyT⟩ := Set.mem_iUnion₂.mp hTω
      have hyR : ω ∈ R_ev y := (Set.mem_iInter₂.mp hkω.1.2) y hyS
      exact ⟨⟨y, hSU hyS, hyR, hyT⟩, hkω⟩
    have hAnyT_meas : MeasurableSet AnyT :=
      MeasurableSet.biUnion S.countable_toSet fun y hy ↦ hT_meas y (hSU hy)
    have hAnyT_dep : DependsOnEdges (⋃ y ∈ S, bccVertexEdges (V y)) AnyT :=
      DependsOnEdges.iUnion fun y ↦ DependsOnEdges.iUnion fun hy ↦
        (hT_dep y (hSU hy)).mono (Set.subset_biUnion_of_mem hy)
    have hdisj_S : Disjoint E₁ (⋃ y ∈ S, bccVertexEdges (V y)) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun y hy ↦ hdisj y (hSU hy)
    have hV_disj : (S : Set (BCCVertex d)).PairwiseDisjoint fun y ↦ bccVertexEdges (V y) := by
      intro y₁ hy₁ y₂ hy₂ hne
      apply disjoint_bccVertexEdges_of_disjoint
      exact (disjoint_bccLInfDist_ball_of_sep (hSsep y₁ hy₁ y₂ hy₂ hne)).mono
        (fun u hu ↦ hV_ball y₁ (hSU hy₁) u hu) (fun u hu ↦ hV_ball y₂ (hSU hy₂) u hu)
    have hcompl : μ.real AnyTᶜ = ∏ y ∈ S, μ.real (T y)ᶜ := by
      have hceq : AnyTᶜ = ⋂ y ∈ S, (T y)ᶜ := by ext ω; simp [AnyT]
      rw [hceq]
      exact bondMeasure_real_biInter_eq_prod_of_dependsOnEdges_disjoint S hV_disj
        (fun y hy ↦ (hT_meas y (hSU hy)).compl)
        (fun y hy ↦ (hT_dep y (hSU hy)).compl) p
    have hAnyT_prob : 1 - (1 - α) ^ mStar ≤ μ.real AnyT := by
      have hterm : ∀ y ∈ S, μ.real (T y)ᶜ ≤ 1 - α := fun y hy ↦ by
        rw [probReal_compl_eq_one_sub (hT_meas y (hSU hy))]
        linarith [hT_prob y (hSU hy)]
      have hprod_le : ∏ y ∈ S, μ.real (T y)ᶜ ≤ (1 - α) ^ S.card := by
        calc ∏ y ∈ S, μ.real (T y)ᶜ
            ≤ ∏ _y ∈ S, (1 - α) := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) hterm
          _ = (1 - α) ^ S.card := by simp
      have hpow_le : (1 - α) ^ S.card ≤ (1 - α) ^ mStar :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hSm
      calc 1 - (1 - α) ^ mStar
          ≤ 1 - (1 - α) ^ S.card := by linarith [hpow_le]
        _ ≤ 1 - ∏ y ∈ S, μ.real (T y)ᶜ := by linarith [hprod_le]
        _ = 1 - μ.real AnyTᶜ := by rw [hcompl]
        _ = μ.real AnyT := by rw [probReal_compl_eq_one_sub hAnyT_meas]; ring
    have hmul := bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint
      hdisj_S.symm hAnyT_meas (hPart_meas k) hAnyT_dep (hPart_dep k) p
    calc (1 - (1 - α) ^ mStar) * μ.real (Part k)
        ≤ μ.real AnyT * μ.real (Part k) :=
          mul_le_mul_of_nonneg_right hAnyT_prob measureReal_nonneg
      _ = μ.real (AnyT ∩ Part k) := hmul.symm
      _ ≤ μ.real (Target ∩ Part k) := measureReal_mono hAnyT_sub (measure_ne_top _ _)
  have hsum := measureReal_inter_biUnion_ge_of_forall (Finset.univ : Finset (Fin L.length))
    hTarget_meas (fun k _ ↦ hPart_meas k) hPart_disj hpart_le
  rw [← hA₁_eq] at hsum
  exact hsum.trans (measureReal_mono Set.inter_subset_left (measure_ne_top _ _))

/-- Height-sorted enumeration of a finite vertex set $C \subseteq \mathbb{V}$: entries are ordered
with nondecreasing vertical coordinate $w_d$. -/
noncomputable def heightSortedList {d : ℕ} (C : Finset (BCCVertex d)) : List (BCCVertex d) :=
  ((C.image (bccLastCoord d)).sort (· ≤ ·)).flatMap fun h ↦
    (C.filter fun w ↦ bccLastCoord d w = h).toList

theorem heightSortedList_def {d : ℕ} (C : Finset (BCCVertex d)) :
    heightSortedList C = ((C.image (bccLastCoord d)).sort (· ≤ ·)).flatMap fun h ↦
      (C.filter fun w ↦ bccLastCoord d w = h).toList := (rfl)

@[simp]
theorem mem_heightSortedList_iff {d : ℕ} {C : Finset (BCCVertex d)} {w : BCCVertex d} :
    w ∈ heightSortedList C ↔ w ∈ C := by
  simp only [heightSortedList_def, List.mem_flatMap, Finset.mem_sort, Finset.mem_image,
    Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hw, _⟩ ↦ hw, fun hw ↦ ⟨bccLastCoord d w, ⟨w, hw, rfl⟩, hw, rfl⟩⟩

theorem pairwise_bccLastCoord_heightSortedList {d : ℕ} (C : Finset (BCCVertex d)) :
    (heightSortedList C).Pairwise (fun x y ↦ bccLastCoord d x ≤ bccLastCoord d y) := by
  rw [heightSortedList_def, List.pairwise_flatMap]
  refine ⟨fun h _ ↦ List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ ?_, ?_⟩
  · have hi_mem := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hi))).2
    have hj_mem := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hj))).2
    rw [hi_mem, hj_mem]
  · refine ((C.image (bccLastCoord d)).pairwise_sort (· ≤ ·)).imp ?_
    intro h₁ h₂ h12 x hx y hy
    have hx_eq := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    have hy_eq := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    rw [hx_eq, hy_eq]
    exact h12

/-- **Height-ascending first-match partition (intersection form)**: given finite candidate set
$C$, prefix events $P(w)$ depending on edges at height $\le w_d$, and extension events $Q(w)$
depending on edges at height $\ge w_d$ with $\mathbb{P}_p(Q(w)) > \alpha$, any target containing
$P(w) \cap Q(w)$ satisfies
$\alpha \cdot \mathbb{P}_p(\bigcup_{w \in C} P(w)) < \mathbb{P}_p(\mathrm{Target} \cap
\bigcup_{w \in C} P(w))$. -/
theorem measureReal_inter_gt_of_firstHeightPartition {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (C : Finset (BCCVertex d)) {P Q : BCCVertex d → Set (BCCBondConfig d)}
    {Target : Set (BCCBondConfig d)} {α : ℝ}
    (hTarget_meas : MeasurableSet Target)
    (hP_meas : ∀ w ∈ C, MeasurableSet (P w))
    (hP_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d w})
        (P w))
    (hQ_meas : ∀ w ∈ C, MeasurableSet (Q w))
    (hQ_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d w ≤ bccLastCoord d u})
        (Q w))
    (hQ_prob : ∀ w ∈ C, α < ((bccGraph d).bondMeasure p).real (Q w))
    (hPQ_sub : ∀ w ∈ C, P w ∩ Q w ⊆ Target)
    (hpos : 0 < ((bccGraph d).bondMeasure p).real (⋃ w ∈ C, P w)) :
    α * ((bccGraph d).bondMeasure p).real (⋃ w ∈ C, P w) <
      ((bccGraph d).bondMeasure p).real (Target ∩ ⋃ w ∈ C, P w) := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let L : List (BCCVertex d) := heightSortedList C
  have hL_mem : ∀ k : Fin L.length, L[k.1] ∈ C := fun k ↦
    mem_heightSortedList_iff.mp (List.getElem_mem k.2)
  have hL_mono : ∀ i j : Fin L.length, i.1 ≤ j.1 →
      bccLastCoord d L[i.1] ≤ bccLastCoord d L[j.1] := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp (pairwise_bccLastCoord_heightSortedList C)
        i.1 j.1 i.2 j.2 hlt
  let Part (k : Fin L.length) : Set (BCCBondConfig d) :=
    P L[k.1] ∩ ⋂ j : {j : Fin L.length // j.1 < k.1}, (P L[j.1.1])ᶜ
  have hPart_meas : ∀ k : Fin L.length, MeasurableSet (Part k) := fun k ↦
    (hP_meas _ (hL_mem k)).inter (MeasurableSet.iInter fun j ↦ (hP_meas _ (hL_mem j.1)).compl)
  have hPart_dep : ∀ k : Fin L.length,
      DependsOnEdges
        (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d L[k.1]}) (Part k) :=
    fun k ↦ (hP_dep _ (hL_mem k)).inter (DependsOnEdges.iInter fun j ↦ by
      refine (hP_dep _ (hL_mem j.1)).compl.mono (bccVertexEdges_mono fun u hu ↦ ?_)
      exact hu.trans (hL_mono j.1 k j.2.le))
  have hPart_disj :
      ((Finset.univ : Finset (Fin L.length)) : Set (Fin L.length)).PairwiseDisjoint Part := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · exact (Set.mem_iInter.mp h₂.2) ⟨k₁, hlt⟩ h₁.1
    · exact hne (Fin.ext heq)
    · exact (Set.mem_iInter.mp h₁.2) ⟨k₂, hgt⟩ h₂.1
  have hUnion_eq : (⋃ w ∈ C, P w) = ⋃ k ∈ (Finset.univ : Finset (Fin L.length)), Part k := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_univ]
    constructor
    · rintro ⟨w, hw, hwP⟩
      obtain ⟨k₀, hk₀, hLk₀⟩ := List.getElem_of_mem (mem_heightSortedList_iff.mpr hw)
      have hex : ∃ n : ℕ, ∃ hn : n < L.length, ω ∈ P L[n] := ⟨k₀, hk₀, hLk₀ ▸ hwP⟩
      let k := Nat.find hex
      have hk := Nat.find_spec hex
      refine ⟨⟨k, hk.1⟩, trivial, hk.2, Set.mem_iInter.mpr fun ⟨j, hj⟩ hjP ↦ ?_⟩
      exact Nat.find_min hex hj ⟨j.2, hjP⟩
    · rintro ⟨k, _, hk, _⟩
      exact ⟨L[k.1], hL_mem k, hk⟩
  have hgt := measureReal_inter_biUnion_gt_of_forall (Finset.univ : Finset (Fin L.length))
    hTarget_meas (fun k _ ↦ hPart_meas k) hPart_disj (by rwa [← hUnion_eq]) fun k _ hk_pos ↦ by
      have hdisj_k := disjoint_bccVertexEdges_lastCoord_le_ge hd (bccLastCoord d L[k.1])
      have hmul := bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint hdisj_k
        (hPart_meas k) (hQ_meas _ (hL_mem k)) (hPart_dep k) (hQ_dep _ (hL_mem k)) p
      have hsub_k : Part k ∩ Q L[k.1] ⊆ Target ∩ Part k := fun ω ⟨hωP, hωQ⟩ ↦
        ⟨hPQ_sub _ (hL_mem k) ⟨hωP.1, hωQ⟩, hωP⟩
      have hstrict : α * μ.real (Part k) < μ.real (Q L[k.1]) * μ.real (Part k) :=
        mul_lt_mul_of_pos_right (hQ_prob _ (hL_mem k)) hk_pos
      calc α * μ.real (Part k)
          < μ.real (Q L[k.1]) * μ.real (Part k) := hstrict
        _ = μ.real (Part k) * μ.real (Q L[k.1]) := mul_comm _ _
        _ = μ.real (Part k ∩ Q L[k.1]) := hmul.symm
        _ ≤ μ.real (Target ∩ Part k) := measureReal_mono hsub_k (measure_ne_top _ _)
  rwa [← hUnion_eq] at hgt

/-- **Height-ascending first-match partition**: given finite candidate set $C$, prefix events
$P(w)$ depending on edges at height $\le w_d$, and extension events $Q(w)$ depending on edges at
height $\ge w_d$ with $\mathbb{P}_p(Q(w)) > \alpha$, any target containing $P(w) \cap Q(w)$ has
probability $> \alpha \cdot \mathbb{P}_p(\bigcup_{w \in C} P(w))$ (whenever $\bigcup P(w)$ has
positive probability). -/
theorem measureReal_gt_of_firstHeightPartition {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (C : Finset (BCCVertex d)) {P Q : BCCVertex d → Set (BCCBondConfig d)}
    {Target : Set (BCCBondConfig d)} {α : ℝ}
    (hTarget_meas : MeasurableSet Target)
    (hP_meas : ∀ w ∈ C, MeasurableSet (P w))
    (hP_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d w})
        (P w))
    (hQ_meas : ∀ w ∈ C, MeasurableSet (Q w))
    (hQ_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d w ≤ bccLastCoord d u})
        (Q w))
    (hQ_prob : ∀ w ∈ C, α < ((bccGraph d).bondMeasure p).real (Q w))
    (hPQ_sub : ∀ w ∈ C, P w ∩ Q w ⊆ Target)
    (hpos : 0 < ((bccGraph d).bondMeasure p).real (⋃ w ∈ C, P w)) :
    α * ((bccGraph d).bondMeasure p).real (⋃ w ∈ C, P w) <
      ((bccGraph d).bondMeasure p).real Target :=
  (measureReal_inter_gt_of_firstHeightPartition hd C hTarget_meas hP_meas hP_dep hQ_meas hQ_dep
    hQ_prob hPQ_sub hpos).trans_le (measureReal_mono Set.inter_subset_left (measure_ne_top _ _))

/-- **Conditional height-ascending first-match partition**: under the hypotheses of
`measureReal_inter_gt_of_firstHeightPartition`, the conditional probability of `Target` given
$\bigcup_{w \in C} P(w)$ strictly exceeds $\alpha$. -/
theorem cond_measureReal_gt_of_firstHeightPartition {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (C : Finset (BCCVertex d)) {P Q : BCCVertex d → Set (BCCBondConfig d)}
    {Target : Set (BCCBondConfig d)} {α : ℝ}
    (hTarget_meas : MeasurableSet Target)
    (hP_meas : ∀ w ∈ C, MeasurableSet (P w))
    (hP_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d w})
        (P w))
    (hQ_meas : ∀ w ∈ C, MeasurableSet (Q w))
    (hQ_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d w ≤ bccLastCoord d u})
        (Q w))
    (hQ_prob : ∀ w ∈ C, α < ((bccGraph d).bondMeasure p).real (Q w))
    (hPQ_sub : ∀ w ∈ C, P w ∩ Q w ⊆ Target)
    (hpos : 0 < ((bccGraph d).bondMeasure p).real (⋃ w ∈ C, P w)) :
    α < (((bccGraph d).bondMeasure p)[|⋃ w ∈ C, P w]).real Target := by
  have hU_meas : MeasurableSet (⋃ w ∈ C, P w) :=
    MeasurableSet.biUnion C.countable_toSet hP_meas
  have hgt := measureReal_inter_gt_of_firstHeightPartition hd C hTarget_meas hP_meas hP_dep
    hQ_meas hQ_dep hQ_prob hPQ_sub hpos
  rw [← cond_real_mul_measureReal hU_meas hpos] at hgt
  exact lt_of_mul_lt_mul_right hgt hpos.le

/-- **Height-ascending partition with a direct target branch**: if $A_{\mathrm{hi}} \subseteq
\mathrm{Target}$ is measurable, $\alpha < 1$, and every $w \in C$ has $P(w)$ depending on height
$\le w_d$ and $Q(w)$ depending on height $\ge w_d$ with $\mathbb{P}_p(Q(w)) > \alpha$ and
$P(w) \cap Q(w) \subseteq \mathrm{Target}$, then partitioning on the first height-sorted match
in $C$ and placing $A_{\mathrm{hi}} \setminus \bigcup_{w \in C} P(w)$ last yields
$\alpha \cdot \mathbb{P}_p(A_{\mathrm{hi}} \cup \bigcup_{w \in C} P(w)) <
\mathbb{P}_p(\mathrm{Target})$. -/
theorem measureReal_gt_of_firstHeightPartition_union {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (C : Finset (BCCVertex d)) {A_hi : Set (BCCBondConfig d)}
    {P Q : BCCVertex d → Set (BCCBondConfig d)} {Target : Set (BCCBondConfig d)} {α : ℝ}
    (hα_lt1 : α < 1) (hTarget_meas : MeasurableSet Target)
    (hA_meas : MeasurableSet A_hi) (hA_sub : A_hi ⊆ Target)
    (hP_meas : ∀ w ∈ C, MeasurableSet (P w))
    (hP_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d w})
        (P w))
    (hQ_meas : ∀ w ∈ C, MeasurableSet (Q w))
    (hQ_dep : ∀ w ∈ C,
      DependsOnEdges (bccVertexEdges {u : BCCVertex d | bccLastCoord d w ≤ bccLastCoord d u})
        (Q w))
    (hQ_prob : ∀ w ∈ C, α < ((bccGraph d).bondMeasure p).real (Q w))
    (hPQ_sub : ∀ w ∈ C, P w ∩ Q w ⊆ Target)
    (hpos : 0 < ((bccGraph d).bondMeasure p).real (A_hi ∪ ⋃ w ∈ C, P w)) :
    α * ((bccGraph d).bondMeasure p).real (A_hi ∪ ⋃ w ∈ C, P w) <
      ((bccGraph d).bondMeasure p).real Target := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let L : List (BCCVertex d) := heightSortedList C
  have hL_mem : ∀ k : Fin L.length, L[k.1] ∈ C := fun k ↦
    mem_heightSortedList_iff.mp (List.getElem_mem k.2)
  have hL_mono : ∀ i j : Fin L.length, i.1 ≤ j.1 →
      bccLastCoord d L[i.1] ≤ bccLastCoord d L[j.1] := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp (pairwise_bccLastCoord_heightSortedList C)
        i.1 j.1 i.2 j.2 hlt
  let U : Set (BCCBondConfig d) := ⋃ w ∈ C, P w
  have hU_meas : MeasurableSet U := MeasurableSet.biUnion C.countable_toSet hP_meas
  let Part : Option (Fin L.length) → Set (BCCBondConfig d)
    | none => A_hi \ U
    | some k => P L[k.1] ∩ ⋂ j : {j : Fin L.length // j.1 < k.1}, (P L[j.1.1])ᶜ
  have hPart_meas : ∀ idx : Option (Fin L.length), MeasurableSet (Part idx)
    | none => hA_meas.diff hU_meas
    | some k => (hP_meas _ (hL_mem k)).inter
        (MeasurableSet.iInter fun j ↦ (hP_meas _ (hL_mem j.1)).compl)
  have hPart_dep : ∀ k : Fin L.length,
      DependsOnEdges
        (bccVertexEdges {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d L[k.1]})
        (Part (some k)) := fun k ↦ (hP_dep _ (hL_mem k)).inter (DependsOnEdges.iInter fun j ↦ by
      refine (hP_dep _ (hL_mem j.1)).compl.mono (bccVertexEdges_mono fun u hu ↦ ?_)
      exact hu.trans (hL_mono j.1 k j.2.le))
  have hPart_disj :
      ((Finset.univ : Finset (Option (Fin L.length))) :
        Set (Option (Fin L.length))).PairwiseDisjoint Part := by
    intro idx₁ _ idx₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rcases idx₁ with _ | k₁ <;> rcases idx₂ with _ | k₂
    · exact hne rfl
    · exact h₁.2 (Set.mem_biUnion (hL_mem k₂) h₂.1)
    · exact h₂.2 (Set.mem_biUnion (hL_mem k₁) h₁.1)
    · rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
      · exact (Set.mem_iInter.mp h₂.2) ⟨k₁, hlt⟩ h₁.1
      · exact hne (congrArg some (Fin.ext heq))
      · exact (Set.mem_iInter.mp h₁.2) ⟨k₂, hgt⟩ h₂.1
  have hUnion_eq :
      (A_hi ∪ U) = ⋃ idx ∈ (Finset.univ : Finset (Option (Fin L.length))), Part idx := by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion₂, Finset.mem_univ, exists_true_left]
    constructor
    · intro hω
      by_cases hmemU : ω ∈ U
      · obtain ⟨w, hw, hwP⟩ := Set.mem_iUnion₂.mp hmemU
        obtain ⟨k₀, hk₀, hLk₀⟩ := List.getElem_of_mem (mem_heightSortedList_iff.mpr hw)
        have hex : ∃ n : ℕ, ∃ hn : n < L.length, ω ∈ P L[n] := ⟨k₀, hk₀, hLk₀ ▸ hwP⟩
        let k := Nat.find hex
        have hk := Nat.find_spec hex
        refine ⟨some ⟨k, hk.1⟩, hk.2, Set.mem_iInter.mpr fun ⟨j, hj⟩ hjP ↦ ?_⟩
        exact Nat.find_min hex hj ⟨j.2, hjP⟩
      · exact ⟨none, hω.resolve_right hmemU, hmemU⟩
    · rintro ⟨_ | k, hk⟩
      · exact Or.inl hk.1
      · exact Or.inr (Set.mem_biUnion (hL_mem k) hk.1)
  have hgt := measureReal_inter_biUnion_gt_of_forall
    (Finset.univ : Finset (Option (Fin L.length)))
    hTarget_meas (fun idx _ ↦ hPart_meas idx) hPart_disj (by rwa [← hUnion_eq])
    fun idx _ hidx_pos ↦ by
      rcases idx with _ | k
      · have hsub : Part none ⊆ Target ∩ Part none := fun ω hω ↦ ⟨hA_sub hω.1, hω⟩
        have hstrict : α * μ.real (Part none) < 1 * μ.real (Part none) :=
          mul_lt_mul_of_pos_right hα_lt1 hidx_pos
        rw [one_mul] at hstrict
        exact hstrict.trans_le (measureReal_mono hsub (measure_ne_top _ _))
      · have hdisj_k := disjoint_bccVertexEdges_lastCoord_le_ge hd (bccLastCoord d L[k.1])
        have hmul := bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint hdisj_k
          (hPart_meas (some k)) (hQ_meas _ (hL_mem k)) (hPart_dep k) (hQ_dep _ (hL_mem k)) p
        have hsub_k : Part (some k) ∩ Q L[k.1] ⊆ Target ∩ Part (some k) := fun ω ⟨hωP, hωQ⟩ ↦
          ⟨hPQ_sub _ (hL_mem k) ⟨hωP.1, hωQ⟩, hωP⟩
        have hstrict : α * μ.real (Part (some k)) < μ.real (Q L[k.1]) * μ.real (Part (some k)) :=
          mul_lt_mul_of_pos_right (hQ_prob _ (hL_mem k)) hidx_pos
        calc α * μ.real (Part (some k))
            < μ.real (Q L[k.1]) * μ.real (Part (some k)) := hstrict
          _ = μ.real (Part (some k)) * μ.real (Q L[k.1]) := mul_comm _ _
          _ = μ.real (Part (some k) ∩ Q L[k.1]) := hmul.symm
          _ ≤ μ.real (Target ∩ Part (some k)) := measureReal_mono hsub_k (measure_ne_top _ _)
  rw [← hUnion_eq] at hgt
  exact hgt.trans_le (measureReal_mono Set.inter_subset_left (measure_ne_top _ _))

/-- **Finite-box continuity and monotonicity perturbation**: if $F$ is a nonempty finite index
set and each upper-set event $A_x$ depends only on a finite edge set $E_x$ and satisfies
$\mathbb{P}_p(A_x) > c$, then there exists $0 < \delta < p$ such that
$\mathbb{P}_{p - \delta}(A_x) > c$ simultaneously for all $x \in F$. -/
theorem exists_delta_of_strict_coupling_at_p {d : ℕ} {ι : Type*} {F : Finset ι} (hF : F.Nonempty)
    {p : unitInterval} (hp : 0 < (p : ℝ)) {E : ι → Finset (bccGraph d).edgeSet}
    {A : ι → Set (BCCBondConfig d)} {c : ℝ}
    (hdep : ∀ x ∈ F, DependsOnEdges (E x : Set (bccGraph d).edgeSet) (A x))
    (hup : ∀ x ∈ F, IsUpperSet (A x))
    (hgt : ∀ x ∈ F, c < ((bccGraph d).bondMeasure p).real (A x)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ x ∈ F, c < ((bccGraph d).bondMeasure q).real (A x) := by
  have hsingle : ∀ x ∈ F, ∃ δx : ℝ, 0 < δx ∧ δx < (p : ℝ) ∧
      ∃ hmem : (p : ℝ) - δx ∈ Set.Icc (0 : ℝ) 1,
        c < ((bccGraph d).bondMeasure ⟨(p : ℝ) - δx, hmem⟩).real (A x) := by
    intro x hx
    obtain ⟨hmeas, hcont⟩ :=
      continuous_bondMeasure_real_of_dependsOnEdges_finset (E x) (hdep x hx)
    let εx : ℝ := ((bccGraph d).bondMeasure p).real (A x) - c
    have hεx_pos : 0 < εx := sub_pos.mpr (hgt x hx)
    obtain ⟨η, hη_pos, hη_ball⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt εx hεx_pos
    let δx : ℝ := min ((p : ℝ) / 2) (η / 2)
    have hδx_pos : 0 < δx := lt_min (half_pos hp) (half_pos hη_pos)
    have hδx_lt : δx < (p : ℝ) := (min_le_left _ _).trans_lt (half_lt_self hp)
    have hmem : (p : ℝ) - δx ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith, (sub_le_self _ hδx_pos.le).trans p.2.2⟩
    let qx : unitInterval := ⟨(p : ℝ) - δx, hmem⟩
    have hdist : dist qx p < η := by
      change |((p : ℝ) - δx) - (p : ℝ)| < η
      rw [show (p : ℝ) - δx - (p : ℝ) = -δx by ring, abs_neg, abs_of_pos hδx_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hη_pos)
    have hlt := hη_ball hdist
    rw [Real.dist_eq, abs_lt] at hlt
    refine ⟨δx, hδx_pos, hδx_lt, hmem, ?_⟩
    dsimp only [εx] at hlt
    linarith [hlt.1]
  choose! δx hδx_pos hδx_lt _ hδx_gt using hsingle
  let δ : ℝ := F.inf' hF δx
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF).mpr hδx_pos
  have hδ_lt : δ < (p : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hF
    exact (Finset.inf'_le δx hx₀).trans_lt (hδx_lt x₀ hx₀)
  refine ⟨δ, hδ_pos, hδ_lt, fun q hq x hx ↦ ?_⟩
  have hle_δ : δ ≤ δx x := Finset.inf'_le δx hx
  have hqx_le : (⟨(p : ℝ) - δx x, ⟨by linarith [hδx_lt x hx],
      (sub_le_self _ (hδx_pos x hx).le).trans p.2.2⟩⟩ : unitInterval) ≤ q := by
    change (p : ℝ) - δx x ≤ (q : ℝ)
    linarith
  have hmeas := (continuous_bondMeasure_real_of_dependsOnEdges_finset (E x) (hdep x hx)).1
  have hmono : ((bccGraph d).bondMeasure ⟨(p : ℝ) - δx x, ⟨by linarith [hδx_lt x hx],
      (sub_le_self _ (hδx_pos x hx).le).trans p.2.2⟩⟩).real (A x) ≤
      ((bccGraph d).bondMeasure q).real (A x) := by
    rw [bondMeasure_def, bondMeasure_def]
    exact bernoulliHomMeasure_real_mono_of_isUpperSet hqx_le (hup x hx) hmeas
  exact (hδx_gt x hx).trans_le hmono

end TrialPartitionAndPerturbation

/-! ### 5. Finite-Set, Oriented-Concatenation, and Target-Event Helpers -/

section SharedClusterAndTargetHelpers

theorem coe_bccSeedFinset_image_add (d r : ℕ) (v : BCCVertex d) :
    (((bccSeedFinset d r).image (· + v)) : Set (BCCVertex d)) =
      bccTranslateSet (bccSeedBox d r) v := by
  ext y
  rw [Finset.coe_image, Set.mem_image, coe_bccSeedFinset, mem_bccTranslateSet_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
    fun hy ↦ ⟨y - v, hy, sub_add_cancel y v⟩⟩

theorem measurableSet_seed_subset_strictTop {d r : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) (z : BCCVertex d) :
    MeasurableSet
      {ω : BCCBondConfig d |
        bccTranslateSet (bccSeedBox d r) z ⊆ bccStrictTopCluster ω β V D} := by
  have heq : {ω : BCCBondConfig d |
      bccTranslateSet (bccSeedBox d r) z ⊆ bccStrictTopCluster ω β V D} =
      ⋂ w ∈ (bccSeedFinset d r).image (· + z),
        {ω : BCCBondConfig d | w ∈ bccStrictTopCluster ω β V D} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [← coe_bccSeedFinset_image_add d r z]
    exact ⟨fun h w hw ↦ h hw, fun h w hw ↦ h w hw⟩
  rw [heq]
  exact MeasurableSet.biInter ((bccSeedFinset d r).image (· + z)).countable_toSet fun w _ ↦
    measurableSet_mem_bccStrictTopCluster β V D w

theorem dependsOnEdges_seed_subset_strictTop {d r : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) (z : BCCVertex d) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d |
        bccTranslateSet (bccSeedBox d r) z ⊆ bccStrictTopCluster ω β V D} := by
  have heq : {ω : BCCBondConfig d |
      bccTranslateSet (bccSeedBox d r) z ⊆ bccStrictTopCluster ω β V D} =
      ⋂ w ∈ (bccSeedFinset d r).image (· + z),
        {ω : BCCBondConfig d | w ∈ bccStrictTopCluster ω β V D} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [← coe_bccSeedFinset_image_add d r z]
    exact ⟨fun h w hw ↦ h hw, fun h w hw ↦ h w hw⟩
  rw [heq]
  exact DependsOnEdges.iInter fun w ↦ DependsOnEdges.iInter fun _ ↦
    dependsOnEdges_mem_bccStrictTopCluster β V D w

theorem exists_separated_finset_of_ncard_le {d mStar R nStar : ℕ}
    {U : Finset (BCCVertex d)} {S : Set (BCCVertex d)} (hSU : S ⊆ (U : Set (BCCVertex d)))
    (hm : mStar * (2 * R + 1) ^ d ≤ nStar) (hn : nStar ≤ S.ncard) :
    ∃ T ⊆ U, mStar ≤ T.card ∧ (∀ y ∈ T, y ∈ S) ∧
      ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≠ y₂ → R + 1 ≤ bccLInfDist y₁ y₂ := by
  classical
  let Sfin : Finset (BCCVertex d) := U.filter (· ∈ S)
  have hSfin_coe : (Sfin : Set (BCCVertex d)) = S := by
    ext y
    simp only [Sfin, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hy ↦ hSU hy
  have hcard : mStar * (2 * R + 1) ^ d ≤ Sfin.card := by
    rw [← Set.ncard_coe_finset Sfin, hSfin_coe]
    exact hm.trans hn
  obtain ⟨T, hTS, hTm, hTsep⟩ := exists_bccLInfDist_separated_subset mStar R Sfin hcard
  exact ⟨T, hTS.trans (Finset.filter_subset _ U), hTm,
    fun y hy ↦ (Finset.mem_filter.mp (hTS hy)).2, hTsep⟩

theorem ncard_ge_event_eq_biUnion {d nStar : ℕ} (β : BackbendSeq)
    (V D K : Set (BCCVertex d)) {U : Finset (BCCVertex d)} [DecidablePred (· ∈ K)]
    (hKU : K ⊆ (U : Set (BCCVertex d))) :
    {ω : BCCBondConfig d | nStar ≤ (bccBackbendCluster ω β V D ∩ K).ncard} =
      ⋃ S ∈ U.powerset.filter (fun S ↦ nStar ≤ S.card ∧ ∀ y ∈ S, y ∈ K),
        ⋂ y ∈ S, {ω : BCCBondConfig d | y ∈ bccBackbendCluster ω β V D} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
    Finset.mem_powerset, exists_prop]
  constructor
  · intro hcard
    let Sfin : Finset (BCCVertex d) := U.filter (fun y ↦ y ∈ bccBackbendCluster ω β V D ∧ y ∈ K)
    have hSfin_coe : (Sfin : Set (BCCVertex d)) = bccBackbendCluster ω β V D ∩ K := by
      ext y
      simp only [Sfin, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff,
        and_iff_right_iff_imp]
      exact fun hy ↦ hKU hy.2
    refine ⟨Sfin, ⟨Finset.filter_subset _ U, ?_, fun y hy ↦ (Finset.mem_filter.mp hy).2.2⟩,
      fun y hy ↦ (Finset.mem_filter.mp hy).2.1⟩
    rwa [← Set.ncard_coe_finset Sfin, hSfin_coe]
  · rintro ⟨S, ⟨_, hnS, hSK⟩, hSC⟩
    have hsub : (S : Set (BCCVertex d)) ⊆ bccBackbendCluster ω β V D ∩ K := fun y hy ↦
      ⟨hSC y hy, hSK y hy⟩
    have hfin : (bccBackbendCluster ω β V D ∩ K).Finite :=
      (U.finite_toSet).subset (Set.inter_subset_right.trans hKU)
    rw [← Set.ncard_coe_finset S] at hnS
    exact hnS.trans (Set.ncard_le_ncard hsub hfin)

theorem measurableSet_ncard_ge_inter {d nStar : ℕ} (β : BackbendSeq)
    (V D K : Set (BCCVertex d)) {U : Finset (BCCVertex d)} (hKU : K ⊆ (U : Set (BCCVertex d))) :
    MeasurableSet {ω : BCCBondConfig d | nStar ≤ (bccBackbendCluster ω β V D ∩ K).ncard} := by
  classical
  rw [ncard_ge_event_eq_biUnion β V D K hKU]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ ↦
    MeasurableSet.biInter S.countable_toSet fun y _ ↦ measurableSet_mem_bccBackbendCluster β V D y

theorem dependsOnEdges_ncard_ge_inter {d nStar : ℕ} (β : BackbendSeq)
    (V D K : Set (BCCVertex d)) {U : Finset (BCCVertex d)} (hKU : K ⊆ (U : Set (BCCVertex d))) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | nStar ≤ (bccBackbendCluster ω β V D ∩ K).ncard} := by
  classical
  rw [ncard_ge_event_eq_biUnion β V D K hKU]
  exact DependsOnEdges.iUnion fun S ↦ DependsOnEdges.iUnion fun _ ↦
    DependsOnEdges.iInter fun y ↦ DependsOnEdges.iInter fun _ ↦
      dependsOnEdges_mem_bccBackbendCluster β V D y

theorem isOpenBackbendPath_oriented_inter_le {d : ℕ} (hd : 1 ≤ d) {ω : BCCBondConfig d}
    {V : Set (BCCVertex d)} {y w : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsOpenBackbendPathFromTo ω orientedBackbend V y w π) :
    IsOpenBackbendPathFromTo ω orientedBackbend
      (V ∩ {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d w}) y w π := by
  have hback := (isOpenBackbendPathFromTo_iff.mp h).1
  have hopen := (isOpenBackbendPathFromTo_iff.mp h).2
  have hback' := isBackbendPathFromTo_iff.mp hback
  have hpath' := isBCCPath_iff.mp hback'.2.1
  have hor := hback.bccLastCoord_eq_of_oriented hd
  have hlt_len : π.length - 1 < π.length := Nat.sub_lt (List.length_pos_iff.mpr hpath'.1) one_pos
  have hlast : π[π.length - 1] = w := by
    have hl := hback'.2.2.2.1
    rw [List.getLast?_eq_some_getLast hpath'.1, Option.some.injEq, List.getLast_eq_getElem] at hl
    exact hl
  have hle : ∀ u ∈ π, bccLastCoord d u ≤ bccLastCoord d w := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [hor i hi, ← hlast, hor (π.length - 1) hlt_len]
    omega
  refine isOpenBackbendPathFromTo_iff.mpr ⟨isBackbendPathFromTo_iff.mpr
    ⟨hback'.1, isBCCPath_iff.mpr ⟨hpath'.1, hpath'.2.1, fun u hu ↦ ⟨hpath'.2.2.1 u hu, hle u hu⟩,
        hpath'.2.2.2⟩,
      hback'.2.2.1, hback'.2.2.2.1, hback'.2.2.2.2⟩,
    isOpenBCCPath_iff.mpr ⟨isBCCPath_iff.mpr ⟨hpath'.1, hpath'.2.1,
        fun u hu ↦ ⟨hpath'.2.2.1 u hu, hle u hu⟩, hpath'.2.2.2⟩,
      (isOpenBCCPath_iff.mp hopen).2⟩⟩

theorem oriented_translate_strictTop_box {d : ℕ}
    {ω : BCCBondConfig d} {y : BCCVertex d} (hy0 : 0 ≤ bccLastCoord d y)
    {r : ℕ} {blo bhi clo chi : ℤ}
    (hω : ∀ z' ∈ bccAxisBox d r blo bhi clo chi,
      z' ∈ bccStrictTopCluster (bccBondShift y ω) orientedBackbend
        (bccAxisBox d r blo bhi 0 chi) {0}) :
    ∀ w ∈ bccTranslateSet (bccAxisBox d r blo bhi clo chi) y,
      w ∈ bccStrictTopCluster ω orientedBackbend
        (bccTranslateSet (bccAxisBox d r blo bhi 0 chi) y) {y} := by
  intro w hw
  rw [mem_bccTranslateSet_iff] at hw
  have hmem := hω (w - y) hw
  rw [bccStrictTopCluster_bccBondShift_of_isKCyclic (isKCyclic_orientedBackbend Nat.one_pos)
    ω (bccAxisBox d r blo bhi 0 chi) {0}
    (fun x hx ↦ by rw [Set.mem_singleton_iff] at hx; subst hx; simp only [map_zero, le_refl])
    hy0 (one_dvd _), Set.mem_image] at hmem
  obtain ⟨u, hu, hu_eq⟩ := hmem
  have huw : u = w := by
    have := congrArg (· + y) hu_eq
    simpa [sub_add_cancel] using this
  rw [bccTranslateSet_singleton, zero_add] at hu
  rwa [← huw]

theorem concat_strictTop_seedBox_of_oriented {d kHat rStar : ℕ} (hd : 2 ≤ d)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {ω : BCCBondConfig d}
    {V₁ V₂ V_amb D₀ : Set (BCCVertex d)} {y z : BCCVertex d}
    (hy_reach : y ∈ bccBackbendCluster ω β V₁ D₀)
    (hV₁_sub : V₁ ∩ {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d z} ⊆ V_amb)
    (hV₂_sub : V₂ ∩ {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d z} ⊆ V_amb)
    (hy_lt : bccLastCoord d y + (kCyclicMax kHat β : ℤ) < bccLastCoord d z)
    (hz_reach : ∀ w ∈ bccTranslateSet (bccSeedBox d rStar) z,
      w ∈ bccStrictTopCluster ω orientedBackbend V₂ {y}) :
    bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β V_amb D₀ := by
  intro w hw
  have hwd : bccLastCoord d w = bccLastCoord d z := by
    rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff] at hw
    rw [map_sub] at hw
    omega
  obtain ⟨x₀, hx₀, π₁, hπ₁⟩ := mem_bccBackbendCluster_iff.mp hy_reach
  obtain ⟨y', hy', π₂, hπ₂⟩ := mem_bccStrictTopCluster_iff.mp (hz_reach w hw)
  rw [Set.mem_singleton_iff] at hy'
  rw [hy'] at hπ₂
  have hπ₁_le : IsOpenBackbendPathFromTo ω β V_amb x₀ y π₁ := by
    have h1 := (isOpenBackbendPathFromTo_iff.mp hπ₁).1
    have h2 := (isOpenBackbendPathFromTo_iff.mp hπ₁).2
    have h1' := isBackbendPathFromTo_iff.mp h1
    have hp' := isBCCPath_iff.mp h1'.2.1
    have hmem : ∀ u ∈ π₁, u ∈ V_amb := fun u hu ↦
      hV₁_sub ⟨hp'.2.2.1 u hu, (h1.bccLastCoord_le_end_add_kCyclicMax hcyc hu).trans hy_lt.le⟩
    exact isOpenBackbendPathFromTo_iff.mpr ⟨isBackbendPathFromTo_iff.mpr
      ⟨h1'.1, isBCCPath_iff.mpr ⟨hp'.1, hp'.2.1, hmem, hp'.2.2.2⟩,
        h1'.2.2.1, h1'.2.2.2.1, h1'.2.2.2.2⟩,
      isOpenBCCPath_iff.mpr ⟨isBCCPath_iff.mpr ⟨hp'.1, hp'.2.1, hmem, hp'.2.2.2⟩,
        (isOpenBCCPath_iff.mp h2).2⟩⟩
  have hπ₂_le := isOpenBackbendPath_oriented_inter_le (by omega)
    (isStrictTopOpenBackbendPath_iff.mp hπ₂).1
  have hV₂w : V₂ ∩ {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d w} ⊆ V_amb := by
    rw [hwd]; exact hV₂_sub
  obtain ⟨π, hπ_open, _, hπ_strict⟩ :=
    exists_openBackbendPath_concat_oriented Set.Subset.rfl hV₂w hπ₁_le hπ₂_le
  refine mem_bccStrictTopCluster_iff.mpr ⟨x₀, hx₀, π, isStrictTopOpenBackbendPath_iff.mpr
    ⟨hπ_open, hπ_strict fun u hu ↦ ?_⟩⟩
  have hu_le := (isOpenBackbendPathFromTo_iff.mp hπ₁).1.bccLastCoord_le_end_add_kCyclicMax hcyc hu
  omega

theorem mem_bccAxisBox_side_translate {d lStar tStar : ℕ} (hd : 2 ≤ d)
    {v : Fin (d - 2) → Bool} {x y : BCCVertex d}
    (hx : x ∈ bccAxisBox d lStar 0 0 0 0)
    (hv : ∀ i : Fin (d - 2), x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ≤ 0)
    (hy : y ∈ bccTranslateSet (bccPosSideOrthant v lStar tStar) x) :
    y ∈ bccAxisBox d lStar lStar lStar 0 tStar := by
  rw [mem_bccTranslateSet_iff, mem_bccPosSideOrthant_iff, mem_bccPosSideFace_iff,
    mem_bccSideFace_iff, mem_bccCylBox_iff] at hy
  have hx' := mem_bccAxisBox_iff.mp hx
  refine mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · have hxi : |x.1 i| ≤ (lStar : ℤ) := hx'.1 i hi
    have hyi : 0 ≤ (y.1 i - x.1 i) * bccSignInt (v ⟨i.1, hi⟩) ∧
        (y.1 i - x.1 i) * bccSignInt (v ⟨i.1, hi⟩) ≤ (lStar : ℤ) := hy.2 ⟨i.1, hi⟩
    have hsi : x.1 i * bccSignInt (v ⟨i.1, hi⟩) ≤ 0 := hv ⟨i.1, hi⟩
    cases hb : v ⟨i.1, hi⟩ <;> simp only [hb, bccSignInt_true, bccSignInt_false] at hyi hsi
    · rw [mul_neg_one] at hyi hsi
      rw [abs_le] at hxi ⊢
      omega
    · rw [mul_one] at hyi hsi
      rw [abs_le] at hxi ⊢
      omega
  · have hpen_x := hx'.2.1 hd
    have hpen_y : (y - x).1 ⟨d - 2, by omega⟩ = (lStar : ℤ) := by simpa [hd] using hy.1.2
    rw [BCCVertex.sub_val_apply] at hpen_y
    omega
  · rw [map_sub] at hy; omega
  · rw [map_sub] at hy; omega

theorem bccTranslateSet_bccCylBox_subset_bccAxisBox {d lStar tStar : ℕ} (hd : 2 ≤ d)
    {a blo bhi clo chi : ℤ} {x : BCCVertex d}
    (hx : x ∈ bccAxisBox d lStar 0 0 0 0)
    (ha : 2 * (lStar : ℤ) ≤ a) (hblo : blo ≤ -(lStar : ℤ)) (hbhi : (lStar : ℤ) ≤ bhi)
    (hclo : clo ≤ 0) (hchi : (tStar : ℤ) ≤ chi) :
    bccTranslateSet (bccCylBox d lStar tStar) x ⊆ bccAxisBox d a blo bhi clo chi := by
  have hx_ax : x ∈ bccAxisBox d lStar 0 0 0 0 := hx
  have hsub1 : bccCylBox d lStar tStar =
      bccAxisBox d lStar (-(lStar : ℤ)) lStar 0 tStar :=
    bccCylBox_eq_bccAxisBox hd lStar tStar
  rw [hsub1]
  exact (bccTranslateSet_bccAxisBox_subset hx_ax).trans
    (bccAxisBox_mono (by omega) (by omega) (by omega) (by omega) (by omega))

theorem measurableSet_exists_strictTop {d kHat rStar : ℕ} (hd : 2 ≤ d) (β : BackbendSeq)
    (a blo bhi clo chi a_amb blo_amb bhi_amb clo_amb : ℤ) (D : Set (BCCVertex d)) :
    MeasurableSet {ω : BCCBondConfig d | ∃ z ∈ bccAxisBox d a blo bhi clo chi,
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
      bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} := by
  let S : Set (BCCVertex d) :=
    {z ∈ bccAxisBox d a blo bhi clo chi | (2 * kHat : ℤ) ∣ bccLastCoord d z}
  have hS_fin : S.Finite := (finite_bccAxisBox hd a blo bhi clo chi).subset fun _ hz ↦ hz.1
  have heq : {ω : BCCBondConfig d | ∃ z ∈ bccAxisBox d a blo bhi clo chi,
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
      bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} =
      ⋃ z ∈ S, {ω : BCCBondConfig d | bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
      fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion hS_fin.countable fun z _ ↦
    measurableSet_seed_subset_strictTop β _ D z

theorem dependsOnEdges_exists_strictTop {d kHat rStar : ℕ} (β : BackbendSeq)
    (a blo bhi clo chi a_amb blo_amb bhi_amb clo_amb : ℤ) (D : Set (BCCVertex d)) :
    DependsOnEdges (bccVertexEdges (bccAxisBox d a_amb blo_amb bhi_amb clo_amb chi))
      {ω : BCCBondConfig d | ∃ z ∈ bccAxisBox d a blo bhi clo chi,
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} := by
  let S : Set (BCCVertex d) :=
    {z ∈ bccAxisBox d a blo bhi clo chi | (2 * kHat : ℤ) ∣ bccLastCoord d z}
  have heq : {ω : BCCBondConfig d | ∃ z ∈ bccAxisBox d a blo bhi clo chi,
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
      bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} =
      ⋃ z ∈ S, {ω : BCCBondConfig d | bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨z, hz, hdvd, hsub⟩ ↦ ⟨z, ⟨hz, hdvd⟩, hsub⟩,
      fun ⟨z, ⟨hz, hdvd⟩, hsub⟩ ↦ ⟨z, hz, hdvd, hsub⟩⟩
  rw [heq]
  refine DependsOnEdges.iUnion fun z ↦ DependsOnEdges.iUnion fun hz ↦ ?_
  have hchi : bccLastCoord d z ≤ chi := (mem_bccAxisBox_iff.mp hz.1).2.2.2
  exact (dependsOnEdges_seed_subset_strictTop β _ D z).mono
    (bccVertexEdges_mono (bccAxisBox_mono le_rfl le_rfl le_rfl le_rfl hchi))

theorem isUpperSet_exists_strictTop {d kHat rStar : ℕ} (β : BackbendSeq)
    (a blo bhi clo chi a_amb blo_amb bhi_amb clo_amb : ℤ) (D : Set (BCCVertex d)) :
    IsUpperSet {ω : BCCBondConfig d | ∃ z ∈ bccAxisBox d a blo bhi clo chi,
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
      bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d a_amb blo_amb bhi_amb clo_amb (bccLastCoord d z)) D} := by
  rintro ω₁ ω₂ hω ⟨z, hz, hdvd, hsub⟩
  exact ⟨z, hz, hdvd,
    hsub.trans (bccStrictTopCluster_mono hω le_rfl Set.Subset.rfl Set.Subset.rfl)⟩

end SharedClusterAndTargetHelpers

end Papers.arxiv_2108_10025
