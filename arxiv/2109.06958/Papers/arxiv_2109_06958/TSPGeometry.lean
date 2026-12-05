module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic 2D Euclidean TSP Geometry

This module proves the deterministic geometric inequalities for 2D Euclidean TSP tours needed for
Beardwood–Halton–Hammersley (`TSPAsymptotics.lean`) and the probabilistic CVRP analyses:

## Main definitions

- `Rect`: axis-aligned rectangle `[x0, x0 + w] × [y0, y0 + h]` in `ℝ²` (together with its
  half-open cell `Rect.halfOpen`, perimeter `Rect.perim`, and area `Rect.area`).
- `gridCell`: the `m × m` partition of `[0, 1]²` into pairwise disjoint cells.

## Main results

- `tspCost_insert_le` and `tspCost_union_le`: splicing inequalities for inserting a point or
  merging two finite tours.
- `tspCost_rect_le`: Few-type strip upper bound `tspCost S ≤ 3 √(w h |S|) + 3 w + 3 h`.
- `tspCost_grid_subadd`: `m × m` grid subadditivity on `[0, 1]²`.
- `tspCost_disjoint_rects_superadd`: boundary-patching superadditivity
  `∑ j, tspCost (F ∩ H_j) ≤ tspCost F + 3 ∑ j, perim R_j` for pairwise disjoint half-open
  rectangles `H_j`, via a self-contained Eulerian-circuit theorem on even-degree multigraphs.
- `tspCost_image_scale` and `tspCost_image_translate`: Euclidean similarity scaling of `tspCost`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section BasicPlaneBounds

/-- `L¹` upper bound on Euclidean distance in `ℝ²`: `dist p q ≤ |p 0 - q 0| + |p 1 - q 1|`. -/
theorem dist_plane_le_l1 (p q : Plane) : dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (p 0 - q 0), sq_abs (p 1 - q 1), abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]

/-- `L∞` lower bound on Euclidean distance in `ℝ²`. -/
theorem abs_sub_le_dist_plane (p q : Plane) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (p - q) i
  simpa [Real.norm_eq_abs] using h

/-- Axis-aligned rectangle `[x0, x0 + w] × [y0, y0 + h]` in `ℝ²`. -/
@[ext]
structure Rect where
  /-- Left `x`-coordinate. -/
  x0 : ℝ
  /-- Width (`≥ 0`). -/
  w : ℝ
  /-- Bottom `y`-coordinate. -/
  y0 : ℝ
  /-- Height (`≥ 0`). -/
  h : ℝ
  /-- Nonnegativity of width. -/
  hw : 0 ≤ w
  /-- Nonnegativity of height. -/
  hh : 0 ≤ h

/-- Closed point set `[x0, x0 + w] × [y0, y0 + h]` of a rectangle. -/
def Rect.toSet (R : Rect) : Set Plane :=
  { p | p 0 ∈ Set.Icc R.x0 (R.x0 + R.w) ∧ p 1 ∈ Set.Icc R.y0 (R.y0 + R.h) }

/-- Half-open point set `[x0, x0 + w) × [y0, y0 + h)` of a rectangle. -/
def Rect.halfOpen (R : Rect) : Set Plane :=
  { p | p 0 ∈ Set.Ico R.x0 (R.x0 + R.w) ∧ p 1 ∈ Set.Ico R.y0 (R.y0 + R.h) }

/-- Perimeter `2 (w + h)` of a rectangle. -/
def Rect.perim (R : Rect) : ℝ := 2 * (R.w + R.h)

/-- Area `w * h` of a rectangle. -/
def Rect.area (R : Rect) : ℝ := R.w * R.h

theorem Rect.mem_toSet_iff (R : Rect) {p : Plane} :
    p ∈ R.toSet ↔ p 0 ∈ Set.Icc R.x0 (R.x0 + R.w) ∧ p 1 ∈ Set.Icc R.y0 (R.y0 + R.h) := Iff.rfl

theorem Rect.mem_halfOpen_iff (R : Rect) {p : Plane} :
    p ∈ R.halfOpen ↔ p 0 ∈ Set.Ico R.x0 (R.x0 + R.w) ∧ p 1 ∈ Set.Ico R.y0 (R.y0 + R.h) := Iff.rfl

theorem Rect.perim_eq (R : Rect) : R.perim = 2 * (R.w + R.h) := by rw [Rect.perim]

theorem Rect.area_eq (R : Rect) : R.area = R.w * R.h := by rw [Rect.area]

theorem Rect.halfOpen_subset_toSet (R : Rect) : R.halfOpen ⊆ R.toSet :=
  fun _ hp ↦ ⟨⟨hp.1.1, le_of_lt hp.1.2⟩, ⟨hp.2.1, le_of_lt hp.2.2⟩⟩

theorem Rect.dist_le_add_of_mem {R : Rect} {p q : Plane} (hp : p ∈ R.toSet) (hq : q ∈ R.toSet) :
    dist p q ≤ R.w + R.h := by
  have hx : |p 0 - q 0| ≤ R.w :=
    abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
  have hy : |p 1 - q 1| ≤ R.h :=
    abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
  linarith [dist_plane_le_l1 p q]

theorem Rect.measurableSet_toSet (R : Rect) : MeasurableSet R.toSet :=
  (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurableSet_Icc).inter
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Icc))

theorem Rect.measurableSet_halfOpen (R : Rect) : MeasurableSet R.halfOpen :=
  (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurableSet_Ico).inter
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Ico))

theorem Rect.volume_toSet (R : Rect) : volume R.toSet = ENNReal.ofReal R.area := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : R.toSet = e ⁻¹' (Set.univ.pi fun i : Fin 2 ↦
      if i = 0 then Set.Icc R.x0 (R.x0 + R.w) else Set.Icc R.y0 (R.y0 + R.h)) := by
    ext p
    simp only [Rect.toSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, e]
    rfl
  rw [hpre, mp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> exact measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul R.hw, Rect.area_eq]

theorem Rect.volume_halfOpen (R : Rect) : volume R.halfOpen = ENNReal.ofReal R.area := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : R.halfOpen = e ⁻¹' (Set.univ.pi fun i : Fin 2 ↦
      if i = 0 then Set.Ico R.x0 (R.x0 + R.w) else Set.Ico R.y0 (R.y0 + R.h)) := by
    ext p
    simp only [Rect.halfOpen, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, e]
    rfl
  rw [hpre, mp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> exact measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    Real.volume_Ico, add_sub_cancel_left, ← ENNReal.ofReal_mul R.hw, Rect.area_eq]

/-- Inserting a point `p` into a finite set `F` increases `tspCost` by at most `2 * dist p q` for
any `q ∈ F`. -/
theorem tspCost_insert_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {F : Finset X} {p q : X} (hq : q ∈ F) :
    tspCost (insert p F) ≤ tspCost F + 2 * dist p q := by
  obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour F
  have ht' := isTSPTour_iff.mp ht
  have hqt : q ∈ t := (ht'.2 q).2 hq
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hqt
  let w : List X := u ++ q :: p :: q :: v
  have hcov : ∀ x ∈ insert p F, x ∈ w := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · simp [w]
    · have hxt := (ht'.2 x).2 hxF
      simp only [w, List.mem_append, List.mem_cons] at hxt ⊢
      rcases hxt with hu | rfl | hv
      · exact Or.inl hu
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hv)))
  have hcyc : cycleCost w = cycleCost (u ++ q :: v) + 2 * dist p q := by
    have h1 := cycleCost_append_comm u (q :: p :: q :: v)
    have h2 := cycleCost_append_comm u (q :: v)
    dsimp only [w]
    rw [h1, h2]
    have hpc : ∀ rest : List X,
        cycleCost (q :: p :: q :: rest) = dist q p + dist p q + cycleCost (q :: rest) := by
      intro rest
      cases rest with
      | nil => simp [cycleCost_cons_cons, pathCost_cons_cons, dist_self]
      | cons a as =>
        simp only [cycleCost_cons_cons, List.cons_append, pathCost_cons_cons]
        ring
    have h3 : (q :: p :: q :: v) ++ u = q :: p :: q :: (v ++ u) := rfl
    have h4 : (q :: v) ++ u = q :: (v ++ u) := rfl
    rw [h3, h4, hpc (v ++ u), dist_comm q p]
    ring
  calc tspCost (insert p F) ≤ cycleCost w := tspCost_le_cycleCost_of_subset hcov
    _ = cycleCost (u ++ q :: v) + 2 * dist p q := hcyc
    _ = tspCost F + 2 * dist p q := by rw [hct]

/-- Inserting a point `p` into a nonempty finite set `F` increases `tspCost` by at most
`2 * nnDist p F`. -/
theorem tspCost_insert_le_nnDist {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {F : Finset X} (hF : F.Nonempty) (p : X) :
    tspCost (insert p F) ≤ tspCost F + 2 * nnDist p F := by
  obtain ⟨q, hq, heq⟩ := exists_mem_nnDist_eq (x := p) hF
  rw [← heq]
  exact tspCost_insert_le hq

/-- Merging two finite TSP tours with a bridge pair `(a, b)` costs at most
`tspCost F₁ + tspCost F₂ + 2 * dist a b`. -/
theorem tspCost_union_le_of_mem {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {F₁ F₂ : Finset X} {a b : X} (ha : a ∈ F₁) (hb : b ∈ F₂) :
    tspCost (F₁ ∪ F₂) ≤ tspCost F₁ + tspCost F₂ + 2 * dist a b := by
  obtain ⟨t₁, ht₁, hc₁⟩ := exists_optimal_tspTour F₁
  obtain ⟨t₂, ht₂, hc₂⟩ := exists_optimal_tspTour F₂
  obtain ⟨u₁, v₁, rfl⟩ := List.append_of_mem (((isTSPTour_iff.mp ht₁).2 a).2 ha)
  obtain ⟨u₂, v₂, rfl⟩ := List.append_of_mem (((isTSPTour_iff.mp ht₂).2 b).2 hb)
  let r₁ := v₁ ++ u₁
  let r₂ := v₂ ++ u₂
  let w : List X := a :: ((b :: r₂ ++ [b, a]) ++ r₁)
  have hcov : ∀ x ∈ F₁ ∪ F₂, x ∈ w := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · have hxt := ((isTSPTour_iff.mp ht₁).2 x).2 hx1
      simp only [w, r₁, List.mem_append, List.mem_cons] at hxt ⊢
      tauto
    · have hxt := ((isTSPTour_iff.mp ht₂).2 x).2 hx2
      simp only [w, r₂, List.mem_append, List.mem_cons] at hxt ⊢
      tauto
  have hcyc : cycleCost w =
    cycleCost (u₁ ++ a :: v₁) + cycleCost (u₂ ++ b :: v₂) + 2 * dist a b := by
    have hc1_eq : cycleCost (u₁ ++ a :: v₁) = pathCost (a :: r₁ ++ [a]) := by
      rw [cycleCost_append_comm u₁ (a :: v₁)]
      change cycleCost (a :: r₁) = pathCost (a :: r₁ ++ [a])
      cases r₁ with
      | nil => simp [dist_self]
      | cons y ys => simp [cycleCost_cons_cons]
    have hc2_eq : cycleCost (u₂ ++ b :: v₂) = pathCost (b :: r₂ ++ [b]) := by
      rw [cycleCost_append_comm u₂ (b :: v₂)]
      change cycleCost (b :: r₂) = pathCost (b :: r₂ ++ [b])
      cases r₂ with
      | nil => simp [dist_self]
      | cons y ys => simp [cycleCost_cons_cons]
    have hw_eq : cycleCost w = pathCost (w ++ [a]) := by
      dsimp only [w]
      have hne : (b :: r₂ ++ [b, a]) ++ r₁ ≠ [] := by simp
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      rw [hy, cycleCost_cons_cons]
    have hpath : pathCost (w ++ [a]) =
        dist a b + pathCost (b :: r₂ ++ [b]) + dist b a + pathCost (a :: r₁ ++ [a]) := by
      have h1 : w ++ [a] = a :: ((b :: r₂ ++ [b]) ++ (a :: r₁ ++ [a])) := by
        simp [w, List.append_assoc]
      rw [h1]
      have h2 : a :: ((b :: r₂ ++ [b]) ++ (a :: r₁ ++ [a])) =
          [a] ++ (b :: (r₂ ++ [b])) ++ (a :: (r₁ ++ [a])) := by simp [List.append_assoc]
      have h3 : pathCost (a :: ((b :: r₂ ++ [b]) ++ (a :: r₁ ++ [a]))) =
          dist a b + pathCost ((b :: r₂ ++ [b]) ++ a :: (r₁ ++ [a])) := by
        simp only [List.cons_append, pathCost_cons_cons]
      rw [h3]
      have h4 : pathCost ((b :: r₂ ++ [b]) ++ a :: (r₁ ++ [a])) =
          pathCost (b :: r₂ ++ [b]) + dist b a + pathCost (a :: r₁ ++ [a]) := by
        have hlast : (b :: r₂ ++ [b]).getLast (by simp) = b := List.getLast_append_singleton ..
        have happ := pathCost_append_cons (b :: r₂ ++ [b]) a (r₁ ++ [a])
        have hpc : pathCost ((b :: r₂ ++ [b]) ++ [a]) = pathCost (b :: r₂ ++ [b]) + dist b a := by
          have := pathCost_cons_append_singleton b a (r₂ ++ [b])
          rw [show (b :: (r₂ ++ [b])).getLast (List.cons_ne_nil _ _) = b from hlast] at this
          simpa [List.cons_append] using this
        rw [happ, hpc]
        simp [List.cons_append]
      rw [h4]; ring
    rw [hw_eq, hpath, hc1_eq, hc2_eq, dist_comm b a]
    ring
  calc tspCost (F₁ ∪ F₂) ≤ cycleCost w := tspCost_le_cycleCost_of_subset hcov
    _ = tspCost F₁ + tspCost F₂ + 2 * dist a b := by rw [hcyc, hc₁, hc₂]

/-- Merging two finite sets inside a rectangle `R` increases `tspCost` by at most `2 (w + h)`. -/
theorem tspCost_union_le_rect {R : Rect} {F₁ F₂ : Finset Plane}
    (h1 : ∀ p ∈ F₁, p ∈ R.toSet) (h2 : ∀ p ∈ F₂, p ∈ R.toSet) :
    tspCost (F₁ ∪ F₂) ≤ tspCost F₁ + tspCost F₂ + 2 * (R.w + R.h) := by
  rcases F₁.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp; linarith [R.hw, R.hh]
  · rcases F₂.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp; linarith [R.hw, R.hh]
    · linarith [tspCost_union_le_of_mem ha hb, R.dist_le_add_of_mem (h1 a ha) (h2 b hb)]

/-- Scaling all points by `c ≥ 0` scales `tspCost` by `c`. -/
theorem tspCost_image_smul {c : ℝ} (hc : 0 ≤ c) (F : Finset Plane) :
    tspCost (F.image (fun p ↦ c • p)) = c * tspCost F := by
  have hdist : ∀ p q : Plane, dist (c • p) (c • q) = c * dist p q := fun p q ↦ by
    rw [dist_smul₀, Real.norm_of_nonneg hc]
  have hpath : ∀ l : List Plane, pathCost (l.map (fun p ↦ c • p)) = c * pathCost l := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      cases as with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, pathCost_cons_cons] at ih ⊢
        rw [ih, hdist]; ring
  have hcyc : ∀ l : List Plane, cycleCost (l.map (fun p ↦ c • p)) = c * cycleCost l := by
    intro l
    cases l with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, cycleCost_cons_cons]
        have heq : (c • a) :: (c • b) :: (bs.map (fun p ↦ c • p)) ++ [c • a] =
            ((a :: b :: bs) ++ [a]).map (fun p ↦ c • p) := by simp
        rw [heq, hpath]
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have hsub : (F.image (fun p : Plane ↦ (0 : ℝ) • p)) ⊆ {0} := by
      intro x hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp
    have hle : tspCost (F.image (fun p : Plane ↦ (0 : ℝ) • p)) ≤ tspCost ({0} : Finset Plane) :=
      tspCost_mono hsub
    rw [tspCost_singleton] at hle
    simp only [zero_mul]
    exact le_antisymm hle (tspCost_nonneg _)
  · apply le_antisymm
    · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour F
      have hcov : ∀ x ∈ F.image (fun p ↦ c • p), x ∈ t.map (fun p ↦ c • p) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_map.mpr ⟨p, ((isTSPTour_iff.mp ht).2 p).2 hp, rfl⟩
      calc tspCost (F.image (fun p ↦ c • p))
          ≤ cycleCost (t.map (fun p ↦ c • p)) := tspCost_le_cycleCost_of_subset hcov
        _ = c * tspCost F := by rw [hcyc, hct]
    · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (F.image (fun p ↦ c • p))
      have hinj : Function.Injective (fun p : Plane ↦ c • p) := fun p q hpq ↦ by
        have := congrArg (fun v : Plane ↦ c⁻¹ • v) hpq
        simpa [smul_smul, inv_mul_cancel₀ hcpos.ne'] using this
      have hcov : ∀ p ∈ F, p ∈ t.map (fun q ↦ c⁻¹ • q) := by
        intro p hp
        have hcp : c • p ∈ t := ((isTSPTour_iff.mp ht).2 (c • p)).2
          (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        exact List.mem_map.mpr ⟨c • p, hcp, by simp [smul_smul, inv_mul_cancel₀ hcpos.ne']⟩
      have hinv : cycleCost (t.map (fun q ↦ c⁻¹ • q)) = c⁻¹ * cycleCost t := by
        have hpath_inv : ∀ l : List Plane,
            pathCost (l.map (fun q ↦ c⁻¹ • q)) = c⁻¹ * pathCost l := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih =>
            cases as with
            | nil => simp
            | cons b bs =>
              simp only [List.map_cons, pathCost_cons_cons] at ih ⊢
              rw [ih, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hc)]; ring
        cases t with
        | nil => simp
        | cons a as =>
          cases as with
          | nil => simp
          | cons b bs =>
            simp only [List.map_cons, cycleCost_cons_cons]
            have heq : (c⁻¹ • a) :: (c⁻¹ • b) :: (bs.map (fun q ↦ c⁻¹ • q)) ++ [c⁻¹ • a] =
                ((a :: b :: bs) ++ [a]).map (fun q ↦ c⁻¹ • q) := by simp
            rw [heq, hpath_inv]
      have hle : tspCost F ≤ c⁻¹ * tspCost (F.image (fun p ↦ c • p)) := by
        calc tspCost F ≤ cycleCost (t.map (fun q ↦ c⁻¹ • q)) := tspCost_le_cycleCost_of_subset hcov
          _ = c⁻¹ * tspCost (F.image (fun p ↦ c • p)) := by rw [hinv, hct]
      have hmul := mul_le_mul_of_nonneg_left hle hc
      rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul

/-- Translating all points by `v : Plane` preserves `tspCost`. -/
theorem tspCost_image_add (v : Plane) (F : Finset Plane) :
    tspCost (F.image (fun p ↦ p + v)) = tspCost F := by
  have hcyc : ∀ (w : Plane) (l : List Plane),
      cycleCost (l.map (fun p ↦ p + w)) = cycleCost l := by
    intro w l
    have hpath : ∀ l : List Plane, pathCost (l.map (fun p ↦ p + w)) = pathCost l := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        cases as with
        | nil => simp
        | cons b bs =>
          simp only [List.map_cons, pathCost_cons_cons] at ih ⊢
          rw [ih, dist_add_right]
    cases l with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, cycleCost_cons_cons]
        have heq : (a + w) :: (b + w) :: (bs.map (fun p ↦ p + w)) ++ [a + w] =
            ((a :: b :: bs) ++ [a]).map (fun p ↦ p + w) := by simp
        rw [heq, hpath]
  apply le_antisymm
  · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour F
    calc tspCost (F.image (fun p ↦ p + v))
        ≤ cycleCost (t.map (fun p ↦ p + v)) := tspCost_le_cycleCost_of_subset fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact List.mem_map.mpr ⟨p, ((isTSPTour_iff.mp ht).2 p).2 hp, rfl⟩
      _ = tspCost F := by rw [hcyc, hct]
  · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (F.image (fun p ↦ p + v))
    calc tspCost F
        ≤ cycleCost (t.map (fun q ↦ q + (-v))) := tspCost_le_cycleCost_of_subset fun p hp ↦ by
          have hmem : p + v ∈ t := ((isTSPTour_iff.mp ht).2 (p + v)).2
            (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
          exact List.mem_map.mpr ⟨p + v, hmem, by simp⟩
      _ = tspCost (F.image (fun p ↦ p + v)) := by rw [hcyc, hct]

end BasicPlaneBounds

section FewStripAndGridSubadditivity

/-- Few-type strip upper bound: any finite subset `S` of a rectangle `R` satisfies
`tspCost S ≤ 3 * √(R.w * R.h * |S|) + 3 * R.w + 3 * R.h`. -/
theorem tspCost_rect_le {R : Rect} {S : Finset Plane} (hS : ∀ p ∈ S, p ∈ R.toSet) :
    tspCost S ≤ 3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) + 3 * R.w + 3 * R.h := by
  by_cases hcard : S.card ≤ 1
  · have hzero : tspCost S = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, tspCost_empty]
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; exact tspCost_singleton x
    rw [hzero]
    have : 0 ≤ R.w := R.hw
    have : 0 ≤ R.h := R.hh
    positivity
  · push Not at hcard
    have hsort_y : ∀ (l : List Plane), (∀ p ∈ l, p ∈ R.toSet) → l.Pairwise (fun p q ↦ p 1 ≤ q 1) →
        ∀ w_strip : ℝ, 0 ≤ w_strip → (∀ p ∈ l, ∀ q ∈ l, |p 0 - q 0| ≤ w_strip) →
        pathCost l ≤ (l.length : ℝ) * w_strip + R.h := by
      intro l
      have haux : ∀ (a : Plane) (as : List Plane),
          (∀ p ∈ a :: as, p ∈ R.toSet) → (a :: as).Pairwise (fun p q ↦ p 1 ≤ q 1) →
          ∀ w_strip : ℝ, (∀ p ∈ a :: as, ∀ q ∈ a :: as, |p 0 - q 0| ≤ w_strip) →
          pathCost (a :: as) ≤
            (as.length : ℝ) * w_strip + ((a :: as).getLast (List.cons_ne_nil _ _) 1 - a 1) := by
        intro a as
        induction as generalizing a with
        | nil => intro _ _ _ _; simp
        | cons b bs ih =>
          intro hmem hpw w_strip hwidth
          have hab_y : a 1 ≤ b 1 := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
          have hab_x : |a 0 - b 0| ≤ w_strip :=
            hwidth a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
          have hdist_ab : dist a b ≤ w_strip + (b 1 - a 1) := by
            have h1 := dist_plane_le_l1 a b
            have hy : |a 1 - b 1| = b 1 - a 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          have hih := ih b (fun p hp ↦ hmem p (List.mem_cons_of_mem a hp))
            (List.pairwise_cons.mp hpw).2 w_strip
            (fun p hp q hq ↦ hwidth p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq))
          have hlast : (a :: b :: bs).getLast (List.cons_ne_nil _ _) =
              (b :: bs).getLast (List.cons_ne_nil _ _) := rfl
          rw [pathCost_cons_cons, hlast]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      intro hmem hpw w_strip hw_nn hwidth
      cases l with
      | nil =>
        simp only [pathCost_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, zero_add]
        exact R.hh
      | cons a as =>
        have h1 := haux a as hmem hpw w_strip hwidth
        have ha_mem := hmem a List.mem_cons_self
        have hlast_mem := hmem ((a :: as).getLast (List.cons_ne_nil _ _)) (List.getLast_mem _)
        have hdiff : (a :: as).getLast (List.cons_ne_nil _ _) 1 - a 1 ≤ R.h := by
          linarith [ha_mem.2.1, hlast_mem.2.2]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    by_cases hw0 : R.w = 0
    · let l := S.toList.mergeSort (fun p q : Plane ↦ decide (p 1 ≤ q 1))
      have hperm : l.Perm S.toList := List.mergeSort_perm _ _
      have hpw : l.Pairwise (fun p q ↦ p 1 ≤ q 1) := by
        have := List.pairwise_mergeSort (le := fun p q : Plane ↦ decide (p 1 ≤ q 1))
          (fun a b c h1 h2 ↦
            decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
          (fun a b ↦ by
            rw [Bool.or_eq_true]
            rcases le_total (a 1) (b 1) with h | h
            · exact Or.inl (decide_eq_true h)
            · exact Or.inr (decide_eq_true h)) S.toList
        exact this.imp fun h ↦ of_decide_eq_true h
      have hmem : ∀ p ∈ l, p ∈ R.toSet := fun p hp ↦
        hS p (Finset.mem_toList.mp (hperm.subset hp))
      have hwidth : ∀ p ∈ l, ∀ q ∈ l, |p 0 - q 0| ≤ 0 := fun p hp q hq ↦ by
        have h1 := (hmem p hp).1; have h2 := (hmem q hq).1
        rw [hw0, add_zero] at h1 h2
        have hp0 : p 0 = R.x0 := le_antisymm h1.2 h1.1
        have hq0 : q 0 = R.x0 := le_antisymm h2.2 h2.1
        simp [hp0, hq0]
      have hpc := hsort_y l hmem hpw 0 le_rfl hwidth
      have hcyc : cycleCost l ≤ 2 * R.h := by
        cases hl : l with
        | nil => simp; linarith [R.hh]
        | cons a as =>
          cases as with
          | nil => simp; linarith [R.hh]
          | cons b bs =>
            rw [cycleCost_cons_cons, pathCost_cons_append_singleton]
            have hlast : (a :: b :: bs).getLast (List.cons_ne_nil _ _) ∈ l := by
              rw [hl]; exact List.getLast_mem _
            have ha_in : a ∈ l := by rw [hl]; exact List.mem_cons_self
            have hcl : dist ((a :: b :: bs).getLast (List.cons_ne_nil _ _)) a ≤ R.h := by
              have := R.dist_le_add_of_mem (hmem _ hlast) (hmem a ha_in)
              linarith
            rw [hl] at hpc
            linarith
      have hcov : ∀ x ∈ S, x ∈ l := fun x hx ↦ hperm.symm.subset (Finset.mem_toList.mpr hx)
      calc tspCost S ≤ cycleCost l := tspCost_le_cycleCost_of_subset hcov
        _ ≤ 2 * R.h := hcyc
        _ ≤ 3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) + 3 * R.w + 3 * R.h := by
            linarith [R.hh, R.hw, Real.sqrt_nonneg (R.w * R.h * (S.card : ℝ))]
    · by_cases hh0 : R.h = 0
      · let l := S.toList.mergeSort (fun p q : Plane ↦ decide (p 0 ≤ q 0))
        have hperm : l.Perm S.toList := List.mergeSort_perm _ _
        have hpw : l.Pairwise (fun p q ↦ p 0 ≤ q 0) := by
          have := List.pairwise_mergeSort (le := fun p q : Plane ↦ decide (p 0 ≤ q 0))
            (fun a b c h1 h2 ↦
              decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
            (fun a b ↦ by
              rw [Bool.or_eq_true]
              rcases le_total (a 0) (b 0) with h | h
              · exact Or.inl (decide_eq_true h)
              · exact Or.inr (decide_eq_true h)) S.toList
          exact this.imp fun h ↦ of_decide_eq_true h
        have hmem : ∀ p ∈ l, p ∈ R.toSet := fun p hp ↦
          hS p (Finset.mem_toList.mp (hperm.subset hp))
        have hpc_x : ∀ (a : Plane) (as : List Plane),
            (∀ p ∈ a :: as, p ∈ R.toSet) → (a :: as).Pairwise (fun p q ↦ p 0 ≤ q 0) →
            pathCost (a :: as) ≤ (a :: as).getLast (List.cons_ne_nil _ _) 0 - a 0 := by
          intro a as
          induction as generalizing a with
          | nil => intro _ _; simp
          | cons b bs ih =>
            intro hm hp
            have h1 := (hm a List.mem_cons_self).2
            have h2 := (hm b (List.mem_cons_of_mem a List.mem_cons_self)).2
            rw [hh0, add_zero] at h1 h2
            have hab_x : a 0 ≤ b 0 := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
            have hdist_ab : dist a b ≤ b 0 - a 0 := by
              have h := dist_plane_le_l1 a b
              have hy : a 1 - b 1 = 0 := by linarith [h1.1, h1.2, h2.1, h2.2]
              have hx : |a 0 - b 0| = b 0 - a 0 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              simp only [hy, abs_zero, add_zero, hx] at h
              exact h
            have hih := ih b (fun p hp' ↦ hm p (List.mem_cons_of_mem a hp'))
              (List.pairwise_cons.mp hp).2
            rw [pathCost_cons_cons]
            change dist a b + pathCost (b :: bs) ≤ (b :: bs).getLast (List.cons_ne_nil _ _) 0 - a 0
            linarith
        have hcyc : cycleCost l ≤ 2 * R.w := by
          cases hl : l with
          | nil => simp; linarith [R.hw]
          | cons a as =>
            cases as with
            | nil => simp; linarith [R.hw]
            | cons b bs =>
              rw [cycleCost_cons_cons, pathCost_cons_append_singleton]
              rw [hl] at hmem hpw
              have h1 := hpc_x a (b :: bs) hmem hpw
              have ha_m := hmem a List.mem_cons_self
              have hl_m := hmem ((a :: b :: bs).getLast (List.cons_ne_nil _ _)) (List.getLast_mem _)
              have hcl := R.dist_le_add_of_mem hl_m ha_m
              linarith [ha_m.1.1, hl_m.1.2, hh0]
        have hcov : ∀ x ∈ S, x ∈ l := fun x hx ↦ hperm.symm.subset (Finset.mem_toList.mpr hx)
        calc tspCost S ≤ cycleCost l := tspCost_le_cycleCost_of_subset hcov
          _ ≤ 2 * R.w := hcyc
          _ ≤ 3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) + 3 * R.w + 3 * R.h := by
              linarith [R.hh, R.hw, Real.sqrt_nonneg (R.w * R.h * (S.card : ℝ))]
      · have hw_pos : 0 < R.w := lt_of_le_of_ne R.hw (Ne.symm hw0)
        have hh_pos : 0 < R.h := lt_of_le_of_ne R.hh (Ne.symm hh0)
        set m : ℕ := max 1 ⌈Real.sqrt ((S.card : ℝ) * R.w / (2 * R.h))⌉₊
        have hm1 : 1 ≤ m := le_max_left _ _
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        let stripIdx (p : Plane) : ℕ := min (m - 1) ⌊((p 0 - R.x0) / R.w) * (m : ℝ)⌋₊
        have hstrip_lt : ∀ p, stripIdx p < m := fun p ↦ by
          have : stripIdx p ≤ m - 1 := Nat.min_le_left _ _
          omega
        have hstrip_x : ∀ p ∈ R.toSet,
            R.x0 + (stripIdx p : ℝ) * (R.w / (m : ℝ)) ≤ p 0 ∧
            p 0 ≤ R.x0 + ((stripIdx p : ℝ) + 1) * (R.w / (m : ℝ)) := by
          intro p hp
          set t := ((p 0 - R.x0) / R.w) * (m : ℝ)
          have ht0 : 0 ≤ t := by
            have : 0 ≤ p 0 - R.x0 := by linarith [hp.1.1]
            positivity
          have htm : t ≤ (m : ℝ) := by
            have h1 : (p 0 - R.x0) / R.w ≤ 1 := by
              rw [div_le_one hw_pos]; linarith [hp.1.2]
            nlinarith
          have hlo : (stripIdx p : ℝ) ≤ t := by
            have hle : stripIdx p ≤ ⌊t⌋₊ := Nat.min_le_right _ _
            exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le ht0)
          have hhi : t ≤ (stripIdx p : ℝ) + 1 := by
            by_cases hfl : ⌊t⌋₊ ≤ m - 1
            · have heq : stripIdx p = ⌊t⌋₊ := Nat.min_eq_right hfl
              rw [heq]; exact le_of_lt (Nat.lt_floor_add_one t)
            · push Not at hfl
              have heq : stripIdx p = m - 1 := Nat.min_eq_left (le_of_lt hfl)
              rw [heq, Nat.cast_sub hm1, Nat.cast_one]
              linarith
          have h1 : (stripIdx p : ℝ) * (R.w / (m : ℝ)) ≤ p 0 - R.x0 := by
            have := mul_le_mul_of_nonneg_right hlo (show 0 ≤ R.w / (m : ℝ) by positivity)
            have hteq : t * (R.w / (m : ℝ)) = p 0 - R.x0 := by
              dsimp only [t]; field_simp [hw_pos.ne', hm_pos.ne']
            linarith
          have h2 : p 0 - R.x0 ≤ ((stripIdx p : ℝ) + 1) * (R.w / (m : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hhi (show 0 ≤ R.w / (m : ℝ) by positivity)
            have hteq : t * (R.w / (m : ℝ)) = p 0 - R.x0 := by
              dsimp only [t]; field_simp [hw_pos.ne', hm_pos.ne']
            linarith
          exact ⟨by linarith, by linarith⟩
        let bucket (j : Fin m) : List Plane :=
          (S.toList.filter (fun p ↦ decide (stripIdx p = j.val))).mergeSort
            (fun p q : Plane ↦ decide (p 1 ≤ q 1))
        let walk : List Plane := ((List.finRange m).map bucket).flatten
        have hcov : ∀ p ∈ S, p ∈ walk := by
          intro p hp
          let j : Fin m := ⟨stripIdx p, hstrip_lt p⟩
          refine List.mem_flatten.mpr ⟨bucket j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
          refine (List.mergeSort_perm _ _).symm.subset
            (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hp, ?_⟩)
          simp [j]
        have hbucket_cost : ∀ j : Fin m,
            pathCost (bucket j) ≤ ((bucket j).length : ℝ) * (R.w / (m : ℝ)) + R.h := by
          intro j
          have hperm := List.mergeSort_perm
            (S.toList.filter (fun p ↦ decide (stripIdx p = j.val)))
            (fun p q : Plane ↦ decide (p 1 ≤ q 1))
          have hmem : ∀ p ∈ bucket j, p ∈ R.toSet := fun p hp ↦
            hS p (Finset.mem_toList.mp (List.mem_filter.mp (hperm.subset hp)).1)
          have hidx : ∀ p ∈ bucket j, stripIdx p = j.val := fun p hp ↦
            of_decide_eq_true (List.mem_filter.mp (hperm.subset hp)).2
          have hpw : (bucket j).Pairwise (fun p q ↦ p 1 ≤ q 1) := by
            have := List.pairwise_mergeSort (le := fun p q : Plane ↦ decide (p 1 ≤ q 1))
              (fun a b c h1 h2 ↦
                decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
              (fun a b ↦ by
                rw [Bool.or_eq_true]
                rcases le_total (a 1) (b 1) with h | h
                · exact Or.inl (decide_eq_true h)
                · exact Or.inr (decide_eq_true h))
              (S.toList.filter (fun p ↦ decide (stripIdx p = j.val)))
            exact this.imp fun h ↦ of_decide_eq_true h
          have hwidth : ∀ p ∈ bucket j, ∀ q ∈ bucket j, |p 0 - q 0| ≤ R.w / (m : ℝ) := by
            intro p hp q hq
            have hp_x := hstrip_x p (hmem p hp)
            have hq_x := hstrip_x q (hmem q hq)
            rw [hidx p hp] at hp_x; rw [hidx q hq] at hq_x
            rw [abs_le]
            constructor <;> linarith [hp_x.1, hp_x.2, hq_x.1, hq_x.2]
          have h1 := hsort_y (bucket j) hmem hpw (R.w / (m : ℝ)) (by positivity) hwidth
          have hnn : 0 ≤ R.w / (m : ℝ) := by positivity
          linarith
        have hlen_sum : ∑ j : Fin m, (bucket j).length = S.card := by
          have h1 : ∀ l : List Plane, (∀ p ∈ l, stripIdx p < m) →
              ∑ j : Fin m, (l.filter (fun p ↦ decide (stripIdx p = j.val))).length = l.length := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a as ih =>
              intro hlt
              have ha := hlt a List.mem_cons_self
              have hih := ih fun p hp ↦ hlt p (List.mem_cons_of_mem a hp)
              have hstep : ∀ j : Fin m,
                  ((a :: as).filter (fun p ↦ decide (stripIdx p = j.val))).length =
                    (if stripIdx a = j.val then 1 else 0) +
                      (as.filter (fun p ↦ decide (stripIdx p = j.val))).length := by
                intro j
                rw [List.filter_cons]
                by_cases h : stripIdx a = j.val
                · simp [h]; omega
                · simp [h]
              simp_rw [hstep]
              rw [Finset.sum_add_distrib, hih, List.length_cons]
              have h1 : ∑ j : Fin m, (if stripIdx a = j.val then 1 else 0) = 1 := by
                have hcongr : ∀ j : Fin m, (if stripIdx a = j.val then 1 else 0) =
                    if j = ⟨stripIdx a, ha⟩ then 1 else 0 := fun j ↦ by
                  by_cases hj : j = ⟨stripIdx a, ha⟩
                  · subst hj; simp
                  · have : stripIdx a ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
                    simp [hj, this]
                simp_rw [hcongr]
                simp
              omega
          have heq : ∀ j : Fin m, (bucket j).length =
              (S.toList.filter (fun p ↦ decide (stripIdx p = j.val))).length := fun j ↦
            (List.mergeSort_perm _ _).length_eq
          simp_rw [heq]
          rw [h1 S.toList (fun p _ ↦ hstrip_lt p), Finset.length_toList]
        -- Bound `pathCost` of flattening nonempty buckets in strictly increasing strip order
        have hbucket_mem : ∀ j : Fin m, ∀ p ∈ bucket j, p ∈ R.toSet ∧ stripIdx p = j.val := by
          intro j p hp
          have hperm := List.mergeSort_perm
            (S.toList.filter (fun p ↦ decide (stripIdx p = j.val)))
            (fun p q : Plane ↦ decide (p 1 ≤ q 1))
          have hf := List.mem_filter.mp (hperm.subset hp)
          exact ⟨hS p (Finset.mem_toList.mp hf.1), of_decide_eq_true hf.2⟩
        have hflat_eq : ∀ ls : List (Fin m),
            (ls.map bucket).flatten =
              ((ls.filter (fun j ↦ decide (bucket j ≠ []))).map bucket).flatten := by
          intro ls
          induction ls with
          | nil => simp
          | cons j js ih =>
            by_cases hne : bucket j = []
            · simp [hne, ih]
            · simp [hne, ih]
        have hjump_dist : ∀ (j₁ j₂ : Fin m), j₁ < j₂ → ∀ p ∈ bucket j₁, ∀ q ∈ bucket j₂,
            dist p q ≤ ((j₂.val : ℝ) - (j₁.val : ℝ) + 1) * (R.w / (m : ℝ)) + R.h := by
          intro j₁ j₂ hlt p hp q hq
          have hp_m := hbucket_mem j₁ p hp
          have hq_m := hbucket_mem j₂ q hq
          have hp_x := hstrip_x p hp_m.1; rw [hp_m.2] at hp_x
          have hq_x := hstrip_x q hq_m.1; rw [hq_m.2] at hq_x
          have h12 : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by
            exact_mod_cast (by omega : j₁.val + 1 ≤ j₂.val)
          have hx_abs : |p 0 - q 0| ≤ ((j₂.val : ℝ) - (j₁.val : ℝ) + 1) * (R.w / (m : ℝ)) := by
            have hw_nn : 0 ≤ R.w / (m : ℝ) := by positivity
            rw [abs_le]
            constructor
            · have : p 0 - q 0 ≥ ((j₁.val : ℝ) - ((j₂.val : ℝ) + 1)) * (R.w / (m : ℝ)) := by
                linarith [hp_x.1, hq_x.2]
              linarith
            · have : p 0 - q 0 ≤ (((j₁.val : ℝ) + 1) - (j₂.val : ℝ)) * (R.w / (m : ℝ)) := by
                linarith [hp_x.2, hq_x.1]
              nlinarith
          have hy_abs : |p 1 - q 1| ≤ R.h :=
            abs_le.mpr ⟨by linarith [hp_m.1.2.1, hq_m.1.2.2], by linarith [hp_m.1.2.2, hq_m.1.2.1]⟩
          linarith [dist_plane_le_l1 p q]
        have hne_flat_bound : ∀ (j : Fin m) (js : List (Fin m)),
            (j :: js).Pairwise (· < ·) → (∀ u ∈ j :: js, bucket u ≠ []) →
            pathCost (((j :: js).map bucket).flatten) ≤
              ((j :: js).map (fun u ↦ pathCost (bucket u))).sum +
              (js.length : ℝ) * R.h +
              ((((j :: js).getLast (List.cons_ne_nil _ _)).val : ℝ) - (j.val : ℝ) +
                (js.length : ℝ)) * (R.w / (m : ℝ)) := by
          intro j js
          induction js generalizing j with
          | nil => intro _ _; simp
          | cons j₂ rest ih =>
            intro hpw hne_all
            have hj_lt : j < j₂ := (List.pairwise_cons.mp hpw).1 j₂ List.mem_cons_self
            have hj_ne : bucket j ≠ [] := hne_all j List.mem_cons_self
            have hj₂_ne : bucket j₂ ≠ [] := hne_all j₂ (List.mem_cons_of_mem j List.mem_cons_self)
            obtain ⟨q, qs, hq_eq⟩ := List.exists_cons_of_ne_nil hj₂_ne
            have htail_eq : (((j₂ :: rest).map bucket).flatten) =
                q :: (qs ++ (rest.map bucket).flatten) := by
              simp [hq_eq]
            have hstep : pathCost (((j :: j₂ :: rest).map bucket).flatten) =
                pathCost (bucket j) + dist ((bucket j).getLast hj_ne) q +
                  pathCost (((j₂ :: rest).map bucket).flatten) := by
              change pathCost (bucket j ++ ((j₂ :: rest).map bucket).flatten) = _
              rw [htail_eq, pathCost_append_cons]
              have happ : pathCost (bucket j ++ [q]) =
                  pathCost (bucket j) + dist ((bucket j).getLast hj_ne) q := by
                obtain ⟨a, as, ha_eq⟩ := List.exists_cons_of_ne_nil hj_ne
                simp only [ha_eq]
                exact pathCost_cons_append_singleton a q as
              rw [happ, ← htail_eq]
            have hdist := hjump_dist j j₂ hj_lt ((bucket j).getLast hj_ne) (List.getLast_mem hj_ne)
              q (by rw [hq_eq]; exact List.mem_cons_self)
            have hih := ih j₂ (List.pairwise_cons.mp hpw).2
              (fun u hu ↦ hne_all u (List.mem_cons_of_mem j hu))
            have hlast_eq : (j :: j₂ :: rest).getLast (List.cons_ne_nil _ _) =
                (j₂ :: rest).getLast (List.cons_ne_nil _ _) := rfl
            have hsum_step : ((j :: j₂ :: rest).map (fun u ↦ pathCost (bucket u))).sum =
                pathCost (bucket j) + ((j₂ :: rest).map (fun u ↦ pathCost (bucket u))).sum := rfl
            rw [hstep, hlast_eq, hsum_step]
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
        have hwalk_cost : cycleCost walk ≤
            (S.card : ℝ) * (R.w / (m : ℝ)) + 2 * (m : ℝ) * R.h + 3 * R.w + R.h := by
          set ls := (List.finRange m).filter (fun j ↦ decide (bucket j ≠ []))
          have hwalk_eq : walk = (ls.map bucket).flatten := hflat_eq (List.finRange m)
          have hpw_ls : ls.Pairwise (· < ·) := (List.pairwise_lt_finRange m).filter _
          have hne_ls : ∀ u ∈ ls, bucket u ≠ [] := fun u hu ↦
            of_decide_eq_true (List.mem_filter.mp hu).2
          have hlen_ls : ls.length ≤ m := by
            calc ls.length ≤ (List.finRange m).length := List.length_filter_le _ _
              _ = m := List.length_finRange
          have hsum_buckets : (ls.map (fun u ↦ pathCost (bucket u))).sum ≤
              (S.card : ℝ) * (R.w / (m : ℝ)) + (m : ℝ) * R.h := by
            have hnd_ls : ls.Nodup := (List.nodup_finRange m).filter _
            have hle_fin : (ls.map (fun u ↦ pathCost (bucket u))).sum ≤
                ∑ j : Fin m, pathCost (bucket j) := by
              rw [← List.sum_toFinset _ hnd_ls]
              exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ pathCost_nonneg _
            have hsum_bd : ∑ j : Fin m, pathCost (bucket j) ≤
                ∑ j : Fin m, (((bucket j).length : ℝ) * (R.w / (m : ℝ)) + R.h) :=
              Finset.sum_le_sum fun j _ ↦ hbucket_cost j
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul] at hsum_bd
            have hlenR : (∑ j : Fin m, ((bucket j).length : ℝ)) = (S.card : ℝ) := by
              exact_mod_cast hlen_sum
            rw [hlenR] at hsum_bd
            linarith
          have hrhs_nn : 0 ≤ (S.card : ℝ) * (R.w / (m : ℝ)) + 2 * (m : ℝ) * R.h + 3 * R.w + R.h :=
            add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg R.hw (le_of_lt hm_pos)))
              (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hm_pos)) R.hh))
              (mul_nonneg (by norm_num) R.hw)) R.hh
          cases hls : ls with
          | nil =>
            rw [hwalk_eq, hls]; simpa using hrhs_nn
          | cons j js =>
            rw [hls] at hpw_ls hne_ls hlen_ls hsum_buckets
            have hpc_walk : pathCost walk ≤
                (S.card : ℝ) * (R.w / (m : ℝ)) + 2 * (m : ℝ) * R.h + 2 * R.w := by
              rw [hwalk_eq, hls]
              have h1 := hne_flat_bound j js hpw_ls hne_ls
              have hjs_le : (js.length : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (by simp at hlen_ls; omega : js.length ≤ m)
              have hlast_le : (((j :: js).getLast (List.cons_ne_nil _ _)).val : ℝ) ≤ (m : ℝ) :=
                le_of_lt (Nat.cast_lt.mpr ((j :: js).getLast _).isLt)
              have hdiff_le : ((((j :: js).getLast (List.cons_ne_nil _ _)).val : ℝ) - (j.val : ℝ) +
                  (js.length : ℝ)) * (R.w / (m : ℝ)) ≤ 2 * R.w := by
                have h2m : ((((j :: js).getLast (List.cons_ne_nil _ _)).val : ℝ) - (j.val : ℝ) +
                    (js.length : ℝ)) ≤ 2 * (m : ℝ) := by
                  have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
                  linarith
                calc _ ≤ (2 * (m : ℝ)) * (R.w / (m : ℝ)) :=
                      mul_le_mul_of_nonneg_right h2m (div_nonneg R.hw (le_of_lt hm_pos))
                  _ = 2 * R.w := by field_simp [hm_pos.ne']
              have hjs_h : (js.length : ℝ) * R.h ≤ (m : ℝ) * R.h :=
                mul_le_mul_of_nonneg_right hjs_le R.hh
              linarith
            have hwalk_mem : ∀ p ∈ walk, p ∈ R.toSet := fun p hp ↦ by
              rw [hwalk_eq] at hp
              obtain ⟨b, hb, hpb⟩ := List.mem_flatten.mp hp
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hb
              exact (hbucket_mem u p hpb).1
            cases hwk : walk with
            | nil => simpa using hrhs_nn
            | cons a as =>
              cases as with
              | nil => simpa using hrhs_nn
              | cons b bs =>
                rw [cycleCost_cons_cons, pathCost_cons_append_singleton]
                have ha_m : a ∈ R.toSet := hwalk_mem a (by rw [hwk]; exact List.mem_cons_self)
                have hl_m : (a :: b :: bs).getLast (List.cons_ne_nil _ _) ∈ R.toSet :=
                  hwalk_mem _ (by rw [hwk]; exact List.getLast_mem _)
                have hcl := R.dist_le_add_of_mem hl_m ha_m
                rw [hwk] at hpc_walk
                linarith
        have hsqrt_le : (S.card : ℝ) * (R.w / (m : ℝ)) + 2 * (m : ℝ) * R.h ≤
            3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) + 2 * R.h := by
          set t := Real.sqrt ((S.card : ℝ) * R.w / (2 * R.h))
          have hSc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
          have harg_pos : 0 < (S.card : ℝ) * R.w / (2 * R.h) :=
            div_pos (mul_pos hSc_pos hw_pos) (mul_pos (by norm_num) hh_pos)
          have ht_pos : 0 < t := Real.sqrt_pos.mpr harg_pos
          have htm_le : t ≤ (m : ℝ) := by
            have h1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
            have h2 : (⌈t⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 ⌈t⌉₊
            linarith
          have hmt_le : (m : ℝ) ≤ t + 1 := by
            have hceil_lt : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt ht_pos)
            by_cases h1 : 1 ≤ ⌈t⌉₊
            · have hm_eq : m = ⌈t⌉₊ := max_eq_right h1
              rw [hm_eq]; linarith
            · have h0 : ⌈t⌉₊ = 0 := by omega
              have hm_eq : m = 1 := max_eq_left (by rw [h0]; exact Nat.zero_le 1)
              rw [hm_eq]; norm_num; linarith
          have hterm1 : (S.card : ℝ) * (R.w / (m : ℝ)) ≤
              Real.sqrt (2 * R.w * R.h * (S.card : ℝ)) := by
            calc (S.card : ℝ) * (R.w / (m : ℝ))
                ≤ (S.card : ℝ) * (R.w / t) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left R.hw ht_pos htm_le)
                    (Nat.cast_nonneg _)
              _ = Real.sqrt (2 * R.w * R.h * (S.card : ℝ)) := by
                  have hsq_eq : ((S.card : ℝ) * (R.w / t)) ^ 2 =
                      2 * R.w * R.h * (S.card : ℝ) := by
                    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt harg_pos)]
                    have hne_sw : (S.card : ℝ) * R.w ≠ 0 := (mul_pos hSc_pos hw_pos).ne'
                    have hne_2h : 2 * R.h ≠ 0 := (mul_pos (by norm_num) hh_pos).ne'
                    calc (S.card : ℝ) ^ 2 * (R.w ^ 2 / ((S.card : ℝ) * R.w / (2 * R.h)))
                        = ((S.card : ℝ) * R.w * ((S.card : ℝ) * R.w * (2 * R.h))) /
                            ((S.card : ℝ) * R.w) := by
                          rw [div_div_eq_mul_div, ← mul_div_assoc]; ring
                      _ = (S.card : ℝ) * R.w * (2 * R.h) := mul_div_cancel_left₀ _ hne_sw
                      _ = 2 * R.w * R.h * (S.card : ℝ) := by ring
                  have hnn1 : 0 ≤ (S.card : ℝ) * (R.w / t) :=
                    mul_nonneg (Nat.cast_nonneg _) (div_nonneg R.hw (le_of_lt ht_pos))
                  rw [← Real.sqrt_sq hnn1, hsq_eq]
          have hterm2 : 2 * (m : ℝ) * R.h ≤
              Real.sqrt (2 * R.w * R.h * (S.card : ℝ)) + 2 * R.h := by
            have h2t : 2 * t * R.h = Real.sqrt (2 * R.w * R.h * (S.card : ℝ)) := by
              have hsq_eq : (2 * t * R.h) ^ 2 = 2 * R.w * R.h * (S.card : ℝ) := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt harg_pos)]
                have hne_2h : 2 * R.h ≠ 0 := (mul_pos (by norm_num) hh_pos).ne'
                calc 2 ^ 2 * ((S.card : ℝ) * R.w / (2 * R.h)) * R.h ^ 2
                    = (2 * R.h) * ((S.card : ℝ) * R.w * (2 * R.h)) / (2 * R.h) := by
                      rw [mul_div_assoc', mul_div_assoc]; ring
                  _ = (S.card : ℝ) * R.w * (2 * R.h) := mul_div_cancel_left₀ _ hne_2h
                  _ = 2 * R.w * R.h * (S.card : ℝ) := by ring
              have hnn2 : 0 ≤ 2 * t * R.h :=
                mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ht_pos)) R.hh
              rw [← Real.sqrt_sq hnn2, hsq_eq]
            nlinarith
          have h2sqrt2 : 2 * Real.sqrt (2 * R.w * R.h * (S.card : ℝ)) ≤
              3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) := by
            rw [show 2 * R.w * R.h * (S.card : ℝ) = 2 * (R.w * R.h * (S.card : ℝ)) by ring,
              Real.sqrt_mul (by norm_num)]
            have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
              have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg 2]
            calc 2 * (Real.sqrt 2 * Real.sqrt (R.w * R.h * (S.card : ℝ)))
                = (2 * Real.sqrt 2) * Real.sqrt (R.w * R.h * (S.card : ℝ)) := by ring
              _ ≤ 3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
          linarith
        calc tspCost S ≤ cycleCost walk := tspCost_le_cycleCost_of_subset hcov
          _ ≤ (S.card : ℝ) * (R.w / (m : ℝ)) + 2 * (m : ℝ) * R.h + 3 * R.w + R.h := hwalk_cost
          _ ≤ 3 * Real.sqrt (R.w * R.h * (S.card : ℝ)) + 3 * R.w + 3 * R.h := by linarith

/-- The unit square `[0, 1]²` as a `Rect`. -/
def unitSquareRect : Rect where
  x0 := 0
  w := 1
  y0 := 0
  h := 1
  hw := zero_le_one
  hh := zero_le_one

theorem unitSquareRect_toSet : unitSquareRect.toSet = unitSquare := by
  ext p
  simp [unitSquareRect, Rect.mem_toSet_iff, mem_unitSquare_iff]

/-- Corollary of `tspCost_rect_le` on the unit square `[0, 1]²`. -/
theorem tspCost_unitSquare_le {S : Finset Plane} (hS : ∀ p ∈ S, p ∈ unitSquare) :
    tspCost S ≤ 3 * Real.sqrt (S.card : ℝ) + 6 := by
  have h1 := tspCost_rect_le (R := unitSquareRect) (S := S) (fun p hp ↦ by
    rw [unitSquareRect_toSet]; exact hS p hp)
  simp only [unitSquareRect, one_mul, mul_one] at h1
  linarith

/-- The `(i, j)` cell of the `m × m` uniform grid on `[0, 1]²`. -/
noncomputable def gridRect (m : ℕ) (i j : Fin m) : Rect where
  x0 := (i.val : ℝ) / (m : ℝ)
  w := 1 / (m : ℝ)
  y0 := (j.val : ℝ) / (m : ℝ)
  h := 1 / (m : ℝ)
  hw := by positivity
  hh := by positivity

/-- Coordinate cell index in `Fin m` for `x ∈ [0, 1]` on an `m × m` grid (`1 ≤ m`). -/
noncomputable def gridCellIdx (m : ℕ) (hm : 1 ≤ m) (x : ℝ) : Fin m :=
  ⟨min (m - 1) ⌊x * (m : ℝ)⌋₊, by have := Nat.min_le_left (m - 1) ⌊x * (m : ℝ)⌋₊; omega⟩

/-- Left `x`-coordinate of the `(i, j)` cell of the `m × m` grid. -/
theorem gridRect_x0 (m : ℕ) (i j : Fin m) : (gridRect m i j).x0 = (i.val : ℝ) / (m : ℝ) := by
  rw [gridRect]

/-- Width of the `(i, j)` cell of the `m × m` grid. -/
theorem gridRect_w (m : ℕ) (i j : Fin m) : (gridRect m i j).w = 1 / (m : ℝ) := by
  rw [gridRect]

/-- Bottom `y`-coordinate of the `(i, j)` cell of the `m × m` grid. -/
theorem gridRect_y0 (m : ℕ) (i j : Fin m) : (gridRect m i j).y0 = (j.val : ℝ) / (m : ℝ) := by
  rw [gridRect]

/-- Height of the `(i, j)` cell of the `m × m` grid. -/
theorem gridRect_h (m : ℕ) (i j : Fin m) : (gridRect m i j).h = 1 / (m : ℝ) := by
  rw [gridRect]

/-- Numeric value of `gridCellIdx`. -/
theorem gridCellIdx_val (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    (gridCellIdx m hm x).val = min (m - 1) ⌊x * (m : ℝ)⌋₊ := by
  rw [gridCellIdx]

theorem mem_gridRect_of_mem_unitSquare {m : ℕ} (hm : 1 ≤ m) {p : Plane} (hp : p ∈ unitSquare) :
    p ∈ (gridRect m (gridCellIdx m hm (p 0)) (gridCellIdx m hm (p 1))).toSet := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcoord : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((gridCellIdx m hm x).val : ℝ) / (m : ℝ) ≤ x ∧
      x ≤ ((gridCellIdx m hm x).val : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
    intro x hx
    have hlo : ((gridCellIdx m hm x).val : ℝ) ≤ x * (m : ℝ) := by
      have h1 : (gridCellIdx m hm x).val ≤ ⌊x * (m : ℝ)⌋₊ := Nat.min_le_right _ _
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (mul_nonneg hx.1 (le_of_lt hm_pos)))
    have hhi : x * (m : ℝ) ≤ ((gridCellIdx m hm x).val : ℝ) + 1 := by
      by_cases hfl : ⌊x * (m : ℝ)⌋₊ ≤ m - 1
      · have heq : (gridCellIdx m hm x).val = ⌊x * (m : ℝ)⌋₊ := Nat.min_eq_right hfl
        rw [heq]; exact le_of_lt (Nat.lt_floor_add_one _)
      · push Not at hfl
        have heq : (gridCellIdx m hm x).val = m - 1 := Nat.min_eq_left (by omega)
        rw [heq, Nat.cast_sub hm, Nat.cast_one]
        nlinarith [hx.2]
    constructor
    · exact (div_le_iff₀ hm_pos).mpr hlo
    · rw [← add_div, le_div_iff₀ hm_pos]; exact hhi
  rw [mem_unitSquare_iff] at hp
  rw [Rect.mem_toSet_iff]
  exact ⟨hcoord (p 0) hp.1, hcoord (p 1) hp.2⟩

/-- `m × m` grid subadditivity on `[0, 1]²`: partitioning `F ⊆ [0, 1]²` by `gridCellIdx` yields
`tspCost F ≤ (∑ i, ∑ j, tspCost F_{i, j}) + 6 * m + 2`. -/
theorem tspCost_grid_subadd {m : ℕ} (hm : 1 ≤ m) {F : Finset Plane}
    (hF : ∀ p ∈ F, p ∈ unitSquare) :
    tspCost F ≤
      (∑ i : Fin m, ∑ j : Fin m,
        tspCost (F.filter (fun p ↦ gridCellIdx m hm (p 0) = i ∧ gridCellIdx m hm (p 1) = j))) +
      6 * (m : ℝ) + 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let cell (i j : Fin m) : Finset Plane :=
    F.filter (fun p ↦ gridCellIdx m hm (p 0) = i ∧ gridCellIdx m hm (p 1) = j)
  let center (i j : Fin m) : Plane :=
    WithLp.toLp 2 ![((i.val : ℝ) + 1 / 2) / (m : ℝ), ((j.val : ℝ) + 1 / 2) / (m : ℝ)]
  have hcenter_dist : ∀ (i j : Fin m) (p : Plane), p ∈ cell i j →
      dist (center i j) p ≤ 1 / (m : ℝ) := by
    intro i j p hp
    have hpU : p ∈ unitSquare := hF p (Finset.mem_filter.mp hp).1
    have hidx := (Finset.mem_filter.mp hp).2
    have hmem := mem_gridRect_of_mem_unitSquare hm hpU
    rw [hidx.1, hidx.2, Rect.mem_toSet_iff] at hmem
    simp only [gridRect, Set.mem_Icc] at hmem
    have hx : |center i j 0 - p 0| ≤ 1 / (2 * (m : ℝ)) := by
      have hc0 : center i j 0 = ((i.val : ℝ) + 1 / 2) / (m : ℝ) := rfl
      rw [hc0, abs_le]
      have hhalf : ((i.val : ℝ) + 1 / 2) / (m : ℝ) - (i.val : ℝ) / (m : ℝ) = 1 / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      have hhalf2 : ((i.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) - ((i.val : ℝ) + 1 / 2) / (m : ℝ) =
          1 / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      constructor <;> linarith [hmem.1.1, hmem.1.2]
    have hy : |center i j 1 - p 1| ≤ 1 / (2 * (m : ℝ)) := by
      have hc1 : center i j 1 = ((j.val : ℝ) + 1 / 2) / (m : ℝ) := rfl
      rw [hc1, abs_le]
      have hhalf : ((j.val : ℝ) + 1 / 2) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      have hhalf2 : ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) - ((j.val : ℝ) + 1 / 2) / (m : ℝ) =
          1 / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      constructor <;> linarith [hmem.2.1, hmem.2.2]
    have h1 := dist_plane_le_l1 (center i j) p
    have hsum : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    linarith
  have hcell_loop : ∀ (i j : Fin m), ∃ w : List Plane,
      (∀ p ∈ cell i j, p ∈ w) ∧
      pathCost (center i j :: w ++ [center i j]) ≤ tspCost (cell i j) + 2 / (m : ℝ) := by
    intro i j
    rcases (cell i j).eq_empty_or_nonempty with hemp | hne
    · refine ⟨[], by simp [hemp], ?_⟩
      simp only [List.cons_append, List.nil_append, pathCost_cons_cons, dist_self,
        pathCost_singleton, add_zero, hemp, tspCost_empty, zero_add]
      positivity
    · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (cell i j)
      have ht_ne : t ≠ [] := by
        intro h0; obtain ⟨p, hp⟩ := hne
        have := ((isTSPTour_iff.mp ht).2 p).2 hp
        rw [h0] at this; exact List.not_mem_nil this
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ht_ne
      have ha_mem : a ∈ cell i j := ((isTSPTour_iff.mp ht).2 a).1 List.mem_cons_self
      refine ⟨a :: as ++ [a], fun p hp ↦ ?_, ?_⟩
      · exact List.mem_append_left _ (((isTSPTour_iff.mp ht).2 p).2 hp)
      · have hpc : pathCost (center i j :: (a :: as ++ [a]) ++ [center i j]) =
            dist (center i j) a + pathCost (a :: as ++ [a]) + dist a (center i j) := by
          have heq : center i j :: (a :: as ++ [a]) ++ [center i j] =
              center i j :: ((a :: as ++ [a]) ++ [center i j]) := rfl
          rw [heq, show ((a :: as ++ [a]) ++ [center i j]) = a :: ((as ++ [a]) ++ [center i j]) by
            simp [List.append_assoc], pathCost_cons_cons]
          have happ := pathCost_cons_append_singleton a (center i j) (as ++ [a])
          have hlast : (a :: (as ++ [a])).getLast (List.cons_ne_nil _ _) = a := by
            simp
          rw [hlast] at happ
          simp only [List.cons_append] at happ ⊢
          linarith
        have hcyc_eq : pathCost (a :: as ++ [a]) = cycleCost (a :: as) := by
          cases as with
          | nil => simp [dist_self]
          | cons b bs => simp [cycleCost_cons_cons]
        rw [hpc, hcyc_eq, hct, dist_comm a (center i j)]
        have h2m : 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) := by ring
        linarith [hcenter_dist i j a ha_mem]
  choose cellWalk hcellWalk_cov hcellWalk_cost using hcell_loop
  let allCells : List (Fin m × Fin m) :=
    ((List.finRange m).map (fun i ↦ (List.finRange m).map (fun j ↦ (i, j)))).flatten
  let spliceOne (ij : Fin m × Fin m) : List Plane := center ij.1 ij.2 :: cellWalk ij.1 ij.2
  let walk : List Plane := (allCells.map spliceOne).flatten
  have hcov : ∀ p ∈ F, p ∈ walk := by
    intro p hp
    let i := gridCellIdx m hm (p 0)
    let j := gridCellIdx m hm (p 1)
    have hp_cell : p ∈ cell i j := Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩
    have hij_in : (i, j) ∈ allCells :=
      List.mem_flatten.mpr ⟨(List.finRange m).map (fun j' ↦ (i, j')),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    exact List.mem_flatten.mpr ⟨spliceOne (i, j), List.mem_map.mpr ⟨(i, j), hij_in, rfl⟩,
      List.mem_cons_of_mem _ (hcellWalk_cov i j p hp_cell)⟩
  have hpath_splice : ∀ (l : List (Fin m × Fin m)) (e : Plane),
      pathCost ((l.map spliceOne).flatten ++ [e]) ≤
        pathCost ((l.map (fun ij ↦ center ij.1 ij.2)) ++ [e]) +
        (l.map (fun ij ↦ tspCost (cell ij.1 ij.2) + 2 / (m : ℝ))).sum := by
    intro l
    induction l with
    | nil => intro e; simp
    | cons ij rest ih =>
      intro e
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
      have hnext : ∃ b bs, (rest.map spliceOne).flatten ++ [e] = b :: bs ∧
          b = ((rest.map (fun u ↦ center u.1 u.2)) ++ [e]).head (by simp) := by
        cases rest with
        | nil => exact ⟨e, [], by simp, rfl⟩
        | cons ij₂ rest₂ =>
          exact ⟨center ij₂.1 ij₂.2, cellWalk ij₂.1 ij₂.2 ++ ((rest₂.map spliceOne).flatten ++ [e]),
            by simp [spliceOne], rfl⟩
      obtain ⟨b, bs, hbb, hb_eq⟩ := hnext
      have hstep : pathCost (spliceOne ij ++ ((rest.map spliceOne).flatten ++ [e])) ≤
          pathCost (spliceOne ij ++ [center ij.1 ij.2]) + dist (center ij.1 ij.2) b +
            pathCost ((rest.map spliceOne).flatten ++ [e]) := by
        have hsub : List.Sublist (spliceOne ij ++ b :: bs)
            (spliceOne ij ++ center ij.1 ij.2 :: b :: bs) :=
          (List.Sublist.refl _).append (List.Sublist.cons _ (List.Sublist.refl _))
        rw [hbb]
        calc pathCost (spliceOne ij ++ b :: bs)
            ≤ pathCost (spliceOne ij ++ center ij.1 ij.2 :: b :: bs) := pathCost_le_of_sublist hsub
          _ = pathCost (spliceOne ij ++ [center ij.1 ij.2]) +
                pathCost (center ij.1 ij.2 :: b :: bs) := pathCost_append_cons _ _ _
          _ = pathCost (spliceOne ij ++ [center ij.1 ij.2]) + dist (center ij.1 ij.2) b +
                pathCost (b :: bs) := by rw [pathCost_cons_cons]; ring
      have hpc_head : pathCost ((center ij.1 ij.2 :: rest.map (fun u ↦ center u.1 u.2)) ++ [e]) =
          dist (center ij.1 ij.2) b + pathCost ((rest.map (fun u ↦ center u.1 u.2)) ++ [e]) := by
        cases rest with
        | nil => simp only [List.map_nil, List.nil_append,
          List.head_cons] at hb_eq; subst hb_eq; simp
        | cons ij₂ rest₂ =>
          simp only [List.map_cons, List.cons_append, List.head_cons] at hb_eq; subst hb_eq; simp
      have hih := ih e
      have hloop := hcellWalk_cost ij.1 ij.2
      linarith
  let c0 : Plane := center ⟨0, hm⟩ ⟨0, hm⟩
  have hall_head : ∃ rest, allCells = (⟨0, hm⟩, ⟨0, hm⟩) :: rest := by
    have hfr : ∃ tl, List.finRange m = ⟨0, hm⟩ :: tl := by
      cases h : List.finRange m with
      | nil => have := congrArg List.length h; simp at this; omega
      | cons a tl =>
        have ha : a = ⟨0, hm⟩ := by
          have hget : (List.finRange m)[0]'(by simp; omega) = a := by simp [h]
          simpa using hget.symm
        exact ⟨tl, by rw [ha]⟩
    obtain ⟨tl, htl⟩ := hfr
    exact ⟨(tl.map (fun j ↦ (⟨0, hm⟩, j))) ++
        (tl.map (fun i ↦ (List.finRange m).map (fun j ↦ (i, j)))).flatten,
      by simp [allCells, htl]⟩
  obtain ⟨allRest, hallRest⟩ := hall_head
  have hwalk_head : ∃ ws, walk = c0 :: ws :=
    ⟨cellWalk ⟨0, hm⟩ ⟨0, hm⟩ ++ (allRest.map spliceOne).flatten,
      by simp [walk, hallRest, spliceOne, c0]⟩
  obtain ⟨ws, hws⟩ := hwalk_head
  have hcyc_le : cycleCost walk ≤ pathCost (walk ++ [c0]) := by
    rw [hws]
    cases ws with
    | nil => simp
    | cons y ys => simp [cycleCost_cons_cons]
  have hcenter_tour : pathCost (allCells.map (fun ij ↦ center ij.1 ij.2) ++ [c0]) ≤
      3 * (m : ℝ) + 2 := by
    have hcol : ∀ i : Fin m,
        pathCost ((List.finRange m).map (fun j ↦ center i j)) ≤ 1 := by
      intro i
      have haux : ∀ k : ℕ, 1 ≤ k → k ≤ m →
          pathCost (((List.finRange m).take k).map (fun j ↦ center i j)) ≤
            ((k : ℝ) - 1) / (m : ℝ) := by
        intro k
        induction k with
        | zero => intro h0 _; omega
        | succ k ih =>
          intro _ hk
          cases k with
          | zero =>
            have h1 : (List.finRange m).take 1 = [⟨0, hm⟩] := by
              apply List.ext_getElem <;> simp [hk]
            rw [h1]; simp
          | succ k' =>
            have htake : (List.finRange m).take (k' + 2) =
                (List.finRange m).take (k' + 1) ++ [⟨k' + 1, by omega⟩] := by
              apply List.ext_getElem
              · simp; omega
              · intro idx h1 h2
                by_cases hlt : idx < k' + 1
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · have heq : idx = k' + 1 := by simp at h1; omega
                  subst heq; simp [List.getElem_append_right]
            rw [htake, List.map_append, List.map_singleton]
            have hne_pre : ((List.finRange m).take (k' + 1)).map (fun j ↦ center i j) ≠ [] := by
              simp; omega
            obtain ⟨a, as, ha_eq⟩ := List.exists_cons_of_ne_nil hne_pre
            rw [ha_eq, pathCost_cons_append_singleton]
            have hlast : (a :: as).getLast (List.cons_ne_nil _ _) = center i ⟨k', by omega⟩ := by
              have hq : (a :: as).getLast? = some (center i ⟨k', by omega⟩) := by
                rw [← ha_eq, List.getLast?_eq_getElem?]
                simp [Nat.min_eq_left (show k' + 1 ≤ m by omega)]
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hq
              exact Option.some.inj hq
            rw [hlast]
            have hdist_step : dist (center i ⟨k', by omega⟩) (center i ⟨k' + 1, by omega⟩) ≤
                1 / (m : ℝ) := by
              have h1 := dist_plane_le_l1 (center i ⟨k', by omega⟩) (center i ⟨k' + 1, by omega⟩)
              have hx : center i ⟨k', by omega⟩ 0 - center i ⟨k' + 1, by omega⟩ 0 = 0 := by
                change ((i.val : ℝ) + 1 / 2) / (m : ℝ) - ((i.val : ℝ) + 1 / 2) / (m : ℝ) = 0; ring
              have hy : |center i ⟨k', by omega⟩ 1 - center i ⟨k' + 1, by omega⟩ 1| =
                  1 / (m : ℝ) := by
                change |(((k' : ℝ) + 1 / 2) / (m : ℝ)) -
                  ((((k' + 1 : ℕ) : ℝ) + 1 / 2) / (m : ℝ))| = _
                push_cast
                have hdiff : ((k' : ℝ) + 1 / 2) / (m : ℝ) - (((k' : ℝ) + 1) + 1 / 2) / (m : ℝ) =
                    -(1 / (m : ℝ)) := by field_simp [hm_pos.ne']; ring
                rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
              simp only [hx, abs_zero, zero_add, hy] at h1
              exact h1
            have hih := ih (by omega) (by omega)
            rw [ha_eq] at hih
            push_cast at hih ⊢
            have halg : ((k' : ℝ) + 1 - 1) / (m : ℝ) + 1 / (m : ℝ) =
                ((k' : ℝ) + 1 + 1 - 1) / (m : ℝ) := by
              field_simp [hm_pos.ne']; ring
            linarith
      have hfull := haux m hm le_rfl
      rw [List.take_of_length_le (by simp)] at hfull
      have hle1 : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]; linarith
      linarith
    have hcenter_in_unit : ∀ i j : Fin m, center i j ∈ unitSquare := fun i j ↦ by
      rw [mem_unitSquare_iff]
      have h1 : ∀ a : Fin m, ((a.val : ℝ) + 1 / 2) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
        have ha : (a.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast a.isLt
        exact ⟨by positivity, (div_le_one hm_pos).mpr (by linarith)⟩
      exact ⟨h1 i, h1 j⟩
    have hcols_bound : ∀ l : List (Fin m),
        pathCost (((l.map (fun i ↦ (List.finRange m).map (fun j ↦ center i j))).flatten) ++ [c0]) ≤
          3 * (l.length : ℝ) + 2 := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have hne_col : ((List.finRange m).map (fun j ↦ center i j)) ≠ [] := by simp; omega
        have hne_tail :
            ((rest.map (fun i' ↦ (List.finRange m).map (fun j ↦ center i' j))).flatten ++ [c0]) ≠
              [] := by
          simp
        obtain ⟨b, bs, hbb⟩ := List.exists_cons_of_ne_nil hne_tail
        have hb_unit : b ∈ unitSquare := by
          have hb_mem : b ∈ (rest.map (fun i' ↦
              (List.finRange m).map (fun j ↦ center i' j))).flatten ++ [c0] := by
            rw [hbb]; exact List.mem_cons_self
          rcases List.mem_append.mp hb_mem with hfl | hsing
          · obtain ⟨col, hcol_in, hbc⟩ := List.mem_flatten.mp hfl
            obtain ⟨i', _, rfl⟩ := List.mem_map.mp hcol_in
            obtain ⟨j', _, rfl⟩ := List.mem_map.mp hbc
            exact hcenter_in_unit i' j'
          · rw [List.mem_singleton.mp hsing]; exact hcenter_in_unit ⟨0, hm⟩ ⟨0, hm⟩
        obtain ⟨a, as, ha_eq⟩ := List.exists_cons_of_ne_nil hne_col
        have hlast_unit : (a :: as).getLast (List.cons_ne_nil _ _) ∈ unitSquare := by
          have hmem : (a :: as).getLast (List.cons_ne_nil _ _) ∈
              (List.finRange m).map (fun j ↦ center i j) := by rw [ha_eq]; exact List.getLast_mem _
          obtain ⟨j', _, hj'⟩ := List.mem_map.mp hmem
          rw [← hj']; exact hcenter_in_unit i j'
        rw [hbb, ha_eq, pathCost_append_cons, pathCost_cons_append_singleton]
        rw [← hbb]
        have hjump : dist ((a :: as).getLast (List.cons_ne_nil _ _)) b ≤ 2 := by
          have := unitSquareRect.dist_le_add_of_mem
            (by rw [unitSquareRect_toSet]; exact hlast_unit)
            (by rw [unitSquareRect_toSet]; exact hb_unit)
          simp only [unitSquareRect] at this
          linarith
        have hci := hcol i
        rw [ha_eq] at hci
        linarith
    have hmap_eq : allCells.map (fun ij ↦ center ij.1 ij.2) =
        ((List.finRange m).map (fun i ↦ (List.finRange m).map (fun j ↦ center i j))).flatten := by
      simp [allCells, List.map_flatten, List.map_map, Function.comp_def]
    rw [hmap_eq]
    have h1 := hcols_bound (List.finRange m)
    simpa [List.length_finRange] using h1
  have hsum_cells : (allCells.map (fun ij ↦ tspCost (cell ij.1 ij.2) + 2 / (m : ℝ))).sum =
      (∑ i : Fin m, ∑ j : Fin m, tspCost (cell i j)) + 2 * (m : ℝ) := by
    have h1 : (allCells.map (fun ij ↦ tspCost (cell ij.1 ij.2) + 2 / (m : ℝ))).sum =
        ∑ i : Fin m, ∑ j : Fin m, (tspCost (cell i j) + 2 / (m : ℝ)) := by
      simp only [allCells, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
      rw [← Fin.sum_univ_def]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Fin.sum_univ_def]
    rw [h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have halg : (m : ℝ) * ((m : ℝ) * (2 / (m : ℝ))) = 2 * (m : ℝ) := by
      field_simp [hm_pos.ne']
    linarith
  have hsplice := hpath_splice allCells c0
  have hcost_walk : cycleCost walk ≤ (∑ i : Fin m, ∑ j : Fin m, tspCost (cell i j)) +
      5 * (m : ℝ) + 2 := by
    dsimp only [walk] at hcyc_le ⊢
    linarith
  calc tspCost F ≤ cycleCost walk := tspCost_le_cycleCost_of_subset hcov
    _ ≤ (∑ i : Fin m, ∑ j : Fin m, tspCost (cell i j)) + 5 * (m : ℝ) + 2 := hcost_walk
    _ ≤ (∑ i : Fin m, ∑ j : Fin m, tspCost (cell i j)) + 6 * (m : ℝ) + 2 := by linarith

end FewStripAndGridSubadditivity

end Papers.arxiv_2109_06958
