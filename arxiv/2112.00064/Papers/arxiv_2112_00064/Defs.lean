module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Acute Tours in the Plane" (`arXiv:2112.00064`)

This module defines the geometric objects used throughout the formalization of Ahmad Biniaz,
*Acute Tours in the Plane* (`arXiv:2112.00064`):

## Main definitions

* `Papers.arxiv_2112_00064.SpanningTour`, `SpanningTour.IsAcute`: directed Hamiltonian cycles
  on a finite planar point set `S ⊆ ℝ²` (`EuclideanSpace ℝ (Fin 2)`) and the acute-tour condition
  that every rotation angle `∠ pᵢ pᵢ₊₁ pᵢ₊₂` is at most `π / 2`.
* `Papers.arxiv_2112_00064.IsAcutePath`: polygonal paths whose consecutive angles are all at
  most `π / 2`, with reversal and concatenation lemmas.
* `Papers.arxiv_2112_00064.closedQuadrant`, `stdQuadrant`, `IsEquitableOrthogonalPartition`,
  `IsStdEquitablePartition`: closed quadrants determined by two orthogonal lines and equitable
  four-part partitions (`main.tex:146-149`).
* `Papers.arxiv_2112_00064.IsConvexQuadruple`, `IsConcaveQuadruple`, `IsCenterOfQuadruple`,
  `IsConcaveAcuteWithCenter`, `IsConcaveObtuseWithCenter`, `IsConcaveAcuteQuadruple`,
  `IsConcaveObtuseQuadruple`, `IsUpward`, `IsDownward`, `IsLeftward`, `IsRightward`:
  quadruple classifications and directional hook types (`main.tex:135, 201`).
* `Papers.arxiv_2112_00064.rot90`, `reflectX`, `reflectY`, `frameAffineIsometryEquiv`:
  planar rigid motions preserving acute angles and permuting quadrants and hook orientations,
  together with inner-product angle criteria such as `angle_le_pi_div_two_iff_inner_nonneg` and
  `pi_div_two_le_angle_iff_inner_nonpos`.

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021).
-/

public section

namespace Papers.arxiv_2112_00064

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Cyclic indexing and spanning tours -/

/-- Cyclic successor on `Fin n`, sending `i` to `(i + 1) mod n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Value of `cycNext i`. -/
@[simp]
theorem cycNext_val {n : ℕ} (i : Fin n) : (cycNext i).val = (i.val + 1) % n := by rfl

/-- On `Fin n` with `n ≥ 2`, `cycNext i ≠ i`. -/
theorem cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycNext i ≠ i := by
  intro h
  have hv : (i.val + 1) % n = i.val := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv; omega

private lemma mod_succ_succ (a n : ℕ) : ((a + 1) % n + 1) % n = (a + 2) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- On `Fin n` with `n ≥ 3`, `cycNext (cycNext i) ≠ i`. -/
theorem cycNext_cycNext_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycNext (cycNext i) ≠ i := by
  intro h
  have hv : ((i.val + 1) % n + 1) % n = i.val := congrArg Fin.val h
  have h2 : (i.val + 2) % n = i.val := by rwa [mod_succ_succ] at hv
  by_cases hi : i.val + 2 < n
  · rw [Nat.mod_eq_of_lt hi] at h2; omega
  · have hsub : (i.val + 2) % n = i.val + 2 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h2; omega

/-- A directed spanning tour (Hamiltonian cycle) on a finite planar point set `S`, represented
as a bijection `vertices : Fin S.card ≃ S` giving the cyclic traversal order. -/
@[ext]
structure SpanningTour (S : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- Cyclic enumeration of the vertices of `S`. -/
  vertices : Fin S.card ≃ S

/-- A spanning tour on `S` is *acute* (`main.tex:77-78`) if `|S| ≥ 3` and every rotation angle
`∠ pᵢ pᵢ₊₁ pᵢ₊₂` between consecutive straight-line edges (indices modulo `|S|`) is at most
`π / 2`. -/
def SpanningTour.IsAcute {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : SpanningTour S) : Prop :=
  3 ≤ S.card ∧
    ∀ i : Fin S.card,
      ∠ (T.vertices i : EuclideanSpace ℝ (Fin 2))
        (T.vertices (cycNext i) : EuclideanSpace ℝ (Fin 2))
        (T.vertices (cycNext (cycNext i)) : EuclideanSpace ℝ (Fin 2)) ≤ Real.pi / 2

/-- Characterization of `SpanningTour.IsAcute`. -/
theorem SpanningTour.isAcute_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : SpanningTour S) :
    T.IsAcute ↔
      3 ≤ S.card ∧
        ∀ i : Fin S.card,
          ∠ (T.vertices i : EuclideanSpace ℝ (Fin 2))
            (T.vertices (cycNext i) : EuclideanSpace ℝ (Fin 2))
            (T.vertices (cycNext (cycNext i)) : EuclideanSpace ℝ (Fin 2)) ≤ Real.pi / 2 :=
  Iff.rfl

/-- Push a spanning tour forward along an affine isometry equivalence of the plane. -/
noncomputable def SpanningTour.map {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : SpanningTour S) : SpanningTour (S.image f) where
  vertices :=
    let eCard : Fin (S.image f).card ≃ Fin S.card :=
      finCongr (Finset.card_image_of_injective S f.injective)
    let eSet : S ≃ S.image f :=
      { toFun := fun x ↦ ⟨f x.1, Finset.mem_image_of_mem f x.2⟩
        invFun := fun y ↦
          ⟨f.symm y.1, by
            rcases Finset.mem_image.mp y.2 with ⟨x, hx, hfx⟩
            rwa [← hfx, AffineIsometryEquiv.symm_apply_apply]⟩
        left_inv := fun x ↦ Subtype.ext (AffineIsometryEquiv.symm_apply_apply f x.1)
        right_inv := fun y ↦ Subtype.ext (AffineIsometryEquiv.apply_symm_apply f y.1) }
    eCard.trans (T.vertices.trans eSet)

/-- Evaluation of `(T.map f).vertices`. -/
theorem SpanningTour.map_vertices_val {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : SpanningTour S) (i : Fin (S.image f).card) :
    ((T.map f).vertices i : EuclideanSpace ℝ (Fin 2)) =
      f (T.vertices (finCongr (Finset.card_image_of_injective S f.injective) i)) := by rfl

/-- Affine isometries preserve acuteness of spanning tours. -/
theorem SpanningTour.isAcute_map {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {T : SpanningTour S} (hT : T.IsAcute) : (T.map f).IsAcute := by
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S f.injective
  have h3 : 3 ≤ S.card := hT.1
  refine ⟨by omega, fun i ↦ ?_⟩
  rw [SpanningTour.map_vertices_val, SpanningTour.map_vertices_val,
    SpanningTour.map_vertices_val]
  have hang :
      ∠ (f (T.vertices (finCongr hcard i)))
        (f (T.vertices (finCongr hcard (cycNext i))))
        (f (T.vertices (finCongr hcard (cycNext (cycNext i))))) =
      ∠ (T.vertices (finCongr hcard i) : EuclideanSpace ℝ (Fin 2))
        (T.vertices (finCongr hcard (cycNext i)) : EuclideanSpace ℝ (Fin 2))
        (T.vertices (finCongr hcard (cycNext (cycNext i))) : EuclideanSpace ℝ (Fin 2)) :=
    f.toAffineIsometry.angle_map _ _ _
  rw [hang]
  set j : Fin S.card := finCongr hcard i
  have hj1 : finCongr hcard (cycNext i) = cycNext j := by
    ext; simp [j, cycNext, hcard]
  have hj2 : finCongr hcard (cycNext (cycNext i)) = cycNext (cycNext j) := by
    ext; simp [j, cycNext, hcard]
  rw [hj1, hj2]
  exact hT.2 j

private theorem isAcute_cast {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))} (h : S₁ = S₂)
    {T : SpanningTour S₁} (hT : T.IsAcute) : (h ▸ T : SpanningTour S₂).IsAcute := by
  subst h
  exact hT

/-- Pull back existence of an acute spanning tour along an affine isometry equivalence. -/
theorem exists_acuteSpanningTour_of_image {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : ∃ T : SpanningTour (S.image f), T.IsAcute) :
    ∃ T : SpanningTour S, T.IsAcute := by
  rcases h with ⟨T, hT⟩
  have hEq : (S.image f).image f.symm = S := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩
  exact ⟨hEq ▸ T.map f.symm, isAcute_cast hEq (T.isAcute_map f.symm hT)⟩

/-- Construct a `SpanningTour S` from a duplicate-free list whose finset equals `S`. -/
noncomputable def SpanningTour.ofCycleList {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (L : List (EuclideanSpace ℝ (Fin 2))) (hnd : L.Nodup) (hS : L.toFinset = S) :
    SpanningTour S where
  vertices :=
    let hlen : L.length = S.card := by
      rw [← hS, List.toFinset_card_of_nodup hnd]
    let e : Fin S.card ≃ Fin L.length := finCongr hlen.symm
    let toS : Fin L.length → S := fun i ↦
      ⟨L[i], by
        have hmem : L[i] ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
        rwa [hS] at hmem⟩
    have hbij : Function.Bijective toS := by
      constructor
      · intro i j hij
        have hval : L[i] = L[j] := congrArg Subtype.val hij
        exact (List.Nodup.getElem_inj_iff hnd).mp hval |> Fin.ext
      · intro y
        have hy : y.1 ∈ L := by
          have : y.1 ∈ L.toFinset := hS ▸ y.2
          exact List.mem_toFinset.mp this
        obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hy
        exact ⟨⟨k, hk⟩, Subtype.ext hLk⟩
    e.trans (Equiv.ofBijective toS hbij)

/-- Value of `(SpanningTour.ofCycleList L hnd hS).vertices i`. -/
theorem SpanningTour.ofCycleList_vertices_val {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (L : List (EuclideanSpace ℝ (Fin 2))) (hnd : L.Nodup) (hS : L.toFinset = S)
    (i : Fin S.card) :
    ((SpanningTour.ofCycleList L hnd hS).vertices i : EuclideanSpace ℝ (Fin 2)) =
      L[i.val]'(by
        have hlen : L.length = S.card := by rw [← hS, List.toFinset_card_of_nodup hnd]
        omega) := by rfl

/-- A duplicate-free list covering `S` of length `≥ 3` whose cyclic triples all have angle
`≤ π / 2` yields an acute spanning tour of `S`. -/
theorem SpanningTour.isAcute_ofCycleList {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (L : List (EuclideanSpace ℝ (Fin 2))) (hnd : L.Nodup) (hS : L.toFinset = S)
    (h3 : 3 ≤ L.length)
    (hang : ∀ i : Fin L.length,
      ∠ (L[i.val]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)))
        (L[(i.val + 2) % L.length]'(Nat.mod_lt _ (by omega))) ≤ Real.pi / 2) :
    (SpanningTour.ofCycleList L hnd hS).IsAcute := by
  have hlen : L.length = S.card := by rw [← hS, List.toFinset_card_of_nodup hnd]
  refine ⟨by omega, fun i ↦ ?_⟩
  rw [SpanningTour.ofCycleList_vertices_val, SpanningTour.ofCycleList_vertices_val,
    SpanningTour.ofCycleList_vertices_val]
  have h1 : (cycNext i).val = (i.val + 1) % L.length := by simp [cycNext, hlen]
  have h2 : (cycNext (cycNext i)).val = (i.val + 2) % L.length := by
    simp only [cycNext, hlen]
    exact mod_succ_succ i.val S.card
  have heq1 : L[(cycNext i).val]'(by omega) =
      L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
  have heq2 : L[(cycNext (cycNext i)).val]'(by omega) =
      L[(i.val + 2) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
  rw [heq1, heq2]
  exact hang ⟨i.val, by omega⟩

/-! ### Angle and inner-product helpers in `ℝ²` -/

/-- Explicit coordinate formula for the inner product in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_plane_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- If `⟪a - b, c - b⟫ ≥ 0`, then `∠ a b c ≤ π / 2` (holds unconditionally, even if `a = b` or
`c = b`). -/
theorem angle_le_pi_div_two_of_inner_nonneg {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ inner ℝ (a - b) (c - b)) : ∠ a b c ≤ Real.pi / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle]
  have hdenom : 0 ≤ ‖a - b‖ * ‖c - b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hquot : 0 ≤ inner ℝ (a - b) (c - b) / (‖a - b‖ * ‖c - b‖) := div_nonneg h hdenom
  exact Real.arccos_le_pi_div_two.mpr hquot

/-- Coordinate criterion for an acute (non-obtuse) angle `∠ a b c ≤ π / 2`. -/
theorem angle_le_pi_div_two_of_coords_nonneg {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)) :
    ∠ a b c ≤ Real.pi / 2 := by
  apply angle_le_pi_div_two_of_inner_nonneg
  rw [inner_plane_eq]
  simpa using h

/-- For distinct rays (`a ≠ b`, `c ≠ b`), `∠ a b c ≤ π / 2` iff `⟪a - b, c - b⟫ ≥ 0`. -/
theorem angle_le_pi_div_two_iff_inner_nonneg {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hcb : c ≠ b) :
    ∠ a b c ≤ Real.pi / 2 ↔ 0 ≤ inner ℝ (a - b) (c - b) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    Real.arccos_le_pi_div_two]
  have hpos : 0 < ‖a - b‖ * ‖c - b‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) (norm_pos_iff.mpr (sub_ne_zero.mpr hcb))
  exact div_nonneg_iff.trans (by
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact h1
      · linarith
    · intro h; exact Or.inl ⟨h, hpos.le⟩)

/-- Unconditional characterization of strictly obtuse angles: `π / 2 < ∠ a b c` iff
`⟪a - b, c - b⟫ < 0`. -/
theorem pi_div_two_lt_angle_iff_inner_neg {a b c : EuclideanSpace ℝ (Fin 2)} :
    Real.pi / 2 < ∠ a b c ↔ inner ℝ (a - b) (c - b) < 0 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    Real.pi_div_two_lt_arccos]
  by_cases h0 : ‖a - b‖ * ‖c - b‖ = 0
  · rw [h0, div_zero]
    have hinner : inner ℝ (a - b) (c - b) = 0 := by
      rcases mul_eq_zero.mp h0 with ha | hc
      · rw [norm_eq_zero.mp ha, inner_zero_left]
      · rw [norm_eq_zero.mp hc, inner_zero_right]
    rw [hinner]
  · have hpos : 0 < ‖a - b‖ * ‖c - b‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0)
    exact div_neg_iff.trans (by
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · linarith
        · exact h1
      · intro h; exact Or.inr ⟨h, hpos⟩)

/-- Unconditional characterization of strictly acute angles: `∠ a b c < π / 2` iff
`0 < ⟪a - b, c - b⟫`. -/
theorem angle_lt_pi_div_two_iff_inner_pos {a b c : EuclideanSpace ℝ (Fin 2)} :
    ∠ a b c < Real.pi / 2 ↔ 0 < inner ℝ (a - b) (c - b) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    Real.arccos_lt_pi_div_two]
  by_cases h0 : ‖a - b‖ * ‖c - b‖ = 0
  · rw [h0, div_zero]
    have hinner : inner ℝ (a - b) (c - b) = 0 := by
      rcases mul_eq_zero.mp h0 with ha | hc
      · rw [norm_eq_zero.mp ha, inner_zero_left]
      · rw [norm_eq_zero.mp hc, inner_zero_right]
    rw [hinner]
  · have hpos : 0 < ‖a - b‖ * ‖c - b‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0)
    exact div_pos_iff.trans (by
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h1
        · linarith
      · intro h; exact Or.inl ⟨h, hpos⟩)

/-- Unconditional characterization of `π / 2 ≤ ∠ a b c`: holds iff `⟪a - b, c - b⟫ ≤ 0`. -/
theorem pi_div_two_le_angle_iff_inner_nonpos {a b c : EuclideanSpace ℝ (Fin 2)} :
    Real.pi / 2 ≤ ∠ a b c ↔ inner ℝ (a - b) (c - b) ≤ 0 := by
  rw [← not_lt, ← not_lt, angle_lt_pi_div_two_iff_inner_pos]

/-! ### Acute polygonal paths -/

/-- A polygonal path (list of vertices) is *acute* (`main.tex:138`) if all angles determined by
adjacent edges are at most `π / 2`. -/
def IsAcutePath : List (EuclideanSpace ℝ (Fin 2)) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => ∠ a b c ≤ Real.pi / 2 ∧ IsAcutePath (b :: c :: rest)

@[simp]
theorem isAcutePath_nil : IsAcutePath [] := trivial

@[simp]
theorem isAcutePath_singleton (a : EuclideanSpace ℝ (Fin 2)) : IsAcutePath [a] := trivial

@[simp]
theorem isAcutePath_pair (a b : EuclideanSpace ℝ (Fin 2)) : IsAcutePath [a, b] := trivial

/-- Recursive unfolding of `IsAcutePath` on lists of length `≥ 3`. -/
theorem isAcutePath_cons_cons_cons (a b c : EuclideanSpace ℝ (Fin 2))
    (rest : List (EuclideanSpace ℝ (Fin 2))) :
    IsAcutePath (a :: b :: c :: rest) ↔ ∠ a b c ≤ Real.pi / 2 ∧ IsAcutePath (b :: c :: rest) :=
  Iff.rfl

/-- Characterization of `IsAcutePath` on a 4-vertex path. -/
theorem isAcutePath_four_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    IsAcutePath [a, b, c, d] ↔ ∠ a b c ≤ Real.pi / 2 ∧ ∠ b c d ≤ Real.pi / 2 := by
  simp [IsAcutePath]

/-- Index-wise characterization of `IsAcutePath`. -/
theorem isAcutePath_iff_forall_getElem (l : List (EuclideanSpace ℝ (Fin 2))) :
    IsAcutePath l ↔
      ∀ (i : ℕ) (hi : i + 2 < l.length),
        ∠ (l[i]'(by omega)) (l[i + 1]'(by omega)) (l[i + 2]'hi) ≤ Real.pi / 2 := by
  induction l with
  | nil => simp [IsAcutePath]
  | cons a t ih =>
    cases t with
    | nil => simp [IsAcutePath]
    | cons b t' =>
      cases t' with
      | nil => simp [IsAcutePath]
      | cons c rest =>
        rw [isAcutePath_cons_cons_cons, ih]
        constructor
        · rintro ⟨h0, hrest⟩ i hi
          cases i with
          | zero => exact h0
          | succ k => exact hrest k (by simpa using hi)
        · intro hall
          refine ⟨hall 0 (by simp), fun k hk ↦ hall (k + 1) (by simpa using hk)⟩

/-- Reversing an acute path preserves acuteness (`main.tex:201`). -/
theorem isAcutePath_reverse_iff (l : List (EuclideanSpace ℝ (Fin 2))) :
    IsAcutePath l.reverse ↔ IsAcutePath l := by
  rw [isAcutePath_iff_forall_getElem, isAcutePath_iff_forall_getElem]
  constructor
  · intro h i hi
    have hj : l.length - 3 - i + 2 < l.reverse.length := by simp; omega
    have hrev := h (l.length - 3 - i) hj
    rw [EuclideanGeometry.angle_comm] at hrev
    have h0 : l.reverse[l.length - 3 - i]'(by simp; omega) = l[i + 2]'hi := by
      rw [List.getElem_reverse]; congr 1; omega
    have h1 : l.reverse[l.length - 3 - i + 1]'(by simp; omega) = l[i + 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have h2 : l.reverse[l.length - 3 - i + 2]'hj = l[i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    rwa [h0, h1, h2] at hrev
  · intro h i hi
    have hj : l.length - 3 - i + 2 < l.length := by simp at hi; omega
    have hfwd := h (l.length - 3 - i) hj
    rw [EuclideanGeometry.angle_comm] at hfwd
    have h0 : l.reverse[i]'(by omega) = l[l.length - 3 - i + 2]'hj := by
      rw [List.getElem_reverse]; congr 1; simp at hi; omega
    have h1 : l.reverse[i + 1]'(by omega) = l[l.length - 3 - i + 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; simp at hi; omega
    have h2 : l.reverse[i + 2]'hi = l[l.length - 3 - i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; simp at hi; omega
    rwa [h0, h1, h2]

/-- Affine isometries preserve `IsAcutePath`. -/
theorem isAcutePath_map (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    IsAcutePath (l.map f) ↔ IsAcutePath l := by
  rw [isAcutePath_iff_forall_getElem, isAcutePath_iff_forall_getElem]
  simp only [List.length_map, List.getElem_map]
  constructor <;> intro h i hi
  · have hang : ∠ (f l[i]) (f l[i + 1]) (f l[i + 2]) = ∠ l[i] l[i + 1] l[i + 2] :=
      f.toAffineIsometry.angle_map _ _ _
    rw [← hang]
    exact h i hi
  · have hang : ∠ (f l[i]) (f l[i + 1]) (f l[i + 2]) = ∠ l[i] l[i + 1] l[i + 2] :=
      f.toAffineIsometry.angle_map _ _ _
    rw [hang]
    exact h i hi

/-! ### Relative position, closed quadrants, and equitable orthogonal partitions -/

/-- `p` is *to the left of* `q` (`main.tex:141`) if its `x`-coordinate is at most that of `q`. -/
def IsLeftOf (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 ≤ q 0

/-- Characterization of `IsLeftOf`. -/
theorem isLeftOf_iff {p q : EuclideanSpace ℝ (Fin 2)} : IsLeftOf p q ↔ p 0 ≤ q 0 := Iff.rfl

/-- `p` is *below* `q` (`main.tex:142`) if its `y`-coordinate is at most that of `q`. -/
def IsBelow (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 1 ≤ q 1

/-- Characterization of `IsBelow`. -/
theorem isBelow_iff {p q : EuclideanSpace ℝ (Fin 2)} : IsBelow p q ↔ p 1 ≤ q 1 := Iff.rfl

/-- The four closed quadrants determined by two orthogonal lines through `o` with orthonormal
directions `u, v`, indexed by `0, 1, 2, 3` corresponding to quadrants `1, 2, 3, 4` in
counterclockwise order. -/
def closedQuadrant (o u v : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {p | 0 ≤ inner ℝ (p - o) u ∧ 0 ≤ inner ℝ (p - o) v}
  | 1 => {p | inner ℝ (p - o) u ≤ 0 ∧ 0 ≤ inner ℝ (p - o) v}
  | 2 => {p | inner ℝ (p - o) u ≤ 0 ∧ inner ℝ (p - o) v ≤ 0}
  | 3 => {p | 0 ≤ inner ℝ (p - o) u ∧ inner ℝ (p - o) v ≤ 0}

/-- Membership characterization for `closedQuadrant o u v 0`. -/
theorem mem_closedQuadrant_zero {o u v p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedQuadrant o u v 0 ↔ 0 ≤ inner ℝ (p - o) u ∧ 0 ≤ inner ℝ (p - o) v := Iff.rfl

/-- Membership characterization for `closedQuadrant o u v 1`. -/
theorem mem_closedQuadrant_one {o u v p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedQuadrant o u v 1 ↔ inner ℝ (p - o) u ≤ 0 ∧ 0 ≤ inner ℝ (p - o) v := Iff.rfl

/-- Membership characterization for `closedQuadrant o u v 2`. -/
theorem mem_closedQuadrant_two {o u v p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedQuadrant o u v 2 ↔ inner ℝ (p - o) u ≤ 0 ∧ inner ℝ (p - o) v ≤ 0 := Iff.rfl

/-- Membership characterization for `closedQuadrant o u v 3`. -/
theorem mem_closedQuadrant_three {o u v p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedQuadrant o u v 3 ↔ 0 ≤ inner ℝ (p - o) u ∧ inner ℝ (p - o) v ≤ 0 := Iff.rfl

/-- The four standard closed coordinate quadrants (`0` = Q1, `1` = Q2, `2` = Q3, `3` = Q4). -/
def stdQuadrant : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {p | 0 ≤ p 0 ∧ 0 ≤ p 1}
  | 1 => {p | p 0 ≤ 0 ∧ 0 ≤ p 1}
  | 2 => {p | p 0 ≤ 0 ∧ p 1 ≤ 0}
  | 3 => {p | 0 ≤ p 0 ∧ p 1 ≤ 0}

/-- Membership characterization for `stdQuadrant 0` (first quadrant). -/
theorem mem_stdQuadrant_zero {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ stdQuadrant 0 ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 := Iff.rfl

/-- Membership characterization for `stdQuadrant 1` (second quadrant). -/
theorem mem_stdQuadrant_one {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ stdQuadrant 1 ↔ p 0 ≤ 0 ∧ 0 ≤ p 1 := Iff.rfl

/-- Membership characterization for `stdQuadrant 2` (third quadrant). -/
theorem mem_stdQuadrant_two {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ stdQuadrant 2 ↔ p 0 ≤ 0 ∧ p 1 ≤ 0 := Iff.rfl

/-- Membership characterization for `stdQuadrant 3` (fourth quadrant). -/
theorem mem_stdQuadrant_three {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ stdQuadrant 3 ↔ 0 ≤ p 0 ∧ p 1 ≤ 0 := Iff.rfl

/-- An equitable partition of a finite planar point set `S` by two orthogonal lines through `o`
with orthonormal directions `u, v` (`main.tex:146-149`): pairwise disjoint parts `S₁, S₂, S₃, S₄`
covering `S`, with `|S₁| = |S₃| = ⌊|S|/4⌋`, `|S₂| = |S₄| = ⌈|S|/4⌉`, and `Sᵢ` lying in the `i`-th
closed quadrant determined by `(o, u, v)`. -/
def IsEquitableOrthogonalPartition (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (o u v : EuclideanSpace ℝ (Fin 2))
    (S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
    Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
    Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧
    S₁ ∪ S₂ ∪ S₃ ∪ S₄ = S ∧
    S₁.card = S.card / 4 ∧ S₃.card = S.card / 4 ∧
    S₂.card = (S.card + 3) / 4 ∧ S₄.card = (S.card + 3) / 4 ∧
    (S₁ : Set _) ⊆ closedQuadrant o u v 0 ∧
    (S₂ : Set _) ⊆ closedQuadrant o u v 1 ∧
    (S₃ : Set _) ⊆ closedQuadrant o u v 2 ∧
    (S₄ : Set _) ⊆ closedQuadrant o u v 3

/-- Characterization of `IsEquitableOrthogonalPartition`. -/
theorem isEquitableOrthogonalPartition_iff (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (o u v : EuclideanSpace ℝ (Fin 2))
    (S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsEquitableOrthogonalPartition S o u v S₁ S₂ S₃ S₄ ↔
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
        Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
        Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧
        S₁ ∪ S₂ ∪ S₃ ∪ S₄ = S ∧
        S₁.card = S.card / 4 ∧ S₃.card = S.card / 4 ∧
        S₂.card = (S.card + 3) / 4 ∧ S₄.card = (S.card + 3) / 4 ∧
        (S₁ : Set _) ⊆ closedQuadrant o u v 0 ∧
        (S₂ : Set _) ⊆ closedQuadrant o u v 1 ∧
        (S₃ : Set _) ⊆ closedQuadrant o u v 2 ∧
        (S₄ : Set _) ⊆ closedQuadrant o u v 3 := Iff.rfl

/-- A standard axis-aligned equitable partition of `S` into the four standard closed quadrants. -/
def IsStdEquitablePartition (S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
    Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧
    S₁ ∪ S₂ ∪ S₃ ∪ S₄ = S ∧
    S₁.card = S.card / 4 ∧ S₃.card = S.card / 4 ∧
    S₂.card = (S.card + 3) / 4 ∧ S₄.card = (S.card + 3) / 4 ∧
    (S₁ : Set _) ⊆ stdQuadrant 0 ∧
    (S₂ : Set _) ⊆ stdQuadrant 1 ∧
    (S₃ : Set _) ⊆ stdQuadrant 2 ∧
    (S₄ : Set _) ⊆ stdQuadrant 3

/-- Characterization of `IsStdEquitablePartition`. -/
theorem isStdEquitablePartition_iff (S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsStdEquitablePartition S S₁ S₂ S₃ S₄ ↔
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
        Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧
        S₁ ∪ S₂ ∪ S₃ ∪ S₄ = S ∧
        S₁.card = S.card / 4 ∧ S₃.card = S.card / 4 ∧
        S₂.card = (S.card + 3) / 4 ∧ S₄.card = (S.card + 3) / 4 ∧
        (S₁ : Set _) ⊆ stdQuadrant 0 ∧
        (S₂ : Set _) ⊆ stdQuadrant 1 ∧
        (S₃ : Set _) ⊆ stdQuadrant 2 ∧
        (S₄ : Set _) ⊆ stdQuadrant 3 := Iff.rfl

private lemma orthonormal_fin2_coords {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    u 0 ^ 2 + v 0 ^ 2 = 1 ∧ u 1 ^ 2 + v 1 ^ 2 = 1 ∧ u 0 * u 1 + v 0 * v 1 = 0 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [inner_plane_eq] at h1; linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h1 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [inner_plane_eq] at h1; linarith
  have huv' : u 0 * v 0 + u 1 * v 1 = 0 := by rwa [inner_plane_eq] at huv
  have hdet : (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by nlinarith
  have ha : (u 0 * v 1 - u 1 * v 0) * u 0 = v 1 := by
    have h : (u 0 * v 1 - u 1 * v 0) * u 0 =
        v 1 * (u 0 ^ 2 + u 1 ^ 2) - u 1 * (u 0 * v 0 + u 1 * v 1) := by ring
    rw [hu2, huv'] at h; linarith
  have hb : (u 0 * v 1 - u 1 * v 0) * v 0 = -u 1 := by
    have h : (u 0 * v 1 - u 1 * v 0) * v 0 =
        -u 1 * (v 0 ^ 2 + v 1 ^ 2) + v 1 * (u 0 * v 0 + u 1 * v 1) := by ring
    rw [hv2, huv'] at h; linarith
  rcases sq_eq_one_iff.mp hdet with hd | hd
  · rw [hd, one_mul] at ha hb
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]; linarith
    · rw [← ha]; linarith
    · rw [hb, ← ha]; ring
  · rw [hd] at ha hb
    have ha' : v 1 = -u 0 := by linarith
    have hb' : v 0 = u 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hb']; linarith
    · rw [ha']; linarith
    · rw [ha', hb']; ring

/-- Construct the affine isometry equivalence sending an orthonormal frame `(o, u, v)` to the
standard coordinate axes `(0, e₀, e₁)`. -/
noncomputable def frameAffineIsometryEquiv (o u v : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let hcoords := orthonormal_fin2_coords hu hv huv
  let linEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![inner ℝ p u, inner ℝ p v]
      invFun := fun q ↦ q 0 • u + q 1 • v
      map_add' := fun p q ↦ by
        ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun r p ↦ by
        ext i; fin_cases i <;> simp [inner_smul_left]
      left_inv := fun p ↦ by
        ext i
        fin_cases i
        · change inner ℝ p u * u 0 + inner ℝ p v * v 0 = p 0
          rw [inner_plane_eq, inner_plane_eq]
          calc (p 0 * u 0 + p 1 * u 1) * u 0 + (p 0 * v 0 + p 1 * v 1) * v 0
              = p 0 * (u 0 ^ 2 + v 0 ^ 2) + p 1 * (u 0 * u 1 + v 0 * v 1) := by ring
            _ = p 0 := by rw [hcoords.1, hcoords.2.2]; ring
        · change inner ℝ p u * u 1 + inner ℝ p v * v 1 = p 1
          rw [inner_plane_eq, inner_plane_eq]
          calc (p 0 * u 0 + p 1 * u 1) * u 1 + (p 0 * v 0 + p 1 * v 1) * v 1
              = p 0 * (u 0 * u 1 + v 0 * v 1) + p 1 * (u 1 ^ 2 + v 1 ^ 2) := by ring
            _ = p 1 := by rw [hcoords.2.1, hcoords.2.2]; ring
      right_inv := fun q ↦ by
        have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
        ext i
        fin_cases i <;>
          simp [inner_add_left, inner_smul_left, huv, hvu, hu, hv]
      norm_map' := fun p ↦ by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        congr 1
        change inner ℝ p u ^ 2 + inner ℝ p v ^ 2 = p 0 ^ 2 + p 1 ^ 2
        rw [inner_plane_eq, inner_plane_eq]
        calc (p 0 * u 0 + p 1 * u 1) ^ 2 + (p 0 * v 0 + p 1 * v 1) ^ 2
            = p 0 ^ 2 * (u 0 ^ 2 + v 0 ^ 2) + 2 * p 0 * p 1 * (u 0 * u 1 + v 0 * v 1) +
                p 1 ^ 2 * (u 1 ^ 2 + v 1 ^ 2) := by ring
          _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hcoords.1, hcoords.2.1, hcoords.2.2]; ring }
  (AffineIsometryEquiv.vaddConst ℝ (-o)).trans linEquiv.toAffineIsometryEquiv

/-- Coordinate evaluation of `frameAffineIsometryEquiv` in the `0`-th coordinate. -/
theorem frameAffineIsometryEquiv_apply_zero (o u v : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    frameAffineIsometryEquiv o u v hu hv huv p 0 = inner ℝ (p - o) u := by
  simp only [frameAffineIsometryEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    vadd_eq_add]
  change inner ℝ (p + -o) u = inner ℝ (p - o) u
  rw [sub_eq_add_neg]

/-- Coordinate evaluation of `frameAffineIsometryEquiv` in the `1`-st coordinate. -/
theorem frameAffineIsometryEquiv_apply_one (o u v : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    frameAffineIsometryEquiv o u v hu hv huv p 1 = inner ℝ (p - o) v := by
  simp only [frameAffineIsometryEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    vadd_eq_add]
  change inner ℝ (p + -o) v = inner ℝ (p - o) v
  rw [sub_eq_add_neg]

/-- `frameAffineIsometryEquiv` maps `closedQuadrant o u v i` into `stdQuadrant i`. -/
theorem frameAffineIsometryEquiv_mem_stdQuadrant (o u v : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0)
    (i : Fin 4) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ closedQuadrant o u v i) :
    frameAffineIsometryEquiv o u v hu hv huv p ∈ stdQuadrant i := by
  fin_cases i <;>
    simpa [closedQuadrant, stdQuadrant,
      frameAffineIsometryEquiv_apply_zero, frameAffineIsometryEquiv_apply_one] using hp

/-! ### Quadruples and directional types -/

/-- A 4-point set `P` is a *convex quadruple* (`main.tex:135`) if `|P| = 4` and its points are
in convex position (`ConvexIndependent`). -/
def IsConvexQuadruple (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  P.card = 4 ∧
    ConvexIndependent ℝ
      (fun x : (P : Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `IsConvexQuadruple`. -/
theorem isConvexQuadruple_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsConvexQuadruple P ↔
      P.card = 4 ∧
        ConvexIndependent ℝ
          (fun x : (P : Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2))) :=
  Iff.rfl

/-- A 4-point set `P` is a *concave quadruple* (`main.tex:135`) if `|P| = 4` and it is not in
convex position. -/
def IsConcaveQuadruple (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  P.card = 4 ∧
    ¬ ConvexIndependent ℝ
      (fun x : (P : Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `IsConcaveQuadruple`. -/
theorem isConcaveQuadruple_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsConcaveQuadruple P ↔
      P.card = 4 ∧
        ¬ ConvexIndependent ℝ
          (fun x : (P : Set (EuclideanSpace ℝ (Fin 2))) ↦ (x : EuclideanSpace ℝ (Fin 2))) :=
  Iff.rfl

/-- `s` is a *center* of the concave quadruple `{p, q, r, s}` (`main.tex:135`) if the four points
are distinct and `s` lies in the convex hull of `{p, q, r}`. -/
def IsCenterOfQuadruple (s p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 ∧
    s ∈ convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `IsCenterOfQuadruple`. -/
theorem isCenterOfQuadruple_iff {s p q r : EuclideanSpace ℝ (Fin 2)} :
    IsCenterOfQuadruple s p q r ↔
      ({p, q, r, s} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 ∧
        s ∈ convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- `{p, q, r, s}` is *concave-acute* with center `s` (`main.tex:135`) if `s` is a center and at
least one of the three angles `∠ p s q`, `∠ q s r`, `∠ r s p` is at most `π / 2`. -/
def IsConcaveAcuteWithCenter (s p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCenterOfQuadruple s p q r ∧
    (∠ p s q ≤ Real.pi / 2 ∨ ∠ q s r ≤ Real.pi / 2 ∨ ∠ r s p ≤ Real.pi / 2)

/-- Characterization of `IsConcaveAcuteWithCenter`. -/
theorem isConcaveAcuteWithCenter_iff {s p q r : EuclideanSpace ℝ (Fin 2)} :
    IsConcaveAcuteWithCenter s p q r ↔
      IsCenterOfQuadruple s p q r ∧
        (∠ p s q ≤ Real.pi / 2 ∨ ∠ q s r ≤ Real.pi / 2 ∨ ∠ r s p ≤ Real.pi / 2) := Iff.rfl

/-- `{p, q, r, s}` is *strictly concave-acute* with center `s` if `s` is a center and at least one
of the three angles at `s` is strictly less than `π / 2`. -/
def IsStrictlyConcaveAcuteWithCenter (s p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCenterOfQuadruple s p q r ∧
    (∠ p s q < Real.pi / 2 ∨ ∠ q s r < Real.pi / 2 ∨ ∠ r s p < Real.pi / 2)

/-- Characterization of `IsStrictlyConcaveAcuteWithCenter`. -/
theorem isStrictlyConcaveAcuteWithCenter_iff {s p q r : EuclideanSpace ℝ (Fin 2)} :
    IsStrictlyConcaveAcuteWithCenter s p q r ↔
      IsCenterOfQuadruple s p q r ∧
        (∠ p s q < Real.pi / 2 ∨ ∠ q s r < Real.pi / 2 ∨ ∠ r s p < Real.pi / 2) := Iff.rfl

/-- `{p, q, r, s}` is *concave-obtuse* with center `s` (`main.tex:135`) if `s` is a center and all
three angles `∠ p s q`, `∠ q s r`, `∠ r s p` are strictly greater than `π / 2`. -/
def IsConcaveObtuseWithCenter (s p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCenterOfQuadruple s p q r ∧
    Real.pi / 2 < ∠ p s q ∧ Real.pi / 2 < ∠ q s r ∧ Real.pi / 2 < ∠ r s p

/-- Characterization of `IsConcaveObtuseWithCenter`. -/
theorem isConcaveObtuseWithCenter_iff {s p q r : EuclideanSpace ℝ (Fin 2)} :
    IsConcaveObtuseWithCenter s p q r ↔
      IsCenterOfQuadruple s p q r ∧
        Real.pi / 2 < ∠ p s q ∧ Real.pi / 2 < ∠ q s r ∧ Real.pi / 2 < ∠ r s p := Iff.rfl

/-- `{p, q, r, s}` is *weakly concave-obtuse* with center `s` if `s` is a center and all three
angles at `s` are at least `π / 2` (this covers both `IsConcaveObtuseWithCenter` and the origin
right-angle boundary configuration). -/
def IsWeaklyConcaveObtuseWithCenter (s p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsCenterOfQuadruple s p q r ∧
    Real.pi / 2 ≤ ∠ p s q ∧ Real.pi / 2 ≤ ∠ q s r ∧ Real.pi / 2 ≤ ∠ r s p

/-- Characterization of `IsWeaklyConcaveObtuseWithCenter`. -/
theorem isWeaklyConcaveObtuseWithCenter_iff {s p q r : EuclideanSpace ℝ (Fin 2)} :
    IsWeaklyConcaveObtuseWithCenter s p q r ↔
      IsCenterOfQuadruple s p q r ∧
        Real.pi / 2 ≤ ∠ p s q ∧ Real.pi / 2 ≤ ∠ q s r ∧ Real.pi / 2 ≤ ∠ r s p := Iff.rfl

/-- A 4-point set `P` is a *concave-acute quadruple* (`main.tex:135`). -/
def IsConcaveAcuteQuadruple (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ s p q r, P = {p, q, r, s} ∧ IsConcaveAcuteWithCenter s p q r

/-- Characterization of `IsConcaveAcuteQuadruple`. -/
theorem isConcaveAcuteQuadruple_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsConcaveAcuteQuadruple P ↔
      ∃ s p q r, P = {p, q, r, s} ∧ IsConcaveAcuteWithCenter s p q r := Iff.rfl

/-- A 4-point set `P` is a *strictly concave-acute quadruple*. -/
def IsStrictlyConcaveAcuteQuadruple (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ s p q r, P = {p, q, r, s} ∧ IsStrictlyConcaveAcuteWithCenter s p q r

/-- Characterization of `IsStrictlyConcaveAcuteQuadruple`. -/
theorem isStrictlyConcaveAcuteQuadruple_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsStrictlyConcaveAcuteQuadruple P ↔
      ∃ s p q r, P = {p, q, r, s} ∧ IsStrictlyConcaveAcuteWithCenter s p q r := Iff.rfl

/-- A 4-point set `P` is a *concave-obtuse quadruple* (`main.tex:135`). -/
def IsConcaveObtuseQuadruple (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ s p q r, P = {p, q, r, s} ∧ IsConcaveObtuseWithCenter s p q r

/-- Characterization of `IsConcaveObtuseQuadruple`. -/
theorem isConcaveObtuseQuadruple_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsConcaveObtuseQuadruple P ↔
      ∃ s p q r, P = {p, q, r, s} ∧ IsConcaveObtuseWithCenter s p q r := Iff.rfl

/-- Every concave-obtuse quadruple with center `s` is weakly concave-obtuse with center `s`. -/
theorem IsConcaveObtuseWithCenter.weakly {s p q r : EuclideanSpace ℝ (Fin 2)}
    (h : IsConcaveObtuseWithCenter s p q r) : IsWeaklyConcaveObtuseWithCenter s p q r :=
  ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- A quadruple `(p₁, p₂, p₃, p₄)` with `pᵢ ∈ Sᵢ` is *upward* (`main.tex:201`) if the path
`p₂ p₄ p₃ p₁` is acute. -/
def IsUpward (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsAcutePath [p₂, p₄, p₃, p₁]

/-- A quadruple `(p₁, p₂, p₃, p₄)` with `pᵢ ∈ Sᵢ` is *downward* (`main.tex:201`) if the path
`p₃ p₁ p₂ p₄` is acute. -/
def IsDownward (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsAcutePath [p₃, p₁, p₂, p₄]

/-- A quadruple `(p₁, p₂, p₃, p₄)` with `pᵢ ∈ Sᵢ` is *leftward* (`main.tex:201`) if the path
`p₂ p₄ p₁ p₃` is acute. -/
def IsLeftward (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsAcutePath [p₂, p₄, p₁, p₃]

/-- A quadruple `(p₁, p₂, p₃, p₄)` with `pᵢ ∈ Sᵢ` is *rightward* (`main.tex:201`) if the path
`p₁ p₃ p₂ p₄` is acute. -/
def IsRightward (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsAcutePath [p₁, p₃, p₂, p₄]

/-- A quadruple is *vertical* (`main.tex:243`) if it is upward or downward. -/
def IsVertical (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsUpward p₁ p₂ p₃ p₄ ∨ IsDownward p₁ p₂ p₃ p₄

/-- Characterization of `IsVertical`. -/
theorem isVertical_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsVertical p₁ p₂ p₃ p₄ ↔ IsUpward p₁ p₂ p₃ p₄ ∨ IsDownward p₁ p₂ p₃ p₄ := Iff.rfl

/-- A quadruple is *horizontal* (`main.tex:243`) if it is leftward or rightward. -/
def IsHorizontal (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsLeftward p₁ p₂ p₃ p₄ ∨ IsRightward p₁ p₂ p₃ p₄

/-- Characterization of `IsHorizontal`. -/
theorem isHorizontal_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsHorizontal p₁ p₂ p₃ p₄ ↔ IsLeftward p₁ p₂ p₃ p₄ ∨ IsRightward p₁ p₂ p₃ p₄ := Iff.rfl

/-- Angle characterization of `IsUpward`. -/
theorem isUpward_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsUpward p₁ p₂ p₃ p₄ ↔ ∠ p₂ p₄ p₃ ≤ Real.pi / 2 ∧ ∠ p₄ p₃ p₁ ≤ Real.pi / 2 :=
  isAcutePath_four_iff p₂ p₄ p₃ p₁

/-- Reversed-path characterization of `IsUpward`: `p₁ p₃ p₄ p₂` is acute (`main.tex:201`). -/
theorem isUpward_iff_rev (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsUpward p₁ p₂ p₃ p₄ ↔ IsAcutePath [p₁, p₃, p₄, p₂] := by
  simpa [IsUpward] using (isAcutePath_reverse_iff [p₂, p₄, p₃, p₁]).symm

/-- Angle characterization of `IsDownward`. -/
theorem isDownward_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsDownward p₁ p₂ p₃ p₄ ↔ ∠ p₃ p₁ p₂ ≤ Real.pi / 2 ∧ ∠ p₁ p₂ p₄ ≤ Real.pi / 2 :=
  isAcutePath_four_iff p₃ p₁ p₂ p₄

/-- Reversed-path characterization of `IsDownward`: `p₄ p₂ p₁ p₃` is acute (`main.tex:201`). -/
theorem isDownward_iff_rev (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsDownward p₁ p₂ p₃ p₄ ↔ IsAcutePath [p₄, p₂, p₁, p₃] := by
  simpa [IsDownward] using (isAcutePath_reverse_iff [p₃, p₁, p₂, p₄]).symm

/-- Angle characterization of `IsLeftward`. -/
theorem isLeftward_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsLeftward p₁ p₂ p₃ p₄ ↔ ∠ p₂ p₄ p₁ ≤ Real.pi / 2 ∧ ∠ p₄ p₁ p₃ ≤ Real.pi / 2 :=
  isAcutePath_four_iff p₂ p₄ p₁ p₃

/-- Reversed-path characterization of `IsLeftward`: `p₃ p₁ p₄ p₂` is acute (`main.tex:201`). -/
theorem isLeftward_iff_rev (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsLeftward p₁ p₂ p₃ p₄ ↔ IsAcutePath [p₃, p₁, p₄, p₂] := by
  simpa [IsLeftward] using (isAcutePath_reverse_iff [p₂, p₄, p₁, p₃]).symm

/-- Angle characterization of `IsRightward`. -/
theorem isRightward_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsRightward p₁ p₂ p₃ p₄ ↔ ∠ p₁ p₃ p₂ ≤ Real.pi / 2 ∧ ∠ p₃ p₂ p₄ ≤ Real.pi / 2 :=
  isAcutePath_four_iff p₁ p₃ p₂ p₄

/-- Reversed-path characterization of `IsRightward`: `p₄ p₂ p₃ p₁` is acute (`main.tex:201`). -/
theorem isRightward_iff_rev (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsRightward p₁ p₂ p₃ p₄ ↔ IsAcutePath [p₄, p₂, p₃, p₁] := by
  simpa [IsRightward] using (isAcutePath_reverse_iff [p₁, p₃, p₂, p₄]).symm

/-! ### Planar symmetries (`rot90`, `reflectX`, `reflectY`, `reflectAntiDiag`) -/

/-- Counterclockwise `90°` rotation `(x, y) ↦ (-y, x)` as an affine isometry equivalence. -/
noncomputable def rot90 :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![-p 1, p 0]
      invFun := fun p ↦ WithLp.toLp 2 ![p 1, -p 0]
      map_add' := fun p q ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun r p ↦ by
        ext i; fin_cases i <;> simp [mul_neg]
      left_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      norm_map' := fun p ↦ by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        congr 1; simp [add_comm] }

/-- Coordinate `0` of `rot90 p`. -/
@[simp]
theorem rot90_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 0 = -p 1 := by rfl

/-- Coordinate `1` of `rot90 p`. -/
@[simp]
theorem rot90_apply_one (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 1 = p 0 := by rfl

/-- Reflection across the `x`-axis `(x, y) ↦ (x, -y)` as an affine isometry equivalence. -/
noncomputable def reflectX :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p 0, -p 1]
      invFun := fun p ↦ WithLp.toLp 2 ![p 0, -p 1]
      map_add' := fun p q ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun r p ↦ by
        ext i; fin_cases i <;> simp [mul_neg]
      left_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      norm_map' := fun p ↦ by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        congr 1; simp }

/-- Coordinate `0` of `reflectX p`. -/
@[simp]
theorem reflectX_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 0 = p 0 := by rfl

/-- Coordinate `1` of `reflectX p`. -/
@[simp]
theorem reflectX_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 1 = -p 1 := by rfl

/-- Reflection across the `y`-axis `(x, y) ↦ (-x, y)` as an affine isometry equivalence. -/
noncomputable def reflectY :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![-p 0, p 1]
      invFun := fun p ↦ WithLp.toLp 2 ![-p 0, p 1]
      map_add' := fun p q ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun r p ↦ by
        ext i; fin_cases i <;> simp [mul_neg]
      left_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      norm_map' := fun p ↦ by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        congr 1; simp }

/-- Coordinate `0` of `reflectY p`. -/
@[simp]
theorem reflectY_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 0 = -p 0 := by rfl

/-- Coordinate `1` of `reflectY p`. -/
@[simp]
theorem reflectY_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 1 = p 1 := by rfl

/-- Reflection across the anti-diagonal `y = -x`, `(x, y) ↦ (-y, -x)`. -/
noncomputable def reflectAntiDiag :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![-p 1, -p 0]
      invFun := fun p ↦ WithLp.toLp 2 ![-p 1, -p 0]
      map_add' := fun p q ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p ↦ by
        ext i; fin_cases i <;> simp [mul_neg]
      left_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by
        ext i; fin_cases i <;> simp
      norm_map' := fun p ↦ by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        congr 1; simp [add_comm] }

/-- Coordinate `0` of `reflectAntiDiag p`. -/
@[simp]
theorem reflectAntiDiag_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    reflectAntiDiag p 0 = -p 1 := by rfl

/-- Coordinate `1` of `reflectAntiDiag p`. -/
@[simp]
theorem reflectAntiDiag_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    reflectAntiDiag p 1 = -p 0 := by rfl

/-- `rot90` sends `stdQuadrant 0` into `stdQuadrant 1`. -/
theorem rot90_mem_stdQuadrant_one {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdQuadrant 0) :
    rot90 p ∈ stdQuadrant 1 :=
  ⟨neg_nonpos.mpr hp.2, hp.1⟩

/-- `rot90` sends `stdQuadrant 1` into `stdQuadrant 2`. -/
theorem rot90_mem_stdQuadrant_two {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdQuadrant 1) :
    rot90 p ∈ stdQuadrant 2 :=
  ⟨neg_nonpos.mpr hp.2, hp.1⟩

/-- `rot90` sends `stdQuadrant 2` into `stdQuadrant 3`. -/
theorem rot90_mem_stdQuadrant_three {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdQuadrant 2) :
    rot90 p ∈ stdQuadrant 3 :=
  ⟨neg_nonneg.mpr hp.2, hp.1⟩

/-- `rot90` sends `stdQuadrant 3` into `stdQuadrant 0`. -/
theorem rot90_mem_stdQuadrant_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdQuadrant 3) :
    rot90 p ∈ stdQuadrant 0 :=
  ⟨neg_nonneg.mpr hp.2, hp.1⟩

/-- `rot90` maps `(p₄, p₁, p₂, p₃)`'s upwardness to `(p₁, p₂, p₃, p₄)`'s rightwardness. -/
theorem isUpward_rot90_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsUpward (rot90 p₄) (rot90 p₁) (rot90 p₂) (rot90 p₃) ↔ IsRightward p₁ p₂ p₃ p₄ := by
  simpa [IsUpward, IsRightward] using isAcutePath_map rot90 [p₁, p₃, p₂, p₄]

/-- `rot90` maps `(p₄, p₁, p₂, p₃)`'s downwardness to `(p₁, p₂, p₃, p₄)`'s leftwardness. -/
theorem isDownward_rot90_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsDownward (rot90 p₄) (rot90 p₁) (rot90 p₂) (rot90 p₃) ↔ IsLeftward p₁ p₂ p₃ p₄ := by
  simpa [IsDownward, IsLeftward] using isAcutePath_map rot90 [p₂, p₄, p₁, p₃]

/-- `rot90` maps `(p₄, p₁, p₂, p₃)`'s leftwardness to `(p₁, p₂, p₃, p₄)`'s upwardness. -/
theorem isLeftward_rot90_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsLeftward (rot90 p₄) (rot90 p₁) (rot90 p₂) (rot90 p₃) ↔ IsUpward p₁ p₂ p₃ p₄ := by
  rw [isUpward_iff_rev]
  simpa [IsLeftward] using isAcutePath_map rot90 [p₁, p₃, p₄, p₂]

/-- `rot90` maps `(p₄, p₁, p₂, p₃)`'s rightwardness to `(p₁, p₂, p₃, p₄)`'s downwardness. -/
theorem isRightward_rot90_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsRightward (rot90 p₄) (rot90 p₁) (rot90 p₂) (rot90 p₃) ↔ IsDownward p₁ p₂ p₃ p₄ := by
  rw [isDownward_iff_rev]
  simpa [IsRightward] using isAcutePath_map rot90 [p₄, p₂, p₁, p₃]

/-- `reflectX` swaps upward and downward quadruples under `(p₄, p₃, p₂, p₁)`. -/
theorem isUpward_reflectX_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsUpward (reflectX p₄) (reflectX p₃) (reflectX p₂) (reflectX p₁) ↔ IsDownward p₁ p₂ p₃ p₄ := by
  simpa [IsUpward, IsDownward] using isAcutePath_map reflectX [p₃, p₁, p₂, p₄]

/-- `reflectY` preserves upward quadruples under `(p₂, p₁, p₄, p₃)`. -/
theorem isUpward_reflectY_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsUpward (reflectY p₂) (reflectY p₁) (reflectY p₄) (reflectY p₃) ↔ IsUpward p₁ p₂ p₃ p₄ := by
  rw [IsUpward, isUpward_iff_rev]
  simpa using isAcutePath_map reflectY [p₁, p₃, p₄, p₂]

/-- `reflectAntiDiag` maps `(p₃, p₂, p₁, p₄)`'s upwardness to `(p₁, p₂, p₃, p₄)`'s leftwardness. -/
theorem isUpward_reflectAntiDiag_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsUpward (reflectAntiDiag p₃) (reflectAntiDiag p₂) (reflectAntiDiag p₁) (reflectAntiDiag p₄) ↔
      IsLeftward p₁ p₂ p₃ p₄ := by
  simpa [IsUpward, IsLeftward] using isAcutePath_map reflectAntiDiag [p₂, p₄, p₁, p₃]

/-- `reflectAntiDiag` maps `(p₃, p₂, p₁, p₄)`'s downwardness to `(p₁, p₂, p₃, p₄)`'s
rightwardness. -/
theorem isDownward_reflectAntiDiag_iff (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) :
    IsDownward (reflectAntiDiag p₃) (reflectAntiDiag p₂) (reflectAntiDiag p₁)
        (reflectAntiDiag p₄) ↔
      IsRightward p₁ p₂ p₃ p₄ := by
  simpa [IsDownward, IsRightward] using isAcutePath_map reflectAntiDiag [p₁, p₃, p₂, p₄]

end Papers.arxiv_2112_00064
