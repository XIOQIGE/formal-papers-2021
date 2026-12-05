module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Shchepin, Evgeny Mychka, "On lower
   estimations of square-linear ratio for plane Peano curves", arXiv:2103.02478,
   https://arxiv.org/abs/2103.02478. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2103_02478.Preliminaries

import Mathlib.Data.Finset.Sort
import Papers.arxiv_2103_02478.SierpinskiKnopp

/-!
# Vertex Circulation and Opposite-Sides Square-Linear Ratio Bound

This module formalizes, under standard Lean axioms, the dihedral normalization of unit-square
Peano curves, the vertex-circulation structure of curves with square-linear ratio at most $4$, and
the strict lower bound $\kappa(f) > 4$ for curves mapping the endpoints of $[0, 1]$ to opposite
sides of $[0, 1]^2$, following Evgeny Shchepin and Evgeny Mychka, *"On lower estimations of
square-linear ratio for plane Peano curves"* (`arXiv:2103.02478v1`).

## Main declarations

* `Papers.«arxiv-2103.02478».convexHull_corner00_corner10`: identification of the convex hull of
  `{(0, 0), (1, 0)}` with `bottomSide`.
* `Papers.«arxiv-2103.02478».exists_ordered_unitSquareVertices`: ordering of the four vertices of
  the unit square by strictly increasing first passage moments.
* `Papers.«arxiv-2103.02478».exists_unitSquare_isometry_adj_corners`,
  `Papers.«arxiv-2103.02478».exists_unitSquare_isometry_corners`: dihedral isometric normalizations
  of `unitSquare` sending an adjacent vertex pair or an adjacent four-vertex cycle to standard
  corners while preserving `unitSquare` and `AreOppositeSides`.
* `Papers.«arxiv-2103.02478».circulate_adj_sides`,
  `Papers.«arxiv-2103.02478».circulate_moments_lt`,
  `Papers.«arxiv-2103.02478».circulate_exists_sideAD_point`,
  `Papers.«arxiv-2103.02478».circulate`,
  `Papers.«arxiv-2103.02478».circulate_of_lt_four`: adjacent-side traversal, strict passage-moment
  separation, and existence of a doubly traversed point on side $AD$, proved both for unclosed
  curves with $\mathrm{SLR} \le 4$ and for arbitrary curves with $\mathrm{SLR} < 4$.
* `Papers.«arxiv-2103.02478».exists_standard_peano_reduction`: dihedral reduction of any unit-square
  Peano curve with $\mathrm{SLR} < 4$ to standard corner order $(0,0) \to (0,1) \to (1,1) \to (1,0)$
  with a doubly traversed point on `bottomSide`.
* `Papers.«arxiv-2103.02478».four_lt_squareLinearRatio_of_areOppositeSides`,
  `Papers.«arxiv-2103.02478».exists_gt_four_pair_of_areOppositeSides`: strict lower bound
  $4 < \mathrm{SLR}(f)$ (and explicit pair witness $4 |x - y| < \|f(x) - f(y)\|^2$) whenever
  $f(0)$ and $f(1)$ lie on opposite sides of $[0, 1]^2$.
* `Papers.«arxiv-2103.02478».exists_peano_curve_areOppositeSides`,
  `Papers.«arxiv-2103.02478».exists_closed_peano_curve_slr_le_four`: concrete Sierpiński–Knopp
  witnesses establishing joint non-vacuity and hypothesis sharpness.

## Source correspondence

* Lemma 4 (`\label{circulate}`, `Inequalitis-eng.tex` lines 128–175): `circulate_adj_sides`,
  `circulate_moments_lt_of_unclosed_or_lt`, `circulate_moments_lt`,
  `circulate_exists_sideAD_point_of_unclosed_or_lt`, `circulate_exists_sideAD_point`, `circulate`,
  `circulate_of_lt_four`, `exists_standard_peano_reduction`. Note that the proof in lines 153–159
  establishes strict inter-vertex separations $A^f < B_f$, $B^f < C_f$, and $C^f < D_f$ while
  single-visit vertices satisfy $V_f = V^f$ (`firstMoment_le_lastMoment`).
* Theorem 1 (`\label{dif-side}`, `Inequalitis-eng.tex` lines 179–231 and `fig2.tex`):
  `four_lt_squareLinearRatio_of_areOppositeSides`, `exists_gt_four_pair_of_areOppositeSides`.

## Formalization notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2103_02478

/-! ### Convex-hull side characterization and ordering of unit-square vertices -/

private theorem convex_bottomSide : Convex ℝ bottomSide := by
  intro p hp q hq a b ha hb hab
  rw [mem_bottomSide_iff] at hp hq ⊢
  refine ⟨convex_unitSquare hp.1 hq.1 ha hb hab, ?_⟩
  simp [hp.2, hq.2]

private theorem mem_convexHull_pair_iff {u v p : Plane} :
    p ∈ convexHull ℝ ({u, v} : Set Plane) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • u + b • v = p := by
  let S : Set Plane := {q | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • u + b • v = q}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ c d hc hd hcd
    refine ⟨c * a₁ + d * a₂, c * b₁ + d * b₂, by positivity, by positivity, ?_, ?_⟩
    · linear_combination c * hab₁ + d * hab₂ + hcd
    · rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul, mul_smul, mul_smul]
      abel
  have hsub : ({u, v} : Set Plane) ⊆ S := by
    rintro q (rfl | rfl)
    · exact ⟨1, 0, zero_le_one, le_rfl, by ring, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by ring, by simp⟩
  exact ⟨fun hp ↦ convexHull_min hsub hS_conv hp, fun ⟨a, b, ha, hb, hab, heq⟩ ↦
    heq ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) ha hb hab⟩

/-- The convex hull of `corner00` and `corner10` in `Plane` is `bottomSide`. -/
theorem convexHull_corner00_corner10 :
    convexHull ℝ ({corner00, corner10} : Set Plane) = bottomSide := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ convex_bottomSide
    rintro p (rfl | rfl) <;> simp [mem_bottomSide_iff, mem_unitSquare_iff]
  · intro p hp
    rw [mem_bottomSide_iff] at hp
    obtain ⟨hp_sq, hp1⟩ := hp
    rw [mem_unitSquare_iff] at hp_sq
    rw [mem_convexHull_pair_iff]
    refine ⟨1 - p 0, p 0, by linarith [hp_sq.1.2], hp_sq.1.1, by ring, ?_⟩
    apply plane_ext <;> simp [hp1]

private theorem corners_ne :
    corner00 ≠ corner01 ∧ corner00 ≠ corner11 ∧ corner00 ≠ corner10 ∧
      corner01 ≠ corner11 ∧ corner01 ≠ corner10 ∧ corner11 ≠ corner10 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congr_arg (fun p : Plane ↦ p 1) h; simp at this
  · have := congr_arg (fun p : Plane ↦ p 0) h; simp at this
  · have := congr_arg (fun p : Plane ↦ p 0) h; simp at this
  · have := congr_arg (fun p : Plane ↦ p 0) h; simp at this
  · have := congr_arg (fun p : Plane ↦ p 0) h; simp at this
  · have := congr_arg (fun p : Plane ↦ p 1) h; simp at this

private theorem four_vertices_mem_and_ne {A B C D : Plane}
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices) :
    A ∈ unitSquareVertices ∧ B ∈ unitSquareVertices ∧
      C ∈ unitSquareVertices ∧ D ∈ unitSquareVertices ∧
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  have hmem : ∀ x ∈ ({A, B, C, D} : Finset Plane), x ∈ unitSquareVertices := by
    rw [hverts]; exact fun _ hx ↦ hx
  have h3ne : ∀ {x y z : Plane}, ({x, y, z} : Finset Plane) ≠ unitSquareVertices :=
    fun {x y z} h ↦ by
      have hle : ({x, y, z} : Finset Plane).card ≤ 3 :=
        (Finset.card_insert_le x {y, z}).trans
          (Nat.add_le_add_right ((Finset.card_insert_le y {z}).trans (by simp)) 1)
      rw [h, card_unitSquareVertices] at hle; omega
  refine ⟨hmem A (by simp), hmem B (by simp), hmem C (by simp), hmem D (by simp),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact h3ne (x := A) (y := C) (z := D) (by
      rw [← hverts]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rintro rfl; exact h3ne (x := A) (y := B) (z := D) (by
      rw [← hverts]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rintro rfl; exact h3ne (x := A) (y := B) (z := C) (by
      rw [← hverts]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rintro rfl; exact h3ne (x := A) (y := B) (z := D) (by
      rw [← hverts]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rintro rfl; exact h3ne (x := A) (y := B) (z := C) (by
      rw [← hverts]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rintro rfl; exact h3ne (x := A) (y := B) (z := C) (by
      rw [← hverts]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private theorem sum_four_vertices {A B C D : Plane}
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices) :
    A + B + C + D = pt 2 2 := by
  obtain ⟨_, _, _, _, hAB, hAC, hAD, hBC, hBD, hCD⟩ := four_vertices_mem_and_ne hverts
  obtain ⟨hc01, hc02, hc03, hc12, hc13, hc23⟩ := corners_ne
  have huv : ({corner00, corner01, corner11, corner10} : Finset Plane) = unitSquareVertices := by
    ext p; simp
  have hsum : ∑ v ∈ ({A, B, C, D} : Finset Plane), v =
      ∑ v ∈ ({corner00, corner01, corner11, corner10} : Finset Plane), v := by
    rw [hverts, huv]
  have hA_not : A ∉ ({B, C, D} : Finset Plane) := by simp [hAB, hAC, hAD]
  have hB_not : B ∉ ({C, D} : Finset Plane) := by simp [hBC, hBD]
  have hC_not : C ∉ ({D} : Finset Plane) := by simp [hCD]
  have hc0_not : corner00 ∉ ({corner01, corner11, corner10} : Finset Plane) := by
    simp [hc01, hc02, hc03]
  have hc1_not : corner01 ∉ ({corner11, corner10} : Finset Plane) := by simp [hc12, hc13]
  have hc2_not : corner11 ∉ ({corner10} : Finset Plane) := by simp [hc23]
  rw [Finset.sum_insert hA_not, Finset.sum_insert hB_not, Finset.sum_insert hC_not,
    Finset.sum_singleton, Finset.sum_insert hc0_not, Finset.sum_insert hc1_not,
    Finset.sum_insert hc2_not, Finset.sum_singleton] at hsum
  have hrhs : corner00 + (corner01 + (corner11 + corner10)) = pt 2 2 := by
    apply plane_ext <;> norm_num
  rw [hrhs] at hsum
  simpa [add_assoc] using hsum

/-- For any continuous curve mapping `[0, 1]` onto `unitSquare`, the four vertices of `unitSquare`
can be ordered so that their first passage moments are strictly increasing. -/
theorem exists_ordered_unitSquareVertices {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) :
    ∃ A B C D : Plane,
      ({A, B, C, D} : Finset Plane) = unitSquareVertices ∧
        firstMoment f A < firstMoment f B ∧
        firstMoment f B < firstMoment f C ∧
        firstMoment f C < firstMoment f D := by
  have hinj : Set.InjOn (firstMoment f) unitSquareVertices := by
    intro u hu v hv heq
    by_contra huv
    have hu' : u ∈ f '' Set.Icc (0 : ℝ) 1 := by
      rw [hsurj]; exact mem_unitSquare_of_mem_unitSquareVertices hu
    have hv' : v ∈ f '' Set.Icc (0 : ℝ) 1 := by
      rw [hsurj]; exact mem_unitSquare_of_mem_unitSquareVertices hv
    exact firstMoment_ne_of_ne hf hu' hv' huv heq
  let S : Finset ℝ := unitSquareVertices.image (firstMoment f)
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injOn hinj, card_unitSquareVertices]
  let e : Fin 4 ↪o ℝ := S.orderEmbOfFin hScard
  have hmem : ∀ i : Fin 4, ∃ v ∈ unitSquareVertices, firstMoment f v = e i := fun i ↦
    Finset.mem_image.mp (S.orderEmbOfFin_mem hScard i)
  choose V hV_mem hV_eq using hmem
  have hlt : ∀ {i j : Fin 4}, i < j → firstMoment f (V i) < firstMoment f (V j) := by
    intro i j hij; rw [hV_eq i, hV_eq j]; exact e.strictMono hij
  have hne : ∀ {i j : Fin 4}, i ≠ j → V i ≠ V j := by
    intro i j hij hEq
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hlt h).ne (congr_arg (firstMoment f) hEq)
    · exact (hlt h).ne' (congr_arg (firstMoment f) hEq)
  refine ⟨V 0, V 1, V 2, V 3, ?_, hlt (by decide), hlt (by decide), hlt (by decide)⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hV_mem _
  · have h0 : V 0 ∉ ({V 1, V 2, V 3} : Finset Plane) := by
      simp [hne (by decide : (0 : Fin 4) ≠ 1), hne (by decide : (0 : Fin 4) ≠ 2),
        hne (by decide : (0 : Fin 4) ≠ 3)]
    have h1 : V 1 ∉ ({V 2, V 3} : Finset Plane) := by
      simp [hne (by decide : (1 : Fin 4) ≠ 2), hne (by decide : (1 : Fin 4) ≠ 3)]
    have h2 : V 2 ∉ ({V 3} : Finset Plane) := by
      simp [hne (by decide : (2 : Fin 4) ≠ 3)]
    rw [card_unitSquareVertices, Finset.card_insert_of_notMem h0,
      Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-! ### Dihedral isometric symmetries of `unitSquare` -/

private def flipCoord (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - t else t

private theorem flipCoord_invol (b : Bool) (t : ℝ) : flipCoord b (flipCoord b t) = t := by
  cases b <;> simp [flipCoord]

private theorem flipCoord_sub_sq (b : Bool) (t₁ t₂ : ℝ) :
    (flipCoord b t₁ - flipCoord b t₂) ^ 2 = (t₁ - t₂) ^ 2 := by
  cases b <;> simp [flipCoord]; ring

private theorem flipCoord_mem_Icc_iff (b : Bool) {t : ℝ} :
    flipCoord b t ∈ Set.Icc (0 : ℝ) 1 ↔ t ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp only [flipCoord, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc, iff_self]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem flipCoord_opp_iff (b : Bool) (u v : ℝ) :
    (flipCoord b u = 0 ∧ flipCoord b v = 1) ∨ (flipCoord b u = 1 ∧ flipCoord b v = 0) ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  cases b <;> simp only [flipCoord, Bool.false_eq_true, ↓reduceIte, iff_self]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private def d4Map (swap fx fy : Bool) (p : Plane) : Plane :=
  if swap then pt (flipCoord fx (p 1)) (flipCoord fy (p 0))
  else pt (flipCoord fx (p 0)) (flipCoord fy (p 1))

private noncomputable def d4Isom (swap fx fy : Bool) : Plane ≃ᵢ Plane where
  toFun := d4Map swap fx fy
  invFun := if swap then d4Map true fy fx else d4Map false fx fy
  left_inv p := by cases swap <;> apply plane_ext <;> simp [d4Map, flipCoord_invol]
  right_inv p := by cases swap <;> apply plane_ext <;> simp [d4Map, flipCoord_invol]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
    cases swap <;> simp [d4Map, flipCoord_sub_sq, norm_sq_eq_coords]; ring

@[simp]
private theorem d4Isom_apply (swap fx fy : Bool) (p : Plane) :
    d4Isom swap fx fy p = d4Map swap fx fy p := rfl

private theorem d4Isom_mem_unitSquare_iff (swap fx fy : Bool) (p : Plane) :
    d4Isom swap fx fy p ∈ unitSquare ↔ p ∈ unitSquare := by
  rw [d4Isom_apply]
  cases swap <;>
    simp only [d4Map, ↓reduceIte, Bool.false_eq_true, mem_unitSquare_iff, pt_apply_zero,
      pt_apply_one, flipCoord_mem_Icc_iff]
  exact and_comm

private theorem d4Isom_image_unitSquare (swap fx fy : Bool) :
    d4Isom swap fx fy '' unitSquare = unitSquare := by
  let σ := d4Isom swap fx fy
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (d4Isom_mem_unitSquare_iff swap fx fy p).mpr hp
  · intro hq
    refine ⟨σ.symm q, ?_, σ.apply_symm_apply q⟩
    rw [← d4Isom_mem_unitSquare_iff swap fx fy (σ.symm q)]
    simpa [σ] using hq

private theorem d4Isom_mem_vertices (swap fx fy : Bool) {v : Plane} (hv : v ∈ unitSquareVertices) :
    d4Isom swap fx fy v ∈ unitSquareVertices := by
  rcases mem_unitSquareVertices_iff.mp hv with rfl | rfl | rfl | rfl <;>
    cases swap <;> cases fx <;> cases fy <;>
    simp [mem_unitSquareVertices_iff, d4Map, flipCoord, corner00_def, corner01_def, corner11_def,
      corner10_def]

private theorem d4Isom_areOppositeSides_iff (swap fx fy : Bool) (p q : Plane) :
    AreOppositeSides (d4Isom swap fx fy p) (d4Isom swap fx fy q) ↔ AreOppositeSides p q := by
  have hopp_iff : ∀ u v : Plane, AreOppositeSides u v ↔
      u ∈ unitSquare ∧ v ∈ unitSquare ∧
        (((u 1 = 0 ∧ v 1 = 1) ∨ (u 1 = 1 ∧ v 1 = 0)) ∨
          ((u 0 = 0 ∧ v 0 = 1) ∨ (u 0 = 1 ∧ v 0 = 0))) := by
    intro u v
    simp only [areOppositeSides_def, mem_bottomSide_iff, mem_topSide_iff, mem_leftSide_iff,
      mem_rightSide_iff]
    tauto
  rw [hopp_iff, hopp_iff, d4Isom_mem_unitSquare_iff, d4Isom_mem_unitSquare_iff]
  cases swap <;> simp [d4Map, flipCoord_opp_iff]
  tauto

private theorem d4Isom_affine_comb (swap fx fy : Bool) {a b : ℝ} (hab : a + b = 1)
    (p q : Plane) :
    d4Isom swap fx fy (a • p + b • q) =
      a • d4Isom swap fx fy p + b • d4Isom swap fx fy q := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  cases swap <;> cases fx <;> cases fy <;> apply plane_ext <;>
    simp [d4Map, flipCoord, smul_eq_mul] <;> ring

private theorem d4Isom_image_convexHull_pair (swap fx fy : Bool) (u v : Plane) :
    d4Isom swap fx fy '' convexHull ℝ ({u, v} : Set Plane) =
      convexHull ℝ ({d4Isom swap fx fy u, d4Isom swap fx fy v} : Set Plane) := by
  ext q
  simp only [Set.mem_image, mem_convexHull_pair_iff]
  constructor
  · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hab, (d4Isom_affine_comb swap fx fy hab u v).symm⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a • u + b • v, ⟨a, b, ha, hb, hab, rfl⟩, d4Isom_affine_comb swap fx fy hab u v⟩

/-- Composing a curve with a plane isometry preserves `ContinuousOn`. -/
theorem continuousOn_isometry_comp {f : ℝ → Plane} {s : Set ℝ} (σ : Plane ≃ᵢ Plane)
    (hf : ContinuousOn f s) :
    ContinuousOn (σ ∘ f) s :=
  σ.continuous.comp_continuousOn hf

/-- Composing a surjective unit-square curve with a square-preserving isometry preserves image
`unitSquare`. -/
theorem image_isometry_comp_unitSquare {f : ℝ → Plane} {s : Set ℝ} (σ : Plane ≃ᵢ Plane)
    (hsurj : f '' s = unitSquare) (hsq : σ '' unitSquare = unitSquare) :
    (σ ∘ f) '' s = unitSquare := by
  rw [Set.image_comp, hsurj, hsq]

/-- Composing a curve with a plane isometry preserves `squareLinearRatioOn`. -/
theorem squareLinearRatioOn_isometry_comp (σ : Plane ≃ᵢ Plane) (f : ℝ → Plane) (s : Set ℝ) :
    squareLinearRatioOn (σ ∘ f) s = squareLinearRatioOn f s := by
  rw [squareLinearRatioOn_def, squareLinearRatioOn_def]
  refine iSup_congr fun t₁ ↦ iSup_congr fun _ ↦ iSup_congr fun t₂ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ ?_
  have hnorm : ‖σ (f t₂) - σ (f t₁)‖ = ‖f t₂ - f t₁‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, σ.dist_eq]
  simp only [Function.comp_apply, hnorm]

/-- Composing a curve with a plane isometry preserves `squareLinearRatio`. -/
@[simp, grind =]
theorem squareLinearRatio_isometry_comp (σ : Plane ≃ᵢ Plane) (f : ℝ → Plane) :
    squareLinearRatio (σ ∘ f) = squareLinearRatio f := by
  rw [squareLinearRatio_def, squareLinearRatio_def]
  exact squareLinearRatioOn_isometry_comp σ f (Set.Icc 0 1)

/-- Composing a curve with a plane isometry transports `firstMoment` covariantly. -/
@[simp, grind =]
theorem firstMoment_isometry_comp (σ : Plane ≃ᵢ Plane) (f : ℝ → Plane) (V : Plane) :
    firstMoment (σ ∘ f) (σ V) = firstMoment f V := by
  have hpre : (σ ∘ f) ⁻¹' {σ V} = f ⁻¹' {V} := by ext t; simp [σ.injective.eq_iff]
  rw [firstMoment_def, firstMoment_def, hpre]

/-- Composing a curve with a plane isometry transports `lastMoment` covariantly. -/
@[simp, grind =]
theorem lastMoment_isometry_comp (σ : Plane ≃ᵢ Plane) (f : ℝ → Plane) (V : Plane) :
    lastMoment (σ ∘ f) (σ V) = lastMoment f V := by
  have hpre : (σ ∘ f) ⁻¹' {σ V} = f ⁻¹' {V} := by ext t; simp [σ.injective.eq_iff]
  rw [lastMoment_def, lastMoment_def, hpre]

private theorem exists_d4_adj_corners {C D : Plane}
    (hC : C ∈ unitSquareVertices) (hD : D ∈ unitSquareVertices) (hCD : ‖C - D‖ ^ 2 = 1) :
    ∃ swap fx fy : Bool, d4Isom swap fx fy C = corner10 ∧ d4Isom swap fx fy D = corner11 := by
  rcases mem_unitSquareVertices_iff.mp hC with rfl | rfl | rfl | rfl <;>
    rcases mem_unitSquareVertices_iff.mp hD with rfl | rfl | rfl | rfl
  · norm_num [norm_sq_eq_coords] at hCD
  · refine ⟨false, true, false, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · norm_num [norm_sq_eq_coords] at hCD
  · refine ⟨true, true, false, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · refine ⟨false, true, true, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · norm_num [norm_sq_eq_coords] at hCD
  · refine ⟨true, false, false, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · norm_num [norm_sq_eq_coords] at hCD
  · norm_num [norm_sq_eq_coords] at hCD
  · refine ⟨true, false, true, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · norm_num [norm_sq_eq_coords] at hCD
  · refine ⟨false, false, true, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · refine ⟨true, true, true, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · norm_num [norm_sq_eq_coords] at hCD
  · refine ⟨false, false, false, ?_, ?_⟩ <;> apply plane_ext <;> norm_num [d4Map, flipCoord]
  · norm_num [norm_sq_eq_coords] at hCD

/-- Any adjacent pair of vertices `(C, D)` of `unitSquare` (`‖C - D‖ ^ 2 = 1`) can be mapped to
`(corner10, corner11)` by an isometry of `Plane` preserving `unitSquare`. -/
theorem exists_unitSquare_isometry_adj_corners {C D : Plane}
    (hC : C ∈ unitSquareVertices) (hD : D ∈ unitSquareVertices) (hCD : ‖C - D‖ ^ 2 = 1) :
    ∃ σ : Plane ≃ᵢ Plane,
      σ '' unitSquare = unitSquare ∧ σ C = corner10 ∧ σ D = corner11 := by
  obtain ⟨swap, fx, fy, hC', hD'⟩ := exists_d4_adj_corners hC hD hCD
  exact ⟨d4Isom swap fx fy, d4Isom_image_unitSquare swap fx fy, hC', hD'⟩

/-- Any four-tuple `(A, B, C, D)` exhausting `unitSquareVertices` with adjacent links
`‖A - B‖ ^ 2 = 1`, `‖B - C‖ ^ 2 = 1`, and `‖C - D‖ ^ 2 = 1` can be mapped to
`(corner00, corner01, corner11, corner10)` by an isometry of `Plane` preserving `unitSquare`,
mapping `convexHull ℝ {A, D}` onto `bottomSide`, and preserving `AreOppositeSides`. -/
theorem exists_unitSquare_isometry_corners {A B C D : Plane}
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hAB : ‖A - B‖ ^ 2 = 1) (hBC : ‖B - C‖ ^ 2 = 1) (hCD : ‖C - D‖ ^ 2 = 1) :
    ∃ σ : Plane ≃ᵢ Plane,
      σ '' unitSquare = unitSquare ∧
        σ A = corner00 ∧ σ B = corner01 ∧ σ C = corner11 ∧ σ D = corner10 ∧
        σ '' convexHull ℝ ({A, D} : Set Plane) = bottomSide ∧
        ∀ p q : Plane, AreOppositeSides (σ p) (σ q) ↔ AreOppositeSides p q := by
  obtain ⟨hA, hB, hC, hD, _, hAC_ne, _, _, hBD_ne, _⟩ := four_vertices_mem_and_ne hverts
  have hDC : ‖D - C‖ ^ 2 = 1 := by rwa [norm_sub_rev]
  obtain ⟨swap, fx, fy, hD', hC'⟩ := exists_d4_adj_corners hD hC hDC
  let σ := d4Isom swap fx fy
  have hB_vert := d4Isom_mem_vertices swap fx fy hB
  have hA_vert := d4Isom_mem_vertices swap fx fy hA
  have hBC' : ‖σ B - corner11‖ ^ 2 = 1 := by
    rw [← hC', (by rw [← dist_eq_norm, ← dist_eq_norm, σ.dist_eq] : ‖σ B - σ C‖ = ‖B - C‖), hBC]
  have hBD' : σ B ≠ corner10 := by rw [← hD']; exact fun h ↦ hBD_ne (σ.injective h)
  have hB' : σ B = corner01 := by
    rcases mem_unitSquareVertices_iff.mp hB_vert with h | h | h | h
    · rw [h] at hBC'; norm_num [norm_sq_eq_coords] at hBC'
    · exact h
    · rw [h] at hBC'; norm_num [norm_sq_eq_coords] at hBC'
    · exact False.elim (hBD' h)
  have hAB' : ‖σ A - corner01‖ ^ 2 = 1 := by
    rw [← hB', (by rw [← dist_eq_norm, ← dist_eq_norm, σ.dist_eq] : ‖σ A - σ B‖ = ‖A - B‖), hAB]
  have hA_ne_C : σ A ≠ corner11 := by rw [← hC']; exact fun h ↦ hAC_ne (σ.injective h)
  have hA' : σ A = corner00 := by
    rcases mem_unitSquareVertices_iff.mp hA_vert with h | h | h | h
    · exact h
    · rw [h] at hAB'; norm_num [norm_sq_eq_coords] at hAB'
    · exact False.elim (hA_ne_C h)
    · rw [h] at hAB'; norm_num [norm_sq_eq_coords] at hAB'
  refine ⟨σ, d4Isom_image_unitSquare swap fx fy, hA', hB', hC', hD', ?_,
    d4Isom_areOppositeSides_iff swap fx fy⟩
  rw [d4Isom_image_convexHull_pair, hA', hD', convexHull_corner00_corner10]

/-! ### Private link-sum and diameter-disk helpers -/

private theorem link_sq_le_four {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    ‖f v - f u‖ ^ 2 ≤ 4 * (v - u) :=
  (squareLinearRatio_le_ofReal_iff (by norm_num)).mp
    (by simpa [(by norm_num : ENNReal.ofReal 4 = (4 : ℝ≥0∞))] using hslr)
    ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv

private theorem chain4_le_four_sub {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {t₀ t₁ t₂ t₃ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h3 : t₃ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 ≤ 4 * (t₃ - t₀) := by
  have l1 := link_sq_le_four hslr h0 (by linarith) h01
  have l2 := link_sq_le_four hslr (by linarith) (by linarith) h12
  have l3 := link_sq_le_four hslr (by linarith) h3 h23; linarith

private theorem chain4_le_four {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {t₀ t₁ t₂ t₃ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h3 : t₃ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 ≤ 4 :=
  (chain4_le_four_sub hslr h0 h01 h12 h23 h3).trans (by linarith)

private theorem chain5_le_four {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) (h4 : t₄ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 ≤ 4 := by
  have hprev := chain4_le_four_sub hslr h0 h01 h12 h23 (by linarith)
  have l4 := link_sq_le_four hslr (by linarith) h4 h34; linarith

private theorem chain6_le_four {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h5 : t₅ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 +
      ‖f t₅ - f t₄‖ ^ 2 ≤ 4 := by
  have l1 := chain4_le_four_sub hslr h0 h01 h12 h23 (by linarith)
  have l4 := link_sq_le_four hslr (by linarith) (by linarith) h34
  have l5 := link_sq_le_four hslr (by linarith) h5 h45
  linarith

private theorem max_endpoints_of_eq_four_mul {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (heq : ‖f b - f a‖ ^ 2 = 4 * (b - a)) :
    ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ < t₂ →
      ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) ≤ ‖f b - f a‖ ^ 2 / (b - a) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 := link_sq_le_four hslr (ha.trans ht₁.1) (ht₂.2.trans hb) hlt
  rw [heq, mul_div_cancel_right₀ 4 (sub_pos.mpr hab).ne', div_le_iff₀ (sub_pos.mpr hlt)]
  exact h1

private theorem closedBall_of_eq_four_mul {f : ℝ → Plane} (hslr : squareLinearRatio f ≤ 4)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (heq : ‖f b - f a‖ ^ 2 = 4 * (b - a)) :
    f '' Set.Icc a b ⊆ Metric.closedBall (midpoint ℝ (f a) (f b)) (‖f b - f a‖ / 2) :=
  image_Icc_subset_closedBall_of_max_endpoints (max_endpoints_of_eq_four_mul hslr ha hb hab heq)

private theorem mem_image_of_compl_subset {f : ℝ → Plane} {S T : Set ℝ} {B : Set Plane}
    {p : Plane} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) (hS_closed : IsClosed S)
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) 1) (hcov : Set.Icc (0 : ℝ) 1 ⊆ S ∪ T) (hTB : f '' T ⊆ B)
    (happrox : ∀ ε > 0, ∃ q ∈ unitSquare, q ∉ B ∧ dist p q < ε) :
    p ∈ f '' S := by
  have hK : IsCompact (f '' S) :=
    (isCompact_Icc.of_isClosed_subset hS_closed hS_sub).image_of_continuousOn (hf.mono hS_sub)
  rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq_sq, hq_notB, hdist⟩ := happrox ε hε
  rw [← hsurj] at hq_sq
  rcases hq_sq with ⟨s, hs, rfl⟩
  rcases hcov hs with hsS | hsT
  · exact ⟨f s, ⟨s, hsS, rfl⟩, hdist⟩
  · exact False.elim (hq_notB (hTB ⟨s, hsT, rfl⟩))

private theorem norm_eq_one_of_sq_eq_one {u v : Plane} (h : ‖u - v‖ ^ 2 = 1) : ‖u - v‖ = 1 :=
  (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (u - v)])

private theorem mem_image_of_mem_vertices {f : ℝ → Plane}
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) {V : Plane} (hV : V ∈ unitSquareVertices) :
    V ∈ f '' Set.Icc (0 : ℝ) 1 := by
  rw [hsurj]; exact mem_unitSquare_of_mem_unitSquareVertices hV

/-! ### Vertex circulation: adjacent sides, moment separation, and revisited side point -/

/-- If a continuous curve maps `[0, 1]` onto `unitSquare` with vertices ordered by first passage
moment as `A_f < B_f < C_f < D_f` and satisfies `squareLinearRatio f ≤ 4`, then the consecutive
pairs `(A, B)`, `(B, C)`, `(C, D)`, and `(A, D)` all have Euclidean length `1`. -/
theorem circulate_adj_sides {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    ‖A - B‖ = 1 ∧ ‖B - C‖ = 1 ∧ ‖C - D‖ = 1 ∧ ‖A - D‖ = 1 := by
  obtain ⟨hA, hB, hC, hD, hAB_ne, _, _, hBC_ne, _, hCD_ne⟩ := four_vertices_mem_and_ne hverts
  obtain ⟨hAB_lt, hBC_lt, hCD_lt⟩ := hord
  have hAf := apply_firstMoment hf (mem_image_of_mem_vertices hsurj hA)
  have hBf := apply_firstMoment hf (mem_image_of_mem_vertices hsurj hB)
  have hCf := apply_firstMoment hf (mem_image_of_mem_vertices hsurj hC)
  have hDf := apply_firstMoment hf (mem_image_of_mem_vertices hsurj hD)
  have h0A : 0 ≤ firstMoment f A := (firstMoment_mem_Icc hf (mem_image_of_mem_vertices hsurj hA)).1
  have hD1 : firstMoment f D ≤ 1 := (firstMoment_mem_Icc hf (mem_image_of_mem_vertices hsurj hD)).2
  have hchain := chain4_le_four hslr h0A hAB_lt hBC_lt hCD_lt hD1
  rw [hAf, hBf, hCf, hDf, norm_sub_rev B A, norm_sub_rev C B, norm_sub_rev D C] at hchain
  have hBC_ge : 1 ≤ ‖B - C‖ ^ 2 := by
    rcases norm_sq_sub_of_mem_unitSquareVertices hB hC hBC_ne with h | h <;> linarith
  have hsum4 := sum_four_vertices hverts
  have hopp_diag : ∀ {u v w z : Plane}, u ∈ unitSquareVertices → v ∈ unitSquareVertices →
      w ∈ unitSquareVertices → z ∈ unitSquareVertices → u + v + w + z = pt 2 2 →
      ‖u - v‖ ^ 2 = 2 → ‖w - z‖ ^ 2 = 2 := by
    intro u v w z hu hv hw hz h4 huv2
    have huv := add_eq_pt_one_one_of_norm_sq_eq_two hu hv huv2
    refine (norm_sq_eq_two_iff_add_eq_pt_one_one hw hz).mpr (plane_ext ?_ ?_)
    · have h0 := congr_arg (fun p : Plane ↦ p 0) h4
      have h1 := congr_arg (fun p : Plane ↦ p 0) huv
      simp only [PiLp.add_apply, pt_apply_zero] at h0 h1 ⊢; linarith
    · have h0 := congr_arg (fun p : Plane ↦ p 1) h4
      have h1 := congr_arg (fun p : Plane ↦ p 1) huv
      simp only [PiLp.add_apply, pt_apply_one] at h0 h1 ⊢; linarith
  have hAB_sq : ‖A - B‖ ^ 2 = 1 :=
    (norm_sq_sub_of_mem_unitSquareVertices hA hB hAB_ne).resolve_right fun hAB2 ↦ by
      have hCD2 := hopp_diag hA hB hC hD hsum4 hAB2; linarith
  have hCD_sq : ‖C - D‖ ^ 2 = 1 :=
    (norm_sq_sub_of_mem_unitSquareVertices hC hD hCD_ne).resolve_right fun hCD2 ↦ by
      have hAB2 := hopp_diag hC hD hA hB (by simpa [add_assoc, add_comm, add_left_comm] using hsum4)
        hCD2
      linarith
  have hBC_sq : ‖B - C‖ ^ 2 = 1 := by
    rcases norm_sq_sub_of_mem_unitSquareVertices hB hC hBC_ne with h | hBC2
    · exact h
    · exfalso
      have l1 := link_sq_le_four hslr h0A (by linarith) hAB_lt
      have l2 := link_sq_le_four hslr (by linarith) (by linarith) hBC_lt
      have l3 := link_sq_le_four hslr (by linarith) hD1 hCD_lt
      rw [hAf, hBf, norm_sub_rev B A, hAB_sq] at l1
      rw [hBf, hCf, norm_sub_rev C B, hBC2] at l2
      rw [hCf, hDf, norm_sub_rev D C, hCD_sq] at l3
      have hD_eq1 : firstMoment f D = 1 := by linarith
      obtain ⟨σ, hσ_sq, hσC, hσD⟩ := exists_unitSquare_isometry_adj_corners hC hD hCD_sq
      let g := σ ∘ f
      have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := continuousOn_isometry_comp σ hf
      have hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare :=
        image_isometry_comp_unitSquare σ hsurj hσ_sq
      have hg_slr : squareLinearRatio g ≤ 4 := by rwa [squareLinearRatio_isometry_comp]
      have hg_Cf : g (firstMoment f C) = corner10 := by simp [g, hCf, hσC]
      have hg_1 : g 1 = corner11 := by rw [← hD_eq1]; simp [g, hDf, hσD]
      have hCf_lt1 : firstMoment f C < 1 := by linarith
      have hball := closedBall_of_eq_four_mul hg_slr (by linarith) le_rfl hCf_lt1 (by
        rw [hg_Cf, hg_1]; norm_num [norm_sq_eq_coords]; linarith)
      rw [hg_Cf, hg_1] at hball
      have hcov : Set.Icc (0 : ℝ) 1 ⊆
          Set.Icc 0 (firstMoment f C) ∪ Set.Icc (firstMoment f C) 1 := fun t ht ↦
        (le_total t (firstMoment f C)).imp (fun hle ↦ ⟨ht.1, hle⟩) (fun hge ↦ ⟨hge, ht.2⟩)
      have hmem0 : corner11 ∈ g '' Set.Icc 0 (firstMoment f C) := by
        refine mem_image_of_compl_subset hg_cont hg_surj isClosed_Icc
          (fun _ ht ↦ ⟨ht.1, ht.2.trans hCf_lt1.le⟩) hcov hball fun ε hε ↦ ?_
        let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := by positivity
        have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
        have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
        refine ⟨pt (1 - δ) 1, ?_, ?_, ?_⟩
        · simp only [mem_unitSquare_iff, pt_apply_zero, pt_apply_one, Set.mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, ⟨zero_le_one, le_rfl⟩⟩
        · rw [mem_closedBall_midpoint_iff]; norm_num [norm_sq_eq_coords]; nlinarith
        · rw [← sq_lt_sq₀ dist_nonneg hε.le, corner11_def, dist_sq_pt]; nlinarith
      rcases hmem0 with ⟨t, ht, hgt⟩
      have hft : f t = D := σ.injective (by simpa [g, hσD] using hgt)
      have hle := firstMoment_le_of_eq ⟨ht.1, ht.2.trans hCf_lt1.le⟩ hft
      linarith [ht.2]
  obtain ⟨σ, _, hσA, _, _, hσD, _, _⟩ :=
    exists_unitSquare_isometry_corners hverts hAB_sq hBC_sq hCD_sq
  have hAD_sq : ‖A - D‖ ^ 2 = 1 := by
    have hdist : ‖σ A - σ D‖ = ‖A - D‖ := by rw [← dist_eq_norm, ← dist_eq_norm, σ.dist_eq]
    rw [← hdist, hσA, hσD]; norm_num [norm_sq_eq_coords]
  exact ⟨norm_eq_one_of_sq_eq_one hAB_sq, norm_eq_one_of_sq_eq_one hBC_sq,
    norm_eq_one_of_sq_eq_one hCD_sq, norm_eq_one_of_sq_eq_one hAD_sq⟩

private theorem circulate_moments_lt_std {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed_or_lt : f 0 ≠ f 1 ∨ squareLinearRatio f < 4)
    (hord : firstMoment f corner00 < firstMoment f corner01 ∧
      firstMoment f corner01 < firstMoment f corner11 ∧
      firstMoment f corner11 < firstMoment f corner10)
    (hslr : squareLinearRatio f ≤ 4) :
    lastMoment f corner00 < firstMoment f corner01 ∧
      firstMoment f corner01 ≤ lastMoment f corner01 ∧
      lastMoment f corner01 < firstMoment f corner11 ∧
      firstMoment f corner11 ≤ lastMoment f corner11 ∧
      lastMoment f corner11 < firstMoment f corner10 := by
  obtain ⟨hAB_ne, hAC_ne, hAD_ne, hBC_ne, hBD_ne, hCD_ne⟩ := corners_ne
  obtain ⟨hAB_lt, hBC_lt, hCD_lt⟩ := hord
  have hA_im := mem_image_of_mem_vertices hsurj (by simp : corner00 ∈ unitSquareVertices)
  have hB_im := mem_image_of_mem_vertices hsurj (by simp : corner01 ∈ unitSquareVertices)
  have hC_im := mem_image_of_mem_vertices hsurj (by simp : corner11 ∈ unitSquareVertices)
  have hD_im := mem_image_of_mem_vertices hsurj (by simp : corner10 ∈ unitSquareVertices)
  have h0A := (firstMoment_mem_Icc hf hA_im).1; have hD1 := (firstMoment_mem_Icc hf hD_im).2
  have hAl1 := (lastMoment_mem_Icc hf hA_im).2; have hBl1 := (lastMoment_mem_Icc hf hB_im).2
  have hCl1 := (lastMoment_mem_Icc hf hC_im).2
  have hAf := apply_firstMoment hf hA_im; have hBf := apply_firstMoment hf hB_im
  have hCf := apply_firstMoment hf hC_im; have hDf := apply_firstMoment hf hD_im
  have hAl := apply_lastMoment hf hA_im; have hBl := apply_lastMoment hf hB_im
  have hCl := apply_lastMoment hf hC_im
  have hAl_lt_Bf : lastMoment f corner00 < firstMoment f corner01 := by
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hB_im hA_im hAB_ne.symm) with h | h
    · exfalso
      rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hC_im hA_im hAC_ne.symm) with
        hCA | hAC'
      · rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hD_im hA_im hAD_ne.symm) with
          hDA | hAD'
        · rcases hunclosed_or_lt with hunclosed | hlt
          · have l1 := link_sq_le_four hslr h0A (by linarith) hAB_lt
            have l2 := link_sq_le_four hslr (by linarith) (by linarith) hBC_lt
            have l3 := link_sq_le_four hslr (by linarith) (by linarith) hCD_lt
            have l4 := link_sq_le_four hslr (by linarith) hAl1 hDA
            rw [hAf, hBf] at l1; rw [hBf, hCf] at l2; rw [hCf, hDf] at l3; rw [hDf, hAl] at l4
            norm_num [norm_sq_eq_coords] at l1 l2 l3 l4
            exact hunclosed (by
              rw [← (by linarith : firstMoment f corner00 = 0),
                ← (by linarith : lastMoment f corner00 = 1), hAf, hAl])
          · let κ : ℝ := (squareLinearRatio f).toReal
            have hκ_nn : 0 ≤ κ := ENNReal.toReal_nonneg
            have hκ_eq : ENNReal.ofReal κ = squareLinearRatio f :=
              ENNReal.ofReal_toReal (ne_top_of_lt hlt)
            have hκ_lt : κ < 4 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp
              (by rw [hκ_eq]; simpa using hlt)
            have hbound := (squareLinearRatio_le_ofReal_iff hκ_nn).mp (le_of_eq hκ_eq.symm)
            have l1 := hbound ⟨h0A, by linarith⟩ ⟨by linarith, by linarith⟩ hAB_lt
            have l2 := hbound ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hBC_lt
            have l3 := hbound ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hCD_lt
            have l4 := hbound ⟨by linarith, by linarith⟩ ⟨by linarith, hAl1⟩ hDA
            rw [hAf, hBf] at l1; rw [hBf, hCf] at l2; rw [hCf, hDf] at l3; rw [hDf, hAl] at l4
            norm_num [norm_sq_eq_coords] at l1 l2 l3 l4
            have hle1 : κ * (lastMoment f corner00 - firstMoment f corner00) ≤ κ * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) hκ_nn
            linarith
        · have hc := chain5_le_four hslr h0A hAB_lt hBC_lt hCA hAD' hD1
          rw [hAf, hBf, hCf, hAl, hDf] at hc; norm_num [norm_sq_eq_coords] at hc
      · have hc := chain5_le_four hslr h0A hAB_lt h hAC' hCD_lt hD1
        rw [hAf, hBf, hAl, hCf, hDf] at hc; norm_num [norm_sq_eq_coords] at hc
    · exact h
  have hBl_lt_Cf : lastMoment f corner01 < firstMoment f corner11 := by
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hC_im hB_im hBC_ne.symm) with h | h
    · exfalso
      rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hD_im hB_im hBD_ne.symm) with
        hDB | hBD'
      · have hc := chain5_le_four hslr h0A hAB_lt hBC_lt hCD_lt hDB hBl1
        rw [hAf, hBf, hCf, hDf, hBl] at hc; norm_num [norm_sq_eq_coords] at hc
      · have hc := chain5_le_four hslr h0A hAB_lt hBC_lt h hBD' hD1
        rw [hAf, hBf, hCf, hBl, hDf] at hc; norm_num [norm_sq_eq_coords] at hc
    · exact h
  have hCl_lt_Df : lastMoment f corner11 < firstMoment f corner10 := by
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hD_im hC_im hCD_ne.symm) with h | h
    · exfalso
      have l1 := link_sq_le_four hslr h0A (by linarith) hAB_lt
      have l2 := link_sq_le_four hslr (by linarith) (by linarith) hBC_lt
      have l3 := link_sq_le_four hslr (by linarith) (by linarith) hCD_lt
      have l4 := link_sq_le_four hslr (by linarith) hCl1 h
      rw [hAf, hBf] at l1; rw [hBf, hCf] at l2; rw [hCf, hDf] at l3; rw [hDf, hCl] at l4
      norm_num [norm_sq_eq_coords] at l1 l2 l3 l4
      have b1 := closedBall_of_eq_four_mul hslr h0A (by linarith) hAB_lt
        (by rw [hAf, hBf]; norm_num [norm_sq_eq_coords]; linarith)
      have b2 := closedBall_of_eq_four_mul hslr (by linarith) (by linarith) hBC_lt
        (by rw [hBf, hCf]; norm_num [norm_sq_eq_coords]; linarith)
      have b3 := closedBall_of_eq_four_mul hslr (by linarith) (by linarith) hCD_lt
        (by rw [hCf, hDf]; norm_num [norm_sq_eq_coords]; linarith)
      have b4 := closedBall_of_eq_four_mul hslr (by linarith) hCl1 h
        (by rw [hDf, hCl]; norm_num [norm_sq_eq_coords]; linarith)
      rw [hAf, hBf] at b1; rw [hBf, hCf] at b2; rw [hCf, hDf] at b3; rw [hDf, hCl] at b4
      have hp_mem : pt (1 / 2) 0 ∈ f '' Set.Icc (0 : ℝ) 1 := by
        rw [hsurj]; simp only [mem_unitSquare_iff, pt_apply_zero, pt_apply_one, Set.mem_Icc]
        norm_num
      rcases hp_mem with ⟨t, ht, hft⟩
      rcases le_total t (firstMoment f corner01) with ht1 | ht1
      · have hd := (mem_closedBall_midpoint_iff _ _ _).mp (b1 ⟨t, ⟨by linarith [ht.1], ht1⟩, hft⟩)
        norm_num [norm_sq_eq_coords] at hd
      · rcases le_total t (firstMoment f corner11) with ht2 | ht2
        · have hd := (mem_closedBall_midpoint_iff _ _ _).mp (b2 ⟨t, ⟨ht1, ht2⟩, hft⟩)
          norm_num [norm_sq_eq_coords] at hd
        · rcases le_total t (firstMoment f corner10) with ht3 | ht3
          · have hd := (mem_closedBall_midpoint_iff _ _ _).mp (b3 ⟨t, ⟨ht2, ht3⟩, hft⟩)
            norm_num [norm_sq_eq_coords] at hd
          · have hd := (mem_closedBall_midpoint_iff _ _ _).mp
              (b4 ⟨t, ⟨ht3, by linarith [ht.2]⟩, hft⟩)
            norm_num [norm_sq_eq_coords] at hd
    · exact h
  exact ⟨hAl_lt_Bf, firstMoment_le_lastMoment hB_im, hBl_lt_Cf, firstMoment_le_lastMoment hC_im,
    hCl_lt_Df⟩

/-- Unified inter-vertex moment separation: under `squareLinearRatio f ≤ 4` and either `f 0 ≠ f 1`
or `squareLinearRatio f < 4`, the first and last passage moments satisfy
`A^f < B_f ≤ B^f < C_f ≤ C^f < D_f`. -/
theorem circulate_moments_lt_of_unclosed_or_lt {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed_or_lt : f 0 ≠ f 1 ∨ squareLinearRatio f < 4)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    lastMoment f A < firstMoment f B ∧
      firstMoment f B ≤ lastMoment f B ∧
      lastMoment f B < firstMoment f C ∧
      firstMoment f C ≤ lastMoment f C ∧
      lastMoment f C < firstMoment f D := by
  obtain ⟨hAB1, hBC1, hCD1, _⟩ := circulate_adj_sides hf hsurj hverts hord hslr
  obtain ⟨σ, hσ_sq, hσA, hσB, hσC, hσD, _, _⟩ :=
    exists_unitSquare_isometry_corners hverts (by rw [hAB1]; norm_num)
      (by rw [hBC1]; norm_num) (by rw [hCD1]; norm_num)
  let g := σ ∘ f
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := continuousOn_isometry_comp σ hf
  have hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare :=
    image_isometry_comp_unitSquare σ hsurj hσ_sq
  have hg_slr : squareLinearRatio g ≤ 4 := by rwa [squareLinearRatio_isometry_comp]
  have hg_cond : g 0 ≠ g 1 ∨ squareLinearRatio g < 4 :=
    hunclosed_or_lt.imp (fun h h01 ↦ h (σ.injective h01))
      (fun h ↦ by rwa [squareLinearRatio_isometry_comp])
  have hg_ord : firstMoment g corner00 < firstMoment g corner01 ∧
      firstMoment g corner01 < firstMoment g corner11 ∧
      firstMoment g corner11 < firstMoment g corner10 := by
    simpa [g, ← hσA, ← hσB, ← hσC, ← hσD] using hord
  have hres := circulate_moments_lt_std hg_cont hg_surj hg_cond hg_ord hg_slr
  simpa [g, ← hσA, ← hσB, ← hσC, ← hσD] using hres

/-- For an unclosed Peano curve onto `unitSquare` with `A_f < B_f < C_f < D_f` and
`squareLinearRatio f ≤ 4`, the vertex passage moments satisfy
`A^f < B_f ≤ B^f < C_f ≤ C^f < D_f`. -/
theorem circulate_moments_lt {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed : f 0 ≠ f 1)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    lastMoment f A < firstMoment f B ∧
      firstMoment f B ≤ lastMoment f B ∧
      lastMoment f B < firstMoment f C ∧
      firstMoment f C ≤ lastMoment f C ∧
      lastMoment f C < firstMoment f D :=
  circulate_moments_lt_of_unclosed_or_lt hf hsurj (Or.inl hunclosed) hverts hord hslr

private theorem exists_bottomSide_point_std {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hmom : firstMoment f corner00 ≤ lastMoment f corner00 ∧
      lastMoment f corner00 < firstMoment f corner01 ∧
      firstMoment f corner01 ≤ lastMoment f corner01 ∧
      lastMoment f corner01 < firstMoment f corner11 ∧
      firstMoment f corner11 ≤ lastMoment f corner11 ∧
      lastMoment f corner11 < firstMoment f corner10)
    (hslr : squareLinearRatio f ≤ 4) :
    ∃ E ∈ bottomSide, E ≠ corner00 ∧ E ≠ corner10 ∧
      firstMoment f E < firstMoment f corner01 ∧
      lastMoment f corner11 < lastMoment f E := by
  obtain ⟨hAf_Al, hAl_Bf, hBf_Bl, hBl_Cf, hCf_Cl, hCl_Df⟩ := hmom
  have hAB_f : firstMoment f corner00 < firstMoment f corner01 := by linarith
  have hAC_f : firstMoment f corner00 < firstMoment f corner11 := by linarith
  have hBC_f : firstMoment f corner01 < firstMoment f corner11 := by linarith
  have hBD_f : firstMoment f corner01 < firstMoment f corner10 := by linarith
  have hCD_f : firstMoment f corner11 < firstMoment f corner10 := by linarith
  have hfront_sub : frontier unitSquare ⊆ unitSquare :=
    frontier_subset_iff_isClosed.mpr isClosed_unitSquare
  obtain ⟨E, hE_front, F, hF_front, hEF_sum, hEf_Ff, hFf_El⟩ :=
    exists_unitSquare_antipode_between_moments hf hsurj
  have hE_im : E ∈ f '' Set.Icc (0 : ℝ) 1 := by rw [hsurj]; exact hfront_sub hE_front
  have hF_im : F ∈ f '' Set.Icc (0 : ℝ) 1 := by rw [hsurj]; exact hfront_sub hF_front
  have hA_im := mem_image_of_mem_vertices hsurj (by simp : corner00 ∈ unitSquareVertices)
  have hB_im := mem_image_of_mem_vertices hsurj (by simp : corner01 ∈ unitSquareVertices)
  have hC_im := mem_image_of_mem_vertices hsurj (by simp : corner11 ∈ unitSquareVertices)
  have hD_im := mem_image_of_mem_vertices hsurj (by simp : corner10 ∈ unitSquareVertices)
  have h0A := (firstMoment_mem_Icc hf hA_im).1; have h0E := (firstMoment_mem_Icc hf hE_im).1
  have hD1 := (firstMoment_mem_Icc hf hD_im).2; have hEl1 := (lastMoment_mem_Icc hf hE_im).2
  have hAf := apply_firstMoment hf hA_im; have hBf := apply_firstMoment hf hB_im
  have hCf := apply_firstMoment hf hC_im; have hDf := apply_firstMoment hf hD_im
  have hCl := apply_lastMoment hf hC_im; have hEf := apply_firstMoment hf hE_im
  have hEl := apply_lastMoment hf hE_im; have hFf := apply_firstMoment hf hF_im
  have hF_coords : F = pt (1 - E 0) (1 - E 1) := plane_ext
    (by have h0 := congr_arg (· 0) hEF_sum; simp only [PiLp.add_apply, pt_apply_zero] at h0 ⊢
        linarith)
    (by have h1 := congr_arg (· 1) hEF_sum; simp only [PiLp.add_apply, pt_apply_one] at h1 ⊢
        linarith)
  have hE_ne_A : E ≠ corner00 := by
    rintro rfl; rw [(by rw [hF_coords]; apply plane_ext <;> norm_num : F = corner11)] at hFf_El
    linarith
  have hE_ne_B : E ≠ corner01 := by
    rintro rfl; rw [(by rw [hF_coords]; apply plane_ext <;> norm_num : F = corner10)] at hFf_El
    linarith
  have hE_ne_C : E ≠ corner11 := by
    rintro rfl; rw [(by rw [hF_coords]; apply plane_ext <;> norm_num : F = corner00)] at hEf_Ff
    linarith
  have hE_ne_D : E ≠ corner10 := by
    rintro rfl; rw [(by rw [hF_coords]; apply plane_ext <;> norm_num : F = corner01)] at hEf_Ff
    linarith
  have hF_ne_B : F ≠ corner01 := fun hFB ↦ hE_ne_D <| plane_ext
    (by have h0 := congr_arg (· 0) hEF_sum; rw [hFB] at h0; simp at h0 ⊢; linarith)
    (by have h1 := congr_arg (· 1) hEF_sum; rw [hFB] at h1; simp at h1 ⊢; linarith)
  have hF_ne_C : F ≠ corner11 := fun hFC ↦ hE_ne_A <| plane_ext
    (by have h0 := congr_arg (· 0) hEF_sum; rw [hFC] at h0; simp at h0 ⊢; linarith)
    (by have h1 := congr_arg (· 1) hEF_sum; rw [hFC] at h1; simp at h1 ⊢; linarith)
  have hnot_left : E ∉ leftSide := by
    intro hE_side; rw [mem_leftSide_iff, mem_unitSquare_iff] at hE_side
    obtain ⟨hE_sq, hE0⟩ := hE_side
    let t : ℝ := E 1
    have hE_pt : E = pt 0 t := by apply plane_ext <;> simp [t, hE0]
    have hF_pt : F = pt 1 (1 - t) := by apply plane_ext <;> simp [hF_coords, t, hE0]
    have ht0 : 0 < t := lt_of_le_of_ne hE_sq.2.1 fun h ↦
      hE_ne_A (by rw [hE_pt, ← h, corner00_def])
    have ht1 : t < 1 := lt_of_le_of_ne hE_sq.2.2 fun h ↦
      hE_ne_B (by rw [hE_pt, h, corner01_def])
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hC_im hE_im hE_ne_C.symm) with
      hCE | hEC
    · rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hD_im hE_im hE_ne_D.symm) with
        hDE | hED
      · have hc := chain4_le_four hslr h0A hAB_f hBD_f hDE hEl1
        rw [hAf, hBf, hDf, hEl, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, ht0]
      · have hc := chain4_le_four hslr h0A hAC_f hCE hED hD1
        rw [hAf, hCf, hEl, hDf, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, ht0, sq_nonneg (1 - t)]
    · have hc := chain5_le_four hslr h0E hEf_Ff hFf_El hEC hCD_f hD1
      rw [hEf, hFf, hEl, hCf, hDf, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, ht1, sq_nonneg (1 - 2 * t)]
  have hnot_top : E ∉ topSide := by
    intro hE_side; rw [mem_topSide_iff, mem_unitSquare_iff] at hE_side
    obtain ⟨hE_sq, hE1⟩ := hE_side
    let t : ℝ := E 0
    have hE_pt : E = pt t 1 := by apply plane_ext <;> simp [t, hE1]
    have hF_pt : F = pt (1 - t) 0 := by apply plane_ext <;> simp [hF_coords, t, hE1]
    have ht1 : t < 1 := lt_of_le_of_ne hE_sq.1.2 fun h ↦
      hE_ne_C (by rw [hE_pt, h, corner11_def])
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hD_im hE_im hE_ne_D.symm) with
      hDE | hED
    · have hc := chain4_le_four hslr h0A hAB_f hBD_f hDE hEl1
      rw [hAf, hBf, hDf, hEl, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, ht1]
    · rcases lt_or_gt_of_ne (firstMoment_ne_of_ne hf hF_im hB_im hF_ne_B) with hFB | hBF
      · have hc := chain4_le_four hslr h0E hEf_Ff hFB hBD_f hD1
        rw [hEf, hFf, hBf, hDf, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, ht1, sq_nonneg (1 - 2 * t)]
      · have hc := chain5_le_four hslr h0A hAB_f hBF hFf_El hED hD1
        rw [hAf, hBf, hFf, hEl, hDf, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, ht1, sq_nonneg (2 * t - 1)]
  have hnot_right : E ∉ rightSide := by
    intro hE_side; rw [mem_rightSide_iff, mem_unitSquare_iff] at hE_side
    obtain ⟨hE_sq, hE0⟩ := hE_side
    let s : ℝ := E 1
    have hE_pt : E = pt 1 s := by apply plane_ext <;> simp [s, hE0]
    have hF_pt : F = pt 0 (1 - s) := by apply plane_ext <;> simp [hF_coords, s, hE0]
    have hs0 : 0 < s := lt_of_le_of_ne hE_sq.2.1 fun h ↦
      hE_ne_D (by rw [hE_pt, ← h, corner10_def])
    rcases lt_or_gt_of_ne (firstMoment_ne_of_ne hf hE_im hA_im hE_ne_A) with hEA | hAE
    · have hc := chain4_le_four hslr h0E hEA hAB_f hBD_f hD1
      rw [hEf, hAf, hBf, hDf, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, hs0]
    · rcases lt_or_gt_of_ne (firstMoment_ne_of_ne hf hF_im hC_im hF_ne_C) with hFC | hCF
      · have hc := chain5_le_four hslr h0A hAE hEf_Ff hFC hCD_f hD1
        rw [hAf, hEf, hFf, hCf, hDf, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, hs0, sq_nonneg (1 - 2 * s)]
      · have hc := chain4_le_four hslr h0A hAC_f hCF hFf_El hEl1
        rw [hAf, hCf, hFf, hEl, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, hs0, sq_nonneg (2 * s - 1)]
  have hE_bot : E ∈ bottomSide := by
    rw [frontier_unitSquare] at hE_front
    rcases hE_front with (((h | h) | h) | h)
    · exact h
    · exact False.elim (hnot_top h)
    · exact False.elim (hnot_left h)
    · exact False.elim (hnot_right h)
  have hE_bot' := hE_bot; rw [mem_bottomSide_iff, mem_unitSquare_iff] at hE_bot'
  obtain ⟨hE_sq, hE1⟩ := hE_bot'
  let x : ℝ := E 0
  have hE_pt : E = pt x 0 := by apply plane_ext <;> simp [x, hE1]
  have hF_pt : F = pt (1 - x) 1 := by apply plane_ext <;> simp [hF_coords, x, hE1]
  have hx0 : 0 < x := lt_of_le_of_ne hE_sq.1.1 fun h ↦
    hE_ne_A (by rw [hE_pt, ← h, corner00_def])
  have hEf_lt_Bf : firstMoment f E < firstMoment f corner01 := by
    rcases lt_or_gt_of_ne (firstMoment_ne_of_ne hf hE_im hB_im hE_ne_B) with h | h
    · exact h
    · exfalso
      have hc := chain5_le_four hslr h0A hAB_f h hEf_Ff hFf_El hEl1
      rw [hAf, hBf, hEf, hFf, hEl, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, hx0, sq_nonneg (1 - 2 * x)]
  have hCl_lt_El : lastMoment f corner11 < lastMoment f E := by
    rcases lt_or_gt_of_ne (lastMoment_ne_of_ne hf hC_im hE_im hE_ne_C.symm) with h | h
    · exact h
    · exfalso
      rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hf hB_im hE_im hE_ne_B.symm) with
        hBE | hEB
      · have hc := chain5_le_four hslr h0E hEf_lt_Bf hBE h hCl_Df hD1
        rw [hEf, hBf, hEl, hCl, hDf, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, hx0, sq_nonneg (1 - x)]
      · have hc := chain6_le_four hslr h0E hEf_Ff hFf_El hEB hBC_f hCD_f hD1
        rw [hEf, hFf, hEl, hBf, hCf, hDf, hE_pt, hF_pt] at hc; norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x, sq_nonneg (1 - 2 * x)]
  exact ⟨E, hE_bot, hE_ne_A, hE_ne_D, hEf_lt_Bf, hCl_lt_El⟩

private theorem std_reduction_of_verts {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed_or_lt : f 0 ≠ f 1 ∨ squareLinearRatio f < 4)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧ firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    ∃ σ : Plane ≃ᵢ Plane, ∃ E' : Plane,
      let g := σ ∘ f
      σ '' unitSquare = unitSquare ∧
        σ A = corner00 ∧ σ B = corner01 ∧ σ C = corner11 ∧ σ D = corner10 ∧
        σ '' convexHull ℝ ({A, D} : Set Plane) = bottomSide ∧
        (∀ p q : Plane, AreOppositeSides (σ p) (σ q) ↔ AreOppositeSides p q) ∧
        ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧ g '' Set.Icc (0 : ℝ) 1 = unitSquare ∧
        squareLinearRatio g = squareLinearRatio f ∧
        firstMoment g corner00 ≤ lastMoment g corner00 ∧
        lastMoment g corner00 < firstMoment g corner01 ∧
        firstMoment g corner01 ≤ lastMoment g corner01 ∧
        lastMoment g corner01 < firstMoment g corner11 ∧
        firstMoment g corner11 ≤ lastMoment g corner11 ∧
        lastMoment g corner11 < firstMoment g corner10 ∧
        E' ∈ bottomSide ∧ E' ≠ corner00 ∧ E' ≠ corner10 ∧
        firstMoment g E' < firstMoment g corner01 ∧ lastMoment g corner11 < lastMoment g E' := by
  obtain ⟨hAB1, hBC1, hCD1, _⟩ := circulate_adj_sides hf hsurj hverts hord hslr
  obtain ⟨σ, hσ_sq, hσA, hσB, hσC, hσD, hσ_hull, hσ_opp⟩ :=
    exists_unitSquare_isometry_corners hverts (by rw [hAB1]; norm_num)
      (by rw [hBC1]; norm_num) (by rw [hCD1]; norm_num)
  let g := σ ∘ f
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := continuousOn_isometry_comp σ hf
  have hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare :=
    image_isometry_comp_unitSquare σ hsurj hσ_sq
  have hg_slr_eq : squareLinearRatio g = squareLinearRatio f := squareLinearRatio_isometry_comp σ f
  have hmoms := circulate_moments_lt_of_unclosed_or_lt hf hsurj hunclosed_or_lt hverts hord hslr
  have h00_le : firstMoment g corner00 ≤ lastMoment g corner00 :=
    firstMoment_le_lastMoment (mem_image_of_mem_vertices hg_surj (by simp))
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ :
      lastMoment g corner00 < firstMoment g corner01 ∧
        firstMoment g corner01 ≤ lastMoment g corner01 ∧
        lastMoment g corner01 < firstMoment g corner11 ∧
        firstMoment g corner11 ≤ lastMoment g corner11 ∧
        lastMoment g corner11 < firstMoment g corner10 := by
    simpa [g, ← hσA, ← hσB, ← hσC, ← hσD] using hmoms
  obtain ⟨E', hE'_bot, hE'00, hE'10, hE'B, hCE'⟩ := exists_bottomSide_point_std hg_cont hg_surj
    ⟨h00_le, hm1, hm2, hm3, hm4, hm5⟩ (hg_slr_eq.trans_le hslr)
  exact ⟨σ, E', hσ_sq, hσA, hσB, hσC, hσD, hσ_hull, hσ_opp, hg_cont, hg_surj, hg_slr_eq, h00_le,
    hm1, hm2, hm3, hm4, hm5, hE'_bot, hE'00, hE'10, hE'B, hCE'⟩

/-- Unified existence of a doubly traversed point on side `AD`: under `squareLinearRatio f ≤ 4` and
either `f 0 ≠ f 1` or `squareLinearRatio f < 4`, there exists an interior point `E` of the segment
`[A, D]` visited before `B_f` and again after `C^f`. -/
theorem circulate_exists_sideAD_point_of_unclosed_or_lt {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed_or_lt : f 0 ≠ f 1 ∨ squareLinearRatio f < 4)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    ∃ E ∈ convexHull ℝ ({A, D} : Set Plane),
      E ≠ A ∧ E ≠ D ∧ firstMoment f E < firstMoment f B ∧ lastMoment f C < lastMoment f E := by
  obtain ⟨σ, E', _, hσA, hσB, hσC, hσD, hσ_hull, _, _, _, _, _, _, _, _, _, _, hE'_bot, hE'_ne00,
    hE'_ne10, hE'_Bf, hCl_E'⟩ :=
    std_reduction_of_verts hf hsurj hunclosed_or_lt hverts hord hslr
  rw [← hσ_hull] at hE'_bot
  rcases hE'_bot with ⟨E, hE_hull, rfl⟩
  refine ⟨E, hE_hull, fun hEA ↦ hE'_ne00 (by rw [hEA, hσA]),
    fun hED ↦ hE'_ne10 (by rw [hED, hσD]), ?_, ?_⟩
  · simpa [← hσB] using hE'_Bf
  · simpa [← hσC] using hCl_E'

/-- For an unclosed Peano curve onto `unitSquare` with `A_f < B_f < C_f < D_f` and
`squareLinearRatio f ≤ 4`, there exists an interior point `E` of side `AD` visited before `B_f` and
again after `C^f`. -/
theorem circulate_exists_sideAD_point {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed : f 0 ≠ f 1)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    ∃ E ∈ convexHull ℝ ({A, D} : Set Plane),
      E ≠ A ∧ E ≠ D ∧ firstMoment f E < firstMoment f B ∧ lastMoment f C < lastMoment f E :=
  circulate_exists_sideAD_point_of_unclosed_or_lt hf hsurj (Or.inl hunclosed) hverts hord hslr

/-- Full vertex-circulation structure for an unclosed unit-square Peano curve with
`A_f < B_f < C_f < D_f` and `squareLinearRatio f ≤ 4`: adjacent side lengths equal `1`, passage
moments satisfy `A^f < B_f ≤ B^f < C_f ≤ C^f < D_f`, and side `AD` contains an interior point `E`
with `E_f < B_f` and `C^f < E^f`. -/
theorem circulate {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hunclosed : f 0 ≠ f 1)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hslr : squareLinearRatio f ≤ 4) :
    (‖A - B‖ = 1 ∧ ‖B - C‖ = 1 ∧ ‖C - D‖ = 1 ∧ ‖A - D‖ = 1) ∧
      (lastMoment f A < firstMoment f B ∧
        firstMoment f B ≤ lastMoment f B ∧
        lastMoment f B < firstMoment f C ∧
        firstMoment f C ≤ lastMoment f C ∧
        lastMoment f C < firstMoment f D) ∧
      ∃ E ∈ convexHull ℝ ({A, D} : Set Plane),
        E ≠ A ∧ E ≠ D ∧ firstMoment f E < firstMoment f B ∧ lastMoment f C < lastMoment f E :=
  ⟨circulate_adj_sides hf hsurj hverts hord hslr,
    circulate_moments_lt hf hsurj hunclosed hverts hord hslr,
    circulate_exists_sideAD_point hf hsurj hunclosed hverts hord hslr⟩

/-- Full vertex-circulation structure for any (closed or unclosed) unit-square Peano curve with
`A_f < B_f < C_f < D_f` and `squareLinearRatio f < 4`. -/
theorem circulate_of_lt_four {f : ℝ → Plane} {A B C D : Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hverts : ({A, B, C, D} : Finset Plane) = unitSquareVertices)
    (hord : firstMoment f A < firstMoment f B ∧
      firstMoment f B < firstMoment f C ∧
      firstMoment f C < firstMoment f D)
    (hlt : squareLinearRatio f < 4) :
    (‖A - B‖ = 1 ∧ ‖B - C‖ = 1 ∧ ‖C - D‖ = 1 ∧ ‖A - D‖ = 1) ∧
      (lastMoment f A < firstMoment f B ∧
        firstMoment f B ≤ lastMoment f B ∧
        lastMoment f B < firstMoment f C ∧
        firstMoment f C ≤ lastMoment f C ∧
        lastMoment f C < firstMoment f D) ∧
      ∃ E ∈ convexHull ℝ ({A, D} : Set Plane),
        E ≠ A ∧ E ≠ D ∧ firstMoment f E < firstMoment f B ∧ lastMoment f C < lastMoment f E :=
  ⟨circulate_adj_sides hf hsurj hverts hord hlt.le,
    circulate_moments_lt_of_unclosed_or_lt hf hsurj (Or.inr hlt) hverts hord hlt.le,
    circulate_exists_sideAD_point_of_unclosed_or_lt hf hsurj (Or.inr hlt) hverts hord hlt.le⟩

/-- Standard-coordinate dihedral reduction for unit-square Peano curves with
`squareLinearRatio f < 4`: there exist an isometric copy `g` of `f` onto `unitSquare` and an
interior point `E` of `bottomSide` such that the four standard corners are visited in separated
order `(0,0) → (0,1) → (1,1) → (1,0)` and `E` is visited before `(0, 1)` and again after
`(1, 1)`. -/
theorem exists_standard_peano_reduction {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hlt : squareLinearRatio f < 4) :
    ∃ g : ℝ → Plane, ∃ E : Plane,
      ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
        g '' Set.Icc (0 : ℝ) 1 = unitSquare ∧
        squareLinearRatio g = squareLinearRatio f ∧
        firstMoment g corner00 ≤ lastMoment g corner00 ∧
        lastMoment g corner00 < firstMoment g corner01 ∧
        firstMoment g corner01 ≤ lastMoment g corner01 ∧
        lastMoment g corner01 < firstMoment g corner11 ∧
        firstMoment g corner11 ≤ lastMoment g corner11 ∧
        lastMoment g corner11 < firstMoment g corner10 ∧
        E ∈ bottomSide ∧ E ≠ corner00 ∧ E ≠ corner10 ∧
        firstMoment g E < firstMoment g corner01 ∧
        lastMoment g corner11 < lastMoment g E := by
  obtain ⟨A, B, C, D, hverts, hord⟩ := exists_ordered_unitSquareVertices hf hsurj
  obtain ⟨σ, E, _, _, _, _, _, _, _, rest⟩ :=
    std_reduction_of_verts hf hsurj (Or.inr hlt) hverts hord hlt.le
  exact ⟨σ ∘ f, E, rest⟩

/-! ### Opposite-sides endpoint lower bound (`4 < squareLinearRatio f`) -/

/-- If a continuous curve maps `[0, 1]` onto `unitSquare` and carries `0` and `1` to opposite
sides of `unitSquare`, then its square-linear ratio is strictly greater than `4`. -/
theorem four_lt_squareLinearRatio_of_areOppositeSides {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hopp : AreOppositeSides (f 0) (f 1)) :
    4 < squareLinearRatio f := by
  by_contra! hslr
  have hunclosed : f 0 ≠ f 1 := fun h01 ↦ by
    have hge := norm_sq_ge_one_of_areOppositeSides hopp
    rw [h01, sub_self, norm_zero] at hge; norm_num at hge
  obtain ⟨A₀, B₀, C₀, D₀, hverts, hord⟩ := exists_ordered_unitSquareVertices hf hsurj
  obtain ⟨σ, O, _, _, _, _, _, _, hσ_opp, hg_cont, hg_surj, hg_slr_eq, h0A_le, hAl_Bf, hBf_Bl,
    hBl_Cf, hCf_Cl, hCl_Df, hO_bot, hO_ne_A, hO_ne_D, hOf_Bf, hCl_Ol⟩ :=
    std_reduction_of_verts hf hsurj (Or.inl hunclosed) hverts hord hslr
  set g := σ ∘ f
  have hg_slr : squareLinearRatio g ≤ 4 := hg_slr_eq.trans_le hslr
  have hg_opp : AreOppositeSides (g 0) (g 1) := (hσ_opp (f 0) (f 1)).mpr hopp
  have hAB_g : firstMoment g corner00 < firstMoment g corner01 := by linarith
  have hBC_g : firstMoment g corner01 < firstMoment g corner11 := by linarith
  have hCD_g : firstMoment g corner11 < firstMoment g corner10 := by linarith
  have hA_im := mem_image_of_mem_vertices hg_surj (by simp : corner00 ∈ unitSquareVertices)
  have hB_im := mem_image_of_mem_vertices hg_surj (by simp : corner01 ∈ unitSquareVertices)
  have hC_im := mem_image_of_mem_vertices hg_surj (by simp : corner11 ∈ unitSquareVertices)
  have hD_im := mem_image_of_mem_vertices hg_surj (by simp : corner10 ∈ unitSquareVertices)
  rw [mem_bottomSide_iff] at hO_bot; obtain ⟨hO_sq, hO1⟩ := hO_bot
  have hO_im : O ∈ g '' Set.Icc (0 : ℝ) 1 := by rw [hg_surj]; exact hO_sq
  rw [mem_unitSquare_iff] at hO_sq; let x : ℝ := O 0
  have hO_pt : O = pt x 0 := by apply plane_ext <;> simp [x, hO1]
  have hx0 : 0 < x := lt_of_le_of_ne hO_sq.1.1 fun h ↦ hO_ne_A (by rw [hO_pt, ← h, corner00_def])
  have hx1 : x < 1 := lt_of_le_of_ne hO_sq.1.2 fun h ↦ hO_ne_D (by rw [hO_pt, h, corner10_def])
  have h0A := (firstMoment_mem_Icc hg_cont hA_im).1
  have h0O := (firstMoment_mem_Icc hg_cont hO_im).1
  have hD1 := (firstMoment_mem_Icc hg_cont hD_im).2
  have hOl1 := (lastMoment_mem_Icc hg_cont hO_im).2
  have hCf_Ol : firstMoment g corner11 < lastMoment g O := by linarith
  have hAg := apply_firstMoment hg_cont hA_im; have hBg := apply_firstMoment hg_cont hB_im
  have hCg := apply_firstMoment hg_cont hC_im; have hDg := apply_firstMoment hg_cont hD_im
  have hOg := apply_firstMoment hg_cont hO_im; have hOl := apply_lastMoment hg_cont hO_im
  let S := g 0; let E_end := g 1
  rcases (areOppositeSides_def _ _).mp hg_opp with ⟨hS, hE⟩ | ⟨hS, hE⟩ | ⟨hS, hE⟩ | ⟨hS, hE⟩
  · -- Impossible case 1: `S ∈ bottomSide` and `E_end ∈ topSide`
    rw [mem_topSide_iff] at hE
    have hE_pt : E_end = pt (E_end 0) 1 := by apply plane_ext <;> simp [E_end, hE.2]
    have hDf_lt1 : firstMoment g corner10 < 1 := lt_of_le_of_ne hD1 fun h1 ↦ by
      have hED : E_end = corner10 := by change g 1 = corner10; rw [← h1, hDg]
      have := congr_arg (fun p : Plane ↦ p 1) hED; rw [hE.2] at this; norm_num at this
    rcases lt_or_gt_of_ne (firstMoment_ne_of_ne hg_cont hO_im hA_im hO_ne_A) with hOA | hAO
    · have hc := chain6_le_four hg_slr h0O hOA hAB_g hBC_g hCD_g hDf_lt1 le_rfl
      rw [hOg, hAg, hBg, hCg, hDg] at hc
      change ‖corner00 - O‖ ^ 2 + ‖corner01 - corner00‖ ^ 2 + ‖corner11 - corner01‖ ^ 2 +
        ‖corner10 - corner11‖ ^ 2 + ‖E_end - corner10‖ ^ 2 ≤ 4 at hc
      rw [hO_pt, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, hx0, sq_nonneg (E_end 0 - 1)]
    · have hc := chain6_le_four hg_slr h0A hAO hOf_Bf hBC_g hCD_g hDf_lt1 le_rfl
      rw [hAg, hOg, hBg, hCg, hDg] at hc
      change ‖O - corner00‖ ^ 2 + ‖corner01 - O‖ ^ 2 + ‖corner11 - corner01‖ ^ 2 +
        ‖corner10 - corner11‖ ^ 2 + ‖E_end - corner10‖ ^ 2 ≤ 4 at hc
      rw [hO_pt, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, hx0, sq_nonneg (E_end 0 - 1)]
  · -- Impossible case 2: `S ∈ topSide` and `E_end ∈ bottomSide`
    rw [mem_topSide_iff] at hS
    have hS_pt : S = pt (S 0) 1 := by apply plane_ext <;> simp [S, hS.2]
    have h0_lt_Af : 0 < firstMoment g corner00 := lt_of_le_of_ne h0A fun h0 ↦ by
      have hSA : S = corner00 := by change g 0 = corner00; rw [h0, hAg]
      have := congr_arg (fun p : Plane ↦ p 1) hSA; rw [hS.2] at this; norm_num at this
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hg_cont hD_im hO_im hO_ne_D.symm) with
      hDO | hOD
    · have hc := chain6_le_four hg_slr le_rfl h0_lt_Af hAB_g hBC_g hCD_g hDO hOl1
      rw [hAg, hBg, hCg, hDg, hOl] at hc
      change ‖corner00 - S‖ ^ 2 + ‖corner01 - corner00‖ ^ 2 + ‖corner11 - corner01‖ ^ 2 +
        ‖corner10 - corner11‖ ^ 2 + ‖O - corner10‖ ^ 2 ≤ 4 at hc
      rw [hO_pt, hS_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, hx1, sq_nonneg (S 0)]
    · have hc := chain6_le_four hg_slr le_rfl h0_lt_Af hAB_g hBC_g hCf_Ol hOD hD1
      rw [hAg, hBg, hCg, hOl, hDg] at hc
      change ‖corner00 - S‖ ^ 2 + ‖corner01 - corner00‖ ^ 2 + ‖corner11 - corner01‖ ^ 2 +
        ‖O - corner11‖ ^ 2 + ‖corner10 - O‖ ^ 2 ≤ 4 at hc
      rw [hO_pt, hS_pt] at hc; norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, hx1, sq_nonneg (S 0)]
  · -- Main case: `S ∈ leftSide` and `E_end ∈ rightSide`
    rw [mem_leftSide_iff] at hS; rw [mem_rightSide_iff] at hE
    let yS : ℝ := S 1
    let yE : ℝ := E_end 1
    have hS_pt : S = pt 0 yS := by apply plane_ext <;> simp [S, yS, hS.2]
    have hE_pt : E_end = pt 1 yE := by apply plane_ext <;> simp [E_end, yE, hE.2]
    have hOl_lt1 : lastMoment g O < 1 := lt_of_le_of_ne hOl1 fun h1 ↦ by
      have hOE : O = E_end := by change O = g 1; rw [← h1, hOl]
      have := congr_arg (fun p : Plane ↦ p 0) hOE
      rw [hO_pt, hE_pt] at this; simp only [pt_apply_zero] at this; linarith
    have hleft_bound : yS ^ 2 + 2 * x ^ 2 + 1 ≤ 4 * firstMoment g corner01 := by
      by_cases hyS : yS = 0
      · have hSA : g 0 = corner00 := by change S = corner00; rw [hS_pt, hyS, corner00_def]
        have hAf0 : firstMoment g corner00 = 0 :=
          le_antisymm (firstMoment_le_of_eq ⟨le_rfl, zero_le_one⟩ hSA) h0A
        have h0_lt_Of : 0 < firstMoment g O := lt_of_le_of_ne h0O fun h0 ↦
          hO_ne_A (by rw [← hAg, ← hOg, ← h0, hAf0])
        have l1 := link_sq_le_four hg_slr le_rfl (by linarith) h0_lt_Of
        have l2 := link_sq_le_four hg_slr h0O (by linarith) hOf_Bf
        have h12 : ‖O - corner00‖ ^ 2 + ‖corner01 - O‖ ^ 2 ≤ 4 * firstMoment g corner01 := by
          rw [hSA, hOg] at l1; rw [hOg, hBg] at l2; linarith only [l1, l2]
        rw [hO_pt] at h12; norm_num [norm_sq_eq_coords] at h12
        nlinarith only [hyS, h12]
      · have h0_lt_Af : 0 < firstMoment g corner00 := lt_of_le_of_ne h0A fun h0 ↦ hyS (by
          have hSA : S = corner00 := by change g 0 = corner00; rw [h0, hAg]
          have := congr_arg (fun p : Plane ↦ p 1) hSA; simpa [yS] using this)
        have h0_lt_Of : 0 < firstMoment g O := lt_of_le_of_ne h0O fun h0 ↦ by
          have hSO : S = O := by change g 0 = O; rw [h0, hOg]
          have := congr_arg (fun p : Plane ↦ p 0) hSO
          rw [hS.2, hO_pt] at this; simp only [pt_apply_zero] at this; linarith
        rcases lt_or_gt_of_ne (firstMoment_ne_of_ne hg_cont hO_im hA_im hO_ne_A) with hOA | hAO
        · have hc := chain4_le_four_sub hg_slr le_rfl h0_lt_Of hOA hAB_g (by linarith)
          rw [hOg, hAg, hBg] at hc
          change ‖O - S‖ ^ 2 + ‖corner00 - O‖ ^ 2 + ‖corner01 - corner00‖ ^ 2 ≤ _ at hc
          rw [hO_pt, hS_pt] at hc; norm_num [norm_sq_eq_coords] at hc; linarith only [hc]
        · have hc := chain4_le_four_sub hg_slr le_rfl h0_lt_Af hAO hOf_Bf (by linarith)
          rw [hAg, hOg, hBg] at hc
          change ‖corner00 - S‖ ^ 2 + ‖O - corner00‖ ^ 2 + ‖corner01 - O‖ ^ 2 ≤ _ at hc
          rw [hO_pt, hS_pt] at hc; norm_num [norm_sq_eq_coords] at hc; linarith only [hc]
    have hmid_bound : 1 ≤ 4 * (firstMoment g corner11 - firstMoment g corner01) := by
      have l := link_sq_le_four hg_slr (by linarith) (by linarith) hBC_g
      rw [hBg, hCg] at l; norm_num [norm_sq_eq_coords] at l; exact l
    have hright_bound : 1 + 2 * (1 - x) ^ 2 + yE ^ 2 ≤ 4 * (1 - firstMoment g corner11) := by
      rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hg_cont hD_im hO_im hO_ne_D.symm) with
        hDO | hOD
      · have hc := chain4_le_four_sub hg_slr (by linarith) hCD_g hDO hOl_lt1 le_rfl
        rw [hCg, hDg, hOl] at hc
        change ‖corner10 - corner11‖ ^ 2 + ‖O - corner10‖ ^ 2 + ‖E_end - O‖ ^ 2 ≤ _ at hc
        rw [hO_pt, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc; nlinarith only [hc]
      · by_cases hyE : yE = 0
        · have l1 := link_sq_le_four hg_slr (by linarith) (by linarith) hCf_Ol
          have l2 := link_sq_le_four hg_slr (by linarith) hD1 hOD
          have h12 : ‖O - corner11‖ ^ 2 + ‖corner10 - O‖ ^ 2 ≤
              4 * (1 - firstMoment g corner11) := by
            rw [hCg, hOl] at l1; rw [hOl, hDg] at l2; linarith only [l1, l2, hD1]
          rw [hO_pt] at h12; norm_num [norm_sq_eq_coords] at h12
          nlinarith only [hyE, h12]
        · have hDf_lt1 : firstMoment g corner10 < 1 := lt_of_le_of_ne hD1 fun h1 ↦ hyE (by
            have hED : E_end = corner10 := by change g 1 = corner10; rw [← h1, hDg]
            have := congr_arg (fun p : Plane ↦ p 1) hED; simpa [yE] using this)
          have hc := chain4_le_four_sub hg_slr (by linarith) hCf_Ol hOD hDf_lt1 le_rfl
          rw [hCg, hOl, hDg] at hc
          change ‖O - corner11‖ ^ 2 + ‖corner10 - O‖ ^ 2 + ‖E_end - corner10‖ ^ 2 ≤ _ at hc
          rw [hO_pt, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc; nlinarith only [hc]
    have htotal : 4 + yS ^ 2 + yE ^ 2 + 4 * (x - 1 / 2) ^ 2 ≤ 4 := by
      nlinarith only [hleft_bound, hmid_bound, hright_bound]
    have hnn := And.intro (sq_nonneg yS) (And.intro (sq_nonneg yE) (sq_nonneg (x - 1 / 2)))
    have hyS0 : yS = 0 := by nlinarith only [htotal, hnn.1, hnn.2.1, hnn.2.2]
    have hyE0 : yE = 0 := by nlinarith only [htotal, hnn.1, hnn.2.1, hnn.2.2]
    have hx_half : x = 1 / 2 := by nlinarith only [htotal, hnn.1, hnn.2.1, hnn.2.2]
    have hg0 : g 0 = corner00 := by change S = corner00; rw [hS_pt, hyS0, corner00_def]
    have hg1 : g 1 = corner10 := by change E_end = corner10; rw [hE_pt, hyE0, corner10_def]
    have hO_half : O = pt (1 / 2) 0 := by rw [hO_pt, hx_half]
    have h0_lt_Of : 0 < firstMoment g O := lt_of_le_of_ne h0O fun h0 ↦
      hO_ne_A (by rw [← hOg, ← h0, hg0])
    have hOO_sq : ‖O - corner00‖ ^ 2 = 1 / 4 := by rw [hO_half]; norm_num [norm_sq_eq_coords]
    have hBO_sq : ‖corner01 - O‖ ^ 2 = 5 / 4 := by rw [hO_half]; norm_num [norm_sq_eq_coords]
    have hOC_sq : ‖O - corner11‖ ^ 2 = 5 / 4 := by rw [hO_half]; norm_num [norm_sq_eq_coords]
    have hOD_sq : ‖O - corner10‖ ^ 2 = 1 / 4 := by rw [hO_half]; norm_num [norm_sq_eq_coords]
    have hDO_sq : ‖corner10 - O‖ ^ 2 = 1 / 4 := by rw [hO_half]; norm_num [norm_sq_eq_coords]
    rcases lt_or_gt_of_ne (firstMoment_ne_lastMoment_of_ne hg_cont hD_im hO_im hO_ne_D.symm) with
      hDO | hOD
    · -- Case R2: `D_g < O^g < 1` (5-disk cover contradiction)
      have l1 := link_sq_le_four hg_slr le_rfl (by linarith) h0_lt_Of
      have l2 := link_sq_le_four hg_slr h0O (by linarith) hOf_Bf
      have l3 := link_sq_le_four hg_slr (by linarith) (by linarith) hBC_g
      have l4 := link_sq_le_four hg_slr (by linarith) (by linarith) hCD_g
      have l5 := link_sq_le_four hg_slr (by linarith) (by linarith) hDO
      have l6 := link_sq_le_four hg_slr (by linarith) le_rfl hOl_lt1
      rw [hg0, hOg, hOO_sq] at l1; rw [hOg, hBg, hBO_sq] at l2; rw [hBg, hCg] at l3
      rw [hCg, hDg] at l4; rw [hDg, hOl, hOD_sq] at l5; rw [hOl, hg1, hDO_sq] at l6
      norm_num [norm_sq_eq_coords] at l3 l4
      have hb_0O := closedBall_of_eq_four_mul hg_slr le_rfl (by linarith) h0_lt_Of
        (by rw [hg0, hOg, hOO_sq]; linarith)
      rw [hg0, hOg] at hb_0O
      have hcov_O : Set.Icc (0 : ℝ) 1 ⊆
          Set.Icc (firstMoment g O) 1 ∪ Set.Icc 0 (firstMoment g O) := fun t ht ↦
        (le_total (firstMoment g O) t).imp (fun hle ↦ ⟨hle, ht.2⟩) (fun hge ↦ ⟨ht.1, hge⟩)
      have hA_after_O : corner00 ∈ g '' Set.Icc (firstMoment g O) 1 := by
        refine mem_image_of_compl_subset hg_cont hg_surj isClosed_Icc
          (fun _ ht ↦ ⟨h0O.trans ht.1, ht.2⟩) hcov_O hb_0O fun ε hε ↦ ?_
        let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := by positivity
        have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
        have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
        refine ⟨pt 0 δ, ?_, ?_, ?_⟩
        · simp only [mem_unitSquare_iff, pt_apply_zero, pt_apply_one, Set.mem_Icc]
          exact ⟨⟨le_rfl, zero_le_one⟩, ⟨hδ_pos.le, by linarith⟩⟩
        · rw [mem_closedBall_midpoint_iff, hO_half]; norm_num [norm_sq_eq_coords]
          nlinarith only [hδ_pos, hδ_le]
        · rw [← sq_lt_sq₀ dist_nonneg hε.le, corner00_def, dist_sq_pt]
          nlinarith only [hδ_pos, hδ_lt, hε]
      rcases hA_after_O with ⟨α, hα_mem, hgα⟩
      have hO_lt_α : firstMoment g O < α := lt_of_le_of_ne hα_mem.1 fun hEq ↦
        hO_ne_A (by rw [← hOg, hEq, hgα])
      have hα_lt_B : α < firstMoment g corner01 :=
        (le_lastMoment_of_eq ⟨h0O.trans hα_mem.1, hα_mem.2⟩ hgα).trans_lt hAl_Bf
      have hmax_OB := max_endpoints_of_eq_four_mul hg_slr h0O (by linarith) hOf_Bf
        (by rw [hOg, hBg, hBO_sq]; linarith)
      have hsph : g α ∈ Metric.sphere
          (midpoint ℝ (g (firstMoment g O)) (g (firstMoment g corner01)))
          (‖g (firstMoment g corner01) - g (firstMoment g O)‖ / 2) := by
        rw [mem_sphere_midpoint_iff, hgα, hOg, hBg, hO_half]; norm_num [norm_sq_eq_coords]
      obtain ⟨hslr_Oα, hslr_αB⟩ := eq_endpoint_slr_of_mem_sphere hmax_OB ⟨hO_lt_α, hα_lt_B⟩ hsph
      have heq_OB : ‖g (firstMoment g corner01) - g (firstMoment g O)‖ ^ 2 /
          (firstMoment g corner01 - firstMoment g O) = 4 := by
        rw [div_eq_iff (sub_pos.mpr hOf_Bf).ne', hOg, hBg, hBO_sq]; linarith
      have hb_Oα := closedBall_of_eq_four_mul hg_slr h0O (by linarith) hO_lt_α
        ((div_eq_iff (sub_pos.mpr hO_lt_α).ne').mp (hslr_Oα.trans heq_OB))
      have hb_αB := closedBall_of_eq_four_mul hg_slr (by linarith) (by linarith) hα_lt_B
        ((div_eq_iff (sub_pos.mpr hα_lt_B).ne').mp (hslr_αB.trans heq_OB))
      have hb_BC := closedBall_of_eq_four_mul hg_slr (by linarith) (by linarith) hBC_g
        (by rw [hBg, hCg]; norm_num [norm_sq_eq_coords]; linarith)
      have hb_CD := closedBall_of_eq_four_mul hg_slr (by linarith) (by linarith) hCD_g
        (by rw [hCg, hDg]; norm_num [norm_sq_eq_coords]; linarith)
      have hb_DO := closedBall_of_eq_four_mul hg_slr (by linarith) (by linarith) hDO
        (by rw [hDg, hOl, hOD_sq]; linarith)
      have hb_O1 := closedBall_of_eq_four_mul hg_slr (by linarith) le_rfl hOl_lt1
        (by rw [hOl, hg1, hDO_sq]; linarith)
      rw [hOg, hgα] at hb_Oα; rw [hgα, hBg] at hb_αB; rw [hBg, hCg] at hb_BC
      rw [hCg, hDg] at hb_CD; rw [hDg, hOl] at hb_DO; rw [hOl, hg1] at hb_O1
      have hp_mem : pt (1 / 2) (1 / 10) ∈ g '' Set.Icc (0 : ℝ) 1 := by
        rw [hg_surj]; simp only [mem_unitSquare_iff, pt_apply_zero, pt_apply_one, Set.mem_Icc]
        norm_num
      rcases hp_mem with ⟨t, ht, hgt⟩
      let out (u v : Plane) : Prop :=
        pt (1 / 2) (1 / 10) ∉ Metric.closedBall (midpoint ℝ u v) (‖v - u‖ / 2)
      have hsq := @norm_sq_eq_coords; have m := @mem_closedBall_midpoint_iff
      have hn1 : out corner00 O := by dsimp [out]; rw [m, hO_half]; norm_num [hsq]
      have hn2 : out O corner00 := by dsimp [out]; rw [m, hO_half]; norm_num [hsq]
      have hn3 : out corner00 corner01 := by dsimp [out]; rw [m]; norm_num [hsq]
      have hn4 : out corner01 corner11 := by dsimp [out]; rw [m]; norm_num [hsq]
      have hn5 : out corner11 corner10 := by dsimp [out]; rw [m]; norm_num [hsq]
      have hn6 : out corner10 O := by dsimp [out]; rw [m, hO_half]; norm_num [hsq]
      have hn7 : out O corner10 := by dsimp [out]; rw [m, hO_half]; norm_num [hsq]
      rcases le_total t (firstMoment g O) with ht1 | ht1
      · exact hn1 (hb_0O ⟨t, ⟨ht.1, ht1⟩, hgt⟩)
      · rcases le_total t α with ht2 | ht2
        · exact hn2 (hb_Oα ⟨t, ⟨ht1, ht2⟩, hgt⟩)
        · rcases le_total t (firstMoment g corner01) with ht3 | ht3
          · exact hn3 (hb_αB ⟨t, ⟨ht2, ht3⟩, hgt⟩)
          · rcases le_total t (firstMoment g corner11) with ht4 | ht4
            · exact hn4 (hb_BC ⟨t, ⟨ht3, ht4⟩, hgt⟩)
            · rcases le_total t (firstMoment g corner10) with ht5 | ht5
              · exact hn5 (hb_CD ⟨t, ⟨ht4, ht5⟩, hgt⟩)
              · rcases le_total t (lastMoment g O) with ht6 | ht6
                · exact hn6 (hb_DO ⟨t, ⟨ht5, ht6⟩, hgt⟩)
                · exact hn7 (hb_O1 ⟨t, ⟨ht6, ht.2⟩, hgt⟩)
    · -- Case R1: `O^g < D_g`
      have l1 := link_sq_le_four hg_slr le_rfl (by linarith) h0_lt_Of
      have l2 := link_sq_le_four hg_slr h0O (by linarith) hOf_Bf
      have l3 := link_sq_le_four hg_slr (by linarith) (by linarith) hBC_g
      have l4 := link_sq_le_four hg_slr (by linarith) (by linarith) hCf_Ol
      have l5 := link_sq_le_four hg_slr (by linarith) hD1 hOD
      rw [hg0, hOg, hOO_sq] at l1; rw [hOg, hBg, hBO_sq] at l2; rw [hBg, hCg] at l3
      rw [hCg, hOl, hOC_sq] at l4; rw [hOl, hDg, hDO_sq] at l5
      norm_num [norm_sq_eq_coords] at l3
      have hDf_eq1 : firstMoment g corner10 = 1 := by linarith
      have hb_OD := closedBall_of_eq_four_mul hg_slr (by linarith) le_rfl hOl_lt1
        (by rw [hOl, hg1, hDO_sq]; linarith)
      rw [hOl, hg1] at hb_OD
      have hcov : Set.Icc (0 : ℝ) 1 ⊆
          Set.Icc 0 (lastMoment g O) ∪ Set.Icc (lastMoment g O) 1 := fun t ht ↦
        (le_total t (lastMoment g O)).imp (fun hle ↦ ⟨ht.1, hle⟩) (fun hge ↦ ⟨hge, ht.2⟩)
      have hD_before_Ol : corner10 ∈ g '' Set.Icc 0 (lastMoment g O) := by
        refine mem_image_of_compl_subset hg_cont hg_surj isClosed_Icc
          (fun _ ht ↦ ⟨ht.1, ht.2.trans hOl_lt1.le⟩) hcov hb_OD fun ε hε ↦ ?_
        let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := by positivity
        have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
        have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
        refine ⟨pt 1 δ, ?_, ?_, ?_⟩
        · simp only [mem_unitSquare_iff, pt_apply_zero, pt_apply_one, Set.mem_Icc]
          exact ⟨⟨zero_le_one, le_rfl⟩, ⟨hδ_pos.le, by linarith⟩⟩
        · rw [mem_closedBall_midpoint_iff, hO_half]; norm_num [norm_sq_eq_coords]
          nlinarith only [hδ_pos, hδ_le]
        · rw [← sq_lt_sq₀ dist_nonneg hε.le, corner10_def, dist_sq_pt]
          nlinarith only [hδ_pos, hδ_lt, hε]
      rcases hD_before_Ol with ⟨t, ht, hgt⟩
      have hle := firstMoment_le_of_eq ⟨ht.1, ht.2.trans hOl_lt1.le⟩ hgt
      linarith [ht.2]
  · -- Impossible case 4: `S ∈ rightSide` and `E_end ∈ leftSide`
    rw [mem_rightSide_iff] at hS; rw [mem_leftSide_iff] at hE
    have hS_pt : S = pt 1 (S 1) := by apply plane_ext <;> simp [S, hS.2]
    have hE_pt : E_end = pt 0 (E_end 1) := by apply plane_ext <;> simp [E_end, hE.2]
    have h0_lt_Af : 0 < firstMoment g corner00 := lt_of_le_of_ne h0A fun h0 ↦ by
      have hSA : S = corner00 := by change g 0 = corner00; rw [h0, hAg]
      have := congr_arg (fun p : Plane ↦ p 0) hSA; rw [hS.2] at this; norm_num at this
    have hDf_lt1 : firstMoment g corner10 < 1 := lt_of_le_of_ne hD1 fun h1 ↦ by
      have hED : E_end = corner10 := by change g 1 = corner10; rw [← h1, hDg]
      have := congr_arg (fun p : Plane ↦ p 0) hED; rw [hE.2] at this; norm_num at this
    have hc := chain6_le_four hg_slr le_rfl h0_lt_Af hAB_g hBC_g hCD_g hDf_lt1 le_rfl
    rw [hAg, hBg, hCg, hDg] at hc
    change ‖corner00 - S‖ ^ 2 + ‖corner01 - corner00‖ ^ 2 + ‖corner11 - corner01‖ ^ 2 +
      ‖corner10 - corner11‖ ^ 2 + ‖E_end - corner10‖ ^ 2 ≤ 4 at hc
    rw [hS_pt, hE_pt] at hc; norm_num [norm_sq_eq_coords] at hc
    nlinarith only [hc, sq_nonneg (S 1), sq_nonneg (E_end 1)]

/-- Pair-witness form of the opposite-sides lower bound: if a continuous curve maps `[0, 1]` onto
`unitSquare` with `AreOppositeSides (f 0) (f 1)`, then there exist `x, y ∈ [0, 1]` such that
`4 * |x - y| < ‖f x - f y‖ ^ 2`. -/
theorem exists_gt_four_pair_of_areOppositeSides {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hopp : AreOppositeSides (f 0) (f 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, 4 * |x - y| < ‖f x - f y‖ ^ 2 := by
  rw [← ofReal_lt_squareLinearRatio_iff_exists_pair (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  rw [h4]
  exact four_lt_squareLinearRatio_of_areOppositeSides hf hsurj hopp

/-! ### Non-vacuity and sharpness witnesses via the Sierpiński–Knopp curve -/

/-- The hypotheses of `four_lt_squareLinearRatio_of_areOppositeSides` are jointly inhabited by a
genuine continuous Peano curve mapping `[0, 1]` onto `unitSquare` with endpoints on opposite
sides. -/
theorem exists_peano_curve_areOppositeSides :
    ∃ f : ℝ → Plane,
      ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
        f '' Set.Icc (0 : ℝ) 1 = unitSquare ∧
        AreOppositeSides (f 0) (f 1) := by
  let f : ℝ → Plane := fun t ↦ sierpinskiKnoppSquareLoop ((3 / 2 : ℝ) * t)
  refine ⟨f, (continuous_sierpinskiKnoppSquareLoop.comp
    (continuous_const.mul continuous_id)).continuousOn, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact mem_unitSquare_iff.mpr (sierpinskiKnoppSquareLoop_mem_unitSquare _)
    · intro p hp
      have hp' : p ∈ sierpinskiKnoppSquareLoop '' Set.Icc 0 1 := by
        rwa [image_sierpinskiKnoppSquareLoop_Icc, ← unitSquare_def]
      rcases hp' with ⟨u, hu, rfl⟩
      refine ⟨(2 / 3 : ℝ) * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      change sierpinskiKnoppSquareLoop ((3 / 2 : ℝ) * ((2 / 3 : ℝ) * u)) = _
      ring_nf
  · rw [areOppositeSides_def]
    refine Or.inl ⟨?_, ?_⟩
    · have h0 : f 0 = pt 0 0 := by
        rw [pt_def]; change sierpinskiKnoppSquareLoop ((3 / 2 : ℝ) * 0) = !₂[0, 0]; rw [mul_zero]
        exact (sierpinskiKnoppSquareLoop_eq_zero_zero_iff ⟨le_rfl, zero_le_one⟩).mpr (Or.inl rfl)
      rw [h0, mem_bottomSide_iff, mem_unitSquare_iff]; norm_num
    · have h1 : f 1 = pt 1 1 := by
        rw [pt_def]; change sierpinskiKnoppSquareLoop ((3 / 2 : ℝ) * 1) = !₂[1, 1]
        have heq : (3 / 2 : ℝ) * 1 = 1 / 2 + 1 := by ring
        rw [heq, periodic_sierpinskiKnoppSquareLoop (1 / 2)]
        exact (sierpinskiKnoppSquareLoop_eq_one_one_iff ⟨by norm_num, by norm_num⟩).mpr rfl
      rw [h1, mem_topSide_iff, mem_unitSquare_iff]; norm_num

/-- Sharpness of the opposite-sides hypothesis in `four_lt_squareLinearRatio_of_areOppositeSides`:
there exists a continuous closed Peano curve mapping `[0, 1]` onto `unitSquare` with
`squareLinearRatio f ≤ 4`. -/
theorem exists_closed_peano_curve_slr_le_four :
    ∃ f : ℝ → Plane,
      ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
        f '' Set.Icc (0 : ℝ) 1 = unitSquare ∧
        f 0 = f 1 ∧
        squareLinearRatio f ≤ 4 := by
  refine ⟨sierpinskiKnoppShiftedLoop, continuous_sierpinskiKnoppShiftedLoop.continuousOn,
    image_sierpinskiKnoppShiftedLoop_Icc.trans unitSquare_def.symm,
    sierpinskiKnoppShiftedLoop_zero.trans sierpinskiKnoppShiftedLoop_one.symm, ?_⟩
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4, squareLinearRatio_le_ofReal_iff (by norm_num)]
  intro t₁ _ t₂ _ hlt
  have hle := norm_sierpinskiKnoppShiftedLoop_sub_sq_le t₂ t₁
  rwa [abs_of_pos (sub_pos.mpr hlt)] at hle

end Papers.arxiv_2103_02478
