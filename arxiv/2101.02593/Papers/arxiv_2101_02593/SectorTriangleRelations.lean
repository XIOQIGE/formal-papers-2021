module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Relationships Between
   Circles Inscribed in Triangles and Related Curvilinear Triangles", arXiv:2101.02593 (v1),
   https://arxiv.org/abs/2101.02593. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02593.TwoSkewedSectors
public import Papers.arxiv_2101_02593.WedgeAndYamamoto

/-!
# Relationships Between Incircles of Skewed Sectors and Incircles of Triangles

This module formalizes Section 3 (Theorems 3.1–3.5) and Section 4.5 (Theorem 4.5) of
`arXiv:2101.02593v1`:

* `ajimasTheorem` (Theorem 3.1, `thm:AjimasTheorem`): Ajima's 1781 tablet formula
  `w = r + 2 * d * (s - a) * (s - b) / (c * s)`.
* `fourCirclesOfCevian` (Theorem 3.2, `thm:4circles`): for any cevian `AD` (`D` on `BC`) extended
  to `D'` on the circumcircle, `1 / r₁ + 1 / w₂ = 1 / r₂ + 1 / w₁`.
* `aichi1844` (Theorem 3.3, `thm:Aichi1844`): the 1844 Aichi prefecture tablet identity
  `1 / r₁ + 1 / w₂ = 1 / r₂ + 1 / w₁` for intersecting chords `AB` and `CD` meeting at `E`.
* `crossedChordsInradii` (Theorem 3.4, `thm:crossedChords`): `r₁ * r₂ = w₁ * w₂ * cos(α / 2) ^ 2`
  for chords `AB` and `CD` meeting at `E` with `∠ A E C = α`.
* `fourCirclesEqualAngles` (Theorem 3.5, `thm:4circlesEqualAngles`): for cevians `AD` and `CF`
  with `∠ B F C = ∠ B D A`, `w₁ / r₁ = w₂ / r₂`.
* `sideNaEqualInradii` (Theorem 4.5, `thm:side-Na`): for the Nagel cevian foot `D` on `BC`
  satisfying `AB + BD = AC + CD`, `w₁ = w₂`.

## Main declarations

* `Papers.arxiv_2101_02593.ajimasTheorem`
* `Papers.arxiv_2101_02593.fourCirclesOfCevian`
* `Papers.arxiv_2101_02593.aichi1844`
* `Papers.arxiv_2101_02593.crossedChordsInradii`
* `Papers.arxiv_2101_02593.fourCirclesEqualAngles`
* `Papers.arxiv_2101_02593.sideNaEqualInradii`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Sections 3 and 4):
  - Theorem 3.1 (``, Figure `fig:AjimasTheorem`).
  - Theorem 3.2 (``, Figure `fig:segs-4circles`).
  - Theorem 3.3 (``, Figure `fig:Aichi1844`).
  - Theorem 3.4 (``).
  - Theorem 3.5 (``, Figure `fig:4circlesEqualAngles`).
  - Theorem 4.5 (``, Figures `fig:side-Na`, `fig:side-Na-proof`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

/-- Semiperimeter expression for `r * tan(∠ A C B / 2)` in `△ABC`:
`r * tan(∠ A C B / 2) = (s - a) * (s - b) / s`. -/
lemma mkTriangle_inradius_mul_tan_half_angle_eq_semiperim {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    let a := dist B C
    let b := dist A C
    let c := dist A B
    let s := (a + b + c) / 2
    (mkTriangle h).inradius * Real.tan (∠ A C B / 2) = (s - a) * (s - b) / s := by
  intro a b c s
  rw [mkTriangle_inradius_mul_tan_half_angle h]
  have hcos_law : c ^ 2 = a ^ 2 + b ^ 2 - 2 * ⟪A -ᵥ C, B -ᵥ C⟫ := by
    dsimp only [a, b, c]
    rw [dist_sq_plane, dist_sq_plane, dist_sq_plane, inner_plane]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  have hAB_ne : A ≠ B := fun hab ↦ h (by
    have hset : ({A, B, C} : Set Plane) = {B, C} := by ext x; simp [hab]
    rw [hset]; exact collinear_pair ℝ B C)
  have habc_pos : 0 < a + b + c := by
    have hc_pos : 0 < dist A B := dist_pos.2 hAB_ne
    have ha_nn : 0 ≤ dist B C := dist_nonneg
    have hb_nn : 0 ≤ dist A C := dist_nonneg
    dsimp only [a, b, c]; linarith
  have hs_ne : s ≠ 0 := by dsimp only [s]; exact div_ne_zero habc_pos.ne' two_ne_zero
  have habc_ne : a + b + c ≠ 0 := habc_pos.ne'
  change (b * a - ⟪A -ᵥ C, B -ᵥ C⟫) / (a + b + c) = (s - a) * (s - b) / s
  field_simp [habc_ne, hs_ne]
  dsimp only [s]
  linear_combination -((a + b + c) / 4) * hcos_law

/-- **Theorem 3.1 (Ajima's Theorem)** (`arXiv:2101.02593v1`, Section 3, `thm:AjimasTheorem`,
Figure `fig:AjimasTheorem`): let `AB` be a chord of circle `C_circ` and `C` a point strictly
inside `C_circ` not on `AB`. With `w = skewedSectorInradius C_circ A B C`,
`r = (mkTriangle hnot_col).inradius`, `d = segmentHeight C_circ A B C`, `a = dist B C`,
`b = dist A C`, `c = dist A B`, and `s = (a + b + c) / 2`,
`w = r + 2 * d * (s - a) * (s - b) / (c * s)`. -/
theorem ajimasTheorem {C_circ : Sphere Plane} {A B C : Plane}
    (hR : 0 < C_circ.radius) (hA : A ∈ C_circ) (hB : B ∈ C_circ)
    (hC_in : dist C C_circ.center < C_circ.radius)
    (hnot_col : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    let a := dist B C
    let b := dist A C
    let c := dist A B
    let s := (a + b + c) / 2
    let d := segmentHeight C_circ A B C
    skewedSectorInradius C_circ A B C =
      (mkTriangle hnot_col).inradius + 2 * d * (s - a) * (s - b) / (c * s) := by
  intro a b c s d
  have hsec : IsSkewedSector C_circ A B C := ⟨hR, hA, hB, hC_in.le, hnot_col⟩
  have hwr := wrFormula2 hsec
  have hr_pos : 0 < (mkTriangle hnot_col).inradius := Affine.Simplex.inradius_pos _
  rw [div_eq_iff hr_pos.ne'] at hwr
  rw [hwr]
  have h1 := mkTriangle_inradius_mul_tan_half_angle_eq_semiperim hnot_col
  have h2 := tan_quarter_arcAngle_eq hsec
  calc
    (1 + Real.tan (∠ A C B / 2) * Real.tan (arcAngle C_circ A B C / 4)) *
        (mkTriangle hnot_col).inradius
      = (mkTriangle hnot_col).inradius +
          ((mkTriangle hnot_col).inradius * Real.tan (∠ A C B / 2)) *
            Real.tan (arcAngle C_circ A B C / 4) := by ring
    _ = (mkTriangle hnot_col).inradius +
          ((s - a) * (s - b) / s) * (2 * d / c) := by rw [h1, h2]
    _ = (mkTriangle hnot_col).inradius + 2 * d * (s - a) * (s - b) / (c * s) := by
          dsimp only [a, b, c, s, d]
          field_simp

private lemma sbtw_left_affineSpan_eq {P Q R : Plane} (h : Sbtw ℝ P Q R) :
    line[ℝ, P, Q] = line[ℝ, P, R] := by
  rcases sbtw_iff_mem_image_Ioo_and_ne.1 h with ⟨⟨t, ⟨ht0, _⟩, hQ⟩, _⟩
  apply le_antisymm
  · refine affineSpan_le.2 fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxP | hxQ
    · rw [hxP]; exact left_mem_affineSpan_pair ℝ P R
    · rw [hxQ]; exact h.1.mem_affineSpan
  · refine affineSpan_le.2 fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxP | hxR
    · rw [hxP]; exact left_mem_affineSpan_pair ℝ P Q
    · rw [hxR]
      have hR_eq : R = AffineMap.lineMap P Q t⁻¹ := by
        rw [← hQ, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub, smul_smul,
          inv_mul_cancel₀ ht0.ne', one_smul, vsub_vadd]
      rw [hR_eq]
      exact AffineMap.lineMap_mem_affineSpan_pair t⁻¹ P Q

/-- Non-collinearity of the four sub-triangles formed by extending a cevian `AD` (`Sbtw ℝ B D C`)
of `△ABC` to `D' = C_circ.secondInter A (D -ᵥ A)`. -/
lemma cevian_not_collinear {C_circ : Sphere Plane} {A B C D : Plane}
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hBDC : Sbtw ℝ B D C) :
    let D' := C_circ.secondInter A (D -ᵥ A)
    ¬ Collinear ℝ ({A, D, B} : Set Plane) ∧
    ¬ Collinear ℝ ({A, D, C} : Set Plane) ∧
    ¬ Collinear ℝ ({B, D', D} : Set Plane) ∧
    ¬ Collinear ℝ ({C, D', D} : Set Plane) := by
  intro D'
  have hD_in : dist D C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hB hC hBDC
  obtain ⟨hADD', _⟩ := secondInter_sbtw_of_dist_lt hA hD_in
  have hADB : ¬ Collinear ℝ ({A, D, B} : Set Plane) := by
    intro hcol
    apply hABC
    have hA_mem : A ∈ line[ℝ, B, D] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBDC.left_ne
    rw [sbtw_left_affineSpan_eq hBDC] at hA_mem
    have hset2 : ({A, B, C} : Set Plane) = insert A {B, C} := by ext x; simp
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hA_mem]
    exact collinear_pair ℝ B C
  have hADC : ¬ Collinear ℝ ({A, D, C} : Set Plane) := by
    intro hcol
    apply hABC
    have hA_mem : A ∈ line[ℝ, D, C] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBDC.right_ne.symm
    have hline : line[ℝ, D, C] = line[ℝ, B, C] := by
      calc
        line[ℝ, D, C] = line[ℝ, C, D] := affineSpan_pair_comm
        _ = line[ℝ, C, B] := sbtw_left_affineSpan_eq hBDC.symm
        _ = line[ℝ, B, C] := affineSpan_pair_comm
    rw [hline] at hA_mem
    have hset2 : ({A, B, C} : Set Plane) = insert A {B, C} := by ext x; simp
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hA_mem]
    exact collinear_pair ℝ B C
  have hBDD' : ¬ Collinear ℝ ({B, D', D} : Set Plane) := by
    intro hcol
    apply hADB
    have hB_mem : B ∈ line[ℝ, D', D] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hADD'.right_ne
    have hline : line[ℝ, D', D] = line[ℝ, A, D] := by
      calc
        line[ℝ, D', D] = line[ℝ, D', A] := sbtw_left_affineSpan_eq hADD'.symm
        _ = line[ℝ, A, D'] := affineSpan_pair_comm
        _ = line[ℝ, A, D] := (sbtw_left_affineSpan_eq hADD').symm
    rw [hline] at hB_mem
    have hset2 : ({A, D, B} : Set Plane) = insert B {A, D} := by ext x; simp; tauto
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hB_mem]
    exact collinear_pair ℝ A D
  have hCDD' : ¬ Collinear ℝ ({C, D', D} : Set Plane) := by
    intro hcol
    apply hADC
    have hC_mem : C ∈ line[ℝ, D', D] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hADD'.right_ne
    have hline : line[ℝ, D', D] = line[ℝ, A, D] := by
      calc
        line[ℝ, D', D] = line[ℝ, D', A] := sbtw_left_affineSpan_eq hADD'.symm
        _ = line[ℝ, A, D'] := affineSpan_pair_comm
        _ = line[ℝ, A, D] := (sbtw_left_affineSpan_eq hADD').symm
    rw [hline] at hC_mem
    have hset2 : ({A, D, C} : Set Plane) = insert C {A, D} := by ext x; simp; tauto
    rw [hset2, collinear_insert_iff_of_mem_affineSpan hC_mem]
    exact collinear_pair ℝ A D
  exact ⟨hADB, hADC, hBDD', hCDD'⟩

/-- Inscribed-angle equality for two intersecting chords `P Q` (`Sbtw ℝ P E Q`) and `R S`
(`Sbtw ℝ R E S`) of circle `C_circ`: `∠ E S P = ∠ E Q R`. -/
lemma inscribed_angle_crossed_chords {C_circ : Sphere Plane} {P Q R S E : Plane}
    (hR_pos : 0 < C_circ.radius)
    (hP : P ∈ C_circ) (hQ : Q ∈ C_circ) (hR : R ∈ C_circ) (hS : S ∈ C_circ)
    (hPEQ : Sbtw ℝ P E Q) (hRES : Sbtw ℝ R E S)
    (hnot_col : ¬ Collinear ℝ ({P, R, E} : Set Plane)) :
    ∠ E S P = ∠ E Q R := by
  have hE_in : dist E C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hP hQ hPEQ
  have hsec : IsSkewedSector C_circ P R E := ⟨hR_pos, hP, hR, hE_in.le, hnot_col⟩
  have h1 := arcAngle_eq_two_mul_inscribed_angle hsec hS hRES
  have h2 := arcAngle_eq_two_mul_inscribed_angle hsec.symm hQ hPEQ
  rw [arcAngle_symm hsec] at h2
  have e1 : ∠ P S R = ∠ E S P := by
    rw [angle_comm P S R]
    exact (hRES.symm.angle_eq_left P).symm
  have e2 : ∠ R Q P = ∠ E Q R := by
    rw [angle_comm R Q P]
    exact (hPEQ.symm.angle_eq_left R).symm
  linarith

/-- **Theorem 3.2** (`arXiv:2101.02593v1`, Section 3, `thm:4circles`, Figure `fig:segs-4circles`):
let `D` be a point on side `BC` (`Sbtw ℝ B D C`) of `△ABC` inscribed in circle `C_circ`, and
extend cevian `AD` to meet `C_circ` at `D'`. Let `w₁, w₂` be the inradii of skewed sectors `BDD'`
and `CDD'`, and let `r₁, r₂` be the inradii of `△ADB` and `△ADC`. Then
`1 / r₁ + 1 / w₂ = 1 / r₂ + 1 / w₁`. -/
theorem fourCirclesOfCevian {C_circ : Sphere Plane} {A B C D : Plane}
    (hR : 0 < C_circ.radius) (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hBDC : Sbtw ℝ B D C) :
    let D' := C_circ.secondInter A (D -ᵥ A)
    let h := cevian_not_collinear hA hB hC hABC hBDC
    1 / (mkTriangle h.1).inradius + 1 / skewedSectorInradius C_circ C D' D =
      1 / (mkTriangle h.2.1).inradius + 1 / skewedSectorInradius C_circ B D' D := by
  intro D' h
  have hD_in : dist D C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hB hC hBDC
  obtain ⟨hADD', hD'_mem⟩ := secondInter_sbtw_of_dist_lt hA hD_in
  have hnot_col_ABD : ¬ Collinear ℝ ({A, B, D} : Set Plane) := by
    have hset : ({A, B, D} : Set Plane) = {A, D, B} := by ext x; simp [or_comm]
    rw [hset]; exact h.1
  have hnot_col_ACD : ¬ Collinear ℝ ({A, C, D} : Set Plane) := by
    have hset : ({A, C, D} : Set Plane) = {A, D, C} := by ext x; simp [or_comm]
    rw [hset]; exact h.2.1
  have hsec_ABD : IsSkewedSector C_circ A B D := ⟨hR, hA, hB, hD_in.le, hnot_col_ABD⟩
  have hsec_ACD : IsSkewedSector C_circ A C D := ⟨hR, hA, hC, hD_in.le, hnot_col_ACD⟩
  have hsec_BDD' : IsSkewedSector C_circ B D' D := ⟨hR, hB, hD'_mem, hD_in.le, h.2.2.1⟩
  have hsec_CDD' : IsSkewedSector C_circ C D' D := ⟨hR, hC, hD'_mem, hD_in.le, h.2.2.2⟩
  have hC_opp : C_circ.secondInter B (D -ᵥ B) = C := secondInter_chord_eq_right hB hC hBDC
  have hB_opp : C_circ.secondInter C (D -ᵥ C) = B := secondInter_chord_eq_right hC hB hBDC.symm
  have hA_opp : C_circ.secondInter D' (D -ᵥ D') = A :=
    secondInter_chord_eq_right hD'_mem hA hADD'.symm
  have hw1 := (wedgeFormula hsec_ABD hD_in).2
  have hw2 := (wedgeFormula hsec_ACD hD_in).2
  have hw3 := (wedgeFormula hsec_BDD' hD_in).1
  have hw4 := (wedgeFormula hsec_CDD' hD_in).1
  rw [hC_opp] at hw1
  rw [hB_opp] at hw2
  rw [hA_opp] at hw3 hw4
  have htri1 : (mkTriangle h.1).inradius = (mkTriangle hnot_col_ABD).inradius := by
    have h1 := mkTriangle_inradius_eq h.1
    have h2 := mkTriangle_inradius_eq hnot_col_ABD
    rw [h1, h2, dist_comm B D, dist_comm A B]
    congr 1
    · have : (A 0 - B 0) * (D 1 - B 1) - (A 1 - B 1) * (D 0 - B 0) =
          -((A 0 - D 0) * (B 1 - D 1) - (A 1 - D 1) * (B 0 - D 0)) := by ring
      rw [this, abs_neg]
    · ring
  have htri2 : (mkTriangle h.2.1).inradius = (mkTriangle hnot_col_ACD).inradius := by
    have h1 := mkTriangle_inradius_eq h.2.1
    have h2 := mkTriangle_inradius_eq hnot_col_ACD
    rw [h1, h2, dist_comm C D, dist_comm A C]
    congr 1
    · have : (A 0 - C 0) * (D 1 - C 1) - (A 1 - C 1) * (D 0 - C 0) =
          -((A 0 - D 0) * (C 1 - D 1) - (A 1 - D 1) * (C 0 - D 0)) := by ring
      rw [this, abs_neg]
    · ring
  set α := ∠ B D A
  set β := ∠ D A B
  set γ := ∠ D B A
  set δ := ∠ D A C
  set ε := ∠ D C A
  have hα_ADC : ∠ A D C = π - α := by
    have hs := sbtw_angle_add_angle_eq_pi hBDC A
    rw [angle_comm C D A] at hs
    dsimp only [α]; linarith
  have hα_BDD' : ∠ B D D' = π - α := by
    have hs := sbtw_angle_add_angle_eq_pi hADD' B
    dsimp only [α]; linarith [angle_comm A D B, angle_comm B D D']
  have hα_CDD' : ∠ C D D' = α := by
    have hs := sbtw_angle_add_angle_eq_pi hADD' C
    dsimp only [α]; linarith [angle_comm A D C, angle_comm C D D']
  have hn_D'CD : ¬ Collinear ℝ ({D', C, D} : Set Plane) := by
    have hset : ({D', C, D} : Set Plane) = {C, D', D} := by ext x; simp; tauto
    rw [hset]; exact h.2.2.2
  have hn_BAD : ¬ Collinear ℝ ({B, A, D} : Set Plane) := by
    have hset : ({B, A, D} : Set Plane) = {A, D, B} := by ext x; simp; tauto
    rw [hset]; exact h.1
  have hn_D'BD : ¬ Collinear ℝ ({D', B, D} : Set Plane) := by
    have hset : ({D', B, D} : Set Plane) = {B, D', D} := by ext x; simp; tauto
    rw [hset]; exact h.2.2.1
  have hn_CAD : ¬ Collinear ℝ ({C, A, D} : Set Plane) := by
    have hset : ({C, A, D} : Set Plane) = {A, D, C} := by ext x; simp; tauto
    rw [hset]; exact h.2.1
  have h_DBD' : ∠ D B D' = δ :=
    inscribed_angle_crossed_chords (P := D') (Q := A) (R := C) (S := B) (E := D)
      hR hD'_mem hA hC hB hADD'.symm hBDC.symm hn_D'CD
  have h_DD'B : ∠ D D' B = ε :=
    inscribed_angle_crossed_chords (P := B) (Q := C) (R := A) (S := D') (E := D)
      hR hB hC hA hD'_mem hBDC hADD' hn_BAD
  have h_DCD' : ∠ D C D' = β := by
    dsimp only [β]
    exact inscribed_angle_crossed_chords (P := D') (Q := A) (R := B) (S := C) (E := D)
      hR hD'_mem hA hB hC hADD'.symm hBDC hn_D'BD
  have h_DD'C : ∠ D D' C = γ := by
    dsimp only [γ]
    exact inscribed_angle_crossed_chords (P := C) (Q := B) (R := A) (S := D') (E := D)
      hR hC hB hA hD'_mem hBDC.symm hADD' hn_CAD
  rw [htri1, htri2, hw1, hw2, hw3, hw4]
  rw [hα_ADC, hα_BDD', hα_CDD', h_DBD', h_DD'B, h_DCD', h_DD'C]
  have hcos_sub : Real.cos ((π - α) / 2) = Real.sin (α / 2) := by
    have : (π - α) / 2 = π / 2 - α / 2 := by ring
    rw [this, Real.cos_pi_div_two_sub]
  rw [hcos_sub]
  have hsum_ABD : α + β + γ = π := by
    have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hsec_ABD.ne_right.symm
    dsimp only [α, β, γ]
    linarith [angle_comm D A B, angle_comm D B A, angle_comm B D A]
  have hα_eq : α = δ + ε := by
    have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hsec_ACD.ne_right.symm
    have h1 : ∠ A D C = π - α := hα_ADC
    dsimp only [δ, ε]
    linarith [angle_comm D A C, angle_comm D C A]
  have hang_bounds : ∀ {X Y : Plane} (hs : IsSkewedSector C_circ X Y D),
      0 < Real.sin (∠ D X Y / 2) ∧ 0 < Real.cos (∠ D X Y / 2) := by
    intro X Y hs
    have hnot_col_XYD : ¬ Collinear ℝ ({X, Y, D} : Set Plane) := hs.not_collinear
    have hXD_ne : X ≠ D := hs.ne_left.symm
    have hXY_ne : X ≠ Y := hs.left_ne_right
    have hpos : 0 < ∠ D X Y := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ hnot_col_XYD ?_
      have h0' : ∠ D X Y = 0 := h0.symm
      unfold EuclideanGeometry.angle at h0'
      rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
      rcases h0'.2 with ⟨r, _, hr⟩
      rw [collinear_iff_of_mem (Set.mem_insert X {Y, D})]
      refine ⟨D -ᵥ X, fun z hz ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨1, by simp⟩
    have hlt : ∠ D X Y < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ hnot_col_XYD ?_
      unfold EuclideanGeometry.angle at hpi
      rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
      rcases hpi.2 with ⟨r, _, hr⟩
      rw [collinear_iff_of_mem (Set.mem_insert X {Y, D})]
      refine ⟨D -ᵥ X, fun z hz ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · exact ⟨1, by simp⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  obtain ⟨hsin_β, _⟩ := hang_bounds hsec_ABD
  obtain ⟨hsin_γ, hcos_γ⟩ := hang_bounds hsec_ABD.symm
  obtain ⟨hsin_δ, _⟩ := hang_bounds hsec_ACD
  obtain ⟨hsin_ε, hcos_ε⟩ := hang_bounds hsec_ACD.symm
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [angle_comm B D A]
    exact hsec_ABD.angle_pos
  have hα_lt : α < π := by
    dsimp only [α]
    rw [angle_comm B D A]
    exact hsec_ABD.angle_lt_pi
  have hsin_α : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_α : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hβ_sub : β / 2 = π / 2 - (α / 2 + γ / 2) := by linarith
  have hδ_sub : δ / 2 = α / 2 - ε / 2 := by linarith
  have hsin_β_eq : Real.sin (β / 2) =
      Real.cos (α / 2) * Real.cos (γ / 2) - Real.sin (α / 2) * Real.sin (γ / 2) := by
    rw [hβ_sub, Real.sin_pi_div_two_sub, Real.cos_add]
  have hsin_δ_eq : Real.sin (δ / 2) =
      Real.sin (α / 2) * Real.cos (ε / 2) - Real.cos (α / 2) * Real.sin (ε / 2) := by
    rw [hδ_sub, Real.sin_sub]
  have hα_def : ∠ B D A = α := rfl
  rw [angle_comm A D B, hα_def, hsin_β_eq, hsin_δ_eq]
  have hne1 : Real.cos (α / 2) * Real.cos (γ / 2) - Real.sin (α / 2) * Real.sin (γ / 2) ≠ 0 := by
    rw [← hsin_β_eq]; exact hsin_β.ne'
  have hne2 : Real.sin (α / 2) * Real.cos (ε / 2) - Real.cos (α / 2) * Real.sin (ε / 2) ≠ 0 := by
    rw [← hsin_δ_eq]; exact hsin_δ.ne'
  have hsin_γ' : Real.sin (γ / 2) ≠ 0 := hsin_γ.ne'
  have hcos_γ' : Real.cos (γ / 2) ≠ 0 := hcos_γ.ne'
  have hsin_ε' : Real.sin (ε / 2) ≠ 0 := hsin_ε.ne'
  have hcos_ε' : Real.cos (ε / 2) ≠ 0 := hcos_ε.ne'
  have hsin_γ'' : Real.sin (γ * (1 / 2)) ≠ 0 := by simpa [div_eq_mul_inv] using hsin_γ'
  have hcos_γ'' : Real.cos (γ * (1 / 2)) ≠ 0 := by simpa [div_eq_mul_inv] using hcos_γ'
  have hsin_ε'' : Real.sin (ε * (1 / 2)) ≠ 0 := by simpa [div_eq_mul_inv] using hsin_ε'
  have hcos_ε'' : Real.cos (ε * (1 / 2)) ≠ 0 := by simpa [div_eq_mul_inv] using hcos_ε'
  field_simp [hR.ne', hsin_α.ne', hcos_α.ne', hne1, hne2, hsin_γ', hcos_γ',
    hsin_ε', hcos_ε', hsin_γ'', hcos_γ'', hsin_ε'', hcos_ε'']
  ring

/-- **Theorem 3.3** (`arXiv:2101.02593v1`, Section 3, `thm:Aichi1844`, Figure `fig:Aichi1844`):
let chords `AB` and `CD` of circle `C_circ` meet at `E`. Let `w₁, w₂` be the inradii of skewed
sectors `BED` and `AEC`, and let `r₁, r₂` be the inradii of `△BED` and `△AEC`. Then
`1 / r₁ + 1 / w₂ = 1 / r₂ + 1 / w₁`. -/
theorem aichi1844 {C_circ : Sphere Plane} {A B C D E : Plane}
    (hR : 0 < C_circ.radius)
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ) (hD : D ∈ C_circ)
    (hAEB : Sbtw ℝ A E B) (hCED : Sbtw ℝ C E D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    let h := chords_intersect_not_collinear hAEB hCED hABC
    1 / (mkTriangle h.1).inradius + 1 / skewedSectorInradius C_circ A C E =
      1 / (mkTriangle h.2).inradius + 1 / skewedSectorInradius C_circ D B E := by
  intro h
  have hE_in : dist E C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hA hB hAEB
  have hDBE_col : ¬ Collinear ℝ ({D, B, E} : Set Plane) := by
    have hset : ({D, B, E} : Set Plane) = {B, D, E} := Set.insert_comm D B {E}
    rw [hset]; exact h.1
  have hsec1 : IsSkewedSector C_circ D B E := ⟨hR, hD, hB, hE_in.le, hDBE_col⟩
  have hsec2 : IsSkewedSector C_circ A C E := ⟨hR, hA, hC, hE_in.le, h.2⟩
  have htri1 : (mkTriangle h.1).inradius = (mkTriangle hDBE_col).inradius := by
    have e1 := mkTriangle_inradius_eq h.1
    have e2 := mkTriangle_inradius_eq hDBE_col
    rw [e1, e2, dist_comm B D]
    congr 1
    · have : (B 0 - E 0) * (D 1 - E 1) - (B 1 - E 1) * (D 0 - E 0) =
          -((D 0 - E 0) * (B 1 - E 1) - (D 1 - E 1) * (B 0 - E 0)) := by ring
      rw [this, abs_neg]
    · ring
  rw [htri1]
  have hwr1 := wrFormula2 hsec1
  have hwr2 := wrFormula2 hsec2
  have hww := wwFormula hR hA hB hC hD hAEB hCED hABC
  have hang_vert : ∠ D E B = ∠ A E C := by
    have hs1 : ∠ D E B + ∠ D E A = π := by
      rw [angle_comm D E B, angle_comm D E A]
      exact sbtw_angle_add_angle_eq_pi hAEB.symm D
    have hs2 : ∠ D E A + ∠ A E C = π := by
      rw [angle_comm A E C]
      exact sbtw_angle_add_angle_eq_pi hCED.symm A
    linarith
  rw [hang_vert] at hwr1
  set r₁ := (mkTriangle hDBE_col).inradius
  set r₂ := (mkTriangle h.2).inradius
  set w₁ := skewedSectorInradius C_circ D B E
  set w₂ := skewedSectorInradius C_circ A C E
  set t₁ := Real.tan (arcAngle C_circ D B E / 4)
  set t₂ := Real.tan (arcAngle C_circ A C E / 4)
  set ta := Real.tan (∠ A E C / 2)
  have hr₁_ne : r₁ ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr₂_ne : r₂ ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hw₁_ne : w₁ ≠ 0 := (skewedSectorInradius_pos hsec1).ne'
  have hw₂_ne : w₂ ≠ 0 := (skewedSectorInradius_pos hsec2).ne'
  have ht₂_ne : t₂ ≠ 0 := by
    intro ht0
    rw [ht0, div_zero] at hww
    exact div_ne_zero hw₁_ne hw₂_ne hww
  change 1 / r₁ + 1 / w₂ = 1 / r₂ + 1 / w₁
  rw [div_eq_iff hr₁_ne] at hwr1
  rw [div_eq_iff hr₂_ne] at hwr2
  rw [div_eq_div_iff hw₂_ne ht₂_ne] at hww
  have h1 : (w₁ - r₁) * (w₂ * r₂) = (w₂ - r₂) * (w₁ * r₁) := by
    calc
      (w₁ - r₁) * (w₂ * r₂) = (ta * t₁ * r₁) * (w₂ * r₂) := by linear_combination (w₂ * r₂) * hwr1
      _ = ta * (t₁ * w₂) * (r₁ * r₂) := by ring
      _ = ta * (w₁ * t₂) * (r₁ * r₂) := by rw [← hww]
      _ = (ta * t₂ * r₂) * (w₁ * r₁) := by ring
      _ = (w₂ - r₂) * (w₁ * r₁) := by linear_combination -(w₁ * r₁) * hwr2
  field_simp [hr₁_ne, hr₂_ne, hw₁_ne, hw₂_ne]
  linear_combination h1

/-- **Theorem 3.4** (`arXiv:2101.02593v1`, Section 3, `thm:crossedChords`, Figure `fig:Aichi1844`):
let chords `AB` and `CD` of circle `C_circ` meet at `E` with `α = ∠ A E C`. Let `w₁, w₂` be the
inradii of skewed sectors `BED` and `AEC`, and let `r₁, r₂` be the inradii of `△BED` and `△AEC`.
Then `r₁ * r₂ = w₁ * w₂ * cos(α / 2) ^ 2`. -/
theorem crossedChordsInradii {C_circ : Sphere Plane} {A B C D E : Plane}
    (hR : 0 < C_circ.radius)
    (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ) (hD : D ∈ C_circ)
    (hAEB : Sbtw ℝ A E B) (hCED : Sbtw ℝ C E D)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    let h := chords_intersect_not_collinear hAEB hCED hABC
    (mkTriangle h.1).inradius * (mkTriangle h.2).inradius =
      skewedSectorInradius C_circ D B E * skewedSectorInradius C_circ A C E *
        Real.cos (∠ A E C / 2) ^ 2 := by
  intro h
  have hE_in : dist E C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hA hB hAEB
  have hDBE_col : ¬ Collinear ℝ ({D, B, E} : Set Plane) := by
    have hset : ({D, B, E} : Set Plane) = {B, D, E} := Set.insert_comm D B {E}
    rw [hset]; exact h.1
  have hsec1 : IsSkewedSector C_circ D B E := ⟨hR, hD, hB, hE_in.le, hDBE_col⟩
  have hsec2 : IsSkewedSector C_circ A C E := ⟨hR, hA, hC, hE_in.le, h.2⟩
  have htri1 : (mkTriangle h.1).inradius = (mkTriangle hDBE_col).inradius := by
    have e1 := mkTriangle_inradius_eq h.1
    have e2 := mkTriangle_inradius_eq hDBE_col
    rw [e1, e2, dist_comm B D]
    congr 1
    · have : (B 0 - E 0) * (D 1 - E 1) - (B 1 - E 1) * (D 0 - E 0) =
          -((D 0 - E 0) * (B 1 - E 1) - (D 1 - E 1) * (B 0 - E 0)) := by ring
      rw [this, abs_neg]
    · ring
  rw [htri1]
  have hwr1 := wrFormula hsec1 hE_in
  have hwr2 := wrFormula hsec2 hE_in
  have hD_opp : C_circ.secondInter D (E -ᵥ D) = C := secondInter_chord_eq_right hD hC hCED.symm
  have hB_opp : C_circ.secondInter B (E -ᵥ B) = A := secondInter_chord_eq_right hB hA hAEB.symm
  have hA_opp : C_circ.secondInter A (E -ᵥ A) = B := secondInter_chord_eq_right hA hB hAEB
  have hC_opp : C_circ.secondInter C (E -ᵥ C) = D := secondInter_chord_eq_right hC hD hCED
  rw [hD_opp, hB_opp, arcAngle_symm hsec2] at hwr1
  rw [hA_opp, hC_opp, arcAngle_symm hsec1] at hwr2
  have hang_vert : ∠ D E B = ∠ A E C := by
    have hs1 : ∠ D E B + ∠ D E A = π := by
      rw [angle_comm D E B, angle_comm D E A]
      exact sbtw_angle_add_angle_eq_pi hAEB.symm D
    have hs2 : ∠ D E A + ∠ A E C = π := by
      rw [angle_comm A E C]
      exact sbtw_angle_add_angle_eq_pi hCED.symm A
    linarith
  rw [hang_vert] at hwr1
  have hr₁_ne : (mkTriangle hDBE_col).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hr₂_ne : (mkTriangle h.2).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  have hAEC_pos : 0 < ∠ A E C := by
    refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ h.2 ?_
    have h0' : ∠ A E C = 0 := h0.symm
    unfold EuclideanGeometry.angle at h0'
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
    rcases h0'.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem
      (Set.mem_insert_of_mem A (Set.mem_insert_of_mem C (Set.mem_singleton E)))]
    refine ⟨A -ᵥ E, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | hzc | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [hzc, ← vsub_vadd C E, hr]⟩
    · exact ⟨0, by simp⟩
  have hAEC_lt : ∠ A E C < π := by
    refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ h.2 ?_
    unfold EuclideanGeometry.angle at hpi
    rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
    rcases hpi.2 with ⟨r, _, hr⟩
    rw [collinear_iff_of_mem
      (Set.mem_insert_of_mem A (Set.mem_insert_of_mem C (Set.mem_singleton E)))]
    refine ⟨A -ᵥ E, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | hzc | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [hzc, ← vsub_vadd C E, hr]⟩
    · exact ⟨0, by simp⟩
  have hcos_α : Real.cos (∠ A E C / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hDA_ne : D ≠ A := fun had ↦ h.1 (by
    have hset : ({B, D, E} : Set Plane) = insert E {A, B} := by ext x; simp [had]; tauto
    rw [hset, collinear_insert_iff_of_mem_affineSpan hAEB.1.mem_affineSpan]
    exact collinear_pair ℝ A B)
  have hθ₁_pos : 0 < arcAngle C_circ D B E := by
    rw [arcAngle_eq_two_mul_inscribed_angle hsec1 hA hAEB.symm]
    have hang_pos : 0 < ∠ D A B := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ ?_
      have hsin0 : Real.sin (∠ D A B) = 0 := by rw [← h0, Real.sin_zero]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hD hB hA hsec1.left_ne_right
        hDA_ne hAEB.left_ne_right.symm
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hsec1.left_ne_right hd
    linarith
  have hθ₁_lt : arcAngle C_circ D B E < 2 * π := by
    rw [arcAngle_eq_two_mul_inscribed_angle hsec1 hA hAEB.symm]
    have hang_lt : ∠ D A B < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ ?_
      have hsin0 : Real.sin (∠ D A B) = 0 := by rw [hpi, Real.sin_pi]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hD hB hA hsec1.left_ne_right
        hDA_ne hAEB.left_ne_right.symm
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hsec1.left_ne_right hd
    linarith
  have hθ₂_pos : 0 < arcAngle C_circ A C E := by
    rw [arcAngle_eq_two_mul_inscribed_angle hsec2 hD hCED]
    have hang_pos : 0 < ∠ A D C := by
      refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ ?_
      have hsin0 : Real.sin (∠ A D C) = 0 := by rw [← h0, Real.sin_zero]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hA hC hD hsec2.left_ne_right
        hDA_ne.symm hCED.left_ne_right
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hsec2.left_ne_right hd
    linarith
  have hθ₂_lt : arcAngle C_circ A C E < 2 * π := by
    rw [arcAngle_eq_two_mul_inscribed_angle hsec2 hD hCED]
    have hang_lt : ∠ A D C < π := by
      refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ ?_
      have hsin0 : Real.sin (∠ A D C) = 0 := by rw [hpi, Real.sin_pi]
      have hd := chord_dist_eq_two_mul_radius_mul_sin hR hA hC hD hsec2.left_ne_right
        hDA_ne.symm hCED.left_ne_right
      rw [hsin0, mul_zero] at hd
      exact dist_ne_zero.2 hsec2.left_ne_right hd
    linarith
  have hcos_θ₁ : Real.cos (arcAngle C_circ D B E / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos_θ₂ : Real.cos (arcAngle C_circ A C E / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  rw [div_eq_iff hr₁_ne] at hwr1
  rw [div_eq_iff hr₂_ne] at hwr2
  rw [hwr1, hwr2]
  field_simp [hcos_α, hcos_θ₁, hcos_θ₂]

/-- **Theorem 3.5** (`arXiv:2101.02593v1`, Section 3, `thm:4circlesEqualAngles`, Figure
`fig:4circlesEqualAngles`): let cevians `AD` (`Sbtw ℝ B D C`) and `CF` (`Sbtw ℝ A F B`) of
`△ABC` inscribed in circle `C_circ` satisfy `∠ B F C = ∠ B D A`, and extend them to meet
`C_circ` at `D'` and `F'`. Let `w₁, w₂` be the inradii of skewed sectors `BDD'` and `BFF'`, and
`r₁, r₂` be the inradii of `△BDD'` and `△BFF'`. Then `w₁ / r₁ = w₂ / r₂`. -/
theorem fourCirclesEqualAngles {C_circ : Sphere Plane} {A B C D F : Plane}
    (hR : 0 < C_circ.radius) (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hBDC : Sbtw ℝ B D C) (hAFB : Sbtw ℝ A F B)
    (hang_eq : ∠ B F C = ∠ B D A) :
    let D' := C_circ.secondInter A (D -ᵥ A)
    let F' := C_circ.secondInter C (F -ᵥ C)
    let hABC_cab : ¬ Collinear ℝ ({C, A, B} : Set Plane) := by
      have hset : ({C, A, B} : Set Plane) = {A, B, C} := by ext x; simp [or_comm, or_left_comm]
      rwa [hset]
    let hD := cevian_not_collinear hA hB hC hABC hBDC
    let hF := cevian_not_collinear hC hA hB hABC_cab hAFB
    skewedSectorInradius C_circ B D' D / (mkTriangle hD.2.2.1).inradius =
      skewedSectorInradius C_circ B F' F / (mkTriangle hF.2.2.2).inradius := by
  intro D' F' hABC_cab hD hF
  have hD_in : dist D C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hB hC hBDC
  have hF_in : dist F C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hA hB hAFB
  obtain ⟨hADD', hD'_mem⟩ := secondInter_sbtw_of_dist_lt hA hD_in
  obtain ⟨hCFF', hF'_mem⟩ := secondInter_sbtw_of_dist_lt hC hF_in
  have hsec1 : IsSkewedSector C_circ B D' D := ⟨hR, hB, hD'_mem, hD_in.le, hD.2.2.1⟩
  have hsec2 : IsSkewedSector C_circ B F' F := ⟨hR, hB, hF'_mem, hF_in.le, hF.2.2.2⟩
  have hwr1 := wrFormula hsec1 hD_in
  have hwr2 := wrFormula hsec2 hF_in
  have hB_opp_D : C_circ.secondInter B (D -ᵥ B) = C := secondInter_chord_eq_right hB hC hBDC
  have hD'_opp : C_circ.secondInter D' (D -ᵥ D') = A :=
    secondInter_chord_eq_right hD'_mem hA hADD'.symm
  have hB_opp_F : C_circ.secondInter B (F -ᵥ B) = A := secondInter_chord_eq_right hB hA hAFB.symm
  have hF'_opp : C_circ.secondInter F' (F -ᵥ F') = C :=
    secondInter_chord_eq_right hF'_mem hC hCFF'.symm
  rw [hB_opp_D, hD'_opp] at hwr1
  rw [hB_opp_F, hF'_opp] at hwr2
  have hnot_col_CAD : ¬ Collinear ℝ ({C, A, D} : Set Plane) := by
    have hset : ({C, A, D} : Set Plane) = {A, D, C} := by ext x; simp [or_comm, or_left_comm]
    rw [hset]; exact hD.2.1
  have hnot_col_ACF : ¬ Collinear ℝ ({A, C, F} : Set Plane) := by
    have hset : ({A, C, F} : Set Plane) = {C, F, A} := by ext x; simp [or_comm, or_left_comm]
    rw [hset]; exact hF.1
  have hsec_CAD : IsSkewedSector C_circ C A D := ⟨hR, hC, hA, hD_in.le, hnot_col_CAD⟩
  have hsec_ACF : IsSkewedSector C_circ A C F := ⟨hR, hA, hC, hF_in.le, hnot_col_ACF⟩
  have hφ_eq : arcAngle C_circ C A D = arcAngle C_circ A C F := by
    rw [(arcAngle_symm hsec_CAD).symm,
      arcAngle_eq_two_mul_inscribed_angle hsec_CAD.symm hB hBDC.symm,
      (arcAngle_symm hsec_ACF).symm,
      arcAngle_eq_two_mul_inscribed_angle hsec_ACF.symm hB hAFB,
      angle_comm C B A]
  have hα_eq : ∠ B D D' = ∠ B F F' := by
    have hs1 : ∠ A D B + ∠ D' D B = π := sbtw_angle_add_angle_eq_pi hADD' B
    have hs2 : ∠ C F B + ∠ F' F B = π := sbtw_angle_add_angle_eq_pi hCFF' B
    linarith [angle_comm B D A, angle_comm B D D', angle_comm B F C, angle_comm B F F']
  have hθ₁_rel : ∠ B D D' = arcAngle C_circ B D' D / 2 + arcAngle C_circ C A D / 2 := by
    have hθ₁ : arcAngle C_circ B D' D = 2 * ∠ D' C D := by
      rw [(arcAngle_symm hsec1).symm, arcAngle_eq_two_mul_inscribed_angle hsec1.symm hC hBDC]
      congr 1
      rw [angle_comm D' C B, angle_comm D' C D]
      exact (Sbtw.angle_eq_left D' hBDC.symm).symm
    have hφ₁ : arcAngle C_circ C A D = 2 * ∠ C D' D := by
      rw [arcAngle_eq_two_mul_inscribed_angle hsec_CAD hD'_mem hADD']
      congr 1
      rw [angle_comm C _ A, angle_comm C D' D]
      exact (Sbtw.angle_eq_left C hADD'.symm).symm
    have hCD'_ne : C ≠ D' := fun hcd ↦ hD.2.1 (by
      have hset : ({A, D, C} : Set Plane) = {A, D, D'} := by ext x; simp [hcd]
      rw [hset]
      have hset2 : ({A, D, D'} : Set Plane) = insert D {A, D'} := by ext x; simp; tauto
      rw [hset2, collinear_insert_iff_of_mem_affineSpan hADD'.1.mem_affineSpan]
      exact collinear_pair ℝ A D')
    have hCD_ne : C ≠ D := hBDC.right_ne
    have hD'D_ne : D' ≠ D := hADD'.right_ne
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hD'D_ne
    have hs_opp : ∠ C D D' + ∠ B D D' = π := by
      rw [add_comm]
      exact sbtw_angle_add_angle_eq_pi hBDC D'
    linarith [angle_comm D D' C]
  have hθ₂_rel : ∠ B F F' = arcAngle C_circ B F' F / 2 + arcAngle C_circ A C F / 2 := by
    have hθ₂ : arcAngle C_circ B F' F = 2 * ∠ F' A F := by
      rw [(arcAngle_symm hsec2).symm, arcAngle_eq_two_mul_inscribed_angle hsec2.symm hA hAFB.symm]
      congr 1
      rw [angle_comm F' A B, angle_comm F' A F]
      exact (Sbtw.angle_eq_left F' hAFB).symm
    have hφ₂ : arcAngle C_circ A C F = 2 * ∠ A F' F := by
      rw [arcAngle_eq_two_mul_inscribed_angle hsec_ACF hF'_mem hCFF']
      congr 1
      rw [angle_comm A _ C, angle_comm A F' F]
      exact (Sbtw.angle_eq_left A hCFF'.symm).symm
    have hAF'_ne : A ≠ F' := fun haf ↦ hF.1 (by
      have hset : ({C, F, A} : Set Plane) = {C, F, F'} := by ext x; simp [haf]
      rw [hset]
      have hset2 : ({C, F, F'} : Set Plane) = insert F {C, F'} := by ext x; simp; tauto
      rw [hset2, collinear_insert_iff_of_mem_affineSpan hCFF'.1.mem_affineSpan]
      exact collinear_pair ℝ C F')
    have hAF_ne : A ≠ F := hAFB.left_ne
    have hF'F_ne : F' ≠ F := hCFF'.right_ne
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hF'F_ne
    have hs_opp : ∠ A F F' + ∠ B F F' = π := sbtw_angle_add_angle_eq_pi hAFB F'
    linarith [angle_comm F F' A]
  have hθ_eq : arcAngle C_circ B D' D = arcAngle C_circ B F' F := by linarith
  rw [hwr1, hwr2, hφ_eq, hα_eq, hθ_eq]

/-- **Theorem 4.5** (`arXiv:2101.02593v1`, Section 4, `thm:side-Na`, Figures `fig:side-Na`,
`fig:side-Na-proof`): let `D` be the point on side `BC` (`Sbtw ℝ B D C`) of `△ABC` inscribed in
circle `C_circ` such that `dist A B + dist B D = dist A C + dist C D`. Let `w₁, w₂` be the
inradii of skewed sectors `ADB` and `ADC`. Then `w₁ = w₂`. -/
theorem sideNaEqualInradii {C_circ : Sphere Plane} {A B C D : Plane}
    (hR : 0 < C_circ.radius) (hA : A ∈ C_circ) (hB : B ∈ C_circ) (hC : C ∈ C_circ)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hBDC : Sbtw ℝ B D C)
    (hNa : dist A B + dist B D = dist A C + dist C D) :
    skewedSectorInradius C_circ A B D = skewedSectorInradius C_circ A C D := by
  have hD_in : dist D C_circ.center < C_circ.radius := dist_lt_of_sbtw_sphere hB hC hBDC
  obtain ⟨hADD', hD'_mem⟩ := secondInter_sbtw_of_dist_lt hA hD_in
  set D' := C_circ.secondInter A (D -ᵥ A)
  have h := cevian_not_collinear hA hB hC hABC hBDC
  have hD'BC : ¬ Collinear ℝ ({D', B, C} : Set Plane) := by
    intro hcol
    apply h.2.2.1
    have hD_span : D ∈ affineSpan ℝ ({D', B, C} : Set Plane) :=
      affineSpan_mono ℝ (Set.subset_insert D' {B, C}) hBDC.1.mem_affineSpan
    have hcol4 : Collinear ℝ (insert D ({D', B, C} : Set Plane)) :=
      (collinear_insert_iff_of_mem_affineSpan hD_span).2 hcol
    exact hcol4.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto)
  have h4 := fourCirclesOfCevian hR hD'_mem hB hC hD'BC hBDC
  dsimp only at h4
  have hA_opp : C_circ.secondInter D' (D -ᵥ D') = A :=
    secondInter_chord_eq_right hD'_mem hA hADD'.symm
  simp only [hA_opp] at h4
  have h_not_col_ABD : ¬ Collinear ℝ ({A, B, D} : Set Plane) := by
    have hset : ({A, B, D} : Set Plane) = {A, D, B} := by ext x; simp [or_comm]
    rw [hset]; exact h.1
  have h_not_col_ACD : ¬ Collinear ℝ ({A, C, D} : Set Plane) := by
    have hset : ({A, C, D} : Set Plane) = {A, D, C} := by ext x; simp [or_comm]
    rw [hset]; exact h.2.1
  have hsec_ABD : IsSkewedSector C_circ A B D := ⟨hR, hA, hB, hD_in.le, h_not_col_ABD⟩
  have hsec_ACD : IsSkewedSector C_circ A C D := ⟨hR, hA, hC, hD_in.le, h_not_col_ACD⟩
  rw [skewedSectorInradius_symm hsec_ACD, skewedSectorInradius_symm hsec_ABD] at h4
  set hD' := cevian_not_collinear hD'_mem hB hC hD'BC hBDC
  have hr_eq : (mkTriangle hD'.1).inradius = (mkTriangle hD'.2.1).inradius := by
    rw [mkTriangle_inradius_eq hD'.1, mkTriangle_inradius_eq hD'.2.1]
    rcases sbtw_iff_mem_image_Ioo_and_ne.1 hBDC with ⟨⟨t, ⟨ht0, ht1⟩, hD_line⟩, _⟩
    have hD_coord0 : D 0 = B 0 + t * (C 0 - B 0) := by
      have := congrArg (fun u : Plane ↦ u 0) hD_line
      simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, mul_comm, add_comm] using this.symm
    have hD_coord1 : D 1 = B 1 + t * (C 1 - B 1) := by
      have := congrArg (fun u : Plane ↦ u 1) hD_line
      simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, mul_comm, add_comm] using this.symm
    have hdet1 :
        |(D' 0 - B 0) * (D 1 - B 1) - (D' 1 - B 1) * (D 0 - B 0)| =
          t * |(D' 0 - B 0) * (C 1 - B 1) - (D' 1 - B 1) * (C 0 - B 0)| := by
      rw [hD_coord0, hD_coord1]
      have hp : (D' 0 - B 0) * (B 1 + t * (C 1 - B 1) - B 1) -
          (D' 1 - B 1) * (B 0 + t * (C 0 - B 0) - B 0) =
          t * ((D' 0 - B 0) * (C 1 - B 1) - (D' 1 - B 1) * (C 0 - B 0)) := by ring
      rw [hp, abs_mul, abs_of_pos ht0]
    have hdet2 :
        |(D' 0 - C 0) * (D 1 - C 1) - (D' 1 - C 1) * (D 0 - C 0)| =
          (1 - t) * |(D' 0 - B 0) * (C 1 - B 1) - (D' 1 - B 1) * (C 0 - B 0)| := by
      rw [hD_coord0, hD_coord1]
      have hp : (D' 0 - C 0) * (B 1 + t * (C 1 - B 1) - C 1) -
          (D' 1 - C 1) * (B 0 + t * (C 0 - B 0) - C 0) =
          -(1 - t) * ((D' 0 - B 0) * (C 1 - B 1) - (D' 1 - B 1) * (C 0 - B 0)) := by ring
      rw [hp, abs_mul, abs_neg, abs_of_pos (sub_pos.2 ht1)]
    have hBD_eq : dist B D = t * dist B C := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_plane, dist_sq_plane,
        hD_coord0, hD_coord1]
      ring
    have hCD_eq : dist C D = (1 - t) * dist B C := by
      rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.2 ht1.le) dist_nonneg), mul_pow,
        dist_sq_plane, dist_sq_plane, hD_coord0, hD_coord1]
      ring
    have hsim_side : ∀ {P₁ P₂ Q₁ Q₂ : Plane}
        (hn1 : ¬ Collinear ℝ ({P₁, P₂, D} : Set Plane))
        (hn2 : ¬ Collinear ℝ ({Q₁, Q₂, D} : Set Plane)),
        ∠ P₁ D P₂ = ∠ Q₁ D Q₂ →
        ∠ D P₁ P₂ = ∠ D Q₁ Q₂ →
        dist P₁ P₂ * dist Q₂ D = dist Q₁ Q₂ * dist P₂ D := by
      intro P₁ P₂ Q₁ Q₂ hn1 hn2 hangD hang1
      have hP₁P₂ : P₁ ≠ P₂ := fun heq ↦ hn1 (by
        have hset : ({P₁, P₂, D} : Set Plane) = {P₂, D} := by ext x; simp [heq]
        rw [hset]; exact collinear_pair ℝ P₂ D)
      have hP₁D : P₁ ≠ D := fun heq ↦ hn1 (by
        have hset : ({P₁, P₂, D} : Set Plane) = {P₂, D} := by ext x; simp [heq, or_comm]
        rw [hset]; exact collinear_pair ℝ P₂ D)
      have hP₂D : P₂ ≠ D := fun heq ↦ hn1 (by
        have hset : ({P₁, P₂, D} : Set Plane) = {P₁, D} := by ext x; simp [heq]
        rw [hset]; exact collinear_pair ℝ P₁ D)
      have hQ₁Q₂ : Q₁ ≠ Q₂ := fun heq ↦ hn2 (by
        have hset : ({Q₁, Q₂, D} : Set Plane) = {Q₂, D} := by ext x; simp [heq]
        rw [hset]; exact collinear_pair ℝ Q₂ D)
      have hQ₁D : Q₁ ≠ D := fun heq ↦ hn2 (by
        have hset : ({Q₁, Q₂, D} : Set Plane) = {Q₂, D} := by ext x; simp [heq, or_comm]
        rw [hset]; exact collinear_pair ℝ Q₂ D)
      have hQ₂D : Q₂ ≠ D := fun heq ↦ hn2 (by
        have hset : ({Q₁, Q₂, D} : Set Plane) = {Q₁, D} := by ext x; simp [heq]
        rw [hset]; exact collinear_pair ℝ Q₁ D)
      have hsum1 : ∠ P₁ D P₂ + ∠ D P₁ P₂ + ∠ D P₂ P₁ = π := by
        have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi P₁ hP₂D
        linarith [angle_comm P₁ D P₂, angle_comm D P₁ P₂, angle_comm D P₂ P₁]
      have hsum2 : ∠ Q₁ D Q₂ + ∠ D Q₁ Q₂ + ∠ D Q₂ Q₁ = π := by
        have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi Q₁ hQ₂D
        linarith [angle_comm Q₁ D Q₂, angle_comm D Q₁ Q₂, angle_comm D Q₂ Q₁]
      have hang2 : ∠ D P₂ P₁ = ∠ D Q₂ Q₁ := by linarith
      have ht1 := mkTriangle_inradius_trig hn1
      have ht2 := mkTriangle_inradius_trig hn2
      have hn1' : ¬ Collinear ℝ ({P₂, D, P₁} : Set Plane) := by
        have hset : ({P₂, D, P₁} : Set Plane) = {P₁, P₂, D} := by
          ext x; simp [or_comm, or_left_comm]
        rwa [hset]
      have hn2' : ¬ Collinear ℝ ({Q₂, D, Q₁} : Set Plane) := by
        have hset : ({Q₂, D, Q₁} : Set Plane) = {Q₁, Q₂, D} := by
          ext x; simp [or_comm, or_left_comm]
        rwa [hset]
      have ht1' := mkTriangle_inradius_trig hn1'
      have ht2' := mkTriangle_inradius_trig hn2'
      have hr1_eq : (mkTriangle hn1').inradius = (mkTriangle hn1).inradius := by
        rw [mkTriangle_inradius_eq hn1', mkTriangle_inradius_eq hn1, dist_comm D P₁, dist_comm P₂ D,
          dist_comm P₂ P₁]
        congr 1
        · congr 1; ring
        · ring
      have hr2_eq : (mkTriangle hn2').inradius = (mkTriangle hn2).inradius := by
        rw [mkTriangle_inradius_eq hn2', mkTriangle_inradius_eq hn2, dist_comm D Q₁, dist_comm Q₂ D,
          dist_comm Q₂ Q₁]
        congr 1
        · congr 1; ring
        · ring
      rw [hr1_eq, ht1] at ht1'
      rw [hr2_eq, ht2] at ht2'
      have hang_bounds_tri : ∀ {X Y Z : Plane}
          (hxyz : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
          (hxy : X ≠ Y) (hyz : Y ≠ Z) (hxz : X ≠ Z),
          0 < ∠ X Y Z ∧ ∠ X Y Z < π := by
        intro X Y Z hxyz hxy hyz hxz
        have hp : 0 < ∠ X Y Z := by
          refine lt_of_le_of_ne (angle_nonneg _ _ _) fun h0 ↦ hxyz ?_
          have h0' : ∠ X Y Z = 0 := h0.symm
          unfold EuclideanGeometry.angle at h0'
          rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
          rcases h0'.2 with ⟨r, _, hr⟩
          rw [collinear_iff_of_mem (Set.mem_insert_of_mem X (Set.mem_insert Y {Z}))]
          refine ⟨X -ᵥ Y, fun z hz ↦ ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨r, by rw [← hr, vsub_vadd]⟩
        have hl : ∠ X Y Z < π := by
          refine lt_of_le_of_ne (angle_le_pi _ _ _) fun hpi ↦ hxyz ?_
          unfold EuclideanGeometry.angle at hpi
          rw [InnerProductGeometry.angle_eq_pi_iff] at hpi
          rcases hpi.2 with ⟨r, _, hr⟩
          rw [collinear_iff_of_mem (Set.mem_insert_of_mem X (Set.mem_insert Y {Z}))]
          refine ⟨X -ᵥ Y, fun z hz ↦ ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with hzx | hzy | hzz
          · exact ⟨1, by rw [hzx, one_smul, vsub_vadd]⟩
          · exact ⟨0, by rw [hzy, zero_smul, zero_vadd]⟩
          · exact ⟨r, by rw [hzz, ← vsub_vadd Z Y, hr]⟩
        exact ⟨hp, hl⟩
      obtain ⟨hQD_pos, hQD_lt⟩ := hang_bounds_tri hn2 hQ₁Q₂ hQ₂D hQ₁D
      obtain ⟨hQ1_pos, hQ1_lt⟩ := hang_bounds_tri hn2 hQ₁Q₂ hQ₂D hQ₁D
      obtain ⟨hQ2_pos, hQ2_lt⟩ := hang_bounds_tri hn2 hQ₁Q₂ hQ₂D hQ₁D
      have hQ1_ang : 0 < ∠ D Q₁ Q₂ ∧ ∠ D Q₁ Q₂ < π := by
        have : ∠ D Q₁ Q₂ = ∠ Q₂ Q₁ D := angle_comm D Q₁ Q₂
        rw [this]
        have hn2_swap : ¬ Collinear ℝ ({Q₂, Q₁, D} : Set Plane) := by
          have hset : ({Q₂, Q₁, D} : Set Plane) = {Q₁, Q₂, D} := Set.insert_comm Q₂ Q₁ {D}
          rwa [hset]
        exact hang_bounds_tri hn2_swap hQ₁Q₂.symm hQ₁D hQ₂D
      have hQ2_ang : 0 < ∠ D Q₂ Q₁ ∧ ∠ D Q₂ Q₁ < π := by
        have : ∠ D Q₂ Q₁ = ∠ Q₁ Q₂ D := angle_comm D Q₂ Q₁
        rw [this]
        exact hang_bounds_tri hn2 hQ₁Q₂ hQ₂D hQ₁D
      have hQD_ang : 0 < ∠ Q₁ D Q₂ ∧ ∠ Q₁ D Q₂ < π := by
        have hn2_rot : ¬ Collinear ℝ ({Q₁, D, Q₂} : Set Plane) := by
          have hset : ({Q₁, D, Q₂} : Set Plane) = {Q₁, Q₂, D} := by
            ext x; simp [or_comm, or_left_comm]
          rwa [hset]
        exact hang_bounds_tri hn2_rot hQ₁D hQ₂D.symm hQ₁Q₂
      have hs1_ne : Real.sin (∠ D Q₁ Q₂ / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hQ1_ang.1]) (by linarith [hQ1_ang.2])).ne'
      have hc1_ne : Real.cos (∠ Q₁ D Q₂ / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hQD_ang.1], by linarith [hQD_ang.2]⟩).ne'
      have hc2_ne : Real.cos (∠ D Q₁ Q₂ / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hQ1_ang.1], by linarith [hQ1_ang.2]⟩).ne'
      have hs2_ne : Real.sin (∠ D Q₂ Q₁ / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hQ2_ang.1]) (by linarith [hQ2_ang.2])).ne'
      rw [hangD, hang1, hang2] at ht1'
      have ha1 : ∠ P₁ P₂ D = ∠ D Q₂ Q₁ := by rw [angle_comm P₁ P₂ D, hang2]
      have ha2 : ∠ P₂ P₁ D = ∠ D Q₁ Q₂ := by rw [angle_comm P₂ P₁ D, hang1]
      have ha4 : ∠ Q₂ Q₁ D = ∠ D Q₁ Q₂ := angle_comm Q₂ Q₁ D
      rw [ha1, ha2] at ht1'
      rw [ha4] at ht2'
      rw [div_eq_div_iff hc1_ne hc2_ne] at ht1' ht2'
      have hpos_prod : Real.sin (∠ D Q₂ Q₁ / 2) * Real.sin (∠ D Q₁ Q₂ / 2) *
          Real.cos (∠ D Q₁ Q₂ / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hs2_ne hs1_ne) hc2_ne
      apply mul_right_cancel₀ hpos_prod
      calc
        dist P₁ P₂ * dist Q₂ D * (Real.sin (∠ D Q₂ Q₁ / 2) * Real.sin (∠ D Q₁ Q₂ / 2) *
            Real.cos (∠ D Q₁ Q₂ / 2))
            = (dist P₁ P₂ * Real.sin (∠ D Q₁ Q₂ / 2) * Real.sin (∠ D Q₂ Q₁ / 2) *
                Real.cos (∠ D Q₁ Q₂ / 2)) * dist Q₂ D := by ring
        _ = (dist P₂ D * Real.sin (∠ D Q₂ Q₁ / 2) * Real.sin (∠ Q₁ D Q₂ / 2) *
                Real.cos (∠ Q₁ D Q₂ / 2)) * dist Q₂ D := by rw [ht1']
        _ = (dist Q₂ D * Real.sin (∠ Q₁ Q₂ D / 2) * Real.sin (∠ Q₁ D Q₂ / 2) *
                Real.cos (∠ Q₁ D Q₂ / 2)) * dist P₂ D := by rw [angle_comm D Q₂ Q₁]; ring
        _ = (dist Q₁ Q₂ * Real.sin (∠ D Q₁ Q₂ / 2) * Real.sin (∠ D Q₂ Q₁ / 2) *
                Real.cos (∠ D Q₁ Q₂ / 2)) * dist P₂ D := by rw [ht2']
        _ = dist Q₁ Q₂ * dist P₂ D * (Real.sin (∠ D Q₂ Q₁ / 2) * Real.sin (∠ D Q₁ Q₂ / 2) *
            Real.cos (∠ D Q₁ Q₂ / 2)) := by ring
    have h_vert_1 : ∠ A D B = ∠ C D D' := by
      have hs1 : ∠ A D B + ∠ D' D B = π := sbtw_angle_add_angle_eq_pi hADD' B
      have hs2 : ∠ C D D' + ∠ B D D' = π := by
        rw [add_comm]
        exact sbtw_angle_add_angle_eq_pi hBDC D'
      rw [angle_comm B D D'] at hs2
      linarith
    have h_vert_2 : ∠ A D C = ∠ B D D' := by
      have hs1 : ∠ A D C + ∠ D' D C = π := sbtw_angle_add_angle_eq_pi hADD' C
      have hs2 : ∠ C D D' + ∠ B D D' = π := by
        rw [add_comm]
        exact sbtw_angle_add_angle_eq_pi hBDC D'
      rw [angle_comm C D D'] at hs2
      linarith
    have h_ang_AB : ∠ D A B = ∠ D C D' :=
      inscribed_angle_crossed_chords hR hB hC hD'_mem hA hBDC hADD'.symm h.2.2.1
    have h_ang_BA : ∠ D B A = ∠ D D' C :=
      inscribed_angle_crossed_chords hR hA hD'_mem hC hB hADD' hBDC.symm h_not_col_ACD
    have h_ang_AC : ∠ D A C = ∠ D B D' :=
      inscribed_angle_crossed_chords hR hC hB hD'_mem hA hBDC.symm hADD'.symm h.2.2.2
    have hn_BA_D : ¬ Collinear ℝ ({B, A, D} : Set Plane) := by
      have hset : ({B, A, D} : Set Plane) = {A, D, B} := by ext x; simp [or_comm, or_left_comm]
      rw [hset]; exact h.1
    have hn_D'C_D : ¬ Collinear ℝ ({D', C, D} : Set Plane) := by
      have hset : ({D', C, D} : Set Plane) = {C, D', D} := Set.insert_comm D' C {D}
      rw [hset]; exact h.2.2.2
    have hn_D'B_D : ¬ Collinear ℝ ({D', B, D} : Set Plane) := by
      have hset : ({D', B, D} : Set Plane) = {B, D', D} := Set.insert_comm D' B {D}
      rw [hset]; exact h.2.2.1
    have hs1 := hsim_side h_not_col_ABD h.2.2.2 h_vert_1 h_ang_AB
    have hs2 := hsim_side hn_BA_D hn_D'C_D
      (by rw [angle_comm B D A, angle_comm D' D C]; exact h_vert_1) h_ang_BA
    have hs3 := hsim_side h_not_col_ACD h.2.2.1 h_vert_2 h_ang_AC
    have hAD_ne : dist A D ≠ 0 := dist_ne_zero.2 hADD'.left_ne
    have hBC_ne : dist B C ≠ 0 := dist_ne_zero.2 hBDC.left_ne_right
    have hD'C_mul : dist D' C * dist A D = dist A B * dist C D := by
      rw [dist_comm B A] at hs2
      exact hs2.symm
    have hD'C_val : dist D' C = dist A B * dist C D / dist A D := by
      rw [eq_div_iff hAD_ne]
      exact hD'C_mul
    have hD'B_val : dist D' B = dist A C * dist B D / dist A D := by
      rw [eq_div_iff hAD_ne, dist_comm D' B]
      have hCD_ne : dist C D ≠ 0 := dist_ne_zero.2 hBDC.right_ne
      have hmul : (dist A C * dist D' D) * dist A D = (dist B D' * dist C D) * dist A D :=
        congrArg (· * dist A D) hs3
      have hsub : dist D' D * dist A D = dist B D * dist C D := by
        have hAB_ne : dist A B ≠ 0 := dist_ne_zero.2 hsec_ABD.left_ne_right
        apply mul_left_cancel₀ hAB_ne
        calc
          dist A B * (dist D' D * dist A D) = (dist A B * dist D' D) * dist A D := by ring
          _ = (dist C D' * dist B D) * dist A D := by rw [hs1]
          _ = (dist D' C * dist A D) * dist B D := by rw [dist_comm C D']; ring
          _ = (dist A B * dist C D) * dist B D := by rw [hD'C_mul]
          _ = dist A B * (dist B D * dist C D) := by ring
      apply mul_left_cancel₀ hCD_ne
      calc
        dist C D * (dist B D' * dist A D) = (dist B D' * dist C D) * dist A D := by ring
        _ = dist A C * (dist D' D * dist A D) := by linear_combination -hmul
        _ = dist A C * (dist B D * dist C D) := by rw [hsub]
        _ = dist C D * (dist A C * dist B D) := by ring
    have hDD'_val : dist D' D = dist B D * dist C D / dist A D := by
      rw [eq_div_iff hAD_ne]
      have hAB_ne : dist A B ≠ 0 := dist_ne_zero.2 hsec_ABD.left_ne_right
      apply mul_left_cancel₀ hAB_ne
      calc
        dist A B * (dist D' D * dist A D) = (dist A B * dist D' D) * dist A D := by ring
        _ = (dist C D' * dist B D) * dist A D := by rw [hs1]
        _ = (dist D' C * dist A D) * dist B D := by rw [dist_comm C D']; ring
        _ = (dist A B * dist C D) * dist B D := by rw [hD'C_mul]
        _ = dist A B * (dist B D * dist C D) := by ring
    rw [hdet1, hdet2, dist_comm D B, dist_comm D C, hD'B_val, hD'C_val, hDD'_val,
      hBD_eq, hCD_eq]
    rw [hBD_eq, hCD_eq] at hNa
    have h1t_ne : 1 - t ≠ 0 := (sub_pos.2 ht1).ne'
    field_simp [ht0.ne', h1t_ne, hBC_ne, hAD_ne]
    set Δ := |(D' 0 - B 0) * (C 1 - B 1) - (D' 1 - B 1) * (C 0 - B 0)|
    linear_combination Δ * hNa
  rw [hr_eq] at h4
  have hw1_ne : skewedSectorInradius C_circ A B D ≠ 0 := (skewedSectorInradius_pos hsec_ABD).ne'
  have hw2_ne : skewedSectorInradius C_circ A C D ≠ 0 := (skewedSectorInradius_pos hsec_ACD).ne'
  have hr_ne : (mkTriangle hD'.2.1).inradius ≠ 0 := (Affine.Simplex.inradius_pos _).ne'
  field_simp [hw1_ne, hw2_ne, hr_ne] at h4
  apply mul_right_cancel₀ hr_ne
  linear_combination h4

end Papers.arxiv_2101_02593
