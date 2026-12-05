module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Magaud, "Integrating an Automated
   Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant", arXiv:2107.05493,
   https://arxiv.org/abs/2107.05493, DOI: https://doi.org/10.4204/EPTCS.336.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05493.RankSpace

/-!
# Synthetic Projective Incidence Geometry and Matroid Rank Equivalence

This module formalizes the bridge between the synthetic incidence description of projective
geometry and the combinatorial matroid-rank description from Section 2 (`main.tex:116-185`)
of Nicolas Magaud, *Integrating an Automated Prover for Projective Geometry as a New Tactic in
the Coq Proof Assistant* (`arXiv:2107.05493`, PxTP 2021).

## Main definitions

- `Papers.arxiv_2107_05493.RankTwoFlat`: lines as rank-2 closures `{P | rk [A, B, P] = 2}` in a
  simple list-matroid rank space, with `SetLike` incidence membership `P ∈ l`.
- `Papers.arxiv_2107_05493.ProjLine`: lines in a `ProjectiveRankSpace3D`.
- `Papers.arxiv_2107_05493.Collinear`: synthetic collinearity of three points (`∃ l, A ∈ l ∧
  B ∈ l ∧ C ∈ l`).

## Main results

- `Papers.arxiv_2107_05493.RankTwoFlat.existsUnique_of_ne`: any two distinct points determine a
  unique line.
- `Papers.arxiv_2107_05493.three_points_on_line_synthetic_iff_rk`: exact equivalence between
  the synthetic "every line has at least three distinct points" axiom (`main.tex:129-131`) and
  its combinatorial matroid-rank formulation (`main.tex:135`).
- `Papers.arxiv_2107_05493.ProjLine.three_distinct_points`: every line in a
  `ProjectiveRankSpace3D` contains at least three pairwise distinct points (`main.tex:129-131`).
- `Papers.arxiv_2107_05493.ProjLine.coplanar_lines_intersect`: any two coplanar lines in a
  `ProjectiveRankSpace3D` intersect (`main.tex:120-121, 442-445`).
- `Papers.arxiv_2107_05493.collinear_iff_rk_le_two` and
  `collinear_iff_rk_eq_two_of_ne`: rank characterizations of collinearity (`main.tex:174-176`).
- `Papers.arxiv_2107_05493.desargues_3d` and `desargues_3d_exists`: 3D Desargues' theorem in
  any `ProjectiveRankSpace3D` (`main.tex:185`).
-/

public section

namespace Papers.arxiv_2107_05493

/-! ### 1. Rank-2 Flats (Lines) in Simple List Matroids (`main.tex:124-136`) -/

section RankTwoFlats

variable {Point : Type*}

/-- Simplicity predicate on a `ListMatroid`: singletons have rank at least `1` and pairs of
distinct points have rank at least `2` (`rk_singleton_ge`, `rk_couple_ge`, `main.tex:432-435`). -/
structure IsSimpleListMatroid (M : ListMatroid Point) : Prop where
  /-- Every singleton has rank at least `1`. -/
  rk_singleton_ge : ∀ A : Point, 1 ≤ M.rk [A]
  /-- Every pair of distinct points has rank at least `2`. -/
  rk_couple_ge : ∀ A B : Point, A ≠ B → 2 ≤ M.rk [A, B]

/-- Every `ProjectiveRankSpace3D` is simple. -/
theorem ProjectiveRankSpace3D.isSimple (S : ProjectiveRankSpace3D Point) :
    IsSimpleListMatroid S.toListMatroid :=
  ⟨S.rk_singleton_ge, S.rk_couple_ge⟩

namespace IsSimpleListMatroid

variable {M : ListMatroid Point}

/-- Singletons have exact rank `1`. -/
theorem rk_singleton_eq_one (hM : IsSimpleListMatroid M) (A : Point) : M.rk [A] = 1 :=
  le_antisymm (M.matroid1_b [A]) (hM.rk_singleton_ge A)

/-- Distinct pairs have exact rank `2`. -/
theorem rk_pair_eq_two_of_ne (hM : IsSimpleListMatroid M) {A B : Point} (hAB : A ≠ B) :
    M.rk [A, B] = 2 :=
  le_antisymm (M.matroid1_b [A, B]) (hM.rk_couple_ge A B hAB)

/-- Two points have rank `2` iff they are distinct. -/
theorem rk_pair_eq_two_iff (hM : IsSimpleListMatroid M) (A B : Point) :
    M.rk [A, B] = 2 ↔ A ≠ B := by
  refine ⟨fun h hab ↦ ?_, hM.rk_pair_eq_two_of_ne⟩
  subst hab
  have h1 : M.rk [A, A] = M.rk [A] := M.rk_eq_of_mem_iff fun x ↦ by simp
  rw [h1, hM.rk_singleton_eq_one] at h
  omega

/-- Exchange lemma for rank-2 closures: any two distinct points `P, Q` in the rank-2 closure of
`[A, B]` generate the exact same rank-2 closure. -/
theorem rk_line_exchange (hM : IsSimpleListMatroid M) {A B P Q : Point}
    (hAB : A ≠ B) (hPQ : P ≠ Q)
    (hP : M.rk [A, B, P] = 2) (hQ : M.rk [A, B, Q] = 2) (X : Point) :
    M.rk [P, Q, X] = 2 ↔ M.rk [A, B, X] = 2 := by
  have hAB2 : M.rk [A, B] = 2 := hM.rk_pair_eq_two_of_ne hAB
  have hPQ2 : M.rk [P, Q] = 2 := hM.rk_pair_eq_two_of_ne hPQ
  have hABPQ : M.rk [A, B, P, Q] = 2 := by
    have hsub := M.rk_add_rk_le_of_subset
      (U := [A, B, P, Q]) (I := [A, B]) (X := [A, B, P]) (Y := [A, B, Q])
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    have hge : 2 ≤ M.rk [A, B, P, Q] := by
      rw [← hAB2]
      exact M.matroid2 _ _ fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    omega
  refine ⟨fun hPQX ↦ ?_, fun hABX ↦ ?_⟩
  · have hsub := M.rk_add_rk_le_of_subset
      (U := [A, B, X]) (I := [P, Q]) (X := [A, B, P, Q]) (Y := [P, Q, X])
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    have hge : 2 ≤ M.rk [A, B, X] := by
      rw [← hAB2]
      exact M.matroid2 _ _ fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    omega
  · have hsub := M.rk_add_rk_le_of_subset
      (U := [P, Q, X]) (I := [A, B]) (X := [A, B, P, Q]) (Y := [A, B, X])
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    have hge : 2 ≤ M.rk [P, Q, X] := by
      rw [← hPQ2]
      exact M.matroid2 _ _ fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    omega

end IsSimpleListMatroid

/-- A synthetic line (rank-2 flat) in a list-matroid rank space `M`: the set of points `{P |
M.rk [A, B, P] = 2}` spanned by some pair of distinct points `A ≠ B`. -/
@[ext]
structure RankTwoFlat (M : ListMatroid Point) where
  /-- The underlying set of points incident to the line. -/
  carrier : Set Point
  /-- Existence of two distinct points generating the line as their rank-2 closure. -/
  exists_span : ∃ A B : Point, A ≠ B ∧ carrier = {P : Point | M.rk [A, B, P] = 2}

instance instSetLikeRankTwoFlat (M : ListMatroid Point) : SetLike (RankTwoFlat M) Point where
  coe l := l.carrier
  coe_injective _ _ h := RankTwoFlat.ext h

namespace RankTwoFlat

variable {M : ListMatroid Point}

/-- The line spanned by two distinct points `A ≠ B`. -/
def lineOf (M : ListMatroid Point) (A B : Point) (hAB : A ≠ B) : RankTwoFlat M where
  carrier := {P : Point | M.rk [A, B, P] = 2}
  exists_span := ⟨A, B, hAB, rfl⟩

/-- Incidence membership on `lineOf M A B hAB`. -/
@[simp]
theorem mem_lineOf_iff (M : ListMatroid Point) {A B : Point} (hAB : A ≠ B) (P : Point) :
    P ∈ lineOf M A B hAB ↔ M.rk [A, B, P] = 2 :=
  Iff.rfl

/-- `A` lies on `lineOf M A B hAB` in any simple list matroid. -/
theorem left_mem_lineOf (hM : IsSimpleListMatroid M) {A B : Point} (hAB : A ≠ B) :
    A ∈ lineOf M A B hAB := by
  change M.rk [A, B, A] = 2
  rw [M.rk_eq_of_mem_iff (Y := [A, B]) fun x ↦ by simp; tauto]
  exact hM.rk_pair_eq_two_of_ne hAB

/-- `B` lies on `lineOf M A B hAB` in any simple list matroid. -/
theorem right_mem_lineOf (hM : IsSimpleListMatroid M) {A B : Point} (hAB : A ≠ B) :
    B ∈ lineOf M A B hAB := by
  change M.rk [A, B, B] = 2
  rw [M.rk_eq_of_mem_iff (Y := [A, B]) fun x ↦ by simp]
  exact hM.rk_pair_eq_two_of_ne hAB

/-- Any line containing two distinct points `P ≠ Q` equals `lineOf M P Q hPQ`. -/
theorem eq_lineOf_of_mem (hM : IsSimpleListMatroid M) {l : RankTwoFlat M} {P Q : Point}
    (hPQ : P ≠ Q) (hP : P ∈ l) (hQ : Q ∈ l) : l = lineOf M P Q hPQ := by
  obtain ⟨A, B, hAB, hcar⟩ := l.exists_span
  have hP' : M.rk [A, B, P] = 2 := by
    have : P ∈ l.carrier := hP
    rw [hcar] at this
    exact this
  have hQ' : M.rk [A, B, Q] = 2 := by
    have : Q ∈ l.carrier := hQ
    rw [hcar] at this
    exact this
  ext X
  change X ∈ l.carrier ↔ M.rk [P, Q, X] = 2
  rw [hcar, Set.mem_ofPred_eq]
  exact (hM.rk_line_exchange hAB hPQ hP' hQ' X).symm

/-- Through any two distinct points there passes a unique line. -/
theorem existsUnique_of_ne (hM : IsSimpleListMatroid M) {A B : Point} (hAB : A ≠ B) :
    ∃! l : RankTwoFlat M, A ∈ l ∧ B ∈ l :=
  ⟨lineOf M A B hAB, ⟨left_mem_lineOf hM hAB, right_mem_lineOf hM hAB⟩,
    fun _ ⟨hA, hB⟩ ↦ eq_lineOf_of_mem hM hAB hA hB⟩

/-- Two lines sharing two distinct points coincide. -/
theorem eq_of_mem_of_mem_of_ne (hM : IsSimpleListMatroid M) {l₁ l₂ : RankTwoFlat M}
    {A B : Point} (hAB : A ≠ B) (hA₁ : A ∈ l₁) (hB₁ : B ∈ l₁)
    (hA₂ : A ∈ l₂) (hB₂ : B ∈ l₂) : l₁ = l₂ :=
  (eq_lineOf_of_mem hM hAB hA₁ hB₁).trans (eq_lineOf_of_mem hM hAB hA₂ hB₂).symm

end RankTwoFlat

/-- Equivalence between the synthetic "every line has at least three distinct points" statement
(`main.tex:129-131`) and the combinatorial matroid-rank statement (`main.tex:135`) on any
simple list matroid. -/
theorem three_points_on_line_synthetic_iff_rk {M : ListMatroid Point}
    (hM : IsSimpleListMatroid M) :
    (∀ l : RankTwoFlat M, ∃ A B C : Point,
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l) ↔
    (∀ A B : Point, M.rk [A, B] = 2 →
      ∃ C : Point, M.rk [A, B, C] = 2 ∧ M.rk [B, C] = 2 ∧ M.rk [A, C] = 2) := by
  refine ⟨fun hsyn A B hAB2 ↦ ?_, fun hrk l ↦ ?_⟩
  · have hAB : A ≠ B := (hM.rk_pair_eq_two_iff A B).mp hAB2
    obtain ⟨P, Q, R, hPQ, hQR, hPR, hPl, hQl, hRl⟩ := hsyn (RankTwoFlat.lineOf M A B hAB)
    by_cases hPA : P = A
    · by_cases hQB : Q = B
      · refine ⟨R, hRl, hM.rk_pair_eq_two_of_ne ?_, hM.rk_pair_eq_two_of_ne ?_⟩
        · exact fun h ↦ hQR (hQB.trans h)
        · exact fun h ↦ hPR (hPA.trans h)
      · refine ⟨Q, hQl, hM.rk_pair_eq_two_of_ne (Ne.symm hQB), hM.rk_pair_eq_two_of_ne ?_⟩
        exact fun h ↦ hPQ (hPA.trans h)
    · by_cases hPB : P = B
      · by_cases hQA : Q = A
        · refine ⟨R, hRl, hM.rk_pair_eq_two_of_ne ?_, hM.rk_pair_eq_two_of_ne ?_⟩
          · exact fun h ↦ hPR (hPB.trans h)
          · exact fun h ↦ hQR (hQA.trans h)
        · refine ⟨Q, hQl, hM.rk_pair_eq_two_of_ne ?_, hM.rk_pair_eq_two_of_ne (Ne.symm hQA)⟩
          exact fun h ↦ hPQ (hPB.trans h)
      · exact ⟨P, hPl, hM.rk_pair_eq_two_of_ne (Ne.symm hPB),
          hM.rk_pair_eq_two_of_ne (Ne.symm hPA)⟩
  · obtain ⟨A, B, hAB, hcar⟩ := l.exists_span
    obtain ⟨C, hABC, hBC, hAC⟩ := hrk A B (hM.rk_pair_eq_two_of_ne hAB)
    have hl_eq : l = RankTwoFlat.lineOf M A B hAB := RankTwoFlat.ext hcar
    refine ⟨A, B, C, hAB, (hM.rk_pair_eq_two_iff B C).mp hBC,
      (hM.rk_pair_eq_two_iff A C).mp hAC, ?_, ?_, ?_⟩
    · rw [hl_eq]; exact RankTwoFlat.left_mem_lineOf hM hAB
    · rw [hl_eq]; exact RankTwoFlat.right_mem_lineOf hM hAB
    · rw [hl_eq]; exact hABC

end RankTwoFlats

/-! ### 2. Synthetic Projective Properties of `ProjectiveRankSpace3D` (`main.tex:117-185`) -/

section ProjSpace3D

variable {Point : Type*}

/-- Lines in a 3D projective rank space `S`, defined as rank-2 flats of `S.toListMatroid`. -/
abbrev ProjLine (S : ProjectiveRankSpace3D Point) :=
  RankTwoFlat S.toListMatroid

/-- Synthetic collinearity of three points in `S`: there exists a line containing all three. -/
def Collinear (S : ProjectiveRankSpace3D Point) (A B C : Point) : Prop :=
  ∃ l : ProjLine S, A ∈ l ∧ B ∈ l ∧ C ∈ l

/-- Every line in a `ProjectiveRankSpace3D` contains at least three pairwise distinct points
(`main.tex:129-131`). -/
theorem ProjLine.three_distinct_points (S : ProjectiveRankSpace3D Point) (l : ProjLine S) :
    ∃ A B C : Point, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l :=
  (three_points_on_line_synthetic_iff_rk S.isSimple).mpr
    (fun A B _ ↦ S.rk_three_points_on_lines A B) l

/-- Two coplanar lines in a `ProjectiveRankSpace3D` always intersect
(`main.tex:120-121, 442-445`). -/
theorem ProjLine.coplanar_lines_intersect (S : ProjectiveRankSpace3D Point)
    {l₁ l₂ : ProjLine S} {A B C D : Point}
    (hAB : A ≠ B) (hCD : C ≠ D)
    (hA : A ∈ l₁) (hB : B ∈ l₁) (hC : C ∈ l₂) (hD : D ∈ l₂)
    (hcopl : S.rk [A, B, C, D] ≤ 3) :
    ∃ J : Point, J ∈ l₁ ∧ J ∈ l₂ := by
  obtain ⟨J, hABJ, hCDJ⟩ := S.rk_inter A B C D hcopl
  have hl₁ : l₁ = RankTwoFlat.lineOf S.toListMatroid A B hAB :=
    RankTwoFlat.eq_lineOf_of_mem S.isSimple hAB hA hB
  have hl₂ : l₂ = RankTwoFlat.lineOf S.toListMatroid C D hCD :=
    RankTwoFlat.eq_lineOf_of_mem S.isSimple hCD hC hD
  exact ⟨J, hl₁ ▸ hABJ, hl₂ ▸ hCDJ⟩

/-- Rank characterization of collinearity: three points are collinear iff `S.rk [A, B, C] ≤ 2`
(`main.tex:175-176`). -/
theorem collinear_iff_rk_le_two (S : ProjectiveRankSpace3D Point) (A B C : Point) :
    Collinear S A B C ↔ S.rk [A, B, C] ≤ 2 := by
  refine ⟨fun ⟨l, hA, hB, hC⟩ ↦ ?_, fun hrk ↦ ?_⟩
  · obtain ⟨P, Q, hPQ, hcar⟩ := l.exists_span
    have hA' : S.rk [P, Q, A] = 2 := by simpa [hcar] using (show A ∈ l.carrier from hA)
    have hB' : S.rk [P, Q, B] = 2 := by simpa [hcar] using (show B ∈ l.carrier from hB)
    have hC' : S.rk [P, Q, C] = 2 := by simpa [hcar] using (show C ∈ l.carrier from hC)
    have hPQ2 : S.rk [P, Q] = 2 := S.rk_pair_eq_two_of_ne hPQ
    have hAB : S.rk [P, Q, A, B] ≤ 2 := by
      have hsub := S.toListMatroid.rk_add_rk_le_of_subset
        (U := [P, Q, A, B]) (I := [P, Q]) (X := [P, Q, A]) (Y := [P, Q, B])
        (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
        (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      omega
    have hABC : S.rk [P, Q, A, B, C] ≤ 2 := by
      have hsub := S.toListMatroid.rk_add_rk_le_of_subset
        (U := [P, Q, A, B, C]) (I := [P, Q]) (X := [P, Q, A, B]) (Y := [P, Q, C])
        (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
        (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      omega
    have hmono : S.rk [A, B, C] ≤ S.rk [P, Q, A, B, C] :=
      S.matroid2 [A, B, C] [P, Q, A, B, C] fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    exact hmono.trans hABC
  · by_cases hAB : A = B
    · subst hAB
      by_cases hAC : A = C
      · subst hAC
        obtain ⟨D, hDA⟩ := S.exists_ne_point A
        refine ⟨RankTwoFlat.lineOf S.toListMatroid A D hDA.symm, ?_, ?_, ?_⟩ <;>
          exact RankTwoFlat.left_mem_lineOf S.isSimple hDA.symm
      · refine ⟨RankTwoFlat.lineOf S.toListMatroid A C hAC,
          RankTwoFlat.left_mem_lineOf S.isSimple hAC,
          RankTwoFlat.left_mem_lineOf S.isSimple hAC,
          RankTwoFlat.right_mem_lineOf S.isSimple hAC⟩
    · have hge : 2 ≤ S.rk [A, B, C] := by
        refine (S.rk_couple_ge A B hAB).trans (S.matroid2 [A, B] [A, B, C] fun x hx ↦ ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
      have heq : S.rk [A, B, C] = 2 := le_antisymm hrk hge
      exact ⟨RankTwoFlat.lineOf S.toListMatroid A B hAB,
        RankTwoFlat.left_mem_lineOf S.isSimple hAB,
        RankTwoFlat.right_mem_lineOf S.isSimple hAB,
        heq⟩

/-- Three points (with at least two distinct, e.g. `A ≠ B`) are collinear iff `S.rk [A, B, C] = 2`
(`main.tex:175-176`). -/
theorem collinear_iff_rk_eq_two_of_ne (S : ProjectiveRankSpace3D Point) {A B : Point}
    (hAB : A ≠ B) (C : Point) :
    Collinear S A B C ↔ S.rk [A, B, C] = 2 := by
  rw [collinear_iff_rk_le_two]
  have hge : 2 ≤ S.rk [A, B, C] := by
    refine (S.rk_couple_ge A B hAB).trans (S.matroid2 [A, B] [A, B, C] fun x hx ↦ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  omega

/-! ### 3. 3D Desargues' Theorem in Rank Form (`main.tex:185`) -/

private lemma rk_plane_add_point_on_side (S : ProjectiveRankSpace3D Point)
    {A B C P : Point} (hABC : S.rk [A, B, C] = 3) (hABP : S.rk [A, B, P] = 2) :
    S.rk [A, B, C, P] = 3 := by
  have hAB_ge : 2 ≤ S.rk [A, B] := by
    have h1 := S.rk_cons_le C [A, B]
    have heq : S.rk (C :: [A, B]) = S.rk [A, B, C] :=
      S.toListMatroid.rk_eq_of_mem_iff fun x ↦ by simp; tauto
    omega
  have hsub := S.toListMatroid.rk_add_rk_le_of_subset
    (U := [A, B, C, P]) (I := [A, B]) (X := [A, B, C]) (Y := [A, B, P])
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
  have hge : 3 ≤ S.rk [A, B, C, P] := by
    rw [← hABC]
    exact S.matroid2 _ _ fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  omega

private lemma rk_plane_add_three_points (S : ProjectiveRankSpace3D Point)
    {A B C P Q R : Point} (hABC : S.rk [A, B, C] = 3)
    (hP : S.rk [A, B, P] = 2) (hQ : S.rk [A, C, Q] = 2) (hR : S.rk [B, C, R] = 2) :
    S.rk [A, B, C, P, Q, R] = 3 := by
  have hABCP : S.rk [A, B, C, P] = 3 := rk_plane_add_point_on_side S hABC hP
  have hABCQ : S.rk [A, B, C, Q] = 3 := by
    have h1 : S.rk [A, C, B] = 3 := by
      rw [S.toListMatroid.rk_eq_of_mem_iff (Y := [A, B, C]) fun x ↦ by simp; tauto]
      exact hABC
    have h2 := rk_plane_add_point_on_side S h1 hQ
    rw [S.toListMatroid.rk_eq_of_mem_iff (Y := [A, C, B, Q]) fun x ↦ by simp; tauto]
    exact h2
  have hABCR : S.rk [A, B, C, R] = 3 := by
    have h1 : S.rk [B, C, A] = 3 := by
      rw [S.toListMatroid.rk_eq_of_mem_iff (Y := [A, B, C]) fun x ↦ by simp; tauto]
      exact hABC
    have h2 := rk_plane_add_point_on_side S h1 hR
    rw [S.toListMatroid.rk_eq_of_mem_iff (Y := [B, C, A, R]) fun x ↦ by simp; tauto]
    exact h2
  have hPQ : S.rk [A, B, C, P, Q] = 3 := by
    have hsub := S.toListMatroid.rk_add_rk_le_of_subset
      (U := [A, B, C, P, Q]) (I := [A, B, C]) (X := [A, B, C, P]) (Y := [A, B, C, Q])
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
      (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    have hge : 3 ≤ S.rk [A, B, C, P, Q] := by
      rw [← hABC]
      exact S.matroid2 _ _ fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    omega
  have hsub := S.toListMatroid.rk_add_rk_le_of_subset
    (U := [A, B, C, P, Q, R]) (I := [A, B, C]) (X := [A, B, C, P, Q]) (Y := [A, B, C, R])
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
  have hge : 3 ≤ S.rk [A, B, C, P, Q, R] := by
    rw [← hABC]
    exact S.matroid2 _ _ fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  omega

/-- 3D Desargues' theorem in rank form (referenced in `main.tex:185`): if two non-degenerate
triangles `(A, B, C)` and `(A', B', C')` lie in distinct planes (`rk [A, B, C, A', B', C'] = 4`),
and `P, Q, R` lie on the respective pairs of corresponding side-lines, then `P, Q, R` are
collinear (`rk [P, Q, R] ≤ 2`). -/
theorem desargues_3d (S : ProjectiveRankSpace3D Point)
    {A B C A' B' C' P Q R : Point}
    (hABC : S.rk [A, B, C] = 3)
    (hA'B'C' : S.rk [A', B', C'] = 3)
    (hSpace : S.rk [A, B, C, A', B', C'] = 4)
    (hP1 : S.rk [A, B, P] = 2) (hP2 : S.rk [A', B', P] = 2)
    (hQ1 : S.rk [A, C, Q] = 2) (hQ2 : S.rk [A', C', Q] = 2)
    (hR1 : S.rk [B, C, R] = 2) (hR2 : S.rk [B', C', R] = 2) :
    Collinear S P Q R := by
  rw [collinear_iff_rk_le_two]
  have hPl1 : S.rk [A, B, C, P, Q, R] = 3 :=
    rk_plane_add_three_points S hABC hP1 hQ1 hR1
  have hPl2 : S.rk [A', B', C', P, Q, R] = 3 :=
    rk_plane_add_three_points S hA'B'C' hP2 hQ2 hR2
  have hsub := S.toListMatroid.rk_add_rk_le_of_subset
    (U := [A, B, C, A', B', C']) (I := [P, Q, R])
    (X := [A, B, C, P, Q, R]) (Y := [A', B', C', P, Q, R])
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
  omega

private lemma rk_four_le_three_of_perspective (S : ProjectiveRankSpace3D Point)
    {O A B A' B' : Point} (hOAA' : S.rk [O, A, A'] = 2) (hOBB' : S.rk [O, B, B'] = 2) :
    S.rk [A, B, A', B'] ≤ 3 := by
  have hO : 1 ≤ S.rk [O] := S.rk_singleton_ge O
  have hsub := S.toListMatroid.rk_add_rk_le_of_subset
    (U := [A, B, A', B']) (I := [O]) (X := [O, A, A']) (Y := [O, B, B'])
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
  omega

/-- Full existential 3D Desargues' theorem (`main.tex:185`): if two triangles `(A, B, C)` and
`(A', B', C')` in distinct planes are perspective from a point `O`, then the corresponding sides
intersect at points `P, Q, R` which are collinear. -/
theorem desargues_3d_exists (S : ProjectiveRankSpace3D Point)
    {O A B C A' B' C' : Point}
    (hABC : S.rk [A, B, C] = 3)
    (hA'B'C' : S.rk [A', B', C'] = 3)
    (hSpace : S.rk [A, B, C, A', B', C'] = 4)
    (hOAA' : S.rk [O, A, A'] = 2)
    (hOBB' : S.rk [O, B, B'] = 2)
    (hOCC' : S.rk [O, C, C'] = 2) :
    ∃ P Q R : Point,
      S.rk [A, B, P] = 2 ∧ S.rk [A', B', P] = 2 ∧
      S.rk [A, C, Q] = 2 ∧ S.rk [A', C', Q] = 2 ∧
      S.rk [B, C, R] = 2 ∧ S.rk [B', C', R] = 2 ∧
      Collinear S P Q R := by
  obtain ⟨P, hP1, hP2⟩ := S.rk_inter A B A' B' (rk_four_le_three_of_perspective S hOAA' hOBB')
  obtain ⟨Q, hQ1, hQ2⟩ := S.rk_inter A C A' C' (rk_four_le_three_of_perspective S hOAA' hOCC')
  obtain ⟨R, hR1, hR2⟩ := S.rk_inter B C B' C' (rk_four_le_three_of_perspective S hOBB' hOCC')
  exact ⟨P, Q, R, hP1, hP2, hQ1, hQ2, hR1, hR2,
    desargues_3d S hABC hA'B'C' hSpace hP1 hP2 hQ1 hQ2 hR1 hR2⟩

end ProjSpace3D

end Papers.arxiv_2107_05493
