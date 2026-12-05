module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00064.TourCase2
public import Papers.arxiv_2112_00064.Lemma2Note

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1, Linear-Time Constructive Builder, and Witnesses (`arXiv:2112.00064`)

This module finishes the proof of **Theorem 1** (`main.tex:102-105`,
`237-290`) of Ahmad Biniaz, *Acute Tours in the Plane* (`arXiv:2112.00064`):

* **Linear-time tour builder** (`buildAcuteTourLinear`, `buildAcuteTourLinear_spec`): given an
  equitable orthogonal partition `(o, u, v, L₁, L₂, L₃, L₄)` of a planar point set `S` of even size
  `n ≥ 20`, splits off `5` points per quadrant in `O(1)`, classifies the `5` quadruples in frame
  coordinates in `O(1)`, and directly interleaves the remaining quadrant lists via
  `buildCase1Counted` / `buildCase2Counted` (without scanning or mapping the tails) to produce a
  duplicate-free acute spanning tour in exact linear step count `n + 25` (`≤ n + 32`).
* **Theorem 1** (`main_thr`, `main.tex:102-105`): every set `S` of `n ≥ 20` points in the plane
  (`n` even) admits an acute spanning tour.
* **Concrete non-degenerate witnesses** (`nonvacuity_twenty_points`,
  `nonvacuity_concave_obtuse_quadruple`): intended-domain witnesses demonstrating joint
  non-vacuity of the hypotheses of Theorem 1, Lemma 1, Lemma 3, Lemma 4, repaired Lemma 2, and
  Observation 1.

## Main definitions

* `Papers.arxiv_2112_00064.buildAcuteTourLinear`
* `Papers.arxiv_2112_00064.witnessTwentyPoints`

## Main results

* `Papers.arxiv_2112_00064.buildAcuteTourLinear_spec`
* `Papers.arxiv_2112_00064.exists_acuteSpanningTour_of_balanced`
* `Papers.arxiv_2112_00064.main_thr`
* `Papers.arxiv_2112_00064.nonvacuity_twenty_points`
* `Papers.arxiv_2112_00064.nonvacuity_concave_obtuse_quadruple`

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021), Theorem 1 & Section 3.2.
-/

public section

namespace Papers.arxiv_2112_00064

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### `O(1)` head extraction and finite pigeonhole helpers -/

private def splitFive {α : Type*} : List α → Option ((Fin 5 → α) × List α)
  | a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: rest => some (![a₀, a₁, a₂, a₃, a₄], rest)
  | _ => none

private def dropTwoFromFive {α : Type*} (f : Fin 5 → α) (i j : Fin 5) : List α :=
  ((List.finRange 5).filter (fun idx ↦ decide (idx ≠ i ∧ idx ≠ j))).map f

private def dropThreeFromFive {α : Type*} (f : Fin 5 → α) (i j l : Fin 5) : List α :=
  ((List.finRange 5).filter (fun idx ↦ decide (idx ≠ i ∧ idx ≠ j ∧ idx ≠ l))).map f

private lemma dropTwoFromFive_length {α : Type*} (f : Fin 5 → α) {i j : Fin 5} (hij : i ≠ j) :
    (dropTwoFromFive f i j).length = 3 := by
  rw [dropTwoFromFive, List.length_map]
  revert i j hij; decide

private lemma dropThreeFromFive_length {α : Type*} (f : Fin 5 → α) {i j l : Fin 5}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (dropThreeFromFive f i j l).length = 2 := by
  rw [dropThreeFromFive, List.length_map]
  revert i j l hij hil hjl; decide

private lemma mem_dropTwoFromFive {α : Type*} {f : Fin 5 → α} {i j : Fin 5} {x : α} :
    x ∈ dropTwoFromFive f i j ↔ ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ f k = x := by
  simp only [dropTwoFromFive, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hki, hkj⟩, rfl⟩; exact ⟨k, hki, hkj, rfl⟩
  · rintro ⟨k, hki, hkj, rfl⟩; exact ⟨k, ⟨hki, hkj⟩, rfl⟩

private lemma mem_dropThreeFromFive {α : Type*} {f : Fin 5 → α} {i j l : Fin 5} {x : α} :
    x ∈ dropThreeFromFive f i j l ↔ ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ k ≠ l ∧ f k = x := by
  simp only [dropThreeFromFive, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hki, hkj, hkl⟩, rfl⟩; exact ⟨k, hki, hkj, hkl, rfl⟩
  · rintro ⟨k, hki, hkj, hkl, rfl⟩; exact ⟨k, ⟨hki, hkj, hkl⟩, rfl⟩

private lemma dropTwoFromFive_nodup {α : Type*} {f : Fin 5 → α} (hf : Function.Injective f)
    (i j : Fin 5) : (dropTwoFromFive f i j).Nodup :=
  (List.nodup_finRange 5).filter _ |>.map hf

private lemma dropThreeFromFive_nodup {α : Type*} {f : Fin 5 → α} (hf : Function.Injective f)
    (i j l : Fin 5) : (dropThreeFromFive f i j l).Nodup :=
  (List.nodup_finRange 5).filter _ |>.map hf

private lemma splitFive_of_length_ge {α : Type*} {L : List α} (h5 : 5 ≤ L.length) :
    ∃ (f : Fin 5 → α) (rest : List α),
      splitFive L = some (f, rest) ∧
      L.length = 5 + rest.length ∧
      (∀ x, x ∈ L ↔ (∃ k : Fin 5, f k = x) ∨ x ∈ rest) ∧
      (L.Nodup → Function.Injective f ∧ rest.Nodup ∧ ∀ k : Fin 5, f k ∉ rest) := by
  match L with
  | a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: rest =>
    refine ⟨![a₀, a₁, a₂, a₃, a₄], rest, rfl, by simp; omega, ?_, ?_⟩
    · intro x
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | hr)
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inl ⟨3, rfl⟩
        · exact Or.inl ⟨4, rfl⟩
        · exact Or.inr hr
      · rintro (⟨k, rfl⟩ | hr)
        · fin_cases k <;> simp
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))
    · intro hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨h01, h02, h03, h04, h0r⟩, ⟨h12, h13, h14, h1r⟩,
        ⟨h23, h24, h2r⟩, ⟨h34, h3r⟩, h4r, hrest⟩
      refine ⟨?_, hrest, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        all_goals
          first
            | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
            | exact absurd hij h04 | exact absurd hij.symm h01 | exact absurd hij h12
            | exact absurd hij h13 | exact absurd hij h14 | exact absurd hij.symm h02
            | exact absurd hij.symm h12 | exact absurd hij h23 | exact absurd hij h24
            | exact absurd hij.symm h03 | exact absurd hij.symm h13 | exact absurd hij.symm h23
            | exact absurd hij h34 | exact absurd hij.symm h04 | exact absurd hij.symm h14
            | exact absurd hij.symm h24 | exact absurd hij.symm h34
      · intro k; fin_cases k <;> assumption
  | [] => simp at h5
  | [_] => simp at h5
  | [_, _] => simp at h5
  | [_, _, _] => simp at h5
  | [_, _, _, _] => simp at h5

private def IsVertClassified (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
    (IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄ ∧ IsVertical p₁ p₂ p₃ p₄)

private def IsHorizClassified (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) ∨
    (IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄ ∧ IsHorizontal p₁ p₂ p₃ p₄)

private lemma quadruple_vert_or_horiz_classified {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hcard : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4) :
    IsVertClassified p₁ p₂ p₃ p₄ ∨ IsHorizClassified p₁ p₂ p₃ p₄ := by
  rcases quadruple_dichotomy h1 h2 h3 h4 hcard with h | h | htc
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · rcases typeC_vertical_or_horizontal htc with hv | hh
    · exact Or.inl (Or.inr ⟨htc, hv⟩)
    · exact Or.inr (Or.inr ⟨htc, hh⟩)

private lemma isVertClassified_rot90_of_horiz {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : IsHorizClassified p₁ p₂ p₃ p₄) :
    IsVertClassified (rot90 p₄) (rot90 p₁) (rot90 p₂) (rot90 p₃) := by
  rcases h with ⟨hl, hr⟩ | ⟨htc, hh⟩
  · exact Or.inl ⟨(isUpward_rot90_iff _ _ _ _).mpr hr, (isDownward_rot90_iff _ _ _ _).mpr hl⟩
  · refine Or.inr ⟨isTypeC_rot90 htc, (isVertical_iff _ _ _ _).mpr ?_⟩
    rcases (isHorizontal_iff _ _ _ _).mp hh with hl | hr
    · exact Or.inr ((isDownward_rot90_iff _ _ _ _).mpr hl)
    · exact Or.inl ((isUpward_rot90_iff _ _ _ _).mpr hr)

private noncomputable def findTriple5 (P : Fin 5 → Prop) : Option (Fin 5 × Fin 5 × Fin 5) := by
  classical
  exact
    if P 0 ∧ P 1 ∧ P 2 then some (0, 1, 2)
    else if P 0 ∧ P 1 ∧ P 3 then some (0, 1, 3)
    else if P 0 ∧ P 1 ∧ P 4 then some (0, 1, 4)
    else if P 0 ∧ P 2 ∧ P 3 then some (0, 2, 3)
    else if P 0 ∧ P 2 ∧ P 4 then some (0, 2, 4)
    else if P 0 ∧ P 3 ∧ P 4 then some (0, 3, 4)
    else if P 1 ∧ P 2 ∧ P 3 then some (1, 2, 3)
    else if P 1 ∧ P 2 ∧ P 4 then some (1, 2, 4)
    else if P 1 ∧ P 3 ∧ P 4 then some (1, 3, 4)
    else if P 2 ∧ P 3 ∧ P 4 then some (2, 3, 4)
    else none

private lemma findTriple5_some {P : Fin 5 → Prop} {i j l : Fin 5}
    (h : findTriple5 P = some (i, j, l)) :
    i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ P i ∧ P j ∧ P l := by
  unfold findTriple5 at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals rcases h with ⟨rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, h1⟩
  · exact ⟨by decide, by decide, by decide, h2⟩
  · exact ⟨by decide, by decide, by decide, h3⟩
  · exact ⟨by decide, by decide, by decide, h4⟩
  · exact ⟨by decide, by decide, by decide, h5⟩
  · exact ⟨by decide, by decide, by decide, h6⟩
  · exact ⟨by decide, by decide, by decide, h7⟩
  · exact ⟨by decide, by decide, by decide, h8⟩
  · exact ⟨by decide, by decide, by decide, h9⟩
  · exact ⟨by decide, by decide, by decide, h10⟩

private lemma findTriple5_eq_none {P : Fin 5 → Prop} (h : findTriple5 P = none) :
    ¬(P 0 ∧ P 1 ∧ P 2) ∧ ¬(P 0 ∧ P 1 ∧ P 3) ∧ ¬(P 0 ∧ P 1 ∧ P 4) ∧
    ¬(P 0 ∧ P 2 ∧ P 3) ∧ ¬(P 0 ∧ P 2 ∧ P 4) ∧ ¬(P 0 ∧ P 3 ∧ P 4) ∧
    ¬(P 1 ∧ P 2 ∧ P 3) ∧ ¬(P 1 ∧ P 2 ∧ P 4) ∧ ¬(P 1 ∧ P 3 ∧ P 4) ∧
    ¬(P 2 ∧ P 3 ∧ P 4) := by
  unfold findTriple5 at h
  by_cases h1 : P 0 ∧ P 1 ∧ P 2; · simp only [eq_true h1, ↓reduceIte] at h; cases h
  simp only [eq_false h1, ↓reduceIte] at h
  by_cases h2 : P 0 ∧ P 1 ∧ P 3; · simp only [eq_true h2, ↓reduceIte] at h; cases h
  simp only [eq_false h2, ↓reduceIte] at h
  by_cases h3 : P 0 ∧ P 1 ∧ P 4; · simp only [eq_true h3, ↓reduceIte] at h; cases h
  simp only [eq_false h3, ↓reduceIte] at h
  by_cases h4 : P 0 ∧ P 2 ∧ P 3; · simp only [eq_true h4, ↓reduceIte] at h; cases h
  simp only [eq_false h4, ↓reduceIte] at h
  by_cases h5 : P 0 ∧ P 2 ∧ P 4; · simp only [eq_true h5, ↓reduceIte] at h; cases h
  simp only [eq_false h5, ↓reduceIte] at h
  by_cases h6 : P 0 ∧ P 3 ∧ P 4; · simp only [eq_true h6, ↓reduceIte] at h; cases h
  simp only [eq_false h6, ↓reduceIte] at h
  by_cases h7 : P 1 ∧ P 2 ∧ P 3; · simp only [eq_true h7, ↓reduceIte] at h; cases h
  simp only [eq_false h7, ↓reduceIte] at h
  by_cases h8 : P 1 ∧ P 2 ∧ P 4; · simp only [eq_true h8, ↓reduceIte] at h; cases h
  simp only [eq_false h8, ↓reduceIte] at h
  by_cases h9 : P 1 ∧ P 3 ∧ P 4; · simp only [eq_true h9, ↓reduceIte] at h; cases h
  simp only [eq_false h9, ↓reduceIte] at h
  by_cases h10 : P 2 ∧ P 3 ∧ P 4; · simp only [eq_true h10, ↓reduceIte] at h; cases h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma findTriple5_or {P Q : Fin 5 → Prop} (h : ∀ k, P k ∨ Q k) :
    (∃ i j l, findTriple5 P = some (i, j, l)) ∨
      (findTriple5 P = none ∧ ∃ i j l, findTriple5 Q = some (i, j, l)) := by
  cases hP : findTriple5 P with
  | some t => exact Or.inl ⟨t.1, t.2.1, t.2.2, rfl⟩
  | none =>
    right; refine ⟨rfl, ?_⟩
    cases hQres : findTriple5 Q with
    | some t => exact ⟨t.1, t.2.1, t.2.2, rfl⟩
    | none =>
      exfalso
      rcases findTriple5_eq_none hP with ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10⟩
      rcases findTriple5_eq_none hQres with ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10⟩
      rcases h 0 with p0 | q0 <;> rcases h 1 with p1 | q1 <;> rcases h 2 with p2 | q2 <;>
        rcases h 3 with p3 | q3 <;> rcases h 4 with p4 | q4
      all_goals
        first
          | exact hp1 ⟨p0, p1, p2⟩ | exact hp2 ⟨p0, p1, p3⟩ | exact hp3 ⟨p0, p1, p4⟩
          | exact hp4 ⟨p0, p2, p3⟩ | exact hp5 ⟨p0, p2, p4⟩ | exact hp6 ⟨p0, p3, p4⟩
          | exact hp7 ⟨p1, p2, p3⟩ | exact hp8 ⟨p1, p2, p4⟩ | exact hp9 ⟨p1, p3, p4⟩
          | exact hp10 ⟨p2, p3, p4⟩
          | exact hq1 ⟨q0, q1, q2⟩ | exact hq2 ⟨q0, q1, q3⟩ | exact hq3 ⟨q0, q1, q4⟩
          | exact hq4 ⟨q0, q2, q3⟩ | exact hq5 ⟨q0, q2, q4⟩ | exact hq6 ⟨q0, q3, q4⟩
          | exact hq7 ⟨q1, q2, q3⟩ | exact hq8 ⟨q1, q2, q4⟩ | exact hq9 ⟨q1, q3, q4⟩
          | exact hq10 ⟨q2, q3, q4⟩

/-! ### Step-counted linear-time tour builder (`main.tex:104-105`, `243`) -/

private noncomputable def runCase1FromFive
    (f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))) (u d : Fin 5) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ :=
  let r := buildCase1Counted (f₁ u) (f₂ u) (f₃ u) (f₄ u) (f₁ d) (f₂ d) (f₃ d) (f₄ d)
    (dropTwoFromFive f₁ u d ++ t₁) (dropTwoFromFive f₂ u d ++ t₂)
    (dropTwoFromFive f₃ u d ++ t₃) (dropTwoFromFive f₄ u d ++ t₄)
  (r.1, r.2 + 25)

private noncomputable def runCase2FromFive
    (ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (g₁ g₂ g₃ g₄ : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (s₁ s₂ s₃ s₄ : List (EuclideanSpace ℝ (Fin 2))) (a b c : Fin 5) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ := by
  classical
  exact
    if ψ (g₂ a) 1 ≤ ψ (g₂ b) 1 then
      let r := buildCase2Counted (g₁ a) (g₂ a) (g₃ a) (g₁ b) (g₂ b) (g₃ b) (g₄ b)
        (g₁ c) (g₂ c) (g₃ c) (g₄ c)
        (dropThreeFromFive g₁ a b c ++ s₁) (dropThreeFromFive g₂ a b c ++ s₂)
        (dropThreeFromFive g₃ a b c ++ s₃) (dropTwoFromFive g₄ b c ++ s₄)
      (r.1, r.2 + 25)
    else
      let r := buildCase2Counted (g₁ b) (g₂ b) (g₃ b) (g₁ a) (g₂ a) (g₃ a) (g₄ a)
        (g₁ c) (g₂ c) (g₃ c) (g₄ c)
        (dropThreeFromFive g₁ b a c ++ s₁) (dropThreeFromFive g₂ b a c ++ s₂)
        (dropThreeFromFive g₃ b a c ++ s₃) (dropTwoFromFive g₄ a c ++ s₄)
      (r.1, r.2 + 25)

private noncomputable def runThreeUpwardFromFive
    (ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (g₁ g₂ g₃ g₄ : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (s₁ s₂ s₃ s₄ : List (EuclideanSpace ℝ (Fin 2))) (i j l : Fin 5) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ := by
  classical
  let q2C (k : Fin 5) : Prop :=
    IsWeaklyConcaveObtuseWithCenter (ψ (g₂ k)) (ψ (g₁ k)) (ψ (g₃ k)) (ψ (g₄ k))
  let q1C (k : Fin 5) : Prop :=
    IsWeaklyConcaveObtuseWithCenter (ψ (g₁ k)) (ψ (g₂ k)) (ψ (g₃ k)) (ψ (g₄ k))
  exact
    if q2C i ∧ q2C j then runCase2FromFive ψ g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄ i j l
    else if q2C i ∧ q2C l then runCase2FromFive ψ g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄ i l j
    else if q2C j ∧ q2C l then runCase2FromFive ψ g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄ j l i
    else
      let ψ' := ψ.trans reflectY
      if q1C i ∧ q1C j then runCase2FromFive ψ' g₂ g₁ g₄ g₃ s₂ s₁ s₄ s₃ i j l
      else if q1C i ∧ q1C l then runCase2FromFive ψ' g₂ g₁ g₄ g₃ s₂ s₁ s₄ s₃ i l j
      else runCase2FromFive ψ' g₂ g₁ g₄ g₃ s₂ s₁ s₄ s₃ j l i

private noncomputable def buildFromThreeVert
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))) (i j l : Fin 5) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ := by
  classical
  let up (k : Fin 5) : Prop := IsUpward (φ (f₁ k)) (φ (f₂ k)) (φ (f₃ k)) (φ (f₄ k))
  let dn (k : Fin 5) : Prop := IsDownward (φ (f₁ k)) (φ (f₂ k)) (φ (f₃ k)) (φ (f₄ k))
  exact
    if up i ∧ dn j then runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ i j
    else if up j ∧ dn i then runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ j i
    else if up i ∧ dn l then runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ i l
    else if up l ∧ dn i then runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ l i
    else if up j ∧ dn l then runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ j l
    else if up l ∧ dn j then runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ l j
    else if up i then runThreeUpwardFromFive φ f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ i j l
    else runThreeUpwardFromFive (φ.trans reflectX) f₄ f₃ f₂ f₁ t₄ t₃ t₂ t₁ i j l

private noncomputable def buildFromFrameLists
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (L₁ L₂ L₃ L₄ : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ :=
  match splitFive L₁, splitFive L₂, splitFive L₃, splitFive L₄ with
  | some (f₁, t₁), some (f₂, t₂), some (f₃, t₃), some (f₄, t₄) =>
    match findTriple5 (fun k ↦ IsVertClassified (φ (f₁ k)) (φ (f₂ k)) (φ (f₃ k)) (φ (f₄ k))) with
    | some (i, j, l) => buildFromThreeVert φ f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ i j l
    | none =>
      match findTriple5 (fun k ↦
          IsHorizClassified (φ (f₁ k)) (φ (f₂ k)) (φ (f₃ k)) (φ (f₄ k))) with
      | some (i, j, l) => buildFromThreeVert (φ.trans rot90) f₄ f₁ f₂ f₃ t₄ t₁ t₂ t₃ i j l
      | none => ([], 0)
  | _, _, _, _ => ([], 0)

/-- Constructive linear-time acute tour algorithm (`main.tex:104-105`, `243`): given an
orthonormal frame `(o, u, v)` and four quadrant lists `(L₁, L₂, L₃, L₄)`, splits off `5` points
per quadrant in `O(1)`, classifies the `5` quadruples in frame coordinates in `O(1)`, and directly
interleaves the remaining quadrant lists via `buildCase1Counted` / `buildCase2Counted`, returning
`(tour, steps)` where `steps` counts the primitive operations performed. -/
noncomputable def buildAcuteTourLinear (o u v : EuclideanSpace ℝ (Fin 2))
    (L₁ L₂ L₃ L₄ : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ := by
  classical
  exact
    if h : ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 then
      buildFromFrameLists (frameAffineIsometryEquiv o u v h.1 h.2.1 h.2.2) L₁ L₂ L₃ L₄
    else
      ([], 0)

/-! ### Verification of the linear-time tour builder -/

private structure FrameFiveData
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))) : Prop where
  inj1 : Function.Injective f₁
  inj2 : Function.Injective f₂
  inj3 : Function.Injective f₃
  inj4 : Function.Injective f₄
  nd1 : t₁.Nodup
  nd2 : t₂.Nodup
  nd3 : t₃.Nodup
  nd4 : t₄.Nodup
  disj_ft1 : ∀ k, f₁ k ∉ t₁
  disj_ft2 : ∀ k, f₂ k ∉ t₂
  disj_ft3 : ∀ k, f₃ k ∉ t₃
  disj_ft4 : ∀ k, f₄ k ∉ t₄
  len13 : t₁.length = t₃.length
  len24 : t₂.length = t₄.length
  disj12 : ∀ x, ((∃ k, f₁ k = x) ∨ x ∈ t₁) → ¬((∃ k, f₂ k = x) ∨ x ∈ t₂)
  disj13 : ∀ x, ((∃ k, f₁ k = x) ∨ x ∈ t₁) → ¬((∃ k, f₃ k = x) ∨ x ∈ t₃)
  disj14 : ∀ x, ((∃ k, f₁ k = x) ∨ x ∈ t₁) → ¬((∃ k, f₄ k = x) ∨ x ∈ t₄)
  disj23 : ∀ x, ((∃ k, f₂ k = x) ∨ x ∈ t₂) → ¬((∃ k, f₃ k = x) ∨ x ∈ t₃)
  disj24 : ∀ x, ((∃ k, f₂ k = x) ∨ x ∈ t₂) → ¬((∃ k, f₄ k = x) ∨ x ∈ t₄)
  disj34 : ∀ x, ((∃ k, f₃ k = x) ∨ x ∈ t₃) → ¬((∃ k, f₄ k = x) ∨ x ∈ t₄)
  cover : ∀ x, x ∈ S ↔
    ((∃ k, f₁ k = x) ∨ x ∈ t₁) ∨ ((∃ k, f₂ k = x) ∨ x ∈ t₂) ∨
    ((∃ k, f₃ k = x) ∨ x ∈ t₃) ∨ ((∃ k, f₄ k = x) ∨ x ∈ t₄)
  cardS : S.card = 20 + t₁.length + t₂.length + t₃.length + t₄.length
  q1 : ∀ x, ((∃ k, f₁ k = x) ∨ x ∈ t₁) → φ x ∈ stdQuadrant 0
  q2 : ∀ x, ((∃ k, f₂ k = x) ∨ x ∈ t₂) → φ x ∈ stdQuadrant 1
  q3 : ∀ x, ((∃ k, f₃ k = x) ∨ x ∈ t₃) → φ x ∈ stdQuadrant 2
  q4 : ∀ x, ((∃ k, f₄ k = x) ∨ x ∈ t₄) → φ x ∈ stdQuadrant 3

private lemma FrameFiveData.rot90_trans
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData φ S f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄) :
    FrameFiveData (φ.trans rot90) S f₄ f₁ f₂ f₃ t₄ t₁ t₂ t₃ where
  inj1 := D.inj4; inj2 := D.inj1; inj3 := D.inj2; inj4 := D.inj3
  nd1 := D.nd4; nd2 := D.nd1; nd3 := D.nd2; nd4 := D.nd3
  disj_ft1 := D.disj_ft4; disj_ft2 := D.disj_ft1
  disj_ft3 := D.disj_ft2; disj_ft4 := D.disj_ft3
  len13 := D.len24.symm; len24 := D.len13
  disj12 := fun x h4 h1 ↦ D.disj14 x h1 h4
  disj13 := fun x h4 h2 ↦ D.disj24 x h2 h4
  disj14 := fun x h4 h3 ↦ D.disj34 x h3 h4
  disj23 := D.disj12; disj24 := D.disj13; disj34 := D.disj23
  cover := fun x ↦ (D.cover x).trans (by tauto)
  cardS := by have := D.cardS; omega
  q1 := fun x hx ↦ rot90_mem_stdQuadrant_zero (D.q4 x hx)
  q2 := fun x hx ↦ rot90_mem_stdQuadrant_one (D.q1 x hx)
  q3 := fun x hx ↦ rot90_mem_stdQuadrant_two (D.q2 x hx)
  q4 := fun x hx ↦ rot90_mem_stdQuadrant_three (D.q3 x hx)

private lemma FrameFiveData.reflectX_trans
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData φ S f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄) :
    FrameFiveData (φ.trans reflectX) S f₄ f₃ f₂ f₁ t₄ t₃ t₂ t₁ where
  inj1 := D.inj4; inj2 := D.inj3; inj3 := D.inj2; inj4 := D.inj1
  nd1 := D.nd4; nd2 := D.nd3; nd3 := D.nd2; nd4 := D.nd1
  disj_ft1 := D.disj_ft4; disj_ft2 := D.disj_ft3
  disj_ft3 := D.disj_ft2; disj_ft4 := D.disj_ft1
  len13 := D.len24.symm; len24 := D.len13.symm
  disj12 := fun x h4 h3 ↦ D.disj34 x h3 h4
  disj13 := fun x h4 h2 ↦ D.disj24 x h2 h4
  disj14 := fun x h4 h1 ↦ D.disj14 x h1 h4
  disj23 := fun x h3 h2 ↦ D.disj23 x h2 h3
  disj24 := fun x h3 h1 ↦ D.disj13 x h1 h3
  disj34 := fun x h2 h1 ↦ D.disj12 x h1 h2
  cover := fun x ↦ (D.cover x).trans (by tauto)
  cardS := by have := D.cardS; omega
  q1 := fun x hx ↦ reflectX_mem_stdQuadrant_zero (D.q4 x hx)
  q2 := fun x hx ↦ reflectX_mem_stdQuadrant_one (D.q3 x hx)
  q3 := fun x hx ↦ reflectX_mem_stdQuadrant_two (D.q2 x hx)
  q4 := fun x hx ↦ reflectX_mem_stdQuadrant_three (D.q1 x hx)

private lemma FrameFiveData.reflectY_trans
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData φ S f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄) :
    FrameFiveData (φ.trans reflectY) S f₂ f₁ f₄ f₃ t₂ t₁ t₄ t₃ where
  inj1 := D.inj2; inj2 := D.inj1; inj3 := D.inj4; inj4 := D.inj3
  nd1 := D.nd2; nd2 := D.nd1; nd3 := D.nd4; nd4 := D.nd3
  disj_ft1 := D.disj_ft2; disj_ft2 := D.disj_ft1
  disj_ft3 := D.disj_ft4; disj_ft4 := D.disj_ft3
  len13 := D.len24; len24 := D.len13
  disj12 := fun x h2 h1 ↦ D.disj12 x h1 h2
  disj13 := D.disj24; disj14 := D.disj23; disj23 := D.disj14; disj24 := D.disj13
  disj34 := fun x h4 h3 ↦ D.disj34 x h3 h4
  cover := fun x ↦ (D.cover x).trans (by tauto)
  cardS := by have := D.cardS; omega
  q1 := fun x hx ↦ reflectY_mem_stdQuadrant_zero (D.q2 x hx)
  q2 := fun x hx ↦ reflectY_mem_stdQuadrant_one (D.q1 x hx)
  q3 := fun x hx ↦ reflectY_mem_stdQuadrant_two (D.q4 x hx)
  q4 := fun x hx ↦ reflectY_mem_stdQuadrant_three (D.q3 x hx)

private lemma runCase1FromFive_spec
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData φ S f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄) {u d : Fin 5} (hud : u ≠ d)
    (hU : IsUpward (φ (f₁ u)) (φ (f₂ u)) (φ (f₃ u)) (φ (f₄ u)))
    (hD : IsDownward (φ (f₁ d)) (φ (f₂ d)) (φ (f₃ d)) (φ (f₄ d))) :
    let res := runCase1FromFive f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ u d
    ∃ (hnd : res.1.Nodup) (hS : res.1.toFinset = S),
      (SpanningTour.ofCycleList res.1 hnd hS).IsAcute ∧ res.2 = S.card + 25 := by
  dsimp only [runCase1FromFive]
  rw [buildCase1Counted_eq]
  set B₁ := dropTwoFromFive f₁ u d ++ t₁
  set B₂ := dropTwoFromFive f₂ u d ++ t₂
  set B₃ := dropTwoFromFive f₃ u d ++ t₃
  set B₄ := dropTwoFromFive f₄ u d ++ t₄
  set L := case1TourList (f₁ u) (f₂ u) (f₃ u) (f₄ u) (f₁ d) (f₂ d) (f₃ d) (f₄ d) B₁ B₂ B₃ B₄
  have hB1_len : B₁.length = 3 + t₁.length := by
    simp [B₁, dropTwoFromFive_length _ hud]
  have hB2_len : B₂.length = 3 + t₂.length := by
    simp [B₂, dropTwoFromFive_length _ hud]
  have hB3_len : B₃.length = 3 + t₃.length := by
    simp [B₃, dropTwoFromFive_length _ hud]
  have hB4_len : B₄.length = 3 + t₄.length := by
    simp [B₄, dropTwoFromFive_length _ hud]
  have hB1_sub : ∀ x ∈ B₁, (∃ k, f₁ k = x) ∨ x ∈ t₁ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB2_sub : ∀ x ∈ B₂, (∃ k, f₂ k = x) ∨ x ∈ t₂ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB3_sub : ∀ x ∈ B₃, (∃ k, f₃ k = x) ∨ x ∈ t₃ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB4_sub : ∀ x ∈ B₄, (∃ k, f₄ k = x) ∨ x ∈ t₄ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB1_ne : ∀ x ∈ B₁, x ≠ f₁ u ∧ x ≠ f₁ d := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, hku, hkd, rfl⟩
      exact ⟨D.inj1.ne hku, D.inj1.ne hkd⟩
    · exact ⟨fun heq ↦ D.disj_ft1 u (heq ▸ h), fun heq ↦ D.disj_ft1 d (heq ▸ h)⟩
  have hB2_ne : ∀ x ∈ B₂, x ≠ f₂ u ∧ x ≠ f₂ d := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, hku, hkd, rfl⟩
      exact ⟨D.inj2.ne hku, D.inj2.ne hkd⟩
    · exact ⟨fun heq ↦ D.disj_ft2 u (heq ▸ h), fun heq ↦ D.disj_ft2 d (heq ▸ h)⟩
  have hB3_ne : ∀ x ∈ B₃, x ≠ f₃ u ∧ x ≠ f₃ d := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, hku, hkd, rfl⟩
      exact ⟨D.inj3.ne hku, D.inj3.ne hkd⟩
    · exact ⟨fun heq ↦ D.disj_ft3 u (heq ▸ h), fun heq ↦ D.disj_ft3 d (heq ▸ h)⟩
  have hB4_ne : ∀ x ∈ B₄, x ≠ f₄ u ∧ x ≠ f₄ d := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, hku, hkd, rfl⟩
      exact ⟨D.inj4.ne hku, D.inj4.ne hkd⟩
    · exact ⟨fun heq ↦ D.disj_ft4 u (heq ▸ h), fun heq ↦ D.disj_ft4 d (heq ▸ h)⟩
  have hB1_nd : B₁.Nodup := List.nodup_append.mpr
    ⟨dropTwoFromFive_nodup D.inj1 u d, D.nd1, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropTwoFromFive.mp hx with ⟨k, _, _, rfl⟩; exact D.disj_ft1 k hy⟩
  have hB2_nd : B₂.Nodup := List.nodup_append.mpr
    ⟨dropTwoFromFive_nodup D.inj2 u d, D.nd2, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropTwoFromFive.mp hx with ⟨k, _, _, rfl⟩; exact D.disj_ft2 k hy⟩
  have hB3_nd : B₃.Nodup := List.nodup_append.mpr
    ⟨dropTwoFromFive_nodup D.inj3 u d, D.nd3, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropTwoFromFive.mp hx with ⟨k, _, _, rfl⟩; exact D.disj_ft3 k hy⟩
  have hB4_nd : B₄.Nodup := List.nodup_append.mpr
    ⟨dropTwoFromFive_nodup D.inj4 u d, D.nd4, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropTwoFromFive.mp hx with ⟨k, _, _, rfl⟩; exact D.disj_ft4 k hy⟩
  have hnd : L.Nodup := by
    dsimp only [L]
    rw [case1TourList_eq, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨?_, interleave_nodup hB4_nd hB2_nd (fun x h4 h2 ↦
        D.disj24 x (hB2_sub x h2) (hB4_sub x h4)), ?_⟩, ?_, ?_⟩,
      interleave_nodup hB1_nd hB3_nd (fun x h1 h3 ↦
        D.disj13 x (hB1_sub x h1) (hB3_sub x h3)), ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ D.disj13 _ (Or.inl ⟨u, rfl⟩) (Or.inl ⟨u, h.symm⟩),
        fun h ↦ D.disj14 _ (Or.inl ⟨u, rfl⟩) (Or.inl ⟨u, h.symm⟩),
        fun h ↦ D.disj12 _ (Or.inl ⟨u, rfl⟩) (Or.inl ⟨u, h.symm⟩)⟩,
        ⟨fun h ↦ D.disj34 _ (Or.inl ⟨u, rfl⟩) (Or.inl ⟨u, h.symm⟩),
          fun h ↦ D.disj23 _ (Or.inl ⟨u, h.symm⟩) (Or.inl ⟨u, rfl⟩)⟩,
        fun h ↦ D.disj24 _ (Or.inl ⟨u, h.symm⟩) (Or.inl ⟨u, rfl⟩)⟩
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with hy | hy
      · exact D.disj14 _ (Or.inl ⟨u, rfl⟩) (hB4_sub _ hy)
      · exact D.disj12 _ (Or.inl ⟨u, rfl⟩) (hB2_sub _ hy)
      · exact D.disj34 _ (Or.inl ⟨u, rfl⟩) (hB4_sub _ hy)
      · exact D.disj23 _ (hB2_sub _ hy) (Or.inl ⟨u, rfl⟩)
      · exact (hB4_ne _ hy).1 rfl
      · exact D.disj24 _ (hB2_sub _ hy) (Or.inl ⟨u, rfl⟩)
      · exact D.disj24 _ (Or.inl ⟨u, rfl⟩) (hB4_sub _ hy)
      · exact (hB2_ne _ hy).1 rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ D.disj24 _ (Or.inl ⟨d, h.symm⟩) (Or.inl ⟨d, rfl⟩),
        fun h ↦ D.disj14 _ (Or.inl ⟨d, h.symm⟩) (Or.inl ⟨d, rfl⟩),
        fun h ↦ D.disj34 _ (Or.inl ⟨d, h.symm⟩) (Or.inl ⟨d, rfl⟩)⟩,
        ⟨fun h ↦ D.disj12 _ (Or.inl ⟨d, h.symm⟩) (Or.inl ⟨d, rfl⟩),
          fun h ↦ D.disj23 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨d, h.symm⟩)⟩,
        fun h ↦ D.disj13 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨d, h.symm⟩)⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave]
        at hx hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases hx with (hx | hx | hx | hx) | (hx | hx)
        · exact D.disj14 _ (Or.inl ⟨u, hx.symm⟩) (Or.inl ⟨d, rfl⟩)
        · exact D.disj34 _ (Or.inl ⟨u, hx.symm⟩) (Or.inl ⟨d, rfl⟩)
        · exact D.inj4.ne hud hx.symm
        · exact D.disj24 _ (Or.inl ⟨u, hx.symm⟩) (Or.inl ⟨d, rfl⟩)
        · exact (hB4_ne _ hx).2 rfl
        · exact D.disj24 _ (hB2_sub _ hx) (Or.inl ⟨d, rfl⟩)
      · rcases hx with (hx | hx | hx | hx) | (hx | hx)
        · exact D.disj12 _ (Or.inl ⟨u, hx.symm⟩) (Or.inl ⟨d, rfl⟩)
        · exact D.disj23 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨u, hx.symm⟩)
        · exact D.disj24 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨u, hx.symm⟩)
        · exact D.inj2.ne hud hx.symm
        · exact D.disj24 _ (Or.inl ⟨d, rfl⟩) (hB4_sub _ hx)
        · exact (hB2_ne _ hx).2 rfl
      · rcases hx with (hx | hx | hx | hx) | (hx | hx)
        · exact D.inj1.ne hud hx.symm
        · exact D.disj13 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨u, hx.symm⟩)
        · exact D.disj14 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨u, hx.symm⟩)
        · exact D.disj12 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨u, hx.symm⟩)
        · exact D.disj14 _ (Or.inl ⟨d, rfl⟩) (hB4_sub _ hx)
        · exact D.disj12 _ (Or.inl ⟨d, rfl⟩) (hB2_sub _ hx)
      · rcases hx with (hx | hx | hx | hx) | (hx | hx)
        · exact D.disj13 _ (Or.inl ⟨u, hx.symm⟩) (Or.inl ⟨d, rfl⟩)
        · exact D.inj3.ne hud hx.symm
        · exact D.disj34 _ (Or.inl ⟨d, rfl⟩) (Or.inl ⟨u, hx.symm⟩)
        · exact D.disj23 _ (Or.inl ⟨u, hx.symm⟩) (Or.inl ⟨d, rfl⟩)
        · exact D.disj34 _ (Or.inl ⟨d, rfl⟩) (hB4_sub _ hx)
        · exact D.disj23 _ (hB2_sub _ hx) (Or.inl ⟨d, rfl⟩)
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave] at hx
      rcases hy with hy | hy
      · rcases hx with ((rfl | rfl | rfl | rfl) | (hx | hx)) | (rfl | rfl | rfl | rfl)
        · exact (hB1_ne _ hy).1 rfl
        · exact D.disj13 _ (hB1_sub _ hy) (Or.inl ⟨u, rfl⟩)
        · exact D.disj14 _ (hB1_sub _ hy) (Or.inl ⟨u, rfl⟩)
        · exact D.disj12 _ (hB1_sub _ hy) (Or.inl ⟨u, rfl⟩)
        · exact D.disj14 _ (hB1_sub _ hy) (hB4_sub _ hx)
        · exact D.disj12 _ (hB1_sub _ hy) (hB2_sub _ hx)
        · exact D.disj14 _ (hB1_sub _ hy) (Or.inl ⟨d, rfl⟩)
        · exact D.disj12 _ (hB1_sub _ hy) (Or.inl ⟨d, rfl⟩)
        · exact (hB1_ne _ hy).2 rfl
        · exact D.disj13 _ (hB1_sub _ hy) (Or.inl ⟨d, rfl⟩)
      · rcases hx with ((rfl | rfl | rfl | rfl) | (hx | hx)) | (rfl | rfl | rfl | rfl)
        · exact D.disj13 _ (Or.inl ⟨u, rfl⟩) (hB3_sub _ hy)
        · exact (hB3_ne _ hy).1 rfl
        · exact D.disj34 _ (hB3_sub _ hy) (Or.inl ⟨u, rfl⟩)
        · exact D.disj23 _ (Or.inl ⟨u, rfl⟩) (hB3_sub _ hy)
        · exact D.disj34 _ (hB3_sub _ hy) (hB4_sub _ hx)
        · exact D.disj23 _ (hB2_sub _ hx) (hB3_sub _ hy)
        · exact D.disj34 _ (hB3_sub _ hy) (Or.inl ⟨d, rfl⟩)
        · exact D.disj23 _ (Or.inl ⟨d, rfl⟩) (hB3_sub _ hy)
        · exact D.disj13 _ (Or.inl ⟨d, rfl⟩) (hB3_sub _ hy)
        · exact (hB3_ne _ hy).2 rfl
  have hS : L.toFinset = S := by
    ext x
    rw [List.mem_toFinset, D.cover]
    dsimp only [L]
    rw [case1TourList_eq]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave]
    constructor
    · rintro ((((rfl | rfl | rfl | rfl) | (hx | hx)) | (rfl | rfl | rfl | rfl)) | (hx | hx))
      · exact Or.inl (Or.inl ⟨u, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨u, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inl ⟨u, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (hB4_sub _ hx)))
      · exact Or.inr (Or.inl (hB2_sub _ hx))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inl ⟨d, rfl⟩))
      · exact Or.inl (Or.inl ⟨d, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨d, rfl⟩)))
      · exact Or.inl (hB1_sub _ hx)
      · exact Or.inr (Or.inr (Or.inl (hB3_sub _ hx)))
    · rintro ((⟨k, rfl⟩ | hx) | (⟨k, rfl⟩ | hx) | (⟨k, rfl⟩ | hx) | (⟨k, rfl⟩ | hx))
      · by_cases hku : k = u
        · subst hku; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        by_cases hkd : k = d
        · subst hkd; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        exact Or.inr (Or.inl (List.mem_append_left _ (mem_dropTwoFromFive.mpr ⟨k, hku, hkd, rfl⟩)))
      · exact Or.inr (Or.inl (List.mem_append_right _ hx))
      · by_cases hku : k = u
        · subst hku; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
        by_cases hkd : k = d
        · subst hkd; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        exact Or.inl (Or.inl (Or.inr (Or.inr
          (List.mem_append_left _ (mem_dropTwoFromFive.mpr ⟨k, hku, hkd, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (List.mem_append_right _ hx))))
      · by_cases hku : k = u
        · subst hku; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        by_cases hkd : k = d
        · subst hkd; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        exact Or.inr (Or.inr (List.mem_append_left _ (mem_dropTwoFromFive.mpr ⟨k, hku, hkd, rfl⟩)))
      · exact Or.inr (Or.inr (List.mem_append_right _ hx))
      · by_cases hku : k = u
        · subst hku; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
        by_cases hkd : k = d
        · subst hkd; exact Or.inl (Or.inr (Or.inl rfl))
        exact Or.inl (Or.inl (Or.inr (Or.inl
          (List.mem_append_left _ (mem_dropTwoFromFive.mpr ⟨k, hku, hkd, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inr (Or.inl (List.mem_append_right _ hx))))
  refine ⟨hnd, hS, SpanningTour.isAcute_ofCycleList L hnd hS ?_ (fun i ↦ ?_), ?_⟩
  · rw [case1TourList_length]; omega
  · have hmap := case1TourList_map φ (f₁ u) (f₂ u) (f₃ u) (f₄ u) (f₁ d) (f₂ d) (f₃ d) (f₄ d)
      B₁ B₂ B₃ B₄
    have hlen_m : (L.map φ).length = L.length := List.length_map ..
    have hang := case1TourList_isAcute
      (D.q1 _ (Or.inl ⟨u, rfl⟩)) (D.q2 _ (Or.inl ⟨u, rfl⟩))
      (D.q3 _ (Or.inl ⟨u, rfl⟩)) (D.q4 _ (Or.inl ⟨u, rfl⟩))
      (D.q1 _ (Or.inl ⟨d, rfl⟩)) (D.q2 _ (Or.inl ⟨d, rfl⟩))
      (D.q3 _ (Or.inl ⟨d, rfl⟩)) (D.q4 _ (Or.inl ⟨d, rfl⟩))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q1 y (hB1_sub y hy))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q2 y (hB2_sub y hy))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q3 y (hB3_sub y hy))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q4 y (hB4_sub y hy))
      (by simp [hB1_len, hB3_len, D.len13]) (by simp [hB4_len, hB2_len, D.len24]) hU hD
    have hspec := hang ⟨i.val, by rw [← hmap, hlen_m]; exact i.isLt⟩
    have hget_aux : ∀ (M : List (EuclideanSpace ℝ (Fin 2))) (hM : M = L.map φ) (k : ℕ)
        (hk : k < L.length), M[k]'(by rw [hM, hlen_m]; exact hk) = φ (L[k]'hk) := by
      rintro _ rfl k hk; exact List.getElem_map ..
    have hget : ∀ k (hk : k < L.length),
        (case1TourList (φ (f₁ u)) (φ (f₂ u)) (φ (f₃ u)) (φ (f₄ u))
          (φ (f₁ d)) (φ (f₂ d)) (φ (f₃ d)) (φ (f₄ d))
          (B₁.map φ) (B₂.map φ) (B₃.map φ) (B₄.map φ))[k]'(by rw [← hmap, hlen_m]; exact hk) =
          φ (L[k]'hk) := fun k hk ↦ hget_aux _ hmap.symm k hk
    have hlen_eq : (case1TourList (φ (f₁ u)) (φ (f₂ u)) (φ (f₃ u)) (φ (f₄ u))
        (φ (f₁ d)) (φ (f₂ d)) (φ (f₃ d)) (φ (f₄ d))
        (B₁.map φ) (B₂.map φ) (B₃.map φ) (B₄.map φ)).length = L.length := by
      rw [← hmap, hlen_m]
    have hL_pos : 0 < L.length := by rw [case1TourList_length]; omega
    rw [← angle_map_equiv φ]
    convert hspec using 2
    · exact (hget i.val i.isLt).symm
    · exact (hget _ (Nat.mod_lt _ hL_pos)).symm.trans (by congr 1; simp [hlen_eq])
    · exact (hget _ (Nat.mod_lt _ hL_pos)).symm.trans (by congr 1; simp [hlen_eq])
  · have := D.cardS; omega

private lemma runCase2Ordered_spec
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ g₃ g₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {s₁ s₂ s₃ s₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData φ S g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄) {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwA : IsWeaklyConcaveObtuseWithCenter (φ (g₂ a)) (φ (g₁ a)) (φ (g₃ a)) (φ (g₄ a)))
    (hwB : IsWeaklyConcaveObtuseWithCenter (φ (g₂ b)) (φ (g₁ b)) (φ (g₃ b)) (φ (g₄ b)))
    (hbelow : φ (g₂ a) 1 ≤ φ (g₂ b) 1)
    (hBup : IsUpward (φ (g₁ b)) (φ (g₂ b)) (φ (g₃ b)) (φ (g₄ b)))
    (hCup : IsUpward (φ (g₁ c)) (φ (g₂ c)) (φ (g₃ c)) (φ (g₄ c))) :
    let r := buildCase2Counted (g₁ a) (g₂ a) (g₃ a) (g₁ b) (g₂ b) (g₃ b) (g₄ b)
      (g₁ c) (g₂ c) (g₃ c) (g₄ c)
      (dropThreeFromFive g₁ a b c ++ s₁) (dropThreeFromFive g₂ a b c ++ s₂)
      (dropThreeFromFive g₃ a b c ++ s₃) (dropTwoFromFive g₄ b c ++ s₄)
    ∃ (hnd : r.1.Nodup) (hS : r.1.toFinset = S),
      (SpanningTour.ofCycleList r.1 hnd hS).IsAcute ∧ r.2 + 25 = S.card + 25 := by
  dsimp only
  rw [buildCase2Counted_eq]
  set B₁ := dropThreeFromFive g₁ a b c ++ s₁
  set B₂ := dropThreeFromFive g₂ a b c ++ s₂
  set B₃ := dropThreeFromFive g₃ a b c ++ s₃
  set B₄ := dropTwoFromFive g₄ b c ++ s₄
  set L := case2TourList (g₁ a) (g₂ a) (g₃ a) (g₁ b) (g₂ b) (g₃ b) (g₄ b)
    (g₁ c) (g₂ c) (g₃ c) (g₄ c) B₁ B₂ B₃ B₄
  have hB1_len : B₁.length = 2 + s₁.length := by
    simp [B₁, dropThreeFromFive_length _ hab hac hbc]
  have hB2_len : B₂.length = 2 + s₂.length := by
    simp [B₂, dropThreeFromFive_length _ hab hac hbc]
  have hB3_len : B₃.length = 2 + s₃.length := by
    simp [B₃, dropThreeFromFive_length _ hab hac hbc]
  have hB4_len : B₄.length = 3 + s₄.length := by
    simp [B₄, dropTwoFromFive_length _ hbc]
  have hB1_sub : ∀ x ∈ B₁, (∃ k, g₁ k = x) ∨ x ∈ s₁ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropThreeFromFive.mp h with ⟨k, _, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB2_sub : ∀ x ∈ B₂, (∃ k, g₂ k = x) ∨ x ∈ s₂ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropThreeFromFive.mp h with ⟨k, _, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB3_sub : ∀ x ∈ B₃, (∃ k, g₃ k = x) ∨ x ∈ s₃ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropThreeFromFive.mp h with ⟨k, _, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB4_sub : ∀ x ∈ B₄, (∃ k, g₄ k = x) ∨ x ∈ s₄ := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, _, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
    · exact Or.inr h
  have hB1_ne : ∀ x ∈ B₁, x ≠ g₁ a ∧ x ≠ g₁ b ∧ x ≠ g₁ c := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropThreeFromFive.mp h with ⟨k, hka, hkb, hkc, rfl⟩
      exact ⟨D.inj1.ne hka, D.inj1.ne hkb, D.inj1.ne hkc⟩
    · exact ⟨fun e ↦ D.disj_ft1 a (e ▸ h), fun e ↦ D.disj_ft1 b (e ▸ h),
        fun e ↦ D.disj_ft1 c (e ▸ h)⟩
  have hB2_ne : ∀ x ∈ B₂, x ≠ g₂ a ∧ x ≠ g₂ b ∧ x ≠ g₂ c := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropThreeFromFive.mp h with ⟨k, hka, hkb, hkc, rfl⟩
      exact ⟨D.inj2.ne hka, D.inj2.ne hkb, D.inj2.ne hkc⟩
    · exact ⟨fun e ↦ D.disj_ft2 a (e ▸ h), fun e ↦ D.disj_ft2 b (e ▸ h),
        fun e ↦ D.disj_ft2 c (e ▸ h)⟩
  have hB3_ne : ∀ x ∈ B₃, x ≠ g₃ a ∧ x ≠ g₃ b ∧ x ≠ g₃ c := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropThreeFromFive.mp h with ⟨k, hka, hkb, hkc, rfl⟩
      exact ⟨D.inj3.ne hka, D.inj3.ne hkb, D.inj3.ne hkc⟩
    · exact ⟨fun e ↦ D.disj_ft3 a (e ▸ h), fun e ↦ D.disj_ft3 b (e ▸ h),
        fun e ↦ D.disj_ft3 c (e ▸ h)⟩
  have hB4_ne : ∀ x ∈ B₄, x ≠ g₄ b ∧ x ≠ g₄ c := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · rcases mem_dropTwoFromFive.mp h with ⟨k, hkb, hkc, rfl⟩
      exact ⟨D.inj4.ne hkb, D.inj4.ne hkc⟩
    · exact ⟨fun e ↦ D.disj_ft4 b (e ▸ h), fun e ↦ D.disj_ft4 c (e ▸ h)⟩
  have hB1_nd : B₁.Nodup := List.nodup_append.mpr
    ⟨dropThreeFromFive_nodup D.inj1 a b c, D.nd1, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropThreeFromFive.mp hx with ⟨k, _, _, _, rfl⟩; exact D.disj_ft1 k hy⟩
  have hB2_nd : B₂.Nodup := List.nodup_append.mpr
    ⟨dropThreeFromFive_nodup D.inj2 a b c, D.nd2, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropThreeFromFive.mp hx with ⟨k, _, _, _, rfl⟩; exact D.disj_ft2 k hy⟩
  have hB3_nd : B₃.Nodup := List.nodup_append.mpr
    ⟨dropThreeFromFive_nodup D.inj3 a b c, D.nd3, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropThreeFromFive.mp hx with ⟨k, _, _, _, rfl⟩; exact D.disj_ft3 k hy⟩
  have hB4_nd : B₄.Nodup := List.nodup_append.mpr
    ⟨dropTwoFromFive_nodup D.inj4 b c, D.nd4, fun x hx y hy hxy ↦ by
      subst hxy; rcases mem_dropTwoFromFive.mp hx with ⟨k, _, _, rfl⟩; exact D.disj_ft4 k hy⟩
  have hnd : L.Nodup := by
    dsimp only [L]
    rw [case2TourList_eq, List.nodup_append, List.nodup_append, List.nodup_append,
      List.nodup_append]
    refine ⟨⟨⟨⟨?_, interleave_nodup hB4_nd hB2_nd (fun x h4 h2 ↦
        D.disj24 x (hB2_sub x h2) (hB4_sub x h4)), ?_⟩, ?_, ?_⟩,
      interleave_nodup hB3_nd hB1_nd (fun x h3 h1 ↦
        D.disj13 x (hB1_sub x h1) (hB3_sub x h3)), ?_⟩, List.nodup_singleton (g₃ a), ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ D.disj12 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨a, h.symm⟩), D.inj1.ne hab,
          fun h ↦ D.disj13 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, h.symm⟩),
          fun h ↦ D.disj14 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, h.symm⟩),
          fun h ↦ D.disj12 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, h.symm⟩)⟩,
        ⟨fun h ↦ D.disj12 _ (Or.inl ⟨b, h.symm⟩) (Or.inl ⟨a, rfl⟩),
          fun h ↦ D.disj23 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, h.symm⟩),
          fun h ↦ D.disj24 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, h.symm⟩), D.inj2.ne hab⟩,
        ⟨fun h ↦ D.disj13 _ (Or.inl ⟨b, rfl⟩) (Or.inl ⟨b, h.symm⟩),
          fun h ↦ D.disj14 _ (Or.inl ⟨b, rfl⟩) (Or.inl ⟨b, h.symm⟩),
          fun h ↦ D.disj12 _ (Or.inl ⟨b, rfl⟩) (Or.inl ⟨b, h.symm⟩)⟩,
        ⟨fun h ↦ D.disj34 _ (Or.inl ⟨b, rfl⟩) (Or.inl ⟨b, h.symm⟩),
          fun h ↦ D.disj23 _ (Or.inl ⟨b, h.symm⟩) (Or.inl ⟨b, rfl⟩)⟩,
        fun h ↦ D.disj24 _ (Or.inl ⟨b, h.symm⟩) (Or.inl ⟨b, rfl⟩)⟩
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with hy | hy
      · exact D.disj14 _ (Or.inl ⟨a, rfl⟩) (hB4_sub _ hy)
      · exact D.disj12 _ (Or.inl ⟨a, rfl⟩) (hB2_sub _ hy)
      · exact D.disj24 _ (Or.inl ⟨a, rfl⟩) (hB4_sub _ hy)
      · exact (hB2_ne _ hy).1 rfl
      · exact D.disj14 _ (Or.inl ⟨b, rfl⟩) (hB4_sub _ hy)
      · exact D.disj12 _ (Or.inl ⟨b, rfl⟩) (hB2_sub _ hy)
      · exact D.disj34 _ (Or.inl ⟨b, rfl⟩) (hB4_sub _ hy)
      · exact D.disj23 _ (hB2_sub _ hy) (Or.inl ⟨b, rfl⟩)
      · exact (hB4_ne _ hy).1 rfl
      · exact D.disj24 _ (hB2_sub _ hy) (Or.inl ⟨b, rfl⟩)
      · exact D.disj24 _ (Or.inl ⟨b, rfl⟩) (hB4_sub _ hy)
      · exact (hB2_ne _ hy).2.1 rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ D.disj24 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨c, h.symm⟩),
        fun h ↦ D.disj23 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨c, h.symm⟩),
        fun h ↦ D.disj12 _ (Or.inl ⟨c, h.symm⟩) (Or.inl ⟨c, rfl⟩)⟩,
        ⟨fun h ↦ D.disj34 _ (Or.inl ⟨c, h.symm⟩) (Or.inl ⟨c, rfl⟩),
          fun h ↦ D.disj14 _ (Or.inl ⟨c, h.symm⟩) (Or.inl ⟨c, rfl⟩)⟩,
        fun h ↦ D.disj13 _ (Or.inl ⟨c, h.symm⟩) (Or.inl ⟨c, rfl⟩)⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave]
        at hx hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases hx with (hx | hx | hx | hx | hx | hx) | (hx | hx)
        · exact D.disj12 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.inj2.ne hac hx.symm
        · exact D.disj12 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj23 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
        · exact D.disj24 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
        · exact D.inj2.ne hbc hx.symm
        · exact D.disj24 _ (Or.inl ⟨c, rfl⟩) (hB4_sub _ hx)
        · exact (hB2_ne _ hx).2.2 rfl
      · rcases hx with (hx | hx | hx | hx | hx | hx) | (hx | hx)
        · exact D.disj14 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj24 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj14 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj34 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.inj4.ne hbc hx.symm
        · exact D.disj24 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact (hB4_ne _ hx).2 rfl
        · exact D.disj24 _ (hB2_sub _ hx) (Or.inl ⟨c, rfl⟩)
      · rcases hx with (hx | hx | hx | hx | hx | hx) | (hx | hx)
        · exact D.disj13 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj23 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj13 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.inj3.ne hbc hx.symm
        · exact D.disj34 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
        · exact D.disj23 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨c, rfl⟩)
        · exact D.disj34 _ (Or.inl ⟨c, rfl⟩) (hB4_sub _ hx)
        · exact D.disj23 _ (hB2_sub _ hx) (Or.inl ⟨c, rfl⟩)
      · rcases hx with (hx | hx | hx | hx | hx | hx) | (hx | hx)
        · exact D.inj1.ne hac hx.symm
        · exact D.disj12 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨a, hx.symm⟩)
        · exact D.inj1.ne hbc hx.symm
        · exact D.disj13 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
        · exact D.disj14 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
        · exact D.disj12 _ (Or.inl ⟨c, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
        · exact D.disj14 _ (Or.inl ⟨c, rfl⟩) (hB4_sub _ hx)
        · exact D.disj12 _ (Or.inl ⟨c, rfl⟩) (hB2_sub _ hx)
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave] at hx
      rcases hy with hy | hy
      · rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)
        · exact D.disj13 _ (Or.inl ⟨a, rfl⟩) (hB3_sub _ hy)
        · exact D.disj23 _ (Or.inl ⟨a, rfl⟩) (hB3_sub _ hy)
        · exact D.disj13 _ (Or.inl ⟨b, rfl⟩) (hB3_sub _ hy)
        · exact (hB3_ne _ hy).2.1 rfl
        · exact D.disj34 _ (hB3_sub _ hy) (Or.inl ⟨b, rfl⟩)
        · exact D.disj23 _ (Or.inl ⟨b, rfl⟩) (hB3_sub _ hy)
        · exact D.disj34 _ (hB3_sub _ hy) (hB4_sub _ hx)
        · exact D.disj23 _ (hB2_sub _ hx) (hB3_sub _ hy)
        · exact D.disj23 _ (Or.inl ⟨c, rfl⟩) (hB3_sub _ hy)
        · exact D.disj34 _ (hB3_sub _ hy) (Or.inl ⟨c, rfl⟩)
        · exact (hB3_ne _ hy).2.2 rfl
        · exact D.disj13 _ (Or.inl ⟨c, rfl⟩) (hB3_sub _ hy)
      · rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)
        · exact (hB1_ne _ hy).1 rfl
        · exact D.disj12 _ (hB1_sub _ hy) (Or.inl ⟨a, rfl⟩)
        · exact (hB1_ne _ hy).2.1 rfl
        · exact D.disj13 _ (hB1_sub _ hy) (Or.inl ⟨b, rfl⟩)
        · exact D.disj14 _ (hB1_sub _ hy) (Or.inl ⟨b, rfl⟩)
        · exact D.disj12 _ (hB1_sub _ hy) (Or.inl ⟨b, rfl⟩)
        · exact D.disj14 _ (hB1_sub _ hy) (hB4_sub _ hx)
        · exact D.disj12 _ (hB1_sub _ hy) (hB2_sub _ hx)
        · exact D.disj12 _ (hB1_sub _ hy) (Or.inl ⟨c, rfl⟩)
        · exact D.disj14 _ (hB1_sub _ hy) (Or.inl ⟨c, rfl⟩)
        · exact D.disj13 _ (hB1_sub _ hy) (Or.inl ⟨c, rfl⟩)
        · exact (hB1_ne _ hy).2.2 rfl
    · intro x hx y hy hxy
      rw [List.mem_singleton] at hy; subst hy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave] at hx
      rcases hx with (((hx | hx | hx | hx | hx | hx) | (hx | hx)) |
          (hx | hx | hx | hx)) | (hx | hx)
      · exact D.disj13 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨a, rfl⟩)
      · exact D.disj23 _ (Or.inl ⟨a, hx.symm⟩) (Or.inl ⟨a, rfl⟩)
      · exact D.disj13 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨a, rfl⟩)
      · exact D.inj3.ne hab.symm hx.symm
      · exact D.disj34 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, hx.symm⟩)
      · exact D.disj23 _ (Or.inl ⟨b, hx.symm⟩) (Or.inl ⟨a, rfl⟩)
      · exact D.disj34 _ (Or.inl ⟨a, rfl⟩) (hB4_sub _ hx)
      · exact D.disj23 _ (hB2_sub _ hx) (Or.inl ⟨a, rfl⟩)
      · exact D.disj23 _ (Or.inl ⟨c, hx.symm⟩) (Or.inl ⟨a, rfl⟩)
      · exact D.disj34 _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨c, hx.symm⟩)
      · exact D.inj3.ne hac.symm hx.symm
      · exact D.disj13 _ (Or.inl ⟨c, hx.symm⟩) (Or.inl ⟨a, rfl⟩)
      · exact (hB3_ne _ hx).1 rfl
      · exact D.disj13 _ (hB1_sub _ hx) (Or.inl ⟨a, rfl⟩)
  have hS : L.toFinset = S := by
    ext x
    rw [List.mem_toFinset, D.cover]
    dsimp only [L]
    rw [case2TourList_eq]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave]
    constructor
    · rintro (((((rfl | rfl | rfl | rfl | rfl | rfl) | (hx | hx)) |
          (rfl | rfl | rfl | rfl)) | (hx | hx)) | rfl)
      · exact Or.inl (Or.inl ⟨a, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨a, rfl⟩))
      · exact Or.inl (Or.inl ⟨b, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨b, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inl ⟨b, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (hB4_sub _ hx)))
      · exact Or.inr (Or.inl (hB2_sub _ hx))
      · exact Or.inr (Or.inl (Or.inl ⟨c, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨c, rfl⟩)))
      · exact Or.inl (Or.inl ⟨c, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl (hB3_sub _ hx)))
      · exact Or.inl (hB1_sub _ hx)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨a, rfl⟩)))
    · rintro ((⟨k, rfl⟩ | hx) | (⟨k, rfl⟩ | hx) | (⟨k, rfl⟩ | hx) | (⟨k, rfl⟩ | hx))
      · by_cases hka : k = a
        · subst hka; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
        by_cases hkb : k = b
        · subst hkb; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
        by_cases hkc : k = c
        · subst hkc; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        exact Or.inl (Or.inr (Or.inr (List.mem_append_left _
          (mem_dropThreeFromFive.mpr ⟨k, hka, hkb, hkc, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inr (List.mem_append_right _ hx)))
      · by_cases hka : k = a
        · subst hka; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
        by_cases hkb : k = b
        · subst hkb; exact Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
        by_cases hkc : k = c
        · subst hkc; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (List.mem_append_left _
          (mem_dropThreeFromFive.mpr ⟨k, hka, hkb, hkc, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (List.mem_append_right _ hx)))))
      · by_cases hka : k = a
        · subst hka; exact Or.inr rfl
        by_cases hkb : k = b
        · subst hkb; exact Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        by_cases hkc : k = c
        · subst hkc; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        exact Or.inl (Or.inr (Or.inl (List.mem_append_left _
          (mem_dropThreeFromFive.mpr ⟨k, hka, hkb, hkc, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inl (List.mem_append_right _ hx)))
      · by_cases hkb : k = b
        · subst hkb; exact Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        by_cases hkc : k = c
        · subst hkc; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (List.mem_append_left _
          (mem_dropTwoFromFive.mpr ⟨k, hkb, hkc, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (List.mem_append_right _ hx)))))
  refine ⟨hnd, hS, SpanningTour.isAcute_ofCycleList L hnd hS ?_ (fun i ↦ ?_), ?_⟩
  · rw [case2TourList_length]; omega
  · have hmap := case2TourList_map φ (g₁ a) (g₂ a) (g₃ a) (g₁ b) (g₂ b) (g₃ b) (g₄ b)
      (g₁ c) (g₂ c) (g₃ c) (g₄ c) B₁ B₂ B₃ B₄
    have hlen_m : (L.map φ).length = L.length := List.length_map ..
    have hang := case2TourList_isAcute
      (D.q1 _ (Or.inl ⟨a, rfl⟩)) (D.q2 _ (Or.inl ⟨a, rfl⟩))
      (D.q3 _ (Or.inl ⟨a, rfl⟩)) (D.q4 _ (Or.inl ⟨a, rfl⟩))
      (D.q1 _ (Or.inl ⟨b, rfl⟩)) (D.q2 _ (Or.inl ⟨b, rfl⟩))
      (D.q3 _ (Or.inl ⟨b, rfl⟩)) (D.q4 _ (Or.inl ⟨b, rfl⟩))
      (D.q1 _ (Or.inl ⟨c, rfl⟩)) (D.q2 _ (Or.inl ⟨c, rfl⟩))
      (D.q3 _ (Or.inl ⟨c, rfl⟩)) (D.q4 _ (Or.inl ⟨c, rfl⟩))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q1 y (hB1_sub y hy))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q2 y (hB2_sub y hy))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q3 y (hB3_sub y hy))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact D.q4 y (hB4_sub y hy))
      (by simp [hB3_len, hB1_len, D.len13]) (by simp [hB4_len, hB2_len, D.len24]; omega)
      hwA hwB (isBelow_iff.mpr hbelow) hBup hCup
    have hspec := hang ⟨i.val, by rw [← hmap, hlen_m]; exact i.isLt⟩
    have hget_aux : ∀ (M : List (EuclideanSpace ℝ (Fin 2))) (hM : M = L.map φ) (k : ℕ)
        (hk : k < L.length), M[k]'(by rw [hM, hlen_m]; exact hk) = φ (L[k]'hk) := by
      rintro _ rfl k hk; exact List.getElem_map ..
    have hget : ∀ k (hk : k < L.length),
        (case2TourList (φ (g₁ a)) (φ (g₂ a)) (φ (g₃ a)) (φ (g₁ b)) (φ (g₂ b)) (φ (g₃ b))
          (φ (g₄ b)) (φ (g₁ c)) (φ (g₂ c)) (φ (g₃ c)) (φ (g₄ c))
          (B₁.map φ) (B₂.map φ) (B₃.map φ) (B₄.map φ))[k]'(by rw [← hmap, hlen_m]; exact hk) =
          φ (L[k]'hk) := fun k hk ↦ hget_aux _ hmap.symm k hk
    have hlen_eq : (case2TourList (φ (g₁ a)) (φ (g₂ a)) (φ (g₃ a)) (φ (g₁ b)) (φ (g₂ b))
        (φ (g₃ b)) (φ (g₄ b)) (φ (g₁ c)) (φ (g₂ c)) (φ (g₃ c)) (φ (g₄ c))
        (B₁.map φ) (B₂.map φ) (B₃.map φ) (B₄.map φ)).length = L.length := by
      rw [← hmap, hlen_m]
    have hL_pos : 0 < L.length := by rw [case2TourList_length]; omega
    rw [← angle_map_equiv φ]
    convert hspec using 2
    · exact (hget i.val i.isLt).symm
    · exact (hget _ (Nat.mod_lt _ hL_pos)).symm.trans (by congr 1; simp [hlen_eq])
    · exact (hget _ (Nat.mod_lt _ hL_pos)).symm.trans (by congr 1; simp [hlen_eq])
  · have := D.cardS; omega

private lemma runCase2FromFive_spec
    {ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ g₃ g₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {s₁ s₂ s₃ s₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData ψ S g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄) {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwA : IsWeaklyConcaveObtuseWithCenter (ψ (g₂ a)) (ψ (g₁ a)) (ψ (g₃ a)) (ψ (g₄ a)))
    (hwB : IsWeaklyConcaveObtuseWithCenter (ψ (g₂ b)) (ψ (g₁ b)) (ψ (g₃ b)) (ψ (g₄ b)))
    (hAup : IsUpward (ψ (g₁ a)) (ψ (g₂ a)) (ψ (g₃ a)) (ψ (g₄ a)))
    (hBup : IsUpward (ψ (g₁ b)) (ψ (g₂ b)) (ψ (g₃ b)) (ψ (g₄ b)))
    (hCup : IsUpward (ψ (g₁ c)) (ψ (g₂ c)) (ψ (g₃ c)) (ψ (g₄ c))) :
    let res := runCase2FromFive ψ g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄ a b c
    ∃ (hnd : res.1.Nodup) (hS : res.1.toFinset = S),
      (SpanningTour.ofCycleList res.1 hnd hS).IsAcute ∧ res.2 = S.card + 25 := by
  dsimp only [runCase2FromFive]
  split_ifs with hle
  · exact runCase2Ordered_spec D hab hac hbc hwA hwB hle hBup hCup
  · push Not at hle
    exact runCase2Ordered_spec D hab.symm hbc hac hwB hwA hle.le hAup hCup

private lemma runThreeUpwardFromFive_spec
    {ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ g₃ g₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {s₁ s₂ s₃ s₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData ψ S g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄) {i j l : Fin 5}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hItc : IsTypeCQuadrantQuadruple (ψ (g₁ i)) (ψ (g₂ i)) (ψ (g₃ i)) (ψ (g₄ i)))
    (hJtc : IsTypeCQuadrantQuadruple (ψ (g₁ j)) (ψ (g₂ j)) (ψ (g₃ j)) (ψ (g₄ j)))
    (hLtc : IsTypeCQuadrantQuadruple (ψ (g₁ l)) (ψ (g₂ l)) (ψ (g₃ l)) (ψ (g₄ l)))
    (hIup : IsUpward (ψ (g₁ i)) (ψ (g₂ i)) (ψ (g₃ i)) (ψ (g₄ i)))
    (hJup : IsUpward (ψ (g₁ j)) (ψ (g₂ j)) (ψ (g₃ j)) (ψ (g₄ j)))
    (hLup : IsUpward (ψ (g₁ l)) (ψ (g₂ l)) (ψ (g₃ l)) (ψ (g₄ l))) :
    let res := runThreeUpwardFromFive ψ g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄ i j l
    ∃ (hnd : res.1.Nodup) (hS : res.1.toFinset = S),
      (SpanningTour.ofCycleList res.1 hnd hS).IsAcute ∧ res.2 = S.card + 25 := by
  have hci := typeC_center_in_upper_of_upward hItc hIup
  have hcj := typeC_center_in_upper_of_upward hJtc hJup
  have hcl := typeC_center_in_upper_of_upward hLtc hLup
  dsimp only [runThreeUpwardFromFive]
  split_ifs with h1 h2 h3 h4 h5
  · exact runCase2FromFive_spec D hij hil hjl h1.1 h1.2 hIup hJup hLup
  · exact runCase2FromFive_spec D hil hij hjl.symm h2.1 h2.2 hIup hLup hJup
  · exact runCase2FromFive_spec D hjl hij.symm hil.symm h3.1 h3.2 hJup hLup hIup
  · exact runCase2FromFive_spec D.reflectY_trans hij hil hjl
      (isWeaklyObtuse_center_q1_reflectY h4.1) (isWeaklyObtuse_center_q1_reflectY h4.2)
      ((isUpward_reflectY_iff _ _ _ _).mpr hIup) ((isUpward_reflectY_iff _ _ _ _).mpr hJup)
      ((isUpward_reflectY_iff _ _ _ _).mpr hLup)
  · exact runCase2FromFive_spec D.reflectY_trans hil hij hjl.symm
      (isWeaklyObtuse_center_q1_reflectY h5.1) (isWeaklyObtuse_center_q1_reflectY h5.2)
      ((isUpward_reflectY_iff _ _ _ _).mpr hIup) ((isUpward_reflectY_iff _ _ _ _).mpr hLup)
      ((isUpward_reflectY_iff _ _ _ _).mpr hJup)
  · have hj1l1 : IsWeaklyConcaveObtuseWithCenter (ψ (g₁ j)) (ψ (g₂ j)) (ψ (g₃ j)) (ψ (g₄ j)) ∧
        IsWeaklyConcaveObtuseWithCenter (ψ (g₁ l)) (ψ (g₂ l)) (ψ (g₃ l)) (ψ (g₄ l)) := by
      rcases hci with hi1 | hi2 <;> rcases hcj with hj1 | hj2 <;> rcases hcl with hl1 | hl2
      · exact ⟨hj1, hl1⟩
      · exact absurd ⟨hi1, hj1⟩ h4
      · exact absurd ⟨hi1, hl1⟩ h5
      · exact absurd ⟨hj2, hl2⟩ h3
      · exact ⟨hj1, hl1⟩
      · exact absurd ⟨hi2, hl2⟩ h2
      · exact absurd ⟨hi2, hj2⟩ h1
      · exact absurd ⟨hi2, hj2⟩ h1
    exact runCase2FromFive_spec D.reflectY_trans hjl hij.symm hil.symm
      (isWeaklyObtuse_center_q1_reflectY hj1l1.1) (isWeaklyObtuse_center_q1_reflectY hj1l1.2)
      ((isUpward_reflectY_iff _ _ _ _).mpr hJup) ((isUpward_reflectY_iff _ _ _ _).mpr hLup)
      ((isUpward_reflectY_iff _ _ _ _).mpr hIup)

private lemma buildFromThreeVert_spec
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ f₃ f₄ : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ t₃ t₄ : List (EuclideanSpace ℝ (Fin 2))}
    (D : FrameFiveData φ S f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄) {i j l : Fin 5}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hvi : IsVertClassified (φ (f₁ i)) (φ (f₂ i)) (φ (f₃ i)) (φ (f₄ i)))
    (hvj : IsVertClassified (φ (f₁ j)) (φ (f₂ j)) (φ (f₃ j)) (φ (f₄ j)))
    (hvl : IsVertClassified (φ (f₁ l)) (φ (f₂ l)) (φ (f₃ l)) (φ (f₄ l))) :
    let res := buildFromThreeVert φ f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ i j l
    ∃ (hnd : res.1.Nodup) (hS : res.1.toFinset = S),
      (SpanningTour.ofCycleList res.1 hnd hS).IsAcute ∧ res.2 = S.card + 25 := by
  dsimp only [buildFromThreeVert]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact runCase1FromFive_spec D hij h1.1 h1.2
  · exact runCase1FromFive_spec D hij.symm h2.1 h2.2
  · exact runCase1FromFive_spec D hil h3.1 h3.2
  · exact runCase1FromFive_spec D hil.symm h4.1 h4.2
  · exact runCase1FromFive_spec D hjl h5.1 h5.2
  · exact runCase1FromFive_spec D hjl.symm h6.1 h6.2
  · have htc : IsTypeCQuadrantQuadruple (φ (f₁ i)) (φ (f₂ i)) (φ (f₃ i)) (φ (f₄ i)) ∧
        IsTypeCQuadrantQuadruple (φ (f₁ j)) (φ (f₂ j)) (φ (f₃ j)) (φ (f₄ j)) ∧
        IsTypeCQuadrantQuadruple (φ (f₁ l)) (φ (f₂ l)) (φ (f₃ l)) (φ (f₄ l)) ∧
        IsUpward (φ (f₁ j)) (φ (f₂ j)) (φ (f₃ j)) (φ (f₄ j)) ∧
        IsUpward (φ (f₁ l)) (φ (f₂ l)) (φ (f₃ l)) (φ (f₄ l)) := by
      rcases hvi with ⟨hiu, hid⟩ | ⟨hitc, _⟩
      · rcases hvj with ⟨hju, hjd⟩ | ⟨_, hjv⟩
        · exact absurd ⟨hiu, hjd⟩ h1
        · rcases (isVertical_iff _ _ _ _).mp hjv with hju | hjd
          · exact absurd ⟨hju, hid⟩ h2
          · exact absurd ⟨hiu, hjd⟩ h1
      · rcases hvj with ⟨hju, hjd⟩ | ⟨hjtc, hjv⟩
        · exact absurd ⟨h7, hjd⟩ h1
        · rcases (isVertical_iff _ _ _ _).mp hjv with hju | hjd
          · rcases hvl with ⟨hlu, hld⟩ | ⟨hltc, hlv⟩
            · exact absurd ⟨h7, hld⟩ h3
            · rcases (isVertical_iff _ _ _ _).mp hlv with hlu | hld
              · exact ⟨hitc, hjtc, hltc, hju, hlu⟩
              · exact absurd ⟨h7, hld⟩ h3
          · exact absurd ⟨h7, hjd⟩ h1
    exact runThreeUpwardFromFive_spec D hij hil hjl htc.1 htc.2.1 htc.2.2.1
      h7 htc.2.2.2.1 htc.2.2.2.2
  · have htc : IsTypeCQuadrantQuadruple (φ (f₁ i)) (φ (f₂ i)) (φ (f₃ i)) (φ (f₄ i)) ∧
        IsTypeCQuadrantQuadruple (φ (f₁ j)) (φ (f₂ j)) (φ (f₃ j)) (φ (f₄ j)) ∧
        IsTypeCQuadrantQuadruple (φ (f₁ l)) (φ (f₂ l)) (φ (f₃ l)) (φ (f₄ l)) ∧
        IsDownward (φ (f₁ i)) (φ (f₂ i)) (φ (f₃ i)) (φ (f₄ i)) ∧
        IsDownward (φ (f₁ j)) (φ (f₂ j)) (φ (f₃ j)) (φ (f₄ j)) ∧
        IsDownward (φ (f₁ l)) (φ (f₂ l)) (φ (f₃ l)) (φ (f₄ l)) := by
      rcases hvi with ⟨hiu, _⟩ | ⟨hitc, hiv⟩
      · exact absurd hiu h7
      · rcases (isVertical_iff _ _ _ _).mp hiv with hiu | hid
        · exact absurd hiu h7
        · rcases hvj with ⟨hju, _⟩ | ⟨hjtc, hjv⟩
          · exact absurd ⟨hju, hid⟩ h2
          · rcases (isVertical_iff _ _ _ _).mp hjv with hju | hjd
            · exact absurd ⟨hju, hid⟩ h2
            · rcases hvl with ⟨hlu, _⟩ | ⟨hltc, hlv⟩
              · exact absurd ⟨hlu, hid⟩ h4
              · rcases (isVertical_iff _ _ _ _).mp hlv with hlu | hld
                · exact absurd ⟨hlu, hid⟩ h4
                · exact ⟨hitc, hjtc, hltc, hid, hjd, hld⟩
    exact runThreeUpwardFromFive_spec D.reflectX_trans hij hil hjl
      (isTypeC_reflectX htc.1) (isTypeC_reflectX htc.2.1) (isTypeC_reflectX htc.2.2.1)
      ((isUpward_reflectX_iff _ _ _ _).mpr htc.2.2.2.1)
      ((isUpward_reflectX_iff _ _ _ _).mpr htc.2.2.2.2.1)
      ((isUpward_reflectX_iff _ _ _ _).mpr htc.2.2.2.2.2)

private lemma buildFromFrameLists_spec
    {φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L₁ L₂ L₃ L₄ : List (EuclideanSpace ℝ (Fin 2))}
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup) (hnd₃ : L₃.Nodup) (hnd₄ : L₄.Nodup)
    (hpart : IsBalancedQuadrantPartition (S.image φ)
      (L₁.toFinset.image φ) (L₂.toFinset.image φ)
      (L₃.toFinset.image φ) (L₄.toFinset.image φ) 5) :
    let res := buildFromFrameLists φ L₁ L₂ L₃ L₄
    ∃ (hnd : res.1.Nodup) (hS : res.1.toFinset = S),
      (SpanningTour.ofCycleList res.1 hnd hS).IsAcute ∧ res.2 = S.card + 25 := by
  rcases (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mp hpart with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc13, hc24, hk1, hk2, hq1, hq2, hq3, hq4⟩
  have hinj := φ.injective
  have hL1_card : L₁.length = (L₁.toFinset.image φ).card := by
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd₁]
  have hL2_card : L₂.length = (L₂.toFinset.image φ).card := by
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd₂]
  have hL3_card : L₃.length = (L₃.toFinset.image φ).card := by
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd₃]
  have hL4_card : L₄.length = (L₄.toFinset.image φ).card := by
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd₄]
  obtain ⟨f₁, t₁, hs₁, hlen₁, hcov₁, hndf₁⟩ := splitFive_of_length_ge (by omega : 5 ≤ L₁.length)
  obtain ⟨f₂, t₂, hs₂, hlen₂, hcov₂, hndf₂⟩ := splitFive_of_length_ge (by omega : 5 ≤ L₂.length)
  obtain ⟨f₃, t₃, hs₃, hlen₃, hcov₃, hndf₃⟩ := splitFive_of_length_ge (by omega : 5 ≤ L₃.length)
  obtain ⟨f₄, t₄, hs₄, hlen₄, hcov₄, hndf₄⟩ := splitFive_of_length_ge (by omega : 5 ≤ L₄.length)
  have h1' := hndf₁ hnd₁; have h2' := hndf₂ hnd₂; have h3' := hndf₃ hnd₃; have h4' := hndf₄ hnd₄
  have hdisj : ∀ {A B : List (EuclideanSpace ℝ (Fin 2))},
      Disjoint (A.toFinset.image φ) (B.toFinset.image φ) → ∀ x, x ∈ A → x ∉ B := by
    intro A B hAB x hxA hxB
    exact Finset.disjoint_left.mp hAB
      (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr hxA))
      (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr hxB))
  have hcardS : S.card = L₁.length + L₂.length + L₃.length + L₄.length := by
    have hSimg : (S.image φ).card = S.card := Finset.card_image_of_injective S hinj
    rw [← hSimg, ← hunion,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint h12]
    · omega
    · exact Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
  have hmemS : ∀ x, x ∈ S ↔ x ∈ L₁ ∨ x ∈ L₂ ∨ x ∈ L₃ ∨ x ∈ L₄ := by
    intro x
    have hiff : φ x ∈ S.image φ ↔ x ∈ S :=
      ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩; exact (hinj hyx) ▸ hy,
        fun h ↦ Finset.mem_image_of_mem φ h⟩
    rw [← hiff, ← hunion]
    simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro (((⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩) | ⟨y, hy, hyx⟩) | ⟨y, hy, hyx⟩)
      · exact Or.inl ((hinj hyx) ▸ hy)
      · exact Or.inr (Or.inl ((hinj hyx) ▸ hy))
      · exact Or.inr (Or.inr (Or.inl ((hinj hyx) ▸ hy)))
      · exact Or.inr (Or.inr (Or.inr ((hinj hyx) ▸ hy)))
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl (Or.inl ⟨x, h, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨x, h, rfl⟩))
      · exact Or.inl (Or.inr ⟨x, h, rfl⟩)
      · exact Or.inr ⟨x, h, rfl⟩
  have D : FrameFiveData φ S f₁ f₂ f₃ f₄ t₁ t₂ t₃ t₄ :=
    { inj1 := h1'.1, inj2 := h2'.1, inj3 := h3'.1, inj4 := h4'.1
      nd1 := h1'.2.1, nd2 := h2'.2.1, nd3 := h3'.2.1, nd4 := h4'.2.1
      disj_ft1 := h1'.2.2, disj_ft2 := h2'.2.2, disj_ft3 := h3'.2.2, disj_ft4 := h4'.2.2
      len13 := by omega, len24 := by omega
      disj12 := fun x hx1 hx2 ↦ hdisj h12 x ((hcov₁ x).mpr hx1) ((hcov₂ x).mpr hx2)
      disj13 := fun x hx1 hx3 ↦ hdisj h13 x ((hcov₁ x).mpr hx1) ((hcov₃ x).mpr hx3)
      disj14 := fun x hx1 hx4 ↦ hdisj h14 x ((hcov₁ x).mpr hx1) ((hcov₄ x).mpr hx4)
      disj23 := fun x hx2 hx3 ↦ hdisj h23 x ((hcov₂ x).mpr hx2) ((hcov₃ x).mpr hx3)
      disj24 := fun x hx2 hx4 ↦ hdisj h24 x ((hcov₂ x).mpr hx2) ((hcov₄ x).mpr hx4)
      disj34 := fun x hx3 hx4 ↦ hdisj h34 x ((hcov₃ x).mpr hx3) ((hcov₄ x).mpr hx4)
      cover := fun x ↦ by rw [hmemS, hcov₁, hcov₂, hcov₃, hcov₄]
      cardS := by omega
      q1 := fun x hx ↦ hq1 (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr ((hcov₁ x).mpr hx)))
      q2 := fun x hx ↦ hq2 (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr ((hcov₂ x).mpr hx)))
      q3 := fun x hx ↦ hq3 (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr ((hcov₃ x).mpr hx)))
      q4 := fun x hx ↦ hq4 (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr ((hcov₄ x).mpr hx))) }
  have hclass : ∀ k : Fin 5,
      IsVertClassified (φ (f₁ k)) (φ (f₂ k)) (φ (f₃ k)) (φ (f₄ k)) ∨
        IsHorizClassified (φ (f₁ k)) (φ (f₂ k)) (φ (f₃ k)) (φ (f₄ k)) := fun k ↦ by
    apply quadruple_vert_or_horiz_classified
      (D.q1 _ (Or.inl ⟨k, rfl⟩)) (D.q2 _ (Or.inl ⟨k, rfl⟩))
      (D.q3 _ (Or.inl ⟨k, rfl⟩)) (D.q4 _ (Or.inl ⟨k, rfl⟩))
    exact pairwise_ne_card_four
      (fun h ↦ D.disj12 _ (Or.inl ⟨k, rfl⟩) (Or.inl ⟨k, (hinj h).symm⟩))
      (fun h ↦ D.disj13 _ (Or.inl ⟨k, rfl⟩) (Or.inl ⟨k, (hinj h).symm⟩))
      (fun h ↦ D.disj14 _ (Or.inl ⟨k, rfl⟩) (Or.inl ⟨k, (hinj h).symm⟩))
      (fun h ↦ D.disj23 _ (Or.inl ⟨k, rfl⟩) (Or.inl ⟨k, (hinj h).symm⟩))
      (fun h ↦ D.disj24 _ (Or.inl ⟨k, rfl⟩) (Or.inl ⟨k, (hinj h).symm⟩))
      (fun h ↦ D.disj34 _ (Or.inl ⟨k, rfl⟩) (Or.inl ⟨k, (hinj h).symm⟩))
  dsimp only [buildFromFrameLists]
  rw [hs₁, hs₂, hs₃, hs₄]
  dsimp only
  rcases findTriple5_or hclass with ⟨i, j, l, hV⟩ | ⟨hVnone, i, j, l, hH⟩
  · rw [hV]
    obtain ⟨hij, hil, hjl, hvi, hvj, hvl⟩ := findTriple5_some hV
    exact buildFromThreeVert_spec D hij hil hjl hvi hvj hvl
  · rw [hVnone]
    dsimp only
    rw [hH]
    obtain ⟨hij, hil, hjl, hhi, hhj, hhl⟩ := findTriple5_some hH
    exact buildFromThreeVert_spec D.rot90_trans hij hil hjl
      (isVertClassified_rot90_of_horiz hhi)
      (isVertClassified_rot90_of_horiz hhj)
      (isVertClassified_rot90_of_horiz hhl)

/-- **Theorem 1, linear-time construction (`main.tex:104-105`, `243`)**:
Given an equitable orthogonal partition `(o, u, v, L₁, L₂, L₃, L₄)` of a set `S` of `n ≥ 20`
points in the plane (`n` even), `buildAcuteTourLinear o u v L₁ L₂ L₃ L₄` constructs a
duplicate-free list spanning `S` that forms an acute spanning tour in exact linear step count
`S.card + 25` (`≤ S.card + 32`). -/
theorem buildAcuteTourLinear_spec {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {o u v : EuclideanSpace ℝ (Fin 2)}
    {L₁ L₂ L₃ L₄ : List (EuclideanSpace ℝ (Fin 2))}
    (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup) (hnd₃ : L₃.Nodup) (hnd₄ : L₄.Nodup)
    (hpart : IsEquitableOrthogonalPartition S o u v
      L₁.toFinset L₂.toFinset L₃.toFinset L₄.toFinset)
    (h20 : 20 ≤ S.card) :
    let res := buildAcuteTourLinear o u v L₁ L₂ L₃ L₄
    ∃ (hnd : res.1.Nodup) (hS : res.1.toFinset = S),
      (SpanningTour.ofCycleList res.1 hnd hS).IsAcute ∧ res.2 = S.card + 25 := by
  rcases (isEquitableOrthogonalPartition_iff _ _ _ _ _ _ _ _).mp hpart with
    ⟨hu, hv, huv, h12, h13, h14, h23, h24, h34, hunion, hc1, hc3, hc2, hc4, hq1, hq2, hq3, hq4⟩
  dsimp only [buildAcuteTourLinear]
  simp only [hu, hv, huv, and_self, ↓reduceDIte]
  let φ := frameAffineIsometryEquiv o u v hu hv huv
  have hinj := φ.injective
  have hdisj : ∀ {A B : Finset (EuclideanSpace ℝ (Fin 2))},
      Disjoint A B → Disjoint (A.image φ) (B.image φ) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_image.mp hzA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hzB with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp hAB ha ((hinj hba) ▸ hb)
  have hcardS : (S.image φ).card = S.card := Finset.card_image_of_injective S hinj
  have hbal : IsBalancedQuadrantPartition (S.image φ)
      (L₁.toFinset.image φ) (L₂.toFinset.image φ)
      (L₃.toFinset.image φ) (L₄.toFinset.image φ) 5 := by
    refine (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mpr
      ⟨hdisj h12, hdisj h13, hdisj h14, hdisj h23, hdisj h24, hdisj h34, ?_,
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]; omega,
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]; omega,
        by rw [Finset.card_image_of_injective _ hinj]; omega,
        by rw [Finset.card_image_of_injective _ hinj]; omega,
        ?_, ?_, ?_, ?_⟩
    · rw [← Finset.image_union, ← Finset.image_union, ← Finset.image_union, hunion]
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 0 (hq1 hp)
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 1 (hq2 hp)
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 2 (hq3 hp)
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 3 (hq4 hp)
  exact buildFromFrameLists_spec hnd₁ hnd₂ hnd₃ hnd₄ hbal

/-- Every planar set admitting a balanced quadrant partition with at least `5` points per quadrant
admits an acute spanning tour (`main.tex:239-290`). -/
theorem exists_acuteSpanningTour_of_balanced {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ 5) :
    ∃ T : SpanningTour S, T.IsAcute := by
  have hbal : IsBalancedQuadrantPartition (S.image (AffineIsometryEquiv.refl ℝ _))
      (S₁.toList.toFinset.image (AffineIsometryEquiv.refl ℝ _))
      (S₂.toList.toFinset.image (AffineIsometryEquiv.refl ℝ _))
      (S₃.toList.toFinset.image (AffineIsometryEquiv.refl ℝ _))
      (S₄.toList.toFinset.image (AffineIsometryEquiv.refl ℝ _)) 5 := by
    simpa [List.toFinset_toList] using hpart
  obtain ⟨hnd, hS, hacute, _⟩ := buildFromFrameLists_spec
    (Finset.nodup_toList S₁) (Finset.nodup_toList S₂)
    (Finset.nodup_toList S₃) (Finset.nodup_toList S₄) hbal
  exact ⟨SpanningTour.ofCycleList _ hnd hS, hacute⟩

/-- **Theorem 1** (`main.tex:102-105`):
Let `n ≥ 20` be an even integer. Then every set `S` of `n` points in the plane admits an acute
spanning tour. -/
theorem main_thr (S : Finset (EuclideanSpace ℝ (Fin 2))) (heven : Even S.card)
    (h20 : 20 ≤ S.card) :
    ∃ T : SpanningTour S, T.IsAcute := by
  obtain ⟨o, u, v, S₁, S₂, S₃, S₄, hpart⟩ := equitable_partition_lemma S heven
  have hpart' : IsEquitableOrthogonalPartition S o u v
      S₁.toList.toFinset S₂.toList.toFinset S₃.toList.toFinset S₄.toList.toFinset := by
    simpa [List.toFinset_toList] using hpart
  obtain ⟨hnd, hS, hacute, _⟩ := buildAcuteTourLinear_spec
    (Finset.nodup_toList S₁) (Finset.nodup_toList S₂)
    (Finset.nodup_toList S₃) (Finset.nodup_toList S₄) hpart' h20
  exact ⟨SpanningTour.ofCycleList _ hnd hS, hacute⟩

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- A concrete 20-point set in `ℝ²` with `5` points in each open quadrant (`k = 1..5`),
witnessing that the hypotheses of Theorem 1 (`main_thr`) and Lemma 1 (`equitable_partition_lemma`)
are jointly inhabited on an intended-domain 20-point configuration. -/
noncomputable def witnessTwentyPoints : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ : Finset (Fin 4 × Fin 5)).image (fun p ↦
    let k : ℝ := (p.2.val : ℝ) + 1
    match p.1 with
    | ⟨0, _⟩ => WithLp.toLp 2 ![k, k * k]
    | ⟨1, _⟩ => WithLp.toLp 2 ![-k, k * k]
    | ⟨2, _⟩ => WithLp.toLp 2 ![-k, -(k * k)]
    | ⟨3, _⟩ => WithLp.toLp 2 ![k, -(k * k)])

/-- **Joint non-vacuity witness** for Theorem 1 (`main_thr`) and Lemma 1
(`equitable_partition_lemma`): `witnessTwentyPoints` has exact even cardinality `20` and admits
an acute spanning tour. -/
theorem nonvacuity_twenty_points :
    witnessTwentyPoints.card = 20 ∧ Even witnessTwentyPoints.card ∧
      20 ≤ witnessTwentyPoints.card ∧
      ∃ T : SpanningTour witnessTwentyPoints, T.IsAcute := by
  have hinj : Function.Injective (fun p : Fin 4 × Fin 5 ↦
      let k : ℝ := (p.2.val : ℝ) + 1
      match p.1 with
      | ⟨0, _⟩ => WithLp.toLp 2 ![k, k * k]
      | ⟨1, _⟩ => WithLp.toLp 2 ![-k, k * k]
      | ⟨2, _⟩ => WithLp.toLp 2 ![-k, -(k * k)]
      | ⟨3, _⟩ => WithLp.toLp 2 ![k, -(k * k)]) := by
    rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hm1 : (0 : ℝ) < (m₁.val : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m₂.val : ℝ) + 1 := by positivity
    fin_cases q₁ <;> fin_cases q₂
    all_goals
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      first
        | exact Prod.ext rfl (Fin.ext (by exact_mod_cast (by linarith : (m₁.val : ℝ) = m₂.val)))
        | linarith
        | nlinarith
  have hcard : witnessTwentyPoints.card = 20 := by
    rw [witnessTwentyPoints, Finset.card_image_of_injective _ hinj]
    simp
  have heven : Even witnessTwentyPoints.card := ⟨10, by omega⟩
  have h20 : 20 ≤ witnessTwentyPoints.card := by omega
  exact ⟨hcard, heven, h20, main_thr witnessTwentyPoints heven h20⟩

/-- **Joint non-vacuity witness** for Lemma 3 (`obtuse_quadruple_lemma`) and Lemma 4
(`obtuse_quadruple_lemma2`): the strict-quadrant quadruple
`p₁ = (1, 4) ∈ Q₁`, `p₂ = (-1, 1) ∈ Q₂`, `p₃ = (-4, -1) ∈ Q₃`, `p₄ = (4, -4) ∈ Q₄`
is genuinely concave-obtuse with center `p₂ = (5/11)p₁ + (5/11)p₃ + (1/11)p₄`. -/
theorem nonvacuity_concave_obtuse_quadruple :
    ∃ p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ stdQuadrant 0 ∧ p₂ ∈ stdQuadrant 1 ∧ p₃ ∈ stdQuadrant 2 ∧ p₄ ∈ stdQuadrant 3 ∧
      IsConcaveObtuseWithCenter p₂ p₁ p₃ p₄ ∧
      IsConcaveObtuseQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 4]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, -1]
  let p₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, -4]
  have h12 : p₁ ≠ p₂ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₁, p₃] at this
  have h14 : p₁ ≠ p₄ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₁, p₄] at this
  have h23 : p₂ ≠ p₃ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₂, p₃] at this
  have h24 : p₂ ≠ p₄ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₂, p₄] at this
  have h34 : p₃ ≠ p₄ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₃, p₄] at this
  have hcard : ({p₁, p₃, p₄, p₂} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 :=
    pairwise_ne_card_four h13 h14 h12 h34 h23.symm h24.symm
  have hcenter : IsCenterOfQuadruple p₂ p₁ p₃ p₄ := by
    rw [isCenterOfQuadruple_iff]
    refine ⟨hcard, mem_convexHull_triple_iff.mpr ⟨5 / 11, 5 / 11, 1 / 11,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    ext i; fin_cases i <;> simp [p₁, p₂, p₃, p₄] <;> norm_num
  have hobt : IsConcaveObtuseWithCenter p₂ p₁ p₃ p₄ := by
    rw [isConcaveObtuseWithCenter_iff]
    refine ⟨hcenter, ?_, ?_, ?_⟩
    · rw [pi_div_two_lt_angle_iff_inner_neg, inner_plane_eq]; norm_num [p₁, p₂, p₃]
    · rw [pi_div_two_lt_angle_iff_inner_neg, inner_plane_eq]; norm_num [p₂, p₃, p₄]
    · rw [pi_div_two_lt_angle_iff_inner_neg, inner_plane_eq]; norm_num [p₁, p₂, p₄]
  have hEq : ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) = {p₁, p₃, p₄, p₂} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨p₁, p₂, p₃, p₄,
    (mem_stdQuadrant_zero).mpr ⟨by norm_num [p₁], by norm_num [p₁]⟩,
    (mem_stdQuadrant_one).mpr ⟨by norm_num [p₂], by norm_num [p₂]⟩,
    (mem_stdQuadrant_two).mpr ⟨by norm_num [p₃], by norm_num [p₃]⟩,
    (mem_stdQuadrant_three).mpr ⟨by norm_num [p₄], by norm_num [p₄]⟩,
    hobt, (isConcaveObtuseQuadruple_iff).mpr ⟨p₂, p₁, p₃, p₄, hEq, hobt⟩⟩

end Papers.arxiv_2112_00064
