module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPattern
public import Papers.arxiv_2112_14980.WordRAM.Squares

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Witnesses for All Headline Theorems

This module provides concrete, unconditional, intended-domain joint-hypothesis witnesses for every
headline theorem of Bernstine and Mizrahi (`arXiv:2112.14980v1`), confirming that no theorem
statement is vacuously true and that the enumerated copy sets are genuinely non-empty on concrete
integer point sets:

## Main results

* `witness_vanKreveld_deBerg_hypercube_theta`: instantiates Theorem 2.1 (`main.tex:148–150`) at
  `d = 2` on the 4-point unit square `P = {(0, 0), (1, 0), (0, 1), (1, 1)}` with
  `(hypercubesIn P).card = 1`.
* `witness_theorem_axis_parallel_squares_enumeration`: instantiates Intro Theorem 1 / Theorem 2.2
  (`main.tex:82–84, 180–182`) on the 4-point unit square and verifies that the unit square appears
  in the deduplicated Word-RAM output stream.
* `witness_proposition_axis_parallel_hypercubes_enumeration`: instantiates Proposition 3.1
  (`main.tex:241–243`) in `d = 3` on the 8-vertex unit cube and verifies that the unit cube
  appears in the deduplicated Word-RAM output stream.
* `witness_theorem_scaled_copies_1d`: instantiates Intro Theorem 2 / Theorem 3.2
  (`main.tex:99–101, 294–296`) in `d = 1` on the asymmetric 3-point pattern `Q = {0, 1, 3}` and
  verifies that the scaled copy `{1, 3, 7} = 2 · Q + 1` appears in the output stream.
* `witness_theorem_scaled_copies_2d_triangle`: instantiates Intro Theorem 2 / Theorem 3.2
  (`main.tex:99–101, 294–296`) in `d = 2` on the full-dimensional right triangle
  `Q = {(0, 0), (1, 0), (0, 1)}` and verifies that the scaled copy `{(1, 2), (3, 2), (1, 4)}`
  appears in the output stream.
* `witness_theorem_scaled_copies_irrational_1d`: instantiates Intro Theorem 2 / Theorem 3.2
  (`main.tex:99–101, 294–296`) in `d = 1` on the irrational-coordinate pattern
  `Q = {0, √2, 3√2}` and verifies that `{1, 3, 7} = (√2) · Q + 1` appears in the output stream.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.WordRAM

private theorem unitSquareList_nodup :
    ([![(0 : ℤ), 0], ![1, 0], ![0, 1], ![1, 1]] : List (Fin 2 → ℤ)).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h
  · have := congrFun h 0; simp at this
  · have := congrFun h 1; simp at this
  · have := congrFun h 0; simp at this
  · have := congrFun h 0; simp at this
  · have := congrFun h 1; simp at this
  · have := congrFun h 0; simp at this

private theorem unitSquare_mem_squaresIn :
    let P : List (Fin 2 → ℤ) := [![0, 0], ![1, 0], ![0, 1], ![1, 1]]
    embedIntSet P.toFinset ∈ squaresIn (embedIntSet P.toFinset) := by
  intro P
  rw [mem_hypercubesIn_iff]
  refine ⟨Finset.Subset.refl _, 1, 0, zero_lt_one, ?_⟩
  ext x
  simp only [P, mem_embedIntSet_iff, Finset.mem_image, mem_unitHypercubeVertices_iff,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, one_smul, add_zero]
  constructor
  · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · refine ⟨embedRat (fun _ ↦ 0), ⟨fun _ ↦ false, by congr 1⟩, ?_⟩
      ext i; fin_cases i <;> simp
    · refine ⟨embedRat (fun i ↦ if i = 0 then 1 else 0),
        ⟨fun i ↦ decide (i = 0), by congr 1; funext i; fin_cases i <;> simp⟩, ?_⟩
      ext i; fin_cases i <;> simp
    · refine ⟨embedRat (fun i ↦ if i = 1 then 1 else 0),
        ⟨fun i ↦ decide (i = 1), by congr 1; funext i; fin_cases i <;> simp⟩, ?_⟩
      ext i; fin_cases i <;> simp
    · refine ⟨embedRat (fun _ ↦ 1), ⟨fun _ ↦ true, by congr 1⟩, ?_⟩
      ext i; fin_cases i <;> simp
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    cases h0 : b 0 <;> cases h1 : b 1
    · exact ⟨![0, 0], Or.inl rfl, by ext i; fin_cases i <;> simp [h0, h1]⟩
    · exact ⟨![0, 1], Or.inr (Or.inr (Or.inl rfl)),
        by ext i; fin_cases i <;> simp [h0, h1]⟩
    · exact ⟨![1, 0], Or.inr (Or.inl rfl),
        by ext i; fin_cases i <;> simp [h0, h1]⟩
    · exact ⟨![1, 1], Or.inr (Or.inr (Or.inr rfl)),
        by ext i; fin_cases i <;> simp [h0, h1]⟩

/-- Non-degenerate witness for Theorem 2.1 (`vanKreveld_deBerg_hypercube_theta`,
`main.tex:148–150`) at `d = 2` on the 4-point unit square. -/
theorem witness_vanKreveld_deBerg_hypercube_theta :
    let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
      embedIntSet {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
    P.card = 4 ∧
    (hypercubesIn P).card = 1 ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ((hypercubesIn P).card : ℝ) ≤ c₂ * (P.card : ℝ) ^ (1 + 1 / (2 : ℝ)) := by
  intro P
  have hL : ([![(0 : ℤ), 0], ![1, 0], ![0, 1], ![1, 1]] : List (Fin 2 → ℤ)).toFinset =
      {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
    ext x; simp
  have hPcard : P.card = 4 := by
    change (embedIntSet {![(0 : ℤ), 0], ![1, 0], ![0, 1], ![1, 1]}).card = 4
    rw [card_embedIntSet, ← hL, List.toFinset_card_of_nodup unitSquareList_nodup]
    rfl
  have hmem : P ∈ hypercubesIn P := by
    have h := unitSquare_mem_squaresIn
    dsimp only at h
    rwa [hL] at h
  have hcard1 : (hypercubesIn P).card = 1 := by
    have heq : hypercubesIn P = {P} := by
      ext S
      rw [mem_hypercubesIn_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, c, t, hc, rfl⟩
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_image_of_injective _ (fun a b hab ↦
              smul_right_injective (EuclideanSpace ℝ (Fin 2)) hc.ne' (add_right_cancel hab)),
          card_unitHypercubeVertices, hPcard]
        norm_num
      · rintro rfl
        exact (mem_hypercubesIn_iff.mp hmem)
    rw [heq, Finset.card_singleton]
  obtain ⟨c₁, c₂, hc₁, hc₂, hup, _⟩ := vanKreveld_deBerg_hypercube_theta (d := 2) (by decide)
  exact ⟨hPcard, hcard1, c₁, c₂, hc₁, hc₂, hup P⟩

/-- Non-degenerate witness for Intro Theorem 1 / Theorem 2.2
(`theorem_axis_parallel_squares_enumeration`, `main.tex:82–84, 180–182`) on the 4-point unit
square. -/
theorem witness_theorem_axis_parallel_squares_enumeration :
    let P : List (Fin 2 → ℤ) := [![0, 0], ![1, 0], ![0, 1], ![1, 1]]
    ∃ (r Cw Ctime Cspace w : ℕ) (E : StreamingEnumerator r) (batches : List (List ℕ)),
      P.Nodup ∧
      Fits w (Cw * (P.length + maxCoordMag P + 1)) ∧
      E.RunsWithin w (encodePoints P) batches
        (Ctime * (P.length * Nat.sqrt P.length + 1))
        (Cspace * (P.length + 1)) ∧
      (decodeEnumeratedSets 4 P batches).Nodup ∧
      embedIntSet P.toFinset ∈ (decodeEnumeratedSets 4 P batches).toFinset := by
  intro P
  obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ := theorem_axis_parallel_squares_enumeration
  let w := Cw * (P.length + maxCoordMag P + 1)
  have hfit : Fits w (Cw * (P.length + maxCoordMag P + 1)) := fits_self w
  obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w unitSquareList_nodup hfit
  exact ⟨r, Cw, Ctime, Cspace, w, E, batches, unitSquareList_nodup, hfit, hrun, hnd_b,
    heq_b.symm ▸ unitSquare_mem_squaresIn⟩

/-- Non-degenerate witness for Proposition 3.1
(`proposition_axis_parallel_hypercubes_enumeration`, `main.tex:241–243`) in `d = 3` on the
8-vertex unit cube. -/
theorem witness_proposition_axis_parallel_hypercubes_enumeration :
    let P : List (Fin 3 → ℤ) :=
      (List.finRange 8).map (fun k i ↦ if (k.val / 2 ^ i.val) % 2 = 1 then (1 : ℤ) else 0)
    ∃ (r Cw Ctime Cspace w : ℕ) (E : StreamingEnumerator r) (batches : List (List ℕ)),
      P.Nodup ∧
      P.length = 8 ∧
      Fits w (Cw * (P.length + maxCoordMag P + 1)) ∧
      E.RunsWithin w (encodePoints P) batches
        (Ctime * (P.length * intRoot 3 P.length + 1))
        (Cspace * (P.length + 1)) ∧
      (decodeEnumeratedSets (2 ^ 3) P batches).Nodup ∧
      embedIntSet P.toFinset ∈ (decodeEnumeratedSets (2 ^ 3) P batches).toFinset := by
  intro P
  have hinj : Function.Injective
      (fun (k : Fin 8) (i : Fin 3) ↦ if (k.val / 2 ^ i.val) % 2 = 1 then (1 : ℤ) else 0) := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    fin_cases a <;> fin_cases b <;> simp_all
  have hnd : P.Nodup := List.Nodup.map hinj (List.nodup_finRange 8)
  have hlen : P.length = 8 := by simp [P]
  have hmem : embedIntSet P.toFinset ∈ hypercubesIn (embedIntSet P.toFinset) := by
    rw [mem_hypercubesIn_iff]
    refine ⟨Finset.Subset.refl _, 1, 0, zero_lt_one, ?_⟩
    ext x
    simp only [P, mem_embedIntSet_iff, Finset.mem_image, mem_unitHypercubeVertices_iff,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, one_smul, add_zero]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨embedRat (fun i ↦ if decide ((k.val / 2 ^ i.val) % 2 = 1) then 1 else 0),
        ⟨fun i ↦ decide ((k.val / 2 ^ i.val) % 2 = 1), rfl⟩, ?_⟩
      ext i
      by_cases h : (k.val / 2 ^ i.val) % 2 = 1 <;> simp [h]
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      let kv : ℕ := (if b 0 then 1 else 0) + 2 * (if b 1 then 1 else 0) +
        4 * (if b 2 then 1 else 0)
      have hkv : kv < 8 := by dsimp only [kv]; split_ifs <;> omega
      refine ⟨_, ⟨⟨kv, hkv⟩, rfl⟩, ?_⟩
      ext i
      fin_cases i <;>
        (cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
          simp [kv, h0, h1, h2])
  obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ :=
    proposition_axis_parallel_hypercubes_enumeration (d := 3) (by decide)
  let w := Cw * (P.length + maxCoordMag P + 1)
  have hfit : Fits w (Cw * (P.length + maxCoordMag P + 1)) := fits_self w
  obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w hnd hfit
  exact ⟨r, Cw, Ctime, Cspace, w, E, batches, hnd, hlen, hfit, hrun, hnd_b, heq_b.symm ▸ hmem⟩

/-- Non-degenerate 1D witness for Intro Theorem 2 / Theorem 3.2
(`theorem_scaled_copies_enumeration`, `main.tex:99–101, 294–296`) on the asymmetric 3-point
pattern `Q = {0, 1, 3}` and its scaled copy `{1, 3, 7} = 2 · Q + 1` inside `P = {1, 3, 7, 10}`. -/
theorem witness_theorem_scaled_copies_1d :
    let Q : Finset (Fin 1 → ℚ) := {![0], ![1], ![3]}
    let P : List (Fin 1 → ℤ) := [![1], ![3], ![7], ![10]]
    IsFullDimensional (embedRatSet Q) ∧
    ∃ (r Cw Ctime Cspace w : ℕ) (E : StreamingEnumerator r) (batches : List (List ℕ)),
      P.Nodup ∧
      Fits w (Cw * (P.length + maxCoordMag P + 1)) ∧
      E.RunsWithin w (encodePoints P) batches
        (Ctime * (P.length * intRoot 1 P.length + 1))
        (Cspace * (P.length + 1)) ∧
      (decodeEnumeratedSets Q.card P batches).Nodup ∧
      embedIntSet {![1], ![3], ![7]} ∈ (decodeEnumeratedSets Q.card P batches).toFinset := by
  intro Q P
  have hQ : IsFullDimensional (embedRatSet Q) := by
    rw [isFullDimensional_iff, eq_top_iff]
    intro x _
    have h0 : embedRat ![(0 : ℚ)] ∈ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 1))) :=
      Finset.mem_coe.mpr (embedRat_mem_embedRatSet (by simp [Q]))
    have h1 : embedRat ![(1 : ℚ)] ∈ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 1))) :=
      Finset.mem_coe.mpr (embedRat_mem_embedRatSet (by simp [Q]))
    have hm0 := subset_affineSpan ℝ _ h0
    have hd1 : embedRat ![(1 : ℚ)] -ᵥ embedRat ![(0 : ℚ)] ∈
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 1)))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h1) hm0
    have hdiff : x -ᵥ embedRat ![(0 : ℚ)] =
        (x 0) • (embedRat ![(1 : ℚ)] -ᵥ embedRat ![(0 : ℚ)]) := by
      ext i; fin_cases i; simp [vsub_eq_sub]
    have hmem_dir : x -ᵥ embedRat ![(0 : ℚ)] ∈
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 1)))).direction := by
      rw [hdiff]; exact Submodule.smul_mem _ _ hd1
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hm0
  have hnd : P.Nodup := by
    simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> (have := congrFun h 0; simp at this)
  have hmem : embedIntSet {![(1 : ℤ)], ![3], ![7]} ∈
      scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) := by
    rw [mem_scaledCopiesIn_iff]
    refine ⟨?_, 2, embedInt ![(1 : ℤ)], by norm_num, ?_⟩
    · apply embedIntSet_subset_embedIntSet
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · ext x
      simp only [Q, mem_embedIntSet_iff, Finset.mem_image, mem_embedRatSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl | rfl | rfl, rfl⟩
        · exact ⟨embedRat ![0], ⟨![0], Or.inl rfl, rfl⟩,
            by ext i; fin_cases i; simp⟩
        · exact ⟨embedRat ![1], ⟨![1], Or.inr (Or.inl rfl), rfl⟩,
            by ext i; fin_cases i; simp; norm_num⟩
        · exact ⟨embedRat ![3], ⟨![3], Or.inr (Or.inr rfl), rfl⟩,
            by ext i; fin_cases i; simp; norm_num⟩
      · rintro ⟨_, ⟨q, rfl | rfl | rfl, rfl⟩, rfl⟩
        · exact ⟨![1], Or.inl rfl, by ext i; fin_cases i; simp⟩
        · exact ⟨![3], Or.inr (Or.inl rfl),
            by ext i; fin_cases i; simp; norm_num⟩
        · exact ⟨![7], Or.inr (Or.inr rfl),
            by ext i; fin_cases i; simp; norm_num⟩
  obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ :=
    theorem_scaled_copies_enumeration (d := 1) le_rfl (embedRatSet Q) hQ
  let w := Cw * (P.length + maxCoordMag P + 1)
  have hfit : Fits w (Cw * (P.length + maxCoordMag P + 1)) := fits_self w
  obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w hnd hfit
  rw [card_embedRatSet Q] at hnd_b heq_b
  exact ⟨hQ, r, Cw, Ctime, Cspace, w, E, batches, hnd, hfit, hrun, hnd_b, heq_b.symm ▸ hmem⟩

/-- Non-degenerate 2D non-hypercube witness for Intro Theorem 2 / Theorem 3.2
(`theorem_scaled_copies_enumeration`, `main.tex:99–101, 294–296`) on the right triangle
`Q = {(0, 0), (1, 0), (0, 1)}` and its scaled copy `{(1, 2), (3, 2), (1, 4)} = 2 · Q + (1, 2)`
inside `P = {(1, 2), (3, 2), (1, 4), (5, 5)}`. -/
theorem witness_theorem_scaled_copies_2d_triangle :
    let Q : Finset (Fin 2 → ℚ) := {![0, 0], ![1, 0], ![0, 1]}
    let P : List (Fin 2 → ℤ) := [![1, 2], ![3, 2], ![1, 4], ![5, 5]]
    IsFullDimensional (embedRatSet Q) ∧
    ∃ (r Cw Ctime Cspace w : ℕ) (E : StreamingEnumerator r) (batches : List (List ℕ)),
      P.Nodup ∧
      Fits w (Cw * (P.length + maxCoordMag P + 1)) ∧
      E.RunsWithin w (encodePoints P) batches
        (Ctime * (P.length * intRoot 2 P.length + 1))
        (Cspace * (P.length + 1)) ∧
      (decodeEnumeratedSets Q.card P batches).Nodup ∧
      embedIntSet {![1, 2], ![3, 2], ![1, 4]} ∈
        (decodeEnumeratedSets Q.card P batches).toFinset := by
  intro Q P
  have hQ : IsFullDimensional (embedRatSet Q) := by
    rw [isFullDimensional_iff, eq_top_iff]
    intro x _
    have h00 : embedRat ![(0 : ℚ), 0] ∈ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (embedRat_mem_embedRatSet (by simp [Q]))
    have h10 : embedRat ![(1 : ℚ), 0] ∈ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (embedRat_mem_embedRatSet (by simp [Q]))
    have h01 : embedRat ![(0 : ℚ), 1] ∈ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (embedRat_mem_embedRatSet (by simp [Q]))
    have hm00 := subset_affineSpan ℝ _ h00
    have hd1 : embedRat ![(1 : ℚ), 0] -ᵥ embedRat ![(0 : ℚ), 0] ∈
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h10) hm00
    have hd2 : embedRat ![(0 : ℚ), 1] -ᵥ embedRat ![(0 : ℚ), 0] ∈
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h01) hm00
    have hdiff : x -ᵥ embedRat ![(0 : ℚ), 0] =
        (x 0) • (embedRat ![(1 : ℚ), 0] -ᵥ embedRat ![(0 : ℚ), 0]) +
        (x 1) • (embedRat ![(0 : ℚ), 1] -ᵥ embedRat ![(0 : ℚ), 0]) := by
      ext i; fin_cases i <;> simp [vsub_eq_sub]
    have hmem_dir : x -ᵥ embedRat ![(0 : ℚ), 0] ∈
        (affineSpan ℝ (embedRatSet Q : Set (EuclideanSpace ℝ (Fin 2)))).direction := by
      rw [hdiff]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hd1) (Submodule.smul_mem _ _ hd2)
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hm00
  have hnd : P.Nodup := by
    simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h
    · have := congrFun h 0; simp at this
    · have := congrFun h 1; simp at this
    · have := congrFun h 0; simp at this
    · have := congrFun h 0; simp at this
    · have := congrFun h 0; simp at this
    · have := congrFun h 0; simp at this
  have hmem : embedIntSet {![(1 : ℤ), 2], ![3, 2], ![1, 4]} ∈
      scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) := by
    rw [mem_scaledCopiesIn_iff]
    refine ⟨?_, 2, embedInt ![(1 : ℤ), 2], by norm_num, ?_⟩
    · apply embedIntSet_subset_embedIntSet
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · ext x
      simp only [Q, mem_embedIntSet_iff, Finset.mem_image, mem_embedRatSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl | rfl | rfl, rfl⟩
        · exact ⟨embedRat ![0, 0], ⟨![0, 0], Or.inl rfl, rfl⟩,
            by ext i; fin_cases i <;> simp⟩
        · exact ⟨embedRat ![1, 0], ⟨![1, 0], Or.inr (Or.inl rfl), rfl⟩,
            by ext i; fin_cases i <;> simp; norm_num⟩
        · exact ⟨embedRat ![0, 1], ⟨![0, 1], Or.inr (Or.inr rfl), rfl⟩,
            by ext i; fin_cases i <;> simp; norm_num⟩
      · rintro ⟨_, ⟨q, rfl | rfl | rfl, rfl⟩, rfl⟩
        · exact ⟨![1, 2], Or.inl rfl, by ext i; fin_cases i <;> simp⟩
        · exact ⟨![3, 2], Or.inr (Or.inl rfl),
            by ext i; fin_cases i <;> simp; norm_num⟩
        · exact ⟨![1, 4], Or.inr (Or.inr rfl),
            by ext i; fin_cases i <;> simp; norm_num⟩
  obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ :=
    theorem_scaled_copies_enumeration (d := 2) (by decide) (embedRatSet Q) hQ
  let w := Cw * (P.length + maxCoordMag P + 1)
  have hfit : Fits w (Cw * (P.length + maxCoordMag P + 1)) := fits_self w
  obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w hnd hfit
  rw [card_embedRatSet Q] at hnd_b heq_b
  exact ⟨hQ, r, Cw, Ctime, Cspace, w, E, batches, hnd, hfit, hrun, hnd_b, heq_b.symm ▸ hmem⟩

/-- Non-degenerate witness for Intro Theorem 2 / Theorem 3.2
(`theorem_scaled_copies_enumeration`, `main.tex:99–101, 294–296`) on an irrational pattern
`Q = {0, √2, 3√2} ⊂ ℝ¹` and its scaled copy `{1, 3, 7} = (√2) · Q + 1` inside
`P = {1, 3, 7, 10}`. -/
theorem witness_theorem_scaled_copies_irrational_1d :
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x]
    let Q : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 0, pt (Real.sqrt 2), pt (3 * Real.sqrt 2)}
    let P : List (Fin 1 → ℤ) := [![1], ![3], ![7], ![10]]
    IsFullDimensional Q ∧
    ∃ (r Cw Ctime Cspace w : ℕ) (E : StreamingEnumerator r) (batches : List (List ℕ)),
      P.Nodup ∧
      Fits w (Cw * (P.length + maxCoordMag P + 1)) ∧
      E.RunsWithin w (encodePoints P) batches
        (Ctime * (P.length * intRoot 1 P.length + 1))
        (Cspace * (P.length + 1)) ∧
      (decodeEnumeratedSets Q.card P batches).Nodup ∧
      embedIntSet {![1], ![3], ![7]} ∈ (decodeEnumeratedSets Q.card P batches).toFinset := by
  intro pt Q P
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hQ : IsFullDimensional Q := by
    rw [isFullDimensional_iff, eq_top_iff]
    intro x _
    have h0 : pt 0 ∈ (Q : Set (EuclideanSpace ℝ (Fin 1))) := Finset.mem_coe.mpr (by simp [Q])
    have h1 : pt (Real.sqrt 2) ∈ (Q : Set (EuclideanSpace ℝ (Fin 1))) :=
      Finset.mem_coe.mpr (by simp [Q])
    have hm0 := subset_affineSpan ℝ _ h0
    have hd1 : pt (Real.sqrt 2) -ᵥ pt 0 ∈
        (affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin 1)))).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ h1) hm0
    have hdiff : x -ᵥ pt 0 = (x 0 / Real.sqrt 2) • (pt (Real.sqrt 2) -ᵥ pt 0) := by
      ext i; fin_cases i; simp [pt]
    have hmem_dir : x -ᵥ pt 0 ∈
        (affineSpan ℝ (Q : Set (EuclideanSpace ℝ (Fin 1)))).direction := by
      rw [hdiff]; exact Submodule.smul_mem _ _ hd1
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hm0
  have hnd : P.Nodup := by
    simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> (have := congrFun h 0; simp at this)
  have hmem : embedIntSet {![(1 : ℤ)], ![3], ![7]} ∈
      scaledCopiesIn Q (embedIntSet P.toFinset) := by
    rw [mem_scaledCopiesIn_iff]
    refine ⟨?_, Real.sqrt 2, embedInt ![(1 : ℤ)], hsqrt_pos, ?_⟩
    · apply embedIntSet_subset_embedIntSet
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rcases hp with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · ext x
      simp only [Q, mem_embedIntSet_iff, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      constructor
      · rintro ⟨p, rfl | rfl | rfl, rfl⟩
        · exact ⟨pt 0, Or.inl rfl, by ext i; fin_cases i; simp [pt]⟩
        · exact ⟨pt (Real.sqrt 2), Or.inr (Or.inl rfl), by
            ext i; fin_cases i; simp [pt]; linarith⟩
        · exact ⟨pt (3 * Real.sqrt 2), Or.inr (Or.inr rfl), by
            ext i; fin_cases i; simp [pt]; linarith⟩
      · rintro ⟨_, rfl | rfl | rfl, rfl⟩
        · exact ⟨![1], Or.inl rfl, by ext i; fin_cases i; simp [pt]⟩
        · exact ⟨![3], Or.inr (Or.inl rfl), by
            ext i; fin_cases i; simp [pt]; linarith⟩
        · exact ⟨![7], Or.inr (Or.inr rfl), by
            ext i; fin_cases i; simp [pt]; linarith⟩
  obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ := theorem_scaled_copies_enumeration (d := 1) le_rfl Q hQ
  let w := Cw * (P.length + maxCoordMag P + 1)
  have hfit : Fits w (Cw * (P.length + maxCoordMag P + 1)) := fits_self w
  obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w hnd hfit
  exact ⟨hQ, r, Cw, Ctime, Cspace, w, E, batches, hnd, hfit, hrun, hnd_b, heq_b.symm ▸ hmem⟩

end Papers.arxiv_2112_14980
