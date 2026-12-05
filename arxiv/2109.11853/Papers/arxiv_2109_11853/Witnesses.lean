module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.Optimization
public import Papers.arxiv_2109_11853.LowerBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses

This module provides unconditional, non-degenerate ground-instance witnesses demonstrating that
every headline upper-bound and lower-bound theorem in `Papers.arxiv_2109_11853` has
simultaneously satisfiable hypotheses on non-trivial intended-domain objects (a concrete 5-point
stream in `ℝ` with `k = 2`, `z = 1`, `W = 10`, `ε = 1/4`, `Δ_min = 1`, `Δ_max = 10`, and concrete
`exactSlidingWindowAlg` instances for both `ε = 1/4` and `ε = 1/2`).
-/

namespace Papers.arxiv_2109_11853

public section

/-- Unconditional non-degenerate joint witness for Theorems `th:main`, `th:diameter`, and
`th:main-plus-alg` on a 5-point stream `{0, 2, 6, 8, 10} ⊂ ℝ` with `k = 2`, `z = 1`, `W = 10`,
`ε = 1/4`, `Δ_min = 1`, `Δ_max = 10`, and query time `t = 5`. -/
theorem nonvacuity_upper_bounds :
    ∃ (stream : Finset (TimedPoint ℝ)),
      ValidStream stream 10 ∧
      HasSpreadBounds stream 1 10 ∧
      (activePoints stream 10 5).card = 5 ∧
      0 < optRadius 2 1 (activePoints stream 10 5) ∧
      (let exactSolver := exactSolverOfProper (X := ℝ) 2 1 (by decide)
       let ms := runMultiScaleSketch 2 1 (by decide) 1 10 zero_lt_one stream 10 (1 / 4) 5
       let res := findApproximateCenters exactSolver (1 / 4) 5 ms
       let D := findApproximateDiameter 5 1 ms
       let out := findApproximateCentersFast exactSolver (1 / 4) 5 ms
       IsValidKCenterSolution 2 1 (activePoints stream 10 5) res.1 res.2 ∧
       res.2 ≤ (1 + 1 / 4) * optRadius 2 1 (activePoints stream 10 5) ∧
       (1 - 2 * (1 / 4)) * diamWithOutliers 1 (activePoints stream 10 5) ≤ D ∧
       D ≤ diamWithOutliers 1 (activePoints stream 10 5) ∧
       IsValidKCenterSolution 2 1 (activePoints stream 10 5) out.1 out.2.1 ∧
       out.2.1 ≤ (1 + 1 / 4) * 1 * optRadius 2 1 (activePoints stream 10 5)) := by
  classical
  let p₁ : TimedPoint ℝ := ⟨0, 1⟩
  let p₂ : TimedPoint ℝ := ⟨2, 2⟩
  let p₃ : TimedPoint ℝ := ⟨6, 3⟩
  let p₄ : TimedPoint ℝ := ⟨8, 4⟩
  let p₅ : TimedPoint ℝ := ⟨10, 5⟩
  let stream : Finset (TimedPoint ℝ) := {p₁, p₂, p₃, p₄, p₅}
  have hval : ValidStream stream 10 := by
    refine ⟨by norm_num, ?_, ?_⟩
    · intro p hp q hq harr
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (dsimp only [p₁, p₂, p₃, p₄, p₅] at harr; norm_num at harr)
    · intro p hp q hq heq
      have hexp := expTime_sub_arrTime 10 q
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [p₁, p₂, p₃, p₄, p₅] at heq hexp; linarith)
  have hsp : HasSpreadBounds stream 1 10 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p hp q hq hne
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (dsimp only [p₁, p₂, p₃, p₄, p₅]; rw [Real.dist_eq]; norm_num)
    · intro p hp q hq
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [p₁, p₂, p₃, p₄, p₅]; rw [Real.dist_eq]; norm_num)
  have hact : activePoints stream 10 5 = stream := by
    ext p
    simp only [mem_activePoints, stream, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num [p₁], by linarith [expTime_sub_arrTime 10 p₁]⟩
      · exact ⟨Or.inr (Or.inl rfl), by norm_num [p₂], by linarith [expTime_sub_arrTime 10 p₂]⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num [p₃],
          by linarith [expTime_sub_arrTime 10 p₃]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num [p₄],
          by linarith [expTime_sub_arrTime 10 p₄]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by norm_num [p₅],
          by linarith [expTime_sub_arrTime 10 p₅]⟩
  have hcard : (activePoints stream 10 5).card = 5 := by
    rw [hact]
    have hne_arr : ∀ a b : TimedPoint ℝ, a.arrTime ≠ b.arrTime → a ≠ b :=
      fun _ _ h heq ↦ h (congrArg TimedPoint.arrTime heq)
    have h12 : p₁ ≠ p₂ := hne_arr _ _ (by norm_num [p₁, p₂])
    have h13 : p₁ ≠ p₃ := hne_arr _ _ (by norm_num [p₁, p₃])
    have h14 : p₁ ≠ p₄ := hne_arr _ _ (by norm_num [p₁, p₄])
    have h15 : p₁ ≠ p₅ := hne_arr _ _ (by norm_num [p₁, p₅])
    have h23 : p₂ ≠ p₃ := hne_arr _ _ (by norm_num [p₂, p₃])
    have h24 : p₂ ≠ p₄ := hne_arr _ _ (by norm_num [p₂, p₄])
    have h25 : p₂ ≠ p₅ := hne_arr _ _ (by norm_num [p₂, p₅])
    have h34 : p₃ ≠ p₄ := hne_arr _ _ (by norm_num [p₃, p₄])
    have h35 : p₃ ≠ p₅ := hne_arr _ _ (by norm_num [p₃, p₅])
    have h45 : p₄ ≠ p₅ := hne_arr _ _ (by norm_num [p₄, p₅])
    simp [stream, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hopt_pos : 0 < optRadius 2 1 (activePoints stream 10 5) := by
    have hge : (1 : ℝ) / 2 ≤ optRadius 2 1 (activePoints stream 10 5) := by
      apply le_optRadius (Or.inl (by decide))
      intro C r hsol
      obtain ⟨O, _, hOcard, hcov⟩ := coversWithOutliers_iff.1 hsol.covers
      have hcard_diff : 4 ≤ (stream \ O).card := by
        have h1 : stream.card ≤ (stream \ O).card + O.card := Finset.card_le_card_sdiff_add_card
        have h2 : stream.card = 5 := by rwa [hact] at hcard
        omega
      have hC_lt : C.card < (stream \ O).card := by have := hsol.card_le; omega
      have hmap : ∀ p ∈ stream \ O, ∃ c ∈ C, dist p.point c ≤ r := fun p hp ↦
        hcov p (by rw [hact]; exact (Finset.mem_sdiff.1 hp).1) (Finset.mem_sdiff.1 hp).2
      choose ctr hctrC hdist using hmap
      have hex : ∃ (p : TimedPoint ℝ) (hp : p ∈ stream \ O) (q : TimedPoint ℝ)
          (hq : q ∈ stream \ O), p ≠ q ∧ ctr p hp = ctr q hq := by
        by_contra hnone
        push Not at hnone
        have hinj : Set.InjOn (fun p : TimedPoint ℝ ↦
            if hp : p ∈ stream \ O then ctr p hp else 0) ↑(stream \ O) := by
          intro p hp q hq heq
          by_contra hne
          have hp' : p ∈ stream \ O := hp
          have hq' : q ∈ stream \ O := hq
          simp only [hp', hq', ↓reduceDIte] at heq
          exact hnone p hp' q hq' hne heq
        have hsub : ((stream \ O).image fun p ↦
            if hp : p ∈ stream \ O then ctr p hp else 0) ⊆ C := by
          intro c hc
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
          simp only [hp, ↓reduceDIte]
          exact hctrC p hp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj] at hle
        omega
      obtain ⟨p, hp, q, hq, hpq, hceq⟩ := hex
      have hne_pt : p.point ≠ q.point := by
        have hpS := (Finset.mem_sdiff.1 hp).1
        have hqS := (Finset.mem_sdiff.1 hq).1
        simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hpS hqS
        rcases hpS with rfl | rfl | rfl | rfl | rfl <;>
          rcases hqS with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hpq | (dsimp only [p₁, p₂, p₃, p₄, p₅]; norm_num)
      have h1 := hsp.dist_ge_dmin p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).1 hne_pt
      have htri := dist_triangle p.point (ctr p hp) q.point
      have hdq : dist (ctr p hp) q.point ≤ r := by
        rw [hceq, dist_comm]; exact hdist q hq
      linarith [hdist p hp]
    linarith
  have hmain := theorem_main (X := ℝ) (d := 1) (dmin := 1) (dmax := 10) (ε := 1 / 4) (k := 2)
    (z := 1) (t := 5) doublingSpace_real hval hsp (by decide) (by norm_num) (by norm_num)
    (exactSolverOfProper (X := ℝ) 2 1 (by decide))
  have hdiam := theorem_diameter (X := ℝ) (d := 1) (dmin := 1) (dmax := 10) (ε := 1 / 4) (k := 2)
    (z := 1) (t := 5) doublingSpace_real hval hsp (by decide) (by norm_num) (by norm_num)
  have hfast := theorem_main_plus_alg (X := ℝ) (d := 1) (dmin := 1) (dmax := 10) (ε := 1 / 4)
    (k := 2) (z := 1) (t := 5) doublingSpace_real hval hsp (by decide) (by norm_num) (by norm_num)
    (exactSolverOfProper (X := ℝ) 2 1 (by decide)) id monotone_id
  refine ⟨stream, hval, hsp, hcard, hopt_pos, ?_⟩
  exact ⟨hmain.2.1, hmain.2.2, hdiam.1, hdiam.2, hfast.2.2.2.1, hfast.2.2.2.2.1⟩

/-- Unconditional non-degenerate joint witness for Theorems `th:lower-bound-constant` and
`th:lower-bound-eps` (covering both `0 < ε ≤ 1/4` and `1/4 < ε < 1`) instantiated on concrete
`exactSlidingWindowAlg` instances with `k = 2`, `z = 1`, `W = 10`. -/
theorem nonvacuity_lower_bounds :
    (∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream 10 ∧
      HasSpreadBounds stream 1 (constLowerBoundSpread 2 1 2) ∧
      6 ≤ ((exactSlidingWindowAlg 2 1 (by decide) 10 1 (constLowerBoundSpread 2 1 2) 2
        (by norm_num)).state stream t).card) ∧
    (∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream 10 ∧
      HasSpreadBounds stream 1 576 ∧
      epsLowerBoundConst (1 / 4) * (2 * 1 * Real.logb 2 576 / (1 / 4)) ≤
        (((exactSlidingWindowAlg 2 1 (by decide) 10 1 576 (1 + 1 / 4)
          (by norm_num)).state stream t).card : ℝ)) ∧
    (∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream 10 ∧
      HasSpreadBounds stream 1 144 ∧
      epsLowerBoundConst (1 / 2) * (2 * 1 * Real.logb 2 144 / (1 / 2)) ≤
        (((exactSlidingWindowAlg 2 1 (by decide) 10 1 144 (1 + 1 / 2)
          (by norm_num)).state stream t).card : ℝ)) := by
  have h1 := theorem_lower_bound_constant (k := 2) (z := 1) (W := 10) (c := 2)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (exactSlidingWindowAlg 2 1 (by decide) 10 1 (constLowerBoundSpread 2 1 2) 2 (by norm_num))
  have h2 := theorem_lower_bound_eps (k := 2) (z := 1) (W := 10) (ε := 1 / 4) (σ := 576)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (exactSlidingWindowAlg 2 1 (by decide) 10 1 576 (1 + 1 / 4) (by norm_num))
  have h3 := theorem_lower_bound_eps (k := 2) (z := 1) (W := 10) (ε := 1 / 2) (σ := 144)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (exactSlidingWindowAlg 2 1 (by decide) 10 1 144 (1 + 1 / 2) (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3

end

end Papers.arxiv_2109_11853
