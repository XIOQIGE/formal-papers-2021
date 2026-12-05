module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.Defs
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.PlanarOuterTriangle

/-!
# Exponentially Small Angular Resolution for Maximal Planar Graphs (Theorem 3)

This module proves Theorem 3 (`thm:max-planar-vv-angle`) from Section 3 of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`), together with the
reusable triangle-enclosure angular bound `angle_le_exp_of_triangle_enclosing_points` also used
in Theorem 4 (series-parallel graphs).

## Main results

- `angle_le_exp_of_triangle_enclosing_points`: if a non-collinear hyperbolic triangle `A B C`
  encloses a finite `c`-separated point set `S`, then one of its three interior angles is at most
  `C * exp (-γ * |S|)` for constants `C > 0, γ > 0` depending only on `c`.
- `theorem_max_planar_vv_angle`: Theorem 3 (`thm:max-planar-vv-angle`): for every `c > 0`, there
  exist `C > 0` and `γ > 0` such that every straight-line planar hyperbolic drawing of any
  `n`-vertex maximal planar graph (`n ≥ 3`) with vertex-vertex resolution `≥ c` has angular
  resolution at most `C * exp (-γ * n)`.
-/

open scoped UpperHalfPlane Real
open UpperHalfPlane

namespace Papers.arxiv_2108_07441

public section

/-- **Reusable triangle-enclosure angular bound**: for every `c > 0`, there exist constants
`C > 0` and `γ > 0` (explicitly `C = 9 * exp 1` and `γ = 1 / (K_c + 1)`) such that whenever a
non-collinear hyperbolic triangle `triangle A B C` encloses a finite nonempty set `S : Finset ℍ`
whose points are pairwise at hyperbolic distance `≥ c`, at least one of the three interior angles
of `triangle A B C` is at most `C * exp (-γ * S.card)`. -/
theorem angle_le_exp_of_triangle_enclosing_points {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ γ > 0, ∀ {A B C' : ℍ}, NonCollinearH A B C' →
      ∀ (S : Finset ℍ), S.Nonempty →
      (∀ x ∈ S, x ∈ triangle A B C') →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ dist x y) →
      min (interiorAngle A B C') (min (interiorAngle B C' A) (interiorAngle C' A B)) ≤
        C * Real.exp (-γ * (S.card : ℝ)) := by
  let Kc : ℝ := 6 * Real.sinh ((2.2 + c / 3) / 2) ^ 2 / Real.sinh (c / 6) ^ 2
  have hsinh_pos : 0 < Real.sinh (c / 6) := Real.sinh_pos_iff.mpr (by positivity)
  have hKc_nonneg : 0 ≤ Kc := by dsimp [Kc]; positivity
  let Bc : ℝ := Kc + 1
  have hBc_pos : 0 < Bc := by dsimp [Bc]; linarith
  refine ⟨9 * Real.exp 1, by positivity, 1 / Bc, by positivity,
    fun {A B C'} hnc S hSne hmem hsep ↦ ?_⟩
  classical
  obtain ⟨I, r, hinc, _⟩ := lemma_inradius hnc
  -- Every unit-width shell `k ≤ dist x I ≤ k + 1` (`k : ℕ`) contains at most `Kc` points of `S`.
  have hshell_card : ∀ k : ℕ,
      ((S.filter (fun x ↦ (k : ℝ) ≤ dist x I ∧ dist x I ≤ (k : ℝ) + 1)).card : ℝ) ≤ Kc := by
    intro k
    have hcard := card_triangle_shell_le hnc hinc le_rfl hc (Nat.cast_nonneg k)
      (S := S.filter (fun x ↦ (k : ℝ) ≤ dist x I ∧ dist x I ≤ (k : ℝ) + 1))
      (fun x hx ↦ ⟨x, hmem x (Finset.mem_filter.mp hx).1, by simp⟩)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hxy ↦ hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    rw [mul_zero, add_zero] at hcard
    dsimp [Kc]
    exact (le_div_iff₀ (sq_pos_of_pos hsinh_pos)).mpr hcard
  -- Deduce that some point `x ∈ S` satisfies `(S.card : ℝ) / Bc - 1 ≤ dist x I`.
  have hex_far : ∃ x ∈ S, (S.card : ℝ) / Bc - 1 ≤ dist x I := by
    set m : ℕ := Nat.floor ((S.card : ℝ) / Bc)
    by_cases hm0 : m = 0
    · obtain ⟨x, hx⟩ := hSne
      have hlt : (S.card : ℝ) / Bc < 1 := by
        by_contra hge; push Not at hge
        have : 1 ≤ m := Nat.le_floor (by simpa using hge)
        omega
      exact ⟨x, hx, by linarith [dist_nonneg (x := x) (y := I)]⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hfloor_lt : (S.card : ℝ) / Bc - 1 < (m : ℝ) := by
        linarith [Nat.lt_floor_add_one ((S.card : ℝ) / Bc)]
      have hfloor_le : (m : ℝ) ≤ (S.card : ℝ) / Bc :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hBc_pos.le)
      -- If every `x ∈ S` had `dist x I < m`, then `S` would be covered by shells `0, …, m - 1`,
      -- giving `S.card ≤ m * Kc < m * Bc ≤ S.card`, contradiction!
      by_contra hnone; push Not at hnone
      have hlt_m : ∀ x ∈ S, dist x I < (m : ℝ) := fun x hx ↦ (hnone x hx).trans hfloor_lt
      have hsub : S ⊆ (Finset.range m).biUnion
          (fun k ↦ S.filter (fun x ↦ (k : ℝ) ≤ dist x I ∧ dist x I ≤ (k : ℝ) + 1)) := by
        intro x hx
        rw [Finset.mem_biUnion]
        set k : ℕ := Nat.floor (dist x I)
        have hk_lt : k < m := by
          have : (k : ℝ) < (m : ℝ) :=
            (Nat.floor_le dist_nonneg).trans_lt (hlt_m x hx)
          exact_mod_cast this
        refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
        · exact Nat.floor_le dist_nonneg
        · exact (Nat.lt_floor_add_one (dist x I)).le
      have hcard_le : (S.card : ℝ) ≤ (m : ℝ) * Kc := by
        have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hreal : (S.card : ℝ) ≤ ∑ k ∈ Finset.range m,
            ((S.filter (fun x ↦ (k : ℝ) ≤ dist x I ∧ dist x I ≤ (k : ℝ) + 1)).card : ℝ) := by
          exact_mod_cast hnat
        have hsum_le : ∑ k ∈ Finset.range m,
            ((S.filter (fun x ↦ (k : ℝ) ≤ dist x I ∧ dist x I ≤ (k : ℝ) + 1)).card : ℝ) ≤
            ∑ _k ∈ Finset.range m, Kc :=
          Finset.sum_le_sum (fun k _ ↦ hshell_card k)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        exact hreal.trans hsum_le
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_bc : (m : ℝ) * Bc ≤ (S.card : ℝ) := (le_div_iff₀ hBc_pos).mp hfloor_le
      have hstrict : (m : ℝ) * Kc < (m : ℝ) * Bc :=
        mul_lt_mul_of_pos_left (by dsimp [Bc]; linarith) hm_real_pos
      linarith
  obtain ⟨x, hxS, hx_far⟩ := hex_far
  -- Since `x ∈ triangle A B C'`, one of `A, B, C'` is at distance `≥ dist x I` from `I`.
  set R : ℝ := max (dist A I) (max (dist B I) (dist C' I))
  have htri_sub : triangle A B C' ⊆ Metric.closedBall I R :=
    triangle_subset_closedBall hnc
      (Metric.mem_closedBall.mpr (le_max_left _ _))
      (Metric.mem_closedBall.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
      (Metric.mem_closedBall.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hR_ge : (S.card : ℝ) / Bc - 1 ≤ R :=
    hx_far.trans (Metric.mem_closedBall.mp (htri_sub (hmem x hxS)))
  have hexp_bound : 9 * Real.exp (-R) ≤ (9 * Real.exp 1) * Real.exp (-(1 / Bc) * (S.card : ℝ)) := by
    have h1 : -R ≤ 1 + -(1 / Bc) * (S.card : ℝ) := by
      have : (1 / Bc) * (S.card : ℝ) = (S.card : ℝ) / Bc := by ring
      linarith
    calc 9 * Real.exp (-R) ≤ 9 * Real.exp (1 + -(1 / Bc) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
      _ = (9 * Real.exp 1) * Real.exp (-(1 / Bc) * (S.card : ℝ)) := by
          rw [Real.exp_add]; ring
  -- Apply `lemma_far_angle` to whichever outer vertex achieves `R`.
  rcases max_choice (dist A I) (max (dist B I) (dist C' I)) with hA | hBC
  · have hfa := lemma_far_angle hnc hinc
    dsimp only [R] at hexp_bound; rw [hA] at hexp_bound
    exact (min_le_left _ _).trans (hfa.trans hexp_bound)
  · rcases max_choice (dist B I) (dist C' I) with hB | hC
    · have hincB : IsIncircle B C' A I r :=
        ⟨hinc.radius_pos, by rw [triangle_rotate]; exact hinc.subset_triangle,
          hinc.dist_bc, hinc.dist_ca, hinc.dist_ab⟩
      have hfa := lemma_far_angle hnc.rotate hincB
      dsimp only [R] at hexp_bound; rw [hBC, hB] at hexp_bound
      exact (le_trans (min_le_right _ _) (min_le_left _ _)).trans (hfa.trans hexp_bound)
    · have hincC : IsIncircle C' A B I r :=
        ⟨hinc.radius_pos, by rw [triangle_rotate, triangle_rotate]; exact hinc.subset_triangle,
          hinc.dist_ca, hinc.dist_ab, hinc.dist_bc⟩
      have hfa := lemma_far_angle hnc.rotate.rotate hincC
      dsimp only [R] at hexp_bound; rw [hBC, hC] at hexp_bound
      exact (le_trans (min_le_right _ _) (min_le_right _ _)).trans (hfa.trans hexp_bound)

/-- **Theorem 3 (`thm:max-planar-vv-angle`, `main.tex:197-204`)**:
For every constant `c > 0`, there exist constants `C > 0` and `γ > 0` (depending only on `c`) such
that every straight-line planar hyperbolic drawing of any `n`-vertex maximal planar graph (`n ≥ 3`)
with vertex-vertex resolution at least `c` has angular resolution at most `C * exp (-γ * n)`. -/
theorem theorem_max_planar_vv_angle {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ γ > 0, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (p : V → ℍ),
      3 ≤ Fintype.card V → G.IsMaximalPlanarGraph → IsHyperbolicPlanarDrawing G p →
      c ≤ vertexVertexResolution p →
      angularResolution G p ≤ C * Real.exp (-γ * (Fintype.card V : ℝ)) := by
  obtain ⟨C, hC, γ, hγ, hbound⟩ := angle_le_exp_of_triangle_enclosing_points hc
  refine ⟨C, hC, γ, hγ, fun {V} _ G p hn3 hmax hD hvv ↦ ?_⟩
  classical
  obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hnc₀, hencl₀⟩ :=
    exists_outer_triangle_of_maximal_planar hmax hD
  let S : Finset ℍ := Finset.univ.image p
  have hS_card : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hD.injective, Finset.card_univ]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_mem : ∀ x ∈ S, x ∈ triangle (p a₀) (p b₀) (p c₀) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    exact hencl₀ v
  have hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    exact hvv.trans (vertexVertexResolution_le (f := p) (u := u) (v := v) (fun h ↦ hxy (by rw [h])))
  have hang := hbound hnc₀ S hSne hS_mem hS_sep
  rw [hS_card] at hang
  have hle_min : angularResolution G p ≤
      min (interiorAngle (p a₀) (p b₀) (p c₀))
        (min (interiorAngle (p b₀) (p c₀) (p a₀)) (interiorAngle (p c₀) (p a₀) (p b₀))) := by
    apply le_min
    · exact angularResolution_le hab₀ hca₀.symm hbc₀.ne
    · apply le_min
      · exact angularResolution_le hbc₀ hab₀.symm hca₀.ne
      · exact angularResolution_le hca₀ hbc₀.symm hab₀.ne
  exact hle_min.trans hang

end

end Papers.arxiv_2108_07441
