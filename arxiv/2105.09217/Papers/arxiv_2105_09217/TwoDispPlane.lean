module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2105_09217.Framework

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: `2√3`-Factor Approximation for `2`-Dispersion in `ℝ²`

This module formalizes Section 4.1 (`main.tex:228–317`, `arXiv:2105.09217`):

- Unlabelled Lemma (`main.tex:231`): the closed triangle `convexHull ℝ {s₀*, sᵣ*, sₜ*}` formed by
  a `2`-dispersion solution point and its two supporting points contains no other point of `S*`.
- Lemma 4.2 (`\label{lemma2}`, `main.tex:242`): for `ρ = cost₂(S*) / (2√3)`, every open disk of
  radius `ρ` contains at most `2` points of `S*`.
- Lemma 4.3 (`\label{lemma3}`, `main.tex:252`): no point of `ℝ²` is properly contained in the
  intersection of three optimal disks `Dₐ ∩ D_b ∩ D_c`.
- Corollary 4.4 (`\label{cor1}`, `main.tex:260`): sharp repaired version (`|D'| ≤ 3`, and if
  `|D'| = 3` then `p` lies on the boundary of every disk in `D'`) together with a concrete
  counterexample `cor1_literal_counterexample` to the literal statement omitting `|D'| = 3`.
- Corollary 4.5 (`\label{cor2}`, `main.tex:266`): at most `2` disks in `D*` properly contain `p`.
- Lemma 4.6 (`\label{lemma010}`, `main.tex:273`): for `|S| < k`, some disk `Dⱼ ∈ D*` properly
  contains at most `1` point of `S` (plus the strengthened version with `pⱼ ∈ S* \ S`).
- Theorem 4.1 (`\label{thm1}`, `main.tex:283`): Algorithm 2 (`γ = 2`, `λ = 2√3`) produces a
  `2√3`-factor approximation for the `2`-dispersion problem in `ℝ²` in polynomial time.
-/

public section

namespace Papers.arxiv_2105_09217

section PlaneTwoDispersion

private theorem mem_convexHull_triple {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x₀ x₁ x₂ y : E} (hy : y ∈ convexHull ℝ ({x₀, x₁, x₂} : Set E)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      y = a • x₀ + b • x₁ + c • x₂ := by
  let T : Set E := {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    z = a • x₀ + b • x₁ + c • x₂}
  have hconv : Convex ℝ T := by
    intro u hu v hv s t hs ht hst
    rcases hu with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩
    rcases hv with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩
    refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, s * c₁ + t * c₂,
      by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hsub : ({x₀, x₁, x₂} : Set E) ⊆ T := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  exact convexHull_min hsub hconv hy

/-- **Unlabelled Lemma** (`main.tex:231`): the closed triangle formed by a `2`-dispersion solution
point `s₀` and its supporting points `sᵣ, sₜ` contains no other point of `S`. -/
theorem lemma_triangle_disjoint_of_isTwoSolutionPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset E} {s₀ sᵣ sₜ : E} (hsol : IsTwoSolutionPoint S s₀ sᵣ sₜ)
    {sₘ : E} (hmS : sₘ ∈ S) (hmtri : sₘ ∈ convexHull ℝ ({s₀, sᵣ, sₜ} : Set E)) :
    sₘ = s₀ ∨ sₘ = sᵣ ∨ sₘ = sₜ := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hm0, hmr, hmt⟩
  obtain ⟨a, b, c, ha, hb, hc, habc, hcomb⟩ := mem_convexHull_triple hmtri
  set u := sᵣ - s₀
  set v := sₜ - s₀
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hsol.sᵣ_ne_s₀
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hsol.sₜ_ne_s₀
  have huv_ne : u ≠ v := fun h ↦ hsol.sᵣ_ne_sₜ (sub_left_inj.mp h)
  have hdiff : sₘ - s₀ = b • u + c • v := by
    calc
      sₘ - s₀ = (a • s₀ + b • sᵣ + c • sₜ) - (a + b + c) • s₀ := by rw [hcomb, habc, one_smul]
      _ = b • (sᵣ - s₀) + c • (sₜ - s₀) := by
        simp only [add_smul, smul_sub]
        abel
  set M := max ‖u‖ ‖v‖
  have hMpos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hu_ne) (le_max_left _ _)
  have hltM : ‖sₘ - s₀‖ < M := by
    rw [hdiff]
    by_cases hbc_lt : b + c < 1
    · calc
        ‖b • u + c • v‖ ≤ ‖b • u‖ + ‖c • v‖ := norm_add_le _ _
        _ = b * ‖u‖ + c * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
        _ ≤ b * M + c * M := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = (b + c) * M := by ring
        _ < 1 * M := mul_lt_mul_of_pos_right hbc_lt hMpos
        _ = M := one_mul M
    · have hbc_eq : b + c = 1 := by linarith
      have ha0 : a = 0 := by linarith
      have hb_pos : 0 < b := by
        by_contra hb0
        have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
        have hc' : c = 1 := by linarith
        apply hmt
        rw [hcomb, ha0, hb', hc']
        simp
      have hc_pos : 0 < c := by
        by_contra hc0
        have hc' : c = 0 := le_antisymm (not_lt.mp hc0) hc
        have hb' : b = 1 := by linarith
        apply hmr
        rw [hcomb, ha0, hb', hc']
        simp
      by_cases hu_lt : ‖u‖ < M
      · calc
          ‖b • u + c • v‖ ≤ ‖b • u‖ + ‖c • v‖ := norm_add_le _ _
          _ = b * ‖u‖ + c * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
          _ < b * M + c * M := by
            have h1 : b * ‖u‖ < b * M := mul_lt_mul_of_pos_left hu_lt hb_pos
            have h2 : c * ‖v‖ ≤ c * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hc
            linarith
          _ = M := by nlinarith
      · by_cases hv_lt : ‖v‖ < M
        · calc
            ‖b • u + c • v‖ ≤ ‖b • u‖ + ‖c • v‖ := norm_add_le _ _
            _ = b * ‖u‖ + c * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
            _ < b * M + c * M := by
              have h1 : b * ‖u‖ ≤ b * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
              have h2 : c * ‖v‖ < c * M := mul_lt_mul_of_pos_left hv_lt hc_pos
              linarith
            _ = M := by nlinarith
        · have hu_eq : ‖u‖ = M := le_antisymm (le_max_left _ _) (not_lt.mp hu_lt)
          have hv_eq : ‖v‖ = M := le_antisymm (le_max_right _ _) (not_lt.mp hv_lt)
          have huv_pos : 0 < ‖u - v‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne))
          have hsub_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 :=
            norm_sub_sq_real u v
          have hinner_lt : inner ℝ u v < M ^ 2 := by rw [hu_eq, hv_eq] at hsub_sq; linarith
          have hadd_sq : ‖b • u + c • v‖ ^ 2 =
              b ^ 2 * ‖u‖ ^ 2 + 2 * b * c * inner ℝ u v + c ^ 2 * ‖v‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hb,
              Real.norm_of_nonneg hc, inner_smul_left, inner_smul_right]
            simp only [RCLike.conj_to_real]
            ring
          have hsq_lt : ‖b • u + c • v‖ ^ 2 < M ^ 2 := by
            rw [hadd_sq, hu_eq, hv_eq]
            have hbc_pos : 0 < 2 * b * c := by positivity
            have hmul : 2 * b * c * inner ℝ u v < 2 * b * c * M ^ 2 :=
              mul_lt_mul_of_pos_left hinner_lt hbc_pos
            have hsum_sq : b ^ 2 * M ^ 2 + 2 * b * c * M ^ 2 + c ^ 2 * M ^ 2 =
                (b + c) ^ 2 * M ^ 2 := by ring
            rw [hbc_eq] at hsum_sq
            linarith
          nlinarith [norm_nonneg (b • u + c • v)]
  have hdist_lt : dist s₀ sₘ < max (dist s₀ sᵣ) (dist s₀ sₜ) := by
    simpa [M, u, v, dist_eq_norm, norm_sub_rev] using hltM
  rcases lt_max_iff.mp hdist_lt with hlt_r | hlt_t
  · have hle := dispersionCost_two_le_add hsol.mem_s₀ hmS hsol.mem_sₜ hm0 hsol.sₜ_ne_s₀ hmt
    linarith [hsol.cost_eq]
  · have hle := dispersionCost_two_le_add hsol.mem_s₀ hsol.mem_sᵣ hmS hsol.sᵣ_ne_s₀ hm0 hmr.symm
    linarith [hsol.cost_eq]

/-- **Lemma 4.2** (`\label{lemma2}`, `main.tex:242`, generalized to any finite set `S* ⊂ ℝ²`): for
`ρ = cost₂(S*) / (2√3)` and any point `p ∈ ℝ²`, the open disk `{q | dist p q < ρ}` contains at
most `2` points of `S*`. -/
theorem lemma_openDisk_inter_opt_card_le_two
    (Sstar : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    (openDiskPoints p (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) Sstar).card ≤ 2 := by
  have hden : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hle : 2 * Real.sqrt 3 * (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) ≤
      dispersionCost 2 Sstar := by
    rw [mul_div_cancel₀ _ hden]
  exact openDiskPoints_card_le_two_of_twoDisp hle

/-- **Lemma 4.3** (`\label{lemma3}`, `main.tex:252`, generalized to any finite set `S* ⊂ ℝ²`): for
any three pairwise distinct points `pₐ, p_b, p_c ∈ S*`, there is no point `s ∈ ℝ²` properly
contained in `Dₐ ∩ D_b ∩ D_c`. -/
theorem lemma_no_point_in_three_openDisks
    {Sstar : Finset (EuclideanSpace ℝ (Fin 2))}
    {pₐ p_b p_c : EuclideanSpace ℝ (Fin 2)}
    (ha : pₐ ∈ Sstar) (hb : p_b ∈ Sstar) (hc : p_c ∈ Sstar)
    (hab : pₐ ≠ p_b) (hac : pₐ ≠ p_c) (hbc : p_b ≠ p_c) :
    ¬ ∃ s : EuclideanSpace ℝ (Fin 2),
      dist pₐ s < dispersionCost 2 Sstar / (2 * Real.sqrt 3) ∧
      dist p_b s < dispersionCost 2 Sstar / (2 * Real.sqrt 3) ∧
      dist p_c s < dispersionCost 2 Sstar / (2 * Real.sqrt 3) := by
  rintro ⟨s, hsa, hsb, hsc⟩
  have hle2 := lemma_openDisk_inter_opt_card_le_two Sstar s
  have hgt2 : 2 < (openDiskPoints s (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) Sstar).card :=
    Finset.two_lt_card_iff.mpr ⟨pₐ, p_b, p_c,
      mem_openDiskPoints.mpr ⟨ha, by rwa [dist_comm]⟩,
      mem_openDiskPoints.mpr ⟨hb, by rwa [dist_comm]⟩,
      mem_openDiskPoints.mpr ⟨hc, by rwa [dist_comm]⟩,
      hab, hac, hbc⟩
  omega

/-- **Corollary 4.4 (sharp repair)** (`\label{cor1}`, `main.tex:260`, generalized to any finite
set `S* ⊂ ℝ²`): for `ρ = cost₂(S*) / (2√3)` and any point `p ∈ ℝ²`, at most `3` closed disks
centered at points of `S*` contain `p`, and if `3` such disks contain `p` then `p` lies on the
boundary of all three. -/
theorem cor1_repaired
    (Sstar : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    let ρ := dispersionCost 2 Sstar / (2 * Real.sqrt 3)
    (closedDiskPoints p ρ Sstar).card ≤ 3 ∧
      ((closedDiskPoints p ρ Sstar).card = 3 →
        ∀ q ∈ closedDiskPoints p ρ Sstar, dist q p = ρ) := by
  have hden : 0 < (2 * Real.sqrt 3 : ℝ) := by positivity
  have hρ : 0 ≤ dispersionCost 2 Sstar / (2 * Real.sqrt 3) :=
    div_nonneg (dispersionCost_nonneg 2 Sstar) hden.le
  have hle : 2 * Real.sqrt 3 * (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) ≤
      dispersionCost 2 Sstar := by
    rw [mul_div_cancel₀ _ hden.ne']
  have ⟨hcard, hbd⟩ := closedDiskPoints_card_le_three_and_boundary (S := Sstar) (p := p) hρ hle
  exact ⟨hcard, fun h3 q hq ↦ by rw [dist_comm]; exact hbd h3 q hq⟩

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt2, Fin.sum_univ_two, Real.dist_eq]

private theorem pt2_ne_of_fst {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) : pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h0 : (pt2 x₁ y₁) 0 = (pt2 x₂ y₂) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  exact h (by simpa [pt2] using h0)

private theorem pt2_ne_of_snd {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) : pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h1 : (pt2 x₁ y₁) 1 = (pt2 x₂ y₂) 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  exact h (by simpa [pt2] using h1)

/-- **Counterexample to the literal statement of Corollary 4.4** (`\label{cor1}`, `main.tex:260`):
there exists a non-degenerate `4`-point set `P ⊂ ℝ²`, `k = 3`, optimal solution `S*`, and a point
`p ∈ P \ S*` contained in a closed disk `D_q` (`q ∈ S*`) of radius `ρ = cost₂(S*) / (2√3)` such
that `p` does not lie on the boundary of `D_q` (`dist q p < ρ`). -/
theorem cor1_literal_counterexample :
    ∃ (P Sstar : Finset (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)),
      P.card = 4 ∧ IsOptimalDispersion 2 P 3 Sstar ∧
      p ∈ P ∧ p ∉ Sstar ∧
      q ∈ closedDiskPoints p (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) Sstar ∧
      dist q p ≠ dispersionCost 2 Sstar / (2 * Real.sqrt 3) := by
  classical
  let p₀ := pt2 0 0
  let p₁ := pt2 4 0
  let p₂ := pt2 0 4
  let p₃ := pt2 1 0
  have h01 : p₀ ≠ p₁ := pt2_ne_of_fst (by norm_num)
  have h02 : p₀ ≠ p₂ := pt2_ne_of_snd (by norm_num)
  have h03 : p₀ ≠ p₃ := pt2_ne_of_fst (by norm_num)
  have h12 : p₁ ≠ p₂ := pt2_ne_of_fst (by norm_num)
  have h13 : p₁ ≠ p₃ := pt2_ne_of_fst (by norm_num)
  have h23 : p₂ ≠ p₃ := pt2_ne_of_fst (by norm_num)
  have hd01 : dist p₀ p₁ = 4 := by
    rw [dist_pt2]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd02 : dist p₀ p₂ = 4 := by
    rw [dist_pt2]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd12 : dist p₁ p₂ = Real.sqrt 32 := by rw [dist_pt2]; norm_num
  have hd03 : dist p₀ p₃ = 1 := by rw [dist_pt2]; norm_num
  have hd13 : dist p₁ p₃ = 3 := by
    rw [dist_pt2]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd23 : dist p₂ p₃ = Real.sqrt 17 := by rw [dist_pt2]; norm_num
  have h4le32 : (4 : ℝ) ≤ Real.sqrt 32 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h17lt5 : Real.sqrt 17 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂, p₃}
  let Sstar : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  have hPcard : P.card = 4 := by
    simp [P, h01, h02, h03, h12, h13, h23]
  have hScard : Sstar.card = 3 := by
    simp [Sstar, h01, h02, h12]
  have hcostS : dispersionCost 2 Sstar = 8 := by
    dsimp [Sstar]
    rw [dispersionCost_two_triple h01 h02 h12, dist_comm p₁ p₀, dist_comm p₂ p₀, dist_comm p₂ p₁,
      hd01, hd02, hd12]
    have hm1 : min (4 + Real.sqrt 32) (4 + Real.sqrt 32) = 4 + Real.sqrt 32 := min_self _
    rw [hm1, min_eq_left (by linarith)]
    norm_num
  have hopt : IsOptimalDispersion 2 P 3 Sstar := by
    refine ⟨by intro x hx; simp [P, Sstar] at hx ⊢; tauto, hScard, fun T hTP hTcard ↦ ?_⟩
    rw [hcostS]
    by_cases h3T : p₃ ∈ T
    · by_cases h0T : p₀ ∈ T
      · by_cases h1T : p₁ ∈ T
        · have hle := dispersionCost_two_le_add h3T h0T h1T h03 h13 h01
          rw [dist_comm p₃ p₀, dist_comm p₃ p₁, hd03, hd13] at hle
          linarith
        · have h2T : p₂ ∈ T := by
            by_contra h2not
            have hsub : T ⊆ {p₀, p₃} := by
              intro x hx
              have hxP := hTP hx
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
              rcases hxP with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hx h1T
              · exact absurd hx h2not
              · exact Or.inr rfl
            have hc := Finset.card_le_card hsub
            rw [hTcard, Finset.card_pair h03] at hc
            omega
          have hle := dispersionCost_two_le_add h0T h3T h2T h03.symm h02.symm h23.symm
          rw [hd03, hd02] at hle
          linarith
      · have h1T : p₁ ∈ T := by
          by_contra h1not
          have hsub : T ⊆ {p₂, p₃} := by
            intro x hx
            have hxP := hTP hx
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
            rcases hxP with rfl | rfl | rfl | rfl
            · exact absurd hx h0T
            · exact absurd hx h1not
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hc := Finset.card_le_card hsub
          rw [hTcard, Finset.card_pair h23] at hc
          omega
        have h2T : p₂ ∈ T := by
          by_contra h2not
          have hsub : T ⊆ {p₁, p₃} := by
            intro x hx
            have hxP := hTP hx
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
            rcases hxP with rfl | rfl | rfl | rfl
            · exact absurd hx h0T
            · exact Or.inl rfl
            · exact absurd hx h2not
            · exact Or.inr rfl
          have hc := Finset.card_le_card hsub
          rw [hTcard, Finset.card_pair h13] at hc
          omega
        have hle := dispersionCost_two_le_add h3T h1T h2T h13 h23 h12
        rw [dist_comm p₃ p₁, dist_comm p₃ p₂, hd13, hd23] at hle
        linarith
    · have hsub : T ⊆ Sstar := by
        intro x hx
        have hxP := hTP hx
        simp only [P, Sstar, Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
        rcases hxP with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hx h3T
      have hTeq : T = Sstar := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hTeq, hcostS]
  have h1ltρ : (1 : ℝ) < dispersionCost 2 Sstar / (2 * Real.sqrt 3) := by
    rw [hcostS]
    have hden : 0 < (2 * Real.sqrt 3 : ℝ) := by positivity
    rw [lt_div_iff₀ hden]
    have hsq : Real.sqrt 3 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  refine ⟨P, Sstar, p₃, p₀, hPcard, hopt, by simp [P],
    by simp [Sstar, h03.symm, h13.symm, h23.symm], ?_, ?_⟩
  · exact mem_closedDiskPoints.mpr ⟨by simp [Sstar], by rw [dist_comm, hd03]; exact h1ltρ.le⟩
  · rw [hd03]
    exact ne_of_lt h1ltρ

/-- **Corollary 4.5** (`\label{cor2}`, `main.tex:266`, generalized to any finite set `S* ⊂ ℝ²`):
for any point `p ∈ ℝ²`, at most `2` disks centered at points of `S*` properly contain `p`. -/
theorem cor2_openDisks_containing_card_le_two
    (Sstar : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    (openDiskPoints p (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) Sstar).card ≤ 2 :=
  lemma_openDisk_inter_opt_card_le_two Sstar p

/-- **Lemma 4.6** (`\label{lemma010}`, `main.tex:273`, generalized by dropping the unused
`cost₂(S) ≥ ρ` assumption): for any `S ⊆ P` with `|S| < k`, there exists `pⱼ ∈ S*` whose open disk
of radius `ρ = cost₂(S*) / (2√3)` contains at most `1` point of `S`. -/
theorem lemma_exists_opt_openDisk_inter_card_le_one
    {P Sstar S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hopt : IsOptimalDispersion 2 P k Sstar) (hcard : S.card < k) :
    ∃ q ∈ Sstar,
      (openDiskPoints q (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) S).card ≤ 1 := by
  classical
  set ρ := dispersionCost 2 Sstar / (2 * Real.sqrt 3)
  have hcard' : S.card < Sstar.card := by rw [hopt.card_eq]; exact hcard
  have hres := exists_mem_card_filter_lt_of_bipartite (S := S) (Sstar := Sstar)
    (R := fun u v ↦ dist u v < ρ) (d := 2) (by omega) hcard'
    (fun u v ↦ by rw [dist_comm])
    (fun u _ ↦ by
      have heq : Sstar.filter (fun v ↦ dist u v < ρ) = openDiskPoints u ρ Sstar := by
        ext v; simp [mem_openDiskPoints]
      rw [heq]
      exact cor2_openDisks_containing_card_le_two Sstar u)
  rcases hres with ⟨q, hq, hlt⟩
  refine ⟨q, hq, ?_⟩
  have heq : openDiskPoints q ρ S = S.filter (fun u ↦ dist q u < ρ) := by
    ext u; simp [mem_openDiskPoints]
  rw [heq]
  omega

/-- Strengthened companion to Lemma 4.6 used in Theorem 4.1: there exists an optimal point
`pⱼ ∈ S* \ S` whose open disk of radius `ρ = cost₂(S*) / (2√3)` contains at most `1` point of
`S`. -/
theorem exists_opt_sdiff_openDisk_inter_card_le_one
    {P Sstar S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 3 ≤ k)
    (hopt : IsOptimalDispersion 2 P k Sstar) (hcard : S.card < k) :
    ∃ q ∈ Sstar, q ∉ S ∧
      (openDiskPoints q (dispersionCost 2 Sstar / (2 * Real.sqrt 3)) S).card ≤ 1 := by
  set ρ := dispersionCost 2 Sstar / (2 * Real.sqrt 3)
  have hpos : 0 < dispersionCost 2 Sstar :=
    dispersionCost_pos (by omega) (by rw [hopt.card_eq]; exact hk)
  have hden : 0 < (2 * Real.sqrt 3 : ℝ) := by positivity
  have hρpos : 0 < ρ := div_pos hpos hden
  have h3lt : (3 : ℝ) < 2 * Real.sqrt 3 := by
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h3ρ : 3 * ρ < dispersionCost 2 Sstar := by
    dsimp [ρ]
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  obtain ⟨q, hqSstar, hqnotS, hlt⟩ :=
    exists_mem_sdiff_card_openDiskPoints_lt_two (S := S) (Sstar := Sstar) hρpos
      (by rw [hopt.card_eq]; exact hcard) h3ρ
      (fun u ↦ lemma_openDisk_inter_opt_card_le_two Sstar u)
  exact ⟨q, hqSstar, hqnotS, by omega⟩

/-- **Theorem 4.1** (`\label{thm1}`, `main.tex:283`): Algorithm 2 (`dispersionAlgorithm` with
`γ = 2` and `λ = 2√3 = dispersionFactor 2 false`) produces a `2√3`-factor approximation for the
Euclidean `2`-dispersion problem in `ℝ²` in polynomial time. -/
theorem theorem_dispersionAlgorithm_two_plane_approx
    {P : List (EuclideanSpace ℝ (Fin 2))} (hnd : P.Nodup) {k : ℕ}
    (hk3 : 3 ≤ k)
    {Sstar : Finset (EuclideanSpace ℝ (Fin 2))}
    (hopt : IsOptimalDispersion 2 (listToFinset P) k Sstar) :
    let res := dispersionAlgorithm P k 2 (dispersionFactor 2 false)
    res.ret.1 ⊆ listToFinset P ∧ res.ret.1.card = k ∧
      0 < dispersionCost 2 res.ret.1 ∧
      dispersionCost 2 Sstar ≤ (2 * Real.sqrt 3) * dispersionCost 2 res.ret.1 ∧
      res.time ≤ P.length.choose 3 * (11 + k * (P.length * (k ^ 2 + k + 4))) := by
  classical
  have hlam_eq : dispersionFactor 2 false = 2 * Real.sqrt 3 := dispersionFactor_two_plane
  have hlam1 : (1 : ℝ) ≤ 2 * Real.sqrt 3 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlam_pos : 0 < (2 * Real.sqrt 3 : ℝ) := by positivity
  obtain ⟨s₀, sᵣ, sₜ, hsol⟩ :=
    exists_isTwoSolutionPoint (S := Sstar) (by rw [hopt.card_eq]; exact hk3)
  let S₃ : Finset (EuclideanSpace ℝ (Fin 2)) := {s₀, sᵣ, sₜ}
  have hS₃P : S₃ ⊆ listToFinset P := by
    intro x hx
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hopt.subset hsol.mem_s₀
    · exact hopt.subset hsol.mem_sᵣ
    · exact hopt.subset hsol.mem_sₜ
  have hS₃card : S₃.card = 3 := by
    simp [S₃, hsol.sᵣ_ne_s₀.symm, hsol.sₜ_ne_s₀.symm, hsol.sᵣ_ne_sₜ]
  have hS₃cost : dispersionCost 2 S₃ = dispersionCost 2 Sstar := hsol.dispersionCost_triple
  have hS₃pos : 0 < dispersionCost 2 S₃ := dispersionCost_pos (by omega) (by rw [hS₃card])
  set ρ := dispersionCost 2 S₃ / (2 * Real.sqrt 3)
  have hρ_eq : ρ = dispersionCost 2 Sstar / (2 * Real.sqrt 3) := by dsimp [ρ]; rw [hS₃cost]
  have hInv₀ : ρ ≤ dispersionCost 2 S₃ := div_le_self (dispersionCost_nonneg 2 S₃) hlam1
  obtain ⟨Sk, hSk, _⟩ := dispersionInnerLoopM_isSome_of_invariant
    (P := P) (γ := 2) (ρ := ρ) (Inv := fun S ↦ ρ ≤ dispersionCost 2 S) (k - 3) hS₃P hInv₀
    (fun S hIS _ hlo hhi ↦ by
      have hSk_lt : S.card < k := by rw [hS₃card] at hhi; omega
      obtain ⟨q, hqSstar, hqnotS, hdisk⟩ :=
        exists_opt_sdiff_openDisk_inter_card_le_one hk3 hopt hSk_lt
      have hqP : q ∈ P := mem_listToFinset.mp (hopt.subset hqSstar)
      have hfeas : ρ ≤ dispersionCost 2 (insert q S) := by
        rw [hρ_eq] at hIS ⊢
        exact dispersionCost_two_insert_ge_of_openDiskPoints_le_one
          (by rw [hS₃card] at hlo; exact hlo) hIS hqnotS hdisk
      exact ⟨⟨q, hqP, hqnotS, hfeas⟩, fun _ _ _ hpfeas _ ↦ hpfeas⟩)
  have hsucc : (dispersionInnerLoopM P 2 ρ (k - 3) S₃).ret.isSome := by rw [hSk]; rfl
  have hspec := dispersionAlgorithm_spec hnd hk3 hlam1 hS₃P hS₃card hS₃pos hsucc
  have htime := dispersionAlgorithm_time_le (lam := 2 * Real.sqrt 3) hnd hk3
  rw [hlam_eq]
  refine ⟨hspec.1, hspec.2.1, dispersionCost_pos (by omega) (by rw [hspec.2.1]; exact hk3), ?_, ?_⟩
  · have hge : dispersionCost 2 Sstar / (2 * Real.sqrt 3) ≤
        dispersionCost 2 (dispersionAlgorithm P k 2 (2 * Real.sqrt 3)).ret.1 := by
      rw [← hS₃cost]
      exact hspec.2.2.1.trans hspec.2.2.2
    rw [div_le_iff₀ hlam_pos] at hge
    linarith
  · simpa using htime

/-- Joint non-vacuity witness for the planar `2`-dispersion theorems
(`theorem_greedyDispersionAlgorithm_approx` and `theorem_dispersionAlgorithm_two_plane_approx`)
on a concrete non-degenerate `4`-point configuration in `ℝ²` with `k = 3`. -/
theorem witness_two_plane_nonvacuous :
    ∃ (P : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
      (Sstar : Finset (EuclideanSpace ℝ (Fin 2))),
      P.Nodup ∧ 3 ≤ k ∧ k ≤ P.length ∧
      IsOptimalDispersion 2 (listToFinset P) k Sstar ∧
      0 < dispersionCost 2 Sstar := by
  let p₀ := pt2 0 0
  let p₁ := pt2 4 0
  let p₂ := pt2 0 4
  let p₃ := pt2 2 2
  have h01 : p₀ ≠ p₁ := pt2_ne_of_fst (by norm_num)
  have h02 : p₀ ≠ p₂ := pt2_ne_of_snd (by norm_num)
  have h03 : p₀ ≠ p₃ := pt2_ne_of_fst (by norm_num)
  have h12 : p₁ ≠ p₂ := pt2_ne_of_fst (by norm_num)
  have h13 : p₁ ≠ p₃ := pt2_ne_of_fst (by norm_num)
  have h23 : p₂ ≠ p₃ := pt2_ne_of_fst (by norm_num)
  let P : List (EuclideanSpace ℝ (Fin 2)) := [p₀, p₁, p₂, p₃]
  have hnd : P.Nodup := by simp [P, h01, h02, h03, h12, h13, h23]
  have hlen : 3 ≤ (listToFinset P).card := by rw [card_listToFinset_of_nodup hnd]; simp [P]
  obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (γ := 2) hlen
  exact ⟨P, 3, Sstar, hnd, le_rfl, by simp [P], hopt,
    dispersionCost_pos (by omega) (by rw [hopt.card_eq])⟩

end PlaneTwoDispersion

end Papers.arxiv_2105_09217
