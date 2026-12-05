module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2105_09047.Degeneracy
public import Papers.arxiv_2105_09047.HellyBounds
public import Papers.arxiv_2105_09047.Inseparability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix B: Multiple Local Maxima for Separability-Preserving Projections (`arXiv:2105.09047`)

This module formalizes Theorem 4 (`thm:two_local_optima`, `main.tex:381-394`) of *Obstructing
Classification via Projection* (`arXiv:2105.09047`), together with concrete non-degenerate
joint-hypothesis non-vacuity witnesses for the paper's main theorems.

## Main results

- `thm_two_local_optima`: **Theorem 4** (`thm:two_local_optima`): for the 9-point cube construction
  `P = {(±1, ±1, ±1), (4/5, 4/5, 1)} ⊆ ℝ^3` (`ε = 1/5`, `lam = 10`) with two strictly linearly
  separable properties `a_1, a_2`, the soft-margin SVM inseparability objective
  `f(w) = inf_{v ∈ ℝ^3} g_svm(π_w(P), v) = insepValue (svmOverlap 10 p (a 0 ∘ p)) Set.univ w`
  admits two distinct local maxima `w₁, w₂` (`w₁ ≠ w₂` and `w₁ ≠ -w₂`) on the closed
  weakly-separability-preserving domain `D̄ = {w ∈ S^2 | IsWeaklySeparabilityPreserving P a w}`,
  separated by a strict mountain-pass valley (and with the same mountain-pass separation on the
  strictly separability-preserving interior `D = {w ∈ S^2 | IsSeparabilityPreserving P a w}`).
- `nonvacuity_thm_linsep`, `nonvacuity_thm_helly`, `nonvacuity_cor_one_infty`,
  `nonvacuity_lem_projfix`, `nonvacuity_thm_one_local_max`: concrete non-degenerate joint
  satisfiability witnesses for the headline theorems.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset Filter Topology

section TwoLocalOptima

/-- The 9-point cube-plus-interior-corner configuration in `ℝ^3` from the proof of Theorem 4
(`main.tex:386`, `ε = 1/5`): indices `0..4` lie on `z = 1` (`p_3 = (4/5, 4/5, 1)` is `p*`,
`p_4 = (1, 1, 1)` is `p_8`), and indices `5..8` lie on `z = -1`. -/
private noncomputable def twoOptPt : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![-1, -1, 1]
  | 1 => WithLp.toLp 2 ![-1, 1, 1]
  | 2 => WithLp.toLp 2 ![1, -1, 1]
  | 3 => WithLp.toLp 2 ![4 / 5, 4 / 5, 1]
  | 4 => WithLp.toLp 2 ![1, 1, 1]
  | 5 => WithLp.toLp 2 ![-1, -1, -1]
  | 6 => WithLp.toLp 2 ![-1, 1, -1]
  | 7 => WithLp.toLp 2 ![1, -1, -1]
  | 8 => WithLp.toLp 2 ![1, 1, -1]

/-- The two binary properties `a_1, a_2` on `twoOptPt`: `a_1` tests `z > 0`, and `a_2` agrees with
`a_1` except at `p_8 = (1, 1, 1)` where `a_2(p_8) = false`. -/
private noncomputable def twoOptProp : Fin 2 → EuclideanSpace ℝ (Fin 3) → Bool
  | 0 => fun x ↦ decide (0 < x.ofLp 2)
  | 1 => fun x ↦ decide (0 < x.ofLp 2 ∧ (x.ofLp 0 < 1 ∨ x.ofLp 1 < 1))

private lemma twoOptPt_injective : Function.Injective twoOptPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) hij
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) hij
    have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) hij
    simp only [twoOptPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    linarith)

private lemma twoOptPt_norm_le_two (i : Fin 9) : ‖twoOptPt i‖ ≤ 2 := by
  have hsq : ‖twoOptPt i‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> norm_num [Fin.sum_univ_three, twoOptPt]
  nlinarith [norm_nonneg (twoOptPt i)]

/-- The `5` residual vectors `c_k = (∑_{i < 5} p_i - ∑_{j ≥ 5} p_j) - p_k` for `k : Fin 5`. -/
private noncomputable def twoOptC : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![9 / 5, 9 / 5, 8]
  | 1 => WithLp.toLp 2 ![9 / 5, -1 / 5, 8]
  | 2 => WithLp.toLp 2 ![-1 / 5, 9 / 5, 8]
  | 3 => WithLp.toLp 2 ![0, 0, 8]
  | 4 => WithLp.toLp 2 ![-1 / 5, -1 / 5, 8]

/-- The compact convex square `K = [-1/5, 9/5]^2 × {8} = CH({twoOptC k | k : Fin 5})`. -/
private def twoOptK : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | (-1 / 5 : ℝ) ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 9 / 5 ∧
    (-1 / 5 : ℝ) ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 9 / 5 ∧ u.ofLp 2 = 8}

private lemma twoOptC_mem_K (k : Fin 5) : twoOptC k ∈ twoOptK := by
  fin_cases k <;> norm_num [twoOptK, twoOptC]

private lemma twoOptK_norm_le_nine {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ twoOptK) :
    ‖u‖ ≤ 9 := by
  rcases hu with ⟨h0l, h0u, h1l, h1u, h2⟩
  have hsq : ‖u‖ ^ 2 ≤ 81 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h2]
    nlinarith
  nlinarith [norm_nonneg u]

private lemma twoOptK_isCompact : IsCompact twoOptK := by
  have hcl : IsClosed twoOptK := by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) :=
      PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) :=
      PiLp.continuous_apply 2 _ 1
    have h2 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 2) :=
      PiLp.continuous_apply 2 _ 2
    have heq : twoOptK =
        {u | (-1 / 5 : ℝ) ≤ u.ofLp 0} ∩ {u | u.ofLp 0 ≤ 9 / 5} ∩
        {u | (-1 / 5 : ℝ) ≤ u.ofLp 1} ∩ {u | u.ofLp 1 ≤ 9 / 5} ∩ {u | u.ofLp 2 = 8} := by
      ext u; simp only [twoOptK, mem_ofPred_eq, mem_inter_iff]; tauto
    rw [heq]
    exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
      (isClosed_le continuous_const h1)).inter (isClosed_le h1 continuous_const) |>.inter
      (isClosed_eq h2 continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 9) hcl ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact twoOptK_norm_le_nine hu

private lemma twoOptK_convex : Convex ℝ twoOptK := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0l, hx0u, hx1l, hx1u, hx2⟩
  rcases hy with ⟨hy0l, hy0u, hy1l, hy1u, hy2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (-1 / 5 : ℝ) ≤ a * x.ofLp 0 + b * y.ofLp 0; nlinarith
  · change a * x.ofLp 0 + b * y.ofLp 0 ≤ 9 / 5; nlinarith
  · change (-1 / 5 : ℝ) ≤ a * x.ofLp 1 + b * y.ofLp 1; nlinarith
  · change a * x.ofLp 1 + b * y.ofLp 1 ≤ 9 / 5; nlinarith
  · change a * x.ofLp 2 + b * y.ofLp 2 = 8; rw [hx2, hy2]; linarith

private lemma twoOptK_nonempty : twoOptK.Nonempty :=
  ⟨twoOptC 0, twoOptC_mem_K 0⟩

/-- Every `u ∈ twoOptK` is a convex combination of the four corners `c_0, c_1, c_2, c_4`. -/
private lemma twoOptK_eq_combo {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ twoOptK) :
    ∃ w0 w1 w2 w4 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w4 ∧
      w0 + w1 + w2 + w4 = 1 ∧
      u = w0 • twoOptC 0 + w1 • twoOptC 1 + w2 • twoOptC 2 + w4 • twoOptC 4 := by
  rcases hu with ⟨h0l, h0u, h1l, h1u, h2⟩
  let s : ℝ := (u.ofLp 0 + 1 / 5) / 2
  let t : ℝ := (u.ofLp 1 + 1 / 5) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  refine ⟨s * t, s * (1 - t), (1 - s) * t, (1 - s) * (1 - t),
    mul_nonneg hs0 ht0, mul_nonneg hs0 (by linarith), mul_nonneg (by linarith) ht0,
    mul_nonneg (by linarith) (by linarith), by ring, ?_⟩
  ext i
  fin_cases i
  · change u.ofLp 0 = s * t * (9 / 5) + s * (1 - t) * (9 / 5) +
      (1 - s) * t * (-1 / 5) + (1 - s) * (1 - t) * (-1 / 5)
    dsimp [s, t]; ring
  · change u.ofLp 1 = s * t * (9 / 5) + s * (1 - t) * (-1 / 5) +
      (1 - s) * t * (9 / 5) + (1 - s) * (1 - t) * (-1 / 5)
    dsimp [s, t]; ring
  · change u.ofLp 2 = s * t * 8 + s * (1 - t) * 8 + (1 - s) * t * 8 + (1 - s) * (1 - t) * 8
    rw [h2]; ring

/-- Exact identity relating the inner-product difference of the 8 non-`k` points to `twoOptC k`. -/
private lemma twoOpt_inner_sum_eq (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 5) :
    (∑ i : Fin 5, if i = k then (0 : ℝ) else inner ℝ v (twoOptPt ⟨i.1, by omega⟩)) -
      (inner ℝ v (twoOptPt 5) + inner ℝ v (twoOptPt 6) +
        inner ℝ v (twoOptPt 7) + inner ℝ v (twoOptPt 8)) =
      inner ℝ v (twoOptC k) := by
  have hsum_inner : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ v x = v.ofLp 0 * x.ofLp 0 + v.ofLp 1 * x.ofLp 1 + v.ofLp 2 * x.ofLp 2 := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    ring
  rw [Fin.sum_univ_five]
  fin_cases k <;> simp [hsum_inner, twoOptPt, twoOptC] <;> ring

private lemma twoOpt_sum_fin9 (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i =
      (∑ i : Fin 5, f ⟨i.1, by omega⟩) + (f 5 + f 6 + f 7 + f 8) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight, Fin.sum_univ_five]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) =
    (f 0 + f 1 + f 2 + f 3 + f 4) + (f 5 + f 6 + f 7 + f 8)
  ring

/-- Exact sum decomposition of the `9` hinge terms in `svmLoss` for `twoOptPt`. -/
private lemma twoOpt_svmLoss_ge_of_posIdx (v : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (k : Fin 5) :
    8 / 9 + 10 * ‖v‖ ^ 2 - (1 / 9) * inner ℝ v (twoOptC k) ≤
      svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) v b := by
  rw [svmLoss_eq]
  have h9 : (∑ i : Fin 9, max 0 (1 - labelSign ((twoOptProp 0 ∘ twoOptPt) i) *
        (inner ℝ v (twoOptPt i) - b))) =
      (∑ i : Fin 5, max 0 (1 - (inner ℝ v (twoOptPt ⟨i.1, by omega⟩) - b))) +
      (max 0 (1 + (inner ℝ v (twoOptPt 5) - b)) + max 0 (1 + (inner ℝ v (twoOptPt 6) - b)) +
       max 0 (1 + (inner ℝ v (twoOptPt 7) - b)) + max 0 (1 + (inner ℝ v (twoOptPt 8) - b))) := by
    rw [twoOpt_sum_fin9]
    have hpos : ∀ i : Fin 5, labelSign ((twoOptProp 0 ∘ twoOptPt) ⟨i.1, by omega⟩) = 1 := by
      intro i; fin_cases i <;> simp [twoOptProp, twoOptPt]
    have hneg : ∀ j : Fin 9, 5 ≤ j.1 → labelSign ((twoOptProp 0 ∘ twoOptPt) j) = -1 := by
      intro j hj
      have hf : twoOptProp 0 (twoOptPt j) = false := by
        fin_cases j <;> dsimp only at hj <;> first | omega | norm_num [twoOptProp, twoOptPt]
      simp [hf]
    have hneg5 := hneg 5 (by decide)
    have hneg6 := hneg 6 (by decide)
    have hneg7 := hneg 7 (by decide)
    have hneg8 := hneg 8 (by decide)
    simp only [hpos, hneg5, hneg6, hneg7, hneg8, one_mul, neg_mul, sub_neg_eq_add]
  have hpos_ge :
      (∑ i : Fin 5, if i = k then (0 : ℝ) else 1 - (inner ℝ v (twoOptPt ⟨i.1, by omega⟩) - b)) ≤
      ∑ i : Fin 5, max 0 (1 - (inner ℝ v (twoOptPt ⟨i.1, by omega⟩) - b)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hik : i = k
    · simp [hik]
    · simp [hik]
  have hpos_eval :
      (∑ i : Fin 5, if i = k then (0 : ℝ) else 1 - (inner ℝ v (twoOptPt ⟨i.1, by omega⟩) - b)) =
      4 + 4 * b - ∑ i : Fin 5, if i = k then (0 : ℝ) else inner ℝ v (twoOptPt ⟨i.1, by omega⟩) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases k <;> simp <;> ring
  have hneg_ge :
      4 - 4 * b + (inner ℝ v (twoOptPt 5) + inner ℝ v (twoOptPt 6) +
        inner ℝ v (twoOptPt 7) + inner ℝ v (twoOptPt 8)) ≤
      max 0 (1 + (inner ℝ v (twoOptPt 5) - b)) + max 0 (1 + (inner ℝ v (twoOptPt 6) - b)) +
      max 0 (1 + (inner ℝ v (twoOptPt 7) - b)) + max 0 (1 + (inner ℝ v (twoOptPt 8) - b)) := by
    have h5 := le_max_right (0 : ℝ) (1 + (inner ℝ v (twoOptPt 5) - b))
    have h6 := le_max_right (0 : ℝ) (1 + (inner ℝ v (twoOptPt 6) - b))
    have h7 := le_max_right (0 : ℝ) (1 + (inner ℝ v (twoOptPt 7) - b))
    have h8 := le_max_right (0 : ℝ) (1 + (inner ℝ v (twoOptPt 8) - b))
    linarith
  have hcomb : 8 - inner ℝ v (twoOptC k) ≤
      ∑ i : Fin 9, max 0 (1 - labelSign ((twoOptProp 0 ∘ twoOptPt) i) *
        (inner ℝ v (twoOptPt i) - b)) := by
    rw [h9]
    have hinner := twoOpt_inner_sum_eq v k
    linarith
  dsimp only [Function.comp_apply] at hcomb ⊢
  norm_num
  linarith

/-- Exact closed-form evaluation of `insepValue (svmOverlap 10 twoOptPt a1) Set.univ w` for every
unit vector `w ∈ S^2`. -/
private lemma twoOpt_insepValue_eq {w : EuclideanSpace ℝ (Fin 3)} (hw1 : ‖w‖ = 1) :
    insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ w =
      8 / 9 - (1 / 3240) * sInf ((fun u ↦ ‖projAlong w u‖ ^ 2) '' twoOptK) := by
  have hcont_u : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖projAlong w u‖ ^ 2) :=
    ((continuous_projAlong w).norm).pow 2
  obtain ⟨uStar, huStar_K, huStar_min⟩ :=
    twoOptK_isCompact.exists_isMinOn twoOptK_nonempty hcont_u.continuousOn
  have hsInf_eq : sInf ((fun u ↦ ‖projAlong w u‖ ^ 2) '' twoOptK) = ‖projAlong w uStar‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact sq_nonneg _⟩ ⟨uStar, huStar_K, rfl⟩
    · refine le_csInf ⟨_, ⟨uStar, huStar_K, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact huStar_min hu
  rw [hsInf_eq]
  refine le_antisymm ?_ ?_
  · -- Upper bound: construct explicit feasible (v*, b*)
    -- First-order variational inequality on convex twoOptK:
    -- ‖projAlong w uStar‖^2 ≤ ⟪projAlong w uStar, u⟫
    have hvar : ∀ u ∈ twoOptK, ‖projAlong w uStar‖ ^ 2 ≤ inner ℝ (projAlong w uStar) u := by
      intro u hu
      let a : EuclideanSpace ℝ (Fin 3) := projAlong w uStar
      let d : EuclideanSpace ℝ (Fin 3) := projAlong w (u - uStar)
      have hge0 : 0 ≤ inner ℝ a d := by
        by_contra hlt
        push Not at hlt
        let t : ℝ := min 1 (-inner ℝ a d / (‖d‖ ^ 2 + 1))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
        have ht_le1 : t ≤ 1 := min_le_left _ _
        have hmem : (1 - t) • uStar + t • u ∈ twoOptK :=
          twoOptK_convex huStar_K hu (by linarith) ht_pos.le (by ring)
        have hmin := huStar_min hmem
        have hproj_comb : projAlong w ((1 - t) • uStar + t • u) = a + t • d := by
          have hlin := map_add (projAlongLM w) ((1 - t) • uStar) (t • u)
          simp only [projAlongLM_apply, map_smul] at hlin
          have hsub : projAlong w (u - uStar) = projAlong w u - projAlong w uStar := by
            simpa [projAlongLM_apply] using map_sub (projAlongLM w) u uStar
          dsimp [a, d]
          rw [hlin, hsub]
          module
        change ‖a‖ ^ 2 ≤ ‖projAlong w ((1 - t) • uStar + t • u)‖ ^ 2 at hmin
        rw [hproj_comb, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos] at hmin
        have hdiv : 0 ≤ 2 * inner ℝ a d + t * ‖d‖ ^ 2 := by
          have : 0 ≤ t * (2 * inner ℝ a d + t * ‖d‖ ^ 2) := by nlinarith
          exact nonneg_of_mul_nonneg_right this ht_pos
        have ht_le2 : t ≤ -inner ℝ a d / (‖d‖ ^ 2 + 1) := min_le_right _ _
        have htd : t * ‖d‖ ^ 2 ≤ -inner ℝ a d := by
          have hpos1 : 0 < ‖d‖ ^ 2 + 1 := by positivity
          have h1 : t * (‖d‖ ^ 2 + 1) ≤ -inner ℝ a d := (le_div_iff₀ hpos1).mp ht_le2
          nlinarith
        linarith
      have hd_eq : inner ℝ a d = inner ℝ a u - ‖a‖ ^ 2 := by
        dsimp [a, d]
        rw [← inner_projAlong_left, projAlong_idem hw1, inner_sub_right]
        have hself : inner ℝ (projAlong w uStar) uStar = ‖projAlong w uStar‖ ^ 2 := by
          rw [← projAlong_idem hw1 uStar, inner_projAlong_left, projAlong_idem hw1,
            real_inner_self_eq_norm_sq]
        rw [hself]
      linarith
    let vStar : EuclideanSpace ℝ (Fin 3) := (1 / 180 : ℝ) • projAlong w uStar
    have hvStar_orth : inner ℝ vStar w = 0 := by
      dsimp [vStar]
      rw [real_inner_smul_left, real_inner_comm, inner_projAlong_self hw1, mul_zero]
    have hvStar_norm : ‖vStar‖ ≤ 1 / 20 := by
      dsimp [vStar]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have h1 : ‖projAlong w uStar‖ ≤ 9 :=
        (norm_projAlong_le hw1 uStar).trans (twoOptK_norm_le_nine huStar_K)
      linarith
    obtain ⟨kStar, _, hkStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
      (fun k : Fin 5 ↦ inner ℝ vStar (twoOptPt ⟨k.1, by omega⟩)) Finset.univ_nonempty
    let bStar : ℝ := inner ℝ vStar (twoOptPt ⟨kStar.1, by omega⟩) - 1
    have hloss_eq : svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) vStar bStar =
        8 / 9 + 10 * ‖vStar‖ ^ 2 - (1 / 9) * inner ℝ vStar (twoOptC kStar) := by
      rw [svmLoss_eq]
      have hpos_term : ∀ i : Fin 5,
          max 0 (1 - (inner ℝ vStar (twoOptPt ⟨i.1, by omega⟩) - bStar)) =
            if i = kStar then 0 else 1 - (inner ℝ vStar (twoOptPt ⟨i.1, by omega⟩) - bStar) := by
        intro i
        have hle : inner ℝ vStar (twoOptPt ⟨i.1, by omega⟩) ≤
            inner ℝ vStar (twoOptPt ⟨kStar.1, by omega⟩) := hkStar_max i (Finset.mem_univ i)
        by_cases hik : i = kStar
        · subst hik; simp [bStar]
        · simp only [hik, ↓reduceIte, max_eq_right_iff, bStar]; linarith
      have hneg_term : ∀ j : Fin 9, 5 ≤ j.1 →
          max 0 (1 + (inner ℝ vStar (twoOptPt j) - bStar)) =
            1 + (inner ℝ vStar (twoOptPt j) - bStar) := by
        intro j _
        rw [max_eq_right_iff]
        have hdiff : inner ℝ vStar (twoOptPt ⟨kStar.1, by omega⟩ - twoOptPt j) ≤
            ‖vStar‖ * ‖twoOptPt ⟨kStar.1, by omega⟩ - twoOptPt j‖ := real_inner_le_norm _ _
        have htri : ‖twoOptPt ⟨kStar.1, by omega⟩ - twoOptPt j‖ ≤ 4 := by
          calc ‖twoOptPt ⟨kStar.1, by omega⟩ - twoOptPt j‖
              ≤ ‖twoOptPt ⟨kStar.1, by omega⟩‖ + ‖twoOptPt j‖ := norm_sub_le _ _
            _ ≤ 2 + 2 := add_le_add (twoOptPt_norm_le_two _) (twoOptPt_norm_le_two _)
            _ = 4 := by norm_num
        have hbd : inner ℝ vStar (twoOptPt ⟨kStar.1, by omega⟩) -
            inner ℝ vStar (twoOptPt j) ≤ 1 / 5 := by
          rw [← inner_sub_right]
          calc inner ℝ vStar (twoOptPt ⟨kStar.1, by omega⟩ - twoOptPt j)
              ≤ ‖vStar‖ * ‖twoOptPt ⟨kStar.1, by omega⟩ - twoOptPt j‖ := hdiff
            _ ≤ (1 / 20) * 4 := mul_le_mul hvStar_norm htri (norm_nonneg _) (by norm_num)
            _ = 1 / 5 := by norm_num
        dsimp [bStar]
        linarith
      have hsum9 : (∑ i : Fin 9, max 0 (1 - labelSign ((twoOptProp 0 ∘ twoOptPt) i) *
            (inner ℝ vStar (twoOptPt i) - bStar))) =
          8 - inner ℝ vStar (twoOptC kStar) := by
        have hsplit : (∑ i : Fin 9, max 0 (1 - labelSign ((twoOptProp 0 ∘ twoOptPt) i) *
              (inner ℝ vStar (twoOptPt i) - bStar))) =
            (∑ i : Fin 5, max 0 (1 - (inner ℝ vStar (twoOptPt ⟨i.1, by omega⟩) - bStar))) +
            (max 0 (1 + (inner ℝ vStar (twoOptPt 5) - bStar)) +
             max 0 (1 + (inner ℝ vStar (twoOptPt 6) - bStar)) +
             max 0 (1 + (inner ℝ vStar (twoOptPt 7) - bStar)) +
             max 0 (1 + (inner ℝ vStar (twoOptPt 8) - bStar))) := by
          rw [twoOpt_sum_fin9]
          have hpos : ∀ i : Fin 5, labelSign ((twoOptProp 0 ∘ twoOptPt) ⟨i.1, by omega⟩) = 1 := by
            intro i; fin_cases i <;> simp [twoOptProp, twoOptPt]
          have hneg : ∀ j : Fin 9, 5 ≤ j.1 → labelSign ((twoOptProp 0 ∘ twoOptPt) j) = -1 := by
            intro j hj
            have hf : twoOptProp 0 (twoOptPt j) = false := by
              fin_cases j <;> dsimp only at hj <;> first | omega | norm_num [twoOptProp, twoOptPt]
            simp [hf]
          have hneg5 := hneg 5 (by decide)
          have hneg6 := hneg 6 (by decide)
          have hneg7 := hneg 7 (by decide)
          have hneg8 := hneg 8 (by decide)
          simp only [hpos, hneg5, hneg6, hneg7, hneg8, one_mul, neg_mul, sub_neg_eq_add]
        rw [hsplit]
        have hsum5 : (∑ i : Fin 5, max 0 (1 - (inner ℝ vStar (twoOptPt ⟨i.1, by omega⟩) - bStar))) =
            4 + 4 * bStar -
              ∑ i : Fin 5,
                if i = kStar then (0 : ℝ) else inner ℝ vStar (twoOptPt ⟨i.1, by omega⟩) := by
          rw [Finset.sum_congr rfl fun i _ ↦ hpos_term i]
          rw [Fin.sum_univ_five, Fin.sum_univ_five]
          fin_cases kStar <;> simp <;> ring
        rw [hsum5, hneg_term 5 (by decide), hneg_term 6 (by decide), hneg_term 7 (by decide),
          hneg_term 8 (by decide)]
        have hinner := twoOpt_inner_sum_eq vStar kStar
        linarith
      rw [hsum9]
      norm_num
      ring
    have hloss_le : svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) vStar bStar ≤
        8 / 9 - (1 / 3240) * ‖projAlong w uStar‖ ^ 2 := by
      rw [hloss_eq]
      have hvc : (1 / 180 : ℝ) * ‖projAlong w uStar‖ ^ 2 ≤ inner ℝ vStar (twoOptC kStar) := by
        dsimp [vStar]
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (hvar _ (twoOptC_mem_K kStar)) (by norm_num)
      have hvsq : ‖vStar‖ ^ 2 = (1 / 32400 : ℝ) * ‖projAlong w uStar‖ ^ 2 := by
        dsimp [vStar]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        ring
      rw [hvsq]
      linarith
    have hbdd_orth : BddBelow (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) ''
        {v ∈ Set.univ | inner ℝ v w = 0}) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact svmOverlap_nonneg (by norm_num) _ _ v⟩
    rw [insepValue_eq]
    calc sInf (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) ''
            {v ∈ Set.univ | inner ℝ v w = 0})
        ≤ svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) vStar :=
          csInf_le hbdd_orth ⟨vStar, ⟨trivial, hvStar_orth⟩, rfl⟩
      _ ≤ svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) vStar bStar :=
          svmOverlap_le_svmLoss (by norm_num) _ _ vStar bStar
      _ ≤ 8 / 9 - (1 / 3240) * ‖projAlong w uStar‖ ^ 2 := hloss_le
  · -- Lower bound: combine the 4 corner bounds using twoOptK_eq_combo at uStar
    obtain ⟨w0, w1, w2, w4, hw0, hw1', hw2', hw4, hwsum, huStar_eq⟩ := twoOptK_eq_combo huStar_K
    rw [insepValue_eq]
    refine le_csInf ⟨_, ⟨0, ⟨trivial, inner_zero_left w⟩, rfl⟩⟩ ?_
    rintro _ ⟨v, ⟨_, hvw⟩, rfl⟩
    rw [svmOverlap_eq]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨b, rfl⟩
    have h0 := twoOpt_svmLoss_ge_of_posIdx v b 0
    have h1 := twoOpt_svmLoss_ge_of_posIdx v b 1
    have h2 := twoOpt_svmLoss_ge_of_posIdx v b 2
    have h4 := twoOpt_svmLoss_ge_of_posIdx v b 4
    have hcombo : 8 / 9 + 10 * ‖v‖ ^ 2 - (1 / 9) * inner ℝ v uStar ≤
        svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) v b := by
      have hinner_u : inner ℝ v uStar =
          w0 * inner ℝ v (twoOptC 0) + w1 * inner ℝ v (twoOptC 1) +
          w2 * inner ℝ v (twoOptC 2) + w4 * inner ℝ v (twoOptC 4) := by
        rw [huStar_eq, inner_add_right, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right]
      rw [hinner_u]
      have m0 := mul_le_mul_of_nonneg_left h0 hw0
      have m1 := mul_le_mul_of_nonneg_left h1 hw1'
      have m2 := mul_le_mul_of_nonneg_left h2 hw2'
      have m4 := mul_le_mul_of_nonneg_left h4 hw4
      have hsum_L := add_le_add (add_le_add (add_le_add m0 m1) m2) m4
      have hsum_R : (w0 + w1 + w2 + w4) * svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) v b =
          svmLoss 10 twoOptPt (twoOptProp 0 ∘ twoOptPt) v b := by rw [hwsum, one_mul]
      have hsum_C : (w0 + w1 + w2 + w4) * (8 / 9 + 10 * ‖v‖ ^ 2) = 8 / 9 + 10 * ‖v‖ ^ 2 := by
        rw [hwsum, one_mul]
      linarith
    have hcs : inner ℝ v uStar ≤ ‖v‖ * ‖projAlong w uStar‖ := by
      rw [← inner_projAlong_of_inner_eq_zero hvw uStar]
      exact real_inner_le_norm v (projAlong w uStar)
    nlinarith [sq_nonneg (‖v‖ - ‖projAlong w uStar‖ / 180)]

/-- The coordinate-swap linear isometry `(x, y, z) ↦ (y, x, z)` on `ℝ^3`. -/
private noncomputable def swapXY :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0, x.ofLp 2]
    invFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0, x.ofLp 2]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
    left_inv := fun x ↦ by ext i; fin_cases i <;> simp
    right_inv := fun x ↦ by ext i; fin_cases i <;> simp
    norm_map' := fun x ↦ by
      change ‖(WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0, x.ofLp 2] :
        EuclideanSpace ℝ (Fin 3))‖ = ‖x‖
      have hsq : ‖(WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0, x.ofLp 2] :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0, x.ofLp 2] :
        EuclideanSpace ℝ (Fin 3)), norm_nonneg x] }

private lemma swapXY_involutive (x : EuclideanSpace ℝ (Fin 3)) : swapXY (swapXY x) = x :=
  swapXY.left_inv x

private lemma swapXY_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (swapXY x) (swapXY y) = inner ℝ x y :=
  swapXY.inner_map_map x y

private lemma swapXY_projAlong (w x : EuclideanSpace ℝ (Fin 3)) :
    projAlong (swapXY w) (swapXY x) = swapXY (projAlong w x) := by
  rw [projAlong_eq, projAlong_eq, swapXY_inner, map_sub, map_smul]

private lemma swapXY_mem_K_iff {u : EuclideanSpace ℝ (Fin 3)} :
    swapXY u ∈ twoOptK ↔ u ∈ twoOptK := by
  simp only [twoOptK, mem_ofPred_eq, swapXY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  tauto

private lemma swapXY_range_twoOptPt : swapXY '' range twoOptPt = range twoOptPt := by
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact ⟨0, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨4, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨5, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨7, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨6, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨8, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨swapXY (twoOptPt i), ?_, swapXY_involutive _⟩
    fin_cases i
    · exact ⟨0, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨4, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨5, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨7, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨6, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩
    · exact ⟨8, by ext j; fin_cases j <;> simp [swapXY, twoOptPt]⟩

private lemma swapXY_twoOptProp (k : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    twoOptProp k (swapXY x) = twoOptProp k x := by
  fin_cases k
  · rfl
  · simp only [twoOptProp, swapXY, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact decide_eq_decide.mpr (by tauto)

/-- The closed weakly-separability-preserving feasible domain `D̄` for Theorem 4. -/
private def twoOptDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w ∈ Metric.sphere 0 1 | IsWeaklySeparabilityPreserving (range twoOptPt) twoOptProp w}

private lemma twoOptDomain_swapXY {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ twoOptDomain) :
    swapXY w ∈ twoOptDomain := by
  rcases hw with ⟨hwS, hwp⟩
  rcases isWeaklySeparabilityPreserving_iff.mp hwp with ⟨hw1, hsep⟩
  refine ⟨by rw [Metric.mem_sphere, dist_zero_right, swapXY.norm_map]; exact hw1,
    isWeaklySeparabilityPreserving_iff.mpr ⟨by rw [swapXY.norm_map]; exact hw1, fun i hi ↦ ?_⟩⟩
  obtain ⟨v, c, hv_orth, hv1, hN, hP⟩ := linearlySeparableIn_iff.mp (hsep i hi)
  rw [linearlySeparableIn_iff]
  refine ⟨swapXY v, c, ?_, by rw [swapXY.norm_map]; exact hv1, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, swapXY_inner]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
  · rintro _ ⟨p, hp, rfl⟩
    rcases mem_negSet.mp hp with ⟨hpR, hpF⟩
    have hsp : swapXY p ∈ negSet (range twoOptPt) (twoOptProp i) := by
      rw [mem_negSet]
      refine ⟨?_, by rwa [swapXY_twoOptProp]⟩
      rw [← swapXY_range_twoOptPt]; exact ⟨p, hpR, rfl⟩
    have hle := hN (projAlong w (swapXY p)) ⟨swapXY p, hsp, rfl⟩
    have heq : inner ℝ (swapXY v) (projAlong (swapXY w) p) =
        inner ℝ v (projAlong w (swapXY p)) := by
      calc inner ℝ (swapXY v) (projAlong (swapXY w) p)
          = inner ℝ (swapXY v) (projAlong (swapXY w) (swapXY (swapXY p))) := by
            rw [swapXY_involutive]
        _ = inner ℝ (swapXY v) (swapXY (projAlong w (swapXY p))) := by rw [swapXY_projAlong]
        _ = inner ℝ v (projAlong w (swapXY p)) := swapXY_inner _ _
    rwa [heq]
  · rintro _ ⟨p, hp, rfl⟩
    rcases mem_posSet.mp hp with ⟨hpR, hpT⟩
    have hsp : swapXY p ∈ posSet (range twoOptPt) (twoOptProp i) := by
      rw [mem_posSet]
      refine ⟨?_, by rwa [swapXY_twoOptProp]⟩
      rw [← swapXY_range_twoOptPt]; exact ⟨p, hpR, rfl⟩
    have hge := hP (projAlong w (swapXY p)) ⟨swapXY p, hsp, rfl⟩
    have heq : inner ℝ (swapXY v) (projAlong (swapXY w) p) =
        inner ℝ v (projAlong w (swapXY p)) := by
      calc inner ℝ (swapXY v) (projAlong (swapXY w) p)
          = inner ℝ (swapXY v) (projAlong (swapXY w) (swapXY (swapXY p))) := by
            rw [swapXY_involutive]
        _ = inner ℝ (swapXY v) (swapXY (projAlong w (swapXY p))) := by rw [swapXY_projAlong]
        _ = inner ℝ v (projAlong w (swapXY p)) := swapXY_inner _ _
    rwa [heq]

private lemma twoOptDomain_neg {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ twoOptDomain) :
    -w ∈ twoOptDomain := by
  rcases hw with ⟨_, hwp⟩
  rcases isWeaklySeparabilityPreserving_iff.mp hwp with ⟨hw1, hsep⟩
  refine ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_neg]; exact hw1,
    isWeaklySeparabilityPreserving_iff.mpr ⟨by rw [norm_neg]; exact hw1, fun i hi ↦ ?_⟩⟩
  obtain ⟨v, c, hv_orth, hv1, hN, hP⟩ := linearlySeparableIn_iff.mp (hsep i hi)
  rw [linearlySeparableIn_iff]
  refine ⟨v, c, ?_, hv1, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_left, neg_eq_zero]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
  · simpa [projAlong_neg] using hN
  · simpa [projAlong_neg] using hP

private lemma twoOptDomain_isClosed : IsClosed twoOptDomain := by
  rw [← isSeqClosed_iff_isClosed]
  intro u w hu hlim
  have hw1 : ‖w‖ = 1 := by
    have hS : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isClosed.mem_of_tendsto hlim
        (Eventually.of_forall fun n ↦ (hu n).1)
    simpa [Metric.mem_sphere] using hS
  refine ⟨by simpa [Metric.mem_sphere] using hw1,
    isWeaklySeparabilityPreserving_iff.mpr ⟨hw1, fun i hi ↦ ?_⟩⟩
  have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
  subst hi1
  have hex : ∀ n : ℕ, ∃ vc : EuclideanSpace ℝ (Fin 3) × ℝ,
      vc ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Icc (-2 : ℝ) 2 ∧
      inner ℝ (u n) vc.1 = 0 ∧
      (∀ p ∈ negSet (range twoOptPt) (twoOptProp 1), inner ℝ vc.1 p ≤ vc.2) ∧
      (∀ p ∈ posSet (range twoOptPt) (twoOptProp 1), vc.2 ≤ inner ℝ vc.1 p) := by
    intro n
    obtain ⟨v, c, hv_orth, hv1, hN, hP⟩ :=
      linearlySeparableIn_iff.mp ((isWeaklySeparabilityPreserving_iff.mp (hu n).2).2 1 (by decide))
    have hvu : inner ℝ (u n) v = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
    have hvu' : inner ℝ v (u n) = 0 := by rw [real_inner_comm]; exact hvu
    have hN' : ∀ p ∈ negSet (range twoOptPt) (twoOptProp 1), inner ℝ v p ≤ c := by
      intro p hp
      have h1 := hN (projAlong (u n) p) ⟨p, hp, rfl⟩
      rwa [inner_projAlong_of_inner_eq_zero hvu' p] at h1
    have hP' : ∀ p ∈ posSet (range twoOptPt) (twoOptProp 1), c ≤ inner ℝ v p := by
      intro p hp
      have h1 := hP (projAlong (u n) p) ⟨p, hp, rfl⟩
      rwa [inner_projAlong_of_inner_eq_zero hvu' p] at h1
    have hp4 : twoOptPt 4 ∈ negSet (range twoOptPt) (twoOptProp 1) := by
      rw [mem_negSet]; exact ⟨⟨4, rfl⟩, by norm_num [twoOptProp, twoOptPt]⟩
    have hp0 : twoOptPt 0 ∈ posSet (range twoOptPt) (twoOptProp 1) := by
      rw [mem_posSet]; exact ⟨⟨0, rfl⟩, by norm_num [twoOptProp, twoOptPt]⟩
    have hc_lo : -2 ≤ c := by
      have h1 := hN' (twoOptPt 4) hp4
      have h2 : |inner ℝ v (twoOptPt 4)| ≤ 2 := by
        calc |inner ℝ v (twoOptPt 4)| ≤ ‖v‖ * ‖twoOptPt 4‖ := abs_real_inner_le_norm _ _
          _ = ‖twoOptPt 4‖ := by rw [hv1, one_mul]
          _ ≤ 2 := twoOptPt_norm_le_two 4
      linarith [(abs_le.mp h2).1]
    have hc_hi : c ≤ 2 := by
      have h1 := hP' (twoOptPt 0) hp0
      have h2 : |inner ℝ v (twoOptPt 0)| ≤ 2 := by
        calc |inner ℝ v (twoOptPt 0)| ≤ ‖v‖ * ‖twoOptPt 0‖ := abs_real_inner_le_norm _ _
          _ = ‖twoOptPt 0‖ := by rw [hv1, one_mul]
          _ ≤ 2 := twoOptPt_norm_le_two 0
      linarith [(abs_le.mp h2).2]
    exact ⟨(v, c), ⟨by simpa [Metric.mem_sphere] using hv1, hc_lo, hc_hi⟩, hvu, hN', hP'⟩
  choose vc hvc_mem hvc_orth hvc_N hvc_P using hex
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Icc (-2 : ℝ) 2) :=
    (isCompact_sphere 0 1).prod isCompact_Icc
  obtain ⟨⟨v, c⟩, ⟨hvS, _⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hvc_mem
  have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hvS
  have hlim_v : Tendsto (fun k ↦ (vc (φ k)).1) atTop (𝓝 v) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hlim_c : Tendsto (fun k ↦ (vc (φ k)).2) atTop (𝓝 c) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hlim_u : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 w) := hlim.comp hφ_mono.tendsto_atTop
  have hwv : inner ℝ w v = 0 := by
    have hlim_in : Tendsto (fun k ↦ inner ℝ (u (φ k)) (vc (φ k)).1) atTop (𝓝 (inner ℝ w v)) :=
      hlim_u.inner hlim_v
    have hconst : (fun k ↦ inner ℝ (u (φ k)) (vc (φ k)).1) = fun _ ↦ (0 : ℝ) :=
      funext fun k ↦ hvc_orth (φ k)
    rw [hconst] at hlim_in
    exact tendsto_nhds_unique hlim_in tendsto_const_nhds
  have hvw : inner ℝ v w = 0 := by rw [real_inner_comm]; exact hwv
  rw [linearlySeparableIn_iff]
  refine ⟨v, c, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hwv, hv1, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [inner_projAlong_of_inner_eq_zero hvw p]
    exact le_of_tendsto_of_tendsto (hlim_v.inner tendsto_const_nhds) hlim_c
      (Eventually.of_forall fun k ↦ hvc_N (φ k) p hp)
  · rintro _ ⟨p, hp, rfl⟩
    rw [inner_projAlong_of_inner_eq_zero hvw p]
    exact le_of_tendsto_of_tendsto hlim_c (hlim_v.inner tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ hvc_P (φ k) p hp)

private lemma twoOptDomain_isCompact : IsCompact twoOptDomain :=
  IsCompact.of_isClosed_subset (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    twoOptDomain_isClosed (fun _ hw ↦ hw.1)

/-- Continuity of `w ↦ insepValue (svmOverlap 10 twoOptPt a1) Set.univ w` on `S^2`. -/
private lemma twoOpt_insepValue_continuousOn :
    ContinuousOn (insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let m : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ sInf ((fun u ↦ ‖projAlong w u‖ ^ 2) '' twoOptK)
  have hm_cont : ContinuousOn m (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [Metric.continuousOn_iff]
    intro w₁ hw₁ ε hε
    refine ⟨ε / 163, by positivity, fun w₂ hw₂ hdist ↦ ?_⟩
    have hw₁1 : ‖w₁‖ = 1 := by simpa [Metric.mem_sphere] using hw₁
    have hw₂1 : ‖w₂‖ = 1 := by simpa [Metric.mem_sphere] using hw₂
    have hpoint : ∀ u ∈ twoOptK, |‖projAlong w₁ u‖ ^ 2 - ‖projAlong w₂ u‖ ^ 2| ≤
        162 * dist w₂ w₁ := by
      intro u hu
      rw [norm_projAlong_sq hw₁1 u, norm_projAlong_sq hw₂1 u]
      have hdiff : (‖u‖ ^ 2 - inner ℝ w₁ u ^ 2) - (‖u‖ ^ 2 - inner ℝ w₂ u ^ 2) =
          inner ℝ (w₂ - w₁) u * inner ℝ (w₂ + w₁) u := by
        rw [inner_sub_left, inner_add_left]; ring
      rw [hdiff, abs_mul]
      have h1 : |inner ℝ (w₂ - w₁) u| ≤ dist w₂ w₁ * 9 := by
        calc |inner ℝ (w₂ - w₁) u| ≤ ‖w₂ - w₁‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ dist w₂ w₁ * 9 := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (twoOptK_norm_le_nine hu) (norm_nonneg _)
      have h2 : |inner ℝ (w₂ + w₁) u| ≤ 18 := by
        calc |inner ℝ (w₂ + w₁) u| ≤ ‖w₂ + w₁‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ 2 * 9 := mul_le_mul ((norm_add_le w₂ w₁).trans (by rw [hw₁1, hw₂1]; norm_num))
              (twoOptK_norm_le_nine hu) (norm_nonneg _) (by norm_num)
          _ = 18 := by norm_num
      calc |inner ℝ (w₂ - w₁) u| * |inner ℝ (w₂ + w₁) u|
          ≤ (dist w₂ w₁ * 9) * 18 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 162 * dist w₂ w₁ := by ring
    have hbdd : ∀ w, BddBelow ((fun u ↦ ‖projAlong w u‖ ^ 2) '' twoOptK) :=
      fun _ ↦ ⟨0, by rintro _ ⟨u, _, rfl⟩; exact sq_nonneg _⟩
    have hm_le : ∀ wA wB : EuclideanSpace ℝ (Fin 3),
        (∀ u ∈ twoOptK, |‖projAlong wA u‖ ^ 2 - ‖projAlong wB u‖ ^ 2| ≤ 162 * dist w₂ w₁) →
        m wA ≤ m wB + 162 * dist w₂ w₁ := by
      intro wA wB hpt
      have hle' : m wA - 162 * dist w₂ w₁ ≤ m wB := by
        refine le_csInf (twoOptK_nonempty.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have h1 : m wA ≤ ‖projAlong wA u‖ ^ 2 := csInf_le (hbdd wA) ⟨u, hu, rfl⟩
        have h2 := (abs_le.mp (hpt u hu)).2
        linarith
      linarith
    have h12 : m w₁ ≤ m w₂ + 162 * dist w₂ w₁ := hm_le w₁ w₂ hpoint
    have h21 : m w₂ ≤ m w₁ + 162 * dist w₂ w₁ := hm_le w₂ w₁ fun u hu ↦ by
      rw [abs_sub_comm]; exact hpoint u hu
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcont_rhs : ContinuousOn (fun w ↦ 8 / 9 - (1 / 3240) * m w)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    continuousOn_const.sub (continuousOn_const.mul hm_cont)
  refine hcont_rhs.congr fun w hw ↦ ?_
  have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
  exact twoOpt_insepValue_eq hw1

/-- Symmetry of the SVM inseparability objective under `swapXY`. -/
private lemma twoOpt_insepValue_swapXY {w : EuclideanSpace ℝ (Fin 3)} (hw1 : ‖w‖ = 1) :
    insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ (swapXY w) =
      insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ w := by
  have hw1' : ‖swapXY w‖ = 1 := by rw [swapXY.norm_map]; exact hw1
  rw [twoOpt_insepValue_eq hw1', twoOpt_insepValue_eq hw1]
  congr 3
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨swapXY u, swapXY_mem_K_iff.mpr hu, ?_⟩
    have h1 : ‖projAlong w (swapXY u)‖ = ‖projAlong (swapXY w) u‖ := by
      calc ‖projAlong w (swapXY u)‖
          = ‖swapXY (projAlong w (swapXY u))‖ := (swapXY.norm_map _).symm
        _ = ‖projAlong (swapXY w) (swapXY (swapXY u))‖ := by rw [swapXY_projAlong]
        _ = ‖projAlong (swapXY w) u‖ := by rw [swapXY_involutive]
    dsimp only
    rw [h1]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨swapXY u, swapXY_mem_K_iff.mpr hu, ?_⟩
    dsimp only
    rw [swapXY_projAlong, swapXY.norm_map]

/-- Valley lower bound on `sInf ‖projAlong w u‖^2` along `w_2 = 0`. -/
private lemma twoOpt_valley_z0 {w : EuclideanSpace ℝ (Fin 3)} (hw2 : w.ofLp 2 = 0) :
    89 / 4 ≤ sInf ((fun u ↦ ‖projAlong w u‖ ^ 2) '' twoOptK) := by
  refine le_csInf (twoOptK_nonempty.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hz : (projAlong w u).ofLp 2 = 8 := by
    rw [projAlong_eq]
    change u.ofLp 2 - inner ℝ w u * w.ofLp 2 = 8
    rw [hw2, hu.2.2.2.2, mul_zero, sub_zero]
  have hsq : (projAlong w u).ofLp 2 ^ 2 ≤ ‖projAlong w u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((projAlong w u).ofLp 0), sq_nonneg ((projAlong w u).ofLp 1)]
  rw [hz] at hsq
  linarith

/-- Valley lower bound on `sInf ‖projAlong w u‖^2` along the symmetry wall `w_0 = w_1`, `w_2 > 0`
inside `twoOptDomain`. -/
private lemma twoOpt_valley_diag {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ twoOptDomain)
    (heq : w.ofLp 0 = w.ofLp 1) (hz : 0 < w.ofLp 2) :
    89 / 4 ≤ sInf ((fun u ↦ ‖projAlong w u‖ ^ 2) '' twoOptK) := by
  let x : ℝ := w.ofLp 0 / w.ofLp 2
  have hw0 : w.ofLp 0 = x * w.ofLp 2 := by dsimp [x]; field_simp [hz.ne']
  have hw1 : w.ofLp 1 = x * w.ofLp 2 := by rw [← heq, hw0]
  -- Step 1: Show 9/10 ≤ x from weak linear separability of a_2
  have hx_ge : 9 / 10 ≤ x := by
    obtain ⟨v, c, hv_orth, hv1, hN, hP⟩ :=
      linearlySeparableIn_iff.mp ((isWeaklySeparabilityPreserving_iff.mp hw.2).2 1 (by decide))
    have hvw : inner ℝ v w = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
    have hv_rel : v.ofLp 2 = -x * (v.ofLp 0 + v.ofLp 1) := by
      have hdot : v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1 + v.ofLp 2 * w.ofLp 2 = 0 := by
        have h := hvw
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
        simp only [star_trivial] at h
        linarith
      rw [hw0, hw1] at hdot
      have : (v.ofLp 2 + x * (v.ofLp 0 + v.ofLp 1)) * w.ofLp 2 = 0 := by linarith
      have h0 := (mul_eq_zero.mp this).resolve_right hz.ne'
      linarith
    have heval : ∀ i : Fin 9,
        inner ℝ v (projAlong w (twoOptPt i)) =
          v.ofLp 0 * (twoOptPt i).ofLp 0 + v.ofLp 1 * (twoOptPt i).ofLp 1 +
            v.ofLp 2 * (twoOptPt i).ofLp 2 := by
      intro i
      rw [inner_projAlong_of_inner_eq_zero hvw (twoOptPt i),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial]
      ring
    have hmemP : ∀ i : Fin 9, i.1 < 4 → twoOptPt i ∈ posSet (range twoOptPt) (twoOptProp 1) := by
      intro i hi
      rw [mem_posSet]; refine ⟨⟨i, rfl⟩, ?_⟩
      fin_cases i <;> dsimp only at hi <;> first | omega | norm_num [twoOptProp, twoOptPt]
    have hmemN : ∀ i : Fin 9, 4 ≤ i.1 → twoOptPt i ∈ negSet (range twoOptPt) (twoOptProp 1) := by
      intro i hi
      rw [mem_negSet]; refine ⟨⟨i, rfl⟩, ?_⟩
      fin_cases i <;> dsimp only at hi <;> first | omega | norm_num [twoOptProp, twoOptPt]
    have hp0 := hP _ ⟨twoOptPt 0, hmemP 0 (by decide), rfl⟩
    have hp1 := hP _ ⟨twoOptPt 1, hmemP 1 (by decide), rfl⟩
    have hp2 := hP _ ⟨twoOptPt 2, hmemP 2 (by decide), rfl⟩
    have hp3 := hP _ ⟨twoOptPt 3, hmemP 3 (by decide), rfl⟩
    have hp4 := hN _ ⟨twoOptPt 4, hmemN 4 (by decide), rfl⟩
    have hp5 := hN _ ⟨twoOptPt 5, hmemN 5 (by decide), rfl⟩
    have hp6 := hN _ ⟨twoOptPt 6, hmemN 6 (by decide), rfl⟩
    have hp7 := hN _ ⟨twoOptPt 7, hmemN 7 (by decide), rfl⟩
    rw [heval] at hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
    simp only [twoOptPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hv_rel] at hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
    let s : ℝ := v.ofLp 0 + v.ofLp 1
    have hs_le : s ≤ 0 := by dsimp [s]; linarith
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hv01 : v.ofLp 0 = -v.ofLp 1 := by dsimp [s] at hs0; linarith
      have hv20 : v.ofLp 2 = 0 := by rw [hv_rel, show v.ofLp 0 + v.ofLp 1 = 0 from hs0, mul_zero]
      have h10 : v.ofLp 1 = 0 := by linarith
      have h00 : v.ofLp 0 = 0 := by linarith
      have hv0 : v = 0 := by
        ext i; fin_cases i <;> simp [h00, h10, hv20]
      rw [hv0, norm_zero] at hv1
      norm_num at hv1
    have hs_neg : s < 0 := lt_of_le_of_ne hs_le hs_ne
    have hprod : (2 * x - 9 / 5) * s ≤ 0 := by dsimp [s]; linarith
    have hge0 : 0 ≤ 2 * x - 9 / 5 := nonneg_of_mul_nonpos_left hprod hs_neg
    linarith
  -- Step 2: Cauchy-Schwarz against n = (1, 1, -2x) ⊥ w
  let n : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -2 * x]
  have hnw : inner ℝ n w = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hw0, hw1]; ring
  have hn_sq : ‖n‖ ^ 2 = 2 + 4 * x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, n, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine le_csInf (twoOptK_nonempty.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hnu : inner ℝ n u = u.ofLp 0 + u.ofLp 1 - 16 * x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hu.2.2.2.2]; ring
  have hlb : 16 * x - 18 / 5 ≤ -inner ℝ n u := by
    rcases hu with ⟨_, h0u, _, h1u, _⟩
    linarith
  have hcs : -inner ℝ n u ≤ ‖n‖ * ‖projAlong w u‖ := by
    have h1 : -inner ℝ n u = inner ℝ (-n) (projAlong w u) := by
      rw [inner_neg_left, inner_projAlong_of_inner_eq_zero hnw u]
    rw [h1]
    simpa [norm_neg] using real_inner_le_norm (-n) (projAlong w u)
  have hsq_cs : (16 * x - 18 / 5) ^ 2 ≤ (2 + 4 * x ^ 2) * ‖projAlong w u‖ ^ 2 := by
    have hpos : 0 ≤ 16 * x - 18 / 5 := by linarith
    have h1 : (16 * x - 18 / 5) ^ 2 ≤ (‖n‖ * ‖projAlong w u‖) ^ 2 :=
      pow_le_pow_left₀ hpos (hlb.trans hcs) 2
    rw [mul_pow, hn_sq] at h1
    exact h1
  have hpoly : (2 + 4 * x ^ 2) * (89 / 4) ≤ (16 * x - 18 / 5) ^ 2 := by
    nlinarith [sq_nonneg (x - 9 / 10)]
  have hpos_den : 0 < 2 + 4 * x ^ 2 := by positivity
  nlinarith

/-- Witness point `w₀ = ‖v₀‖⁻¹ • v₀` with `v₀ = (2/5, 24/25, 1)` strictly inside the
separability-preserving wing `w_2 > 0 ∧ w_0 < w_1`, achieving `f(w₀) > 8/9 - (89/4) / 3240`. -/
private lemma twoOpt_exists_strict_witness :
    ∃ w₀ : EuclideanSpace ℝ (Fin 3),
      w₀ ∈ Metric.sphere 0 1 ∧
      IsSeparabilityPreserving (range twoOptPt) twoOptProp w₀ ∧
      0 < w₀.ofLp 2 ∧ w₀.ofLp 0 < w₀.ofLp 1 ∧
      8 / 9 - (1 / 3240) * (89 / 4) <
        insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ w₀ := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 / 5, 24 / 25, 1]
  have hv₀_sq : ‖v₀‖ ^ 2 = 1301 / 625 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num [v₀]
  have hv₀_pos : 0 < ‖v₀‖ := by
    have : 0 < ‖v₀‖ ^ 2 := by rw [hv₀_sq]; norm_num
    nlinarith [norm_nonneg v₀]
  let w₀ : EuclideanSpace ℝ (Fin 3) := ‖v₀‖⁻¹ • v₀
  have hw₀1 : ‖w₀‖ = 1 := by
    dsimp [w₀]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv₀_pos.ne']
  have hw₀_sep : IsSeparabilityPreserving (range twoOptPt) twoOptProp w₀ := by
    rw [isSeparabilityPreserving_iff]
    refine ⟨hw₀1, fun i hi ↦ ?_⟩
    have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
    subst hi1
    let vSep0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -9, 226 / 25]
    have hvSep0_ne : vSep0 ≠ 0 := by
      intro h0
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h0
      norm_num [vSep0] at this
    have hvSep0_pos : 0 < ‖vSep0‖ := norm_pos_iff.mpr hvSep0_ne
    let vSep : EuclideanSpace ℝ (Fin 3) := ‖vSep0‖⁻¹ • vSep0
    have hvSep1 : ‖vSep‖ = 1 := by
      dsimp [vSep]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvSep0_pos.ne']
    have hvSep_orth : inner ℝ w₀ vSep = 0 := by
      dsimp [w₀, vSep]
      rw [real_inner_smul_left, real_inner_smul_right]
      have hdot : inner ℝ v₀ vSep0 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        norm_num [v₀, vSep0]
      rw [hdot, mul_zero, mul_zero]
    have hvSep_orth' : inner ℝ vSep w₀ = 0 := by rw [real_inner_comm]; exact hvSep_orth
    rw [strictlyLinearlySeparableIn_iff]
    refine ⟨vSep, ‖vSep0‖⁻¹, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hvSep_orth,
      hvSep1, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases mem_negSet.mp hp with ⟨⟨j, rfl⟩, hjF⟩
      rw [inner_projAlong_of_inner_eq_zero hvSep_orth']
      dsimp [vSep]
      rw [real_inner_smul_left]
      have hlt : inner ℝ vSep0 (twoOptPt j) < 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        fin_cases j <;> simp only [twoOptProp, twoOptPt, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hjF ⊢ <;>
          norm_num [vSep0] at hjF <;> norm_num [vSep0]
      have hinv_pos : 0 < ‖vSep0‖⁻¹ := inv_pos.mpr hvSep0_pos
      nlinarith
    · rintro _ ⟨p, hp, rfl⟩
      rcases mem_posSet.mp hp with ⟨⟨j, rfl⟩, hjT⟩
      rw [inner_projAlong_of_inner_eq_zero hvSep_orth']
      dsimp [vSep]
      rw [real_inner_smul_left]
      have hgt : 1 < inner ℝ vSep0 (twoOptPt j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        fin_cases j <;> simp only [twoOptProp, twoOptPt, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hjT ⊢ <;>
          norm_num [vSep0] at hjT <;> norm_num [vSep0]
      have hinv_pos : 0 < ‖vSep0‖⁻¹ := inv_pos.mpr hvSep0_pos
      nlinarith
  have hw₀_2 : 0 < w₀.ofLp 2 := by
    change 0 < ‖v₀‖⁻¹ * v₀.ofLp 2
    have hv₀2 : v₀.ofLp 2 = 1 := by norm_num [v₀]
    rw [hv₀2, mul_one]; exact inv_pos.mpr hv₀_pos
  have hw₀_01 : w₀.ofLp 0 < w₀.ofLp 1 := by
    change ‖v₀‖⁻¹ * v₀.ofLp 0 < ‖v₀‖⁻¹ * v₀.ofLp 1
    have hlt : v₀.ofLp 0 < v₀.ofLp 1 := by norm_num [v₀]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hv₀_pos)
  have hval_gt : 8 / 9 - (1 / 3240) * (89 / 4) <
      insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ w₀ := by
    rw [twoOpt_insepValue_eq hw₀1]
    have hu0 : ‖projAlong w₀ (twoOptC 0)‖ ^ 2 < 89 / 4 := by
      rw [norm_projAlong_sq hw₀1 (twoOptC 0)]
      have hc0_sq : ‖twoOptC 0‖ ^ 2 = 1762 / 25 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        norm_num [twoOptC]
      have hdot : inner ℝ v₀ (twoOptC 0) = 1306 / 125 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        norm_num [v₀, twoOptC]
      have hdot_w : inner ℝ w₀ (twoOptC 0) ^ 2 = (1306 / 125) ^ 2 / (1301 / 625) := by
        dsimp [w₀]
        rw [real_inner_smul_left, mul_pow, inv_pow, hv₀_sq, hdot]
        ring
      rw [hc0_sq, hdot_w]
      norm_num
    have hsInf_le : sInf ((fun u ↦ ‖projAlong w₀ u‖ ^ 2) '' twoOptK) ≤
        ‖projAlong w₀ (twoOptC 0)‖ ^ 2 :=
      csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact sq_nonneg _⟩ ⟨twoOptC 0, twoOptC_mem_K 0, rfl⟩
    linarith
  exact ⟨w₀, by simpa [Metric.mem_sphere] using hw₀1, hw₀_sep, hw₀_2, hw₀_01, hval_gt⟩

/-- **Theorem 4** (`thm:two_local_optima`, `main.tex:381-394`): there exists a 9-point
configuration `p : Fin 9 → ℝ^3` with `2` strictly linearly separable properties `a_1, a_2` and
SVM regularization `lam = 10 > 0` such that the soft-margin SVM inseparability objective
`f(w) = inf_{v ∈ ℝ^3} g_svm(π_w(P), v) = insepValue (svmOverlap lam p (a 0 ∘ p)) Set.univ w` has
two distinct local maxima `w₁, w₂` (`w₁ ≠ w₂` and `w₁ ≠ -w₂`) on the closed
weakly-separability-preserving feasible domain
`D̄ = {w ∈ S^2 | IsWeaklySeparabilityPreserving (range p) a w}`, separated by a strict
mountain-pass valley (`HasTwoMountainPassLocalMax f D̄`), and likewise exhibits strict
mountain-pass separation on the strictly separability-preserving interior
`D = {w ∈ S^2 | IsSeparabilityPreserving (range p) a w}`. -/
theorem thm_two_local_optima :
    ∃ (p : Fin 9 → EuclideanSpace ℝ (Fin 3))
      (a : Fin 2 → EuclideanSpace ℝ (Fin 3) → Bool)
      (lam : ℝ),
      Function.Injective p ∧ 0 < lam ∧
      (∀ i : Fin 2, StrictlyLinearlySeparable (negSet (range p) (a i)) (posSet (range p) (a i))) ∧
      let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun w ↦ sInf (range (svmOverlap lam (projAlong w ∘ p) (a 0 ∘ p)))
      let Dbar : Set (EuclideanSpace ℝ (Fin 3)) :=
        {w ∈ Metric.sphere 0 1 | IsWeaklySeparabilityPreserving (range p) a w}
      let Dstrict : Set (EuclideanSpace ℝ (Fin 3)) :=
        {w ∈ Metric.sphere 0 1 | IsSeparabilityPreserving (range p) a w}
      (∃ w₁ ∈ Dbar, ∃ w₂ ∈ Dbar, w₁ ≠ w₂ ∧ w₁ ≠ -w₂ ∧
        IsLocalMaxOn f Dbar w₁ ∧ IsLocalMaxOn f Dbar w₂) ∧
      HasTwoMountainPassLocalMax f Dbar ∧
      HasTwoMountainPassLocalMax f Dstrict := by
  refine ⟨twoOptPt, twoOptProp, 10, twoOptPt_injective, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    · rw [strictlyLinearlySeparable_iff]
      refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 2, 0,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2, ?_, ?_⟩
      · rintro p hp
        rcases mem_negSet.mp hp with ⟨⟨j, rfl⟩, hj⟩
        rw [EuclideanSpace.basisFun_inner]
        fin_cases j <;> norm_num [twoOptProp, twoOptPt] at hj <;> norm_num [twoOptPt]
      · rintro p hp
        rcases mem_posSet.mp hp with ⟨⟨j, rfl⟩, hj⟩
        rw [EuclideanSpace.basisFun_inner]
        fin_cases j <;> norm_num [twoOptProp, twoOptPt] at hj <;> norm_num [twoOptPt]
    · let n0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -1, 10]
      have hn0_pos : 0 < ‖n0‖ := norm_pos_iff.mpr fun h0 ↦ by
        have := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h0
        norm_num [n0] at this
      rw [strictlyLinearlySeparable_iff]
      refine ⟨‖n0‖⁻¹ • n0, (41 / 5) * ‖n0‖⁻¹, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0_pos.ne']
      · rintro p hp
        rcases mem_negSet.mp hp with ⟨⟨j, rfl⟩, hj⟩
        rw [real_inner_smul_left]
        have hlt : inner ℝ n0 (twoOptPt j) < 41 / 5 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          fin_cases j <;> norm_num [twoOptProp, twoOptPt] at hj <;> norm_num [twoOptPt, n0]
        have hinv : 0 < ‖n0‖⁻¹ := inv_pos.mpr hn0_pos
        nlinarith
      · rintro p hp
        rcases mem_posSet.mp hp with ⟨⟨j, rfl⟩, hj⟩
        rw [real_inner_smul_left]
        have hgt : 41 / 5 < inner ℝ n0 (twoOptPt j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          fin_cases j <;> norm_num [twoOptProp, twoOptPt] at hj <;> norm_num [twoOptPt, n0]
        have hinv : 0 < ‖n0‖⁻¹ := inv_pos.mpr hn0_pos
        nlinarith
  · dsimp only
    let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
      insepValue (svmOverlap 10 twoOptPt (twoOptProp 0 ∘ twoOptPt)) Set.univ
    let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun w ↦ sInf (range (svmOverlap 10 (projAlong w ∘ twoOptPt) (twoOptProp 0 ∘ twoOptPt)))
    have hf_eq_g : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f w = g w := fun w hw ↦
      lem_projectionable_svm (by norm_num) twoOptPt (twoOptProp 0 ∘ twoOptPt)
        (by simpa [Metric.mem_sphere] using hw)
    have hDstrict_sub : {w ∈ Metric.sphere 0 1 |
          IsSeparabilityPreserving (range twoOptPt) twoOptProp w} ⊆ twoOptDomain := by
      intro w ⟨hwS, hsp⟩
      rcases isSeparabilityPreserving_iff.mp hsp with ⟨hw1, hsep⟩
      refine ⟨hwS, isWeaklySeparabilityPreserving_iff.mpr ⟨hw1, fun i hi ↦ ?_⟩⟩
      obtain ⟨v, c, hv_orth, hv1, hN, hP⟩ := strictlyLinearlySeparableIn_iff.mp (hsep i hi)
      exact linearlySeparableIn_iff.mpr ⟨v, c, hv_orth, hv1,
        fun x hx ↦ (hN x hx).le, fun x hx ↦ (hP x hx).le⟩
    -- Obtain strict witness w₀ in wing U_+ = {w | 0 < w.2 ∧ w.0 < w.1}
    obtain ⟨w₀, hw₀S, hw₀_strict, hw₀_2, hw₀_01, hw₀_val⟩ := twoOpt_exists_strict_witness
    have hw₀_D : w₀ ∈ twoOptDomain := hDstrict_sub ⟨hw₀S, hw₀_strict⟩
    -- Compact closed wing K_+ = {w ∈ twoOptDomain | 0 ≤ w.2 ∧ w.0 ≤ w.1}
    let Kpos : Set (EuclideanSpace ℝ (Fin 3)) :=
      {w ∈ twoOptDomain | 0 ≤ w.ofLp 2 ∧ w.ofLp 0 ≤ w.ofLp 1}
    have hKpos_compact : IsCompact Kpos := by
      have h0 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) :=
        PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) :=
        PiLp.continuous_apply 2 _ 1
      have h2 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) :=
        PiLp.continuous_apply 2 _ 2
      have hcl : IsClosed Kpos := by
        have heq : Kpos = twoOptDomain ∩ ({w | 0 ≤ w.ofLp 2} ∩ {w | w.ofLp 0 ≤ w.ofLp 1}) := by
          ext w; simp only [Kpos, Set.mem_inter_iff, mem_ofPred_eq]
        rw [heq]
        exact twoOptDomain_isClosed.inter
          ((isClosed_le continuous_const h2).inter (isClosed_le h0 h1))
      exact IsCompact.of_isClosed_subset twoOptDomain_isCompact hcl (fun _ hw ↦ hw.1)
    have hKpos_ne : Kpos.Nonempty := ⟨w₀, hw₀_D, hw₀_2.le, hw₀_01.le⟩
    obtain ⟨w₁, hw₁_K, hw₁_max⟩ :=
      hKpos_compact.exists_isMaxOn hKpos_ne
        (twoOpt_insepValue_continuousOn.mono fun _ hw ↦ hw.1.1)
    have hw₁_val : 8 / 9 - (1 / 3240) * (89 / 4) < g w₁ :=
      lt_of_lt_of_le hw₀_val (hw₁_max ⟨hw₀_D, hw₀_2.le, hw₀_01.le⟩)
    -- Valley bound for any w ∈ twoOptDomain on the separating wall w.2 = 0 ∨ w.0 = w.1
    have hwall_le : ∀ w ∈ twoOptDomain, w.ofLp 2 = 0 ∨ w.ofLp 0 = w.ofLp 1 →
        g w ≤ 8 / 9 - (1 / 3240) * (89 / 4) := by
      intro w hw hwall
      have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw.1
      rcases hwall with hz0 | h01
      · have hle := twoOpt_valley_z0 hz0
        dsimp [g]; rw [twoOpt_insepValue_eq hw1]; linarith
      · rcases lt_trichotomy (w.ofLp 2) 0 with hneg | hz0 | hpos
        · have hwneg : -w ∈ twoOptDomain := twoOptDomain_neg hw
          have hneg1 : ‖-w‖ = 1 := by rw [norm_neg]; exact hw1
          have hle := twoOpt_valley_diag hwneg (by simp [h01]) (by simp; linarith)
          have hg_neg : g w = g (-w) := by
            dsimp [g]; rw [insepValue_eq, insepValue_eq]
            congr 2; ext v; simp [inner_neg_right]
          rw [hg_neg]; dsimp [g]; rw [twoOpt_insepValue_eq hneg1]; linarith
        · have hle := twoOpt_valley_z0 hz0
          dsimp [g]; rw [twoOpt_insepValue_eq hw1]; linarith
        · have hle := twoOpt_valley_diag hw h01 hpos
          dsimp [g]; rw [twoOpt_insepValue_eq hw1]; linarith
    have hw₁_2 : 0 < w₁.ofLp 2 := by
      rcases eq_or_lt_of_le hw₁_K.2.1 with h0 | hpos
      · exact absurd (hwall_le w₁ hw₁_K.1 (Or.inl h0.symm)) (not_le.mpr hw₁_val)
      · exact hpos
    have hw₁_01 : w₁.ofLp 0 < w₁.ofLp 1 := by
      rcases eq_or_lt_of_le hw₁_K.2.2 with h01 | hlt
      · exact absurd (hwall_le w₁ hw₁_K.1 (Or.inr h01)) (not_le.mpr hw₁_val)
      · exact hlt
    let w₂ : EuclideanSpace ℝ (Fin 3) := swapXY w₁
    have hw₂_D : w₂ ∈ twoOptDomain := twoOptDomain_swapXY hw₁_K.1
    have hw₁_1 : ‖w₁‖ = 1 := by simpa [Metric.mem_sphere] using hw₁_K.1.1
    have hg_w₂ : g w₂ = g w₁ := twoOpt_insepValue_swapXY hw₁_1
    have hw_ne : w₁ ≠ w₂ := by
      intro h
      have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h
      change w₁.ofLp 0 = w₁.ofLp 1 at h0
      linarith
    have hw_neg : w₁ ≠ -w₂ := by
      intro h
      have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) h
      change w₁.ofLp 2 = -w₁.ofLp 2 at h2
      linarith
    -- Local maximality of w₁ on twoOptDomain
    have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 3) | 0 < w.ofLp 2 ∧ w.ofLp 0 < w.ofLp 1} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1))
    have hw₁_loc : IsLocalMaxOn f twoOptDomain w₁ := by
      change ∀ᶠ y in 𝓝[twoOptDomain] w₁, f y ≤ f w₁
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hU_open.mem_nhds ⟨hw₁_2, hw₁_01⟩] with y hy hyD
      rw [hf_eq_g y hyD.1, hf_eq_g w₁ hw₁_K.1.1]
      exact hw₁_max ⟨hyD, hy.1.le, hy.2.le⟩
    have hw₂_loc : IsLocalMaxOn f twoOptDomain w₂ := by
      change ∀ᶠ y in 𝓝[twoOptDomain] w₂, f y ≤ f w₂
      rw [eventually_nhdsWithin_iff]
      have hU2_open : IsOpen {w : EuclideanSpace ℝ (Fin 3) | 0 < w.ofLp 2 ∧ w.ofLp 1 < w.ofLp 0} :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 0))
      have hw₂_mem : w₂ ∈ {w : EuclideanSpace ℝ (Fin 3) | 0 < w.ofLp 2 ∧ w.ofLp 1 < w.ofLp 0} :=
        ⟨hw₁_2, hw₁_01⟩
      filter_upwards [hU2_open.mem_nhds hw₂_mem] with y hy hyD
      have hsy_K : swapXY y ∈ Kpos :=
        ⟨twoOptDomain_swapXY hyD, hy.1.le, hy.2.le⟩
      have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hyD.1
      rw [hf_eq_g y hyD.1, hf_eq_g w₂ hw₂_D.1, hg_w₂]
      dsimp [g]
      rw [← twoOpt_insepValue_swapXY hy1]
      exact hw₁_max hsy_K
    -- Reusable IVT mountain-pass valley lemma for any two symmetric wing points u₁, swapXY u₁
    have hmp_helper : ∀ (D : Set (EuclideanSpace ℝ (Fin 3))) (u₁ : EuclideanSpace ℝ (Fin 3)),
        D ⊆ twoOptDomain → u₁ ∈ D → swapXY u₁ ∈ D →
        0 < u₁.ofLp 2 → u₁.ofLp 0 < u₁.ofLp 1 →
        8 / 9 - (1 / 3240) * (89 / 4) < g u₁ →
        HasTwoMountainPassLocalMax f D := by
      intro D u₁ hDsub hu₁D hsu₁D hu₁_2 hu₁_01 hu₁_val
      have hu₁1 : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere] using (hDsub hu₁D).1
      rw [hasTwoMountainPassLocalMax_iff]
      refine ⟨u₁, hu₁D, swapXY u₁, hsu₁D, ?_, ?_, ?_⟩
      · intro h
        have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h
        change u₁.ofLp 0 = u₁.ofLp 1 at h0; linarith
      · intro h
        have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) h
        change u₁.ofLp 2 = -u₁.ofLp 2 at h2; linarith
      · intro γ hγ_cont hγD hγ0 hγ1
        let φ : Icc (0 : ℝ) 1 → ℝ := fun t ↦ (γ t).ofLp 2 * ((γ t).ofLp 1 - (γ t).ofLp 0)
        have hφ_cont : Continuous φ :=
          ((PiLp.continuous_apply 2 _ 2).comp hγ_cont).mul
            (((PiLp.continuous_apply 2 _ 1).comp hγ_cont).sub
              ((PiLp.continuous_apply 2 _ 0).comp hγ_cont))
        have hφ0 : 0 < φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
          change 0 < (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 2 *
            ((γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 1 -
              (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0)
          rw [hγ0]; exact mul_pos hu₁_2 (by linarith)
        have hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ < 0 := by
          change (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).ofLp 2 *
            ((γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).ofLp 1 -
              (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).ofLp 0) < 0
          rcases hγ1 with h1 | h1
          · rw [h1]
            change u₁.ofLp 2 * (u₁.ofLp 0 - u₁.ofLp 1) < 0
            exact mul_neg_of_pos_of_neg hu₁_2 (by linarith)
          · rw [h1]
            change (-u₁.ofLp 2) * (-u₁.ofLp 0 - -u₁.ofLp 1) < 0
            nlinarith
        have h0_mem : (0 : ℝ) ∈ φ '' (Set.univ : Set (Icc (0 : ℝ) 1)) := by
          have himg : IsPreconnected (φ '' (Set.univ : Set (Icc (0 : ℝ) 1))) :=
            isPreconnected_univ.image φ hφ_cont.continuousOn
          exact himg.Icc_subset ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, trivial, rfl⟩
            ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial, rfl⟩ ⟨hφ1.le, hφ0.le⟩
        obtain ⟨t, _, hφt⟩ := h0_mem
        refine ⟨t, ?_⟩
        have hwall : (γ t).ofLp 2 = 0 ∨ (γ t).ofLp 0 = (γ t).ofLp 1 := by
          rcases mul_eq_zero.mp hφt with hz | hsub
          · exact Or.inl hz
          · exact Or.inr (sub_eq_zero.mp hsub).symm
        have hgt_le : g (γ t) ≤ 8 / 9 - (1 / 3240) * (89 / 4) :=
          hwall_le (γ t) (hDsub (hγD t)) hwall
        have hft : f (γ t) = g (γ t) := hf_eq_g (γ t) (hDsub (hγD t)).1
        have hfu₁ : f u₁ = g u₁ := hf_eq_g u₁ (hDsub hu₁D).1
        have hfsu₁ : f (swapXY u₁) = g u₁ := by
          rw [hf_eq_g (swapXY u₁) (hDsub hsu₁D).1]
          exact twoOpt_insepValue_swapXY hu₁1
        rw [hft, hfu₁, hfsu₁, min_self]
        exact lt_of_le_of_lt hgt_le hu₁_val
    -- Also show swapXY w₀ ∈ Dstrict
    have hsw₀_strict : swapXY w₀ ∈ {w ∈ Metric.sphere 0 1 |
        IsSeparabilityPreserving (range twoOptPt) twoOptProp w} := by
      have hw₀1 : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere] using hw₀S
      refine ⟨by rw [Metric.mem_sphere, dist_zero_right, swapXY.norm_map]; exact hw₀1,
        isSeparabilityPreserving_iff.mpr ⟨by rw [swapXY.norm_map]; exact hw₀1, fun i hi ↦ ?_⟩⟩
      obtain ⟨v, c, hv_orth, hv1, hN, hP⟩ :=
        strictlyLinearlySeparableIn_iff.mp ((isSeparabilityPreserving_iff.mp hw₀_strict).2 i hi)
      rw [strictlyLinearlySeparableIn_iff]
      refine ⟨swapXY v, c, ?_, by rw [swapXY.norm_map]; exact hv1, ?_, ?_⟩
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, swapXY_inner]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
      · rintro _ ⟨p, hp, rfl⟩
        rcases mem_negSet.mp hp with ⟨hpR, hpF⟩
        have hsp : swapXY p ∈ negSet (range twoOptPt) (twoOptProp i) := by
          rw [mem_negSet]
          exact ⟨by rw [← swapXY_range_twoOptPt]; exact ⟨p, hpR, rfl⟩,
            by rwa [swapXY_twoOptProp]⟩
        have hlt := hN (projAlong w₀ (swapXY p)) ⟨swapXY p, hsp, rfl⟩
        have heq : inner ℝ (swapXY v) (projAlong (swapXY w₀) p) =
            inner ℝ v (projAlong w₀ (swapXY p)) := by
          calc inner ℝ (swapXY v) (projAlong (swapXY w₀) p)
              = inner ℝ (swapXY v) (projAlong (swapXY w₀) (swapXY (swapXY p))) := by
                rw [swapXY_involutive]
            _ = inner ℝ (swapXY v) (swapXY (projAlong w₀ (swapXY p))) := by rw [swapXY_projAlong]
            _ = inner ℝ v (projAlong w₀ (swapXY p)) := swapXY_inner _ _
        rwa [heq]
      · rintro _ ⟨p, hp, rfl⟩
        rcases mem_posSet.mp hp with ⟨hpR, hpT⟩
        have hsp : swapXY p ∈ posSet (range twoOptPt) (twoOptProp i) := by
          rw [mem_posSet]
          exact ⟨by rw [← swapXY_range_twoOptPt]; exact ⟨p, hpR, rfl⟩,
            by rwa [swapXY_twoOptProp]⟩
        have hgt := hP (projAlong w₀ (swapXY p)) ⟨swapXY p, hsp, rfl⟩
        have heq : inner ℝ (swapXY v) (projAlong (swapXY w₀) p) =
            inner ℝ v (projAlong w₀ (swapXY p)) := by
          calc inner ℝ (swapXY v) (projAlong (swapXY w₀) p)
              = inner ℝ (swapXY v) (projAlong (swapXY w₀) (swapXY (swapXY p))) := by
                rw [swapXY_involutive]
            _ = inner ℝ (swapXY v) (swapXY (projAlong w₀ (swapXY p))) := by rw [swapXY_projAlong]
            _ = inner ℝ v (projAlong w₀ (swapXY p)) := swapXY_inner _ _
        rwa [heq]
    exact ⟨⟨w₁, hw₁_K.1, w₂, hw₂_D, hw_ne, hw_neg, hw₁_loc, hw₂_loc⟩,
      hmp_helper twoOptDomain w₁ Subset.rfl hw₁_K.1 hw₂_D hw₁_2 hw₁_01 hw₁_val,
      hmp_helper _ w₀ hDstrict_sub ⟨hw₀S, hw₀_strict⟩ hsw₀_strict hw₀_2 hw₀_01 hw₀_val⟩

end TwoLocalOptima

section NonVacuity

/-- Joint non-vacuity witness for **Theorem 2** (`thm_linsep`): four points `(±1, ±1) ∈ ℝ^2` with
two strictly linearly separable properties using all `2^2 = 4` labels. -/
theorem nonvacuity_thm_linsep :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2)))
      (a : Fin 2 → EuclideanSpace ℝ (Fin 2) → Bool)
      (H : Fin 2 → Hyperplane 2),
      P.Finite ∧
      (∀ i : Fin 2, (H i).StrictlySeparates (negSet P (a i)) (posSet P (a i))) ∧
      UsesAllLabels P a ∧
      ∃ w : EuclideanSpace ℝ (Fin 2),
        IsSeparationPreserving H w ∧
        ¬ StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ
          (projAlong w '' negSet P (a 0)) (projAlong w '' posSet P (a 0)) ∧
        ¬ StrictlyLinearlySeparable
          (projAlong w '' negSet P (a 0)) (projAlong w '' posSet P (a 0)) := by
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![-1, 1],
      WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![1, 1]]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) → Bool := fun i x ↦ decide (0 < x.ofLp i)
  let H : Fin 2 → Hyperplane 2 := fun i ↦
    ⟨EuclideanSpace.basisFun (Fin 2) ℝ i, 0,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i⟩
  have hfin : (range pts).Finite := Set.finite_range pts
  have hH : ∀ i : Fin 2, (H i).StrictlySeparates (negSet (range pts) (a i))
      (posSet (range pts) (a i)) := by
    intro i
    rw [Hyperplane.strictlySeparates_iff]
    refine ⟨?_, ?_⟩
    · rintro p hp
      rcases mem_negSet.mp hp with ⟨⟨j, rfl⟩, hj⟩
      simp only [H, EuclideanSpace.basisFun_inner]
      fin_cases i <;> fin_cases j <;> norm_num [pts, a] at hj <;> norm_num [pts]
    · rintro q hq
      rcases mem_posSet.mp hq with ⟨⟨j, rfl⟩, hj⟩
      simp only [H, EuclideanSpace.basisFun_inner]
      fin_cases i <;> fin_cases j <;> norm_num [pts, a] at hj <;> norm_num [pts]
  have hall : UsesAllLabels (range pts) a := by
    rw [usesAllLabels_iff]
    intro σ
    cases h0 : σ 0 <;> cases h1 : σ 1
    · refine ⟨pts 0, ⟨0, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [pts, a, h0, h1]
    · refine ⟨pts 1, ⟨1, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [pts, a, h0, h1]
    · refine ⟨pts 2, ⟨2, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [pts, a, h0, h1]
    · refine ⟨pts 3, ⟨3, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [pts, a, h0, h1]
  exact ⟨range pts, a, H, hfin, hH, hall, thm_linsep (by omega) hfin hH hall⟩

/-- Joint non-vacuity witness for **Theorem 3** (`thm_helly`) and **Corollary 1** (`cor_one_infty`):
a non-degenerate `d = 3, k = 2` instance with `F = IsOneInftySeparable`. -/
theorem nonvacuity_cor_one_infty :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : Fin 2 → EuclideanSpace ℝ (Fin 3) → Bool)
      (H : Fin 2 → Hyperplane 3),
      LinearIndependent ℝ (fun i : {i : Fin 2 // i.1 ≠ 0} ↦ (H i.1).normal) ∧
      ((∃ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin 3)),
        r ≤ min 2 (3 - 2 + 1) ∧
        IsMultiSeparationPreserving H w ∧
        ¬ IsOneInftySeparable (projAlongFamily w '' negSet (P : Set _) (a 0))
            (projAlongFamily w '' posSet (P : Set _) (a 0))) ∨
      (∀ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin 3)),
        IsMultiSeparationPreserving H w →
        IsOneInftySeparable (projAlongFamily w '' negSet (P : Set _) (a 0))
          (projAlongFamily w '' posSet (P : Set _) (a 0)))) := by
  let P : Finset (EuclideanSpace ℝ (Fin 3)) :=
    {WithLp.toLp 2 ![-1, -1, 0], WithLp.toLp 2 ![1, -1, 0],
     WithLp.toLp 2 ![-1, 1, 0], WithLp.toLp 2 ![1, 1, 0]}
  let a : Fin 2 → EuclideanSpace ℝ (Fin 3) → Bool := fun i x ↦ decide (0 < x.ofLp ⟨i.1, by omega⟩)
  let H : Fin 2 → Hyperplane 3 := fun i ↦
    ⟨EuclideanSpace.basisFun (Fin 3) ℝ ⟨i.1, by omega⟩, 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 ⟨i.1, by omega⟩⟩
  have hli : LinearIndependent ℝ (fun i : {i : Fin 2 // i.1 ≠ 0} ↦ (H i.1).normal) := by
    have hon : Orthonormal ℝ (fun i : {i : Fin 2 // i.1 ≠ 0} ↦ (H i.1).normal) := by
      refine ⟨fun i ↦ (H i.1).norm_eq_one, fun i j hij ↦ ?_⟩
      have hne : (⟨i.1.1, by omega⟩ : Fin 3) ≠ ⟨j.1.1, by omega⟩ := by
        intro h; apply hij; apply Subtype.ext; exact Fin.ext (congr_arg (fun x : Fin 3 ↦ x.1) h)
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 hne
    exact hon.linearIndependent
  exact ⟨P, a, H, hli, cor_one_infty (d := 3) (k := 2) (by omega) (by omega) P a H hli⟩

/-- Joint non-vacuity witness for **Lemma 5** (`lem_projfix`): three affinely independent points in
`ℝ^2` (`n = 2, m = 1`, `d + 1 = 3 = n + m`) whose projection along `e_1` has intersecting convex
hulls, invoking `lem_projfix` with `ε = 1 / 2`. -/
theorem nonvacuity_lem_projfix :
    ∃ (pts : Fin 2 ⊕ Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.InGeneralPosition pts ∧ ‖w‖ = 1 ∧
      (convexHull ℝ (projAlong w '' range (pts ∘ Sum.inl)) ∩
        convexHull ℝ (projAlong w '' range (pts ∘ Sum.inr))).Nonempty ∧
      ∃ w'' : EuclideanSpace ℝ (Fin 2),
        ‖w''‖ = 1 ∧ dist w'' w < 1 / 2 ∧
        ¬ LinearlySeparableIn (ℝ ∙ w'')ᗮ
          (projAlong w'' '' range (pts ∘ Sum.inl))
          (projAlong w'' '' range (pts ∘ Sum.inr)) ∧
        ∀ S : Finset (Fin 2 ⊕ Fin 1), S.card ≤ 2 →
          AffineIndependent ℝ (fun s : S ↦ projAlong w'' (pts s.1)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pts : Fin 2 ⊕ Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim ![p0, p1] (fun _ ↦ q0)
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hw1 : ‖w‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc_sum hc_vec
    rw [Finset.univ.weightedVSub_eq_linear_combination hc_sum] at hc_vec
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hc_vec
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hc_vec
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, pts, p0, p1, q0] at hc_sum h0 h1
    have hc0 : c (Sum.inl 0) = 0 := by linarith
    have hc1 : c (Sum.inl 1) = 0 := by linarith
    have hc2 : c (Sum.inr 0) = 0 := by linarith
    intro i
    rcases i with i | j
    · fin_cases i <;> simp [hc0, hc1]
    · fin_cases j; exact hc2
  have hgp : EuclideanSpace.InGeneralPosition pts := by
    rw [EuclideanSpace.inGeneralPosition_iff]
    intro S _
    exact hind.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
  have hinter : (convexHull ℝ (projAlong w '' range (pts ∘ Sum.inl)) ∩
      convexHull ℝ (projAlong w '' range (pts ∘ Sum.inr))).Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · have hp0 : projAlong w (pts (Sum.inl 0)) = p0 := by
        have hdot : inner ℝ w (pts (Sum.inl 0)) = 0 := by
          dsimp only [w]; rw [EuclideanSpace.basisFun_inner]; simp [pts, p0]
        rw [projAlong_eq, hdot, zero_smul, sub_zero]; rfl
      have hp1 : projAlong w (pts (Sum.inl 1)) = p1 := by
        have hdot : inner ℝ w (pts (Sum.inl 1)) = 0 := by
          dsimp only [w]; rw [EuclideanSpace.basisFun_inner]; simp [pts, p1]
        rw [projAlong_eq, hdot, zero_smul, sub_zero]; rfl
      have hsub : ({p0, p1} : Set _) ⊆ projAlong w '' range (pts ∘ Sum.inl) := by
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨pts (Sum.inl 0), ⟨0, rfl⟩, hp0⟩
        · exact ⟨pts (Sum.inl 1), ⟨1, rfl⟩, hp1⟩
      refine convexHull_mono hsub ?_
      rw [convexHull_pair]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [p0, p1]
    · have hq0 : projAlong w (pts (Sum.inr 0)) = 0 := by
        have hdot : inner ℝ w (pts (Sum.inr 0)) = 1 := by
          dsimp only [w]; rw [EuclideanSpace.basisFun_inner]; simp [pts, q0]
        rw [projAlong_eq, hdot, one_smul]
        ext i; fin_cases i <;> simp [w, pts, q0]
      exact subset_convexHull ℝ _ ⟨pts (Sum.inr 0), ⟨0, rfl⟩, hq0⟩
  exact ⟨pts, w, hgp, hw1, hinter,
    lem_projfix (d := 2) (n := 2) (m := 1) (by omega) (by omega) pts hgp hw1 hinter (by norm_num)⟩

/-- Joint non-vacuity witness for **Theorem 5** (`thm_one_local_max`): soft-margin SVM overlap on
the 9-point 3D configuration has no two mountain-pass-separated local maxima on the full unit
sphere `S^2`. -/
theorem nonvacuity_thm_one_local_max :
    ∃ (p : Fin 9 → EuclideanSpace ℝ (Fin 3)) (a : Fin 9 → Bool),
      Function.Injective p ∧
      ¬ HasTwoMountainPassLocalMax
        (insepValue (svmOverlap 10 p a) Set.univ)
        (((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set _) ∩ Metric.sphere 0 1) :=
  ⟨twoOptPt, twoOptProp 0 ∘ twoOptPt, twoOptPt_injective,
    thm_one_local_max_svm (by norm_num) twoOptPt (twoOptProp 0 ∘ twoOptPt) ⊤⟩

end NonVacuity

end Papers.arxiv_2105_09047

end
