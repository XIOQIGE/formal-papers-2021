module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09474.RayleighOffsetTheta

import Mathlib.Analysis.Convex.Deriv

/-!
# Strict Convexity and Unique Optimal Offset $\delta^*(T_s)$ for Rayleigh TTE

Formalization of the fixed-interval offset convexity and unique-minimum analysis from Section 4.3
of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and James Gross, *"Energy Efficient Sampling
Policies for Edge Computing Feedback Systems"* (`arXiv:2109.09474v1`): for any fixed sampling
interval $T_s > 0$, $\delta \mapsto \sum_{k=0}^\infty \exp(-(k T_s + \delta)^2 / (2\sigma^2))$ has
strictly positive second derivative on $[T_s, \infty)$, so $\delta \mapsto \mathcal{E}(T_s, \delta)$
is strictly convex on $[T_s, \infty)$ and admits a unique optimal initial offset $\delta^*(T_s)
\in [T_s, \infty)$.

## Main declarations

* `Papers.arxiv_2109_09474.rayleighThetaSeriesOffsetDeriv2_pos`,
  `Papers.arxiv_2109_09474.strictConvexOn_rayleighThetaSeries_offset`,
  `Papers.arxiv_2109_09474.convexOn_rayleighThetaSeries_offset`: strict positivity of the second
  $\delta$-derivative and strict convexity on $[T_s, \infty)$.
* `Papers.arxiv_2109_09474.rayleighEnergyPenaltyOffsetDeriv`,
  `Papers.arxiv_2109_09474.rayleighEnergyPenaltyOffsetDeriv2`,
  `Papers.arxiv_2109_09474.hasDerivAt_rayleighEnergyPenalty_offset`,
  `Papers.arxiv_2109_09474.hasDerivAt_rayleighEnergyPenaltyOffsetDeriv`,
  `Papers.arxiv_2109_09474.rayleighEnergyPenaltyOffsetDeriv2_pos`,
  `Papers.arxiv_2109_09474.strictConvexOn_rayleighEnergyPenalty_offset`,
  `Papers.arxiv_2109_09474.convexOn_rayleighEnergyPenalty_offset`: first and second $\delta$-
  derivatives and strict convexity of `rayleighEnergyPenalty α β σ Ts` on $[T_s, \infty)$.
* `Papers.arxiv_2109_09474.existsUnique_rayleighOptOffset`,
  `Papers.arxiv_2109_09474.rayleighOptOffset`,
  `Papers.arxiv_2109_09474.rayleighOptOffset_mem`,
  `Papers.arxiv_2109_09474.isMinOn_rayleighEnergyPenalty_offset`,
  `Papers.arxiv_2109_09474.strictMin_rayleighEnergyPenalty_offset`,
  `Papers.arxiv_2109_09474.rayleighOptOffset_eq_of_isMinOn`,
  `Papers.arxiv_2109_09474.existsUnique_energyPenalty_rayleighMeasure_offset`: existence and
  uniqueness of $\delta^*(T_s) \in [T_s, \infty)$ for fixed $T_s > 0$.

## Source correspondence

* Section 4.3 (`04_SamplingWithPhase.tex`, fixed-$T_s$ offset convexity and single minimum):
  `rayleighThetaSeriesOffsetDeriv2_pos`, `strictConvexOn_rayleighThetaSeries_offset`,
  `strictConvexOn_rayleighEnergyPenalty_offset`, `existsUnique_rayleighOptOffset`,
  `rayleighOptOffset`, `strictMin_rayleighEnergyPenalty_offset`,
  `existsUnique_energyPenalty_rayleighMeasure_offset`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### Strict Convexity of `rayleighThetaSeries` in $\delta \in [T_s, \infty)$ -/

private noncomputable def stdGaussD2 (x : ℝ) : ℝ :=
  (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)

private lemma hasDerivAt_stdGaussD2_local (x : ℝ) :
    HasDerivAt stdGaussD2 (x * (3 - x ^ 2) * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) ((2 : ℕ) * x ^ (2 - 1)) x :=
    (hasDerivAt_pow 2 x).sub_const 1
  have hp : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
    ((hasDerivAt_pow 2 x).neg).div_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
    convert hp.exp using 1
    norm_num
    ring
  convert h1.mul h2 using 1
  · ext y
    dsimp only [stdGaussD2]
    simp
  · norm_num
    ring

private lemma abs_stdGaussD3_le {x : ℝ} (hx : 0 ≤ x) :
    |x * (3 - x ^ 2) * Real.exp (-x ^ 2 / 2)| ≤ 3 := by
  have hy : 0 ≤ x ^ 2 / 2 := by positivity
  have hexp_ge : 1 + x ^ 2 / 2 + x ^ 4 / 8 ≤ Real.exp (x ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hexp_eq : Real.exp (-x ^ 2 / 2) = (Real.exp (x ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp_eq, ← div_eq_mul_inv,
    div_le_iff₀ hexp_pos]
  have habs3 : |3 - x ^ 2| ≤ x ^ 2 + 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  have habs : |x * (3 - x ^ 2)| ≤ x ^ 3 + 3 * x := by
    rw [abs_mul, abs_of_nonneg hx]
    nlinarith
  have hpoly : x ^ 3 + 3 * x ≤ 3 * (1 + x ^ 2 / 2 + x ^ 4 / 8) := by
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2 - 2)]
  linarith

private lemma stdGaussD2_sub_le_of_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stdGaussD2 x - stdGaussD2 y ≤ 3 * |x - y| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hasDerivAt_stdGaussD2_local z).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      have hz0 : 0 ≤ z := by
        rcases le_total x y with hxy | hyx
        · rw [Set.uIcc_of_le hxy] at hz; exact hx.trans hz.1
        · rw [Set.uIcc_comm, Set.uIcc_of_le hyx] at hz; exact hy.trans hz.1
      exact abs_stdGaussD3_le hz0)
    (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (stdGaussD2 y), abs_sub_comm y x] at hmv
  exact (le_abs_self _).trans hmv

private lemma stdGaussD2_antiOn : StrictAntiOn stdGaussD2 (Ici (2 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (2 : ℝ)) ?_ ?_
  · exact fun x _ ↦ (hasDerivAt_stdGaussD2_local x).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    change 2 < x at hx
    rw [(hasDerivAt_stdGaussD2_local x).deriv]
    have hneg : 3 - x ^ 2 < 0 := by nlinarith
    have hpos : 0 < x * Real.exp (-x ^ 2 / 2) := mul_pos (by linarith) (Real.exp_pos _)
    nlinarith

private noncomputable def stdGaussD2RatLB (x : ℝ) : ℝ :=
  if x ≤ 1 then
    (x ^ 2 - 1) / (1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48)
  else
    let u : ℝ := x ^ 2 / 8
    (x ^ 2 - 1) * (max 0 (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) ^ 4

private lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  let g1 : ℝ → ℝ := fun t ↦ -Real.exp (-t) + 1 - t + t ^ 2 / 2
  let g2 : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t
  have hg2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := by
    intro t _
    dsimp only [g2]
    linarith [Real.add_one_le_exp (-t)]
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    dsimp only [g1, g2]
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    convert ((he.neg.add_const 1).sub (hasDerivAt_id t)).add hp2 using 1
    · ext s; simp
    · norm_num
  have hg1_mono : MonotoneOn g1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg1_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hg1_deriv t).deriv]
        exact hg2_nn t ht.le)
  have hg1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := by
    intro t ht
    have h0 : g1 0 = 0 := by dsimp only [g1]; norm_num
    rw [← h0]
    exact hg1_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g1 t) t := by
    intro t
    dsimp only [g, g1]
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (((3 : ℕ) * t ^ (3 - 1)) / 6) t :=
      (hasDerivAt_pow 3 t).div_const 6
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
        ((0 - 1) + ((2 : ℕ) * t ^ (2 - 1)) / 2 - ((3 : ℕ) * t ^ (3 - 1)) / 6) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3
    convert he.sub hpoly using 1
    norm_num
    ring
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv]
        exact hg1_nn t ht.le)
  have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
  have hgu : 0 ≤ g u := by
    rw [← hg0]
    exact hg_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu hu
  dsimp only [g] at hgu
  linarith

private lemma stdGaussD2RatLB_le {x : ℝ} (hx : 0 ≤ x) :
    stdGaussD2RatLB x ≤ stdGaussD2 x := by
  dsimp only [stdGaussD2RatLB, stdGaussD2]
  split_ifs with hx1
  · have hnonpos : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hy : 0 ≤ x ^ 2 / 2 := by positivity
    have hexp_ge : 1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48 ≤ Real.exp (x ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hy 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hexp_le : Real.exp (-x ^ 2 / 2) ≤ 1 / (1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48) := by
      have hexp_eq : Real.exp (-x ^ 2 / 2) = (Real.exp (x ^ 2 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_eq, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    have hmul := mul_le_mul_of_nonneg_left hexp_le hnonpos
    have h1 : (1 - x ^ 2) * Real.exp (-x ^ 2 / 2) = -((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) := by
      ring
    have h2 : (1 - x ^ 2) * (1 / (1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48)) =
        -((x ^ 2 - 1) / (1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48)) := by
      ring
    linarith
  · push Not at hx1
    have hnonneg : 0 ≤ x ^ 2 - 1 := by nlinarith
    let u : ℝ := x ^ 2 / 8
    have hu : 0 ≤ u := by positivity
    have hbase : max 0 (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ≤ Real.exp (-u) :=
      max_le (Real.exp_pos _).le (exp_neg_ge_cubic hu)
    have hpow : (max 0 (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) ^ 4 ≤ Real.exp (-x ^ 2 / 2) := by
      calc (max 0 (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) ^ 4
          ≤ (Real.exp (-u)) ^ 4 := pow_le_pow_left₀ (le_max_left _ _) hbase 4
        _ = Real.exp (-x ^ 2 / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [u]; ring
    exact mul_le_mul_of_nonneg_left hpow hnonneg

private def gridDen : ℤ := 1280

private def gridScale : ℤ := 100000

private def termIntLB (x : ℤ) : ℤ :=
  let D : ℤ := gridDen
  let S : ℤ := gridScale
  if x ≤ D then
    ((x ^ 2 - D ^ 2) * 48 * D ^ 4 * S) /
      (48 * D ^ 6 + 24 * D ^ 4 * x ^ 2 + 6 * D ^ 2 * x ^ 4 + x ^ 6)
  else
    let q : ℤ := max 0 (3072 * D ^ 6 - 384 * D ^ 4 * x ^ 2 + 24 * D ^ 2 * x ^ 4 - x ^ 6)
    ((x ^ 2 - D ^ 2) * q ^ 4 * S) / ((3072 : ℤ) ^ 4 * D ^ 26)

private def checkMidBoxInt (K L : ℕ) (i0 i1 j0 j1 : ℤ) : Bool :=
  let im : ℤ := (i0 + i1) / 2
  let jm : ℤ := (j0 + j1) / 2
  let sumLB : ℤ :=
    (∑ k ∈ Finset.range L, termIntLB ((k : ℤ) * im + jm)) +
      ∑ k ∈ Finset.Ico L K, termIntLB ((k : ℤ) * i1 + j1)
  let errInt : ℤ :=
    (3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
      gridScale / (4 * gridDen) + 1
  decide (L ≤ K ∧ 2 * gridDen ≤ (L : ℤ) * i0 + j0 ∧ errInt ≤ sumLB)

private def bisectMidBoxInt (K L : ℕ) : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, i0, i1, j0, j1 => decide (j1 < i0) || checkMidBoxInt K L i0 i1 j0 j1
  | fuel + 1, i0, i1, j0, j1 =>
    if decide (j1 < i0) || checkMidBoxInt K L i0 i1 j0 j1 then true
    else
      let im : ℤ := (i0 + i1) / 2
      let jm : ℤ := (j0 + j1) / 2
      bisectMidBoxInt K L fuel i0 im j0 jm &&
      bisectMidBoxInt K L fuel i0 im jm j1 &&
      bisectMidBoxInt K L fuel im i1 j0 jm &&
      bisectMidBoxInt K L fuel im i1 jm j1

private lemma termIntLB_le (x : ℤ) :
    (termIntLB x : ℝ) ≤ (gridScale : ℝ) * stdGaussD2RatLB ((x : ℝ) / (gridDen : ℝ)) := by
  let D : ℤ := gridDen
  let S : ℤ := gridScale
  have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp only [D, gridDen]; norm_num
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S, gridScale]; norm_num
  dsimp only [termIntLB, stdGaussD2RatLB]
  split_ifs with hxD hxR hxR
  · have hden_int : (0 : ℤ) < 48 * D ^ 6 + 24 * D ^ 4 * x ^ 2 + 6 * D ^ 2 * x ^ 4 + x ^ 6 := by
      have : (0 : ℤ) < D := by dsimp only [D, gridDen]; norm_num
      positivity
    have hdiv_int :
        (((x ^ 2 - D ^ 2) * 48 * D ^ 4 * S) /
          (48 * D ^ 6 + 24 * D ^ 4 * x ^ 2 + 6 * D ^ 2 * x ^ 4 + x ^ 6)) *
          (48 * D ^ 6 + 24 * D ^ 4 * x ^ 2 + 6 * D ^ 2 * x ^ 4 + x ^ 6) ≤
        (x ^ 2 - D ^ 2) * 48 * D ^ 4 * S :=
      Int.ediv_mul_le _ hden_int.ne'
    have hdiv_r :
        ((((x ^ 2 - D ^ 2) * 48 * D ^ 4 * S) /
          (48 * D ^ 6 + 24 * D ^ 4 * x ^ 2 + 6 * D ^ 2 * x ^ 4 + x ^ 6) : ℤ) : ℝ) ≤
        (((x : ℝ) ^ 2 - (D : ℝ) ^ 2) * 48 * (D : ℝ) ^ 4 * (S : ℝ)) /
          (48 * (D : ℝ) ^ 6 + 24 * (D : ℝ) ^ 4 * (x : ℝ) ^ 2 +
            6 * (D : ℝ) ^ 2 * (x : ℝ) ^ 4 + (x : ℝ) ^ 6) := by
      have hden_r : (0 : ℝ) < 48 * (D : ℝ) ^ 6 + 24 * (D : ℝ) ^ 4 * (x : ℝ) ^ 2 +
          6 * (D : ℝ) ^ 2 * (x : ℝ) ^ 4 + (x : ℝ) ^ 6 := by positivity
      rw [le_div_iff₀ hden_r]
      exact_mod_cast hdiv_int
    have halg : (((x : ℝ) ^ 2 - (D : ℝ) ^ 2) * 48 * (D : ℝ) ^ 4 * (S : ℝ)) /
        (48 * (D : ℝ) ^ 6 + 24 * (D : ℝ) ^ 4 * (x : ℝ) ^ 2 +
          6 * (D : ℝ) ^ 2 * (x : ℝ) ^ 4 + (x : ℝ) ^ 6) =
        (S : ℝ) * ((((x : ℝ) / (D : ℝ)) ^ 2 - 1) /
          (1 + ((x : ℝ) / (D : ℝ)) ^ 2 / 2 + ((x : ℝ) / (D : ℝ)) ^ 4 / 8 +
            ((x : ℝ) / (D : ℝ)) ^ 6 / 48)) := by
      field_simp [hD_pos.ne']
      ring
    exact hdiv_r.trans_eq halg
  · exfalso
    apply hxR
    rw [div_le_one hD_pos]
    exact_mod_cast hxD
  · exfalso
    apply hxD
    have h1 : (x : ℝ) ≤ (D : ℝ) := (div_le_one hD_pos).mp hxR
    exact_mod_cast h1
  · let q : ℤ := max 0 (3072 * D ^ 6 - 384 * D ^ 4 * x ^ 2 + 24 * D ^ 2 * x ^ 4 - x ^ 6)
    have hden_int : (0 : ℤ) < (3072 : ℤ) ^ 4 * D ^ 26 := by
      have : (0 : ℤ) < D := by dsimp only [D, gridDen]; norm_num
      positivity
    have hdiv_int :
        (((x ^ 2 - D ^ 2) * q ^ 4 * S) / ((3072 : ℤ) ^ 4 * D ^ 26)) *
          ((3072 : ℤ) ^ 4 * D ^ 26) ≤
        (x ^ 2 - D ^ 2) * q ^ 4 * S :=
      Int.ediv_mul_le _ hden_int.ne'
    have hdiv_r :
        ((((x ^ 2 - D ^ 2) * q ^ 4 * S) / ((3072 : ℤ) ^ 4 * D ^ 26) : ℤ) : ℝ) ≤
        (((x : ℝ) ^ 2 - (D : ℝ) ^ 2) * (q : ℝ) ^ 4 * (S : ℝ)) /
          ((3072 : ℝ) ^ 4 * (D : ℝ) ^ 26) := by
      have hden_r : (0 : ℝ) < (3072 : ℝ) ^ 4 * (D : ℝ) ^ 26 := by positivity
      rw [le_div_iff₀ hden_r]
      exact_mod_cast hdiv_int
    let u : ℝ := ((x : ℝ) / (D : ℝ)) ^ 2 / 8
    have hq_eq : (q : ℝ) = (3072 * (D : ℝ) ^ 6) * max 0 (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
      dsimp only [q]
      push_cast
      have hpoly_eq : 3072 * (D : ℝ) ^ 6 - 384 * (D : ℝ) ^ 4 * (x : ℝ) ^ 2 +
          24 * (D : ℝ) ^ 2 * (x : ℝ) ^ 4 - (x : ℝ) ^ 6 =
          (3072 * (D : ℝ) ^ 6) * (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
        dsimp only [u]
        field_simp [hD_pos.ne']
        ring
      rw [hpoly_eq]
      have hc : (0 : ℝ) < 3072 * (D : ℝ) ^ 6 := by positivity
      rcases le_total (1 - u + u ^ 2 / 2 - u ^ 3 / 6) 0 with hle | hge
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le hle), max_eq_left hle, mul_zero]
      · rw [max_eq_right (mul_nonneg hc.le hge), max_eq_right hge]
    have halg : (((x : ℝ) ^ 2 - (D : ℝ) ^ 2) * (q : ℝ) ^ 4 * (S : ℝ)) /
        ((3072 : ℝ) ^ 4 * (D : ℝ) ^ 26) =
        (S : ℝ) * ((((x : ℝ) / (D : ℝ)) ^ 2 - 1) *
          (max 0 (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) ^ 4) := by
      rw [hq_eq]
      field_simp [hD_pos.ne']
    exact hdiv_r.trans_eq halg

private lemma checkMidBoxInt_sound {K L : ℕ} {i0 i1 j0 j1 : ℤ}
    (hi0 : 0 ≤ i0) (hj0 : 0 ≤ j0)
    (hchk : checkMidBoxInt K L i0 i1 j0 j1 = true)
    {t d : ℝ}
    (ht : t ∈ Icc ((i0 : ℝ) / (gridDen : ℝ)) ((i1 : ℝ) / (gridDen : ℝ)))
    (hd : d ∈ Icc ((j0 : ℝ) / (gridDen : ℝ)) ((j1 : ℝ) / (gridDen : ℝ))) :
    0 < ∑ k ∈ Finset.range K, stdGaussD2 ((k : ℝ) * t + d) := by
  dsimp only [checkMidBoxInt] at hchk
  rw [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hLK, h2D_ge, herr_le⟩
  have hD_pos : (0 : ℝ) < (gridDen : ℝ) := by dsimp only [gridDen]; norm_num
  have hS_pos : (0 : ℝ) < (gridScale : ℝ) := by dsimp only [gridScale]; norm_num
  let im : ℤ := (i0 + i1) / 2
  let jm : ℤ := (j0 + j1) / 2
  have him_bounds :
      (i0 : ℝ) + (i1 : ℝ) - 1 ≤ 2 * (im : ℝ) ∧ 2 * (im : ℝ) ≤ (i0 : ℝ) + (i1 : ℝ) := by
    have h1 : i0 + i1 - 1 ≤ 2 * im := by dsimp only [im]; omega
    have h2 : 2 * im ≤ i0 + i1 := by dsimp only [im]; omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hjm_bounds :
      (j0 : ℝ) + (j1 : ℝ) - 1 ≤ 2 * (jm : ℝ) ∧ 2 * (jm : ℝ) ≤ (j0 : ℝ) + (j1 : ℝ) := by
    have h1 : j0 + j1 - 1 ≤ 2 * jm := by dsimp only [jm]; omega
    have h2 : 2 * jm ≤ j0 + j1 := by dsimp only [jm]; omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let tm : ℝ := (im : ℝ) / (gridDen : ℝ)
  let dm : ℝ := (jm : ℝ) / (gridDen : ℝ)
  have hi01 : (i0 : ℝ) ≤ (i1 : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp (ht.1.trans ht.2)
  have hj01 : (j0 : ℝ) ≤ (j1 : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp (hd.1.trans hd.2)
  have him_nn : 0 ≤ im := by
    dsimp only [im]
    exact Int.ediv_nonneg (by exact_mod_cast (show (0 : ℝ) ≤ (i0 : ℝ) + (i1 : ℝ) by
      linarith [show (0 : ℝ) ≤ (i0 : ℝ) by exact_mod_cast hi0])) (by norm_num)
  have hjm_nn : 0 ≤ jm := by
    dsimp only [jm]
    exact Int.ediv_nonneg (by exact_mod_cast (show (0 : ℝ) ≤ (j0 : ℝ) + (j1 : ℝ) by
      linarith [show (0 : ℝ) ≤ (j0 : ℝ) by exact_mod_cast hj0])) (by norm_num)
  have htm_nn : 0 ≤ tm := div_nonneg (by exact_mod_cast him_nn) hD_pos.le
  have hdm_nn : 0 ≤ dm := div_nonneg (by exact_mod_cast hjm_nn) hD_pos.le
  have ht_nn : 0 ≤ t := (div_nonneg (by exact_mod_cast hi0) hD_pos.le).trans ht.1
  have hd_nn : 0 ≤ d := (div_nonneg (by exact_mod_cast hj0) hD_pos.le).trans hd.1
  have hi1_nn : 0 ≤ i1 := by
    exact_mod_cast (show (0 : ℝ) ≤ (i1 : ℝ) by
      linarith [show (0 : ℝ) ≤ (i0 : ℝ) by exact_mod_cast hi0])
  have hj1_nn : 0 ≤ j1 := by
    exact_mod_cast (show (0 : ℝ) ≤ (j1 : ℝ) by
      linarith [show (0 : ℝ) ≤ (j0 : ℝ) by exact_mod_cast hj0])
  have ht1_nn : 0 ≤ (i1 : ℝ) / (gridDen : ℝ) := ht_nn.trans ht.2
  have hd1_nn : 0 ≤ (j1 : ℝ) / (gridDen : ℝ) := hd_nn.trans hd.2
  have hdiff_sum :
      ((∑ k ∈ Finset.range L, stdGaussD2 ((k : ℝ) * tm + dm)) +
        ∑ k ∈ Finset.Ico L K, stdGaussD2 ((k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) +
          (j1 : ℝ) / (gridDen : ℝ))) -
      ∑ k ∈ Finset.range K, stdGaussD2 ((k : ℝ) * t + d) ≤
      (3 * ((L : ℝ) * ((L : ℝ) - 1)) * ((i1 : ℝ) - (i0 : ℝ) + 1) +
        6 * (L : ℝ) * ((j1 : ℝ) - (j0 : ℝ) + 1)) / (4 * (gridDen : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ stdGaussD2 ((k : ℝ) * t + d)) hLK]
    have htail_nonpos :
        ∑ k ∈ Finset.Ico L K,
          (stdGaussD2 ((k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) + (j1 : ℝ) / (gridDen : ℝ)) -
            stdGaussD2 ((k : ℝ) * t + d)) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have h2_le : (2 : ℝ) ≤ (k : ℝ) * t + d := by
        have h2D_r : 2 * (gridDen : ℝ) ≤ (L : ℝ) * (i0 : ℝ) + (j0 : ℝ) := by exact_mod_cast h2D_ge
        have hL_le : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have h1 : 2 ≤ ((L : ℝ) * (i0 : ℝ) + (j0 : ℝ)) / (gridDen : ℝ) := by
          rw [le_div_iff₀ hD_pos]; linarith
        have h2 : ((L : ℝ) * (i0 : ℝ) + (j0 : ℝ)) / (gridDen : ℝ) =
            (L : ℝ) * ((i0 : ℝ) / (gridDen : ℝ)) + (j0 : ℝ) / (gridDen : ℝ) := by ring
        have h3 : (L : ℝ) * ((i0 : ℝ) / (gridDen : ℝ)) ≤ (k : ℝ) * t :=
          mul_le_mul hL_le ht.1 (div_nonneg (by exact_mod_cast hi0) hD_pos.le) (Nat.cast_nonneg k)
        linarith [hd.1]
      have hle_x : (k : ℝ) * t + d ≤
          (k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) + (j1 : ℝ) / (gridDen : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg k)) hd.2
      have hanti := stdGaussD2_antiOn.antitoneOn h2_le (h2_le.trans hle_x) hle_x
      linarith
    have hhead_le : ∑ k ∈ Finset.range L,
        (stdGaussD2 ((k : ℝ) * tm + dm) - stdGaussD2 ((k : ℝ) * t + d)) ≤
        (3 * ((L : ℝ) * ((L : ℝ) - 1)) * ((i1 : ℝ) - (i0 : ℝ) + 1) +
          6 * (L : ℝ) * ((j1 : ℝ) - (j0 : ℝ) + 1)) / (4 * (gridDen : ℝ)) := by
      have h2D : (0 : ℝ) < 2 * (gridDen : ℝ) := by positivity
      have hterm : ∀ k ∈ Finset.range L,
          stdGaussD2 ((k : ℝ) * tm + dm) - stdGaussD2 ((k : ℝ) * t + d) ≤
            3 * (k : ℝ) * (((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ))) +
              3 * (((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ))) := by
        intro k _
        have hlip := stdGaussD2_sub_le_of_lip (x := (k : ℝ) * tm + dm) (y := (k : ℝ) * t + d)
          (by positivity) (by positivity)
        have ht_abs : |tm - t| ≤ ((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ)) := by
          rw [abs_le]
          have h1 : (i0 : ℝ) ≤ t * (gridDen : ℝ) := (div_le_iff₀ hD_pos).mp ht.1
          have h2 : t * (gridDen : ℝ) ≤ (i1 : ℝ) := (le_div_iff₀ hD_pos).mp ht.2
          have htm2 : 2 * (gridDen : ℝ) * tm = 2 * (im : ℝ) := by
            dsimp only [tm]; field_simp [hD_pos.ne']
          constructor
          · rw [← mul_le_mul_iff_of_pos_left h2D]
            have hmul : 2 * (gridDen : ℝ) * (-(((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ)))) =
                -((i1 : ℝ) - (i0 : ℝ) + 1) := by field_simp [h2D.ne']
            nlinarith [him_bounds.1]
          · rw [← mul_le_mul_iff_of_pos_left h2D]
            have hmul : 2 * (gridDen : ℝ) * (((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ))) =
                (i1 : ℝ) - (i0 : ℝ) + 1 := by field_simp [h2D.ne']
            nlinarith [him_bounds.2]
        have hd_abs : |dm - d| ≤ ((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ)) := by
          rw [abs_le]
          have h1 : (j0 : ℝ) ≤ d * (gridDen : ℝ) := (div_le_iff₀ hD_pos).mp hd.1
          have h2 : d * (gridDen : ℝ) ≤ (j1 : ℝ) := (le_div_iff₀ hD_pos).mp hd.2
          have hdm2 : 2 * (gridDen : ℝ) * dm = 2 * (jm : ℝ) := by
            dsimp only [dm]; field_simp [hD_pos.ne']
          constructor
          · rw [← mul_le_mul_iff_of_pos_left h2D]
            have hmul : 2 * (gridDen : ℝ) * (-(((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ)))) =
                -((j1 : ℝ) - (j0 : ℝ) + 1) := by field_simp [h2D.ne']
            nlinarith [hjm_bounds.1]
          · rw [← mul_le_mul_iff_of_pos_left h2D]
            have hmul : 2 * (gridDen : ℝ) * (((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ))) =
                (j1 : ℝ) - (j0 : ℝ) + 1 := by field_simp [h2D.ne']
            nlinarith [hjm_bounds.2]
        have habs : |((k : ℝ) * tm + dm) - ((k : ℝ) * t + d)| ≤
            (k : ℝ) * (((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ))) +
              (((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ))) := by
          calc |((k : ℝ) * tm + dm) - ((k : ℝ) * t + d)|
              = |(k : ℝ) * (tm - t) + (dm - d)| := by ring_nf
            _ ≤ |(k : ℝ) * (tm - t)| + |dm - d| := abs_add_le _ _
            _ = (k : ℝ) * |tm - t| + |dm - d| := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
            _ ≤ (k : ℝ) * (((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ))) +
                  (((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ))) :=
                add_le_add (mul_le_mul_of_nonneg_left ht_abs (Nat.cast_nonneg k)) hd_abs
        linarith
      calc ∑ k ∈ Finset.range L,
            (stdGaussD2 ((k : ℝ) * tm + dm) - stdGaussD2 ((k : ℝ) * t + d))
          ≤ ∑ k ∈ Finset.range L,
              (3 * (k : ℝ) * (((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ))) +
                3 * (((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ)))) := Finset.sum_le_sum hterm
        _ = (3 / 2 * (2 * ∑ k ∈ Finset.range L, (k : ℝ))) *
              (((i1 : ℝ) - (i0 : ℝ) + 1) / (2 * (gridDen : ℝ))) +
              3 * (L : ℝ) * (((j1 : ℝ) - (j0 : ℝ) + 1) / (2 * (gridDen : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
        _ = (3 * ((L : ℝ) * ((L : ℝ) - 1)) * ((i1 : ℝ) - (i0 : ℝ) + 1) +
              6 * (L : ℝ) * ((j1 : ℝ) - (j0 : ℝ) + 1)) / (4 * (gridDen : ℝ)) := by
              have hgauss : 2 * ∑ k ∈ Finset.range L, (k : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
                have hnat := Finset.sum_range_id_mul_two L
                rcases L with _ | L
                · simp
                · have h1 : ((∑ i ∈ Finset.range (L + 1), i) * 2 : ℝ) =
                      ((L + 1 : ℕ) : ℝ) * (((L + 1 - 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
                  push_cast at h1 ⊢
                  linarith
              rw [hgauss]
              ring
    rw [Finset.sum_sub_distrib] at hhead_le htail_nonpos
    linarith
  have herr_lt_int :
      (gridScale : ℝ) * ((3 * ((L : ℝ) * ((L : ℝ) - 1)) * ((i1 : ℝ) - (i0 : ℝ) + 1) +
        6 * (L : ℝ) * ((j1 : ℝ) - (j0 : ℝ) + 1)) / (4 * (gridDen : ℝ))) <
      (((3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
        gridScale / (4 * gridDen) + 1 : ℤ) : ℝ) := by
    have h4D : (0 : ℤ) < 4 * gridDen := by dsimp only [gridDen]; norm_num
    have hdiv_gt := Int.lt_ediv_add_one_mul_self
      ((3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
        gridScale) h4D
    have hdiv_r :
        (((3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
          gridScale : ℤ) : ℝ) <
        ((((3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
          gridScale / (4 * gridDen) + 1 : ℤ) : ℝ)) * (4 * (gridDen : ℝ)) := by
      exact_mod_cast hdiv_gt
    rw [← div_lt_iff₀ (by positivity)] at hdiv_r
    convert hdiv_r using 1
    push_cast
    ring
  have hsum_lb_r :
      ((((3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
        gridScale / (4 * gridDen) + 1 : ℤ) : ℝ)) ≤
      (gridScale : ℝ) *
        ((∑ k ∈ Finset.range L, stdGaussD2 ((k : ℝ) * tm + dm)) +
          ∑ k ∈ Finset.Ico L K, stdGaussD2 ((k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) +
            (j1 : ℝ) / (gridDen : ℝ))) := by
    have herr_r :
        ((((3 * ((L : ℤ) * ((L : ℤ) - 1)) * (i1 - i0 + 1) + 6 * (L : ℤ) * (j1 - j0 + 1)) *
          gridScale / (4 * gridDen) + 1 : ℤ) : ℝ)) ≤
        (((∑ k ∈ Finset.range L, termIntLB ((k : ℤ) * im + jm)) : ℤ) : ℝ) +
          (((∑ k ∈ Finset.Ico L K, termIntLB ((k : ℤ) * i1 + j1)) : ℤ) : ℝ) := by
      rw [← Int.cast_add]
      exact_mod_cast herr_le
    have hterms1 : ((∑ k ∈ Finset.range L, termIntLB ((k : ℤ) * im + jm) : ℤ) : ℝ) ≤
        ∑ k ∈ Finset.range L, (gridScale : ℝ) * stdGaussD2 ((k : ℝ) * tm + dm) := by
      rw [Int.cast_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := termIntLB_le ((k : ℤ) * im + jm)
      have hx_eq : (((k : ℤ) * im + jm : ℤ) : ℝ) / (gridDen : ℝ) = (k : ℝ) * tm + dm := by
        push_cast; dsimp only [tm, dm]; ring
      rw [hx_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (stdGaussD2RatLB_le (by positivity)) hS_pos.le)
    have hterms2 : ((∑ k ∈ Finset.Ico L K, termIntLB ((k : ℤ) * i1 + j1) : ℤ) : ℝ) ≤
        ∑ k ∈ Finset.Ico L K, (gridScale : ℝ) *
          stdGaussD2 ((k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) + (j1 : ℝ) / (gridDen : ℝ)) := by
      rw [Int.cast_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := termIntLB_le ((k : ℤ) * i1 + j1)
      have hx_eq : (((k : ℤ) * i1 + j1 : ℤ) : ℝ) / (gridDen : ℝ) =
          (k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) + (j1 : ℝ) / (gridDen : ℝ) := by
        push_cast; ring
      rw [hx_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (stdGaussD2RatLB_le (by positivity)) hS_pos.le)
    have hsum_add : (gridScale : ℝ) *
        ((∑ k ∈ Finset.range L, stdGaussD2 ((k : ℝ) * tm + dm)) +
          ∑ k ∈ Finset.Ico L K, stdGaussD2 ((k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) +
            (j1 : ℝ) / (gridDen : ℝ))) =
        (∑ k ∈ Finset.range L, (gridScale : ℝ) * stdGaussD2 ((k : ℝ) * tm + dm)) +
          ∑ k ∈ Finset.Ico L K, (gridScale : ℝ) *
            stdGaussD2 ((k : ℝ) * ((i1 : ℝ) / (gridDen : ℝ)) +
              (j1 : ℝ) / (gridDen : ℝ)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    linarith
  have hmul_pos : 0 < (gridScale : ℝ) * ∑ k ∈ Finset.range K, stdGaussD2 ((k : ℝ) * t + d) := by
    nlinarith
  exact pos_of_mul_pos_right hmul_pos hS_pos.le

private lemma bisectMidBoxInt_sound {K L fuel : ℕ} {i0 i1 j0 j1 : ℤ}
    (hi0 : 0 ≤ i0) (hj0 : 0 ≤ j0)
    (hbis : bisectMidBoxInt K L fuel i0 i1 j0 j1 = true)
    {t d : ℝ} (htd : t ≤ d)
    (ht : t ∈ Icc ((i0 : ℝ) / (gridDen : ℝ)) ((i1 : ℝ) / (gridDen : ℝ)))
    (hd : d ∈ Icc ((j0 : ℝ) / (gridDen : ℝ)) ((j1 : ℝ) / (gridDen : ℝ))) :
    0 < ∑ k ∈ Finset.range K, stdGaussD2 ((k : ℝ) * t + d) := by
  have hD_pos : (0 : ℝ) < (gridDen : ℝ) := by dsimp only [gridDen]; norm_num
  induction fuel generalizing i0 i1 j0 j1 with
  | zero =>
    dsimp only [bisectMidBoxInt] at hbis
    rw [Bool.or_eq_true, decide_eq_true_eq] at hbis
    rcases hbis with hj1_lt | hchk
    · exfalso
      have : (j1 : ℝ) < (i0 : ℝ) := by exact_mod_cast hj1_lt
      have : (j1 : ℝ) / (gridDen : ℝ) < (i0 : ℝ) / (gridDen : ℝ) :=
        div_lt_div_of_pos_right this hD_pos
      linarith [ht.1, hd.2, htd]
    · exact checkMidBoxInt_sound hi0 hj0 hchk ht hd
  | succ fuel ih =>
    dsimp only [bisectMidBoxInt] at hbis
    split_ifs at hbis with hcond
    · rw [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with hj1_lt | hchk
      · exfalso
        have : (j1 : ℝ) < (i0 : ℝ) := by exact_mod_cast hj1_lt
        have : (j1 : ℝ) / (gridDen : ℝ) < (i0 : ℝ) / (gridDen : ℝ) :=
          div_lt_div_of_pos_right this hD_pos
        linarith [ht.1, hd.2, htd]
      · exact checkMidBoxInt_sound hi0 hj0 hchk ht hd
    · simp only [Bool.and_eq_true] at hbis
      rcases hbis with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      let im : ℤ := (i0 + i1) / 2
      let jm : ℤ := (j0 + j1) / 2
      have hi01 : i0 ≤ i1 := by
        have : (i0 : ℝ) ≤ (i1 : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp (ht.1.trans ht.2)
        exact_mod_cast this
      have hj01 : j0 ≤ j1 := by
        have : (j0 : ℝ) ≤ (j1 : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp (hd.1.trans hd.2)
        exact_mod_cast this
      have him_nn : 0 ≤ im := by dsimp only [im]; omega
      have hjm_nn : 0 ≤ jm := by dsimp only [jm]; omega
      rcases le_total t ((im : ℝ) / (gridDen : ℝ)) with ht_le | ht_ge
      · rcases le_total d ((jm : ℝ) / (gridDen : ℝ)) with hd_le | hd_ge
        · exact ih hi0 hj0 h1 ⟨ht.1, ht_le⟩ ⟨hd.1, hd_le⟩
        · exact ih hi0 hjm_nn h2 ⟨ht.1, ht_le⟩ ⟨hd_ge, hd.2⟩
      · rcases le_total d ((jm : ℝ) / (gridDen : ℝ)) with hd_le | hd_ge
        · exact ih him_nn hj0 h3 ⟨ht_ge, ht.2⟩ ⟨hd.1, hd_le⟩
        · exact ih him_nn hjm_nn h4 ⟨ht_ge, ht.2⟩ ⟨hd_ge, hd.2⟩

private lemma bisect_box_1a :
    bisectMidBoxInt 8 4 5 640 1280 640 960 = true := by decide

private lemma bisect_box_1b :
    bisectMidBoxInt 8 4 5 640 1280 960 1280 = true := by decide

private lemma bisect_box_2a :
    bisectMidBoxInt 10 6 5 448 640 448 800 = true := by decide

private lemma bisect_box_2b :
    bisectMidBoxInt 10 6 5 448 640 800 1280 = true := by decide

private lemma bisect_box_3a1 :
    bisectMidBoxInt 14 8 5 384 448 384 800 = true := by decide

private lemma bisect_box_3a2 :
    bisectMidBoxInt 12 6 5 384 448 800 1280 = true := by decide

private lemma bisect_box_3b1 :
    bisectMidBoxInt 16 8 5 320 384 320 800 = true := by decide

private lemma bisect_box_3b2 :
    bisectMidBoxInt 14 8 5 320 384 800 1280 = true := by decide

private lemma bisect_box_4a1 :
    bisectMidBoxInt 18 10 5 288 320 288 480 = true := by decide

private lemma bisect_box_4a2 :
    bisectMidBoxInt 18 10 5 288 320 480 640 = true := by decide

private lemma bisect_box_4b1 :
    bisectMidBoxInt 18 10 5 256 288 256 360 = true := by decide

private lemma bisect_box_4b2 :
    bisectMidBoxInt 18 10 5 256 288 360 480 = true := by decide

private lemma bisect_box_4b3 :
    bisectMidBoxInt 18 10 5 256 288 480 640 = true := by decide

private lemma bisect_box_5 :
    bisectMidBoxInt 16 8 5 256 320 640 1280 = true := by decide

private lemma stdGaussD2_tsum_pos_of_mid {t d : ℝ}
    (ht1 : 1 / 5 ≤ t) (ht2 : t ≤ 1) (hd1 : t ≤ d) (hd2 : d ≤ 1) :
    0 < ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d) := by
  have ht_pos : 0 < t := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le ht_pos hd1
  have hsumm : Summable (fun k : ℕ ↦ stdGaussD2 ((k : ℝ) * t + d)) := by
    simpa [stdGaussD2, rayleighThetaSeriesOffsetDeriv2_def] using
      summable_rayleighThetaSeriesOffsetDeriv2 zero_lt_one ht_pos hd_pos
  have hrun : ∀ (K L fuel : ℕ) (i0 i1 j0 j1 : ℤ),
      0 ≤ i0 → 0 ≤ j0 → bisectMidBoxInt K L fuel i0 i1 j0 j1 = true →
      (1 : ℝ) < (K : ℝ) * t + d →
      (i0 : ℝ) / (gridDen : ℝ) ≤ t → t ≤ (i1 : ℝ) / (gridDen : ℝ) →
      (j0 : ℝ) / (gridDen : ℝ) ≤ d → d ≤ (j1 : ℝ) / (gridDen : ℝ) →
      0 < ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d) := by
    intro K L fuel i0 i1 j0 j1 hi0 hj0 hbis hK hti0 hti1 hdj0 hdj1
    have hfin := bisectMidBoxInt_sound hi0 hj0 hbis hd1 ⟨hti0, hti1⟩ ⟨hdj0, hdj1⟩
    rw [← hsumm.sum_add_tsum_nat_add K]
    have hnn : 0 ≤ ∑' k : ℕ, stdGaussD2 (((k + K : ℕ) : ℝ) * t + d) := by
      refine tsum_nonneg fun k ↦ ?_
      dsimp only [stdGaussD2]
      have hx : 1 ≤ ((k + K : ℕ) : ℝ) * t + d := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_nonneg (by nlinarith) (Real.exp_pos _).le
    linarith
  have hd_1280 : d ≤ ((1280 : ℤ) : ℝ) / (gridDen : ℝ) := by dsimp only [gridDen]; norm_num; linarith
  rcases le_total (1 / 2 : ℝ) t with ht_12 | ht_12
  · have hti0 : ((640 : ℤ) : ℝ) / (gridDen : ℝ) ≤ t := by dsimp only [gridDen]; norm_num; linarith
    have hti1 : t ≤ ((1280 : ℤ) : ℝ) / (gridDen : ℝ) := by dsimp only [gridDen]; norm_num; linarith
    rcases le_total (3 / 4 : ℝ) d with hd_34 | hd_34
    · exact hrun 8 4 5 640 1280 960 1280 (by norm_num) (by norm_num) bisect_box_1b
        (by norm_num; linarith) hti0 hti1 (by dsimp only [gridDen]; norm_num; linarith) hd_1280
    · exact hrun 8 4 5 640 1280 640 960 (by norm_num) (by norm_num) bisect_box_1a
        (by norm_num; linarith) hti0 hti1 (hti0.trans hd1)
        (by dsimp only [gridDen]; norm_num; linarith)
  · rcases le_total (7 / 20 : ℝ) t with ht_720 | ht_720
    · have hti0 : ((448 : ℤ) : ℝ) / (gridDen : ℝ) ≤ t := by dsimp only [gridDen]; norm_num; linarith
      have hti1 : t ≤ ((640 : ℤ) : ℝ) / (gridDen : ℝ) := by dsimp only [gridDen]; norm_num; linarith
      rcases le_total (5 / 8 : ℝ) d with hd_58 | hd_58
      · exact hrun 10 6 5 448 640 800 1280 (by norm_num) (by norm_num) bisect_box_2b
          (by norm_num; linarith) hti0 hti1 (by dsimp only [gridDen]; norm_num; linarith) hd_1280
      · exact hrun 10 6 5 448 640 448 800 (by norm_num) (by norm_num) bisect_box_2a
          (by norm_num; linarith) hti0 hti1 (hti0.trans hd1)
          (by dsimp only [gridDen]; norm_num; linarith)
    · rcases le_total (3 / 10 : ℝ) t with ht_310 | ht_310
      · have hti0 : ((384 : ℤ) : ℝ) / (gridDen : ℝ) ≤ t := by
          dsimp only [gridDen]; norm_num; linarith
        have hti1 : t ≤ ((448 : ℤ) : ℝ) / (gridDen : ℝ) := by
          dsimp only [gridDen]; norm_num; linarith
        rcases le_total (5 / 8 : ℝ) d with hd_58 | hd_58
        · exact hrun 12 6 5 384 448 800 1280 (by norm_num) (by norm_num) bisect_box_3a2
            (by norm_num; linarith) hti0 hti1 (by dsimp only [gridDen]; norm_num; linarith) hd_1280
        · exact hrun 14 8 5 384 448 384 800 (by norm_num) (by norm_num) bisect_box_3a1
            (by norm_num; linarith) hti0 hti1 (hti0.trans hd1)
            (by dsimp only [gridDen]; norm_num; linarith)
      · rcases le_total (1 / 4 : ℝ) t with ht_14 | ht_14
        · have hti0 : ((320 : ℤ) : ℝ) / (gridDen : ℝ) ≤ t := by
            dsimp only [gridDen]; norm_num; linarith
          have hti1 : t ≤ ((384 : ℤ) : ℝ) / (gridDen : ℝ) := by
            dsimp only [gridDen]; norm_num; linarith
          rcases le_total (5 / 8 : ℝ) d with hd_58 | hd_58
          · exact hrun 14 8 5 320 384 800 1280 (by norm_num) (by norm_num) bisect_box_3b2
              (by norm_num; linarith) hti0 hti1 (by dsimp only [gridDen]; norm_num; linarith)
              hd_1280
          · exact hrun 16 8 5 320 384 320 800 (by norm_num) (by norm_num) bisect_box_3b1
              (by norm_num; linarith) hti0 hti1 (hti0.trans hd1)
              (by dsimp only [gridDen]; norm_num; linarith)
        · rcases le_total (1 / 2 : ℝ) d with hd_12 | hd_12
          · exact hrun 16 8 5 256 320 640 1280 (by norm_num) (by norm_num) bisect_box_5
              (by norm_num; linarith) (by dsimp only [gridDen]; norm_num; linarith)
              (by dsimp only [gridDen]; norm_num; linarith)
              (by dsimp only [gridDen]; norm_num; linarith) hd_1280
          · have hd_640 : d ≤ ((640 : ℤ) : ℝ) / (gridDen : ℝ) := by
              dsimp only [gridDen]; norm_num; linarith
            rcases le_total (9 / 40 : ℝ) t with ht_940 | ht_940
            · have hti0 : ((288 : ℤ) : ℝ) / (gridDen : ℝ) ≤ t := by
                dsimp only [gridDen]; norm_num; linarith
              have hti1 : t ≤ ((320 : ℤ) : ℝ) / (gridDen : ℝ) := by
                dsimp only [gridDen]; norm_num; linarith
              rcases le_total (3 / 8 : ℝ) d with hd_38 | hd_38
              · exact hrun 18 10 5 288 320 480 640 (by norm_num) (by norm_num) bisect_box_4a2
                  (by norm_num; linarith) hti0 hti1
                  (by dsimp only [gridDen]; norm_num; linarith) hd_640
              · exact hrun 18 10 5 288 320 288 480 (by norm_num) (by norm_num) bisect_box_4a1
                  (by norm_num; linarith) hti0 hti1 (hti0.trans hd1)
                  (by dsimp only [gridDen]; norm_num; linarith)
            · have hti0 : ((256 : ℤ) : ℝ) / (gridDen : ℝ) ≤ t := by
                dsimp only [gridDen]; norm_num; linarith
              have hti1 : t ≤ ((288 : ℤ) : ℝ) / (gridDen : ℝ) := by
                dsimp only [gridDen]; norm_num; linarith
              rcases le_total (3 / 8 : ℝ) d with hd_38 | hd_38
              · exact hrun 18 10 5 256 288 480 640 (by norm_num) (by norm_num) bisect_box_4b3
                  (by norm_num; linarith) hti0 hti1
                  (by dsimp only [gridDen]; norm_num; linarith) hd_640
              · rcases le_total (9 / 32 : ℝ) d with hd_932 | hd_932
                · exact hrun 18 10 5 256 288 360 480 (by norm_num) (by norm_num) bisect_box_4b2
                    (by norm_num; linarith) hti0 hti1
                    (by dsimp only [gridDen]; norm_num; linarith)
                    (by dsimp only [gridDen]; norm_num; linarith)
                · exact hrun 18 10 5 256 288 256 360 (by norm_num) (by norm_num) bisect_box_4b1
                    (by norm_num; linarith) hti0 hti1 (hti0.trans hd1)
                    (by dsimp only [gridDen]; norm_num; linarith)

/-- Strict positivity of `rayleighThetaSeriesOffsetDeriv2 σ Ts δ` on $[T_s, \infty)$ for
$\sigma, T_s > 0$. -/
theorem rayleighThetaSeriesOffsetDeriv2_pos {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : Ts ≤ δ) :
    0 < rayleighThetaSeriesOffsetDeriv2 σ Ts δ := by
  let t : ℝ := Ts / σ
  let d : ℝ := δ / σ
  have ht : 0 < t := div_pos hTs hσ
  have hd : t ≤ d := div_le_div_of_nonneg_right hδ hσ.le
  have hd_pos : 0 < d := lt_of_lt_of_le ht hd
  have hrewrite : rayleighThetaSeriesOffsetDeriv2 σ Ts δ =
      (1 / σ ^ 2) * ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d) := by
    rw [rayleighThetaSeriesOffsetDeriv2_def, ← tsum_mul_left]
    congr 1
    ext k
    dsimp only [stdGaussD2, t, d]
    have h1 : (((k : ℝ) * (Ts / σ) + δ / σ) ^ 2 - 1) *
        Real.exp (-((k : ℝ) * (Ts / σ) + δ / σ) ^ 2 / 2) =
        (((k : ℝ) * Ts + δ) ^ 2 - σ ^ 2) / σ ^ 2 *
          Real.exp (-((k : ℝ) * Ts + δ) ^ 2 / (2 * σ ^ 2)) := by
      congr 1
      · field_simp [hσ.ne']
      · congr 1
        field_simp [hσ.ne']
    rw [h1]
    ring
  rw [hrewrite]
  refine mul_pos (by positivity) ?_
  by_cases hcase : 1 ≤ t ∨ 1 < d
  · have hsumm : Summable (fun k : ℕ ↦ stdGaussD2 ((k : ℝ) * t + d)) := by
      simpa [stdGaussD2, rayleighThetaSeriesOffsetDeriv2_def] using
        summable_rayleighThetaSeriesOffsetDeriv2 zero_lt_one ht hd_pos
    have hnn : ∀ k : ℕ, 0 ≤ stdGaussD2 ((k : ℝ) * t + d) := by
      intro k
      dsimp only [stdGaussD2]
      have hx : 1 ≤ (k : ℝ) * t + d := by
        have hk0 : 0 ≤ (k : ℝ) * t := by positivity
        rcases hcase with ht1 | hd1
        · linarith
        · linarith
      exact mul_nonneg (by nlinarith) (Real.exp_pos _).le
    have h1_pos : 0 < stdGaussD2 ((1 : ℕ) * t + d) := by
      dsimp only [stdGaussD2]
      have hx : 1 < (1 : ℕ) * t + d := by
        simp only [Nat.cast_one, one_mul]
        rcases hcase with ht1 | hd1
        · linarith
        · linarith
      exact mul_pos (by nlinarith) (Real.exp_pos _)
    have hsum_ge : ∑ k ∈ ({1} : Finset ℕ), stdGaussD2 ((k : ℝ) * t + d) ≤
        ∑' k : ℕ, stdGaussD2 ((k : ℝ) * t + d) :=
      hsumm.sum_le_tsum ({1} : Finset ℕ) (fun k _ ↦ hnn k)
    rw [Finset.sum_singleton] at hsum_ge
    exact lt_of_lt_of_le h1_pos hsum_ge
  · push Not at hcase
    rcases le_total t (1 / 5 : ℝ) with ht_small | ht_mid
    · simpa [stdGaussD2] using stdGaussD2_tsum_pos_of_small ht ht_small hd hcase.2
    · exact stdGaussD2_tsum_pos_of_mid ht_mid hcase.1.le hd hcase.2

/-- Strict convexity of $\delta \mapsto \mathrm{rayleighThetaSeries}\,\sigma\,T_s\,\delta$ on
$[T_s, \infty)$ for $\sigma, T_s > 0$. -/
theorem strictConvexOn_rayleighThetaSeries_offset {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    StrictConvexOn ℝ (Set.Ici Ts) (rayleighThetaSeries σ Ts) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici Ts) ?_ ?_
  · exact fun δ hδ ↦
      (hasDerivAt_rayleighThetaSeries_offset hσ hTs
        (lt_of_lt_of_le hTs hδ)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro δ hδ
    change Ts < δ at hδ
    have hderiv_eq : EqOn (deriv (rayleighThetaSeries σ Ts))
        (rayleighThetaSeriesOffsetDeriv σ Ts) (Ioi Ts) :=
      deriv_eqOn isOpen_Ioi fun x hx ↦
        (hasDerivAt_rayleighThetaSeries_offset hσ hTs (hTs.trans hx)).hasDerivWithinAt
    have hderiv2 : HasDerivWithinAt (deriv (rayleighThetaSeries σ Ts))
        (rayleighThetaSeriesOffsetDeriv2 σ Ts δ) (Ioi Ts) δ :=
      (hasDerivAt_rayleighThetaSeriesOffsetDeriv hσ hTs (hTs.trans hδ)).hasDerivWithinAt.congr
        (fun x hx ↦ hderiv_eq hx) (hderiv_eq hδ)
    change 0 < deriv (deriv (rayleighThetaSeries σ Ts)) δ
    rw [(hderiv2.hasDerivAt (Ioi_mem_nhds hδ)).deriv]
    exact rayleighThetaSeriesOffsetDeriv2_pos hσ hTs hδ.le

/-- Convexity of $\delta \mapsto \mathrm{rayleighThetaSeries}\,\sigma\,T_s\,\delta$ on
$[T_s, \infty)$ for $\sigma, T_s > 0$. -/
theorem convexOn_rayleighThetaSeries_offset {σ Ts : ℝ} (hσ : 0 < σ) (hTs : 0 < Ts) :
    ConvexOn ℝ (Set.Ici Ts) (rayleighThetaSeries σ Ts) :=
  (strictConvexOn_rayleighThetaSeries_offset hσ hTs).convexOn

/-! ### Strict Convexity and Uniqueness of Optimal Offset $\delta^*(T_s)$ -/

/-- First derivative of $\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,
\delta$ with respect to $\delta$. -/
noncomputable def rayleighEnergyPenaltyOffsetDeriv (α β σ Ts δ : ℝ) : ℝ :=
  (α + β * Ts) * rayleighThetaSeriesOffsetDeriv σ Ts δ + β

/-- Definitional expansion of `rayleighEnergyPenaltyOffsetDeriv`. -/
theorem rayleighEnergyPenaltyOffsetDeriv_def (α β σ Ts δ : ℝ) :
    rayleighEnergyPenaltyOffsetDeriv α β σ Ts δ =
      (α + β * Ts) * rayleighThetaSeriesOffsetDeriv σ Ts δ + β :=
  rfl

/-- Second derivative of $\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,
T_s\,\delta$ with respect to $\delta$. -/
noncomputable def rayleighEnergyPenaltyOffsetDeriv2 (α β σ Ts δ : ℝ) : ℝ :=
  (α + β * Ts) * rayleighThetaSeriesOffsetDeriv2 σ Ts δ

/-- Definitional expansion of `rayleighEnergyPenaltyOffsetDeriv2`. -/
theorem rayleighEnergyPenaltyOffsetDeriv2_def (α β σ Ts δ : ℝ) :
    rayleighEnergyPenaltyOffsetDeriv2 α β σ Ts δ =
      (α + β * Ts) * rayleighThetaSeriesOffsetDeriv2 σ Ts δ :=
  rfl

/-- First derivative of `rayleighEnergyPenalty α β σ Ts` with respect to $\delta > 0$ for
$\sigma, T_s > 0$. -/
theorem hasDerivAt_rayleighEnergyPenalty_offset (α β : ℝ) {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    HasDerivAt (rayleighEnergyPenalty α β σ Ts)
      (rayleighEnergyPenaltyOffsetDeriv α β σ Ts δ) δ := by
  have hfn : rayleighEnergyPenalty α β σ Ts =
      fun y : ℝ ↦ (α + β * Ts) * rayleighThetaSeries σ Ts y -
        β * σ * Real.sqrt (Real.pi / 2) + β * y + α :=
    funext (rayleighEnergyPenalty_def α β σ Ts)
  rw [hfn, rayleighEnergyPenaltyOffsetDeriv_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ (α + β * Ts) * rayleighThetaSeries σ Ts y -
      β * σ * Real.sqrt (Real.pi / 2))
      ((α + β * Ts) * rayleighThetaSeriesOffsetDeriv σ Ts δ) δ :=
    ((hasDerivAt_rayleighThetaSeries_offset hσ hTs hδ).const_mul (α + β * Ts)).sub_const
      (β * σ * Real.sqrt (Real.pi / 2))
  have h2 : HasDerivAt (fun y : ℝ ↦ β * y) β δ := by
    simpa using (hasDerivAt_id δ).const_mul β
  exact (h1.add h2).add_const α

/-- Second derivative of `rayleighEnergyPenalty α β σ Ts` with respect to $\delta > 0$ for
$\sigma, T_s > 0$. -/
theorem hasDerivAt_rayleighEnergyPenaltyOffsetDeriv (α β : ℝ) {σ Ts δ : ℝ}
    (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : 0 < δ) :
    HasDerivAt (rayleighEnergyPenaltyOffsetDeriv α β σ Ts)
      (rayleighEnergyPenaltyOffsetDeriv2 α β σ Ts δ) δ := by
  have hfn : rayleighEnergyPenaltyOffsetDeriv α β σ Ts =
      fun y : ℝ ↦ (α + β * Ts) * rayleighThetaSeriesOffsetDeriv σ Ts y + β :=
    funext (rayleighEnergyPenaltyOffsetDeriv_def α β σ Ts)
  rw [hfn, rayleighEnergyPenaltyOffsetDeriv2_def]
  exact ((hasDerivAt_rayleighThetaSeriesOffsetDeriv hσ hTs hδ).const_mul (α + β * Ts)).add_const β

/-- Strict positivity of `rayleighEnergyPenaltyOffsetDeriv2 α β σ Ts δ` on $[T_s, \infty)$ for
$\alpha \ge 0$, $\beta > 0$, $\sigma > 0$, and $T_s > 0$. -/
theorem rayleighEnergyPenaltyOffsetDeriv2_pos {α β σ Ts δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) (hδ : Ts ≤ δ) :
    0 < rayleighEnergyPenaltyOffsetDeriv2 α β σ Ts δ := by
  rw [rayleighEnergyPenaltyOffsetDeriv2_def]
  exact mul_pos (by positivity) (rayleighThetaSeriesOffsetDeriv2_pos hσ hTs hδ)

/-- Strict convexity of $\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,
T_s\,\delta$ on $[T_s, \infty)$ for $\alpha \ge 0$, $\beta > 0$, $\sigma > 0$, and $T_s > 0$. -/
theorem strictConvexOn_rayleighEnergyPenalty_offset {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) :
    StrictConvexOn ℝ (Set.Ici Ts) (rayleighEnergyPenalty α β σ Ts) := by
  have hfn : rayleighEnergyPenalty α β σ Ts =
      (fun δ : ℝ ↦ (α + β * Ts) * rayleighThetaSeries σ Ts δ) +
        fun δ : ℝ ↦ β * δ + (α - β * σ * Real.sqrt (Real.pi / 2)) := by
    ext δ
    simp only [Pi.add_apply]
    rw [rayleighEnergyPenalty_def]
    ring
  rw [hfn]
  have hsc_theta := strictConvexOn_rayleighThetaSeries_offset hσ hTs
  have hc_pos : 0 < α + β * Ts := by positivity
  have h1 : StrictConvexOn ℝ (Set.Ici Ts)
      (fun δ : ℝ ↦ (α + β * Ts) * rayleighThetaSeries σ Ts δ) := by
    refine ⟨convex_Ici Ts, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlt := hsc_theta.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    nlinarith
  have h2 : ConvexOn ℝ (Set.Ici Ts)
      (fun δ : ℝ ↦ β * δ + (α - β * σ * Real.sqrt (Real.pi / 2))) :=
    ((convexOn_id (convex_Ici Ts)).smul hβ.le).add (convexOn_const _ (convex_Ici Ts))
  exact h1.add_convexOn h2

/-- Convexity of $\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,
\delta$ on $[T_s, \infty)$ for $\alpha \ge 0$, $\beta > 0$, $\sigma > 0$, and $T_s > 0$. -/
theorem convexOn_rayleighEnergyPenalty_offset {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) :
    ConvexOn ℝ (Set.Ici Ts) (rayleighEnergyPenalty α β σ Ts) :=
  (strictConvexOn_rayleighEnergyPenalty_offset hα hβ hσ hTs).convexOn

/-- Existence and uniqueness of the optimal initial offset $\delta^*(T_s) \in [T_s, \infty)$
minimizing $\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,\delta$
for any fixed $T_s > 0$, $\alpha \ge 0$, $\beta > 0$, and $\sigma > 0$. -/
theorem existsUnique_rayleighOptOffset {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) :
    ∃! δ : ℝ, δ ∈ Set.Ici Ts ∧ IsMinOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) δ := by
  obtain ⟨δ, hδ_mem, hδ_min⟩ := exists_isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs
  refine ⟨δ, ⟨hδ_mem, hδ_min⟩, ?_⟩
  rintro δ' ⟨hδ'_mem, hδ'_min⟩
  by_contra! hne
  have hsc := strictConvexOn_rayleighEnergyPenalty_offset hα hβ hσ hTs
  have hmid_mem : (1 / 2 : ℝ) • δ' + (1 / 2 : ℝ) • δ ∈ Set.Ici Ts :=
    (convex_Ici Ts) hδ'_mem hδ_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 hδ'_mem hδ_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : rayleighEnergyPenalty α β σ Ts δ' = rayleighEnergyPenalty α β σ Ts δ :=
    le_antisymm (hδ'_min hδ_mem) (hδ_min hδ'_mem)
  have hmin_mid : rayleighEnergyPenalty α β σ Ts δ ≤
      rayleighEnergyPenalty α β σ Ts ((1 / 2 : ℝ) • δ' + (1 / 2 : ℝ) • δ) :=
    hδ_min hmid_mem
  simp only [smul_eq_mul] at hlt hmin_mid
  linarith

/-- Unique optimal initial offset $\delta^*(T_s) \ge T_s$ minimizing
$\delta \mapsto \mathrm{rayleighEnergyPenalty}\,\alpha\,\beta\,\sigma\,T_s\,\delta$ for fixed
$T_s > 0$, $\alpha \ge 0$, $\beta > 0$, and $\sigma > 0$ (and $0$ outside the valid domain). -/
noncomputable def rayleighOptOffset (α β σ Ts : ℝ) : ℝ :=
  if h : 0 ≤ α ∧ 0 < β ∧ 0 < σ ∧ 0 < Ts then
    Classical.choose (existsUnique_rayleighOptOffset h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else 0

/-- Definitional expansion of `rayleighOptOffset`. -/
theorem rayleighOptOffset_def (α β σ Ts : ℝ) :
    rayleighOptOffset α β σ Ts =
      if h : 0 ≤ α ∧ 0 < β ∧ 0 < σ ∧ 0 < Ts then
        Classical.choose (existsUnique_rayleighOptOffset h.1 h.2.1 h.2.2.1 h.2.2.2).exists
      else 0 :=
  rfl

/-- Feasibility $T_s \le \mathrm{rayleighOptOffset}\,\alpha\,\beta\,\sigma\,T_s$ for $\alpha \ge 0$,
$\beta > 0$, $\sigma > 0$, and $T_s > 0$. -/
theorem rayleighOptOffset_mem {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) :
    rayleighOptOffset α β σ Ts ∈ Set.Ici Ts := by
  have h : 0 ≤ α ∧ 0 < β ∧ 0 < σ ∧ 0 < Ts := ⟨hα, hβ, hσ, hTs⟩
  rw [rayleighOptOffset_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_rayleighOptOffset hα hβ hσ hTs).exists).1

/-- Global optimality of `rayleighOptOffset α β σ Ts` over $[T_s, \infty)$. -/
theorem isMinOn_rayleighEnergyPenalty_offset {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts) :
    IsMinOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) (rayleighOptOffset α β σ Ts) := by
  have h : 0 ≤ α ∧ 0 < β ∧ 0 < σ ∧ 0 < Ts := ⟨hα, hβ, hσ, hTs⟩
  rw [rayleighOptOffset_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_rayleighOptOffset hα hβ hσ hTs).exists).2

/-- Strict optimality of `rayleighOptOffset α β σ Ts` among all $\delta \in [T_s, \infty)$ with
$\delta \ne \delta^*(T_s)$. -/
theorem strictMin_rayleighEnergyPenalty_offset {α β σ Ts : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts)
    {δ : ℝ} (hδ : δ ∈ Set.Ici Ts) (hne : δ ≠ rayleighOptOffset α β σ Ts) :
    rayleighEnergyPenalty α β σ Ts (rayleighOptOffset α β σ Ts) <
      rayleighEnergyPenalty α β σ Ts δ := by
  refine lt_of_le_of_ne (isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs hδ) ?_
  intro heq
  have hmin_δ : IsMinOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) δ := by
    intro y hy
    rw [← heq]
    exact isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs hy
  exact hne ((existsUnique_rayleighOptOffset hα hβ hσ hTs).unique ⟨hδ, hmin_δ⟩
    ⟨rayleighOptOffset_mem hα hβ hσ hTs, isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs⟩)

/-- Uniqueness characterization: any minimizer on $[T_s, \infty)$ equals
`rayleighOptOffset α β σ Ts`. -/
theorem rayleighOptOffset_eq_of_isMinOn {α β σ Ts δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hσ : 0 < σ) (hTs : 0 < Ts)
    (hδ : δ ∈ Set.Ici Ts) (hmin : IsMinOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) δ) :
    rayleighOptOffset α β σ Ts = δ :=
  (existsUnique_rayleighOptOffset hα hβ hσ hTs).unique
    ⟨rayleighOptOffset_mem hα hβ hσ hTs, isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs⟩
    ⟨hδ, hmin⟩

/-- Probabilistic existence and uniqueness of the optimal initial offset $\delta^*(T_s) \ge T_s$
minimizing expected energy penalty for a fixed sampling interval $T_s > 0$ under a Rayleigh TTE
law. -/
theorem existsUnique_energyPenalty_rayleighMeasure_offset {α : ℝ} (hα : 0 ≤ α)
    {β : ℝ} (hβ : 0 < β) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : HasLaw T (rayleighMeasure σ) P) {Ts : ℝ} (hTs : 0 < Ts) :
    ∃! δ : ℝ, ∃ hδ : Ts ≤ δ,
      ∀ δ' : ℝ, (hδ' : Ts ≤ δ') →
        energyPenalty α β ⟨Ts, δ, hTs, hδ⟩ T P ≤
          energyPenalty α β ⟨Ts, δ', hTs, hδ'⟩ T P := by
  have hσ : 0 < σ := pos_of_hasLaw_rayleighMeasure hT
  refine ⟨rayleighOptOffset α β σ Ts,
    ⟨rayleighOptOffset_mem hα hβ hσ hTs, fun δ' hδ' ↦ ?_⟩, ?_⟩
  · rw [energyPenalty_rayleighMeasure_offset α β
        ⟨Ts, rayleighOptOffset α β σ Ts, hTs, rayleighOptOffset_mem hα hβ hσ hTs⟩ hT,
      energyPenalty_rayleighMeasure_offset α β ⟨Ts, δ', hTs, hδ'⟩ hT]
    exact isMinOn_rayleighEnergyPenalty_offset hα hβ hσ hTs hδ'
  · rintro δ ⟨hδ, hmin⟩
    have hmin' : IsMinOn (rayleighEnergyPenalty α β σ Ts) (Set.Ici Ts) δ := by
      intro δ' hδ'
      exact (by
        rw [← energyPenalty_rayleighMeasure_offset α β ⟨Ts, δ, hTs, hδ⟩ hT,
          ← energyPenalty_rayleighMeasure_offset α β ⟨Ts, δ', hTs, hδ'⟩ hT]
        exact hmin δ' hδ' :
        rayleighEnergyPenalty α β σ Ts δ ≤ rayleighEnergyPenalty α β σ Ts δ')
    exact (rayleighOptOffset_eq_of_isMinOn hα hβ hσ hTs hδ hmin').symm

end Papers.arxiv_2109_09474
