module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved Markov chains", arXiv:2102.05597, https://arxiv.org/abs/2102.05597. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05597.Curvature
public import Papers.arxiv_2102_05597.EntropicCutoff

import PaperLib.Probability.MarkovChain.RelaxationTime
import Papers.arxiv_2102_05597.MainResults

/-!
# Universal Curvature Upper Bounds and Positive-Curvature Cutoff Refinement

Formalization of universal curvature upper bounds and the positive-curvature cutoff refinement from
Justin Salez, *Cutoff for non-negatively curved Markov chains* (`arXiv:2102.05597v2`):

1. **Universal curvature upper bounds**: every irreducible stochastic matrix with symmetric support
   on $|X| \ge 2$ states has Ollivier–Ricci curvature $\kappa \le 2$ and Bakry–Émery curvature
   $\kappa \le \gamma(P, \pi) \le 2$ (Lichnerowicz inequality).
2. **Positive-curvature cutoff refinement**:
   for irreducible chains with symmetric support on $|X_n| \ge 3$ states and positive curvature
   lower bounds $\kappa_n > 0$, the weaker condition
   $t_{\mathrm{mix}}(\varepsilon) \gg t_{\mathrm{rel}}\log \Delta / \sqrt{\kappa}$ implies ratio
   cutoff, continuous-time cutoff, and the quantitative window bound
   $t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \lesssim
   t_{\mathrm{rel}}\log \Delta / \sqrt{\kappa}$.

## Main declarations

* **Universal curvature upper bounds**:
  `ollivierRicci_le_two_of_card_ge_two`,
  `bakryEmery_le_spectralGap_of_card_ge_two`,
  `curvature_le_two_of_card_ge_two`.
* **Positive-curvature cutoff refinement**:
  `hasRatioCutoff_of_pos_curvature`,
  `hasContCutoff_of_pos_curvature`,
  `exists_eventually_ctmcMixingTime_sub_le_of_pos_curvature`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`), Sections 1.3 and
2.3:
* `\label{rk:refinement1}` & `\label{rk:refinement2}`:
  `ollivierRicci_le_two_of_card_ge_two`,
  `bakryEmery_le_spectralGap_of_card_ge_two`,
  `curvature_le_two_of_card_ge_two`,
  `hasRatioCutoff_of_pos_curvature`,
  `hasContCutoff_of_pos_curvature`,
  `exists_eventually_ctmcMixingTime_sub_le_of_pos_curvature`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory



/-! ### 1. Universal curvature upper bounds -/

section CurvatureUpperBounds

/-- Every irreducible stochastic matrix with symmetric support on at least $2$ states has
Ollivier–Ricci curvature at most $2$. -/
theorem ollivierRicci_le_two_of_card_ge_two {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hcard : 2 ≤ Fintype.card X) {κ : ℝ}
    (hOR : (HasOllivierRicciLowerBound P) hSymm κ) : κ ≤ 2 := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  obtain ⟨w, _⟩ :=
    (supportGraph_connected_of_isIrreducible hSymm hIrr).exists_walk_length_eq_dist u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ y _ hxy _ =>
    let f : X → ℝ := fun z ↦ if z = u then 1 else 0
    have hflip : (lipNorm P) hSymm f ≤ 1 := by
      rw [lipNorm_le_iff P hSymm f zero_le_one]
      intro a b _
      dsimp only [f]
      by_cases ha : a = u <;> by_cases hb : b = u <;> simp [ha, hb]
    have hdist1 : ((supportDist P) hSymm u y : ℝ) = 1 := by
      rw [(supportDist_eq_one_iff_adj P hSymm).mpr hxy, Nat.cast_one]
    have hbound : ∀ t : ℝ, 0 < t → 2 * Real.exp (-t) - 1 ≤ Real.exp (-κ * t) := fun t ht ↦ by
      have hdiag : Real.exp (-t) ≤ (heatKernel P) t u u := by
        have h0 := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦
          mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
            ((hP.pow k).nonneg u u)) (hasSum_heatKernel_poisson P t u u)
        simpa using h0
      have hy_le : (heatKernel P) t y u ≤ 1 - Real.exp (-t) := by
        have hdy : Real.exp (-t) ≤ (heatKernel P) t y y := by
          have h0 := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦
            mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _)))
              ((hP.pow k).nonneg y y)) (hasSum_heatKernel_poisson P t y y)
          simpa using h0
        have hpair : (heatKernel P) t y u + (heatKernel P) t y y ≤ 1 := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({u, y} : Finset X))
            (Finset.subset_univ _) fun z _ _ ↦ (isStochasticMatrix_heatKernel hP ht.le).nonneg y z
          rw [Finset.sum_pair hxy.ne, (isStochasticMatrix_heatKernel hP ht.le).row_sum y] at hsub
          exact hsub
        linarith
      have hkr := sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr
        (isProbDist_heatKernel_row hP ht.le u) (isProbDist_heatKernel_row hP ht.le y) f
      have hsum_f (a : X) : ∑ z : X, (heatKernel P) t a z * f z = (heatKernel P) t a u := by
        simp [f]
      rw [hsum_f u, hsum_f y] at hkr
      have hW := hOR t ht.le u y
      rw [hdist1, mul_one] at hW
      have h1 : (lipNorm P) hSymm f * (wassersteinDist P) hSymm ((heatKernel P) t u)
          ((heatKernel P) t y) ≤ Real.exp (-κ * t) := by
        calc (lipNorm P) hSymm f * (wassersteinDist P) hSymm ((heatKernel P) t u)
              ((heatKernel P) t y)
            ≤ 1 * Real.exp (-κ * t) :=
              mul_le_mul hflip hW (wassersteinDist_nonneg _ _ _ _) zero_le_one
          _ = Real.exp (-κ * t) := one_mul _
      linarith
    let g : ℝ → ℝ := fun t ↦ (2 * Real.exp (-t) - 1) - Real.exp (-κ * t)
    have hg0 : g 0 = 0 := by simp [g]; norm_num
    have hd_g : HasDerivAt g (κ - 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (-κ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-κ)).exp
      exact (((h1.const_mul 2).sub_const 1).sub h2).congr_deriv (by ring)
    have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (0 + t) - g 0) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht
      rw [zero_add, hg0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
        (by dsimp only [g]; linarith [hbound t ht])
    have hle := le_of_tendsto hd_g.tendsto_slope_zero_right hnonpos
    linarith

/-- **Lichnerowicz upper bound for Bakry–Émery curvature**: every irreducible stochastic matrix
on at least $2$ states with Bakry–Émery curvature $\mathrm{CD}(\kappa, \infty)$ satisfies
$\kappa \le \gamma(P, \pi)$ (hence $\kappa \le 2$). -/
theorem bakryEmery_le_spectralGap_of_card_ge_two {X : Type*} [Fintype X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hcard : 2 ≤ Fintype.card X) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {κ : ℝ} (hBE : (HasBakryEmeryLowerBound P) κ) :
    κ ≤ (spectralGap P) π := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hπ_pos := IsProbDist.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat hπ
  have hsub := (hasBakryEmeryLowerBound_iff_subcomm hP κ).mp hBE
  have hdir_bound : ∀ (f : X → ℝ) (t : ℝ), 0 ≤ t →
      (dirichletForm P) π ((heatKernel P) t *ᵥ f) ≤ Real.exp (-2 * κ * t)
          * (dirichletForm P) π f := by
    intro f t ht
    rw [dirichletForm_def, dirichletForm_def]
    calc ∑ x : X, π x * (carreDuChamp P) ((heatKernel P) t *ᵥ f) ((heatKernel P) t *ᵥ f) x
        ≤ ∑ x : X, π x * (Real.exp (-2 * κ * t) *
            ((heatKernel P) t *ᵥ fun y ↦ (carreDuChamp P) f f y) x) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hsub t ht f x) (hπ.nonneg x)
      _ = Real.exp (-2 * κ * t) *
            ∑ x : X, π x * ((heatKernel P) t *ᵥ fun y ↦ (carreDuChamp P) f f y) x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = Real.exp (-2 * κ * t) * ∑ y : X, π y * (carreDuChamp P) f f y := by
          congr 1
          simp only [mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hstat_t := congrFun (vecMul_heatKernel_eq_self hstat t) y
          simp only [vecMul, dotProduct] at hstat_t
          calc ∑ x : X, π x * ((heatKernel P) t x y * (carreDuChamp P) f f y)
              = (∑ x : X, π x * (heatKernel P) t x y) * (carreDuChamp P) f f y := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
            _ = π y * (carreDuChamp P) f f y := by rw [hstat_t]
  let _ : MeasurableSpace X := ⊤
  let K : Kernel X X := toMarkovKernel hP
  have hinv := invariant_toMarkovKernel_probDistMeasure hP hπ hstat
  have hpoinc : ∀ f : X → ℝ, κ * expectedVar π f ≤ (dirichletForm P) π f := by
    intro f
    rcases le_or_gt κ 0 with hκ0 | hκ_pos
    · exact (mul_nonpos_of_nonpos_of_nonneg hκ0 (expectedVar_nonneg hπ.nonneg f)).trans
        (dirichletForm_nonneg hP hπ.nonneg f)
    · have hbm : IsBoundedMeasurable f := isBoundedMeasurable_of_discrete f
      have hvar_t : ∀ t : ℝ, 0 ≤ t →
          expectedVar π f - expectedVar π ((heatKernel P) t *ᵥ f) ≤
            ((1 - Real.exp (-2 * κ * t)) / κ) * (dirichletForm P) π f := by
        intro t ht
        have hstep : ∀ x : X,
            ((heatKernel P) t *ᵥ fun y ↦ (f y) ^ 2) x - (((heatKernel P) t *ᵥ f) x) ^ 2 =
              ∫ u in (0 : ℝ)..t, 2 * ((heatKernel P) u *ᵥ
                fun z ↦ (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                  ((heatKernel P) (t - u) *ᵥ f) z) x := fun x ↦ by
          have h := poissonSemigroup_sq_sub_sq_eq_integral K hbm t x
          rw [poissonSemigroup_toMarkovKernel hP t (fun y ↦ (f y) ^ 2),
            poissonSemigroup_toMarkovKernel hP t f] at h
          rw [h]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [poissonSemigroup_toMarkovKernel hP (t - u) f,
            ← carreDuChamp_eq_markovCarreDuChamp hP, poissonSemigroup_toMarkovKernel hP u]
        have hsum_lhs : expectedVar π f - expectedVar π ((heatKernel P) t *ᵥ f) =
            ∑ x : X, π x * (((heatKernel P) t *ᵥ fun y ↦ (f y) ^ 2) x -
              (((heatKernel P) t *ᵥ f) x) ^ 2) := by
          rw [expectedVar_eq_sub_sq hπ f, expectedVar_eq_sub_sq hπ ((heatKernel P) t *ᵥ f)]
          have hinv_f (g : X → ℝ) :
              ∑ x : X, π x * ((heatKernel P) t *ᵥ g) x = ∑ y : X, π y * g y := by
            simp only [mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hs := congrFun (vecMul_heatKernel_eq_self hstat t) y
            simp only [vecMul, dotProduct] at hs
            calc ∑ x : X, π x * ((heatKernel P) t x y * g y)
                = (∑ x : X, π x * (heatKernel P) t x y) * g y := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
              _ = π y * g y := by rw [hs]
          have h1 := hinv_f (fun y ↦ (f y) ^ 2)
          have h2 := hinv_f f
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [h1, h2]
          ring
        have hcont_x : ∀ x : X, Continuous (fun u : ℝ ↦
            π x * (2 * ((heatKernel P) u *ᵥ fun z ↦ (carreDuChamp P)
              ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f) z) x)) := fun x ↦ by
          refine continuous_const.mul (continuous_const.mul ?_)
          have heq : (fun u : ℝ ↦ ((heatKernel P) u *ᵥ fun z ↦ (carreDuChamp P)
              ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f) z) x) =
              fun u : ℝ ↦ poissonSemigroup K u (markovCarreDuChamp K
                (poissonSemigroup K (t - u) f) (poissonSemigroup K (t - u) f)) x := by
            ext u
            rw [poissonSemigroup_toMarkovKernel hP (t - u) f,
              ← carreDuChamp_eq_markovCarreDuChamp hP, poissonSemigroup_toMarkovKernel hP u]
          rw [heq]
          exact continuous_iff_continuousAt.mpr fun u ↦
            (hasDerivAt_poissonSemigroup_markovCarreDuChamp K hbm t u x).continuousAt
        have hsum_int : expectedVar π f - expectedVar π ((heatKernel P) t *ᵥ f) =
            ∫ u in (0 : ℝ)..t, 2 * (dirichletForm P) π ((heatKernel P) (t - u) *ᵥ f) := by
          rw [hsum_lhs]
          have h1 : ∑ x : X, π x * (((heatKernel P) t *ᵥ fun y ↦ (f y) ^ 2) x -
              (((heatKernel P) t *ᵥ f) x) ^ 2) =
              ∑ x : X, ∫ u in (0 : ℝ)..t, π x * (2 * ((heatKernel P) u *ᵥ fun z ↦
                (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                  ((heatKernel P) (t - u) *ᵥ f) z) x) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [hstep x, ← intervalIntegral.integral_const_mul]
          rw [h1, ← intervalIntegral.integral_finsetSum fun x _ ↦
            (hcont_x x).intervalIntegrable 0 t]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          have hinv_u : ∑ x : X, π x * ((heatKernel P) u *ᵥ fun z ↦
              (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f) z) x =
              (dirichletForm P) π ((heatKernel P) (t - u) *ᵥ f) := by
            rw [dirichletForm_def]
            simp only [mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            have hs := congrFun (vecMul_heatKernel_eq_self hstat u) z
            simp only [vecMul, dotProduct] at hs
            calc ∑ x : X, π x * ((heatKernel P) u x z *
                    (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f) z)
                = (∑ x : X, π x * (heatKernel P) u x z) *
                    (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f)
                        z := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
              _ = π z * (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                    ((heatKernel P) (t - u) *ᵥ f) z := by rw [hs]
          calc ∑ x : X, π x * (2 * ((heatKernel P) u *ᵥ fun z ↦
                  (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f) z) x)
              = 2 * ∑ x : X, π x * ((heatKernel P) u *ᵥ fun z ↦
                  (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                    ((heatKernel P) (t - u) *ᵥ f) z) x := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
            _ = 2 * (dirichletForm P) π ((heatKernel P) (t - u) *ᵥ f) := by rw [hinv_u]
        rw [hsum_int]
        have hcont_dir : Continuous (fun u : ℝ ↦
            2 * (dirichletForm P) π ((heatKernel P) (t - u) *ᵥ f)) := by
          have heq : (fun u : ℝ ↦ 2 * (dirichletForm P) π ((heatKernel P) (t - u) *ᵥ f)) =
              fun u : ℝ ↦ ∑ x : X, π x * (2 * ((heatKernel P) u *ᵥ fun z ↦
                (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f)
                    z) x) := by
            ext u
            rw [dirichletForm_def, Finset.mul_sum]
            have hinv_u : ∑ x : X, π x * ((heatKernel P) u *ᵥ fun z ↦
                (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f) ((heatKernel P) (t - u) *ᵥ f) z) x =
                ∑ z : X, π z * (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                  ((heatKernel P) (t - u) *ᵥ f) z := by
              simp only [mulVec, dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              have hs := congrFun (vecMul_heatKernel_eq_self hstat u) z
              simp only [vecMul, dotProduct] at hs
              calc ∑ x : X, π x * ((heatKernel P) u x z *
                      (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                          ((heatKernel P) (t - u) *ᵥ f) z)
                  = (∑ x : X, π x * (heatKernel P) u x z) *
                      (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                          ((heatKernel P) (t - u) *ᵥ f) z := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
                _ = π z * (carreDuChamp P) ((heatKernel P) (t - u) *ᵥ f)
                      ((heatKernel P) (t - u) *ᵥ f) z := by rw [hs]
            rw [← Finset.mul_sum, ← hinv_u, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
          rw [heq]; exact continuous_finsetSum _ fun x _ ↦ hcont_x x
        have hcont_rhs : Continuous (fun u : ℝ ↦
            2 * Real.exp (-2 * κ * (t - u)) * (dirichletForm P) π f) :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const
        have hmono := intervalIntegral.integral_mono_on ht (hcont_dir.intervalIntegrable 0 t)
          (hcont_rhs.intervalIntegrable 0 t (μ := volume)) fun u hu ↦ by
            have := hdir_bound f (t - u) (sub_nonneg.mpr hu.2)
            linarith
        refine hmono.trans_eq ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun s ↦ Real.exp (-2 * κ * s)) t,
          sub_self, sub_zero, two_mul_integral_exp_eq_localConcFactor,
          localConcFactor_of_ne_zero hκ_pos.ne', show -2 * t * κ = -2 * κ * t by ring]
      have hvar_zero : Tendsto (fun t : ℝ ↦ expectedVar π ((heatKernel P) t *ᵥ f)) atTop (𝓝 0) := by
        have hγ_pos := spectralGap_pos_of_isIrreducible hP hIrr hπ hstat
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * (spectralGap P) π * t) * expectedVar π f)
            atTop (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * (spectralGap P) π * t)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
          simpa using h0.mul_const (expectedVar π f)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
          (Eventually.of_forall fun t ↦ expectedVar_nonneg hπ.nonneg _) ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [expectedVar_eq_kernel_stationaryVar hπ, ← poissonSemigroup_toMarkovKernel hP t f,
          expectedVar_eq_kernel_stationaryVar hπ, spectralGap_eq_kernel_spectralGap hP hπ hstat]
        exact stationaryVar_poissonSemigroup_le hinv f ht
      have hrhs_tend :
          Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-2 * κ * t)) / κ) * (dirichletForm P) π f)
            atTop (𝓝 ((1 / κ) * (dirichletForm P) π f)) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * κ * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        have hsub0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * κ * t)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        simpa [one_div] using (hsub0.div_const κ).mul_const ((dirichletForm P) π f)
      have hlhs_tend : Tendsto (fun t : ℝ ↦ expectedVar π f - expectedVar π ((heatKernel P) t *ᵥ f))
          atTop (𝓝 (expectedVar π f)) := by
        simpa using (tendsto_const_nhds (x := expectedVar π f)).sub hvar_zero
      have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hvar_t t ht)
      have hmul := mul_le_mul_of_nonneg_left hlim hκ_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hκ_pos.ne', one_mul] at hmul
  have hex : ∃ f : X → ℝ, 0 < expectedVar π f := by
    obtain ⟨x₀, x₁, hxne⟩ := exists_pair_ne X
    refine ⟨fun x ↦ if x = x₀ then 1 else 0, ?_⟩
    rw [expectedVar_eq_sub_sq hπ]
    have hmean : ∑ x : X, π x * (if x = x₀ then (1 : ℝ) else 0) = π x₀ := by simp
    have hsq : ∑ x : X, π x * (if x = x₀ then (1 : ℝ) else 0) ^ 2 = π x₀ := by simp
    rw [hmean, hsq]
    have hlt1 : π x₀ < 1 := by
      have hsum : π x₀ + π x₁ ≤ 1 := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := ({x₀, x₁} : Finset X))
          (Finset.subset_univ _) fun z _ _ ↦ hπ.nonneg z
        rwa [Finset.sum_pair hxne, hπ.sum_eq_one] at hsub
      linarith [hπ_pos x₁]
    nlinarith [hπ_pos x₀]
  rw [spectralGap_eq_kernel_spectralGap hP hπ hstat,
    hinv.le_spectralGap_iff_isPoincareConstant (by
      simpa only [expectedVar_eq_kernel_stationaryVar hπ] using hex),
    Kernel.isPoincareConstant_iff]
  intro f
  rw [← expectedVar_eq_kernel_stationaryVar hπ,
    ← dirichletForm_eq_kernel_dirichletEnergy hP hπ hstat]
  exact hpoinc f

/-- Every irreducible stochastic matrix with symmetric support on at least $2$ states and
curvature lower bound $\kappa$ (Ollivier–Ricci or Bakry–Émery) satisfies $\kappa \le 2$. -/
theorem curvature_le_two_of_card_ge_two {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hcard : 2 ≤ Fintype.card X) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {κ : ℝ} (hcurv : (HasCurvatureLowerBound P) hSymm κ) :
    κ ≤ 2 := by
  rcases hcurv with hOR | hBE
  · exact ollivierRicci_le_two_of_card_ge_two hSymm hP hIrr hcard hOR
  · exact (bakryEmery_le_spectralGap_of_card_ge_two hP hIrr hcard hπ hstat hBE).trans
      (spectralGap_le_two hP hπ hstat)

end CurvatureUpperBounds

/-! ### 2. Positive-curvature cutoff refinement -/

section PositiveCurvatureRefinement

private lemma tendsto_div_sqrt_relaxTime_of_pos_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    {κ : ℕ → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hκ : ∀ n, 0 < κ n) (hCurv : ∀ n, (HasCurvatureLowerBound (P n)) (hSymm n) (κ n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n)) {ε : ℝ}
    (hdiv_κ : Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
      ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)))
      atTop atTop) :
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)))
      atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := Real.sqrt (1 / 2) * Real.log 2 / Real.sqrt 2
  have hc : 0 < c := by positivity
  refine tendsto_atTop_mono (fun n ↦ ?_) (Tendsto.const_mul_atTop hc hdiv_κ)
  have hhalf := half_le_relaxTime_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have htrel_pos : 0 < (relaxTime (P n)) (π n) := by linarith
  have hsq_pos : 0 < Real.sqrt ((relaxTime (P n)) (π n)) := Real.sqrt_pos.mpr htrel_pos
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity (P n)) (hSymm n)) :=
    Real.log_le_log (by norm_num) (two_le_sparsity (hSymm n) (hP n) (hIrr n) (hcard n))
  have hκ2 : κ n ≤ 2 := curvature_le_two_of_card_ge_two (hSymm n) (hP n) (hIrr n)
    (by have := hcard n; omega) (hπ n) (hstat n) (hCurv n)
  have hsqκ_pos : 0 < Real.sqrt (κ n) := Real.sqrt_pos.mpr (hκ n)
  have hden_pos : 0 < (relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) /
      Real.sqrt (κ n) := div_pos (mul_pos htrel_pos (hlog2.trans_le hlog_ge)) hsqκ_pos
  have hle_den : c * Real.sqrt ((relaxTime (P n)) (π n)) ≤
      (relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n) := by
    have h1 : Real.sqrt (1 / 2) * Real.sqrt ((relaxTime (P n)) (π n)) ≤ (relaxTime (P n)) (π n)
        := by
      calc Real.sqrt (1 / 2) * Real.sqrt ((relaxTime (P n)) (π n))
          ≤ Real.sqrt ((relaxTime (P n)) (π n)) * Real.sqrt ((relaxTime (P n)) (π n)) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhalf) hsq_pos.le
        _ = (relaxTime (P n)) (π n) := Real.mul_self_sqrt htrel_pos.le
    have h2 : (Real.sqrt 2)⁻¹ ≤ (Real.sqrt (κ n))⁻¹ :=
      inv_anti₀ hsqκ_pos (Real.sqrt_le_sqrt hκ2)
    calc c * Real.sqrt ((relaxTime (P n)) (π n))
        = (Real.sqrt (1 / 2) * Real.sqrt ((relaxTime (P n)) (π n))) *
            Real.log 2 * (Real.sqrt 2)⁻¹ := by dsimp only [c]; ring
      _ ≤ (relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) *
            (Real.sqrt (κ n))⁻¹ :=
          mul_le_mul (mul_le_mul h1 hlog_ge hlog2.le htrel_pos.le) h2
            (inv_nonneg.mpr (Real.sqrt_nonneg 2))
            (mul_nonneg htrel_pos.le (hlog2.trans_le hlog_ge).le)
      _ = (relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n) := by
          rw [div_eq_mul_inv]
  calc c * ((P n - 1).ctmcMixingTime (π n) ε /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)))
      = (P n - 1).ctmcMixingTime (π n) ε *
          (c / ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) /
            Real.sqrt (κ n))) := by ring
    _ ≤ (P n - 1).ctmcMixingTime (π n) ε * (1 / Real.sqrt ((relaxTime (P n)) (π n))) := by
        refine mul_le_mul_of_nonneg_left ?_ (ctmcMixingTime_nonneg _ _ _)
        rw [div_le_div_iff₀ hden_pos hsq_pos, one_mul]; exact hle_den
    _ = (P n - 1).ctmcMixingTime (π n) ε / Real.sqrt ((relaxTime (P n)) (π n)) := by ring

private lemma one_add_sqrt_maxRelVarentropy_le_of_pos_curvature {X : Type*} [Fintype X]
    [DecidableEq X] {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hcard : 3 ≤ Fintype.card X) {κ : ℝ} (hκ : 0 < κ)
    (hCurv : (HasCurvatureLowerBound P) hSymm κ) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {t : ℝ} (hdiam : ((supportDiam P) hSymm : ℝ) / 4 ≤ t) :
    1 + Real.sqrt ((maxRelVarentropy P) π t) ≤
      (Real.sqrt 2 / Real.log 2 + 3 * (1 + 1 / Real.log 2)) *
        (Real.log ((sparsity P) hSymm) / Real.sqrt κ) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ((sparsity P) hSymm) :=
    Real.log_le_log (by norm_num) (two_le_sparsity hSymm hP hIrr hcard)
  have hκ2 : κ ≤ 2 := curvature_le_two_of_card_ge_two hSymm hP hIrr (by omega) hπ hstat hCurv
  have hsqκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have ht_nn : 0 ≤ t := le_trans (by positivity) hdiam
  have hvar : (maxRelVarentropy P) π t ≤ (1 / κ) * (3 * (1 + Real.log ((sparsity P) hSymm))) ^ 2 :=
    maxRelVarentropy_le_inv_kappa_mul_lipNorm_sq hP hIrr hκ hCurv π ht_nn fun o ↦
      lipNorm_log_heatKernel_div_le hSymm hP hIrr (by omega) hπ hstat o hdiam
  have h1log : 1 + Real.log ((sparsity P) hSymm) ≤
      (1 + 1 / Real.log 2) * Real.log ((sparsity P) hSymm) := by
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log ((sparsity P) hSymm) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlog_ge
    linarith
  have hsqrt_v : Real.sqrt ((maxRelVarentropy P) π t) ≤
      3 * (1 + 1 / Real.log 2) * (Real.log ((sparsity P) hSymm) / Real.sqrt κ) := by
    calc Real.sqrt ((maxRelVarentropy P) π t)
        ≤ Real.sqrt ((1 / κ) * (3 * (1 + Real.log ((sparsity P) hSymm))) ^ 2) :=
          Real.sqrt_le_sqrt hvar
      _ = Real.sqrt (1 / κ) * Real.sqrt ((3 * (1 + Real.log ((sparsity P) hSymm))) ^ 2) :=
          Real.sqrt_mul (one_div_nonneg.mpr hκ.le) _
      _ = (1 / Real.sqrt κ) * (3 * (1 + Real.log ((sparsity P) hSymm))) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
      _ ≤ (1 / Real.sqrt κ) * (3 * ((1 + 1 / Real.log 2) * Real.log ((sparsity P) hSymm))) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hsqκ_pos.le)
      _ = 3 * (1 + 1 / Real.log 2) * (Real.log ((sparsity P) hSymm) / Real.sqrt κ) := by ring
  have h1_le : 1 ≤ (Real.sqrt 2 / Real.log 2) * (Real.log ((sparsity P) hSymm) / Real.sqrt κ) := by
    have h2 : Real.sqrt κ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hκ2
    rw [show (Real.sqrt 2 / Real.log 2) * (Real.log ((sparsity P) hSymm) / Real.sqrt κ) =
        (Real.sqrt 2 * Real.log ((sparsity P) hSymm)) / (Real.log 2 * Real.sqrt κ) by ring,
      one_le_div (mul_pos hlog2 hsqκ_pos)]
    nlinarith
  linarith

/-- **Positive-curvature cutoff refinement (ratio cutoff)**: for a sequence of irreducible Markov
chains with symmetric support on $|X_n| \ge 3$ states and positive curvature lower bounds
$\kappa_n > 0$, if $t_{\mathrm{mix}}(\varepsilon) \gg t_{\mathrm{rel}} \log \Delta / \sqrt{\kappa}$
for every $\varepsilon \in (0, 1)$, then the sequence exhibits ratio cutoff
(`HasRatioCutoff`). -/
theorem hasRatioCutoff_of_pos_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    {κ : ℕ → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hκ : ∀ n, 0 < κ n) (hCurv : ∀ n, (HasCurvatureLowerBound (P n)) (hSymm n) (κ n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hcond : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)))
        atTop atTop) :
    HasRatioCutoff P π := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine hasRatioCutoff_of_entropic_concentration hP hIrr hπ hstat fun ε hεhalf hε1 ↦ ?_
  have hε0 : 0 < ε := by linarith
  have hdiv_κ := hcond ε hε0 hε1
  have hsqrt_rel := tendsto_div_sqrt_relaxTime_of_pos_curvature hcard hSymm hP hIrr hκ hCurv
    hπ hstat hdiv_κ
  let K : ℝ := Real.sqrt 2 / Real.log 2 + 3 * (1 + 1 / Real.log 2)
  have hK : 0 < K := by positivity
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (inv_pos.mpr hK) hdiv_κ)
  filter_upwards [eventually_diam_div_four_le_ctmcMixingTime hcard hSymm hP hIrr hπ hstat
    hε0 hε1 hsqrt_rel] with n hdiam
  have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have hsum := one_add_sqrt_maxRelVarentropy_le_of_pos_curvature (hSymm n) (hP n) (hIrr n)
    (hcard n) (hκ n) (hCurv n) (hπ n) (hstat n) hdiam
  have hden_le : (relaxTime (P n)) (π n) *
      (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))) ≤
      K * ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)) := by
    calc (relaxTime (P n)) (π n) *
            (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))
        ≤ (relaxTime (P n)) (π n) *
            (K * (Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n))) :=
          mul_le_mul_of_nonneg_left hsum htrel_pos.le
      _ = K * ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) /
            Real.sqrt (κ n)) := by ring
  have hsqrt_nn : 0 ≤ Real.sqrt
      ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)) := Real.sqrt_nonneg _
  have hden1_pos : 0 < (relaxTime (P n)) (π n) *
      (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε))) :=
    mul_pos htrel_pos (by linarith)
  calc K⁻¹ * ((P n - 1).ctmcMixingTime (π n) ε /
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)))
      = (P n - 1).ctmcMixingTime (π n) ε / (K * ((relaxTime (P n)) (π n) *
          Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n))) := by
        rw [inv_mul_eq_div, div_div, mul_comm K]
    _ ≤ (P n - 1).ctmcMixingTime (π n) ε / ((relaxTime (P n)) (π n) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n) ((P n - 1).ctmcMixingTime (π n) ε)))) :=
        div_le_div_of_nonneg_left (ctmcMixingTime_nonneg _ _ _) hden1_pos hden_le

/-- **Positive-curvature cutoff refinement (continuous-time cutoff)**: for irreducible Markov
chains with symmetric support on $|X_n| \ge 3$ states, positive curvature $\kappa_n > 0$, and
$t_{\mathrm{mix}}(\varepsilon) \gg t_{\mathrm{rel}} \log \Delta / \sqrt{\kappa}$ for all
$\varepsilon \in (0, 1)$, the worst-case total-variation profiles exhibit continuous-time cutoff at
scale $t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_of_pos_curvature {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    {κ : ℕ → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n)) (hSymm : ∀ n, (HasSymmSupport (P n)))
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hκ : ∀ n, 0 < κ n) (hCurv : ∀ n, (HasCurvatureLowerBound (P n)) (hSymm n) (κ n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hcond : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)))
        atTop atTop) :
    HasContCutoff (fun n t ↦ (P n - 1).ctmcMaxTvDist (π n) t)
      (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) :=
  hasContCutoff_of_hasRatioCutoff hP hIrr hπ hstat
    (hasRatioCutoff_of_pos_curvature hcard hSymm hP hIrr hκ hCurv hπ hstat hcond)

/-- **Positive-curvature cutoff refinement (window bound)**: under positive curvature
$\kappa_n > 0$ and $t_{\mathrm{mix}}(\eta) \gg t_{\mathrm{rel}} \log \Delta / \sqrt{\kappa}$ for
all $\eta \in (0, 1)$ on $|X_n| \ge 3$ states, for every $\varepsilon \in (0, 1/2)$ there exists
$C > 0$ such that eventually
$t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \le
C\,t_{\mathrm{rel}} \log \Delta / \sqrt{\kappa}$. -/
theorem exists_eventually_ctmcMixingTime_sub_le_of_pos_curvature {X : ℕ → Type*}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ}
    {π : ∀ n, X n → ℝ} {κ : ℕ → ℝ} (hcard : ∀ n, 3 ≤ Fintype.card (X n))
    (hSymm : ∀ n, (HasSymmSupport (P n))) (hP : ∀ n, IsStochasticMatrix (P n))
    (hIrr : ∀ n, (P n).IsIrreducible) (hκ : ∀ n, 0 < κ n)
    (hCurv : ∀ n, (HasCurvatureLowerBound (P n)) (hSymm n) (κ n))
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hcond : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) ε /
        ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)))
        atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (P n - 1).ctmcMixingTime (π n) ε - (P n - 1).ctmcMixingTime (π n) (1 - ε) ≤
        C * ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n))
            := by
  have hε1 : ε < 1 := by linarith
  have h1ε0 : 0 < 1 - ε := by linarith
  have h1ε1 : 1 - ε < 1 := by linarith
  have hsqrt_rel := tendsto_div_sqrt_relaxTime_of_pos_curvature hcard hSymm hP hIrr hκ hCurv
    hπ hstat (hcond (1 - ε) h1ε0 h1ε1)
  let K : ℝ := Real.sqrt 2 / Real.log 2 + 3 * (1 + 1 / Real.log 2)
  refine ⟨(2 / ε ^ 2) * K, by positivity, ?_⟩
  filter_upwards [eventually_diam_div_four_le_ctmcMixingTime hcard hSymm hP hIrr hπ hstat
    h1ε0 h1ε1 hsqrt_rel] with n hdiam
  have hwin := ctmcMixingTime_sub_le_of_maxRelVarentropy (hP n) (hIrr n) (hπ n) (hstat n) hε0 hε1
  have htrel_pos := relaxTime_pos_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
  have hsum := one_add_sqrt_maxRelVarentropy_le_of_pos_curvature (hSymm n) (hP n) (hIrr n)
    (hcard n) (hκ n) (hCurv n) (hπ n) (hstat n) hdiam
  calc (P n - 1).ctmcMixingTime (π n) ε - (P n - 1).ctmcMixingTime (π n) (1 - ε)
      ≤ (2 * (relaxTime (P n)) (π n) / ε ^ 2) *
          (1 + Real.sqrt ((maxRelVarentropy (P n)) (π n)
            ((P n - 1).ctmcMixingTime (π n) (1 - ε)))) := hwin
    _ ≤ (2 * (relaxTime (P n)) (π n) / ε ^ 2) *
          (K * (Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 / ε ^ 2) * K *
          ((relaxTime (P n)) (π n) * Real.log ((sparsity (P n)) (hSymm n)) / Real.sqrt (κ n)) := by
        ring

end PositiveCurvatureRefinement


end Papers.arxiv_2102_05597
