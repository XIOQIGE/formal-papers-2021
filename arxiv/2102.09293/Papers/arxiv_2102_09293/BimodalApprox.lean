module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal, "Convolution of a symmetric
   log-concave distribution and a symmetric bimodal distribution can have any number of modes",
   arXiv:2102.09293, https://arxiv.org/abs/2102.09293, DOI:
   https://doi.org/10.1016/j.spl.2021.109082. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2102_09293.DiscreteCase
public import Papers.arxiv_2102_09293.StepConv

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Smooth Symmetric Bimodal Density Approximation

This module formalizes the smooth symmetric bimodal density approximation
(`ContinuousCase.tex`, ``) from Section 4 of Charles Arnal's paper
*Convolution of a symmetric log-concave distribution and a symmetric bimodal distribution can
have any number of modes* (`arXiv:2102.09293`).

For every integer `n ≥ 1` and approximation index `N : ℕ`, we construct an explicit smooth
symmetric probability density `smoothBimodalDensity n N` (`g_n^N`) on `ℝ` by smoothing the
unit-cell indicators of `stepExtend (discreteBimodalPMF n)` (`\Phi(q_n)`) across transition
windows of half-width `δ_N = (4 (N + 1))⁻¹` via `Real.smoothTransition`, adding the decaying
smooth strictly bimodal tail `(N + 1)⁻¹ exp(-((x^2 - a_n^2)^2))` for `a_n = bimodalPeakPos n`,
and normalizing by total mass.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2102_09293`:

- **Explicit smooth bimodal family `g_n^N`**: `smoothBimodalDensity`,
  `smoothBimodalDensity_def`, `smoothBimodalDensity_neg`, `contDiff_smoothBimodalDensity`,
  `even_smoothBimodalDensity`, `smoothBimodalDensity_pos`,
  `isProbabilityDensity_smoothBimodalDensity`, `abs_smoothBimodalDensity_le`,
  `sSup_abs_smoothBimodalDensity_le`.
- **Global strict bimodality and `L¹` convergence**: `strictMonoOn_smoothBimodalDensity_Iic`,
  `strictAntiOn_smoothBimodalDensity_Icc_neg`, `strictMonoOn_smoothBimodalDensity_Icc_pos`,
  `strictAntiOn_smoothBimodalDensity_Ici`, `isStrictlyNModal_smoothBimodalDensity`,
  `isContinuousNModal_smoothBimodalDensity`, `integrable_sub_smoothBimodalDensity`,
  `tendsto_l1_smoothBimodalDensity`, `exists_smooth_even_bimodal_approx`.

## Source correspondence

- `ContinuousCase.tex` (``,
  `arXiv:2102.09293`): `smoothBimodalDensity`, `isProbabilityDensity_smoothBimodalDensity`,
  `contDiff_smoothBimodalDensity`, `even_smoothBimodalDensity`,
  `tendsto_l1_smoothBimodalDensity`, `abs_smoothBimodalDensity_le`,
  `sSup_abs_smoothBimodalDensity_le`, `strictMonoOn_smoothBimodalDensity_Iic`,
  `strictAntiOn_smoothBimodalDensity_Icc_neg`, `strictMonoOn_smoothBimodalDensity_Icc_pos`,
  `strictAntiOn_smoothBimodalDensity_Ici`, `isStrictlyNModal_smoothBimodalDensity`,
  `isContinuousNModal_smoothBimodalDensity`, `exists_smooth_even_bimodal_approx`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2102_09293

/-! ### 1. Smooth Step Transition and Unit-Mass Smooth Cell Bumps -/

section SmoothCellBumps

private lemma smoothTransition_add_sub (u : ℝ) :
    Real.smoothTransition u + Real.smoothTransition (1 - u) = 1 := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - u)) (expNegInvGlue u), ← add_div,
    div_self (Real.smoothTransition.pos_denom u).ne']

private noncomputable def stepWidth (N : ℕ) : ℝ := (4 * ((N : ℝ) + 1))⁻¹

private lemma stepWidth_pos (N : ℕ) : 0 < stepWidth N := by dsimp only [stepWidth]; positivity

private lemma stepWidth_le_quarter (N : ℕ) : stepWidth N ≤ 1 / 4 := by
  dsimp only [stepWidth]; rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])

private noncomputable def smoothStep (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t + δ) / (2 * δ))

private lemma contDiff_smoothStep (δ : ℝ) : ContDiff ℝ ∞ (smoothStep δ) := by
  unfold smoothStep
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (by fun_prop)

private lemma smoothStep_nonneg (δ t : ℝ) : 0 ≤ smoothStep δ t := Real.smoothTransition.nonneg _

private lemma smoothStep_le_one (δ t : ℝ) : smoothStep δ t ≤ 1 := Real.smoothTransition.le_one _

private lemma monotone_smoothStep {δ : ℝ} (hδ : 0 < δ) : Monotone (smoothStep δ) := fun _ _ hxy ↦
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))

private lemma smoothStep_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) : smoothStep δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma smoothStep_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : smoothStep δ t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

private lemma smoothStep_neg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    smoothStep δ (-t) = 1 - smoothStep δ t := by
  dsimp only [smoothStep]
  have h2 : (2 * δ : ℝ) ≠ 0 := by positivity
  rw [show (-t + δ) / (2 * δ) = 1 - (t + δ) / (2 * δ) by field_simp; ring,
    eq_sub_iff_add_eq', smoothTransition_add_sub]

private noncomputable def unitBump (k : ℤ) (δ x : ℝ) : ℝ :=
  smoothStep δ (x - (k : ℝ) + 1 / 2) - smoothStep δ (x - (k : ℝ) - 1 / 2)

private lemma contDiff_unitBump (k : ℤ) (δ : ℝ) : ContDiff ℝ ∞ (unitBump k δ) := by
  unfold unitBump
  exact ((contDiff_smoothStep δ).comp (by fun_prop)).sub
    ((contDiff_smoothStep δ).comp (by fun_prop))

private lemma unitBump_nonneg {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (x : ℝ) : 0 ≤ unitBump k δ x :=
  sub_nonneg.mpr (monotone_smoothStep hδ (by linarith))

private lemma unitBump_neg {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (x : ℝ) :
    unitBump (-k) δ (-x) = unitBump k δ x := by
  dsimp only [unitBump]
  rw [Int.cast_neg, show -x - -(k : ℝ) + 1 / 2 = -(x - (k : ℝ) - 1 / 2) by ring,
    show -x - -(k : ℝ) - 1 / 2 = -(x - (k : ℝ) + 1 / 2) by ring,
    smoothStep_neg hδ, smoothStep_neg hδ]
  ring

private lemma unitBump_eq_zero_of_le {δ x : ℝ} {k : ℤ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hx : x ≤ (k : ℝ) - 1) : unitBump k δ x = 0 := by
  dsimp only [unitBump]
  rw [smoothStep_eq_zero hδ (by linarith), smoothStep_eq_zero hδ (by linarith), sub_zero]

private lemma unitBump_eq_zero_of_ge {δ x : ℝ} {k : ℤ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hx : (k : ℝ) + 1 ≤ x) : unitBump k δ x = 0 := by
  dsimp only [unitBump]
  rw [smoothStep_eq_one hδ (by linarith), smoothStep_eq_one hδ (by linarith), sub_self]

private lemma integrable_unitBump {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (k : ℤ) :
    Integrable (unitBump k δ) volume := by
  refine (contDiff_unitBump k δ).continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (k : ℝ) - 1) (b := (k : ℝ) + 1)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  exact ⟨le_of_not_gt fun hlt ↦ hx (unitBump_eq_zero_of_le hδ hδ4 hlt.le),
    le_of_not_gt fun hgt ↦ hx (unitBump_eq_zero_of_ge hδ hδ4 hgt.le)⟩

private lemma integral_unitBump {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (k : ℤ) :
    ∫ x : ℝ, unitBump k δ x = 1 := by
  have hshift : (fun x : ℝ ↦ unitBump k δ x) = fun x : ℝ ↦ unitBump 0 δ (x - (k : ℝ)) := by
    ext x; simp only [unitBump, Int.cast_zero, sub_zero]
  rw [hshift, MeasureTheory.integral_sub_right_eq_self (unitBump 0 δ) (k : ℝ)]
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (-1 : ℝ) 1 → unitBump 0 δ x = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    exact hx.elim (fun h ↦ unitBump_eq_zero_of_le hδ hδ4 (by simpa using h))
      fun h ↦ unitBump_eq_zero_of_ge hδ hδ4 (by simpa using h.le)
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (smoothStep δ) := (contDiff_smoothStep δ).continuous
  have hsub : (fun x : ℝ ↦ unitBump 0 δ x) =
      fun x : ℝ ↦ smoothStep δ (x + 1 / 2) - smoothStep δ (x - 1 / 2) := by ext x; simp [unitBump]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ smoothStep δ (x + 1 / 2)) volume (-1) 1 :=
    (hcont.comp (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ smoothStep δ (x - 1 / 2)) volume (-1) 1 :=
    (hcont.comp (by fun_prop)).intervalIntegrable _ _
  rw [hsub, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right]
  norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (c := (3 / 2 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := -(3 / 2 : ℝ)) (b := -(1 / 2 : ℝ)) (c := (1 / 2 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hright : ∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), smoothStep δ x = 1 := by
    have heq : Set.EqOn (smoothStep δ) (fun _ ↦ (1 : ℝ)) (Set.uIcc (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      intro x hx; rw [Set.uIcc_of_le (by norm_num)] at hx
      exact smoothStep_eq_one hδ (by linarith [hx.1, hδ4])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  have hleft : ∫ x in -(3 / 2 : ℝ)..-(1 / 2 : ℝ), smoothStep δ x = 0 := by
    have heq : Set.EqOn (smoothStep δ) (fun _ ↦ (0 : ℝ))
        (Set.uIcc (-(3 / 2 : ℝ)) (-(1 / 2 : ℝ))) := by
      intro x hx; rw [Set.uIcc_of_le (by norm_num)] at hx
      exact smoothStep_eq_zero hδ (by linarith [hx.2, hδ4])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  linarith

end SmoothCellBumps

/-! ### 2. Smooth Staircase Approximation `smoothStaircase` -/

section SmoothStaircase

private noncomputable def smoothStaircase (n N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
    discreteBimodalPMF n k * unitBump k (stepWidth N) x

private lemma contDiff_smoothStaircase (n N : ℕ) : ContDiff ℝ ∞ (smoothStaircase n N) := by
  unfold smoothStaircase
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_unitBump k (stepWidth N))

private lemma even_smoothStaircase (n N : ℕ) : (smoothStaircase n N).Even := fun x ↦ by
  dsimp only [smoothStaircase]
  refine Finset.sum_equiv (Equiv.neg ℤ)
    (fun k ↦ by simp only [Finset.mem_Icc, Equiv.neg_apply]; omega) fun k _ ↦ ?_
  simp only [Equiv.neg_apply]
  rw [even_discreteBimodalPMF n k, ← unitBump_neg (stepWidth_pos N) (-k) x, neg_neg]

private lemma integrable_smoothStaircase (n N : ℕ) : Integrable (smoothStaircase n N) volume := by
  unfold smoothStaircase
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_unitBump (stepWidth_pos N) (stepWidth_le_quarter N) k).const_mul _

private lemma integral_smoothStaircase {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∫ x : ℝ, smoothStaircase n N x = 1 := by
  unfold smoothStaircase
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_unitBump (stepWidth_pos N) (stepWidth_le_quarter N) k).const_mul _]
  have hterm : ∀ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
      ∫ x : ℝ, discreteBimodalPMF n k * unitBump k (stepWidth N) x = discreteBimodalPMF n k :=
    fun k _ ↦ by rw [integral_const_mul,
      integral_unitBump (stepWidth_pos N) (stepWidth_le_quarter N) k, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have htsum := (isDiscretePMF_discreteBimodalPMF hn).tsum_eq_one
  rw [tsum_eq_sum (s := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)))] at htsum
  · exact htsum
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact discreteBimodalPMF_eq_zero_of_gt hn (by rw [lt_abs]; omega)

private lemma smoothStaircase_apply_Icc {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    smoothStaircase n N x =
      discreteBimodalPMF n k +
        (discreteBimodalPMF n (k + 1) - discreteBimodalPMF n k) *
          smoothStep (stepWidth N) (x - (k : ℝ) - 1 / 2) := by
  classical
  let S : Finset ℤ := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  let P : Finset ℤ := {k, k + 1}
  have hzero1 : ∀ j ∈ S ∪ P, j ∉ S →
      discreteBimodalPMF n j * unitBump j (stepWidth N) x = 0 := fun j _ hjS ↦ by
    rw [Finset.mem_Icc] at hjS
    rw [discreteBimodalPMF_eq_zero_of_gt hn (by rw [lt_abs]; omega), zero_mul]
  have hzero2 : ∀ j ∈ S ∪ P, j ∉ P →
      discreteBimodalPMF n j * unitBump j (stepWidth N) x = 0 := fun j _ hjP ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hjP
    have hbj : unitBump j (stepWidth N) x = 0 := by
      rcases lt_or_gt_of_ne hjP.1 with hlt | hgt
      · have hjle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
        exact unitBump_eq_zero_of_ge (stepWidth_pos N) (stepWidth_le_quarter N) (hjle.trans hx.1)
      · have h2r : ((k + 2 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show k + 2 ≤ j by omega)
        push_cast at h2r
        exact unitBump_eq_zero_of_le (stepWidth_pos N) (stepWidth_le_quarter N)
          (hx.2.trans (by linarith))
    rw [hbj, mul_zero]
  dsimp only [smoothStaircase]
  rw [Finset.sum_subset Finset.subset_union_left hzero1,
    ← Finset.sum_subset Finset.subset_union_right hzero2, Finset.sum_pair (by omega)]
  have hδ := stepWidth_pos N
  have hδ4 := stepWidth_le_quarter N
  have hb_k : unitBump k (stepWidth N) x = 1 - smoothStep (stepWidth N) (x - (k : ℝ) - 1 / 2) := by
    dsimp only [unitBump]; rw [smoothStep_eq_one hδ (by linarith [hx.1])]
  have hb_k1 : unitBump (k + 1) (stepWidth N) x =
      smoothStep (stepWidth N) (x - (k : ℝ) - 1 / 2) := by
    dsimp only [unitBump]; push_cast
    rw [smoothStep_eq_zero (t := x - ((k : ℝ) + 1) - 1 / 2) hδ (by linarith [hx.2, hδ4]),
      sub_zero, show x - ((k : ℝ) + 1) + 1 / 2 = x - (k : ℝ) - 1 / 2 by ring]
  rw [hb_k, hb_k1]; ring

private lemma smoothStaircase_nonneg {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (x : ℝ) :
    0 ≤ smoothStaircase n N x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg ((isDiscretePMF_discreteBimodalPMF hn).nonneg k)
    (unitBump_nonneg (stepWidth_pos N) k x)

private lemma smoothStaircase_le_one {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (x : ℝ) :
    smoothStaircase n N x ≤ 1 := by
  let k : ℤ := ⌊x⌋
  have hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  rw [smoothStaircase_apply_Icc hn N hx]
  have hpmf := isDiscretePMF_discreteBimodalPMF hn
  nlinarith [hpmf.nonneg k, hpmf.le_one k, hpmf.nonneg (k + 1), hpmf.le_one (k + 1),
    smoothStep_nonneg (stepWidth N) (x - (k : ℝ) - 1 / 2),
    smoothStep_le_one (stepWidth N) (x - (k : ℝ) - 1 / 2)]

private lemma monotoneOn_Icc_nat_of_step {f : ℝ → ℝ} (d : ℕ)
    (hstep : ∀ k : ℕ, k < d → MonotoneOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1))) :
    MonotoneOn f (Set.Icc 0 (d : ℝ)) := by
  induction d with
  | zero =>
    intro x hx y hy _
    rw [Nat.cast_zero, Set.Icc_self, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  | succ d ih =>
    have hprev : MonotoneOn f (Set.Icc 0 (d : ℝ)) := ih fun k hk ↦ hstep k (by omega)
    have hlast : MonotoneOn f (Set.Icc (d : ℝ) ((d : ℝ) + 1)) := hstep d (by omega)
    intro x hx y hy hxy
    rw [Nat.cast_succ] at hx hy
    rcases le_total y (d : ℝ) with hyd | hdy
    · exact hprev ⟨hx.1, hxy.trans hyd⟩ ⟨hy.1, hyd⟩ hxy
    · rcases le_total (d : ℝ) x with hdx | hxd
      · exact hlast ⟨hdx, hx.2⟩ ⟨hdy, hy.2⟩ hxy
      · exact (hprev ⟨hx.1, hxd⟩ ⟨Nat.cast_nonneg d, le_rfl⟩ hxd).trans
          (hlast ⟨le_rfl, by linarith⟩ ⟨hdy, hy.2⟩ hdy)

private lemma antitoneOn_Icc_shift_of_step {f : ℝ → ℝ} (m₀ : ℝ) (d : ℕ)
    (hstep : ∀ k : ℕ, AntitoneOn f (Set.Icc (m₀ + (k : ℝ)) (m₀ + (k : ℝ) + 1))) :
    AntitoneOn f (Set.Icc m₀ (m₀ + (d : ℝ))) := by
  induction d with
  | zero =>
    intro x hx y hy _
    rw [Nat.cast_zero, add_zero, Set.Icc_self, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  | succ d ih =>
    have hlast : AntitoneOn f (Set.Icc (m₀ + (d : ℝ)) (m₀ + (d : ℝ) + 1)) := hstep d
    intro x hx y hy hxy
    rw [Nat.cast_succ, ← add_assoc] at hx hy
    rcases le_total y (m₀ + (d : ℝ)) with hyd | hdy
    · exact ih ⟨hx.1, hxy.trans hyd⟩ ⟨hy.1, hyd⟩ hxy
    · rcases le_total (m₀ + (d : ℝ)) x with hdx | hxd
      · exact hlast ⟨hdx, hx.2⟩ ⟨hdy, hy.2⟩ hxy
      · exact (hlast ⟨le_rfl, by linarith⟩ ⟨hdy, hy.2⟩ hdy).trans
          (ih ⟨hx.1, hxd⟩ ⟨by linarith [Nat.cast_nonneg (α := ℝ) d], le_rfl⟩ hxd)

private lemma monotoneOn_smoothStaircase_Icc {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    MonotoneOn (smoothStaircase n N) (Set.Icc 0 (bimodalPeakPos n : ℝ)) := by
  refine monotoneOn_Icc_nat_of_step (bimodalPeakPos n) fun k hk x hx y hy hxy ↦ ?_
  have hxk : x ∈ Set.Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ) + 1) := by simpa using hx
  have hyk : y ∈ Set.Icc ((k : ℤ) : ℝ) (((k : ℤ) : ℝ) + 1) := by simpa using hy
  rw [smoothStaircase_apply_Icc hn N hxk, smoothStaircase_apply_Icc hn N hyk]
  have hdiff : 0 ≤ discreteBimodalPMF n ((k : ℤ) + 1) - discreteBimodalPMF n (k : ℤ) :=
    sub_nonneg.mpr (discreteBimodalPMF_mono_nonneg hn (Nat.cast_nonneg k) (by omega)
      (by exact_mod_cast hk))
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (monotone_smoothStep (stepWidth_pos N) (by linarith)) hdiff) _

private lemma antitoneOn_smoothStaircase_Ici {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    AntitoneOn (smoothStaircase n N) (Set.Ici (bimodalPeakPos n : ℝ)) := by
  have hstep : ∀ k : ℕ, AntitoneOn (smoothStaircase n N)
      (Set.Icc ((bimodalPeakPos n : ℝ) + (k : ℝ)) ((bimodalPeakPos n : ℝ) + (k : ℝ) + 1)) := by
    intro k x hx y hy hxy
    let m : ℤ := (bimodalPeakPos n : ℤ) + (k : ℤ)
    have hcast : (m : ℝ) = (bimodalPeakPos n : ℝ) + (k : ℝ) := by simp [m]
    rw [smoothStaircase_apply_Icc hn N (by rwa [hcast]),
      smoothStaircase_apply_Icc hn N (by rwa [hcast])]
    have hdiff : discreteBimodalPMF n (m + 1) - discreteBimodalPMF n m ≤ 0 :=
      sub_nonpos.mpr (discreteBimodalPMF_anti_peak hn (by omega) (by omega))
    have hτ := monotone_smoothStep (stepWidth_pos N)
      (show x - (m : ℝ) - 1 / 2 ≤ y - (m : ℝ) - 1 / 2 by linarith)
    linarith [mul_le_mul_of_nonpos_left hτ hdiff]
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  let d : ℕ := ⌈y - (bimodalPeakPos n : ℝ)⌉₊
  have hyd : y ≤ (bimodalPeakPos n : ℝ) + (d : ℝ) := by
    linarith [Nat.le_ceil (y - (bimodalPeakPos n : ℝ))]
  exact antitoneOn_Icc_shift_of_step (bimodalPeakPos n : ℝ) d hstep
    ⟨hx, hxy.trans hyd⟩ ⟨hy, hyd⟩ hxy

private lemma abs_smoothStaircase_sub_stepExtend_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (x : ℝ) :
    |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| ≤
      ∑ k ∈ Finset.Icc (-(2 * (n : ℤ)) - 1) (2 * (n : ℤ)),
        (Set.Icc ((k : ℝ) + 1 / 2 - stepWidth N) ((k : ℝ) + 1 / 2 + stepWidth N)).indicator
          (1 : ℝ → ℝ) x := by
  let W : Finset ℤ := Finset.Icc (-(2 * (n : ℤ)) - 1) (2 * (n : ℤ))
  let δ : ℝ := stepWidth N
  have hδ : 0 < δ := stepWidth_pos N
  have hW_nonneg : ∀ k : ℤ,
      0 ≤ (Set.Icc ((k : ℝ) + 1 / 2 - δ) ((k : ℝ) + 1 / 2 + δ)).indicator (1 : ℝ → ℝ) x :=
    fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  by_cases hdiff : smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x = 0
  · rw [hdiff, abs_zero]
    exact Finset.sum_nonneg fun k _ ↦ hW_nonneg k
  · let k : ℤ := ⌊x⌋
    have hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
    have hstep_val : stepExtend (discreteBimodalPMF n) x =
        if x ≤ (k : ℝ) + 1 / 2 then discreteBimodalPMF n k else discreteBimodalPMF n (k + 1) := by
      split_ifs with hhalf
      · exact stepExtend_apply_of_mem_Ioc ⟨by linarith [hx.1], hhalf⟩
      · exact stepExtend_apply_of_mem_Ioc ⟨by push_cast; linarith, by push_cast; linarith [hx.2]⟩
    have hkW : k ∈ W := by
      by_contra hk_not
      rw [Finset.mem_Icc] at hk_not
      apply hdiff
      rw [smoothStaircase_apply_Icc hn N hx, hstep_val,
        discreteBimodalPMF_eq_zero_of_gt hn (by rw [lt_abs]; omega),
        discreteBimodalPMF_eq_zero_of_gt hn (by rw [lt_abs]; omega)]
      split_ifs <;> ring
    have hx_win : x ∈ Set.Icc ((k : ℝ) + 1 / 2 - δ) ((k : ℝ) + 1 / 2 + δ) := by
      refine ⟨le_of_not_gt fun hlt ↦ hdiff ?_, le_of_not_gt fun hgt ↦ hdiff ?_⟩
      · rw [smoothStaircase_apply_Icc hn N hx, hstep_val,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : x ≤ (k : ℝ) + 1 / 2) h,
          smoothStep_eq_zero hδ (by linarith)]; ring
      · rw [smoothStaircase_apply_Icc hn N hx, hstep_val,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
          smoothStep_eq_one hδ (by linarith)]; ring
    have habs_le : |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| ≤ 1 := by
      have hpmf := isDiscretePMF_discreteBimodalPMF hn
      have hs0 := smoothStaircase_nonneg hn N x
      have hs1 := smoothStaircase_le_one hn N x
      have he0 := stepExtend_nonneg hpmf.nonneg x
      have he1 : stepExtend (discreteBimodalPMF n) x ≤ 1 := by
        rw [stepExtend_eq_ceil]; exact hpmf.le_one _
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| ≤ 1 := habs_le
      _ = (Set.Icc ((k : ℝ) + 1 / 2 - δ) ((k : ℝ) + 1 / 2 + δ)).indicator (1 : ℝ → ℝ) x := by
          rw [Set.indicator_of_mem hx_win, Pi.one_apply]
      _ ≤ ∑ j ∈ W,
            (Set.Icc ((j : ℝ) + 1 / 2 - δ) ((j : ℝ) + 1 / 2 + δ)).indicator (1 : ℝ → ℝ) x :=
          Finset.single_le_sum (fun j _ ↦ hW_nonneg j) hkW

private lemma tendsto_l1_smoothStaircase {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ ↦ ∫ x : ℝ, |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x|)
      atTop (𝓝 0) := by
  let W : Finset ℤ := Finset.Icc (-(2 * (n : ℤ)) - 1) (2 * (n : ℤ))
  have hstep_int : Integrable (stepExtend (discreteBimodalPMF n)) volume :=
    (isProbabilityDensity_stepExtend (isDiscretePMF_discreteBimodalPMF hn)).integrable
  have hub : ∀ N : ℕ,
      ∫ x : ℝ, |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| ≤
        (W.card : ℝ) * (2 * stepWidth N) := by
    intro N
    let δ : ℝ := stepWidth N
    have hδ : 0 < δ := stepWidth_pos N
    have hind_int : ∀ k : ℤ, Integrable
        ((Set.Icc ((k : ℝ) + 1 / 2 - δ) ((k : ℝ) + 1 / 2 + δ)).indicator (1 : ℝ → ℝ)) volume :=
      fun k ↦ (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
    have hle := integral_mono ((integrable_smoothStaircase n N).sub hstep_int).abs
      (integrable_finsetSum W fun k _ ↦ hind_int k)
      (abs_smoothStaircase_sub_stepExtend_le hn N)
    rw [integral_finsetSum W fun k _ ↦ hind_int k] at hle
    have hterm : ∀ k ∈ W, ∫ x : ℝ,
        (Set.Icc ((k : ℝ) + 1 / 2 - δ) ((k : ℝ) + 1 / 2 + δ)).indicator (1 : ℝ → ℝ) x =
          2 * δ := fun k _ ↦ by
      rw [integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc,
        show ((k : ℝ) + 1 / 2 + δ) - ((k : ℝ) + 1 / 2 - δ) = 2 * δ by ring,
        ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hle
    exact hle
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hwidth : Tendsto (fun N : ℕ ↦ (W.card : ℝ) * (2 * stepWidth N)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ (W.card : ℝ) * (2 * stepWidth N)) =
        fun N : ℕ ↦ ((W.card : ℝ) * (2⁻¹ : ℝ)) * ((N : ℝ) + 1)⁻¹ := by
      ext N
      dsimp only [stepWidth]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [heq, ← mul_zero ((W.card : ℝ) * (2⁻¹ : ℝ))]
    exact hinv.const_mul _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwidth
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hub

end SmoothStaircase

/-! ### 3. Smooth Strictly Bimodal Tail `bimodalTail` -/

section BimodalTail

private noncomputable def bimodalTail (a x : ℝ) : ℝ := Real.exp (-((x ^ 2 - a ^ 2) ^ 2))

private lemma contDiff_bimodalTail (a : ℝ) : ContDiff ℝ ∞ (bimodalTail a) := by
  unfold bimodalTail; fun_prop

private lemma even_bimodalTail (a : ℝ) : (bimodalTail a).Even := fun x ↦ by
  dsimp only [bimodalTail]; rw [neg_sq]

private lemma bimodalTail_pos (a x : ℝ) : 0 < bimodalTail a x := Real.exp_pos _

private lemma bimodalTail_le_one (a x : ℝ) : bimodalTail a x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma integrable_bimodalTail (a : ℝ) : Integrable (bimodalTail a) volume := by
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (a ^ 2 + 1 / 4))).mono'
    (contDiff_bimodalTail a).continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (bimodalTail_pos a x).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x ^ 2 - a ^ 2 - 1 / 2)])

private lemma strictMonoOn_bimodalTail_Icc {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (bimodalTail a) (Set.Icc 0 a) := by
  intro x hx y hy hxy
  dsimp only [bimodalTail]
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  have hx2_lt_y2 : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have hy2_le_a2 : y ^ 2 ≤ a ^ 2 := by nlinarith [hy.1, hy.2, ha]
  nlinarith [mul_pos_of_neg_of_neg (show (x ^ 2 - a ^ 2) - (y ^ 2 - a ^ 2) < 0 by linarith)
    (show (x ^ 2 - a ^ 2) + (y ^ 2 - a ^ 2) < 0 by linarith)]

private lemma strictAntiOn_bimodalTail_Ici {a : ℝ} (ha : 0 ≤ a) :
    StrictAntiOn (bimodalTail a) (Set.Ici a) := by
  intro x hx y hy hxy
  dsimp only [bimodalTail]
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  rw [Set.mem_Ici] at hx hy
  have ha2_le_x2 : a ^ 2 ≤ x ^ 2 := by nlinarith
  have hx2_lt_y2 : x ^ 2 < y ^ 2 := by nlinarith
  nlinarith [mul_pos (show 0 < (y ^ 2 - a ^ 2) - (x ^ 2 - a ^ 2) by linarith)
    (show 0 < (y ^ 2 - a ^ 2) + (x ^ 2 - a ^ 2) by linarith)]

end BimodalTail

/-! ### 4. Normalized Smooth Bimodal Density `smoothBimodalDensity` (``) -/

section SmoothBimodalDensity

private noncomputable def rawSmoothBimodal (n N : ℕ) (x : ℝ) : ℝ :=
  smoothStaircase n N x + ((N : ℝ) + 1)⁻¹ * bimodalTail (bimodalPeakPos n) x

/-- Smooth symmetric bimodal probability density `g_n^N` on `ℝ` approximating
`stepExtend (discreteBimodalPMF n)` in `L¹` as `N → ∞`, with strict modes at
`± bimodalPeakPos n` and valley at `0`. -/
noncomputable def smoothBimodalDensity (n N : ℕ) (x : ℝ) : ℝ :=
  let δ : ℝ := (4 * ((N : ℝ) + 1))⁻¹
  let ψ : ℝ → ℝ := fun y ↦
    ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
      discreteBimodalPMF n k *
        (Real.smoothTransition ((y - (k : ℝ) + 1 / 2 + δ) / (2 * δ)) -
          Real.smoothTransition ((y - (k : ℝ) - 1 / 2 + δ) / (2 * δ)))
  let w : ℝ → ℝ := fun y ↦ Real.exp (-((y ^ 2 - (bimodalPeakPos n : ℝ) ^ 2) ^ 2))
  (ψ x + ((N : ℝ) + 1)⁻¹ * w x) / ∫ y : ℝ, (ψ y + ((N : ℝ) + 1)⁻¹ * w y)

theorem smoothBimodalDensity_def (n N : ℕ) (x : ℝ) :
    smoothBimodalDensity n N x =
      let δ : ℝ := (4 * ((N : ℝ) + 1))⁻¹
      let ψ : ℝ → ℝ := fun y ↦
        ∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
          discreteBimodalPMF n k *
            (Real.smoothTransition ((y - (k : ℝ) + 1 / 2 + δ) / (2 * δ)) -
              Real.smoothTransition ((y - (k : ℝ) - 1 / 2 + δ) / (2 * δ)))
      let w : ℝ → ℝ := fun y ↦ Real.exp (-((y ^ 2 - (bimodalPeakPos n : ℝ) ^ 2) ^ 2))
      (ψ x + ((N : ℝ) + 1)⁻¹ * w x) / ∫ y : ℝ, (ψ y + ((N : ℝ) + 1)⁻¹ * w y) := (rfl)

private lemma smoothBimodalDensity_eq_raw (n N : ℕ) (x : ℝ) :
    smoothBimodalDensity n N x = rawSmoothBimodal n N x / ∫ y : ℝ, rawSmoothBimodal n N y := (rfl)

private lemma contDiff_rawSmoothBimodal (n N : ℕ) : ContDiff ℝ ∞ (rawSmoothBimodal n N) :=
  (contDiff_smoothStaircase n N).add
    (contDiff_const.mul (contDiff_bimodalTail (bimodalPeakPos n)))

private lemma even_rawSmoothBimodal (n N : ℕ) : (rawSmoothBimodal n N).Even := fun x ↦ by
  dsimp only [rawSmoothBimodal]
  rw [even_smoothStaircase n N x, even_bimodalTail (bimodalPeakPos n) x]

private lemma integrable_rawSmoothBimodal (n N : ℕ) : Integrable (rawSmoothBimodal n N) volume :=
  (integrable_smoothStaircase n N).add
    ((integrable_bimodalTail (bimodalPeakPos n)).const_mul _)

private lemma integral_rawSmoothBimodal {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∫ y : ℝ, rawSmoothBimodal n N y =
      1 + ((N : ℝ) + 1)⁻¹ * ∫ y : ℝ, bimodalTail (bimodalPeakPos n) y := by
  dsimp only [rawSmoothBimodal]
  rw [integral_add (integrable_smoothStaircase n N)
      ((integrable_bimodalTail (bimodalPeakPos n)).const_mul _),
    integral_smoothStaircase hn N, integral_const_mul]

private lemma one_le_integral_rawSmoothBimodal {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    1 ≤ ∫ y : ℝ, rawSmoothBimodal n N y := by
  rw [integral_rawSmoothBimodal hn N]
  have hint : 0 ≤ ∫ y : ℝ, bimodalTail (bimodalPeakPos n) y :=
    integral_nonneg fun y ↦ (bimodalTail_pos _ y).le
  linarith [mul_nonneg (show 0 ≤ ((N : ℝ) + 1)⁻¹ by positivity) hint]

/-- Every `smoothBimodalDensity n N` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_smoothBimodalDensity (n N : ℕ) : ContDiff ℝ ∞ (smoothBimodalDensity n N) :=
  (contDiff_rawSmoothBimodal n N).div_const _

@[simp, grind =]
theorem smoothBimodalDensity_neg (n N : ℕ) (x : ℝ) :
    smoothBimodalDensity n N (-x) = smoothBimodalDensity n N x := by
  rw [smoothBimodalDensity_eq_raw, smoothBimodalDensity_eq_raw, even_rawSmoothBimodal n N x]

/-- Every `smoothBimodalDensity n N` is symmetric about `0` (`Function.Even`). -/
theorem even_smoothBimodalDensity (n N : ℕ) : (smoothBimodalDensity n N).Even :=
  smoothBimodalDensity_neg n N

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is strictly positive everywhere on `ℝ`. -/
theorem smoothBimodalDensity_pos {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (x : ℝ) :
    0 < smoothBimodalDensity n N x := by
  rw [smoothBimodalDensity_eq_raw]
  exact div_pos
    (add_pos_of_nonneg_of_pos (smoothStaircase_nonneg hn N x)
      (mul_pos (by positivity) (bimodalTail_pos _ x)))
    (lt_of_lt_of_le zero_lt_one (one_le_integral_rawSmoothBimodal hn N))

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_smoothBimodalDensity {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    InformationTheory.IsProbabilityDensity (smoothBimodalDensity n N) := by
  rw [InformationTheory.isProbabilityDensity_iff]
  have hden : 0 < ∫ y : ℝ, rawSmoothBimodal n N y :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_rawSmoothBimodal hn N)
  refine ⟨fun x ↦ (smoothBimodalDensity_pos hn N x).le,
    (integrable_rawSmoothBimodal n N).div_const _, ?_⟩
  change ∫ x : ℝ, rawSmoothBimodal n N x / ∫ y : ℝ, rawSmoothBimodal n N y = 1
  rw [integral_div, div_self hden.ne']

/-- For `1 ≤ n`, `|smoothBimodalDensity n N x| ≤ 2` uniformly in `N` and `x`. -/
theorem abs_smoothBimodalDensity_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (x : ℝ) :
    |smoothBimodalDensity n N x| ≤ 2 := by
  rw [abs_of_pos (smoothBimodalDensity_pos hn N x), smoothBimodalDensity_eq_raw]
  have hden1 : 1 ≤ ∫ y : ℝ, rawSmoothBimodal n N y := one_le_integral_rawSmoothBimodal hn N
  have hinv1 : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hnum2 : rawSmoothBimodal n N x ≤ 2 := by
    dsimp only [rawSmoothBimodal]
    nlinarith [smoothStaircase_le_one hn N x, bimodalTail_le_one (bimodalPeakPos n) x,
      (bimodalTail_pos (bimodalPeakPos n) x).le]
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden1)).mpr (by linarith)

/-- For `1 ≤ n`, the supremum norm `sSup (Set.range fun x ↦ |smoothBimodalDensity n N x|)` is at
most `2` for every `N : ℕ`. -/
theorem sSup_abs_smoothBimodalDensity_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    sSup (Set.range fun x : ℝ ↦ |smoothBimodalDensity n N x|) ≤ 2 :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact abs_smoothBimodalDensity_le hn N x)

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is strictly increasing on `[0, bimodalPeakPos n]`. -/
theorem strictMonoOn_smoothBimodalDensity_Icc_pos {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    StrictMonoOn (smoothBimodalDensity n N) (Set.Icc 0 (bimodalPeakPos n : ℝ)) := by
  have hden : 0 < ∫ y : ℝ, rawSmoothBimodal n N y :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_rawSmoothBimodal hn N)
  have hinv : 0 < ((N : ℝ) + 1)⁻¹ := by positivity
  intro x hx y hy hxy
  rw [smoothBimodalDensity_eq_raw, smoothBimodalDensity_eq_raw]
  exact div_lt_div_of_pos_right
    (add_lt_add_of_le_of_lt (monotoneOn_smoothStaircase_Icc hn N hx hy hxy.le)
      (mul_lt_mul_of_pos_left (strictMonoOn_bimodalTail_Icc (Nat.cast_nonneg _) hx hy hxy) hinv))
    hden

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is strictly decreasing on `[bimodalPeakPos n, ∞)`. -/
theorem strictAntiOn_smoothBimodalDensity_Ici {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    StrictAntiOn (smoothBimodalDensity n N) (Set.Ici (bimodalPeakPos n : ℝ)) := by
  have hden : 0 < ∫ y : ℝ, rawSmoothBimodal n N y :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_rawSmoothBimodal hn N)
  have hinv : 0 < ((N : ℝ) + 1)⁻¹ := by positivity
  intro x hx y hy hxy
  rw [smoothBimodalDensity_eq_raw, smoothBimodalDensity_eq_raw]
  exact div_lt_div_of_pos_right
    (add_lt_add_of_le_of_lt (antitoneOn_smoothStaircase_Ici hn N hx hy hxy.le)
      (mul_lt_mul_of_pos_left (strictAntiOn_bimodalTail_Ici (Nat.cast_nonneg _) hx hy hxy) hinv))
    hden

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is strictly increasing on
`(-∞, -bimodalPeakPos n]`. -/
theorem strictMonoOn_smoothBimodalDensity_Iic {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    StrictMonoOn (smoothBimodalDensity n N) (Set.Iic (-(bimodalPeakPos n : ℝ))) := by
  intro x hx y hy hxy
  rw [← smoothBimodalDensity_neg n N x, ← smoothBimodalDensity_neg n N y]
  exact strictAntiOn_smoothBimodalDensity_Ici hn N
    (show (bimodalPeakPos n : ℝ) ≤ -y by linarith [Set.mem_Iic.mp hy])
    (show (bimodalPeakPos n : ℝ) ≤ -x by linarith [Set.mem_Iic.mp hx])
    (neg_lt_neg hxy)

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is strictly decreasing on `[-bimodalPeakPos n, 0]`. -/
theorem strictAntiOn_smoothBimodalDensity_Icc_neg {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    StrictAntiOn (smoothBimodalDensity n N) (Set.Icc (-(bimodalPeakPos n : ℝ)) 0) := by
  intro x hx y hy hxy
  rw [← smoothBimodalDensity_neg n N x, ← smoothBimodalDensity_neg n N y]
  exact strictMonoOn_smoothBimodalDensity_Icc_pos hn N
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (neg_lt_neg hxy)

/-- For `1 ≤ n`, `smoothBimodalDensity n N` is strictly `2`-modal (`IsStrictlyNModal 2`). -/
theorem isStrictlyNModal_smoothBimodalDensity {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    IsStrictlyNModal 2 (smoothBimodalDensity n N) :=
  isStrictlyNModal_two_of_symm (Nat.cast_pos.mpr (bimodalPeakPos_pos hn))
    (strictMonoOn_smoothBimodalDensity_Iic hn N)
    (strictAntiOn_smoothBimodalDensity_Icc_neg hn N)
    (strictMonoOn_smoothBimodalDensity_Icc_pos hn N)
    (strictAntiOn_smoothBimodalDensity_Ici hn N)

/-- For `1 ≤ n`, `smoothBimodalDensity n N` has exactly `2` continuous modes
(`IsContinuousNModal 2`). -/
theorem isContinuousNModal_smoothBimodalDensity {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    IsContinuousNModal 2 (smoothBimodalDensity n N) :=
  (isStrictlyNModal_smoothBimodalDensity hn N).isContinuousNModal

/-- For `1 ≤ n`, `smoothBimodalDensity n N - stepExtend (discreteBimodalPMF n)` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_sub_smoothBimodalDensity {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Integrable
      (fun x : ℝ ↦ smoothBimodalDensity n N x - stepExtend (discreteBimodalPMF n) x) volume :=
  (isProbabilityDensity_smoothBimodalDensity hn N).integrable.sub
    (isProbabilityDensity_stepExtend (isDiscretePMF_discreteBimodalPMF hn)).integrable

/-- For `1 ≤ n`, `smoothBimodalDensity n N` converges in `L¹(ℝ)` to
`stepExtend (discreteBimodalPMF n)` as `N → ∞`. -/
theorem tendsto_l1_smoothBimodalDensity {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun N : ℕ ↦ ∫ x : ℝ, |smoothBimodalDensity n N x - stepExtend (discreteBimodalPMF n) x|)
      atTop (𝓝 0) := by
  let Iw : ℝ := ∫ y : ℝ, bimodalTail (bimodalPeakPos n) y
  have hIw_nonneg : 0 ≤ Iw := integral_nonneg fun y ↦ (bimodalTail_pos _ y).le
  have hub : ∀ N : ℕ,
      ∫ x : ℝ, |smoothBimodalDensity n N x - stepExtend (discreteBimodalPMF n) x| ≤
        ((N : ℝ) + 1)⁻¹ * (2 * Iw) +
          ∫ x : ℝ, |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| := by
    intro N
    let ε : ℝ := ((N : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let c : ℝ := ∫ y : ℝ, rawSmoothBimodal n N y
    have hc_eq : c = 1 + ε * Iw := integral_rawSmoothBimodal hn N
    have hc1 : 1 ≤ c := one_le_integral_rawSmoothBimodal hn N
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    have hpt : ∀ x : ℝ,
        |smoothBimodalDensity n N x - stepExtend (discreteBimodalPMF n) x| ≤
          ε * (bimodalTail (bimodalPeakPos n) x + Iw * smoothStaircase n N x) +
            |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| := by
      intro x
      have hdiff_ψ : smoothBimodalDensity n N x - smoothStaircase n N x =
          ε * (bimodalTail (bimodalPeakPos n) x - Iw * smoothStaircase n N x) / c := by
        rw [smoothBimodalDensity_eq_raw, div_sub' hc_pos.ne', hc_eq]
        dsimp only [rawSmoothBimodal]; ring
      have habs_ψ : |smoothBimodalDensity n N x - smoothStaircase n N x| ≤
          ε * (bimodalTail (bimodalPeakPos n) x + Iw * smoothStaircase n N x) := by
        rw [hdiff_ψ, abs_div, abs_of_pos hc_pos, abs_mul, abs_of_pos hε]
        refine (div_le_self (by positivity) hc1).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
        have hw0 := (bimodalTail_pos (bimodalPeakPos n) x).le
        have hψ0 := mul_nonneg hIw_nonneg (smoothStaircase_nonneg hn N x)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc
        |smoothBimodalDensity n N x - stepExtend (discreteBimodalPMF n) x| =
            |(smoothBimodalDensity n N x - smoothStaircase n N x) +
              (smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x)| := by ring_nf
        _ ≤ |smoothBimodalDensity n N x - smoothStaircase n N x| +
              |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| := abs_add_le _ _
        _ ≤ ε * (bimodalTail (bimodalPeakPos n) x + Iw * smoothStaircase n N x) +
              |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x| :=
            add_le_add habs_ψ le_rfl
    have hint_tail : Integrable
        (fun x : ℝ ↦ ε * (bimodalTail (bimodalPeakPos n) x + Iw * smoothStaircase n N x))
        volume :=
      ((integrable_bimodalTail _).add ((integrable_smoothStaircase n N).const_mul Iw)).const_mul ε
    have hint_step : Integrable
        (fun x : ℝ ↦ |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x|) volume :=
      ((integrable_smoothStaircase n N).sub
        (isProbabilityDensity_stepExtend (isDiscretePMF_discreteBimodalPMF hn)).integrable).abs
    have hle := integral_mono (integrable_sub_smoothBimodalDensity hn N).abs
      (hint_tail.add hint_step) hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add hint_tail hint_step, integral_const_mul,
      integral_add (integrable_bimodalTail _) ((integrable_smoothStaircase n N).const_mul Iw),
      integral_const_mul, integral_smoothStaircase hn N, mul_one] at hle
    exact hle.trans_eq (by dsimp only [Iw, ε]; ring)
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ * (2 * Iw)) atTop (𝓝 0) := by
    rw [← zero_mul (2 * Iw)]
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _
  have hsum : Tendsto
      (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ * (2 * Iw) +
        ∫ x : ℝ, |smoothStaircase n N x - stepExtend (discreteBimodalPMF n) x|)
      atTop (𝓝 0) := by
    simpa using hinv.add (tendsto_l1_smoothStaircase hn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hub

private lemma smoothBimodalDensity_modes_of_peak_eq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (hneg : -(bimodalPeakPos n : ℝ) = a) (hpos : (bimodalPeakPos n : ℝ) = b) (N : ℕ) :
    StrictMonoOn (smoothBimodalDensity n N) (Set.Iic a) ∧
      StrictAntiOn (smoothBimodalDensity n N) (Set.Icc a 0) ∧
      StrictMonoOn (smoothBimodalDensity n N) (Set.Icc 0 b) ∧
      StrictAntiOn (smoothBimodalDensity n N) (Set.Ici b) ∧
      IsStrictlyNModal 2 (smoothBimodalDensity n N) ∧
      IsContinuousNModal 2 (smoothBimodalDensity n N) :=
  ⟨hneg ▸ strictMonoOn_smoothBimodalDensity_Iic hn N,
    hneg ▸ strictAntiOn_smoothBimodalDensity_Icc_neg hn N,
    hpos ▸ strictMonoOn_smoothBimodalDensity_Icc_pos hn N,
    hpos ▸ strictAntiOn_smoothBimodalDensity_Ici hn N,
    isStrictlyNModal_smoothBimodalDensity hn N,
    isContinuousNModal_smoothBimodalDensity hn N⟩

/-- For every integer `n ≥ 1`, there exists a sequence `g : ℕ → ℝ → ℝ` of smooth symmetric
probability densities on `ℝ` converging to `stepExtend (discreteBimodalPMF n)` in `L¹(ℝ)`,
uniformly bounded in `L^∞(ℝ)`, and strictly bimodal with modes at `±(n - 1)` when `n` is even,
`±(n - 2)` when `n > 1` is odd, and `±1` when `n = 1`. -/
theorem exists_smooth_even_bimodal_approx {n : ℕ} (hn : 1 ≤ n) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ N : ℕ, InformationTheory.IsProbabilityDensity (g N) ∧
        ContDiff ℝ ∞ (g N) ∧ (g N).Even) ∧
      Tendsto (fun N : ℕ ↦ ∫ x : ℝ, |g N x - stepExtend (discreteBimodalPMF n) x|) atTop (𝓝 0) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
        (∀ x : ℝ, |g N x| ≤ M) ∧ sSup (Set.range fun x : ℝ ↦ |g N x|) ≤ M) ∧
      (Even n → ∀ N : ℕ,
        StrictMonoOn (g N) (Set.Iic (-(n : ℝ) + 1)) ∧
        StrictAntiOn (g N) (Set.Icc (-(n : ℝ) + 1) 0) ∧
        StrictMonoOn (g N) (Set.Icc 0 ((n : ℝ) - 1)) ∧
        StrictAntiOn (g N) (Set.Ici ((n : ℝ) - 1)) ∧
        IsStrictlyNModal 2 (g N) ∧ IsContinuousNModal 2 (g N)) ∧
      (Odd n → 1 < n → ∀ N : ℕ,
        StrictMonoOn (g N) (Set.Iic (-(n : ℝ) + 2)) ∧
        StrictAntiOn (g N) (Set.Icc (-(n : ℝ) + 2) 0) ∧
        StrictMonoOn (g N) (Set.Icc 0 ((n : ℝ) - 2)) ∧
        StrictAntiOn (g N) (Set.Ici ((n : ℝ) - 2)) ∧
        IsStrictlyNModal 2 (g N) ∧ IsContinuousNModal 2 (g N)) ∧
      (n = 1 → ∀ N : ℕ,
        StrictMonoOn (g N) (Set.Iic (-1)) ∧
        StrictAntiOn (g N) (Set.Icc (-1) 0) ∧
        StrictMonoOn (g N) (Set.Icc 0 1) ∧
        StrictAntiOn (g N) (Set.Ici 1) ∧
        IsStrictlyNModal 2 (g N) ∧ IsContinuousNModal 2 (g N)) := by
  refine ⟨smoothBimodalDensity n,
    fun N ↦ ⟨isProbabilityDensity_smoothBimodalDensity hn N,
      contDiff_smoothBimodalDensity n N, even_smoothBimodalDensity n N⟩,
    tendsto_l1_smoothBimodalDensity hn,
    ⟨2, by norm_num, fun N ↦ ⟨abs_smoothBimodalDensity_le hn N,
      sSup_abs_smoothBimodalDensity_le hn N⟩⟩,
    fun he N ↦ ?_, fun ho hn1 N ↦ ?_, ?_⟩
  · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := he; omega
    have hp : (bimodalPeakPos n : ℝ) = (n : ℝ) - 1 := by
      rw [bimodalPeakPos_even hn2 he, Nat.cast_sub hn, Nat.cast_one]
    exact smoothBimodalDensity_modes_of_peak_eq hn (by linarith) hp N
  · have hn2 : 2 ≤ n := by omega
    have hp : (bimodalPeakPos n : ℝ) = (n : ℝ) - 2 := by
      rw [bimodalPeakPos_odd hn2 ho, Nat.cast_sub hn2]; norm_num
    exact smoothBimodalDensity_modes_of_peak_eq hn (by linarith) hp N
  · rintro rfl N
    have hp : (bimodalPeakPos 1 : ℝ) = 1 := by simp [bimodalPeakPos_one]
    exact smoothBimodalDensity_modes_of_peak_eq hn (by linarith) hp N

end SmoothBimodalDensity

end Papers.arxiv_2102_09293
