module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.ExponentialDuhamel
public import Papers.arxiv_2108_07681.CaputoEnergy
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Global Well-Posedness for the Fractional Sobolev–Galpern Equation with Exponential Source

Formalizes Section 4.2 (`main.tex:826-829, 942-1114`) of Nguyen–Tuan–Yang (`arXiv:2108.07681v1`)
on a bounded open domain $\Omega \subset \mathbb{R}^2$ for the exponential source nonlinearity
$H(u) = u^3 e^{u^2}$ (`expSource`), building on `Papers.arxiv_2108_07681.ExponentialDuhamel`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2108_07681.WeightedSpaceU`, `Papers.arxiv_2108_07681.weightedUNorm`,
  `Papers.arxiv_2108_07681.lemma4_6_exp_contraction_estimates`: repaired uniform and weighted
  Duhamel contraction estimates of Lemma 4.5 for $0 < \alpha < 2/3$ and $M \le (1/12)^{1/2}$.
* `Papers.arxiv_2108_07681.IsExpMildSolution`, `Papers.arxiv_2108_07681.expPicard`,
  `Papers.arxiv_2108_07681.theorem4_7_exp_uniqueness`,
  `Papers.arxiv_2108_07681.theorem4_7_exp_global_existence_on`,
  `Papers.arxiv_2108_07681.theorem4_7_exp_global_existence`,
  `Papers.arxiv_2108_07681.theorem4_7_exp_small_data_exists_radius`,
  `Papers.arxiv_2108_07681.theorem4_7_exp_well_posedness`: global existence and
  unconditional uniqueness in $C([0, T]; L^\Xi(\Omega))$ (uniformly for all $T > 0$, splitting
  at $T_*$ when $t > T_*$) and on $[0, \infty)$ for small $D^1(\Omega)$ initial data.
* `Papers.arxiv_2108_07681.unitBall_exp_witness`: explicit nonzero smooth-bump witness on the
  2D open unit ball $B(0, 1)$.
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2108_07681

/-! ### Section 3: Weighted Space $\mathbb{U}$ and Repaired Lemma 4.5 -/

section WeightedSpaceAndContraction

/-- Uniform supremum norm on `[0, T]` in $L^\Xi(\Omega)$. -/
def unifNormOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ℝ) (w : ℝ → OrliczExpSpace Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖w t‖) '' Set.Icc 0 T)

/-- Time-weighted supremum norm $\sup_{t \in (0, T]} t^{\alpha / 2} \|w(t)\|_{L^\Xi(\Omega)}$. -/
def weightedNormOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α T : ℝ) (w : ℝ → OrliczExpSpace Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ t ^ (α / 2) * ‖w t‖) '' Set.Ioc 0 T)

/-- Combined norm on the weighted space $\mathbb{U}$ of Section 4.2:
$\|w\|_{\mathbb{U}} = \max\bigl(\sup_{t \in [0, T]} \|w(t)\|_{L^\Xi},
\sup_{t \in (0, T]} t^{\alpha/2} \|w(t)\|_{L^\Xi}\bigr)$. -/
def weightedUNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α T : ℝ) (w : ℝ → OrliczExpSpace Ω) : ℝ :=
  max (unifNormOn T w) (weightedNormOn α T w)

/-- Closed ball of radius $M$ in the weighted space $\mathbb{U}$ on $[0, T]$. -/
def WeightedSpaceU {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α T M : ℝ) : Set (ℝ → OrliczExpSpace Ω) :=
  {w | ContinuousOn w (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ‖w t‖ ≤ M) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) T, t ^ (α / 2) * ‖w t‖ ≤ M)}

/-- Contraction constant `trudingerConstant Ω * opRBound α * expLipFactor M * M ^ 2` appearing
in Lemma 4.5 and Theorem 4.6. -/
def expContractionConst (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (α M : ℝ) : ℝ :=
  trudingerConstant Ω * opRBound α * expLipFactor M * M ^ 2

/-- Definitional unfolding of `expContractionConst`. -/
theorem expContractionConst_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (α M : ℝ) :
    expContractionConst Ω α M =
      trudingerConstant Ω * opRBound α * expLipFactor M * M ^ 2 :=
  (rfl)

/-- Nonnegativity of `expContractionConst`. -/
theorem expContractionConst_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (α M : ℝ) :
    0 ≤ expContractionConst Ω α M := by
  rw [expContractionConst_def]
  have := (trudingerConstant_pos Ω).le; have := (opRBound_pos α).le
  have := (expLipFactor_pos M).le; positivity

/-- Strict positivity of `expContractionConst` when `M ≠ 0`. -/
theorem expContractionConst_pos (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (α : ℝ)
    {M : ℝ} (hM : M ≠ 0) : 0 < expContractionConst Ω α M := by
  rw [expContractionConst_def]
  exact mul_pos (mul_pos (mul_pos (trudingerConstant_pos Ω) (opRBound_pos α))
    (expLipFactor_pos M)) (sq_pos_of_ne_zero hM)

private lemma bddAbove_norm_image_Icc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T)) :
    BddAbove ((fun t : ℝ ↦ ‖w t‖) '' Set.Icc 0 T) :=
  let ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩

private lemma bddAbove_weighted_norm_image_Ioc {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} (hα : 0 ≤ α) {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T)) :
    BddAbove ((fun t : ℝ ↦ t ^ (α / 2) * ‖w t‖) '' Set.Ioc 0 T) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α / 2) * ‖w t‖) (Set.Icc 0 T) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (div_nonneg hα zero_le_two)).mul hw.norm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨B, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  have hnn : 0 ≤ t ^ (α / 2) * ‖w t‖ := mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)
  simpa only [Real.norm_of_nonneg hnn] using hB t (Ioc_subset_Icc_self ht)

private lemma unifNormOn_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T)) :
    0 ≤ unifNormOn T w :=
  le_csSup_of_le (bddAbove_norm_image_Icc hw) ⟨0, ⟨le_rfl, hT⟩, rfl⟩ (norm_nonneg _)

private lemma weightedNormOn_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} (hα : 0 ≤ α) {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T)) :
    0 ≤ weightedNormOn α T w := by
  rcases le_or_gt T 0 with hT | hT
  · rw [weightedNormOn, Set.Ioc_eq_empty_of_le hT, Set.image_empty, Real.sSup_empty]
  · exact le_csSup_of_le (bddAbove_weighted_norm_image_Ioc hα hw) ⟨T, ⟨hT, le_rfl⟩, rfl⟩
      (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _))

private lemma weightedUNorm_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} {w : ℝ → OrliczExpSpace Ω} (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T)) :
    0 ≤ weightedUNorm α T w :=
  le_max_of_le_left (unifNormOn_nonneg hT hw)

private lemma norm_le_unifNormOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖w t‖ ≤ unifNormOn T w :=
  le_csSup (bddAbove_norm_image_Icc hw) ⟨t, ht, rfl⟩

private lemma weighted_norm_le_weightedNormOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} (hα : 0 ≤ α) {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) : t ^ (α / 2) * ‖w t‖ ≤ weightedNormOn α T w :=
  le_csSup (bddAbove_weighted_norm_image_Ioc hα hw) ⟨t, ht, rfl⟩

private lemma norm_le_weightedUNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖w t‖ ≤ weightedUNorm α T w :=
  (norm_le_unifNormOn hw ht).trans (le_max_left _ _)

private lemma weighted_norm_le_weightedUNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} (hα : 0 ≤ α) {w : ℝ → OrliczExpSpace Ω} (hw : ContinuousOn w (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) : t ^ (α / 2) * ‖w t‖ ≤ weightedUNorm α T w :=
  (weighted_norm_le_weightedNormOn hα hw ht).trans (le_max_right _ _)

private lemma unifNormOn_congr {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {f g : ℝ → OrliczExpSpace Ω} (h : Set.EqOn f g (Set.Icc 0 T)) :
    unifNormOn T f = unifNormOn T g := by
  dsimp only [unifNormOn]; congr 1; ext y
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by dsimp only; rw [h ht]⟩

private lemma weightedNormOn_congr {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} {f g : ℝ → OrliczExpSpace Ω} (h : Set.EqOn f g (Set.Icc 0 T)) :
    weightedNormOn α T f = weightedNormOn α T g := by
  dsimp only [weightedNormOn]; congr 1; ext y
  constructor <;> rintro ⟨t, ht, rfl⟩ <;>
    exact ⟨t, ht, by dsimp only; rw [h (Ioc_subset_Icc_self ht)]⟩

private lemma weightedUNorm_congr {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α T : ℝ} {f g : ℝ → OrliczExpSpace Ω} (h : Set.EqOn f g (Set.Icc 0 T)) :
    weightedUNorm α T f = weightedUNorm α T g := by
  rw [weightedUNorm, weightedUNorm, unifNormOn_congr h, weightedNormOn_congr h]

private lemma unifNormOn_sub_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : ℝ) (w : ℝ → OrliczExpSpace Ω) : unifNormOn T (w - fun _ ↦ 0) = unifNormOn T w :=
  unifNormOn_congr fun _ _ ↦ sub_zero _

private lemma weightedUNorm_sub_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α T : ℝ) (w : ℝ → OrliczExpSpace Ω) :
    weightedUNorm α T (w - fun _ ↦ 0) = weightedUNorm α T w :=
  weightedUNorm_congr fun _ _ ↦ sub_zero _

private lemma weightedUNorm_expDuhamel_sub_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (T : ℝ) (w : ℝ → OrliczExpSpace Ω) :
    weightedUNorm α T (expDuhamel hα0 hα1 S hΩ_bdd w -
        expDuhamel hα0 hα1 S hΩ_bdd (fun _ ↦ 0)) =
      weightedUNorm α T (expDuhamel hα0 hα1 S hΩ_bdd w) :=
  weightedUNorm_congr fun _ _ ↦ by simp only [Pi.sub_apply, expDuhamel_const_zero, sub_zero]

/-- Membership in `WeightedSpaceU Ω α T M` is equivalent to `ContinuousOn w (Icc 0 T)` and
`weightedUNorm α T w ≤ M` whenever `0 ≤ α`, `0 ≤ T`, and `0 ≤ M`. -/
theorem mem_weightedSpaceU_iff_weightedUNorm_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α T M : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T)
    (hM : 0 ≤ M) {w : ℝ → OrliczExpSpace Ω} :
    w ∈ WeightedSpaceU Ω α T M ↔ ContinuousOn w (Set.Icc 0 T) ∧ weightedUNorm α T w ≤ M := by
  constructor
  · rintro ⟨hw_cont, hw_unif, hw_wt⟩
    refine ⟨hw_cont, max_le (csSup_le ⟨‖w 0‖, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hw_unif t ht)) ?_⟩
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · rw [weightedNormOn, Set.Ioc_eq_empty_of_le le_rfl, Set.image_empty, Real.sSup_empty]; exact hM
    · exact csSup_le ⟨T ^ (α / 2) * ‖w T‖, ⟨T, ⟨hTpos, le_rfl⟩, rfl⟩⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hw_wt t ht)
  · rintro ⟨hw_cont, hw_le⟩
    exact ⟨hw_cont, fun t ht ↦ (norm_le_weightedUNorm hw_cont ht).trans hw_le,
      fun t ht ↦ (weighted_norm_le_weightedUNorm hα hw_cont ht).trans hw_le⟩

/-- The constant zero curve belongs to `WeightedSpaceU Ω α T M` for all `M ≥ 0`. -/
theorem zero_mem_weightedSpaceU {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {α T M : ℝ} (hM : 0 ≤ M) :
    (fun _ : ℝ ↦ (0 : OrliczExpSpace Ω)) ∈ WeightedSpaceU Ω α T M :=
  ⟨continuousOn_const, fun _ _ ↦ by simpa only [norm_zero] using hM,
    fun _ _ ↦ by simpa only [norm_zero, mul_zero] using hM⟩

private lemma intervalIntegrable_sub_rpow_aux {α : ℝ} (hα0 : 0 < α) (t a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) volume a b := by
  simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
    (a := t - a) (b := t - b) (by linarith : -1 < α - 1)).comp_sub_left t

private lemma integral_sub_rpow_zero_top {α t : ℝ} (hα0 : 0 < α) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) = t ^ α / α := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) t,
    integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_zero, sub_self,
    show α - 1 + 1 = α by ring, Real.zero_rpow hα0.ne', sub_zero]

private lemma intervalIntegrable_sub_rpow_mul_rpow_neg_three_halves {α t : ℝ}
    (hα0 : 0 < α) (hα23 : α < 2 / 3) (ht : 0 < t) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-3 * α / 2)) volume 0 t := by
  have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-3 * α / 2) * (1 - s) ^ (α - 1)) volume 0 1 := by
    simpa only [show (1 - 3 * α / 2) - 1 = -3 * α / 2 by ring] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 - 3 * α / 2) (b := α)
        (by linarith) hα0 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hcomp : IntervalIntegrable
      (fun τ : ℝ ↦ t⁻¹ * ((τ * t⁻¹) ^ (-3 * α / 2) * (1 - τ * t⁻¹) ^ (α - 1))) volume 0 t := by
    have h := (h0.comp_mul_right (c := t⁻¹)).const_mul t⁻¹
    rwa [zero_div, div_inv_eq_mul, one_mul] at h
  refine (hcomp.const_mul (t ^ (-α / 2))).congr fun τ hτ ↦ ?_
  rw [uIoc_of_le ht.le] at hτ
  have h1 : (τ * t⁻¹) ^ (-3 * α / 2) = t ^ (3 * α / 2) * τ ^ (-3 * α / 2) := by
    rw [Real.mul_rpow hτ.1.le (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, show -(-3 * α / 2) = 3 * α / 2 by ring, mul_comm]
  have h2 : (1 - τ * t⁻¹) ^ (α - 1) = t ^ (1 - α) * (t - τ) ^ (α - 1) := by
    rw [show 1 - τ * t⁻¹ = (t - τ) * t⁻¹ by field_simp [ht.ne'],
      Real.mul_rpow (sub_nonneg.mpr hτ.2) (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, neg_sub, mul_comm]
  have hpow : t ^ (-α / 2) * (t⁻¹ * (t ^ (3 * α / 2) * t ^ (1 - α))) = 1 := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht,
      show -α / 2 + (-1 + (3 * α / 2 + (1 - α))) = 0 by ring, Real.rpow_zero]
  rw [h1, h2]
  calc t ^ (-α / 2) * (t⁻¹ * (t ^ (3 * α / 2) * τ ^ (-3 * α / 2) *
          (t ^ (1 - α) * (t - τ) ^ (α - 1))))
      = (t ^ (-α / 2) * (t⁻¹ * (t ^ (3 * α / 2) * t ^ (1 - α)))) *
          ((t - τ) ^ (α - 1) * τ ^ (-3 * α / 2)) := by ring
    _ = _ := by rw [hpow, one_mul]

private lemma integral_sub_rpow_mul_rpow_neg_three_halves {α t : ℝ}
    (hα0 : 0 < α) (hα23 : α < 2 / 3) (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-3 * α / 2) =
      t ^ (-α / 2) * ProbabilityTheory.beta α (1 - 3 * α / 2) := by
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-3 * α / 2)) t (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at hcomp
  rw [← hcomp]
  have hscale :
      (∫ s in (0 : ℝ)..1, t * ((t - t * s) ^ (α - 1) * (t * s) ^ (-3 * α / 2))) =
        ∫ s in (0 : ℝ)..1, t ^ (-α / 2) * (s ^ (-3 * α / 2) * (1 - s) ^ (α - 1)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [show t - t * s = t * (1 - s) by ring, Real.mul_rpow ht.le (sub_pos.mpr hs.2).le,
      Real.mul_rpow ht.le hs.1.le]
    have hpow : t * (t ^ (α - 1) * t ^ (-3 * α / 2)) = t ^ (-α / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    rw [← hpow]; ring
  rw [hscale, intervalIntegral.integral_const_mul]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - 3 * α / 2) (b := α)
    (by linarith) hα0
  rw [show (1 - 3 * α / 2) - 1 = -3 * α / 2 by ring] at hbeta
  rw [hbeta, ProbabilityTheory.beta_comm]

private lemma intervalIntegrable_sub_rpow_expSourceDNeg_diff_of_le {α : ℝ} (hα0 : 0 < α)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    {T M t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_bd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖w τ‖ ≤ M) (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv_bd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖v τ‖ ≤ M) :
    IntervalIntegrable
      (fun τ ↦ (t - τ) ^ (α - 1) * ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖)
      volume 0 t := by
  have hg_diff_cont : ContinuousOn
      (fun τ ↦ ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]
    exact (((continuousOn_expSourceDNeg_of_continuousOn S hw_cont
      fun τ hτ ↦ (hw_bd τ hτ).trans hM).sub (continuousOn_expSourceDNeg_of_continuousOn S hv_cont
      fun τ hτ ↦ (hv_bd τ hτ).trans hM)).norm).mono (Icc_subset_Icc_right htT)
  simpa only [mul_comm] using
    (intervalIntegrable_sub_rpow_aux hα0 t 0 t).continuousOn_mul hg_diff_cont

private lemma intervalIntegrable_sub_rpow_expSourceDNeg_diff {α : ℝ} (hα0 : 0 < α)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    {T M t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M) :
    IntervalIntegrable
      (fun τ ↦ (t - τ) ^ (α - 1) * ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖)
      volume 0 t :=
  intervalIntegrable_sub_rpow_expSourceDNeg_diff_of_le hα0 S ht0 htT hM hw.1 hw.2.1 hv.1 hv.2.1

private lemma integral_sub_rpow_expSourceDNeg_sub_le_unif {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    {T M a t B : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M) (hB : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖w τ - v τ‖ ≤ B) :
    (∫ τ in (0 : ℝ)..a,
      (t - τ) ^ (α - 1) * ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖) ≤
      (expLipFactor M * M ^ 2 * B) * (a ^ α / α) := by
  have h_int := (intervalIntegrable_sub_rpow_expSourceDNeg_diff hα0 S (ha0.trans hat) htT hM hw
    hv).mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le (ha0.trans hat)]; exact Icc_subset_Icc_right hat)
  have hint_bd := (intervalIntegrable_sub_rpow_aux hα0 a 0 a).const_mul (expLipFactor M * M ^ 2 * B)
  have hval : ∫ τ in Set.Ioc (0 : ℝ) a, (expLipFactor M * M ^ 2 * B) * (a - τ) ^ (α - 1) =
      (expLipFactor M * M ^ 2 * B) * (a ^ α / α) := by
    rw [← intervalIntegral.integral_of_le ha0, intervalIntegral.integral_const_mul,
      integral_sub_rpow_zero_top hα0]
  rw [intervalIntegral.integral_of_le ha0, ← hval, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0).mp h_int).mono_set Ioo_subset_Ioc_self)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0).mp hint_bd).mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ_icc : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.le.trans (hat.trans htT)⟩
  have hsrc : ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖ ≤ expLipFactor M * M ^ 2 * B :=
    (norm_expSourceDNeg_sub_le_of_bound S hM (hw.2.1 τ hτ_icc) (hv.2.1 τ hτ_icc)).trans
      (mul_le_mul_of_nonneg_left (hB τ hτ_icc) (mul_nonneg (expLipFactor_pos M).le (sq_nonneg M)))
  have hpow_le : (t - τ) ^ (α - 1) ≤ (a - τ) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hτ.2) (sub_le_sub_right hat τ) (by linarith)
  exact ((mul_le_mul_of_nonneg_left hsrc (Real.rpow_nonneg (sub_nonneg.mpr (hτ.2.le.trans hat))
    (α - 1))).trans (mul_le_mul_of_nonneg_right hpow_le ((norm_nonneg _).trans hsrc))).trans_eq
    (mul_comm _ _)

private lemma integral_sub_rpow_expSourceDNeg_sub_le_weighted {α : ℝ} (hα0 : 0 < α)
    (hα23 : α < 2 / 3) {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    {T M a t W : ℝ} (ha : 0 ≤ a) (hat : a < t) (htT : t ≤ T)
    (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M)
    (hW : ∀ τ ∈ Set.Ioc (0 : ℝ) T, τ ^ (α / 2) * ‖w τ - v τ‖ ≤ W) :
    (∫ τ in a..t, (t - τ) ^ (α - 1) * ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖) ≤
      (expLipFactor M * M ^ 2 * W) * ∫ τ in a..t, (t - τ) ^ (α - 1) * τ ^ (-3 * α / 2) := by
  have hsub : Set.uIcc a t ⊆ Set.uIcc 0 t := by
    rw [uIcc_of_le hat.le, uIcc_of_le (ha.trans hat.le)]; exact Icc_subset_Icc_left ha
  have h_int := (intervalIntegrable_sub_rpow_expSourceDNeg_diff hα0 S (ha.trans hat.le) htT
    hM hw hv).mono_set hsub
  have h_ker := (intervalIntegrable_sub_rpow_mul_rpow_neg_three_halves hα0 hα23
    (ha.trans_lt hat)).mono_set hsub
  rw [intervalIntegral.integral_of_le hat.le, intervalIntegral.integral_of_le hat.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mp h_int).mono_set Ioo_subset_Ioc_self)
    ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mp h_ker).mono_set
      Ioo_subset_Ioc_self).const_mul _) measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := ha.trans_lt hτ.1
  have hτ_ioc : τ ∈ Set.Ioc (0 : ℝ) T := ⟨hτ_pos, hτ.2.le.trans htT⟩
  have hsrc := (norm_expSourceDNeg_sub_le_weighted S hM hτ_pos
    (hw.2.1 τ (Ioc_subset_Icc_self hτ_ioc)) (hv.2.1 τ (Ioc_subset_Icc_self hτ_ioc))
    (hw.2.2 τ hτ_ioc) (hv.2.2 τ hτ_ioc)).trans (mul_le_mul_of_nonneg_left (hW τ hτ_ioc)
      (mul_nonneg (mul_nonneg (expLipFactor_pos M).le (sq_nonneg M))
        (Real.rpow_nonneg hτ_pos.le _)))
  exact (mul_le_mul_of_nonneg_left hsrc (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)).trans_eq
    (by ring)

private lemma norm_expDuhamel_sub_integral_le_of_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T M t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_bd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖w τ‖ ≤ M) (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv_bd : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖v τ‖ ≤ M) :
    ‖expDuhamel hα0 hα1 S hΩ_bdd w t - expDuhamel hα0 hα1 S hΩ_bdd v t‖ ≤
      trudingerConstant Ω * opRBound α *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖ := by
  have hduh := norm_duhamelOpR_sub_le hα0 hα1 S zero_le_one le_rfl (by norm_num) ht0 htT
    (aestronglyMeasurable_expSourceDNeg_of_continuousOn S hw_cont fun τ hτ ↦ (hw_bd τ hτ).trans hM)
    (fun τ hτ ↦ norm_expSourceDNeg_le_of_bound S hM (hw_bd τ hτ))
    (aestronglyMeasurable_expSourceDNeg_of_continuousOn S hv_cont fun τ hτ ↦ (hv_bd τ hτ).trans hM)
    (fun τ hτ ↦ norm_expSourceDNeg_le_of_bound S hM (hv_bd τ hτ))
  rw [expDuhamel_def, expDuhamel_def, ← map_sub]
  exact (norm_dOneToOrliczExpCLM_le S hΩ_bdd _).trans
    ((mul_le_mul_of_nonneg_left hduh (trudingerConstant_pos Ω).le).trans_eq (by ring))

private lemma norm_expDuhamel_sub_integral_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T M t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M) :
    ‖expDuhamel hα0 hα1 S hΩ_bdd w t - expDuhamel hα0 hα1 S hΩ_bdd v t‖ ≤
      trudingerConstant Ω * opRBound α *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖expSourceDNeg S (w τ) - expSourceDNeg S (v τ)‖ :=
  norm_expDuhamel_sub_integral_le_of_le hα0 hα1 S hΩ_bdd ht0 htT hM hw.1 hw.2.1 hv.1 hv.2.1

/-- **Repaired Lemma 4.5 (`main.tex:957-1005`)**: For $0 < \alpha < 2 / 3$, bounded open
$\Omega \subset \mathbb{R}^2$, $T > 0$, $M \le (1 / 12)^{1 / 2}$, and any
$w, v \in \mathbb{U}$ with $\|w\|_{\mathbb{U}} \le M$ and $\|v\|_{\mathbb{U}} \le M$:
1. Uniform bound on $[0, T]$ with factor `expContractionConst Ω α M * T ^ α / α`;
2. Time-weighted bound on $(0, T]$ with factor
   `expContractionConst Ω α M * ProbabilityTheory.beta α (1 - 3 * α / 2)`. -/
theorem lemma4_6_exp_contraction_estimates {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T M : ℝ} (hT : 0 < T) (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M) :
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd w t -
          expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd v t‖ ≤
        (expContractionConst Ω α M * T ^ α / α) * unifNormOn T (w - v)) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) T,
      t ^ (α / 2) *
        ‖expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd w t -
          expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd v t‖ ≤
        (expContractionConst Ω α M * ProbabilityTheory.beta α (1 - 3 * α / 2)) *
          weightedNormOn α T (w - v)) := by
  have hα1 : α < 1 := hα23.trans (by norm_num)
  have hdiff_cont : ContinuousOn (w - v) (Set.Icc 0 T) := hw.1.sub hv.1
  have hC_nn : 0 ≤ trudingerConstant Ω * opRBound α :=
    mul_nonneg (trudingerConstant_pos Ω).le (opRBound_pos α).le
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmono := integral_sub_rpow_expSourceDNeg_sub_le_unif hα0 hα1 S ht.1 le_rfl ht.2 hM hw hv
      fun _ hτ ↦ norm_le_unifNormOn hdiff_cont hτ
    have hB_nn : 0 ≤ expLipFactor M * M ^ 2 * unifNormOn T (w - v) := mul_nonneg
      (mul_nonneg (expLipFactor_pos M).le (sq_nonneg M)) (unifNormOn_nonneg hT.le hdiff_cont)
    have htT_pow : t ^ α / α ≤ T ^ α / α :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hα0.le
    refine (norm_expDuhamel_sub_integral_le hα0 hα1 S hΩ_bdd ht.1 ht.2 hM hw hv).trans
      ((mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left htT_pow hB_nn))
        hC_nn).trans_eq (by rw [expContractionConst_def]; ring))
  · have hmono := (integral_sub_rpow_expSourceDNeg_sub_le_weighted hα0 hα23 S le_rfl ht.1 ht.2
      hM hw hv fun τ hτ ↦ weighted_norm_le_weightedNormOn hα0.le hdiff_cont hτ).trans_eq
      (by rw [integral_sub_rpow_mul_rpow_neg_three_halves hα0 hα23 ht.1])
    have hpow_t : t ^ (α / 2) * t ^ (-α / 2) = 1 := by
      rw [← Real.rpow_add ht.1, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
    refine (mul_le_mul_of_nonneg_left
      (norm_expDuhamel_sub_integral_le hα0 hα1 S hΩ_bdd ht.1.le ht.2 hM hw hv)
      (Real.rpow_nonneg ht.1.le _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hC_nn)
      (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [show t ^ (α / 2) * (trudingerConstant Ω * opRBound α *
          (expLipFactor M * M ^ 2 * weightedNormOn α T (w - v) *
            (t ^ (-α / 2) * ProbabilityTheory.beta α (1 - 3 * α / 2)))) =
        (expContractionConst Ω α M * ProbabilityTheory.beta α (1 - 3 * α / 2)) *
          (t ^ (α / 2) * t ^ (-α / 2)) * weightedNormOn α T (w - v) by
      rw [expContractionConst_def]; ring, hpow_t, mul_one]

/-- Combined $\mathbb{U}$-norm version of `lemma4_6_exp_contraction_estimates`. -/
theorem lemma4_6_exp_contraction_weightedUNorm {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T M : ℝ} (hT : 0 < T) (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M) :
    unifNormOn T (expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd w -
        expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd v) ≤
      (expContractionConst Ω α M * T ^ α / α) * weightedUNorm α T (w - v) ∧
    weightedNormOn α T (expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd w -
        expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd v) ≤
      (expContractionConst Ω α M * ProbabilityTheory.beta α (1 - 3 * α / 2)) *
        weightedUNorm α T (w - v) := by
  obtain ⟨h1, h2⟩ := lemma4_6_exp_contraction_estimates hα0 hα23 S hΩ_bdd hT hM hw hv
  refine ⟨csSup_le ⟨_, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩ ?_, csSup_le ⟨_, ⟨T, ⟨hT, le_rfl⟩, rfl⟩⟩ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (h1 t ht).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg
      (mul_nonneg (expContractionConst_nonneg Ω α M) (Real.rpow_nonneg hT.le α)) hα0.le))
  · rintro _ ⟨t, ht, rfl⟩
    exact (h2 t ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg
      (expContractionConst_nonneg Ω α M) (ProbabilityTheory.beta_pos hα0 (by linarith)).le))

end WeightedSpaceAndContraction

/-! ### Section 4: Mild Solutions, Picard Iteration, and Theorem 4.6 -/

section MildSolutionsAndTheorem4_7

/-- Mild solution predicate on `[0, T]` for the fractional Sobolev–Galpern equation with
exponential source $H(u) = u^3 e^{u^2}$ (`main.tex:943-1114`). -/
def IsExpMildSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (T : ℝ) (u₀ : DScale S 1) (u : ℝ → OrliczExpSpace Ω) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      MemLp (fun x ↦ expSource (u t x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) +
        expDuhamel hα0 hα1 S hΩ_bdd u t

/-- Definitional unfolding of `IsExpMildSolution`. -/
theorem isExpMildSolution_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (T : ℝ) (u₀ : DScale S 1) (u : ℝ → OrliczExpSpace Ω) :
    IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          MemLp (fun x ↦ expSource (u t x)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          u t = dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) +
            expDuhamel hα0 hα1 S hΩ_bdd u t :=
  Iff.rfl

/-- Continuity on `[0, T]` of any exponential mild solution. -/
theorem IsExpMildSolution.continuousOn {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → OrliczExpSpace Ω} (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u) :
    ContinuousOn u (Set.Icc 0 T) := hu.1

/-- $L^2(\Omega)$ membership of `expSource (u t ·)` on `[0, T]` for any mild solution. -/
theorem IsExpMildSolution.source_memLp {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → OrliczExpSpace Ω} (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    MemLp (fun x ↦ expSource (u t x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := hu.2.1 t ht

/-- Mild integral equation satisfied on `[0, T]` by any exponential mild solution. -/
theorem IsExpMildSolution.mild_eq {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → OrliczExpSpace Ω} (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    u t = dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) +
      expDuhamel hα0 hα1 S hΩ_bdd u t := hu.2.2 t ht

/-- Initial-condition evaluation `u 0 = dOneToOrliczExpCLM S hΩ_bdd u₀` for `T ≥ 0`. -/
theorem IsExpMildSolution.at_zero {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : DScale S 1} {u : ℝ → OrliczExpSpace Ω}
    (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u) :
    u 0 = dOneToOrliczExpCLM S hΩ_bdd u₀ := by
  simpa only [opS_zero, ContinuousLinearMap.id_apply, expDuhamel_zero, add_zero] using
    hu.mild_eq ⟨le_rfl, hT⟩

/-- Restriction of an exponential mild solution from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsExpMildSolution.mono {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u₀ : DScale S 1} {u : ℝ → OrliczExpSpace Ω}
    (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T₂ u₀ u) :
    IsExpMildSolution hα0 hα1 S hΩ_bdd T₁ u₀ u :=
  ⟨hu.1.mono (Icc_subset_Icc_right hT), fun t ht ↦ hu.2.1 t (Icc_subset_Icc_right hT ht),
    fun t ht ↦ hu.2.2 t (Icc_subset_Icc_right hT ht)⟩

/-- Zero-indexed Picard sequence in $L^\Xi(\Omega)$ for the exponential source problem (`n = 0`
corresponds to $w_1(t) = \mathscr{S}(t) u_0$). -/
def expPicard {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u₀ : DScale S 1) : ℕ → ℝ → OrliczExpSpace Ω
  | 0, t => dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀)
  | n + 1, t =>
      dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) +
        expDuhamel hα0 hα1 S hΩ_bdd (expPicard hα0 hα1 S hΩ_bdd u₀ n) t

/-- Base case (`n = 0`) of `expPicard`. -/
@[simp]
theorem expPicard_zero_iter {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u₀ : DScale S 1) (t : ℝ) :
    expPicard hα0 hα1 S hΩ_bdd u₀ 0 t =
      dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) :=
  expPicard.eq_1 hα0 hα1 S hΩ_bdd u₀ t

/-- Successor recurrence of `expPicard`. -/
theorem expPicard_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u₀ : DScale S 1) (n : ℕ) (t : ℝ) :
    expPicard hα0 hα1 S hΩ_bdd u₀ (n + 1) t =
      dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) +
        expDuhamel hα0 hα1 S hΩ_bdd (expPicard hα0 hα1 S hΩ_bdd u₀ n) t :=
  expPicard.eq_2 hα0 hα1 S hΩ_bdd u₀ t n

/-- Every Picard iterate evaluates at `t = 0` to `dOneToOrliczExpCLM S hΩ_bdd u₀`. -/
@[simp]
theorem expPicard_at_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u₀ : DScale S 1) (n : ℕ) :
    expPicard hα0 hα1 S hΩ_bdd u₀ n 0 = dOneToOrliczExpCLM S hΩ_bdd u₀ := by
  cases n with
  | zero => simp [expPicard_zero_iter]
  | succ n => simp [expPicard_succ]

private lemma expDuhamel_weightedUNorm_sub_le {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T M : ℝ} (hT : 0 < T) (hM_nn : 0 ≤ M) (hM_ball : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hM_beta : expContractionConst Ω α M * ProbabilityTheory.beta α (1 - 3 * α / 2) ≤ 1 / 2)
    (hM_split :
      64 * (ProbabilityTheory.beta α (1 - 3 * α / 2)) ^ 2 * (expContractionConst Ω α M) ^ 3 ≤ α)
    {w v : ℝ → OrliczExpSpace Ω} (hw : w ∈ WeightedSpaceU Ω α T M)
    (hv : v ∈ WeightedSpaceU Ω α T M) :
    weightedUNorm α T (expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd w -
        expDuhamel hα0 (hα23.trans (by norm_num)) S hΩ_bdd v) ≤
      (1 / 2 : ℝ) * weightedUNorm α T (w - v) := by
  have hα1 : α < 1 := hα23.trans (by norm_num)
  have hdiff_cont : ContinuousOn (w - v) (Set.Icc 0 T) := hw.1.sub hv.1
  let D : ℝ := weightedUNorm α T (w - v)
  have hD_nn : 0 ≤ D := weightedUNorm_nonneg hT.le hdiff_cont
  have hbeta_pos : 0 < ProbabilityTheory.beta α (1 - 3 * α / 2) :=
    ProbabilityTheory.beta_pos hα0 (by linarith)
  let A : ℝ := expContractionConst Ω α M
  let B : ℝ := ProbabilityTheory.beta α (1 - 3 * α / 2)
  have hwt_bd : weightedNormOn α T (expDuhamel hα0 hα1 S hΩ_bdd w -
      expDuhamel hα0 hα1 S hΩ_bdd v) ≤ (1 / 2 : ℝ) * D :=
    (lemma4_6_exp_contraction_weightedUNorm hα0 hα23 S hΩ_bdd hT hM_ball hw hv).2.trans
      (mul_le_mul_of_nonneg_right hM_beta hD_nn)
  refine max_le (csSup_le ⟨_, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩ ?_) hwt_bd
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · have hw0 : Set.EqOn w (fun _ ↦ 0) (Set.Icc 0 T) := fun t ht ↦ norm_le_zero_iff.mp (hw.2.1 t ht)
    have hv0 : Set.EqOn v (fun _ ↦ 0) (Set.Icc 0 T) := fun t ht ↦ norm_le_zero_iff.mp (hv.2.1 t ht)
    rintro _ ⟨t, ht, rfl⟩
    have hzero_duh : ∀ {z : ℝ → OrliczExpSpace Ω}, Set.EqOn z (fun _ ↦ 0) (Set.Icc 0 T) →
        expDuhamel hα0 hα1 S hΩ_bdd z t = 0 := fun {z} hz ↦ by
      rw [expDuhamel_def, duhamelOpR_def, intervalIntegral.integral_of_le ht.1,
        setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
          rw [hz ⟨hτ.1.le, hτ.2.trans ht.2⟩, expSourceDNeg_zero, map_zero], map_zero]
    dsimp only; rw [Pi.sub_apply, hzero_duh hw0, hzero_duh hv0, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) hD_nn
  · have hA_pos : 0 < A := expContractionConst_pos Ω α hM_pos.ne'
    let Tstar : ℝ := (α / (4 * A)) ^ (1 / α)
    have hTstar_pos : 0 < Tstar := Real.rpow_pos_of_pos (by positivity) _
    have hTstar_rpow : Tstar ^ α = α / (4 * A) := by
      dsimp only [Tstar]; rw [one_div, Real.rpow_inv_rpow (by positivity) hα0.ne']
    have hTstar_half : A * B * Tstar ^ (-α / 2) ≤ 1 / 4 := by
      have hrpow_sq : (Tstar ^ (-α / 2)) ^ 2 = (Tstar ^ α)⁻¹ := by
        rw [← Real.rpow_natCast (Tstar ^ (-α / 2)) 2, ← Real.rpow_mul hTstar_pos.le,
          ← Real.rpow_neg hTstar_pos.le]; congr 2; push_cast; ring
      refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
      rw [mul_pow, mul_pow, hrpow_sq, hTstar_rpow, inv_div,
        show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num,
        show A ^ 2 * B ^ 2 * (4 * A / α) = (64 * B ^ 2 * A ^ 3) / (16 * α) by
          field_simp [hα0.ne']; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hC_nn : 0 ≤ trudingerConstant Ω * opRBound α :=
      mul_nonneg (trudingerConstant_pos Ω).le (opRBound_pos α).le
    have hM_coef_nn : 0 ≤ expLipFactor M * M ^ 2 * D :=
      mul_nonneg (mul_nonneg (expLipFactor_pos M).le (sq_nonneg M)) hD_nn
    have hAT : A * (Tstar ^ α / α) = 1 / 4 := by rw [hTstar_rpow]; field_simp [hα0.ne', hA_pos.ne']
    rintro _ ⟨t, ht, rfl⟩
    refine (norm_expDuhamel_sub_integral_le hα0 hα1 S hΩ_bdd ht.1 ht.2 hM_ball hw hv).trans ?_
    rcases le_or_gt t Tstar with ht_le | ht_gt
    · have hmono := integral_sub_rpow_expSourceDNeg_sub_le_unif hα0 hα1 S ht.1 le_rfl ht.2 hM_ball
        hw hv (B := D) fun _ hτ ↦ norm_le_weightedUNorm (α := α) hdiff_cont hτ
      have hle_Tstar : t ^ α / α ≤ Tstar ^ α / α :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht_le hα0.le) hα0.le
      refine (mul_le_mul_of_nonneg_left
        (hmono.trans (mul_le_mul_of_nonneg_left hle_Tstar hM_coef_nn)) hC_nn).trans ?_
      rw [show trudingerConstant Ω * opRBound α *
            (expLipFactor M * M ^ 2 * D * (Tstar ^ α / α)) =
          (A * (Tstar ^ α / α)) * D by dsimp only [A]; rw [expContractionConst_def]; ring, hAT]
      linarith
    · have ht_pos : 0 < t := hTstar_pos.trans ht_gt
      have h_int_sub :=
        intervalIntegrable_sub_rpow_expSourceDNeg_diff hα0 S ht.1 ht.2 hM_ball hw hv
      have hsub1 : Set.uIcc 0 Tstar ⊆ Set.uIcc 0 t := by
        rw [uIcc_of_le hTstar_pos.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht_gt.le
      have hsub2 : Set.uIcc Tstar t ⊆ Set.uIcc 0 t := by
        rw [uIcc_of_le ht_gt.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hTstar_pos.le
      have h_head := integral_sub_rpow_expSourceDNeg_sub_le_unif hα0 hα1 S hTstar_pos.le ht_gt.le
        ht.2 hM_ball hw hv (B := D) fun _ hτ ↦ norm_le_weightedUNorm (α := α) hdiff_cont hτ
      have hint_ker := intervalIntegrable_sub_rpow_mul_rpow_neg_three_halves hα0 hα23 ht_pos
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_ker.mono_set hsub1) (hint_ker.mono_set hsub2)
      rw [integral_sub_rpow_mul_rpow_neg_three_halves hα0 hα23 ht_pos] at hadd
      have h0_nn : 0 ≤ ∫ τ in (0 : ℝ)..Tstar, (t - τ) ^ (α - 1) * τ ^ (-3 * α / 2) :=
        intervalIntegral.integral_nonneg hTstar_pos.le fun τ hτ ↦ mul_nonneg
          (Real.rpow_nonneg (sub_nonneg.mpr (hτ.2.trans ht_gt.le)) _) (Real.rpow_nonneg hτ.1 _)
      have hsub_le : (∫ τ in Tstar..t, (t - τ) ^ (α - 1) * τ ^ (-3 * α / 2)) ≤
          Tstar ^ (-α / 2) * B := by
        have := Real.rpow_le_rpow_of_nonpos hTstar_pos ht_gt.le (by linarith : -α / 2 ≤ 0)
        nlinarith [hbeta_pos.le]
      have h_tail := (integral_sub_rpow_expSourceDNeg_sub_le_weighted hα0 hα23 S hTstar_pos.le
        ht_gt ht.2 hM_ball hw hv
        fun _ hτ ↦ weighted_norm_le_weightedUNorm hα0.le hdiff_cont hτ).trans
        (mul_le_mul_of_nonneg_left hsub_le hM_coef_nn)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (h_int_sub.mono_set hsub1) (h_int_sub.mono_set hsub2)]
      refine (mul_le_mul_of_nonneg_left (add_le_add h_head h_tail) hC_nn).trans ?_
      rw [show trudingerConstant Ω * opRBound α *
            (expLipFactor M * M ^ 2 * D * (Tstar ^ α / α) +
              expLipFactor M * M ^ 2 * D * (Tstar ^ (-α / 2) * B)) =
          (A * (Tstar ^ α / α)) * D + (A * B * Tstar ^ (-α / 2)) * D by
        dsimp only [A]; rw [expContractionConst_def]; ring, hAT]
      nlinarith

private lemma expPicard_zero_mem_weightedSpaceU {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (T : ℝ) (u₀ : DScale S 1) :
    expPicard hα0 hα1 S hΩ_bdd u₀ 0 ∈
      WeightedSpaceU Ω α T (trudingerConstant Ω * opSBound α S * ‖u₀‖) := by
  have hfun : expPicard hα0 hα1 S hΩ_bdd u₀ 0 =
      fun t ↦ dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) :=
    funext (expPicard_zero_iter hα0 hα1 S hΩ_bdd u₀)
  refine ⟨?_, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hfun]
    exact (dOneToOrliczExpCLM S hΩ_bdd).continuous.comp_continuousOn
      (continuous_opS_apply hα0 hα1 S zero_le_one u₀).continuousOn
  · rw [expPicard_zero_iter]
    exact ((norm_dOneToOrliczExpCLM_le S hΩ_bdd _).trans (mul_le_mul_of_nonneg_left
      (norm_opS_le hα0 hα1 S zero_le_one t u₀) (trudingerConstant_pos Ω).le)).trans_eq (by ring)
  · rw [expPicard_zero_iter]
    have hop := norm_opS_rpow_le hα0 hα1 S zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) ht.1 u₀
    have hpow_eq : t ^ (α / 2) * t ^ (-α * (1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht.1, show α / 2 + -α * (1 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
    refine (mul_le_mul_of_nonneg_left ((norm_dOneToOrliczExpCLM_le S hΩ_bdd _).trans
      (mul_le_mul_of_nonneg_left hop (trudingerConstant_pos Ω).le))
      (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [show t ^ (α / 2) * (trudingerConstant Ω * (opSBound α S * t ^ (-α * (1 / 2 : ℝ)) * ‖u₀‖)) =
      trudingerConstant Ω * opSBound α S * (t ^ (α / 2) * t ^ (-α * (1 / 2 : ℝ))) * ‖u₀‖ by ring,
      hpow_eq, mul_one]

private lemma expPicard_mem_weightedSpaceU {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T M : ℝ} (hT : 0 < T) (u₀ : DScale S 1)
    (hM_u0 : 2 * trudingerConstant Ω * opSBound α S * ‖u₀‖ ≤ M)
    (hM_ball : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hM_beta : expContractionConst Ω α M * ProbabilityTheory.beta α (1 - 3 * α / 2) ≤ 1 / 2)
    (hM_split :
      64 * (ProbabilityTheory.beta α (1 - 3 * α / 2)) ^ 2 * (expContractionConst Ω α M) ^ 3 ≤ α)
    (n : ℕ) :
    expPicard hα0 (hα23.trans (by norm_num)) S hΩ_bdd u₀ n ∈ WeightedSpaceU Ω α T M := by
  have hα1 : α < 1 := hα23.trans (by norm_num)
  have hM_nn : 0 ≤ M := (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (trudingerConstant_pos Ω).le) (opSBound_pos α S).le) (norm_nonneg u₀)).trans hM_u0
  have hw0 := expPicard_zero_mem_weightedSpaceU hα0 hα1 S hΩ_bdd T u₀
  induction n with
  | zero =>
    have := mul_nonneg (mul_nonneg (trudingerConstant_pos Ω).le (opSBound_pos α S).le)
      (norm_nonneg u₀)
    exact ⟨hw0.1, fun t ht ↦ (hw0.2.1 t ht).trans (by linarith),
      fun t ht ↦ (hw0.2.2 t ht).trans (by linarith)⟩
  | succ n ih =>
    have hfun : expPicard hα0 hα1 S hΩ_bdd u₀ (n + 1) = fun t ↦ expPicard hα0 hα1 S hΩ_bdd u₀ 0 t
        + expDuhamel hα0 hα1 S hΩ_bdd (expPicard hα0 hα1 S hΩ_bdd u₀ n) t :=
      funext fun t ↦ by rw [expPicard_succ, expPicard_zero_iter]
    have hduh_cont := continuousOn_expDuhamel hα0 hα1 S hΩ_bdd ih.1
      fun t ht ↦ (ih.2.1 t ht).trans hM_ball
    have hcontr := expDuhamel_weightedUNorm_sub_le hα0 hα23 S hΩ_bdd hT hM_nn hM_ball hM_beta
      hM_split ih (zero_mem_weightedSpaceU Ω hM_nn)
    rw [weightedUNorm_expDuhamel_sub_zero, weightedUNorm_sub_zero] at hcontr
    have hn_le := ((mem_weightedSpaceU_iff_weightedUNorm_le hα0.le hT.le hM_nn).mp ih).2
    have hduh_le : weightedUNorm α T
        (expDuhamel hα0 hα1 S hΩ_bdd (expPicard hα0 hα1 S hΩ_bdd u₀ n)) ≤ M / 2 :=
      hcontr.trans (by linarith)
    refine ⟨by rw [hfun]; exact hw0.1.add hduh_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hfun]
      have h1 := hw0.2.1 t ht
      have h2 := (norm_le_weightedUNorm (α := α) hduh_cont ht).trans hduh_le
      linarith [norm_add_le (expPicard hα0 hα1 S hΩ_bdd u₀ 0 t)
        (expDuhamel hα0 hα1 S hΩ_bdd (expPicard hα0 hα1 S hΩ_bdd u₀ n) t)]
    · rw [hfun]
      have h1 := hw0.2.2 t ht
      have h2 := (weighted_norm_le_weightedUNorm hα0.le hduh_cont ht).trans hduh_le
      have htri := mul_le_mul_of_nonneg_left (norm_add_le (expPicard hα0 hα1 S hΩ_bdd u₀ 0 t)
        (expDuhamel hα0 hα1 S hΩ_bdd (expPicard hα0 hα1 S hΩ_bdd u₀ n) t))
        (Real.rpow_nonneg ht.1.le (α / 2))
      linarith

private lemma norm_sub_le_sum_Ico_exp {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (n k : ℕ) :
    ‖f (n + k) - f n‖ ≤ ∑ j ∈ Finset.Ico n (n + k), ‖f (j + 1) - f j‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right n k)]
    have htri : ‖f (n + k + 1) - f n‖ ≤
        ‖f (n + k + 1) - f (n + k)‖ + ‖f (n + k) - f n‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (f (n + k + 1) - f (n + k)) (f (n + k) - f n)
    linarith

private lemma exp_uniqueness_of_le_ball {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} (hT : 0 < T) {u₀ : DScale S 1} {u v : ℝ → OrliczExpSpace Ω}
    (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u)
    (hv : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ v)
    (hu_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hv_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v t‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    Set.EqOn u v (Set.Icc 0 T) := by
  let R₀ : ℝ := (1 / 12 : ℝ) ^ (1 / 2 : ℝ)
  let K : ℝ := expLipFactor R₀ * R₀ ^ 2
  let L : ℝ := max (trudingerConstant Ω * opRBound α * K) 1
  have hL_pos : 0 < L := by positivity
  let w : ℝ → ℝ := fun t ↦ ‖u t - v t‖
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := (hu.continuousOn.sub hv.continuousOn).norm
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hw_mem : MemLp w ∞ (volume.restrict (Set.Ioc 0 T)) := memLp_top_of_bound
    ((hw_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) Bw
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hBw t (Ioc_subset_Icc_self ht))
  have hineq : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      w t ≤ L * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * w τ := fun t ht ↦ by
    have h_int := intervalIntegrable_sub_rpow_expSourceDNeg_diff_of_le hα0 S ht.1.le ht.2 le_rfl
      hu.continuousOn hu_bd hv.continuousOn hv_bd
    have h_int_w : IntervalIntegrable (fun τ ↦ K * ((t - τ) ^ (α - 1) * w τ)) volume 0 t := by
      have h0 : IntervalIntegrable (fun τ ↦ w τ * (t - τ) ^ (α - 1)) volume 0 t :=
        (intervalIntegrable_sub_rpow_aux hα0 t 0 t).continuousOn_mul
          (by rw [Set.uIcc_of_le ht.1.le]; exact hw_cont.mono (Icc_subset_Icc_right ht.2))
      simpa only [mul_comm, mul_assoc, mul_left_comm] using h0.const_mul K
    have hmono : (∫ τ in (0 : ℝ)..t,
          (t - τ) ^ (α - 1) * ‖expSourceDNeg S (u τ) - expSourceDNeg S (v τ)‖) ≤
        K * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * w τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1.le h_int h_int_w fun τ hτ ↦ ?_
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans ht.2⟩
      exact (mul_le_mul_of_nonneg_left (norm_expSourceDNeg_sub_le_of_bound S le_rfl
        (hu_bd τ hτ_icc) (hv_bd τ hτ_icc))
        (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)).trans_eq (by dsimp only [K, w]; ring)
    have hduh := norm_expDuhamel_sub_integral_le_of_le hα0 hα1 S hΩ_bdd ht.1.le ht.2 le_rfl
      hu.continuousOn hu_bd hv.continuousOn hv_bd
    rw [show expDuhamel hα0 hα1 S hΩ_bdd u t - expDuhamel hα0 hα1 S hΩ_bdd v t = u t - v t by
      rw [hu.mild_eq (Ioc_subset_Icc_self ht), hv.mild_eq (Ioc_subset_Icc_self ht)]; abel] at hduh
    have hC_nn : 0 ≤ trudingerConstant Ω * opRBound α :=
      mul_nonneg (trudingerConstant_pos Ω).le (opRBound_pos α).le
    exact (hduh.trans ((mul_le_mul_of_nonneg_left hmono hC_nn).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (intervalIntegral.integral_nonneg ht.1.le fun τ hτ ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _) (norm_nonneg _)))
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.at_zero hT.le, hv.at_zero hT.le]
  · refine sub_eq_zero.mp (norm_le_zero_iff.mp (by
      by_contra! hwt
      let ml := Real.mittagLeffler α 1 (L * Real.Gamma α * t ^ α)
      have hmax : 0 < max ml 1 := zero_lt_one.trans_le (le_max_right _ _)
      have hgron := fractional_gronwall_linfty hα0 hα1 (m := w t / (2 * max ml 1))
        (div_pos hwt (by positivity)) hL_pos hT hw_mem
        (fun s hs ↦ (hineq s hs).trans (le_add_of_nonneg_left (by positivity))) t ⟨ht_pos, ht.2⟩
      have hml : w t / (2 * max ml 1) * ml ≤ w t / 2 :=
        ((mul_le_mul_of_nonneg_left ((div_le_one hmax).mpr (le_max_left _ _))
          (by linarith : 0 ≤ w t / 2)).trans_eq (mul_one _)).trans_eq' (by ring)
      linarith))

/-- **Theorem 4.6 (Unconditional Uniqueness in $C([0, T]; L^\Xi(\Omega))$)**: for any
`0 < α < 1`, bounded open `Ω ⊆ ℝ²`, `T > 0`, and initial datum `u₀ : DScale S 1`, if `u` is an
exponential mild solution remaining strictly inside the Orlicz ball
`‖u t‖ < (1 / 12) ^ (1 / 2)` on `[0, T]`, then `u` coincides on `[0, T]` with **every**
exponential mild solution `v ∈ C([0, T]; L^\Xi(\Omega))` sharing `u₀` (with no a priori
`WeightedSpaceU` assumption on `v`). -/
theorem theorem4_7_exp_uniqueness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} (hT : 0 < T) {u₀ : DScale S 1} {u v : ℝ → OrliczExpSpace Ω}
    (hu : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u)
    (hv : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ v)
    (hu_ball : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ < (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = v t := by
  let R₀ : ℝ := (1 / 12 : ℝ) ^ (1 / 2 : ℝ)
  let A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) T | ∀ t ∈ Set.Icc (0 : ℝ) s, u t = v t}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT.le⟩, fun t ht ↦ by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1; rw [hu.at_zero hT.le, hv.at_zero hT.le]⟩
  have hbdd : BddAbove A := ⟨T, fun s hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) T := ⟨le_csSup hbdd h0A, csSup_le ⟨0, h0A⟩ fun s hs ↦ hs.1.2⟩
  have heq_Ico : ∀ t ∈ Set.Ico (0 : ℝ) t₀, u t = v t := fun t ht ↦ by
    obtain ⟨s, hsA, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ ht.2; exact hsA.2 t ⟨ht.1, hts.le⟩
  have heq_t₀ : u t₀ = v t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1 with ht₀_zero | ht₀_pos
    · rw [← ht₀_zero, hu.at_zero hT.le, hv.at_zero hT.le]
    · have hIoo_mem : Set.Ioo 0 t₀ ∈ 𝓝[<] t₀ := by
        rw [show Set.Ioo 0 t₀ = Set.Iio t₀ ∩ Set.Ioi 0 from Set.Iio_inter_Ioi.symm]
        exact inter_mem_nhdsWithin (Set.Iio t₀) (Ioi_mem_nhds ht₀_pos)
      have hnhds : 𝓝[<] t₀ ≤ 𝓝[Set.Icc 0 T] t₀ :=
        nhdsWithin_le_of_mem (mem_of_superset hIoo_mem fun t ht ↦ ⟨ht.1.le,
          ht.2.le.trans ht₀_mem.2⟩)
      have hev : u =ᶠ[𝓝[<] t₀] v :=
        eventually_of_mem hIoo_mem fun t ht ↦ heq_Ico t (Ioo_subset_Ico_self ht)
      exact tendsto_nhds_unique ((hu.continuousOn t₀ ht₀_mem).mono_left hnhds)
        (((hv.continuousOn t₀ ht₀_mem).mono_left hnhds).congr' hev.symm)
  have heq_Icc : ∀ t ∈ Set.Icc (0 : ℝ) t₀, u t = v t := fun t ht ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ heq_t₀) (fun h ↦ heq_Ico t ⟨ht.1, h⟩)
  by_contra! hnot
  obtain ⟨t_bad, ht_bad, hne⟩ := hnot
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_mem.2 fun h ↦ hne (heq_Icc t_bad (h ▸ ht_bad))
  have hv_lt : ‖v t₀‖ < R₀ := by rw [← heq_t₀]; exact hu_ball t₀ ht₀_mem
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hv.continuousOn t₀ ht₀_mem).norm (R₀ - ‖v t₀‖)
      (sub_pos.mpr hv_lt)
  let T₁ : ℝ := min T (t₀ + δ / 2)
  have hT₁_gt : t₀ < T₁ := lt_min ht₀_lt (by linarith)
  have hT₁_le : T₁ ≤ T := min_le_left _ _
  have hT₁_pos : 0 < T₁ := ht₀_mem.1.trans_lt hT₁_gt
  have hv_bd : ∀ t ∈ Set.Icc (0 : ℝ) T₁, ‖v t‖ ≤ R₀ := fun t ht ↦ by
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · rw [← heq_Icc t ⟨ht.1, htt₀⟩]; exact (hu_ball t (Icc_subset_Icc_right hT₁_le ht)).le
    · have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htt₀)]
        have : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right _ _); linarith
      have hdv := hδ (Icc_subset_Icc_right hT₁_le ht) hdist
      rw [Real.dist_eq, abs_lt] at hdv; linarith
  have heq_T₁ := exp_uniqueness_of_le_ball hα0 hα1 S hΩ_bdd hT₁_pos (hu.mono hT₁_le)
    (hv.mono hT₁_le) (fun t ht ↦ (hu_ball t (Icc_subset_Icc_right hT₁_le ht)).le) hv_bd
  linarith [le_csSup hbdd (⟨⟨hT₁_pos.le, hT₁_le⟩, heq_T₁⟩ : T₁ ∈ A)]

/-- **Theorem 4.6 (Finite-Horizon Global Existence and Unconditional Uniqueness)**: for any
`0 < α < 2 / 3`, bounded open `Ω ⊆ ℝ²`, ANY time horizon `T > 0` (covering both `T ≤ T_*` and
`T > T_*` uniformly), and sufficiently small `u₀ : DScale S 1`, `expPicard` converges uniformly
on `[0, T]` in $L^\Xi(\Omega)$ to `u ∈ WeightedSpaceU Ω α T M`, which is the **unique**
exponential mild solution in $C([0, T]; L^\Xi(\Omega))$ with initial datum `u₀`. -/
theorem theorem4_7_exp_global_existence_on {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} (hT : 0 < T) (u₀ : DScale S 1)
    (hM_ball : 2 * trudingerConstant Ω * opSBound α S * ‖u₀‖ < (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hM_beta :
      expContractionConst Ω α (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖) *
        ProbabilityTheory.beta α (1 - 3 * α / 2) ≤ 1 / 2)
    (hM_split :
      64 * (ProbabilityTheory.beta α (1 - 3 * α / 2)) ^ 2 *
        (expContractionConst Ω α (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖)) ^ 3 ≤ α) :
    ∃ u : ℝ → OrliczExpSpace Ω,
      IsExpMildSolution hα0 (hα23.trans (by norm_num)) S hΩ_bdd T u₀ u ∧
      u ∈ WeightedSpaceU Ω α T (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖) ∧
      TendstoUniformlyOn (expPicard hα0 (hα23.trans (by norm_num)) S hΩ_bdd u₀) u atTop
        (Set.Icc 0 T) ∧
      (∀ v : ℝ → OrliczExpSpace Ω,
        IsExpMildSolution hα0 (hα23.trans (by norm_num)) S hΩ_bdd T u₀ v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u t) := by
  classical
  have hα1 : α < 1 := hα23.trans (by norm_num)
  let M : ℝ := 2 * trudingerConstant Ω * opSBound α S * ‖u₀‖
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (trudingerConstant_pos Ω).le) (opSBound_pos α S).le) (norm_nonneg u₀)
  let w := expPicard hα0 hα1 S hΩ_bdd u₀
  have hw_mem (n : ℕ) : w n ∈ WeightedSpaceU Ω α T M :=
    expPicard_mem_weightedSpaceU hα0 hα23 S hΩ_bdd hT u₀ le_rfl hM_ball.le hM_beta hM_split n
  have hw_step (n : ℕ) : weightedUNorm α T (w (n + 1) - w n) ≤ (1 / 2 : ℝ) ^ n * M := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, show w 1 - w 0 = expDuhamel hα0 hα1 S hΩ_bdd (w 0) -
          expDuhamel hα0 hα1 S hΩ_bdd (fun _ ↦ 0) from funext fun t ↦ by
        simp only [w, Pi.sub_apply, expPicard_succ, expPicard_zero_iter, expDuhamel_const_zero,
          sub_zero, add_sub_cancel_left]]
      have hcontr := expDuhamel_weightedUNorm_sub_le hα0 hα23 S hΩ_bdd hT hM_nn hM_ball.le hM_beta
        hM_split (hw_mem 0) (zero_mem_weightedSpaceU Ω hM_nn)
      rw [weightedUNorm_sub_zero] at hcontr
      exact hcontr.trans (by
        linarith [((mem_weightedSpaceU_iff_weightedUNorm_le hα0.le hT.le hM_nn).mp (hw_mem 0)).2])
    | succ n ih =>
      rw [show w (n + 2) - w (n + 1) = expDuhamel hα0 hα1 S hΩ_bdd (w (n + 1)) -
          expDuhamel hα0 hα1 S hΩ_bdd (w n) from
        funext fun t ↦ by simp only [w, Pi.sub_apply, expPicard_succ]; abel]
      exact (expDuhamel_weightedUNorm_sub_le hα0 hα23 S hΩ_bdd hT hM_nn hM_ball.le hM_beta hM_split
        (hw_mem (n + 1)) (hw_mem n)).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq
        (by rw [pow_succ']; ring))
  have h_unif : UniformCauchySeqOn w atTop (Set.Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * M)) ε hε
    refine ⟨N₀, fun m hm n hn t ht ↦ ?_⟩
    wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    have hgeom : (∑ i ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ i) ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have : 0 ≤ (1 / 2 : ℝ) ^ (m - n) := pow_nonneg (by norm_num) _
      linarith [show ((1 / 2 : ℝ) ^ (m - n) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (m - n)) by ring]
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hN0_lt : 2 * M * (1 / 2 : ℝ) ^ N₀ < ε := by
      have h := hN₀ N₀ le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    calc dist (w m t) (w n t)
        ≤ ∑ j ∈ Finset.Ico n m, ‖w (j + 1) t - w j t‖ := by
          rw [dist_eq_norm]
          simpa only [Nat.add_sub_of_le hnm] using norm_sub_le_sum_Ico_exp (fun j ↦ w j t) n (m - n)
      _ ≤ ∑ j ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ j * M := Finset.sum_le_sum fun j _ ↦
          (norm_le_weightedUNorm (α := α) ((hw_mem (j + 1)).1.sub (hw_mem j).1) ht).trans
            (hw_step j)
      _ = M * ((1 / 2 : ℝ) ^ n * ∑ i ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ i) := by
          rw [← Finset.sum_mul, mul_comm, Finset.sum_Ico_eq_sum_range]
          simp_rw [pow_add, ← Finset.mul_sum]
      _ ≤ M * ((1 / 2 : ℝ) ^ N₀ * 2) := by gcongr
      _ < ε := by linarith
  have h_ex : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ y, Tendsto (fun n ↦ w n t) atTop (𝓝 y) :=
    fun t ht ↦ cauchySeq_tendsto_of_complete (h_unif.cauchySeq ht)
  let u : ℝ → OrliczExpSpace Ω := fun t ↦ if ht : t ∈ Set.Icc 0 T then (h_ex t ht).choose else 0
  have h_pt : ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun n ↦ w n t) atTop (𝓝 (u t)) := fun t ht ↦ by
    dsimp only [u]; split_ifs; exact (h_ex t ht).choose_spec
  have h_tu := h_unif.tendstoUniformlyOn_of_tendsto h_pt
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    h_tu.continuousOn (Frequently.of_forall fun n ↦ (hw_mem n).1)
  have hu_unif : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ M := fun t ht ↦
    le_of_tendsto (h_pt t ht).norm (Eventually.of_forall fun n ↦ (hw_mem n).2.1 t ht)
  have hu_mem : u ∈ WeightedSpaceU Ω α T M := ⟨hu_cont, hu_unif, fun t ht ↦
    le_of_tendsto ((h_pt t (Ioc_subset_Icc_self ht)).norm.const_mul (t ^ (α / 2)))
      (Eventually.of_forall fun n ↦ (hw_mem n).2.2 t ht)⟩
  have hg_lim : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ expSourceDNeg S (w n τ)) atTop (𝓝 (expSourceDNeg S (u τ))) := fun τ hτ ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦
        norm_expSourceDNeg_sub_le_of_bound S hM_ball.le ((hw_mem n).2.1 τ hτ) (hu_unif τ hτ)) ?_)
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp
      (h_pt τ hτ)).const_mul (expLipFactor M * M ^ 2)
  have hu_sol : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u := by
    refine ⟨hu_cont, fun t ht ↦ expSource_memLp_two ((hu_unif t ht).trans hM_ball.le),
      fun t ht ↦ ?_⟩
    have h_duh_lim := tendsto_duhamelOpR_of_dominated hα0 hα1 S zero_le_one le_rfl (by norm_num)
      (fun n ↦ aestronglyMeasurable_expSourceDNeg_of_continuousOn S (hw_mem n).1
        fun τ hτ ↦ ((hw_mem n).2.1 τ hτ).trans hM_ball.le)
      (fun n τ hτ ↦ norm_expSourceDNeg_le_of_bound S hM_ball.le ((hw_mem n).2.1 τ hτ)) hg_lim ht
    have h_rhs_lim : Tendsto (fun n ↦ w (n + 1) t) atTop
        (𝓝 (dOneToOrliczExpCLM S hΩ_bdd (opS hα0 hα1 S zero_le_one t u₀) +
          expDuhamel hα0 hα1 S hΩ_bdd u t)) := by
      rw [expDuhamel_def]
      rw [show (fun n ↦ w (n + 1) t) = fun n ↦ dOneToOrliczExpCLM S hΩ_bdd
          (opS hα0 hα1 S zero_le_one t u₀) + dOneToOrliczExpCLM S hΩ_bdd
            (duhamelOpR hα0 hα1 S zero_le_one le_rfl (by norm_num)
              (fun τ ↦ expSourceDNeg S (w n τ)) t) from
        funext fun n ↦ by dsimp only [w]; rw [expPicard_succ, expDuhamel_def]]
      exact tendsto_const_nhds.add (((dOneToOrliczExpCLM S hΩ_bdd).continuous.tendsto _).comp
        h_duh_lim)
    exact tendsto_nhds_unique
      (by simpa only [Function.comp_def] using (h_pt t ht).comp (tendsto_add_atTop_nat 1))
      h_rhs_lim
  exact ⟨u, hu_sol, hu_mem, h_tu, fun v hv t ht ↦
    (theorem4_7_exp_uniqueness hα0 hα1 S hΩ_bdd hT hu_sol hv
      (fun s hs ↦ (hu_unif s hs).trans_lt hM_ball) t ht).symm⟩

/-- **Theorem 4.6 (Global Existence and Unconditional Uniqueness on `[0, ∞)`)**: for small
`u₀ : DScale S 1`, there exists a global continuous curve `u : ℝ → OrliczExpSpace Ω` on `[0, ∞)`
which on every `[0, T]` (`T > 0`) is a mild solution in `WeightedSpaceU` and is **unique among
all exponential mild solutions in $C([0, T]; L^\Xi(\Omega))$**. -/
theorem theorem4_7_exp_global_existence {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u₀ : DScale S 1)
    (hM_ball : 2 * trudingerConstant Ω * opSBound α S * ‖u₀‖ < (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hM_beta :
      expContractionConst Ω α (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖) *
        ProbabilityTheory.beta α (1 - 3 * α / 2) ≤ 1 / 2)
    (hM_split :
      64 * (ProbabilityTheory.beta α (1 - 3 * α / 2)) ^ 2 *
        (expContractionConst Ω α (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖)) ^ 3 ≤ α) :
    ∃ u : ℝ → OrliczExpSpace Ω,
      ContinuousOn u (Set.Ici 0) ∧
      (∀ {T : ℝ}, 0 < T →
        IsExpMildSolution hα0 (hα23.trans (by norm_num)) S hΩ_bdd T u₀ u ∧
        u ∈ WeightedSpaceU Ω α T (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖)) ∧
      (∀ {T : ℝ} {v : ℝ → OrliczExpSpace Ω}, 0 < T →
        IsExpMildSolution hα0 (hα23.trans (by norm_num)) S hΩ_bdd T u₀ v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u t) := by
  let hα1 : α < 1 := hα23.trans (by norm_num)
  let M : ℝ := 2 * trudingerConstant Ω * opSBound α S * ‖u₀‖
  have hex (N : ℕ) := theorem4_7_exp_global_existence_on hα0 hα23 S hΩ_bdd
    (by positivity : (0 : ℝ) < (N : ℝ) + 1) u₀ hM_ball hM_beta hM_split
  let uₙ : ℕ → ℝ → OrliczExpSpace Ω := fun N ↦ (hex N).choose
  let u : ℝ → OrliczExpSpace Ω := fun t ↦ uₙ (Nat.floor (max t 0)) t
  have hagree {T : ℝ} (_ : 0 < T) : Set.EqOn u (uₙ (Nat.floor T)) (Set.Icc 0 T) := fun t ht ↦ by
    change uₙ (Nat.floor (max t 0)) t = uₙ (Nat.floor T) t; rw [max_eq_left ht.1]
    have hkN : (Nat.floor t : ℝ) + 1 ≤ (Nat.floor T : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.floor_mono ht.2)
    have hmono : IsExpMildSolution hα0 hα1 S hΩ_bdd
        ((Nat.floor t : ℝ) + 1) u₀ (uₙ (Nat.floor T)) :=
      (hex (Nat.floor T)).choose_spec.1.mono hkN
    exact ((hex (Nat.floor t)).choose_spec.2.2.2 _ hmono t
      ⟨ht.1, (Nat.lt_floor_add_one t).le⟩).symm
  have hmild {T : ℝ} (hT : 0 < T) :
      IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ u ∧ u ∈ WeightedSpaceU Ω α T M := by
    let N₀ : ℕ := Nat.floor T
    have hTN : T ≤ (N₀ : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    have heq_on := hagree hT
    have huN_T : IsExpMildSolution hα0 hα1 S hΩ_bdd T u₀ (uₙ N₀) :=
      (hex N₀).choose_spec.1.mono hTN
    have hN : uₙ N₀ ∈ WeightedSpaceU Ω α ((N₀ : ℝ) + 1) M := (hex N₀).choose_spec.2.1
    have hu_mem : u ∈ WeightedSpaceU Ω α T M :=
      ⟨(hN.1.mono (Icc_subset_Icc_right hTN)).congr heq_on,
        fun t ht ↦ by rw [heq_on ht]; exact hN.2.1 t (Icc_subset_Icc_right hTN ht),
        fun t ht ↦ by
          rw [heq_on (Ioc_subset_Icc_self ht)]
          exact hN.2.2 t (Ioc_subset_Ioc_right hTN ht)⟩
    refine ⟨⟨hu_mem.1, fun t ht ↦ by rw [heq_on ht]; exact huN_T.source_memLp ht, fun t ht ↦ ?_⟩,
      hu_mem⟩
    rw [heq_on ht, huN_T.mild_eq ht, expDuhamel_def, expDuhamel_def, duhamelOpR_def, duhamelOpR_def]
    congr 2; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ; rw [heq_on ⟨hτ.1, hτ.2.trans ht.2⟩]
  refine ⟨u, fun t (ht : 0 ≤ t) ↦ ?_, hmild, fun {T v} hT hv t ht ↦
    (theorem4_7_exp_uniqueness hα0 hα1 S hΩ_bdd hT (hmild hT).1 hv
      (fun s hs ↦ ((hmild hT).2.2.1 s hs).trans_lt hM_ball) t ht).symm⟩
  have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact ((hmild (by positivity : (0 : ℝ) < t + 1)).1.continuousOn t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- **Explicit small-data threshold radius** for Theorem 4.6: there exists `δ > 0` such that
every `u₀ : DScale S 1` with `‖u₀‖ ≤ δ` satisfies all strict smallness hypotheses of
`theorem4_7_exp_global_existence_on` and `theorem4_7_exp_global_existence`. -/
theorem theorem4_7_exp_small_data_exists_radius {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω) :
    ∃ δ > 0, ∀ u₀ : DScale S 1, ‖u₀‖ ≤ δ →
      2 * trudingerConstant Ω * opSBound α S * ‖u₀‖ < (1 / 12 : ℝ) ^ (1 / 2 : ℝ) ∧
      expContractionConst Ω α (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖) *
        ProbabilityTheory.beta α (1 - 3 * α / 2) ≤ 1 / 2 ∧
      64 * (ProbabilityTheory.beta α (1 - 3 * α / 2)) ^ 2 *
        (expContractionConst Ω α (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖)) ^ 3 ≤ α := by
  let K₀ : ℝ := expLipFactor ((1 / 12 : ℝ) ^ (1 / 2 : ℝ))
  let D₁ : ℝ := trudingerConstant Ω * opRBound α * K₀
  let B : ℝ := ProbabilityTheory.beta α (1 - 3 * α / 2)
  have hD₁_pos : 0 < D₁ :=
    mul_pos (mul_pos (trudingerConstant_pos Ω) (opRBound_pos α)) (expLipFactor_pos _)
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos hα0 (by linarith)
  let s : ℝ := min (1 / 24 : ℝ) (min (1 / (2 * D₁ * B)) ((α / (64 * B ^ 2)) ^ (1 / 3 : ℝ) / D₁))
  have hs_pos : 0 < s := lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) hD₁_pos))
  let c₀ : ℝ := 2 * trudingerConstant Ω * opSBound α S
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos zero_lt_two (trudingerConstant_pos Ω)) (opSBound_pos α S)
  refine ⟨Real.sqrt s / c₀, div_pos (Real.sqrt_pos.mpr hs_pos) hc₀_pos, fun u₀ hu₀ ↦ ?_⟩
  let M : ℝ := c₀ * ‖u₀‖
  have hM_nn : 0 ≤ M := mul_nonneg hc₀_pos.le (norm_nonneg u₀)
  have hM_sq : M ^ 2 ≤ s := by
    have h1 := pow_le_pow_left₀ hM_nn
      ((mul_le_mul_of_nonneg_left hu₀ hc₀_pos.le).trans_eq (mul_div_cancel₀ _ hc₀_pos.ne')) 2
    rwa [Real.sq_sqrt hs_pos.le] at h1
  have hM_ball : M < (1 / 12 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hM_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) ((hM_sq.trans (min_le_left _ _)).trans_lt (by norm_num))
  have hA_le : expContractionConst Ω α M ≤ D₁ * s := by
    rw [expContractionConst_def]
    have hLip := expLipFactor_mono hM_nn hM_ball.le
    have hC_nn : 0 ≤ trudingerConstant Ω * opRBound α :=
      mul_nonneg (trudingerConstant_pos Ω).le (opRBound_pos α).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hLip hC_nn) hM_sq (sq_nonneg M)
      (mul_nonneg hC_nn (expLipFactor_pos _).le)
  refine ⟨hM_ball, ?_, ?_⟩
  · calc expContractionConst Ω α M * B ≤ (D₁ * s) * B := mul_le_mul_of_nonneg_right hA_le hB_pos.le
      _ ≤ (D₁ * (1 / (2 * D₁ * B))) * B := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = 1 / 2 := by field_simp [hD₁_pos.ne', hB_pos.ne']
  · have h1 : expContractionConst Ω α M ≤ (α / (64 * B ^ 2)) ^ (1 / 3 : ℝ) :=
      (hA_le.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hD₁_pos.le)).trans_eq (mul_div_cancel₀ _ hD₁_pos.ne')
    have hA_cube : (expContractionConst Ω α M) ^ 3 ≤ α / (64 * B ^ 2) :=
      (pow_le_pow_left₀ (expContractionConst_nonneg Ω α M) h1 3).trans_eq (by
        rw [← Real.rpow_natCast ((α / (64 * B ^ 2)) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul (by positivity)]; norm_num)
    exact (mul_le_mul_of_nonneg_left hA_cube (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

/-- **Theorem 4.6 (Small-Data Global Well-Posedness in $C([0, \infty); L^\Xi(\Omega))$)**:
for any `0 < α < 2 / 3` and bounded open `Ω ⊆ ℝ²`, there exists `δ > 0` such that for every
`u₀ : DScale S 1` with `‖u₀‖ ≤ δ`, there exists a global curve `u : ℝ → OrliczExpSpace Ω` on
`[0, ∞)` which on every `[0, T]` (`T > 0`) is a mild solution in `WeightedSpaceU` and is
**unique among all mild solutions in $C([0, T]; L^\Xi(\Omega))$**. -/
theorem theorem4_7_exp_well_posedness {α : ℝ} (hα0 : 0 < α) (hα23 : α < 2 / 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ δ > 0, ∀ {u₀ : DScale S 1}, ‖u₀‖ ≤ δ →
      ∃ u : ℝ → OrliczExpSpace Ω,
        ContinuousOn u (Set.Ici 0) ∧
        (∀ {T : ℝ}, 0 < T →
          IsExpMildSolution hα0 (hα23.trans (by norm_num)) S hΩ_bdd T u₀ u ∧
          u ∈ WeightedSpaceU Ω α T (2 * trudingerConstant Ω * opSBound α S * ‖u₀‖)) ∧
        (∀ {T : ℝ} {v : ℝ → OrliczExpSpace Ω}, 0 < T →
          IsExpMildSolution hα0 (hα23.trans (by norm_num)) S hΩ_bdd T u₀ v →
          ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u t) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := theorem4_7_exp_small_data_exists_radius hα0 hα23 S
  refine ⟨δ, hδ_pos, fun {u₀} hu₀ ↦ ?_⟩
  obtain ⟨hball, hbeta, hsplit⟩ := hδ u₀ hu₀
  exact theorem4_7_exp_global_existence hα0 hα23 S hΩ_bdd u₀ hball hbeta hsplit

end MildSolutionsAndTheorem4_7

/-! ### Section 5: Non-Vacuity Domain Witness on the 2D Open Unit Ball $B(0, 1)$ -/

section NonVacuityWitness

/-- **Non-vacuity domain witness**: on the 2D open unit ball `unitBallOpen 2` with a Dirichlet
Laplacian spectrum `S`, fractional order `α = 1 / 2 ∈ (0, 2 / 3)`, horizon `T = 1`, and a
nonzero scaled smooth bump datum `u₀ = c • bumpDScaleOne S ≠ 0`, all hypotheses of Lemma 4.5
and Theorem 4.6 hold jointly, yielding a unique nonzero global exponential mild solution
`u ∈ C([0, ∞); L^Ξ(B(0, 1)))` (unique across all mild solutions in $C([0, T]; L^\Xi(B(0, 1)))$). -/
theorem unitBall_exp_witness :
    ∃ (S : DirichletSpectrum (unitBallOpen 2))
      (u₀ : DScale S 1)
      (M : ℝ)
      (u : ℝ → OrliczExpSpace (unitBallOpen 2)),
      u₀ ≠ 0 ∧ 0 < M ∧
      M = 2 * trudingerConstant (unitBallOpen 2) * opSBound (1 / 2) S * ‖u₀‖ ∧
      M < (1 / 12 : ℝ) ^ (1 / 2 : ℝ) ∧
      expContractionConst (unitBallOpen 2) (1 / 2) M *
        ProbabilityTheory.beta (1 / 2) (1 - 3 * (1 / 2 : ℝ) / 2) ≤ 1 / 2 ∧
      64 * (ProbabilityTheory.beta (1 / 2) (1 - 3 * (1 / 2 : ℝ) / 2)) ^ 2 *
        (expContractionConst (unitBallOpen 2) (1 / 2) M) ^ 3 ≤ 1 / 2 ∧
      ContinuousOn u (Set.Ici 0) ∧
      u 0 ≠ 0 ∧
      (∀ {T : ℝ}, 0 < T →
        IsExpMildSolution (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) S (isBounded_unitBallOpen 2) T u₀ u ∧
        u ∈ WeightedSpaceU (unitBallOpen 2) (1 / 2) T M) ∧
      (∀ {T : ℝ}, 0 < T → ∀ {w : ℝ → OrliczExpSpace (unitBallOpen 2)},
        IsExpMildSolution (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) S (isBounded_unitBallOpen 2) T u₀ w →
        ∀ t ∈ Set.Icc (0 : ℝ) T, w t = u t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖expDuhamel (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            S (isBounded_unitBallOpen 2) u t‖ ≤
          (expContractionConst (unitBallOpen 2) (1 / 2) M * (1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) *
            unifNormOn 1 u) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα23 : (1 / 2 : ℝ) < 2 / 3 := by norm_num
  obtain ⟨S⟩ := nonempty_dirichletSpectrum (by norm_num : 0 < 2)
    (isBounded_unitBallOpen 2) (nonempty_unitBallOpen 2)
  obtain ⟨δ, hδ_pos, hδ⟩ := theorem4_7_exp_small_data_exists_radius hα0 hα23 S
  have hbump_pos : 0 < ‖bumpDScaleOne S‖ := norm_bumpDScaleOne_pos S
  let u₀ : DScale S 1 := (δ / ‖bumpDScaleOne S‖) • bumpDScaleOne S
  have hu₀_norm : ‖u₀‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hδ_pos hbump_pos).le,
      div_mul_cancel₀ _ hbump_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := by rw [← norm_pos_iff, hu₀_norm]; exact hδ_pos
  obtain ⟨hball, hbeta, hsplit⟩ := hδ u₀ (le_of_eq hu₀_norm)
  let M : ℝ := 2 * trudingerConstant (unitBallOpen 2) * opSBound (1 / 2) S * ‖u₀‖
  have hM_pos : 0 < M := by
    dsimp only [M]; rw [hu₀_norm]
    exact mul_pos (mul_pos (mul_pos zero_lt_two
      (trudingerConstant_pos (unitBallOpen 2))) (opSBound_pos (1 / 2) S)) hδ_pos
  obtain ⟨u, hu_cont, hu_mild, hu_uniq⟩ :=
    theorem4_7_exp_global_existence hα0 hα23 S (isBounded_unitBallOpen 2) u₀ hball hbeta hsplit
  have hu0_ne : u 0 ≠ 0 := fun hz ↦ hu₀_ne (dOneToOrliczExpCLM_injective S
    (isBounded_unitBallOpen 2) ((hu_mild zero_lt_one).1.at_zero zero_le_one ▸ hz.trans
      (map_zero _).symm))
  refine ⟨S, u₀, M, u, hu₀_ne, hM_pos, rfl, hball, hbeta, hsplit, hu_cont, hu0_ne, hu_mild,
    fun hT _ hw t ht ↦ hu_uniq hT hw t ht, fun t ht ↦ ?_⟩
  have h46 := (lemma4_6_exp_contraction_estimates hα0 hα23 S (isBounded_unitBallOpen 2)
    zero_lt_one hball.le (hu_mild zero_lt_one).2 (zero_mem_weightedSpaceU _ hM_pos.le)).1 t ht
  rwa [expDuhamel_const_zero, sub_zero, unifNormOn_sub_zero] at h46

end NonVacuityWitness

end Papers.arxiv_2108_07681
