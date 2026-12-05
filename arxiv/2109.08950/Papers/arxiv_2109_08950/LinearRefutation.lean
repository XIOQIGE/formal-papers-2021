module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov, "Picard
   approximation of a singular backward stochastic nonlinear Volterra integral equation",
   arXiv:2109.08950, https://arxiv.org/abs/2109.08950. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08950.Defs
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Refutation of Lemma 2.1 for Linear Singular BSVIEs

This module proves, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that Lemma 2.1 (`\label{lem1}`, `\eqref{ineq1}` in
`main.tex:192-204`) is false even under all standing assumptions,
via three mathematically independent counterexamples:

1. **Deterministic `T`-scaling failure**: with $\xi = 0$, $g = 0$, constant unit-norm
   $f(t, s, \omega) = v_0$, $\alpha = 3/4$, $T = 2^{-8}$, and $t = 0$, every mild solution
   satisfies `linearBSVIERHS < spaceMSqNorm` (`not_lemma_2_1_of_basis`, `not_lemma_2_1`).
2. **Fixed-`t` evaluation defect**: with $\xi = 0$, $g = 0$, and $f(t, s, \omega) = t v_0$, at
   $t = 0$ the right-hand side vanishes identically while every mild solution satisfies
   `0 < spaceMSqNorm` for every $T > 0$ and $\alpha \in (1/2, 1)$
   (`not_lemma_2_1_fixedT_of_basis`).
3. **Stochastic `y`-term scaling failure**: with $f = 0$, $g = 0$, and
   $\xi(\omega) = \beta_{k_0}(T, \omega) v_0$ (for a positive eigenvalue $\lambda_{k_0} > 0$), at
   $\alpha = 3/4$ and $T = 10000$, every mild solution satisfies
   `yEnergyNormSq = (4/15) * T^(5/2) > 8 * T + 16 * T^2 = linearBSVIERHS`
   (`not_lemma_2_1_zero_f_g`).

## Main declarations

* `Papers.arxiv_2109_08950.linearBSVIERHS`, `Papers.arxiv_2109_08950.linearBSVIERHS_def`
* `Papers.arxiv_2109_08950.deterministicTScaling_admissible`,
  `Papers.arxiv_2109_08950.deterministicTScaling_mildSolution`,
  `Papers.arxiv_2109_08950.deterministicTScaling_gt_rhs_of_mildSolution`,
  `Papers.arxiv_2109_08950.not_lemma_2_1_of_basis`,
  `Papers.arxiv_2109_08950.not_lemma_2_1`
* `Papers.arxiv_2109_08950.fixedTDefect_admissible`,
  `Papers.arxiv_2109_08950.fixedTDefect_mildSolution`,
  `Papers.arxiv_2109_08950.not_lemma_2_1_fixedT_of_basis`
* `Papers.arxiv_2109_08950.stochasticYScaling_admissible`,
  `Papers.arxiv_2109_08950.stochasticYScaling_mildSolution`,
  `Papers.arxiv_2109_08950.stochasticYScaling_yEnergyNormSq`,
  `Papers.arxiv_2109_08950.stochasticYScaling_yEnergyNormSq_unique`,
  `Papers.arxiv_2109_08950.not_lemma_2_1_zero_f_g`
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace Papers.arxiv_2109_08950

/-! ### Right-hand side of `\eqref{ineq1}` and shared analytic helpers -/

section RHSAndHelpers

/-- Right-hand side of inequality `\eqref{ineq1}` in Lemma 2.1 (`main.tex:199-203`). -/
noncomputable def linearBSVIERHS
    {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H) (g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) (t : ℝ≥0) : ℝ :=
  8 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 16 * (T : ℝ) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P +
    16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) *
      ∫ ω, (∫ r in Set.Icc (t : ℝ) T, ‖f t r.toNNReal ω‖ ^ 2) ∂P +
    2 * ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
      l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω) ^ 2) ∂P

/-- Unfolding equality for `linearBSVIERHS`. -/
theorem linearBSVIERHS_def
    {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H) (g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) (t : ℝ≥0) :
    linearBSVIERHS P Q_sqrt T α ξ f g t =
      8 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 16 * (T : ℝ) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P +
        16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) *
          ∫ ω, (∫ r in Set.Icc (t : ℝ) T, ‖f t r.toNNReal ω‖ ^ 2) ∂P +
        2 * ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
          l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω) ^ 2) ∂P := by rfl

private lemma exists_norm_eq_one_of_nontrivial
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H] :
    ∃ v₀ : H, ‖v₀‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma sq_norm_integral_le_integral_norm_sq
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : Ω → H} (hX : MemLp X 2 P) :
    ‖∫ ω, X ω ∂P‖ ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have h1 : ‖∫ ω, X ω ∂P‖ ≤ ∫ ω, ‖X ω‖ ∂P := norm_integral_le_integral_norm X
  have h2 : ‖∫ ω, X ω ∂P‖ ^ 2 ≤ (∫ ω, ‖X ω‖ ∂P) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  let m : ℝ := ∫ ω, ‖X ω‖ ∂P
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) P := hX.norm.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX.norm.integrable_sq
  have hvar : 0 ≤ ∫ ω, (‖X ω‖ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_var : ∫ ω, (‖X ω‖ - m) ^ 2 ∂P =
      (∫ ω, ‖X ω‖ ^ 2 ∂P) - 2 * m * (∫ ω, ‖X ω‖ ∂P) + m ^ 2 := by
    have hexp : (fun ω ↦ (‖X ω‖ - m) ^ 2) =
        fun ω ↦ (‖X ω‖ ^ 2 - 2 * m * ‖X ω‖) + m ^ 2 := by
      ext ω; ring
    have hsub : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * m * ‖X ω‖) P :=
      hX2.sub (hX1.const_mul (2 * m))
    rw [hexp, integral_add hsub (integrable_const (m ^ 2)),
      integral_sub hX2 (hX1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [hint_var] at hvar
  dsimp only [m] at hvar
  linarith

private lemma isInSpaceM_memLp_eval_and_le
    {Ω U H : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q_sqrt : U →L[ℝ] U} {t T s : ℝ≥0}
    {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hM : IsInSpaceM ℱ P Q_sqrt t T x y) (hs : s ∈ Set.Icc t T) :
    MemLp (x s) 2 P ∧ ∫ ω, ‖x s ω‖ ^ 2 ∂P ≤ xSupSqNorm P t T x := by
  rw [isInSpaceM_iff] at hM
  have hmeas : AEStronglyMeasurable (x s) P :=
    ((hM.1 s hs.1 hs.2).mono (ℱ.le s)).aestronglyMeasurable
  have hle (ω : Ω) : ‖x s ω‖ ≤ sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Set.Icc t T) := by
    have hbdd : BddAbove ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Set.Icc t T) :=
      (isCompact_Icc.image_of_continuousOn
        (continuous_norm.comp_continuousOn (hM.2.1 ω))).bddAbove
    exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hmem : MemLp (x s) 2 P :=
    hM.2.2.1.mono' hmeas (Eventually.of_forall fun ω ↦ hle ω)
  refine ⟨hmem, ?_⟩
  rw [xSupSqNorm_def]
  have hsup_int : Integrable (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t T) ^ 2) P :=
    hM.2.2.1.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
      dsimp only
      have hnn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t T) :=
        Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
      rw [Real.norm_of_nonneg hnn])
  exact integral_mono hmem.norm.integrable_sq hsup_int fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (hle ω) 2

private lemma setIntegral_Icc_sub_rpow {a b r : ℝ} (hab : a ≤ b) (hr : -1 < r) :
    ∫ s in Set.Icc a b, (s - a) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ r) a, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private lemma setIntegral_Icc_sub_left_rpow {c r : ℝ} (hc : 0 ≤ c) (hr : -1 < r) :
    ∫ s in Set.Icc (0 : ℝ) c, (c - s) ^ r = c ^ (r + 1) / (r + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ r) c, sub_self, sub_zero,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_Icc_sub_rpow {a b r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ (s - a) ^ r) (Set.Icc a b) volume := by
  rcases le_or_gt a b with hab | hab
  · have hint : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ r) volume a b := by
      simpa [sub_eq_add_neg] using
        (intervalIntegral.intervalIntegrable_rpow' hr (a := a - a) (b := b - a)).comp_sub_right a
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint
  · rw [Set.Icc_eq_empty_of_lt hab]
    exact integrableOn_empty

private lemma isStronglyProgressiveOn_det_smul_ite
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E] [ContinuousSMul ℝ E]
    (P_set : ℝ≥0 → Prop) [DecidablePred P_set] (hP : MeasurableSet {s : ℝ≥0 | P_set s})
    {c : ℝ≥0 → ℝ} (hc : Continuous c) (v : E) :
    IsStronglyProgressiveOn ℱ T (fun s _ ↦ if P_set s then c s • v else 0) := by
  classical
  intro r _
  let mP : MeasurableSpace (Set.Iic r × Ω) := Subtype.instMeasurableSpace.prod (ℱ r)
  have hfst : @Measurable (Set.Iic r × Ω) ℝ≥0 mP _ (fun p ↦ p.1.1) :=
    measurable_subtype_coe.comp (@measurable_fst (Set.Iic r) Ω _ (ℱ r))
  have hset : @MeasurableSet (Set.Iic r × Ω) mP {p : Set.Iic r × Ω | P_set p.1.1} :=
    hP.preimage hfst
  have hc_sm : StronglyMeasurable[mP] (fun p : Set.Iic r × Ω ↦ c p.1.1 • v) :=
    (hc.stronglyMeasurable.comp_measurable hfst).smul stronglyMeasurable_const
  have heq : (fun p : Set.Iic r × Ω ↦ if P_set p.1.1 then c p.1.1 • v else 0) =
      {p : Set.Iic r × Ω | P_set p.1.1}.indicator (fun p ↦ c p.1.1 • v) := by
    ext ⟨⟨s, _⟩, ω⟩
    by_cases hs : P_set s <;> simp [hs]
  rw [heq]
  exact hc_sm.indicator hset

end RHSAndHelpers

/-! ### Counterexample 1: Deterministic `T`-scaling refutation -/

section DeterministicTScaling

variable {Ω U H κ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Constant-drift tuple `(0, fun _ _ _ ↦ v₀, 0)` is admissible for the linear singular BSVIE. -/
theorem deterministicTScaling_admissible
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (T : ℝ≥0) (v₀ : H) :
    IsLinearBSVIEAdmissible ℱ P Q_sqrt T 0 (fun _ _ _ ↦ v₀) 0 := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  refine ⟨stronglyMeasurable_zero, MemLp.zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    simpa only [one_smul] using isStronglyProgressiveOn_det_smul_ite ℱ T (fun s ↦ t ≤ s)
      measurableSet_Ici (continuous_const : Continuous fun _ : ℝ≥0 ↦ (1 : ℝ)) v₀
  · intro _ _
    exact Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  · intro t _
    exact integrable_const _
  · refine (integrable_const ((T : ℝ) ^ 2 / 2 * ‖v₀‖ ^ 2)).congr (Eventually.of_forall fun _ ↦ ?_)
    have hint_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫ _ in Set.Icc s (T : ℝ), ‖v₀‖ ^ 2) = ‖v₀‖ ^ 2 * ((T : ℝ) - s) := by
      intro s hs
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs.2, mul_comm]
    have heq_pow : (fun s : ℝ ↦ (T : ℝ) - s) = fun s : ℝ ↦ ((T : ℝ) - s) ^ (1 : ℝ) := by
      ext s; rw [Real.rpow_one]
    rw [setIntegral_congr_fun measurableSet_Icc hint_s, integral_const_mul, heq_pow,
      setIntegral_Icc_sub_left_rpow T.coe_nonneg (by norm_num : (-1 : ℝ) < 1)]
    norm_num
    ring
  · intro _ _
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
    exact isStronglyProgressiveOn_const ℱ T 0
  · intro _ _ _ _ _ _
    simp [ContinuousLinearMap.isHilbertSchmidt_zero]
  · exact Eventually.of_forall fun _ _ _ ↦ by simp
  · simp

/-- Explicit deterministic mild solution `x(t) = (((T - t)₊)^α / α) • v₀, y = 0` for constant
drift `f ≡ v₀`, `ξ = 0`, `g = 0`. -/
theorem deterministicTScaling_mildSolution
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (T : ℝ≥0) {α : ℝ} (hα : 1 / 2 < α)
    (v₀ : H) :
    IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α 0 (fun _ _ _ ↦ v₀) 0
      (fun t _ ↦ ((max ((T : ℝ) - (t : ℝ)) 0) ^ α / α) • v₀) 0 := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  let x : ℝ≥0 → Ω → H := fun t _ ↦ ((max ((T : ℝ) - (t : ℝ)) 0) ^ α / α) • v₀
  have hx_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ x t ω) := by
    have hc : Continuous (fun t : ℝ≥0 ↦ (max ((T : ℝ) - (t : ℝ)) 0) ^ α / α) :=
      (((continuous_const.sub NNReal.continuous_coe).max continuous_const).rpow_const
        fun _ ↦ Or.inr (by linarith)).div_const α
    exact hc.smul continuous_const
  have hM : IsInSpaceM ℱ P Q_sqrt 0 T x 0 := by
    rw [isInSpaceM_iff]
    refine ⟨fun _ _ _ ↦ stronglyMeasurable_const, fun ω ↦ (hx_cont ω).continuousOn, ?_,
      ?_, ?_, ?_⟩
    · have hconst : (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) =
          fun _ ↦ sSup ((fun s : ℝ≥0 ↦
            ‖((max ((T : ℝ) - (s : ℝ)) 0) ^ α / α) • v₀‖) '' Set.Icc 0 T) := rfl
      have hmeas : Measurable (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) := by
        rw [hconst]
        exact measurable_const
      refine (memLp_const ((T : ℝ) ^ α / α * ‖v₀‖)).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T) :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hne : ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc (0 : ℝ≥0) T).Nonempty :=
        ⟨‖x 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨s, _, rfl⟩
      simp only [x, norm_smul, Real.norm_eq_abs]
      have hmax_le : max ((T : ℝ) - (s : ℝ)) 0 ≤ (T : ℝ) := by
        simp only [max_le_iff, tsub_le_iff_right]
        exact ⟨le_add_of_nonneg_right s.coe_nonneg, T.coe_nonneg⟩
      have hrpow_le : (max ((T : ℝ) - (s : ℝ)) 0) ^ α ≤ (T : ℝ) ^ α :=
        Real.rpow_le_rpow (le_max_right _ _) hmax_le (by linarith)
      have hdiv_nn : 0 ≤ (max ((T : ℝ) - (s : ℝ)) 0) ^ α / α :=
        div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (by linarith)
      rw [abs_of_nonneg hdiv_nn]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow_le (by linarith))
        (norm_nonneg v₀)
    · intro _ _ _
      simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
      exact isStronglyProgressiveOn_const ℱ T 0
    · intro _ _ _ _ _ _ _
      simp [ContinuousLinearMap.isHilbertSchmidt_zero]
    · simp
  rw [isLinearBSVIEMildSolution_iff]
  refine ⟨hM, fun t ht ↦ ⟨?_, 0, ?_, Eventually.of_forall fun ω ↦ ?_⟩⟩
  · refine Eventually.of_forall fun _ ↦ ?_
    exact (integrableOn_Icc_sub_rpow (a := (t : ℝ)) (b := (T : ℝ)) (by linarith)).smul_const v₀
  · have heq : (fun s ω ↦ if s ∈ Set.Ioc t T
        then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
          (((0 : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) t s ω +
            (0 : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) t s ω) ∘L Q_sqrt) else 0) =
        (0 : ℝ≥0 → Ω → (U →L[ℝ] H)) := by
      ext s ω u; simp
    rw [heq]
    exact isCylindricalHSWienerIntegral_zero hW.normal_cyl.isCylindricalPreBrownian e T
  · simp only [Pi.zero_apply, zero_add, add_zero]
    have hα_simp : α - 1 + 1 = α := by ring
    rw [integral_smul_const, setIntegral_Icc_sub_rpow (NNReal.coe_le_coe.mpr ht) (by linarith),
      max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)), hα_simp]

/-- Under constant drift `f ≡ v₀` (`‖v₀‖ = 1`), `ξ = 0`, `g = 0`, `α = 3/4`, and `T = 2^{-8}`,
**every** mild solution `(x, y)` strictly violates inequality `\eqref{ineq1}` at `t = 0`. -/
theorem deterministicTScaling_gt_rhs_of_mildSolution
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {v₀ : H} (hv₀ : ‖v₀‖ = 1)
    {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hsol : IsLinearBSVIEMildSolution ℱ P β e Q_sqrt (1 / 256 : ℝ≥0) (3 / 4 : ℝ) 0
      (fun _ _ _ ↦ v₀) 0 x y) :
    linearBSVIERHS P Q_sqrt (1 / 256 : ℝ≥0) (3 / 4 : ℝ) 0 (fun _ _ _ ↦ v₀) 0 0 <
      spaceMSqNorm P Q_sqrt 0 (1 / 256 : ℝ≥0) x y := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  let T : ℝ≥0 := (1 / 256 : ℝ≥0)
  let α : ℝ := 3 / 4
  have hT_coe : (T : ℝ) = (1 / 256 : ℝ) := by norm_num [T]
  have hrhs : linearBSVIERHS P Q_sqrt T α 0 (fun _ _ _ ↦ v₀) 0 0 < 1 / 2304 := by
    rw [linearBSVIERHS_def]
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero,
      l2ZeroNorm_zero, add_zero, NNReal.coe_zero, hv₀, one_pow, zero_add]
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le T.coe_nonneg,
      sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hexp_le : (2 * (T : ℝ)) ^ (2 * α) ≤ 1 / 512 := by
      have h1 : 2 * (T : ℝ) ≤ (1 / 8 : ℝ) ^ (2 : ℝ) := by rw [hT_coe]; norm_num
      have h2 : (2 * (T : ℝ)) ^ (2 * α) ≤ ((1 / 8 : ℝ) ^ (2 : ℝ)) ^ (2 * α) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num [α])
      have h3 : ((1 / 8 : ℝ) ^ (2 : ℝ)) ^ (2 * α) = 1 / 512 := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num [α]
      linarith
    have hcoeff_val : 16 / (2 * α - 1) * (T : ℝ) = 1 / 8 := by rw [hT_coe]; norm_num [α]
    have hbd : 16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) * (T : ℝ) =
        (16 / (2 * α - 1) * (T : ℝ)) * (2 * (T : ℝ)) ^ (2 * α) := by ring
    rw [hbd, hcoeff_val]
    have hmul : (1 / 8 : ℝ) * (2 * (T : ℝ)) ^ (2 * α) ≤ (1 / 8 : ℝ) * (1 / 512) :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    linarith
  rw [isLinearBSVIEMildSolution_iff] at hsol
  obtain ⟨hM, hmild⟩ := hsol
  obtain ⟨_, I, hI, hae⟩ := hmild 0 zero_le
  have hmem0 : MemLp (x 0) 2 P := (isInSpaceM_memLp_eval_and_le hM ⟨le_rfl, zero_le⟩).1
  have hx_le : ∫ ω, ‖x 0 ω‖ ^ 2 ∂P ≤ xSupSqNorm P 0 T x :=
    (isInSpaceM_memLp_eval_and_le hM ⟨le_rfl, zero_le⟩).2
  have hI_int : Integrable (I T) P :=
    (hI.hasContinuousSupMoment.memLp_eval le_rfl).integrable one_le_two
  let c : H := ∫ s in Set.Icc (0 : ℝ) T, (s - (0 : ℝ)) ^ (α - 1) • v₀
  have hc_eq : c = (1 / 48 : ℝ) • v₀ := by
    dsimp only [c]
    have hα_simp : α - 1 + 1 = α := by ring
    rw [integral_smul_const, setIntegral_Icc_sub_rpow T.coe_nonneg (by norm_num [α] : -1 < α - 1),
      sub_zero, hα_simp]
    have hpow : (T : ℝ) ^ α = 1 / 64 := by
      have h64 : (T : ℝ) = (1 / 2 : ℝ) ^ (8 : ℝ) := by rw [hT_coe]; norm_num
      rw [h64, ← Real.rpow_mul (by positivity)]
      norm_num [α]
    rw [hpow]
    norm_num [α]
  have hint_x0 : ∫ ω, x 0 ω ∂P = c := by
    have hae' : x 0 =ᵐ[P] fun ω ↦ c + I T ω :=
      hae.mono fun ω hω ↦ by simpa [c, T, α] using hω
    rw [integral_congr_ae hae', integral_add (integrable_const c) hI_int,
      integral_const, probReal_univ, one_smul, hI.integral_eq_zero le_rfl, add_zero]
  have hnorm_c : ‖∫ ω, x 0 ω ∂P‖ ^ 2 = 1 / 2304 := by
    rw [hint_x0, hc_eq, norm_smul, hv₀, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hle_lhs : 1 / 2304 ≤ spaceMSqNorm P Q_sqrt 0 T x y := by
    rw [← hnorm_c, spaceMSqNorm_def]
    exact (sq_norm_integral_le_integral_norm_sq hmem0).trans
      (hx_le.trans (le_add_of_nonneg_right (yEnergyNormSq_nonneg P Q_sqrt 0 T y)))
  exact hrhs.trans_le hle_lhs

/-- **Refutation of Lemma 2.1 for any nontrivial target Hilbert space and any trace-class Wiener
basis** (`\label{lem1}`, `\eqref{ineq1}`, `main.tex:192-204`). -/
theorem not_lemma_2_1_of_basis
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    [Nontrivial H] (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) :
    ∃ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H)
      (g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) (t : ℝ≥0),
      0 < T ∧ 1 / 2 < α ∧ α < 1 ∧ t ≤ T ∧
        IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ f g ∧
        (∃ x y, IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y) ∧
        ∀ x y, IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y →
          linearBSVIERHS P Q_sqrt T α ξ f g t < spaceMSqNorm P Q_sqrt t T x y := by
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq_one_of_nontrivial H
  refine ⟨(1 / 256 : ℝ≥0), (3 / 4 : ℝ), 0, (fun _ _ _ ↦ v₀), 0, 0,
    by norm_num, by norm_num, by norm_num, zero_le,
    deterministicTScaling_admissible hW (1 / 256 : ℝ≥0) v₀,
    ⟨_, _, deterministicTScaling_mildSolution hW (1 / 256 : ℝ≥0) (by norm_num) v₀⟩,
    fun x y hsol ↦ deterministicTScaling_gt_rhs_of_mildSolution hW hv₀ hsol⟩

end DeterministicTScaling

section UniversalRefutation

private theorem exists_isTraceClassWienerBasis_real :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (ℱ : Filtration ℝ≥0 mΩ)
      (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ) (eig : Unit → ℝ)
      (Q Q_sqrt : ℝ →L[ℝ] ℝ) (w : ℝ≥0 → Ω → ℝ),
      @IsTraceClassWienerBasis Ω ℝ Unit mΩ _ _ _ ℱ P β e eig Q Q_sqrt w := by
  obtain ⟨Ω, mΩ, _, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian Unit
  let : MeasurableSpace Ω := mΩ
  let e : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
  have he : e () = 1 := by simp [e, OrthonormalBasis.coe_toHilbertBasis]
  let Q : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let w : ℝ≥0 → Ω → ℝ := fun t ω ↦ β () t ω
  have hw : IsFilteredQWiener ℱ Q w P :=
    (hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal ()).isFilteredQWiener_id_real
  refine ⟨Ω, mΩ, P, ℱ, β, e, fun _ ↦ 1, Q, Q, w,
    ⟨hβ, fun _ ↦ zero_le_one, Summable.of_finite, fun x y ↦ by simp [Q],
      fun () ↦ by simp [Q, he], fun x y ↦ by simp [Q],
      fun () ↦ by simp [Q, he], hw,
      fun t u ↦ Eventually.of_forall fun ω ↦ by
        simp only [w, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Real.sqrt_one,
          one_mul]
        rw [show (default : Unit) = () from rfl, he]
        simp only [RCLike.inner_apply, conj_trivial]
        ring⟩⟩

/-- **Top-level universal negation of Lemma 2.1** (`\label{lem1}`, `\eqref{ineq1}`,
`main.tex:192-204`), even restricting to separable Hilbert spaces with nontrivial target `H`. -/
theorem not_lemma_2_1 :
    ¬ (∀ {Ω U H κ : Type} {mΩ : MeasurableSpace Ω}
      [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
      [TopologicalSpace.SeparableSpace U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [Nontrivial H]
      {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
      {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
      {T : ℝ≥0} {α : ℝ} {ξ : Ω → H}
      {f : ℝ≥0 → ℝ≥0 → Ω → H} {g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
      {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)} {t : ℝ≥0},
      IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w →
      0 < T → 1 / 2 < α → α < 1 →
      IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ f g →
      t ≤ T →
      IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y →
      spaceMSqNorm P Q_sqrt t T x y ≤ linearBSVIERHS P Q_sqrt T α ξ f g t) := by
  intro hlem
  obtain ⟨Ω, mΩ, P, ℱ, β, e, eig, Q, Q_sqrt, w, hW⟩ := exists_isTraceClassWienerBasis_real
  let : MeasurableSpace Ω := mΩ
  obtain ⟨T, α, ξ, f, g, t, hT, hα1, hα2, htT, hadm, ⟨x, y, hsol⟩, hgt⟩ :=
    not_lemma_2_1_of_basis (H := ℝ) hW
  exact (hgt x y hsol).not_ge (hlem hW hT hα1 hα2 hadm htT hsol)

end UniversalRefutation

/-! ### Counterexample 2: Fixed-`t` evaluation defect -/

section FixedTDefect

variable {Ω U H κ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Drift `(t, s, ω) ↦ (t : ℝ) • v₀` with `ξ = 0`, `g = 0` is admissible. -/
theorem fixedTDefect_admissible
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (T : ℝ≥0) (v₀ : H) :
    IsLinearBSVIEAdmissible ℱ P Q_sqrt T 0 (fun t _ _ ↦ (t : ℝ) • v₀) 0 := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  refine ⟨stronglyMeasurable_zero, MemLp.zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    simpa only [one_smul] using isStronglyProgressiveOn_det_smul_ite ℱ T (fun s ↦ t ≤ s)
      measurableSet_Ici (continuous_const : Continuous fun _ : ℝ≥0 ↦ (1 : ℝ)) ((t : ℝ) • v₀)
  · intro _ _
    exact Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  · intro _ _
    exact integrable_const _
  · exact integrable_const _
  · intro _ _
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
    exact isStronglyProgressiveOn_const ℱ T 0
  · intro _ _ _ _ _ _
    simp [ContinuousLinearMap.isHilbertSchmidt_zero]
  · exact Eventually.of_forall fun _ _ _ ↦ by simp
  · simp

/-- Explicit mild solution for `f(t, s, ω) = (t : ℝ) • v₀`, `ξ = 0`, `g = 0`. -/
theorem fixedTDefect_mildSolution
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (T : ℝ≥0) {α : ℝ} (hα : 1 / 2 < α)
    (v₀ : H) :
    IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α 0 (fun t _ _ ↦ (t : ℝ) • v₀) 0
      (fun t _ ↦ (((t : ℝ) * (max ((T : ℝ) - (t : ℝ)) 0) ^ α) / α) • v₀) 0 := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  let x : ℝ≥0 → Ω → H :=
    fun t _ ↦ (((t : ℝ) * (max ((T : ℝ) - (t : ℝ)) 0) ^ α) / α) • v₀
  have hx_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ x t ω) := by
    have hc : Continuous (fun t : ℝ≥0 ↦
        ((t : ℝ) * (max ((T : ℝ) - (t : ℝ)) 0) ^ α) / α) :=
      ((NNReal.continuous_coe.mul
        (((continuous_const.sub NNReal.continuous_coe).max continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith)))).div_const α
    exact hc.smul continuous_const
  have hM : IsInSpaceM ℱ P Q_sqrt 0 T x 0 := by
    rw [isInSpaceM_iff]
    refine ⟨fun _ _ _ ↦ stronglyMeasurable_const, fun ω ↦ (hx_cont ω).continuousOn, ?_,
      ?_, ?_, ?_⟩
    · have hconst : (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) =
          fun _ ↦ sSup ((fun s : ℝ≥0 ↦
            ‖(((s : ℝ) * (max ((T : ℝ) - (s : ℝ)) 0) ^ α) / α) • v₀‖) '' Set.Icc 0 T) := rfl
      have hmeas : Measurable (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) := by
        rw [hconst]
        exact measurable_const
      refine (memLp_const (((T : ℝ) * (T : ℝ) ^ α) / α * ‖v₀‖)).mono'
        hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T) :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hne : ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc (0 : ℝ≥0) T).Nonempty :=
        ⟨‖x 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      simp only [x, norm_smul, Real.norm_eq_abs]
      have hmax_le : max ((T : ℝ) - (s : ℝ)) 0 ≤ (T : ℝ) := by
        simp only [max_le_iff, tsub_le_iff_right]
        exact ⟨le_add_of_nonneg_right s.coe_nonneg, T.coe_nonneg⟩
      have hrpow_le : (max ((T : ℝ) - (s : ℝ)) 0) ^ α ≤ (T : ℝ) ^ α :=
        Real.rpow_le_rpow (le_max_right _ _) hmax_le (by linarith)
      have hprod_le : (s : ℝ) * (max ((T : ℝ) - (s : ℝ)) 0) ^ α ≤ (T : ℝ) * (T : ℝ) ^ α :=
        mul_le_mul (NNReal.coe_le_coe.mpr hs.2) hrpow_le
          (Real.rpow_nonneg (le_max_right _ _) _) T.coe_nonneg
      have hdiv_nn : 0 ≤ ((s : ℝ) * (max ((T : ℝ) - (s : ℝ)) 0) ^ α) / α :=
        div_nonneg (mul_nonneg s.coe_nonneg (Real.rpow_nonneg (le_max_right _ _) _)) (by linarith)
      rw [abs_of_nonneg hdiv_nn]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hprod_le (by linarith))
        (norm_nonneg v₀)
    · intro _ _ _
      simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
      exact isStronglyProgressiveOn_const ℱ T 0
    · intro _ _ _ _ _ _ _
      simp [ContinuousLinearMap.isHilbertSchmidt_zero]
    · simp
  rw [isLinearBSVIEMildSolution_iff]
  refine ⟨hM, fun t ht ↦ ⟨?_, 0, ?_, Eventually.of_forall fun ω ↦ ?_⟩⟩
  · refine Eventually.of_forall fun _ ↦ ?_
    exact (integrableOn_Icc_sub_rpow (a := (t : ℝ)) (b := (T : ℝ)) (by linarith)).smul_const
      ((t : ℝ) • v₀)
  · have heq : (fun s ω ↦ if s ∈ Set.Ioc t T
        then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
          (((0 : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) t s ω +
            (0 : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) t s ω) ∘L Q_sqrt) else 0) =
        (0 : ℝ≥0 → Ω → (U →L[ℝ] H)) := by
      ext s ω u; simp
    rw [heq]
    exact isCylindricalHSWienerIntegral_zero hW.normal_cyl.isCylindricalPreBrownian e T
  · simp only [Pi.zero_apply, zero_add, add_zero]
    have hα_simp : α - 1 + 1 = α := by ring
    rw [integral_smul_const, setIntegral_Icc_sub_rpow (NNReal.coe_le_coe.mpr ht) (by linarith),
      max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)), hα_simp, smul_smul]
    congr 1
    ring

/-- **Fixed-`t` evaluation defect** (`\label{lem1}`, `\eqref{ineq1}`): for **every** `T > 0` and
**every** `1/2 < α < 1`, taking `f(t, s, ω) = (t : ℝ) • v₀` gives `linearBSVIERHS ... 0 = 0`,
while **every** mild solution `(x, y)` satisfies `0 < spaceMSqNorm P Q_sqrt 0 T x y`. -/
theorem not_lemma_2_1_fixedT_of_basis
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    [Nontrivial H] (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {T : ℝ≥0} (hT : 0 < T) {α : ℝ} (hα : 1 / 2 < α) :
    ∃ (f : ℝ≥0 → ℝ≥0 → Ω → H),
      IsLinearBSVIEAdmissible ℱ P Q_sqrt T 0 f 0 ∧
      linearBSVIERHS P Q_sqrt T α 0 f 0 0 = 0 ∧
      (∃ x y, IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α 0 f 0 x y) ∧
      ∀ x y, IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α 0 f 0 x y →
        linearBSVIERHS P Q_sqrt T α 0 f 0 0 < spaceMSqNorm P Q_sqrt 0 T x y := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq_one_of_nontrivial H
  let f : ℝ≥0 → ℝ≥0 → Ω → H := fun t _ _ ↦ (t : ℝ) • v₀
  have hrhs0 : linearBSVIERHS P Q_sqrt T α 0 f 0 0 = 0 := by
    rw [linearBSVIERHS_def]
    simp [f, l2ZeroNorm_zero]
  refine ⟨f, fixedTDefect_admissible hW T v₀, hrhs0,
    ⟨_, _, fixedTDefect_mildSolution hW T hα v₀⟩, fun x y hsol ↦ ?_⟩
  rw [hrhs0]
  rw [isLinearBSVIEMildSolution_iff] at hsol
  obtain ⟨hM, hmild⟩ := hsol
  let s : ℝ≥0 := T / 2
  have hs_le : s ≤ T := div_le_self (zero_le : (0 : ℝ≥0) ≤ T) (by norm_num : (1 : ℝ≥0) ≤ 2)
  have hs_pos : (0 : ℝ) < s := by
    have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    simp only [s, NNReal.coe_div, NNReal.coe_ofNat]
    positivity
  obtain ⟨_, I, hI, hae⟩ := hmild s hs_le
  have hmems : MemLp (x s) 2 P := (isInSpaceM_memLp_eval_and_le hM ⟨zero_le, hs_le⟩).1
  have hx_le : ∫ ω, ‖x s ω‖ ^ 2 ∂P ≤ xSupSqNorm P 0 T x :=
    (isInSpaceM_memLp_eval_and_le hM ⟨zero_le, hs_le⟩).2
  have hI_int : Integrable (I T) P :=
    (hI.hasContinuousSupMoment.memLp_eval le_rfl).integrable one_le_two
  let c : H := ∫ r in Set.Icc (s : ℝ) T, (r - (s : ℝ)) ^ (α - 1) • ((s : ℝ) • v₀)
  have hc_val : c = (((T : ℝ) - s) ^ α / α * (s : ℝ)) • v₀ := by
    dsimp only [c]
    have hα_simp : α - 1 + 1 = α := by ring
    rw [integral_smul_const, setIntegral_Icc_sub_rpow (NNReal.coe_le_coe.mpr hs_le) (by linarith),
      hα_simp, smul_smul]
  have hint_xs : ∫ ω, x s ω ∂P = c := by
    have hae' : x s =ᵐ[P] fun ω ↦ c + I T ω :=
      hae.mono fun ω hω ↦ by simpa [f, c] using hω
    rw [integral_congr_ae hae', integral_add (integrable_const c) hI_int,
      integral_const, probReal_univ, one_smul, hI.integral_eq_zero le_rfl, add_zero]
  have hT_sub_s_pos : (0 : ℝ) < (T : ℝ) - s := by
    have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    simp only [s, NNReal.coe_div, NNReal.coe_ofNat]
    linarith
  have hcoeff_pos : 0 < ((T : ℝ) - s) ^ α / α * (s : ℝ) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos hT_sub_s_pos α) (by linarith)) hs_pos
  have hnorm_pos : 0 < ‖∫ ω, x s ω ∂P‖ ^ 2 := by
    rw [hint_xs, hc_val, norm_smul, hv₀, mul_one, Real.norm_of_nonneg hcoeff_pos.le]
    exact sq_pos_of_pos hcoeff_pos
  rw [spaceMSqNorm_def]
  exact hnorm_pos.trans_le ((sq_norm_integral_le_integral_norm_sq hmems).trans
    (hx_le.trans (le_add_of_nonneg_right (yEnergyNormSq_nonneg P Q_sqrt 0 T y))))

end FixedTDefect

/-! ### Counterexample 3: Stochastic `y`-term scaling failure (`f = 0, g = 0`) -/

section StochasticYScaling

private lemma smulRight_e_hilbertSchmidtNorm_sq
    {U H κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) (k₀ : κ) (v₀ : H) :
    ((innerSL ℝ (e k₀)).smulRight v₀).hilbertSchmidtNorm ^ 2 = ‖v₀‖ ^ 2 := by
  classical
  have hhs : ((innerSL ℝ (e k₀)).smulRight v₀).IsHilbertSchmidt := by
    have hsum : (innerSL ℝ (e k₀)).smulRight v₀ =
        ∑ k ∈ ({k₀} : Finset κ), (innerSL ℝ (e k)).smulRight v₀ := by simp
    rw [hsum]
    exact finiteRank_isHilbertSchmidt e {k₀} fun _ ↦ v₀
  rw [← hhs.tsum_norm_sq_apply e, tsum_eq_single k₀]
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, e.orthonormal.1 k₀, one_pow, one_smul]
  · intro k hk
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, e.orthonormal.2 hk.symm,
      zero_smul, norm_zero, zero_pow two_ne_zero]

private lemma hasContinuousSupMoment_brownian_coord
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) (k₀ : κ) :
    HasContinuousSupMoment ℱ P T 2 (β k₀) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hB := hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal k₀
  have hmem : MemLp (β k₀ T) 2 P := hB.memLp_eval T ENNReal.ofNat_ne_top
  have hcont : ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ β k₀ s ω) (Set.Iic T) := fun ω ↦
    (hβ.continuous_path k₀ ω).continuousOn
  exact ⟨fun s _ ↦ hβ.isCylindricalPreBrownian.stronglyAdapted k₀ s, hcont,
    (memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale T hB.martingale hcont hmem).1⟩

variable {Ω U H κ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Terminal datum `ξ(ω) = β k₀ T ω • v₀` with `f = 0, g = 0` is admissible. -/
theorem stochasticYScaling_admissible
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (T : ℝ≥0) (k₀ : κ) (v₀ : H) :
    IsLinearBSVIEAdmissible ℱ P Q_sqrt T (fun ω ↦ β k₀ T ω • v₀) 0 0 := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  have hβ_sm : StronglyMeasurable[ℱ T] (β k₀ T) :=
    hW.normal_cyl.isCylindricalPreBrownian.stronglyAdapted k₀ T
  have hβ_mem : MemLp (β k₀ T) 2 P :=
    (hW.normal_cyl.isCylindricalPreBrownian.isPreBrownianReal k₀).memLp_eval
      T ENNReal.ofNat_ne_top
  refine ⟨hβ_sm.smul_const v₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hβ_mem.norm.const_mul ‖v₀‖).mono'
      ((hβ_sm.smul_const v₀).mono (ℱ.le T)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [norm_smul, Real.norm_eq_abs]
        rw [mul_comm])
  · intro _ _
    simp only [Pi.zero_apply, ite_self]
    exact isStronglyProgressiveOn_const ℱ T 0
  · intro _ _
    exact Eventually.of_forall fun _ ↦ by simp
  · intro _ _
    simp
  · simp
  · intro _ _
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, ite_self]
    exact isStronglyProgressiveOn_const ℱ T 0
  · intro _ _ _ _ _ _
    simp [ContinuousLinearMap.isHilbertSchmidt_zero]
  · exact Eventually.of_forall fun _ _ _ ↦ by simp
  · simp

omit [CompleteSpace U] in
private lemma q_sqrt_comp_smulRight_e
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (k₀ : κ) (v₀ : H) :
    ((innerSL ℝ (e k₀)).smulRight v₀) ∘L Q_sqrt =
      Real.sqrt (eig k₀) • ((innerSL ℝ (e k₀)).smulRight v₀) := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hsym : ⟪e k₀, Q_sqrt u⟫_ℝ = ⟪Q_sqrt (e k₀), u⟫_ℝ := by
    change ⟪e k₀, (Q_sqrt : U →ₗ[ℝ] U) u⟫_ℝ = ⟪(Q_sqrt : U →ₗ[ℝ] U) (e k₀), u⟫_ℝ
    exact (hW.Q_sqrt_symmetric (e k₀) u).symm
  rw [hsym, hW.Q_sqrt_apply_basis, real_inner_smul_left, smul_smul]

omit [CompleteSpace U] in
private lemma y_comp_Q_sqrt_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {k₀ : κ} (hk₀ : 0 < eig k₀) (v₀ : H) (α : ℝ) (t s : ℝ≥0) :
    ((-(((s : ℝ) - (t : ℝ)) ^ (1 - α) / Real.sqrt (eig k₀)) •
        ((innerSL ℝ (e k₀)).smulRight v₀)) ∘L Q_sqrt) =
      -((s : ℝ) - (t : ℝ)) ^ (1 - α) • ((innerSL ℝ (e k₀)).smulRight v₀) := by
  have hsq_ne : Real.sqrt (eig k₀) ≠ 0 := (Real.sqrt_pos.mpr hk₀).ne'
  rw [ContinuousLinearMap.smul_comp, q_sqrt_comp_smulRight_e hW k₀ v₀, smul_smul]
  congr 1
  field_simp [hsq_ne]

private lemma l2ZeroNorm_y_sq [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {k₀ : κ} (hk₀ : 0 < eig k₀) (v₀ : H) (α : ℝ) (t s : ℝ≥0) :
    l2ZeroNorm Q_sqrt (-(((s : ℝ) - (t : ℝ)) ^ (1 - α) / Real.sqrt (eig k₀)) •
      ((innerSL ℝ (e k₀)).smulRight v₀)) ^ 2 =
      (((s : ℝ) - (t : ℝ)) ^ (1 - α)) ^ 2 * ‖v₀‖ ^ 2 := by
  rw [l2ZeroNorm_def, y_comp_Q_sqrt_eq hW hk₀ v₀ α t s, neg_smul,
    ← neg_one_smul ℝ (((s : ℝ) - (t : ℝ)) ^ (1 - α) • ((innerSL ℝ (e k₀)).smulRight v₀)),
    ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul]
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul, mul_pow, sq_abs]
  rw [smulRight_e_hilbertSchmidtNorm_sq e k₀ v₀]

private lemma isCylindricalHSWienerIntegral_shifted_brownian
    [TopologicalSpace.SeparableSpace U] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    (T t : ℝ≥0) (ht : t ≤ T) (k₀ : κ) (v₀ : H) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s _ ↦ if s ∈ Set.Ioc t T then -((innerSL ℝ (e k₀)).smulRight v₀) else 0)
      (fun r ω ↦ -(β k₀ (min (max r t) T) ω - β k₀ t ω) • v₀) := by
  classical
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  let Φ₀ : U →L[ℝ] H := -((innerSL ℝ (e k₀)).smulRight v₀)
  let Φ : ℝ≥0 → Ω → (U →L[ℝ] H) := fun s _ ↦ if s ∈ Set.Ioc t T then Φ₀ else 0
  let J : ℝ≥0 → Ω → H := fun r ω ↦ -(β k₀ (min (max r t) T) ω - β k₀ t ω) • v₀
  have hΦ_prog : IsStronglyProgressiveOn ℱ T Φ := by
    simpa [Φ, Φ₀] using isStronglyProgressiveOn_det_smul_ite ℱ T (· ∈ Set.Ioc t T)
      measurableSet_Ioc (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (1 : ℝ))) Φ₀
  have hΦ₀_hs : Φ₀.IsHilbertSchmidt := by
    have hΦ₀_eq : Φ₀ = -(∑ k ∈ ({k₀} : Finset κ), (innerSL ℝ (e k)).smulRight v₀) := by
      simp [Φ₀]
    rw [hΦ₀_eq]
    exact (finiteRank_isHilbertSchmidt e {k₀} fun _ ↦ v₀).neg
  have hΦ_hs (s : ℝ≥0) (_ : s ≤ T) (ω : Ω) : (Φ s ω).IsHilbertSchmidt := by
    dsimp only [Φ]
    split_ifs
    · exact hΦ₀_hs
    · exact ContinuousLinearMap.isHilbertSchmidt_zero
  have hΦ_bd (s : ℝ) (ω : Ω) : (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤ ‖v₀‖ ^ 2 := by
    dsimp only [Φ, Φ₀]
    split_ifs
    · rw [← neg_one_smul ℝ ((innerSL ℝ (e k₀)).smulRight v₀),
        ContinuousLinearMap.hilbertSchmidtNorm_smul]
      norm_num
      rw [smulRight_e_hilbertSchmidtNorm_sq e k₀ v₀]
    · simp
  have hΦ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hsm : StronglyMeasurable (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
      have hset : MeasurableSet {s : ℝ | s.toNNReal ∈ Set.Ioc t T} :=
        measurableSet_Ioc.preimage continuous_real_toNNReal.measurable
      have heq : (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
          {s : ℝ | s.toNNReal ∈ Set.Ioc t T}.indicator (fun _ ↦ Φ₀.hilbertSchmidtNorm ^ 2) := by
        ext s
        dsimp only [Φ]
        by_cases hs : s.toNNReal ∈ Set.Ioc t T
        · have hs' : s ∈ {s : ℝ | s.toNNReal ∈ Set.Ioc t T} := hs
          rw [Set.indicator_of_mem hs', ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        · have hs' : s ∉ {s : ℝ | s.toNNReal ∈ Set.Ioc t T} := hs
          rw [Set.indicator_of_notMem hs', ite_eq_right_iff.mpr fun h ↦ absurd h hs,
            ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      rw [heq]
      exact stronglyMeasurable_const.indicator hset
    exact (integrableOn_const (C := ‖v₀‖ ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      hsm.aestronglyMeasurable.restrict (Eventually.of_forall fun s ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg _)]; exact hΦ_bd s ω)
  have hΦ_int : Integrable (fun ω ↦
      ∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    change Integrable (fun _ : Ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (if s.toNNReal ∈ Set.Ioc t T then Φ₀ else 0).hilbertSchmidtNorm ^ 2) P
    exact integrable_const _
  obtain ⟨I, hI, _, _, _⟩ :=
    hW.normal_cyl.exists_isCylindricalHSWienerIntegral e T hΦ_prog hΦ_hs hΦ_ae hΦ_int
  have hβ_sup := hasContinuousSupMoment_brownian_coord hW.normal_cyl T k₀
  have hJ_adapt : ∀ r ≤ T, StronglyMeasurable[ℱ r] (J r) := by
    intro r _
    by_cases hrt : r ≤ t
    · have h0 : J r = 0 := by ext ω; simp [J, max_eq_right hrt, min_eq_left ht]
      rw [h0]; exact stronglyMeasurable_zero
    · have htr : t ≤ r := le_of_not_ge hrt
      have h1 : min (max r t) T ≤ r := by rw [max_eq_left htr]; exact min_le_left r T
      have hsm : StronglyMeasurable[ℱ r] (fun ω ↦ β k₀ (min (max r t) T) ω - β k₀ t ω) :=
        ((hW.normal_cyl.isCylindricalPreBrownian.stronglyAdapted k₀).stronglyMeasurable_le
          h1).sub
          ((hW.normal_cyl.isCylindricalPreBrownian.stronglyAdapted k₀).stronglyMeasurable_le htr)
      exact hsm.neg.smul_const v₀
  have hJ_cont (ω : Ω) : ContinuousOn (fun r : ℝ≥0 ↦ J r ω) (Set.Iic T) := by
    have hc : Continuous (fun r : ℝ≥0 ↦ β k₀ (min (max r t) T) ω - β k₀ t ω) :=
      ((hW.normal_cyl.continuous_path k₀ ω).comp
        ((continuous_id.max continuous_const).min continuous_const)).sub continuous_const
    exact (hc.neg.smul continuous_const).continuousOn
  have hJ_sup : HasContinuousSupMoment ℱ P T 2 J := by
    refine ⟨hJ_adapt, hJ_cont, ?_⟩
    have hmeas := measurable_sSup_norm_image_Iic (T := T)
      (fun r hr ↦ (hJ_adapt r hr).mono (ℱ.le r)) hJ_cont
    refine (hβ_sup.memLp_sSup_norm.const_mul (2 * ‖v₀‖)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun r : ℝ≥0 ↦ ‖J r ω‖) '' Set.Iic T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hcomp : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    have hbdd_β : BddAbove ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T) :=
      (hcomp.image_of_continuousOn (hβ_sup.continuousOn_path ω).norm).bddAbove
    have h0mem : (0 : ℝ≥0) ∈ Set.Iic T := by simp
    refine csSup_le ⟨_, 0, h0mem, rfl⟩ ?_
    rintro _ ⟨r, _, rfl⟩
    simp only [J, norm_smul, norm_neg, Real.norm_eq_abs]
    have h1 : |β k₀ (min (max r t) T) ω - β k₀ t ω| ≤
        2 * sSup ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T) := by
      have hm1 : |β k₀ (min (max r t) T) ω| ≤
          sSup ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T) :=
        le_csSup hbdd_β ⟨min (max r t) T, min_le_right _ T, rfl⟩
      have hm2 : |β k₀ t ω| ≤ sSup ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T) :=
        le_csSup hbdd_β ⟨t, ht, rfl⟩
      linarith [abs_sub (β k₀ (min (max r t) T) ω) (β k₀ t ω)]
    calc |β k₀ (min (max r t) T) ω - β k₀ t ω| * ‖v₀‖
        ≤ (2 * sSup ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T)) * ‖v₀‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg v₀)
      _ = 2 * ‖v₀‖ * sSup ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T) := by ring
  have hJ0 (ω : Ω) : J 0 ω = 0 := by simp [J, min_eq_left ht]
  refine hI.of_ae_eq hJ_sup hJ0 fun r hr ↦ ?_
  let τ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then t else T
  let Ψ : ℕ → Ω → (U →L[ℝ] H) := fun _ _ ↦ Φ₀
  have hτ : MonotoneOn τ (Set.Iic 1) := by
    intro i hi j hj hij
    have hi1 : i ≤ 1 := hi
    have hj1 : j ≤ 1 := hj
    interval_cases i <;> interval_cases j <;> simp [τ, ht] at *
  have hΨm : ∀ i < 1, ∀ k ∈ ({k₀} : Finset κ),
      StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)) :=
    fun _ _ _ _ ↦ stronglyMeasurable_const
  have hΨ₂ : ∀ i < 1, ∀ k ∈ ({k₀} : Finset κ), MemLp (fun ω ↦ Ψ i ω (e k)) 2 P :=
    fun _ _ _ _ ↦ memLp_const _
  have hstep_eq (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) r) (ω : Ω) :
      hsStepApprox e ({k₀} : Finset κ) τ Ψ 1 s ω = Φ s.toNNReal ω := by
    rw [hsStepApprox_def, Finset.range_one, Finset.sum_singleton]
    have hIoc_iff : s ∈ Set.Ioc (τ 0 : ℝ) (τ 1 : ℝ) ↔ s.toNNReal ∈ Set.Ioc t T := by
      simp only [τ, ↓reduceIte, one_ne_zero, Set.mem_Ioc, Real.lt_toNNReal_iff_coe_lt]
      constructor
      · intro h
        exact ⟨h.1, Real.toNNReal_le_iff_le_coe.mpr h.2⟩
      · intro h
        exact ⟨h.1, Real.toNNReal_le_iff_le_coe.mp h.2⟩
    have hproj : (innerSL ℝ (e k₀)).smulRight (Φ₀ (e k₀)) = Φ₀ := by
      ext u
      simp [Φ₀, e.orthonormal.1 k₀]
    by_cases hmem : s ∈ Set.Ioc (τ 0 : ℝ) (τ 1 : ℝ)
    · rw [Set.indicator_of_mem hmem, Finset.sum_singleton, hproj]
      dsimp only [Φ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hIoc_iff.mp hmem) h]
    · rw [Set.indicator_of_notMem hmem]
      dsimp only [Φ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hIoc_iff.mpr h) hmem]
  have hlim_zero : Tendsto (fun _ : ℕ ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) r,
      (Φ s.toNNReal ω - hsStepApprox e ({k₀} : Finset κ) τ Ψ 1 s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) := by
    have h0 : (fun _ : ℕ ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) r,
        (Φ s.toNNReal ω - hsStepApprox e ({k₀} : Finset κ) τ Ψ 1 s ω).hilbertSchmidtNorm ^ 2)
          ∂P) = 0 := by
      ext m
      simp only [Pi.zero_apply]
      have hω0 (ω : Ω) : ∫ s in Set.Icc (0 : ℝ) r,
          (Φ s.toNNReal ω - hsStepApprox e ({k₀} : Finset κ) τ Ψ 1 s ω).hilbertSchmidtNorm ^ 2 =
            0 := by
        have hzero : Set.EqOn (fun s : ℝ ↦
            (Φ s.toNNReal ω - hsStepApprox e ({k₀} : Finset κ) τ Ψ 1 s ω).hilbertSchmidtNorm ^ 2)
            0 (Set.Icc (0 : ℝ) r) := by
          intro s hs
          simp only [Pi.zero_apply]
          rw [hstep_eq s hs ω, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
            zero_pow two_ne_zero]
        rw [setIntegral_congr_fun measurableSet_Icc hzero]
        exact integral_zero _ _
      simp_rw [hω0]
      exact integral_zero _ _
    rw [h0]
    exact tendsto_const_nhds
  have helem_lim := hI.tendsto_elemIntegral hr (fun _ ↦ hτ) (fun _ ↦ hΨm) (fun _ ↦ hΨ₂) hlim_zero
  have helem_eq (ω : Ω) :
      cylindricalElemIntegral e β (fun i ↦ min (τ i) r) Ψ ({k₀} : Finset κ) 1 ω = J r ω := by
    rw [cylindricalElemIntegral_apply, Finset.range_one, Finset.sum_singleton,
      Finset.sum_singleton]
    have hproj_e : Ψ 0 ω (e k₀) = -v₀ := by simp [Ψ, Φ₀, e.orthonormal.1 k₀]
    rw [hproj_e]
    change (β k₀ (min (τ 1) r) ω - β k₀ (min (τ 0) r) ω) • -v₀ = J r ω
    simp only [τ, ↓reduceIte, one_ne_zero, J]
    rcases le_total r t with hrt | htr
    · rw [min_eq_right (hrt.trans ht), min_eq_right hrt, max_eq_right hrt, min_eq_left ht,
        sub_self, sub_self, zero_smul, neg_zero, zero_smul]
    · rw [min_eq_right hr, min_eq_left htr, max_eq_left htr, min_eq_left hr, smul_neg, neg_smul]
  simp_rw [helem_eq] at helem_lim
  have hint_sq : ∫ ω, ‖J r ω - I r ω‖ ^ 2 ∂P = 0 :=
    tendsto_nhds_unique tendsto_const_nhds helem_lim
  have hmem_diff : MemLp (fun ω ↦ J r ω - I r ω) 2 P :=
    (hJ_sup.memLp_eval hr).sub (hI.hasContinuousSupMoment.memLp_eval hr)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hmem_diff.norm.integrable_sq).mp hint_sq] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- Explicit mild solution `x(t) = β k₀ t • v₀`,
`y(t, s) = -((s - t)^(1 - α) / √(eig k₀)) • (⟪e k₀, ·⟫ • v₀)` for `ξ = β k₀ T • v₀`, `f = 0`,
`g = 0` when `0 < eig k₀` and `α < 1`. -/
theorem stochasticYScaling_mildSolution
    [TopologicalSpace.SeparableSpace U] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {T : ℝ≥0} {α : ℝ} (hα2 : α < 1)
    {k₀ : κ} (hk₀ : 0 < eig k₀) (v₀ : H) :
    IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α (fun ω ↦ β k₀ T ω • v₀) 0 0
      (fun t ω ↦ β k₀ t ω • v₀)
      (fun t s _ ↦ -(((s : ℝ) - (t : ℝ)) ^ (1 - α) / Real.sqrt (eig k₀)) •
        ((innerSL ℝ (e k₀)).smulRight v₀)) := by
  classical
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  let x : ℝ≥0 → Ω → H := fun t ω ↦ β k₀ t ω • v₀
  let Φ₀ : U →L[ℝ] H := (innerSL ℝ (e k₀)).smulRight v₀
  let y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H) := fun t s _ ↦
    -(((s : ℝ) - (t : ℝ)) ^ (1 - α) / Real.sqrt (eig k₀)) • Φ₀
  have hβ_sup := hasContinuousSupMoment_brownian_coord hW.normal_cyl T k₀
  have hHS₀ : Φ₀.IsHilbertSchmidt := by
    have hΦ₀_eq : Φ₀ = ∑ k ∈ ({k₀} : Finset κ), (innerSL ℝ (e k)).smulRight v₀ := by
      simp [Φ₀]
    rw [hΦ₀_eq]
    exact finiteRank_isHilbertSchmidt e {k₀} fun _ ↦ v₀
  have hM : IsInSpaceM ℱ P Q_sqrt 0 T x y := by
    rw [isInSpaceM_iff]
    refine ⟨fun s _ _ ↦ (hW.normal_cyl.isCylindricalPreBrownian.stronglyAdapted k₀ s).smul_const
        v₀,
      fun ω ↦ ((hW.normal_cyl.continuous_path k₀ ω).smul continuous_const).continuousOn,
      ?_, ?_, ?_, ?_⟩
    · have hmeas : Measurable (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)) := by
        have hIcc : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by ext s; simp
        rw [hIcc]
        exact measurable_sSup_norm_image_Iic
          (fun s _ ↦ ((hW.normal_cyl.isCylindricalPreBrownian.stronglyAdapted k₀ s).smul_const
            v₀).mono (ℱ.le s))
          (fun ω ↦ ((hW.normal_cyl.continuous_path k₀ ω).smul continuous_const).continuousOn)
      refine (hβ_sup.memLp_sSup_norm.const_mul ‖v₀‖).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T) :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hcomp : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
      have hbdd_β : BddAbove ((fun s : ℝ≥0 ↦ ‖β k₀ s ω‖) '' Set.Iic T) :=
        (hcomp.image_of_continuousOn (hβ_sup.continuousOn_path ω).norm).bddAbove
      have hne : ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc (0 : ℝ≥0) T).Nonempty :=
        ⟨‖x 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      simp only [x, norm_smul, Real.norm_eq_abs]
      have hle_s : ‖β k₀ s ω‖ ≤ sSup ((fun r : ℝ≥0 ↦ ‖β k₀ r ω‖) '' Set.Iic T) :=
        le_csSup hbdd_β ⟨s, hs.2, rfl⟩
      calc |β k₀ s ω| * ‖v₀‖
          ≤ sSup ((fun r : ℝ≥0 ↦ ‖β k₀ r ω‖) '' Set.Iic T) * ‖v₀‖ :=
            mul_le_mul_of_nonneg_right hle_s (norm_nonneg v₀)
        _ = ‖v₀‖ * sSup ((fun r : ℝ≥0 ↦ ‖β k₀ r ω‖) '' Set.Iic T) := by ring
    · intro s _ _
      have heq : (fun u ω ↦ if s ≤ u then (y s u ω) ∘L Q_sqrt else 0) =
          fun u _ ↦ if u ∈ Set.Ici s then (-((u : ℝ) - (s : ℝ)) ^ (1 - α)) • Φ₀ else 0 := by
        ext u ω z
        by_cases hsu : s ≤ u
        · have hu : u ∈ Set.Ici s := hsu
          simp only [hsu, hu, ↓reduceIte, y, Φ₀]
          rw [y_comp_Q_sqrt_eq hW hk₀ v₀ α s u]
        · have hu : u ∉ Set.Ici s := hsu
          simp [hsu, hu]
      rw [heq]
      have hc : Continuous (fun u : ℝ≥0 ↦ -((u : ℝ) - (s : ℝ)) ^ (1 - α)) :=
        ((NNReal.continuous_coe.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith)).neg
      exact isStronglyProgressiveOn_det_smul_ite ℱ T (· ∈ Set.Ici s) measurableSet_Ici hc Φ₀
    · intro s _ _ u _ _ _
      rw [y_comp_Q_sqrt_eq hW hk₀ v₀ α s u, neg_smul]
      exact (hHS₀.smul _).neg
    · have heq : (fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ≤ p.1.2 then l2ZeroNorm Q_sqrt (y p.1.1.toNNReal p.1.2.toNNReal p.2) ^ 2
          else 0) =
          fun p : (ℝ × ℝ) × Ω ↦
            if p.1.1 ≤ p.1.2
            then (((p.1.2.toNNReal : ℝ) - (p.1.1.toNNReal : ℝ)) ^ (1 - α)) ^ 2 * ‖v₀‖ ^ 2
            else 0 := by
        ext p
        by_cases hle : p.1.1 ≤ p.1.2
        · simp only [hle, ↓reduceIte, y]
          exact l2ZeroNorm_y_sq hW hk₀ v₀ α p.1.1.toNNReal p.1.2.toNNReal
        · simp [hle]
      rw [heq]
      have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ≤ p.1.2} :=
        measurableSet_le (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      have hc_val : Continuous (fun q : ℝ × ℝ ↦
          (((q.2.toNNReal : ℝ) - (q.1.toNNReal : ℝ)) ^ (1 - α)) ^ 2 * ‖v₀‖ ^ 2) := by
        have hsub : Continuous (fun q : ℝ × ℝ ↦ (q.2.toNNReal : ℝ) - (q.1.toNNReal : ℝ)) :=
          (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_snd)).sub
            (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_fst))
        exact ((hsub.rpow_const fun _ ↦ Or.inr (by linarith)).pow 2).mul continuous_const
      have hsm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ≤ p.1.2
          then (((p.1.2.toNNReal : ℝ) - (p.1.1.toNNReal : ℝ)) ^ (1 - α)) ^ 2 * ‖v₀‖ ^ 2
          else 0)
          (((volume.restrict (Set.Icc (0 : ℝ) T)).prod
            (volume.restrict (Set.Icc (0 : ℝ) T))).prod P) :=
        ((hc_val.measurable.comp measurable_fst).ite hset measurable_const).aestronglyMeasurable
      have hae_mem : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(((volume.restrict (Set.Icc (0 : ℝ) T)).prod
          (volume.restrict (Set.Icc (0 : ℝ) T))).prod P),
          p.1.1 ∈ Set.Icc (0 : ℝ) T ∧ p.1.2 ∈ Set.Icc (0 : ℝ) T :=
        (Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))).and
          (Measure.quasiMeasurePreserving_fst.ae
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)))
      refine (integrable_const (((T : ℝ) ^ (1 - α)) ^ 2 * ‖v₀‖ ^ 2)).mono' hsm
        (hae_mem.mono fun p ⟨hp1, hp2⟩ ↦ ?_)
      by_cases hle : p.1.1 ≤ p.1.2
      · simp only [hle, ↓reduceIte, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        rw [Real.coe_toNNReal p.1.2 hp2.1, Real.coe_toNNReal p.1.1 hp1.1]
        have hsub_le : p.1.2 - p.1.1 ≤ (T : ℝ) := by linarith [hp1.1, hp2.2]
        have hrp : (p.1.2 - p.1.1) ^ (1 - α) ≤ (T : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hle) hsub_le (by linarith)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.rpow_nonneg (sub_nonneg.mpr hle) _) hrp 2) (sq_nonneg _)
      · simp only [hle, ↓reduceIte, norm_zero]
        positivity
  rw [isLinearBSVIEMildSolution_iff]
  refine ⟨hM, fun t ht ↦ ⟨Eventually.of_forall fun _ ↦ by simp, ?_⟩⟩
  refine ⟨fun r ω ↦ -(β k₀ (min (max r t) T) ω - β k₀ t ω) • v₀, ?_,
    Eventually.of_forall fun ω ↦ ?_⟩
  · refine (isCylindricalHSWienerIntegral_shifted_brownian hW T t ht k₀ v₀).congr_integrand
      fun s _ _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc t T
    · simp only [hs, ↓reduceIte, Pi.zero_apply, zero_add]
      rw [y_comp_Q_sqrt_eq hW hk₀ v₀ α t s, neg_smul, smul_neg, smul_smul]
      have hpos : (0 : ℝ) < (s : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.1)
      rw [← Real.rpow_add hpos]
      have hexp : (α - 1) + (1 - α) = 0 := by ring
      rw [hexp, Real.rpow_zero, one_smul]
    · simp only [hs, ↓reduceIte]
  · simp only [Pi.zero_apply, smul_zero, integral_zero, add_zero, max_eq_left ht, min_self]
    rw [neg_sub, sub_smul, add_sub_cancel]

/-- Exact energy norm identity: `yEnergyNormSq P Q_sqrt 0 T y = (4 / 15) * T ^ (5 / 2)` for
`α = 3 / 4` and `‖v₀‖ = 1`. -/
theorem stochasticYScaling_yEnergyNormSq [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    (T : ℝ≥0) {k₀ : κ} (hk₀ : 0 < eig k₀) {v₀ : H} (hv₀ : ‖v₀‖ = 1) :
    yEnergyNormSq P Q_sqrt 0 T
      (fun t s _ ↦ -(((s : ℝ) - (t : ℝ)) ^ (1 - (3 / 4 : ℝ)) / Real.sqrt (eig k₀)) •
        ((innerSL ℝ (e k₀)).smulRight v₀)) =
      (4 / 15 : ℝ) * (T : ℝ) ^ ((5 : ℝ) / 2) := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  rw [yEnergyNormSq_def, NNReal.coe_zero]
  have hval : (∫ s in Set.Icc (0 : ℝ) T, ∫ u in Set.Icc s T,
      l2ZeroNorm Q_sqrt (-(((u.toNNReal : ℝ) - (s.toNNReal : ℝ)) ^ (1 - (3 / 4 : ℝ)) /
        Real.sqrt (eig k₀)) • ((innerSL ℝ (e k₀)).smulRight v₀)) ^ 2) =
      (4 / 15 : ℝ) * (T : ℝ) ^ ((5 : ℝ) / 2) := by
    have hs_eq : ∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫ u in Set.Icc s T,
          l2ZeroNorm Q_sqrt (-(((u.toNNReal : ℝ) - (s.toNNReal : ℝ)) ^ (1 - (3 / 4 : ℝ)) /
            Real.sqrt (eig k₀)) • ((innerSL ℝ (e k₀)).smulRight v₀)) ^ 2) =
          (2 / 3 : ℝ) * ((T : ℝ) - s) ^ ((3 : ℝ) / 2) := by
      intro s hs
      have hu_eq : ∀ u ∈ Set.Icc s (T : ℝ),
          l2ZeroNorm Q_sqrt (-(((u.toNNReal : ℝ) - (s.toNNReal : ℝ)) ^ (1 - (3 / 4 : ℝ)) /
            Real.sqrt (eig k₀)) • ((innerSL ℝ (e k₀)).smulRight v₀)) ^ 2 =
            (u - s) ^ ((1 : ℝ) / 2) := by
        intro u hu
        rw [l2ZeroNorm_y_sq hW hk₀ v₀ (3 / 4 : ℝ) s.toNNReal u.toNNReal,
          Real.coe_toNNReal s hs.1, Real.coe_toNNReal u (hs.1.trans hu.1), hv₀, one_pow, mul_one,
          ← Real.rpow_two, ← Real.rpow_mul (sub_nonneg.mpr hu.1)]
        congr 1
        norm_num
      rw [setIntegral_congr_fun measurableSet_Icc hu_eq,
        setIntegral_Icc_sub_rpow hs.2 (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)]
      norm_num
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hs_eq, integral_const_mul,
      setIntegral_Icc_sub_left_rpow T.coe_nonneg (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)]
    norm_num
    ring
  simp_rw [hval]
  rw [integral_const, probReal_univ, one_smul]

omit [MeasurableSpace U] in
private lemma yEnergyNormSq_eq_integral_outer
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Q_sqrt : U →L[ℝ] U} {T : ℝ≥0} {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hM : IsInSpaceM ℱ P Q_sqrt 0 T x y) :
    yEnergyNormSq P Q_sqrt 0 T y =
      ∫ t in Set.Icc (0 : ℝ) T, (∫ ω, (∫ u in Set.Icc t T,
        l2ZeroNorm Q_sqrt (y t.toNNReal u.toNNReal ω) ^ 2) ∂P) := by
  rw [isInSpaceM_iff] at hM
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let F : (ℝ × ℝ) × Ω → ℝ := fun p ↦
    if p.1.1 ≤ p.1.2 then l2ZeroNorm Q_sqrt (y p.1.1.toNNReal p.1.2.toNNReal p.2) ^ 2 else 0
  have hInt : Integrable F ((μ.prod μ).prod P) := by
    simpa [F, μ] using hM.2.2.2.2.2
  have hinner (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (ω : Ω) :
      (∫ u in Set.Icc s T, l2ZeroNorm Q_sqrt (y s.toNNReal u.toNNReal ω) ^ 2) =
        ∫ u, F ((s, u), ω) ∂μ := by
    have heq : (fun u : ℝ ↦ F ((s, u), ω)) =
        (Set.Ici s).indicator (fun u ↦ l2ZeroNorm Q_sqrt (y s.toNNReal u.toNNReal ω) ^ 2) := by
      ext u
      by_cases hsu : s ≤ u
      · have hu : u ∈ Set.Ici s := hsu
        simp [F, hsu, hu]
      · have hu : u ∉ Set.Ici s := hsu
        simp [F, hsu, hu]
    have hinter : Set.Icc (0 : ℝ) T ∩ Set.Ici s = Set.Icc s T := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun ⟨⟨_, huT⟩, hsu⟩ ↦ ⟨hsu, huT⟩, fun ⟨hsu, huT⟩ ↦ ⟨⟨hs.1.trans hsu, huT⟩, hsu⟩⟩
    change _ = ∫ u in Set.Icc (0 : ℝ) T, F ((s, u), ω)
    rw [heq, setIntegral_indicator measurableSet_Ici, hinter]
  have hy_eq_F : yEnergyNormSq P Q_sqrt 0 T y = ∫ p, F p ∂((μ.prod μ).prod P) := by
    rw [yEnergyNormSq_def, NNReal.coe_zero]
    have hω_int : ∀ᵐ ω ∂P, Integrable (fun q : ℝ × ℝ ↦ F (q, ω)) (μ.prod μ) := hInt.prod_left_ae
    have hlhs : (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ∫ u in Set.Icc s T,
        l2ZeroNorm Q_sqrt (y s.toNNReal u.toNNReal ω) ^ 2) =ᵐ[P]
        fun ω ↦ ∫ q : ℝ × ℝ, F (q, ω) ∂(μ.prod μ) := by
      filter_upwards [hω_int] with ω hω
      rw [integral_prod _ hω]
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hinner s hs ω
    rw [integral_congr_ae hlhs, integral_prod_symm F hInt]
  let G : ℝ × (ℝ × Ω) → ℝ := fun p ↦ F ((p.1, p.2.1), p.2.2)
  have hmp := measurePreserving_prodAssoc μ μ P
  have hInt_G : Integrable G (μ.prod (μ.prod P)) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hInt
  have hF_eq_G : ∫ p, F p ∂((μ.prod μ).prod P) = ∫ p, G p ∂(μ.prod (μ.prod P)) :=
    hmp.integral_comp' G
  rw [hy_eq_F, hF_eq_G, integral_prod G hInt_G]
  have ht_int : ∀ᵐ t ∂μ, Integrable (fun q : ℝ × Ω ↦ G (t, q)) (μ.prod P) := hInt_G.prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ht_int] with t ht hGt
  rw [integral_prod_symm _ hGt]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (hinner t ht ω).symm

/-- **Uniqueness of `yEnergyNormSq`** among all mild solutions `(x', y')` for
`(ξ = β k₀ T • v₀, f = 0, g = 0)`. -/
theorem stochasticYScaling_yEnergyNormSq_unique
    [TopologicalSpace.SeparableSpace U] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {T : ℝ≥0} {α : ℝ} (hα2 : α < 1)
    {k₀ : κ} (hk₀ : 0 < eig k₀) (v₀ : H)
    {x' : ℝ≥0 → Ω → H} {y' : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hsol : IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α
      (fun ω ↦ β k₀ T ω • v₀) 0 0 x' y') :
    yEnergyNormSq P Q_sqrt 0 T y' =
      yEnergyNormSq P Q_sqrt 0 T
        (fun t s _ ↦ -(((s : ℝ) - (t : ℝ)) ^ (1 - α) / Real.sqrt (eig k₀)) •
          ((innerSL ℝ (e k₀)).smulRight v₀)) := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  let x : ℝ≥0 → Ω → H := fun t ω ↦ β k₀ t ω • v₀
  let y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H) := fun t s _ ↦
    -(((s : ℝ) - (t : ℝ)) ^ (1 - α) / Real.sqrt (eig k₀)) • ((innerSL ℝ (e k₀)).smulRight v₀)
  have hsol₀ := stochasticYScaling_mildSolution (T := T) hW hα2 hk₀ v₀
  rw [isLinearBSVIEMildSolution_iff] at hsol hsol₀
  obtain ⟨hM', hmild'⟩ := hsol
  obtain ⟨hM, hmild⟩ := hsol₀
  have h_ae_t : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (t : ℝ) T)),
      l2ZeroNorm Q_sqrt (y' t s.toNNReal ω) ^ 2 = l2ZeroNorm Q_sqrt (y t s.toNNReal ω) ^ 2 := by
    intro t ht
    obtain ⟨_, I', hI', hx'⟩ := hmild' t ht
    obtain ⟨_, I, hI, hx⟩ := hmild t ht
    let Φ' : ℝ≥0 → Ω → (U →L[ℝ] H) := fun s ω ↦ if s ∈ Set.Ioc t T
      then ((s : ℝ) - (t : ℝ)) ^ (α - 1) • ((0 + y' t s ω) ∘L Q_sqrt) else 0
    let Φ : ℝ≥0 → Ω → (U →L[ℝ] H) := fun s ω ↦ if s ∈ Set.Ioc t T
      then ((s : ℝ) - (t : ℝ)) ^ (α - 1) • ((0 + y t s ω) ∘L Q_sqrt) else 0
    have hΔI := hI'.wSub hW.normal_cyl hI
    have hΔI_t : (fun ω ↦ I' t ω - I t ω) =ᵐ[P] 0 := by
      have hiso : ∫ ω, ‖I' t ω - I t ω‖ ^ 2 ∂P = ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
        hΔI.integral_norm_sq_eq ht
      have hrhs0 : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P = 0 := by
        have hω0 (ω : Ω) : ∫ s in Set.Icc (0 : ℝ) t,
            (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 := by
          have hzero : Set.EqOn
              (fun s : ℝ ↦ (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
              0 (Set.Icc (0 : ℝ) t) := by
            intro s hs
            have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
            have hs_not : s.toNNReal ∉ Set.Ioc t T := fun h ↦ hs_le.not_gt h.1
            simp only [Pi.zero_apply, Φ', Φ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_not,
              ite_eq_right_iff.mpr fun h ↦ absurd h hs_not, sub_self,
              ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
          rw [setIntegral_congr_fun measurableSet_Icc hzero]
          exact integral_zero _ _
        simp_rw [hω0]
        exact integral_zero _ _
      rw [hrhs0] at hiso
      have hint := ((hΔI.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
      filter_upwards
        [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint).mp hiso] with ω hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hx_diff_ae : ∀ᵐ ω ∂P, x' t ω - x t ω = I' T ω - I T ω := by
      filter_upwards [hx', hx] with ω hω' hω
      simp only [Pi.zero_apply, smul_zero, integral_zero, add_zero] at hω' hω
      change x t ω = β k₀ T ω • v₀ + I T ω at hω
      rw [hω', hω]
      abel
    have hmart := hΔI.mart_min hW.normal_cyl
    have hx_diff_mem : MemLp (fun ω ↦ x' t ω - x t ω) 2 P :=
      (isInSpaceM_memLp_eval_and_le hM' ⟨zero_le, ht⟩).1.sub
        (isInSpaceM_memLp_eval_and_le hM ⟨zero_le, ht⟩).1
    have hx_diff_sm : StronglyMeasurable[ℱ t] (fun ω ↦ x' t ω - x t ω) :=
      ((isInSpaceM_iff.mp hM').1 t zero_le ht).sub ((isInSpaceM_iff.mp hM).1 t zero_le ht)
    have hset_eq (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
        ∫ ω in A, (x' t ω - x t ω) ∂P = ∫ ω in A, (0 : H) ∂P := by
      have hA_mΩ : MeasurableSet A := ℱ.le t A hA
      have h1 : ∫ ω in A, (x' t ω - x t ω) ∂P =
          ∫ ω in A, (I' (min T T) ω - I (min T T) ω) ∂P := by
        rw [min_self]
        exact setIntegral_congr_ae hA_mΩ (hx_diff_ae.mono fun ω h _ ↦ h)
      have h2 : ∫ ω in A, (I' (min T T) ω - I (min T T) ω) ∂P =
          ∫ ω in A, (I' (min t T) ω - I (min t T) ω) ∂P :=
        (hmart.setIntegral_eq ht hA).symm
      have h3 : ∫ ω in A, (I' (min t T) ω - I (min t T) ω) ∂P = ∫ ω in A, (0 : H) ∂P := by
        rw [min_eq_left ht]
        exact setIntegral_congr_ae hA_mΩ (hΔI_t.mono fun ω h _ ↦ h)
      exact h1.trans (h2.trans h3)
    have hx_eq : (fun ω ↦ x' t ω - x t ω) =ᵐ[P] 0 :=
      ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (ℱ.le t)
        (fun A _ _ ↦ (hx_diff_mem.integrable one_le_two).integrableOn)
        (fun _ _ _ ↦ (integrable_zero Ω H P).integrableOn)
        (fun A hA _ ↦ hset_eq A hA)
        hx_diff_sm.aestronglyMeasurable aestronglyMeasurable_zero
    have hΔI_T : (fun ω ↦ I' T ω - I T ω) =ᵐ[P] 0 := by
      filter_upwards [hx_diff_ae, hx_eq] with ω h1 h2
      rw [← h1, h2]
    have hisoT : ∫ ω, ‖I' T ω - I T ω‖ ^ 2 ∂P = ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
      hΔI.integral_norm_sq_eq le_rfl
    have hlhs0 : ∫ ω, ‖I' T ω - I T ω‖ ^ 2 ∂P = 0 := by
      have h0 : (fun ω ↦ ‖I' T ω - I T ω‖ ^ 2) =ᵐ[P] 0 :=
        hΔI_T.mono fun ω (hω : I' T ω - I T ω = 0) ↦ by simp [hω]
      rw [integral_congr_ae h0]
      exact integral_zero _ _
    have hintT0 : ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P = 0 :=
      (hlhs0.symm.trans hisoT).symm
    have hΔI_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      hΔI.integrable_integral_hilbertSchmidtNorm_sq
    have hω_zero : ∀ᵐ ω ∂P, ∫ s in Set.Icc (0 : ℝ) T,
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        hΔI_int).mp hintT0
    have hΔI_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc (0 : ℝ) T) :=
      hΔI.ae_integrableOn_hilbertSchmidtNorm_sq
    filter_upwards [hω_zero, hΔI_ae] with ω hω0 hω_int
    have hs_zero : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hω_int).mp hω0
    have hs_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc (t : ℝ) T)),
        (Φ' s.toNNReal ω - Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 :=
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left t.coe_nonneg) hs_zero
    have hne_t : ∀ᵐ s ∂(volume.restrict (Set.Icc (t : ℝ) T)), s ≠ (t : ℝ) :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_t, hs_sub] with s hs hsne hsz
    have hs_gt : (t : ℝ) < s := lt_of_le_of_ne hs.1 hsne.symm
    have hs_mem : s.toNNReal ∈ Set.Ioc t T :=
      ⟨Real.lt_toNNReal_iff_coe_lt.mpr hs_gt, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hdiff_eq : Φ' s.toNNReal ω - Φ s.toNNReal ω =
        ((s.toNNReal : ℝ) - (t : ℝ)) ^ (α - 1) •
          ((y' t s.toNNReal ω - y t s.toNNReal ω) ∘L Q_sqrt) := by
      simp only [Φ', Φ, hs_mem, ↓reduceIte, zero_add, ← smul_sub,
        ← ContinuousLinearMap.sub_comp]
    have hnorm0 : (((s.toNNReal : ℝ) - (t : ℝ)) ^ (α - 1) •
        ((y' t s.toNNReal ω - y t s.toNNReal ω) ∘L Q_sqrt)).hilbertSchmidtNorm = 0 := by
      rw [← hdiff_eq]
      exact sq_eq_zero_iff.mp hsz
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul] at hnorm0
    have hpos_r : 0 < ((s.toNNReal : ℝ) - (t : ℝ)) ^ (α - 1) :=
      Real.rpow_pos_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs_mem.1)) _
    have hnorm_pos : ‖((s.toNNReal : ℝ) - (t : ℝ)) ^ (α - 1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr hpos_r.ne'
    have hl2_diff : l2ZeroNorm Q_sqrt (y' t s.toNNReal ω - y t s.toNNReal ω) = 0 := by
      rw [l2ZeroNorm_def]
      exact (mul_eq_zero.mp hnorm0).resolve_left hnorm_pos
    have hhs' : ((y' t s.toNNReal ω) ∘L Q_sqrt).IsHilbertSchmidt :=
      (isInSpaceM_iff.mp hM').2.2.2.2.1 t zero_le ht s.toNNReal hs_mem.1.le hs_mem.2 ω
    have hhs0 : ((y t s.toNNReal ω) ∘L Q_sqrt).IsHilbertSchmidt :=
      (isInSpaceM_iff.mp hM).2.2.2.2.1 t zero_le ht s.toNNReal hs_mem.1.le hs_mem.2 ω
    have hhs_diff : ((y' t s.toNNReal ω - y t s.toNNReal ω) ∘L Q_sqrt).IsHilbertSchmidt := by
      rw [ContinuousLinearMap.sub_comp]
      exact hhs'.sub hhs0
    have hle1 : l2ZeroNorm Q_sqrt (y' t s.toNNReal ω) ≤ l2ZeroNorm Q_sqrt (y t s.toNNReal ω) := by
      have hdecomp : (y' t s.toNNReal ω) ∘L Q_sqrt =
          (y t s.toNNReal ω) ∘L Q_sqrt + ((y' t s.toNNReal ω - y t s.toNNReal ω) ∘L Q_sqrt) := by
        ext u; simp
      have htri := hilbertSchmidtNorm_add_le e hhs0 hhs_diff
      rw [← hdecomp, ← l2ZeroNorm_def, ← l2ZeroNorm_def, ← l2ZeroNorm_def, hl2_diff, add_zero]
        at htri
      exact htri
    have hle2 : l2ZeroNorm Q_sqrt (y t s.toNNReal ω) ≤ l2ZeroNorm Q_sqrt (y' t s.toNNReal ω) := by
      have hdecomp : (y t s.toNNReal ω) ∘L Q_sqrt =
          (y' t s.toNNReal ω) ∘L Q_sqrt +
            ((-1 : ℝ) • ((y' t s.toNNReal ω - y t s.toNNReal ω) ∘L Q_sqrt)) := by
        ext u; simp
      have htri := hilbertSchmidtNorm_add_le e hhs' (hhs_diff.smul (-1))
      rw [← hdecomp, ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs, abs_neg,
        abs_one, one_mul, ← l2ZeroNorm_def, ← l2ZeroNorm_def, ← l2ZeroNorm_def, hl2_diff,
        add_zero] at htri
      exact htri
    rw [le_antisymm hle1 hle2]
  rw [yEnergyNormSq_eq_integral_outer hM', yEnergyNormSq_eq_integral_outer hM]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards with t ht
  have ht_le : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
  refine integral_congr_ae ?_
  filter_upwards [h_ae_t t.toNNReal ht_le] with ω hω
  refine setIntegral_congr_ae measurableSet_Icc ?_
  rw [ae_restrict_iff' measurableSet_Icc, ht_coe] at hω
  exact hω

/-- **Stochastic `y`-term scaling failure with `f = 0, g = 0`**:
under `ξ(ω) = β k₀ T ω • v₀` (`0 < eig k₀`, `‖v₀‖ = 1`), `α = 3/4`, and `T = 10000`, every mild
solution `(x', y')` satisfies `linearBSVIERHS < spaceMSqNorm` at `t = 0`. -/
theorem not_lemma_2_1_zero_f_g
    [TopologicalSpace.SeparableSpace U] [Nontrivial H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {k₀ : κ} (hk₀ : 0 < eig k₀) :
    ∃ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H),
      0 < T ∧ 1 / 2 < α ∧ α < 1 ∧
        IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ 0 0 ∧
        (∃ x y, IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ 0 0 x y) ∧
        ∀ x' y', IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ 0 0 x' y' →
          linearBSVIERHS P Q_sqrt T α ξ 0 0 0 < spaceMSqNorm P Q_sqrt 0 T x' y' := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq_one_of_nontrivial H
  let T : ℝ≥0 := 10000
  let α : ℝ := 3 / 4
  let ξ : Ω → H := fun ω ↦ β k₀ T ω • v₀
  have hT_pos : 0 < T := by norm_num [T]
  have hα1 : 1 / 2 < α := by norm_num [α]
  have hα2 : α < 1 := by norm_num [α]
  have hξ_int : ∫ ω, ‖ξ ω‖ ^ 2 ∂P = (T : ℝ) := by
    have hB := hW.normal_cyl.isCylindricalPreBrownian.isFilteredPreBrownianReal k₀
    have hI := isCylindricalHSWienerIntegral_shifted_brownian hW T 0 zero_le k₀ (1 : ℝ)
    have hiso : (∫ ω, ‖-(β k₀ (min (max T 0) T) ω - β k₀ 0 ω) • (1 : ℝ)‖ ^ 2 ∂P) =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
          ((if s.toNNReal ∈ Set.Ioc (0 : ℝ≥0) T
            then -((innerSL ℝ (e k₀)).smulRight (1 : ℝ)) else 0 :
              U →L[ℝ] ℝ)).hilbertSchmidtNorm ^ 2) ∂P :=
      hI.integral_norm_sq_eq le_rfl
    have hlhs : (∫ ω, ‖-(β k₀ (min (max T 0) T) ω - β k₀ 0 ω) • (1 : ℝ)‖ ^ 2 ∂P) =
        ∫ ω, ‖ξ ω‖ ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
      simp only [ξ, max_eq_left (zero_le : (0 : ℝ≥0) ≤ T), min_self, hω, sub_zero,
        smul_eq_mul, mul_one, norm_neg, Real.norm_eq_abs, norm_smul, hv₀, sq_abs]
    have hrhs_int : ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        ((if s.toNNReal ∈ Set.Ioc (0 : ℝ≥0) T
          then -((innerSL ℝ (e k₀)).smulRight (1 : ℝ)) else 0 :
            U →L[ℝ] ℝ)).hilbertSchmidtNorm ^ 2) ∂P = (T : ℝ) := by
      have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
      have hω_val : (∫ s in Set.Icc (0 : ℝ) T,
          ((if s.toNNReal ∈ Set.Ioc (0 : ℝ≥0) T
            then -((innerSL ℝ (e k₀)).smulRight (1 : ℝ)) else 0 :
              U →L[ℝ] ℝ)).hilbertSchmidtNorm ^ 2) = (T : ℝ) := by
        have hae : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
            ((if s.toNNReal ∈ Set.Ioc (0 : ℝ≥0) T
              then -((innerSL ℝ (e k₀)).smulRight (1 : ℝ)) else 0 :
                U →L[ℝ] ℝ)).hilbertSchmidtNorm ^ 2 = 1 := by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with s hs hs0
          have hs_mem : s.toNNReal ∈ Set.Ioc (0 : ℝ≥0) T :=
            ⟨Real.toNNReal_pos.mpr (lt_of_le_of_ne hs.1 hs0.symm),
              Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h]
          simp only [← neg_one_smul ℝ ((innerSL ℝ (e k₀)).smulRight (1 : ℝ)),
            ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs, abs_neg, abs_one,
            one_mul]
          rw [smulRight_e_hilbertSchmidtNorm_sq e k₀ (1 : ℝ)]
          norm_num
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le T.coe_nonneg, sub_zero, mul_one]
      rw [show (fun _ : Ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
          ((if s.toNNReal ∈ Set.Ioc (0 : ℝ≥0) T
            then -((innerSL ℝ (e k₀)).smulRight (1 : ℝ)) else 0 :
              U →L[ℝ] ℝ)).hilbertSchmidtNorm ^ 2) = fun _ ↦ (T : ℝ) from funext fun _ ↦ hω_val,
        integral_const, probReal_univ, one_smul]
    exact hlhs.symm.trans (hiso.trans hrhs_int)
  refine ⟨T, α, ξ, hT_pos, hα1, hα2, stochasticYScaling_admissible hW T k₀ v₀,
    ⟨_, _, stochasticYScaling_mildSolution hW hα2 hk₀ v₀⟩, fun x' y' hsol ↦ ?_⟩
  have hrhs_val : linearBSVIERHS P Q_sqrt T α ξ 0 0 0 = 1600080000 := by
    rw [linearBSVIERHS_def]
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero,
      mul_zero, l2ZeroNorm_zero, add_zero, hξ_int]
    have hT_coe : (T : ℝ) = 10000 := by norm_num [T]
    rw [hT_coe]
    norm_num
  have hy_uniq : yEnergyNormSq P Q_sqrt 0 T y' = (4 / 15 : ℝ) * (T : ℝ) ^ ((5 : ℝ) / 2) :=
    (stochasticYScaling_yEnergyNormSq_unique hW hα2 hk₀ v₀ hsol).trans
      (stochasticYScaling_yEnergyNormSq hW T hk₀ hv₀)
  have hpow_val : (T : ℝ) ^ ((5 : ℝ) / 2) = 10000000000 := by
    have hT100 : (T : ℝ) = (100 : ℝ) ^ (2 : ℝ) := by norm_num [T]
    rw [hT100, ← Real.rpow_mul (by positivity)]
    norm_num
  have hy_num : yEnergyNormSq P Q_sqrt 0 T y' = 8000000000 / 3 := by
    rw [hy_uniq, hpow_val]
    norm_num
  have hlt : linearBSVIERHS P Q_sqrt T α ξ 0 0 0 < yEnergyNormSq P Q_sqrt 0 T y' := by
    rw [hrhs_val, hy_num]
    norm_num
  rw [spaceMSqNorm_def]
  exact hlt.trans_le (le_add_of_nonneg_left (xSupSqNorm_nonneg P 0 T x'))

end StochasticYScaling

end Papers.arxiv_2109_08950
