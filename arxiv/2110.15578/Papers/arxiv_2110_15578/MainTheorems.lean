module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15578.Contraction
public import Papers.arxiv_2110_15578.Equivalence
public import Papers.arxiv_2110_15578.FixedPointRegularity

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Main Existence, Uniqueness, Small-Time, Non-Vacuity, and Errata Results for `arXiv:2110.15578`

This module completes the formalization of Mehdiyeva, Mehraliyev, and Azizbayov
(`arXiv:2110.15578v1`), verified under standard Lean axioms:

- **Theorem 2** (``, `lines 685–720`): `theorem2_auxiliary_existsUnique` and
  `theorem2_auxiliary_unique_on_ball` — existence and uniqueness of the classical solution to the
  auxiliary inverse boundary value problem `(1)–(3), (6), (7)` in closed balls $K_R \subset E_T^3$
  for $A(T) + 1 \le R \le A(T) + 2$ under `B(T) * (A(T) + 2)^2 < 1`.
- **Remark 1** (`lines 693–695`): `remark1_small_time` — for $T_0 > 0$ satisfying $C_1, C_4, C_5$,
  all sufficiently small $T \in (0, T_1]$ satisfy $C_4$, $C_5$, Theorem 2's contraction condition
  `(33)`, and Theorem 3's equivalence smallness inequality.
- **Theorem 3** (``, `lines 723–736`): `theorem3_classical_existsUnique` and
  `theorem3_classical_unique_on_ball` — existence and uniqueness of the classical solution to the
  original nonlocal inverse boundary value problem `(1)–(5)` under compatibility conditions and the
  equivalence smallness bound.
- **Joint Non-Vacuity**: `theorem3_hypotheses_nonempty` and
  `nondegenerate_classical_solution_exists` witness non-degenerate parameters
  $(\delta_1, \delta_2, \beta, T, \varphi, \psi, h, f)$ satisfying all hypotheses of Theorem 3
  jointly with $\delta_1, \delta_2, \beta \ne 0$, $\varphi, \psi, f$ nonzero, and $h$ non-constant.
- **Source Discrepancy Counterexamples**: explicit counterexamples for the five compiled errata in
  `Mehdiyeva_Mehraliyev_Azizbayov.tex` (printed dual `(9)`, weak condition `C_1`, missing
  `-2p`/`|2p|` and `δ₁ δ₂` factors in `(19), (20), (23), (25), (27), (29), A_1, B_1, A_3, B_3`,
  wrong sign in `(21)–(22)`, and missing lower ball radius `A(T) + 1 ≤ R` in Theorems 2 and 3).
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Main Theorems 2 and 3 -/

/-- Auxiliary inverse boundary value problem `(1)–(3), (6), (7)` existence and uniqueness (`lines
685–720`): under conditions `C₁`–`C₅`, `β ≠ -1`, `B(T) * (A(T) + 2)^2 < 1`, and
`A(T) + 1 ≤ R ≤ A(T) + 2`, there is a unique solution `z = (u, a)` in
`Metric.closedBall (0 : ET3Space T) R`. -/
theorem theorem2_auxiliary_existsUnique {T δ₁ δ₂ β R : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    (hR_lb : constA T δ₁ δ₂ β φ ψ h f + 1 ≤ R)
    (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2) :
    ∃! z ∈ Metric.closedBall (0 : ET3Space T) R,
      IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) := by
  obtain ⟨z, ⟨hz_mem, hz_mod⟩, hz_uniq⟩ :=
    modalOperatorSolution_existsUnique_on_ball hT hc1 hβ hφ hψ hf hh hsmall hR_lb hR_ub
  have hiff := fun w ↦ isAuxiliarySolution_iff_isModalOperatorSolution (z := w)
    hT hc1 hβ hφ hψ hf hh
  exact ⟨z, ⟨hz_mem, (hiff z).mpr hz_mod⟩, fun w ⟨hw_mem, hw_aux⟩ ↦
    hz_uniq w ⟨hw_mem, (hiff w).mp hw_aux⟩⟩

/-- Uniqueness of solutions to the auxiliary inverse boundary value problem `(1)–(3), (6), (7)` in
`Metric.closedBall (0 : ET3Space T) R` for any `R ≤ A(T) + 2` when `B(T) * (A(T) + 2)^2 < 1`. -/
theorem theorem2_auxiliary_unique_on_ball {T δ₁ δ₂ β R : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2)
    {z₁ z₂ : ET3Space T}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hs₁ : IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁))
    (hs₂ : IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂)) : z₁ = z₂ :=
  corollary1_auxiliary_uniqueness hT hc1 hβ hh (condC4_iff.mp hf).1
    (Metric.closedBall 0 R)
    (fun _ hw₁ _ hw₂ ↦ modalOperatorSolution_unique_on_ball hT hc1 hβ hφ hψ hf hh hsmall
      hR_ub hw₁ hw₂)
    z₁ hz₁ z₂ hz₂ hs₁ hs₂

/-- Uniqueness of classical solutions to the original nonlocal inverse boundary value problem
`(1)–(5)` in `Metric.closedBall (0 : ET3Space T) R` for any `R ≤ A(T) + 2` under conditions
`C₁`–`C₅`, `β ≠ -1`, compatibility conditions, and `B(T) * (A(T) + 2)^2 < 1`. -/
theorem theorem3_classical_unique_on_ball {T δ₁ δ₂ β R : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hcompat : CompatibilityConditions T δ₁ δ₂ φ ψ h f)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2)
    {z₁ z₂ : ET3Space T}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hs₁ : IsClassicalSolution T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁))
    (hs₂ : IsClassicalSolution T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂)) : z₁ = z₂ :=
  theorem2_auxiliary_unique_on_ball hT hc1 hβ hφ hψ hf hh hsmall hR_ub hz₁ hz₂
    (auxiliarySolution_of_classicalSolution hT (condC4_iff.mp hf).1 hcompat hs₁)
    (auxiliarySolution_of_classicalSolution hT (condC4_iff.mp hf).1 hcompat hs₂)

/-- Existence and uniqueness of a classical solution `z = (u, a)` to the original nonlocal inverse
boundary value problem `(1)–(5)` in `Metric.closedBall (0 : ET3Space T) R` under conditions
`C₁`–`C₅`, `β ≠ -1`, compatibility conditions, `B(T) * (A(T) + 2)^2 < 1`,
`(1 + 2δ₁ + 3δ₂ + δ₁δ₂) T^2 (A(T) + 2) / (2 (1 + δ₁) (1 + δ₂)) < 1`, and
`A(T) + 1 ≤ R ≤ A(T) + 2`. -/
theorem theorem3_classical_existsUnique {T δ₁ δ₂ β R : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hcompat : CompatibilityConditions T δ₁ δ₂ φ ψ h f)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    (hcompat_small : (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 *
      (constA T δ₁ δ₂ β φ ψ h f + 2) / (2 * (1 + δ₁) * (1 + δ₂)) < 1)
    (hR_lb : constA T δ₁ δ₂ β φ ψ h f + 1 ≤ R)
    (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2) :
    ∃! z ∈ Metric.closedBall (0 : ET3Space T) R,
      IsClassicalSolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) := by
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  obtain ⟨z, ⟨hz_mem, hz_aux⟩, hz_uniq⟩ :=
    theorem2_auxiliary_existsUnique hT hc1 hβ hφ hψ hf hh hsmall hR_lb hR_ub
  have h1 := theorem1_equivalence (β := β) (u := B2Space3.eval (ET3Space.u z) β)
    (a := ET3Space.evalA z) hT hδ₁ hδ₂ hh (condC4_iff.mp hf).1 hcompat
  have ha_le : supNormIcc T (ET3Space.evalA z) ≤ constA T δ₁ δ₂ β φ ψ h f + 2 := by
    rw [ET3Space.supNormIcc_evalA]
    have ha_z : ‖ET3Space.a z‖ ≤ ‖z‖ := by
      rw [ET3Space.norm_eq]; linarith [norm_nonneg (ET3Space.u z)]
    have hz_R : ‖z‖ ≤ R := (ET3Space.mem_closedBall_zero_iff z R).mp hz_mem
    linarith
  have hsmall_z : (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
      supNormIcc T (ET3Space.evalA z) < 1 := by
    have hcoeff : 0 ≤ (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) := by
      positivity
    refine (mul_le_mul_of_nonneg_left ha_le hcoeff).trans_lt ?_
    simpa only [div_mul_eq_mul_div] using hcompat_small
  refine ⟨z, ⟨hz_mem, h1.2 hsmall_z hz_aux⟩, fun w ⟨hw_mem, hw_cls⟩ ↦ ?_⟩
  exact hz_uniq w ⟨hw_mem,
    auxiliarySolution_of_classicalSolution hT (condC4_iff.mp hf).1 hcompat hw_cls⟩

/-! ### 2. Small-Time Monotonicity and Remark 1 -/

private lemma condC4_mono {T T₀ β : ℝ} {f : ℝ → ℝ → ℝ} (hTT₀ : T ≤ T₀)
    (hf : CondC4 T₀ β f) : CondC4 T β f := by
  obtain ⟨hf_c, hf_x1, hfx_c, hfx_ac, hfxx_L2, hf_bc⟩ := condC4_iff.mp hf
  have hsubI : Set.Icc (0 : ℝ) T ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc_right hTT₀
  have hsubR : rectDomain T ⊆ rectDomain T₀ := by
    rw [rectDomain_def, rectDomain_def]; exact Set.prod_subset_prod_right hsubI
  exact condC4_iff.mpr ⟨hf_c.mono hsubR, fun t ht ↦ hf_x1 t (hsubI ht), hfx_c.mono hsubR,
    hfx_ac.filter_mono (ae_mono (Measure.restrict_mono hsubI le_rfl)),
    hfxx_L2.mono_measure (Measure.restrict_mono hsubR le_rfl),
    fun t ht ↦ hf_bc t (hsubI ht)⟩

private lemma condC5_mono {T T₀ : ℝ} {h : ℝ → ℝ} (hTT₀ : T ≤ T₀) (hh : CondC5 T₀ h) :
    CondC5 T h := by
  obtain ⟨hhC2, hhne⟩ := condC5_iff.mp hh
  have hsubI : Set.Icc (0 : ℝ) T ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc_right hTT₀
  exact condC5_iff.mpr ⟨hhC2.mono hsubI, fun t ht ↦ hhne t (hsubI ht)⟩

private lemma supNormIcc_mono {T T₀ : ℝ} {g : ℝ → ℝ} (hTT₀ : T ≤ T₀)
    (hg : ContinuousOn g (Set.Icc 0 T₀)) : supNormIcc T g ≤ supNormIcc T₀ g := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc_right hTT₀
  exact (supNormIcc_le_iff (hg.mono hsub) (supNormIcc_nonneg T₀ g)).mpr fun t ht ↦
    abs_le_supNormIcc hg (hsub ht)

private lemma l2NormRect_mono {T T₀ : ℝ} {F : ℝ × ℝ → ℝ} (hTT₀ : T ≤ T₀)
    (hF : MemLp F 2 (volume.restrict (rectDomain T₀))) :
    l2NormRect T F ≤ l2NormRect T₀ F := by
  have hsubR : rectDomain T ⊆ rectDomain T₀ := by
    rw [rectDomain_def, rectDomain_def]
    exact Set.prod_subset_prod_right (Set.Icc_subset_Icc_right hTT₀)
  rw [l2NormRect_def, l2NormRect_def]
  exact ENNReal.toReal_mono hF.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono hsubR le_rfl))

private lemma iteratedDerivWithin_two_Icc_eq_of_le {T T₀ : ℝ} {h : ℝ → ℝ}
    (hT : 0 < T) (hTT₀ : T ≤ T₀) (hh : ContDiffOn ℝ 2 h (Set.Icc 0 T₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 h (Set.Icc 0 T) t = iteratedDerivWithin 2 h (Set.Icc 0 T₀) t := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc_right hTT₀
  have hsT : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hsT₀ : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T₀) := uniqueDiffOn_Icc (hT.trans_le hTT₀)
  have hh0 : DifferentiableOn ℝ h (Set.Icc 0 T₀) :=
    (hh.of_le (by norm_num)).differentiableOn one_ne_zero
  have hd1 : Set.EqOn (derivWithin h (Set.Icc 0 T)) (derivWithin h (Set.Icc 0 T₀))
      (Set.Icc 0 T) := fun s hs ↦
    ((hh0 s (hsub hs)).hasDerivWithinAt.mono hsub).derivWithin (hsT s hs)
  have hh1 : DifferentiableOn ℝ (derivWithin h (Set.Icc 0 T₀)) (Set.Icc 0 T₀) := by
    simpa only [iteratedDerivWithin_one] using
      hh.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hsT₀
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ht)]
  exact ((hh1 t (hsub ht)).hasDerivWithinAt.mono hsub).derivWithin (hsT t ht)

private lemma constA_mono {T T₀ δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hTT₀ : T ≤ T₀) (hc1 : CondC1 δ₁ δ₂) (hf : CondC4 T₀ β f)
    (hh : CondC5 T₀ h) :
    constA T δ₁ δ₂ β φ ψ h f ≤ constA T₀ δ₁ δ₂ β φ ψ h f := by
  have hT₀ : 0 < T₀ := hT.trans_le hTT₀
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  obtain ⟨hf_c, _, hfx_c, _, hfxx_L2, _⟩ := condC4_iff.mp hf
  obtain ⟨hhC2, hhne⟩ := condC5_iff.mp hh
  have hsT₀ := uniqueDiffOn_Icc hT₀
  have hf_L2 : MemLp (Function.uncurry f) 2 (volume.restrict (rectDomain T₀)) :=
    hf_c.memLp_restrict_of_subset_isCompact (isCompact_rectDomain T₀)
      (measurableSet_rectDomain T₀) Subset.rfl 2
  have hfxw_L2 : MemLp (fun p' : ℝ × ℝ ↦
      iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
      2 * Fourier.samarskiiIonkinP β *
        derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) 2
      (volume.restrict (rectDomain T₀)) := by
    let w : ℝ × ℝ → ℝ := fun p' ↦
      1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1
    have hw_c : Continuous w := by dsimp only [w]; fun_prop
    obtain ⟨C, hC_bd⟩ := (isCompact_rectDomain T₀).exists_bound_of_continuousOn hw_c.continuousOn
    have h1 : MemLp (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
        w p') 2 (volume.restrict (rectDomain T₀)) := by
      refine hfxx_L2.of_le_mul (c := C)
        (hfxx_L2.aestronglyMeasurable.mul hw_c.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_rectDomain T₀)] with p' hp'
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC_bd p' hp') (norm_nonneg _)
    have h2 : MemLp (fun p' : ℝ × ℝ ↦ 2 * Fourier.samarskiiIonkinP β *
        derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) 2
        (volume.restrict (rectDomain T₀)) :=
      (continuousOn_const.mul hfx_c).memLp_restrict_of_subset_isCompact (isCompact_rectDomain T₀)
        (measurableSet_rectDomain T₀) Subset.rfl 2
    exact h1.sub h2
  have hl1 : l2NormRect T (Function.uncurry f) ≤ l2NormRect T₀ (Function.uncurry f) :=
    l2NormRect_mono hTT₀ hf_L2
  have hl2 : l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) ≤
      l2NormRect T₀ (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) :=
    l2NormRect_mono hTT₀ hfxx_L2
  have hl3 : l2NormRect T (fun p' ↦
        iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
        2 * Fourier.samarskiiIonkinP β * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) ≤
      l2NormRect T₀ (fun p' ↦
        iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
        2 * Fourier.samarskiiIonkinP β * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) :=
    l2NormRect_mono hTT₀ hfxw_L2
  have hrho_nn : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hr1_le : rhoOne δ₁ δ₂ T ≤ rhoOne δ₁ δ₂ T₀ := by
    rw [rhoOne_def, rhoOne_def]; gcongr
  have hr2_le : rhoTwo δ₁ δ₂ T ≤ rhoTwo δ₁ δ₂ T₀ := by
    rw [rhoTwo_def, rhoTwo_def]; gcongr
  have hhinv_le : supNormIcc T (fun t ↦ (h t)⁻¹) ≤ supNormIcc T₀ (fun t ↦ (h t)⁻¹) :=
    supNormIcc_mono hTT₀ (hhC2.continuousOn.inv₀ hhne)
  have hh2f_le : supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) ≤
      supNormIcc T₀ (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T₀) t - f (1 / 2) t) := by
    have hcongr : supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) =
        supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T₀) t - f (1 / 2) t) :=
      supNormIcc_congr fun t ht ↦ by rw [iteratedDerivWithin_two_Icc_eq_of_le hT hTT₀ hhC2 ht]
    rw [hcongr]
    have hf_half_c : ContinuousOn (fun t ↦ f (1 / 2) t) (Set.Icc 0 T₀) := by
      rw [rectDomain_def] at hf_c
      exact hf_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦
        ⟨⟨by norm_num, by norm_num⟩, ht⟩
    exact supNormIcc_mono hTT₀ ((hhC2.continuousOn_iteratedDerivWithin le_rfl hsT₀).sub hf_half_c)
  have hsqrt : Real.sqrt T ≤ Real.sqrt T₀ := Real.sqrt_le_sqrt hTT₀
  have hsqrt2 : Real.sqrt (2 * T) ≤ Real.sqrt (2 * T₀) := Real.sqrt_le_sqrt (by linarith)
  have hA1 : constA1 T δ₁ δ₂ φ ψ f ≤ constA1 T₀ δ₁ δ₂ φ ψ f := by
    rw [constA1_def, constA1_def]
    have h1 := l2NormUnit_nonneg φ; have h2 := l2NormUnit_nonneg ψ
    have h3 := l2NormRect_nonneg T (Function.uncurry f)
    gcongr
  have hA2 : constA2 T δ₁ δ₂ φ ψ f ≤ constA2 T₀ δ₁ δ₂ φ ψ f := by
    rw [constA2_def, constA2_def]
    have h1 := l2NormRect_nonneg T
      (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
    gcongr
  have hA3 : constA3 T δ₁ δ₂ β φ ψ f ≤ constA3 T₀ δ₁ δ₂ β φ ψ f := by
    rw [constA3_def, constA3_def]; dsimp only
    have h1 := l2NormRect_nonneg T (fun p' ↦
      iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
      2 * Fourier.samarskiiIonkinP β * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1)
    have h2 := l2NormRect_nonneg T
      (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1)
    have hr1_nn := rhoOne_nonneg hT.le hδ₁ hδ₂
    have hr2_nn := rhoTwo_nonneg hT.le hδ₁ hδ₂
    have h3 := l2NormUnit_nonneg (iteratedDerivWithin 3 φ (Set.Icc 0 1))
    have h4 := l2NormUnit_nonneg (iteratedDerivWithin 2 ψ (Set.Icc 0 1))
    gcongr
  have hA4 : constA4 T δ₁ δ₂ φ ψ h f ≤ constA4 T₀ δ₁ δ₂ φ ψ h f := by
    rw [constA4_def, constA4_def]; dsimp only
    have hs1 := supNormIcc_nonneg T (fun t ↦ (h t)⁻¹)
    have hs1₀ := supNormIcc_nonneg T₀ (fun t ↦ (h t)⁻¹)
    have hs2 := supNormIcc_nonneg T
      (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t)
    have hs2₀ := supNormIcc_nonneg T₀
      (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T₀) t - f (1 / 2) t)
    have hl := l2NormRect_nonneg T
      (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
    have h1 := l2NormUnit_nonneg (iteratedDerivWithin 3 φ (Set.Icc 0 1))
    have h2 := l2NormUnit_nonneg (iteratedDerivWithin 2 ψ (Set.Icc 0 1))
    have hls : 0 ≤ Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) :=
      Real.sqrt_nonneg _
    gcongr
  rw [constA_def, constA_def, constA5_def, constA5_def]
  linarith

private lemma constB_le_linear {T T₀ δ₁ δ₂ β : ℝ} {h : ℝ → ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hTT₀ : T ≤ T₀) (hc1 : CondC1 δ₁ δ₂) (hh : CondC5 T₀ h) :
    constB T δ₁ δ₂ β h ≤
      ((1 / 2) * supNormIcc T₀ (fun t ↦ (h t)⁻¹) *
          Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
          (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
        (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) +
        2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
        2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
        |2 * Fourier.samarskiiIonkinP β| *
          (2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2)) * T := by
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  obtain ⟨hhC2, hhne⟩ := condC5_iff.mp hh
  have hrho_nn : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hhinv_le : supNormIcc T (fun t ↦ (h t)⁻¹) ≤ supNormIcc T₀ (fun t ↦ (h t)⁻¹) :=
    supNormIcc_mono hTT₀ (hhC2.continuousOn.inv₀ hhne)
  have hTsq : T ^ 2 ≤ T := by nlinarith
  have hB1 : constB1 T δ₁ δ₂ ≤ (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T := by
    rw [constB1_def]; exact mul_le_mul_of_nonneg_left hTsq (by positivity)
  have hB2 : constB2 T δ₁ δ₂ = 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T :=
    constB2_def T δ₁ δ₂
  have hB3 : constB3 T δ₁ δ₂ β ≤
      (2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
        |2 * Fourier.samarskiiIonkinP β| *
          (2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2)) * T := by
    rw [constB3_def]
    have hmul : |2 * Fourier.samarskiiIonkinP β| * (2 * Real.sqrt 2 *
          (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T ^ 2) ≤
        |2 * Fourier.samarskiiIonkinP β| * (2 * Real.sqrt 2 *
          (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T) := by
      gcongr
    linarith
  have hB4 : constB4 T δ₁ δ₂ h ≤
      (1 / 2) * supNormIcc T₀ (fun t ↦ (h t)⁻¹) *
        Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T := by
    rw [constB4_def]; gcongr
  rw [constB_def, constB5_def]; linarith

/-- Small-time contraction and equivalence-bound feasibility (`lines 693–695`): given `T₀ > 0`
satisfying `C₁`, `C₄`, and `C₅`, there exists `T₁ ∈ Set.Ioc 0 T₀` such that every
`T ∈ Set.Ioc 0 T₁` satisfies `C₄`, `C₅`, `B(T) * (A(T) + 2)^2 < 1`, and
`(1 + 2δ₁ + 3δ₂ + δ₁δ₂) T^2 (A(T) + 2) / (2 (1 + δ₁) (1 + δ₂)) < 1`. -/
theorem remark1_small_time {T₀ δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT₀ : 0 < T₀) (hc1 : CondC1 δ₁ δ₂) (hf : CondC4 T₀ β f) (hh : CondC5 T₀ h) :
    ∃ T₁ ∈ Set.Ioc 0 T₀, ∀ T ∈ Set.Ioc 0 T₁,
      CondC4 T β f ∧ CondC5 T h ∧
      constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1 ∧
      (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 * (constA T δ₁ δ₂ β φ ψ h f + 2) /
        (2 * (1 + δ₁) * (1 + δ₂)) < 1 := by
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  let A₀ := constA T₀ δ₁ δ₂ β φ ψ h f
  have hA₀ : 0 ≤ A₀ := constA_nonneg hT₀.le hc1 β φ ψ h f
  let M_B : ℝ :=
    (1 / 2) * supNormIcc T₀ (fun t ↦ (h t)⁻¹) *
        Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
      (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) +
      2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
      2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
      |2 * Fourier.samarskiiIonkinP β| *
        (2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2)
  have hrho_nn : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hs1 := supNormIcc_nonneg T₀ (fun t ↦ (h t)⁻¹)
  have hM_B : 0 ≤ M_B := by dsimp only [M_B]; positivity
  let C_3 : ℝ := (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * (A₀ + 2) / (2 * (1 + δ₁) * (1 + δ₂))
  have hC_3 : 0 ≤ C_3 := by dsimp only [C_3]; positivity
  let K : ℝ := M_B * (A₀ + 2) ^ 2 + C_3 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let T₁ : ℝ := min (min T₀ 1) (1 / (2 * K))
  have hT₁_pos : 0 < T₁ := lt_min (lt_min hT₀ zero_lt_one) (one_div_pos.mpr (by positivity))
  have hT₁_T₀ : T₁ ≤ T₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hT₁_1 : T₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨T₁, ⟨hT₁_pos, hT₁_T₀⟩, fun T ⟨hT_pos, hT_le⟩ ↦ ?_⟩
  have hTT₀ : T ≤ T₀ := hT_le.trans hT₁_T₀
  have hT1 : T ≤ 1 := hT_le.trans hT₁_1
  have hA_le : constA T δ₁ δ₂ β φ ψ h f ≤ A₀ := constA_mono hT_pos hTT₀ hc1 hf hh
  have hA_nn := constA_nonneg hT_pos.le hc1 β φ ψ h f
  have hB_le : constB T δ₁ δ₂ β h ≤ M_B * T := constB_le_linear hT_pos hT1 hTT₀ hc1 hh
  have hKT : K * T < 1 := by
    have hT_bd : T ≤ 1 / (2 * K) := hT_le.trans (min_le_right _ _)
    calc K * T ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hT_bd hK.le
      _ = 1 / 2 := by field_simp [hK.ne']
      _ < 1 := by norm_num
  refine ⟨condC4_mono hTT₀ hf, condC5_mono hTT₀ hh, ?_, ?_⟩
  · have hsq : (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 ≤ (A₀ + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h1 := mul_le_mul hB_le hsq (by positivity) (mul_nonneg hM_B hT_pos.le)
    calc constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2
        ≤ (M_B * (A₀ + 2) ^ 2) * T := h1.trans_eq (by ring)
      _ ≤ K * T := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hT_pos.le
      _ < 1 := hKT
  · have hTsq : T ^ 2 ≤ T := by nlinarith
    have hnum : (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 *
        (constA T δ₁ δ₂ β φ ψ h f + 2) / (2 * (1 + δ₁) * (1 + δ₂)) ≤ C_3 * T := by
      rw [show C_3 * T = ((1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T * (A₀ + 2)) /
        (2 * (1 + δ₁) * (1 + δ₂)) by dsimp only [C_3]; ring]
      have h12 : 0 ≤ 1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂ := by positivity
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hTsq h12) (by linarith) (by positivity)
          (mul_nonneg h12 hT_pos.le))
        (by positivity)
    have hCK : C_3 ≤ K := by
      dsimp only [K]
      exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le (mul_nonneg hM_B (sq_nonneg _)) le_rfl) zero_le_one
    exact hnum.trans_lt ((mul_le_mul_of_nonneg_right hCK hT_pos.le).trans_lt hKT)

/-! ### 3. Joint Non-Vacuity for Theorem 3 -/

private lemma l2NormUnit_const_mul_le (c : ℝ) (g : ℝ → ℝ) :
    l2NormUnit (fun x ↦ c * g x) ≤ |c| * l2NormUnit g := by
  rw [l2NormUnit_def, l2NormUnit_def]
  have heq : (fun x ↦ c * g x) = c • g := funext fun _ ↦ rfl
  rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

private lemma condC2_of_smul_primal1 (c : ℝ) :
    CondC2 2 (fun x ↦ c * Fourier.samarskiiIonkinPrimal 2 1 x) := by
  let g := Fourier.samarskiiIonkinPrimal 2 1
  have hβ : (2 : ℝ) ≠ -1 := by norm_num
  have hg : ContDiff ℝ 3 g := Fourier.contDiff_samarskiiIonkinPrimal 2 1 3
  refine CondC2.of_contDiff (hg.const_smul c) ?_ ?_ ?_
  · rw [Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one hβ 1]; ring
  · have h1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
    rw [deriv_const_mul c (h1.differentiable (by norm_num) 0),
      deriv_const_mul c (h1.differentiable (by norm_num) 1),
      Fourier.deriv_samarskiiIonkinPrimal_zero_eq_one 2 1]
  · have h2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    change iteratedDeriv 2 (c • g) 0 = 2 * iteratedDeriv 2 (c • g) 1
    rw [iteratedDeriv_const_smul h2.contDiffAt, iteratedDeriv_const_smul h2.contDiffAt,
      smul_eq_mul, smul_eq_mul,
      Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one 2 0 0,
      Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one 2 0 1,
      Fourier.samarskiiIonkinPrimal_two_mul_succ 2 0 0,
      Fourier.samarskiiIonkinPrimal_two_mul_succ 2 0 1]
    simp only [Nat.zero_add, mul_zero, mul_one, Real.sin_zero, Fourier.sin_samarskiiIonkinFreq]
    rw [Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one hβ 1]
    ring

private lemma iteratedDerivWithin_const_mul_unit {c : ℝ} {g : ℝ → ℝ} (m : ℕ)
    (hg : ContDiff ℝ m g) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun y ↦ c * g y) (Set.Icc 0 1) x = c * iteratedDeriv m g x := by
  have hs := uniqueDiffOn_Icc zero_lt_one
  change iteratedDerivWithin m (fun y ↦ c • g y) (Set.Icc 0 1) x = c * iteratedDeriv m g x
  rw [iteratedDerivWithin_eq_iteratedDeriv hs (hg.const_smul c).contDiffAt hx]
  change iteratedDeriv m (c • g) x = c * iteratedDeriv m g x
  rw [iteratedDeriv_const_smul hg.contDiffAt, smul_eq_mul]

private lemma l2NormUnit_zero_on {g : ℝ → ℝ} (hg : Set.EqOn g (fun _ ↦ 0) (Set.Icc 0 1)) :
    l2NormUnit g = 0 := by
  rw [l2NormUnit_congr hg, l2NormUnit_def]
  change (eLpNorm (0 : ℝ → ℝ) 2 (volume.restrict (Set.Icc 0 1))).toReal = 0
  rw [eLpNorm_zero, ENNReal.toReal_zero]

private lemma l2NormRect_zero_on {T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : Set.EqOn F (fun _ ↦ 0) (rectDomain T)) : l2NormRect T F = 0 := by
  rw [l2NormRect_congr hF, l2NormRect_def]
  change (eLpNorm (0 : ℝ × ℝ → ℝ) 2 (volume.restrict (rectDomain T))).toReal = 0
  rw [eLpNorm_zero, ENNReal.toReal_zero]

private lemma iteratedDerivWithin_zero_Icc (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) contDiffAt_const hx,
    iteratedDeriv_const]
  simp

private lemma derivWithin_zero_Icc (x : ℝ) :
    derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x = 0 := by
  change derivWithin (0 : ℝ → ℝ) (Set.Icc 0 1) x = 0
  rw [derivWithin_zero, Pi.zero_apply]

private lemma norm_const_one_Icc {T : ℝ} (hT : 0 ≤ T) :
    ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) (1 : ℝ)‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa using ContinuousMap.norm_coe_le_norm
    (ContinuousMap.const (Set.Icc (0 : ℝ) T) (1 : ℝ)) ⟨0, le_rfl, hT⟩

/-- Joint non-vacuity and non-degeneracy witness: there exist nonzero parameters `δ₁, δ₂, β ≠ 0`,
`T > 0`, nonzero data `φ, ψ, f`, and a non-constant non-vanishing overdetermination trace `h`
jointly satisfying conditions `C₁`–`C₅`, compatibility conditions, and both smallness
inequalities `B(T) * (A(T) + 2)^2 < 1` and `(1 + 2δ₁ + 3δ₂ + δ₁δ₂) T^2 (A(T) + 2) /
(2 (1 + δ₁) (1 + δ₂)) < 1`. -/
theorem theorem3_hypotheses_nonempty :
    ∃ (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      0 < T ∧ CondC1 δ₁ δ₂ ∧ β ≠ -1 ∧ β ≠ 0 ∧ β ≠ 1 ∧ δ₁ ≠ 0 ∧ δ₂ ≠ 0 ∧
      CondC2 β φ ∧ CondC3 β ψ ∧ CondC4 T β f ∧ CondC5 T h ∧
      CompatibilityConditions T δ₁ δ₂ φ ψ h f ∧
      (∃ x ∈ Set.Icc 0 1, φ x ≠ 0) ∧ (∃ x ∈ Set.Icc 0 1, ψ x ≠ 0) ∧
      (∃ p ∈ rectDomain T, f p.1 p.2 ≠ 0) ∧
      (¬ ∃ c : ℝ, ∀ t ∈ Set.Icc 0 T, h t = c) ∧
      constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1 ∧
      (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 * (constA T δ₁ δ₂ β φ ψ h f + 2) /
        (2 * (1 + δ₁) * (1 + δ₂)) < 1 := by
  let δ₁ : ℝ := 1 / 4
  let δ₂ : ℝ := 1 / 4
  let β : ℝ := 2
  let g : ℝ → ℝ := Fourier.samarskiiIonkinPrimal 2 1
  let ψ : ℝ → ℝ := fun x ↦ -(5 / 2) * g x
  let h : ℝ → ℝ := fun t ↦ 2 + t
  let f : ℝ → ℝ → ℝ := fun x _ ↦ g x
  let φ_of : ℝ → ℝ → ℝ := fun T x ↦ -(2 * (2 + (1 / 4) * (2 + T))) * g x
  have hc1 : CondC1 δ₁ δ₂ := condC1_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hβ : β ≠ -1 := by norm_num
  have hg3 : ContDiff ℝ 3 g := Fourier.contDiff_samarskiiIonkinPrimal 2 1 3
  have hφ_c2 : ∀ T, CondC2 β (φ_of T) := fun T ↦ condC2_of_smul_primal1 _
  have hψ_c3 : CondC3 β ψ := by
    obtain ⟨hC2, hac, hL2, hb0, hb1, _⟩ := condC2_iff.mp (condC2_of_smul_primal1 (-(5 / 2)))
    exact condC3_iff.mpr ⟨hC2.of_le (by norm_num),
      (condC3_iff.mp (CondC3.of_contDiffOn (hC2.mono Subset.rfl) hb0 hb1)).2.1,
      (condC3_iff.mp (CondC3.of_contDiffOn (hC2.mono Subset.rfl) hb0 hb1)).2.2.1, hb0, hb1⟩
  have hf_c4_1 : CondC4 1 β f := by
    refine CondC4.of_contDiff zero_lt_one (hg3.of_le (by norm_num) |>.comp contDiff_fst)
      fun t _ ↦ ⟨?_, ?_⟩
    · exact Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one hβ 1
    · exact Fourier.deriv_samarskiiIonkinPrimal_zero_eq_one 2 1
  have hh_c5_1 : CondC5 1 h := CondC5.of_contDiff (by dsimp only [h]; fun_prop)
    fun t ht ↦ by dsimp only [h]; linarith [ht.1]
  let w : ℝ → ℝ := fun x ↦
    1 - Fourier.samarskiiIonkinQ 2 - Fourier.samarskiiIonkinP 2 * x
  let M_A : ℝ :=
    2 / (1 + δ₁) * (6 * l2NormUnit g) +
      4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (iteratedDeriv 3 g)) +
      8 * rhoBound δ₁ δ₂ * (1 + δ₂) *
        (6 * l2NormUnit (fun x ↦ iteratedDeriv 3 g x * w x -
          3 * Fourier.samarskiiIonkinP 2 * iteratedDeriv 2 g x)) +
      |2 * Fourier.samarskiiIonkinP 2| *
        (8 * rhoOne δ₁ δ₂ 1 * (6 * l2NormUnit (iteratedDeriv 3 g))) +
      (1 / 2) * supNormIcc 1 (fun t ↦ (h t)⁻¹) *
        Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
        (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (iteratedDeriv 3 g))) +
      constA 1 δ₁ δ₂ β (fun _ ↦ 0) ψ h f
  have hrho_nn : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hr1_nn := rhoOne_nonneg zero_le_one (by norm_num : 0 ≤ δ₁) (by norm_num : 0 ≤ δ₂)
  have hs1 := supNormIcc_nonneg 1 (fun t ↦ (h t)⁻¹)
  have hl_g := l2NormUnit_nonneg g
  have hl_d3 := l2NormUnit_nonneg (iteratedDeriv 3 g)
  have hl_w := l2NormUnit_nonneg (fun x ↦ iteratedDeriv 3 g x * w x -
    3 * Fourier.samarskiiIonkinP 2 * iteratedDeriv 2 g x)
  have hA0_nn := constA_nonneg zero_le_one hc1 β (fun _ ↦ 0) ψ h f
  have hM_A : 0 ≤ M_A := by dsimp only [M_A]; positivity
  let M_B : ℝ :=
    (1 / 2) * supNormIcc 1 (fun t ↦ (h t)⁻¹) *
        Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
      (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) +
      2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
      2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) +
      |2 * Fourier.samarskiiIonkinP β| *
        (2 * Real.sqrt 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2)
  have hM_B : 0 ≤ M_B := by dsimp only [M_B]; positivity
  let C_3 : ℝ := (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * (M_A + 2) / (2 * (1 + δ₁) * (1 + δ₂))
  have hC_3 : 0 ≤ C_3 := by dsimp only [C_3]; positivity
  let K : ℝ := M_B * (M_A + 2) ^ 2 + C_3 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let T : ℝ := min 1 (1 / (2 * K))
  have hT : 0 < T := lt_min zero_lt_one (one_div_pos.mpr (by positivity))
  have hT1 : T ≤ 1 := min_le_left _ _
  have hTK : K * T < 1 := by
    calc K * T ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = 1 / 2 := by field_simp [hK.ne']
      _ < 1 := by norm_num
  let c := -(2 * (2 + (1 / 4) * (2 + T)))
  have hc_abs : |c| ≤ 6 := by
    dsimp only [c]; rw [abs_neg, abs_le]; constructor <;> linarith [hT.le, hT1]
  have hA_bound : constA T δ₁ δ₂ β (φ_of T) ψ h f ≤ M_A := by
    have hc_l0 : l2NormUnit (φ_of T) ≤ 6 * l2NormUnit g :=
      (l2NormUnit_const_mul_le c g).trans (mul_le_mul_of_nonneg_right hc_abs hl_g)
    have hc_d3 : l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)) ≤
        6 * l2NormUnit (iteratedDeriv 3 g) := by
      have hcongr : Set.EqOn (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1))
          (fun x ↦ c * iteratedDeriv 3 g x) (Set.Icc 0 1) := fun x hx ↦
        iteratedDerivWithin_const_mul_unit 3 hg3 hx
      rw [l2NormUnit_congr hcongr]
      exact (l2NormUnit_const_mul_le c _).trans (mul_le_mul_of_nonneg_right hc_abs hl_d3)
    have hc_w : l2NormUnit (fun x ↦
          iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1) x * w x -
            3 * Fourier.samarskiiIonkinP 2 * iteratedDerivWithin 2 (φ_of T) (Set.Icc 0 1) x) ≤
        6 * l2NormUnit (fun x ↦ iteratedDeriv 3 g x * w x -
          3 * Fourier.samarskiiIonkinP 2 * iteratedDeriv 2 g x) := by
      have hcongr : Set.EqOn (fun x ↦
            iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1) x * w x -
              3 * Fourier.samarskiiIonkinP 2 * iteratedDerivWithin 2 (φ_of T) (Set.Icc 0 1) x)
          (fun x ↦ c * (iteratedDeriv 3 g x * w x -
            3 * Fourier.samarskiiIonkinP 2 * iteratedDeriv 2 g x)) (Set.Icc 0 1) := fun x hx ↦ by
        dsimp only [φ_of, c]
        rw [iteratedDerivWithin_const_mul_unit 3 hg3 hx,
          iteratedDerivWithin_const_mul_unit 2 (hg3.of_le (by norm_num)) hx]
        ring
      rw [l2NormUnit_congr hcongr]
      exact (l2NormUnit_const_mul_le c _).trans (mul_le_mul_of_nonneg_right hc_abs hl_w)
    have hzero3 : l2NormUnit (iteratedDerivWithin 3 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1)) = 0 :=
      l2NormUnit_zero_on fun _ hx ↦ iteratedDerivWithin_zero_Icc 3 hx
    have hzero0 : l2NormUnit (fun _ : ℝ ↦ (0 : ℝ)) = 0 := l2NormUnit_zero_on fun _ _ ↦ rfl
    have hzerow : l2NormUnit (fun x ↦
          iteratedDerivWithin 3 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x * w x -
            3 * Fourier.samarskiiIonkinP 2 *
              iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x) = 0 :=
      l2NormUnit_zero_on fun x hx ↦ by
        rw [iteratedDerivWithin_zero_Icc 3 hx, iteratedDerivWithin_zero_Icc 2 hx]; ring
    have hA_diff : constA T δ₁ δ₂ β (φ_of T) ψ h f - constA T δ₁ δ₂ β (fun _ ↦ 0) ψ h f ≤
        M_A - constA 1 δ₁ δ₂ β (fun _ ↦ 0) ψ h f := by
      have hhinv_le : supNormIcc T (fun t ↦ (h t)⁻¹) ≤ supNormIcc 1 (fun t ↦ (h t)⁻¹) :=
        supNormIcc_mono hT1 ((condC5_iff.mp hh_c5_1).1.continuousOn.inv₀ (condC5_iff.mp hh_c5_1).2)
      have hr1_le : rhoOne δ₁ δ₂ T ≤ rhoOne δ₁ δ₂ 1 := by rw [rhoOne_def, rhoOne_def]; gcongr
      have hr1_T := rhoOne_nonneg hT.le (by norm_num : 0 ≤ δ₁) (by norm_num : 0 ≤ δ₂)
      have h_d3_nn := l2NormUnit_nonneg (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1))
      have hterm1 : 2 / (1 + δ₁) * l2NormUnit (φ_of T) ≤ 2 / (1 + δ₁) * (6 * l2NormUnit g) := by
        gcongr
      have hterm2 : 4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
            l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)) ≤
          4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (iteratedDeriv 3 g)) := by
        gcongr
      have hterm3 : 8 * rhoBound δ₁ δ₂ * (1 + δ₂) * l2NormUnit (fun x ↦
            iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1) x * w x -
              3 * Fourier.samarskiiIonkinP 2 * iteratedDerivWithin 2 (φ_of T) (Set.Icc 0 1) x) ≤
          8 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (fun x ↦
            iteratedDeriv 3 g x * w x - 3 * Fourier.samarskiiIonkinP 2 * iteratedDeriv 2 g x)) := by
        gcongr
      have hterm4 : |2 * Fourier.samarskiiIonkinP 2| * (8 * rhoOne δ₁ δ₂ T *
            l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1))) ≤
          |2 * Fourier.samarskiiIonkinP 2| * (8 * rhoOne δ₁ δ₂ 1 *
            (6 * l2NormUnit (iteratedDeriv 3 g))) := by
        gcongr
      have hterm5 : supNormIcc T (fun t ↦ (h t)⁻¹) * ((1 / 2) *
            Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
            (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
              l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)))) ≤
          (1 / 2) * supNormIcc 1 (fun t ↦ (h t)⁻¹) *
            Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
            (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
              (6 * l2NormUnit (iteratedDeriv 3 g))) := by
        refine (mul_le_mul hhinv_le (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc_d3 (by positivity)) (by positivity))
          ?_ (supNormIcc_nonneg 1 _)).trans_eq (by ring)
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (mul_nonneg (by positivity) h_d3_nn)
      have heq_diff : constA T δ₁ δ₂ β (φ_of T) ψ h f - constA T δ₁ δ₂ β (fun _ ↦ 0) ψ h f =
          2 / (1 + δ₁) * l2NormUnit (φ_of T) +
            4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
              l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)) +
            8 * rhoBound δ₁ δ₂ * (1 + δ₂) * l2NormUnit (fun x ↦
              iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1) x * w x -
                3 * Fourier.samarskiiIonkinP 2 *
                  iteratedDerivWithin 2 (φ_of T) (Set.Icc 0 1) x) +
            |2 * Fourier.samarskiiIonkinP 2| * (8 * rhoOne δ₁ δ₂ T *
              l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1))) +
            supNormIcc T (fun t ↦ (h t)⁻¹) * ((1 / 2) *
              Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
              (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
                l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)))) := by
        rw [constA_def, constA_def, constA5_def, constA5_def, constA1_def, constA1_def,
          constA2_def, constA2_def, constA3_def, constA3_def, constA4_def, constA4_def]
        dsimp only [β, w] at hzerow ⊢
        rw [hzero0, hzero3, hzerow]
        ring
      have hsum5 :
          2 / (1 + δ₁) * l2NormUnit (φ_of T) +
              4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
                l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)) +
              8 * rhoBound δ₁ δ₂ * (1 + δ₂) * l2NormUnit (fun x ↦
                iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1) x * w x -
                  3 * Fourier.samarskiiIonkinP 2 *
                    iteratedDerivWithin 2 (φ_of T) (Set.Icc 0 1) x) +
              |2 * Fourier.samarskiiIonkinP 2| * (8 * rhoOne δ₁ δ₂ T *
                l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1))) +
              supNormIcc T (fun t ↦ (h t)⁻¹) * ((1 / 2) *
                Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
                (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
                  l2NormUnit (iteratedDerivWithin 3 (φ_of T) (Set.Icc 0 1)))) ≤
            M_A - constA 1 δ₁ δ₂ β (fun _ ↦ 0) ψ h f := by
        rw [show M_A - constA 1 δ₁ δ₂ β (fun _ ↦ 0) ψ h f =
          2 / (1 + δ₁) * (6 * l2NormUnit g) +
            4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (iteratedDeriv 3 g)) +
            8 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (fun x ↦
              iteratedDeriv 3 g x * w x - 3 * Fourier.samarskiiIonkinP 2 * iteratedDeriv 2 g x)) +
            |2 * Fourier.samarskiiIonkinP 2| *
              (8 * rhoOne δ₁ δ₂ 1 * (6 * l2NormUnit (iteratedDeriv 3 g))) +
            (1 / 2) * supNormIcc 1 (fun t ↦ (h t)⁻¹) *
              Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
              (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) * (6 * l2NormUnit (iteratedDeriv 3 g)))
          from by dsimp only [M_A]; ring]
        exact add_le_add (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hterm5
      exact heq_diff.trans_le hsum5
    have hA_mono :=
      constA_mono hT hT1 hc1 hf_c4_1 hh_c5_1 (φ := fun _ ↦ 0) (ψ := ψ) (h := h)
    calc constA T δ₁ δ₂ β (φ_of T) ψ h f
        = (constA T δ₁ δ₂ β (φ_of T) ψ h f - constA T δ₁ δ₂ β (fun _ ↦ 0) ψ h f) +
            constA T δ₁ δ₂ β (fun _ ↦ 0) ψ h f := by ring
      _ ≤ (M_A - constA 1 δ₁ δ₂ β (fun _ ↦ 0) ψ h f) +
            constA 1 δ₁ δ₂ β (fun _ ↦ 0) ψ h f := add_le_add hA_diff hA_mono
      _ = M_A := by ring
  have hB_bound : constB T δ₁ δ₂ β h ≤ M_B * T :=
    constB_le_linear hT hT1 hT1 hc1 hh_c5_1
  have hsmall1 : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β (φ_of T) ψ h f + 2) ^ 2 < 1 := by
    have hAnn := constA_nonneg hT.le hc1 β (φ_of T) ψ h f
    have hsq : (constA T δ₁ δ₂ β (φ_of T) ψ h f + 2) ^ 2 ≤ (M_A + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hA_bound le_rfl) 2
    have hMK : M_B * (M_A + 2) ^ 2 ≤ K := by
      dsimp only [K]
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hC_3) zero_le_one
    calc constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β (φ_of T) ψ h f + 2) ^ 2
        ≤ (M_B * T) * (M_A + 2) ^ 2 :=
          mul_le_mul hB_bound hsq (by positivity) (mul_nonneg hM_B hT.le)
      _ = (M_B * (M_A + 2) ^ 2) * T := by ring
      _ ≤ K * T := mul_le_mul_of_nonneg_right hMK hT.le
      _ < 1 := hTK
  have hsmall2 : (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 *
      (constA T δ₁ δ₂ β (φ_of T) ψ h f + 2) / (2 * (1 + δ₁) * (1 + δ₂)) < 1 := by
    have hAnn := constA_nonneg hT.le hc1 β (φ_of T) ψ h f
    have hTsq : T ^ 2 ≤ T := by rw [sq]; exact mul_le_of_le_one_right hT.le hT1
    have h12 : 0 ≤ 1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂ := by dsimp only [δ₁, δ₂]; norm_num
    have hden : 0 ≤ 2 * (1 + δ₁) * (1 + δ₂) := by dsimp only [δ₁, δ₂]; norm_num
    have hCK : C_3 ≤ K := by
      dsimp only [K]
      exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le (mul_nonneg hM_B (sq_nonneg _)) le_rfl) zero_le_one
    calc (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 *
          (constA T δ₁ δ₂ β (φ_of T) ψ h f + 2) / (2 * (1 + δ₁) * (1 + δ₂))
        ≤ ((1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T * (M_A + 2)) / (2 * (1 + δ₁) * (1 + δ₂)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hTsq h12) (add_le_add hA_bound le_rfl)
              (add_nonneg hAnn zero_le_two) (mul_nonneg h12 hT.le))
            hden
      _ = C_3 * T := by dsimp only [C_3]; ring
      _ ≤ K * T := mul_le_mul_of_nonneg_right hCK hT.le
      _ < 1 := hTK
  have hg_half : g (1 / 2) = -(1 / 2) := by
    change Fourier.samarskiiIonkinPrimal 2 (2 * 0 + 1) (1 / 2) = -(1 / 2)
    rw [Fourier.samarskiiIonkinPrimal_two_mul_add_one_half hβ 0]
    norm_num
  have hcompat : CompatibilityConditions T δ₁ δ₂ (φ_of T) ψ h f := by
    rw [compatibilityConditions_iff]
    refine ⟨fun _ _ ↦ Fourier.integral_samarskiiIonkinPrimal_succ 2 0, ?_, ?_, ?_, ?_⟩
    · rw [show (fun x ↦ φ_of T x) = fun x ↦ c * g x from rfl,
        intervalIntegral.integral_const_mul,
        Fourier.integral_samarskiiIonkinPrimal_succ 2 0, mul_zero]
    · rw [show (fun x ↦ ψ x) = fun x ↦ -(5 / 2) * g x from rfl,
        intervalIntegral.integral_const_mul,
        Fourier.integral_samarskiiIonkinPrimal_succ 2 0, mul_zero]
    · dsimp only [φ_of, h, δ₁]; rw [hg_half]; ring
    · have hh_d : ∀ t ∈ Set.Icc (0 : ℝ) T, derivWithin h (Set.Icc 0 T) t = 1 := fun t ht ↦ by
        have hd : HasDerivWithinAt h 1 (Set.Icc 0 T) t :=
          ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv
            (by ring)
        exact hd.derivWithin (uniqueDiffOn_Icc hT t ht)
      rw [hh_d 0 ⟨le_rfl, hT.le⟩, hh_d T ⟨hT.le, le_rfl⟩]
      dsimp only [ψ, δ₂]; rw [hg_half]; ring
  refine ⟨T, δ₁, δ₂, β, φ_of T, ψ, h, f, hT, hc1, hβ, by norm_num, by norm_num, by norm_num,
    by norm_num, hφ_c2 T, hψ_c3, condC4_mono hT1 hf_c4_1, condC5_mono hT1 hh_c5_1, hcompat,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩,
    ⟨(1 / 2, 0), mem_rectDomain.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, hT.le⟩⟩, ?_⟩,
    ?_, hsmall1, hsmall2⟩
  · dsimp only [φ_of]; rw [hg_half]; linarith
  · dsimp only [ψ]; rw [hg_half]; norm_num
  · dsimp only [f]; rw [hg_half]; norm_num
  · rintro ⟨c₀, hc₀⟩
    have h0 := hc₀ 0 ⟨le_rfl, hT.le⟩
    have hT' := hc₀ T ⟨hT.le, le_rfl⟩
    dsimp only [h] at h0 hT'; linarith

/-- Existence of an explicit non-degenerate classical solution to `(1)–(5)` from
`theorem3_hypotheses_nonempty` and `theorem3_classical_existsUnique`. -/
theorem nondegenerate_classical_solution_exists :
    ∃ (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ),
      0 < T ∧ δ₁ ≠ 0 ∧ δ₂ ≠ 0 ∧ β ≠ 0 ∧ β ≠ -1 ∧ β ≠ 1 ∧
      (∃ x ∈ Set.Icc 0 1, φ x ≠ 0) ∧ (∃ x ∈ Set.Icc 0 1, ψ x ≠ 0) ∧
      (∃ p ∈ rectDomain T, f p.1 p.2 ≠ 0) ∧
      (¬ ∃ c : ℝ, ∀ t ∈ Set.Icc 0 T, h t = c) ∧
      IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a := by
  obtain ⟨T, δ₁, δ₂, β, φ, ψ, h, f, hT, hc1, hβ, hβ0, hβ1, hδ₁0, hδ₂0, hφ, hψ, hf, hh, hcompat,
    hφne, hψne, hfne, hhc, hs1, hs2⟩ := theorem3_hypotheses_nonempty
  obtain ⟨z, ⟨_, hz_cls⟩, _⟩ := theorem3_classical_existsUnique hT hc1 hβ hφ hψ hf hh hcompat
    hs1 hs2 (le_refl (constA T δ₁ δ₂ β φ ψ h f + 1)) (by linarith)
  exact ⟨T, δ₁, δ₂, β, φ, ψ, h, f, B2Space3.eval (ET3Space.u z) β, ET3Space.evalA z,
    hT, hδ₁0, hδ₂0, hβ0, hβ, hβ1, hφne, hψne, hfne, hhc, hz_cls⟩

/-! ### 4. Source Discrepancy Counterexamples (`Mehdiyeva_Mehraliyev_Azizbayov.tex`) -/

/-- **Erratum 1 (`line 172`, Eq. `(9)`)**: The printed dual functions `samarskiiDualPaper` swap
$\sin/\cos$ and replace $4$ by $q$ on even modes, failing biorthogonality against the primal
basis `{X_n}` (both off-diagonal for `m = 2, n = 1` across all `β` and on-diagonal for `β = 0,
m = n = 2`). -/
theorem erratum1_printed_dual_not_biorthogonal :
    (∀ β : ℝ, ∫ x in (0 : ℝ)..1,
      Fourier.samarskiiIonkinPrimal β 2 x * samarskiiDualPaper β 1 x = 2) ∧
    (∫ x in (0 : ℝ)..1,
      Fourier.samarskiiIonkinPrimal 0 2 x * samarskiiDualPaper 0 2 x = 0) := by
  constructor
  · intro β
    have heq : (fun x ↦ Fourier.samarskiiIonkinPrimal β 2 x * samarskiiDualPaper β 1 x) =
        fun x ↦ 4 * (Real.sin (Fourier.samarskiiIonkinFreq 1 * x) *
          Real.sin (Fourier.samarskiiIonkinFreq 1 * x)) := by
      ext x
      change Fourier.samarskiiIonkinPrimal β (2 * 0 + 2) x * samarskiiDualPaper β (2 * 0 + 1) x =
        4 * (Real.sin (Fourier.samarskiiIonkinFreq 1 * x) *
          Real.sin (Fourier.samarskiiIonkinFreq 1 * x))
      rw [Fourier.samarskiiIonkinPrimal_two_mul_add_two, samarskiiDualPaper_two_mul_add_one]
      ring
    rw [heq, intervalIntegral.integral_const_mul,
      Fourier.integral_sin_samarskiiIonkinFreq_succ_mul_sin 0 0]
    simp only [↓reduceIte]
    norm_num
  · have hq0 : Fourier.samarskiiIonkinQ 0 = 0 := by rw [Fourier.samarskiiIonkinQ_def]; norm_num
    have heq : (fun x ↦ Fourier.samarskiiIonkinPrimal 0 2 x * samarskiiDualPaper 0 2 x) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      change Fourier.samarskiiIonkinPrimal 0 (2 * 0 + 2) x * samarskiiDualPaper 0 (2 * 0 + 2) x = 0
      rw [samarskiiDualPaper_two_mul_add_two, hq0]
      ring
    rw [heq, intervalIntegral.integral_zero]

/-- **Erratum 2 (`line 252` vs `line 476`, Condition `C₁`)**: Weak `C₁` (`CondC1Weak`) permits
`δ₁ = 1, δ₂ = 0`, for which strict `CondC1` fails and `rhoMode 1 0 (1 / 2) 0 = 0`, making the
factor `1 / ρ₁(T)` in `(18)–(20)` divide by zero. -/
theorem erratum2_condC1Weak_zero_rhoMode :
    CondC1Weak 1 0 ∧ ¬ CondC1 1 0 ∧ rhoMode 1 0 (1 / 2) 0 = 0 := by
  refine ⟨condC1Weak_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩, ?_, ?_⟩
  · rw [condC1_iff]; norm_num
  · rw [rhoMode_def, Fourier.samarskiiIonkinFreq_succ, Nat.cast_zero, zero_add, mul_one,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num

private noncomputable def unitOddModeSeq (T : ℝ) : ModeSeq2 T :=
  ⟨fun k ↦ if k = 0 then ContinuousMap.const (Set.Icc (0 : ℝ) T) 1 else 0, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [hk]⟩

private lemma unitOddModeSeq_norm {T : ℝ} (hT : 0 ≤ T) : ‖unitOddModeSeq T‖ = 1 := by
  have h1 := norm_const_one_Icc hT
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
  have hsum : (∑' k : ℕ, ‖(unitOddModeSeq T) k‖ ^ (2 : ℝ)) = 1 := by
    have heq : (fun k : ℕ ↦ ‖(unitOddModeSeq T) k‖ ^ (2 : ℝ)) =
        fun k ↦ if k = 0 then 1 else 0 := funext fun k ↦ by
      have hcoe : (unitOddModeSeq T : ℕ → TimeCont T) k =
          if k = 0 then ContinuousMap.const (Set.Icc (0 : ℝ) T) 1 else 0 := rfl
      by_cases hk : k = 0
      · rw [hcoe]; simp only [hk, ↓reduceIte, h1]; norm_num
      · rw [hcoe]; simp [hk]
    rw [heq]; simp
  rw [hsum]; norm_num

/-- **Erratum 3a (`lines 321–352, 395–425`, Eqs. `(19), (20)`)**: The printed formula
`evenModalRHSPaper` omits the `-2 p(β)` coupling factor on the `u_{2k-1}` terms, strictly
differing from `evenModalRHS` (`1/12 ≠ -1/8` at `T = 1, δ₁ = δ₂ = 0, β = 2, φ = X₁`). -/
theorem erratum3_evenModalRHSPaper_ne_evenModalRHS :
    let φ := Fourier.samarskiiIonkinPrimal 2 1
    evenModalRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 (1 / 4) =
        1 / 12 ∧
      evenModalRHSPaper 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 (1 / 4) =
        -(1 / 8) := by
  intro φ
  have hβ : (2 : ℝ) ≠ -1 := by norm_num
  have hφ1 : Fourier.samarskiiIonkinCoeff 2 φ 1 = 1 := by
    simpa using Fourier.samarskiiIonkinCoeff_samarskiiIonkinPrimal hβ 1 1
  have hφ2 : Fourier.samarskiiIonkinCoeff 2 φ 2 = 0 := by
    simpa using Fourier.samarskiiIonkinCoeff_samarskiiIonkinPrimal hβ 1 2
  have hψ1 : Fourier.samarskiiIonkinCoeff 2 (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by
    rw [Fourier.samarskiiIonkinCoeff_def]; simp
  have hψ2 : Fourier.samarskiiIonkinCoeff 2 (fun _ : ℝ ↦ (0 : ℝ)) 2 = 0 := by
    rw [Fourier.samarskiiIonkinCoeff_def]; simp
  have hF0 : ∀ n τ, modalForcing 2 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) n τ = 0 := by
    intro n τ; rw [modalForcing_def, Fourier.samarskiiIonkinCoeff_def]; simp
  have hlam : Fourier.samarskiiIonkinFreq (0 + 1) = 2 * Real.pi := by
    rw [Fourier.samarskiiIonkinFreq_succ]; ring
  have hlam_ne : Fourier.samarskiiIonkinFreq (0 + 1) ≠ 0 :=
    (Fourier.samarskiiIonkinFreq_succ_pos 0).ne'
  have hrk : rhoMode 0 0 1 0 = 1 := by rw [rhoMode_def]; ring
  have hp : Fourier.samarskiiIonkinP 2 = -(1 / 3) := by
    rw [Fourier.samarskiiIonkinP_def]; norm_num
  have hsin_half : Real.sin (Fourier.samarskiiIonkinFreq 1 * (1 / 4 : ℝ)) = 1 := by
    rw [show Fourier.samarskiiIonkinFreq 1 * (1 / 4 : ℝ) = Real.pi / 2 by rw [hlam]; ring,
      Real.sin_pi_div_two]
  have hcos_half : Real.cos (Fourier.samarskiiIonkinFreq 1 * (1 / 4 : ℝ)) = 0 := by
    rw [show Fourier.samarskiiIonkinFreq 1 * (1 / 4 : ℝ) = Real.pi / 2 by rw [hlam]; ring,
      Real.cos_pi_div_two]
  have hc1 : CondC1 0 0 := condC1_iff.mpr ⟨le_rfl, le_rfl, by norm_num⟩
  have hhom1 := coupledHomOne_eq (T := 1) (δ₁ := 0) (δ₂ := 0) zero_lt_one hc1 0
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Icc 0 1)
  simp only [zero_mul, zero_add, mul_zero, add_zero, one_mul, hrk] at hhom1
  rw [hsin_half] at hhom1
  have hhom1_val : Fourier.samarskiiIonkinFreq 1 * coupledHomOne 1 0 0 0 (1 / 4) = 1 / 8 := by
    linarith
  have hodd_eq : (fun τ ↦ oddModalRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ ↦ 0) 0 τ) = fun τ ↦ Real.cos (Fourier.samarskiiIonkinFreq 1 * τ) := by
    ext τ
    rw [oddModalRHS_def, hφ1, hψ1]
    simp only [hF0, mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero, sub_zero,
      zero_div, hrk, div_one, one_mul, Nat.zero_add]
  constructor
  · rw [evenModalRHS_def, hφ2, hψ2, hrk]
    simp only [hF0, mul_zero, intervalIntegral.integral_zero, add_zero, zero_div]
    have hint_eq : ∫ τ in (0 : ℝ)..1, greenMode 0 0 1 0 (1 / 4) τ *
          oddModalRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 τ =
        coupledHomOne 1 0 0 0 (1 / 4) := by
      rw [coupledHomOne_def]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have ho := congrFun hodd_eq τ; rw [ho, hrk]; ring
    rw [hint_eq, hp, Nat.zero_add]
    simp only [zero_mul, add_zero, div_one, one_mul, zero_sub]
    calc -(2 * -(1 / 3) * Fourier.samarskiiIonkinFreq 1 * coupledHomOne 1 0 0 0 (1 / 4))
        = (2 / 3) * (Fourier.samarskiiIonkinFreq 1 * coupledHomOne 1 0 0 0 (1 / 4)) := by ring
      _ = 1 / 12 := by rw [hhom1_val]; norm_num
  · rw [evenModalRHSPaper_def, harmonicModalHom_def, hφ1, hφ2, hψ1, hψ2, hrk]
    simp only [hF0, mul_zero, intervalIntegral.integral_zero, add_zero, zero_div, Nat.zero_add]
    rw [hsin_half]; norm_num

/-- **Erratum 3b (`lines 487, 551, 621, 624, 651`, `(23), (27), A_1, B_1, B_3`)**:
For `δ₁ = 1/2, δ₂ = 1/2, T = 1` the printed `constB1Paper` is strictly smaller than `constB1`; for
`δ₁ = 10, δ₂ = 10, T = 1` (`CondC1 10 10`), the printed pointwise bound `(1 + 3δ₁ + 3δ₂) T /
((1 + δ₁)(1 + δ₂))` for `|G₀(t, τ)|` strictly fails at `(t, τ) = (0, 1)`; and for `β = 0` (`p = 1`),
`constB3Paper` is strictly smaller than `constB3`. -/
theorem erratum3_printed_constants_lt_exact :
    constB1Paper 1 (1 / 2) (1 / 2) < constB1 1 (1 / 2) (1 / 2) ∧
    (CondC1 10 10 ∧
      (1 + 3 * (10 : ℝ) + 3 * 10) * 1 / ((1 + 10) * (1 + 10)) <
        |greenZero 10 10 1 0 1|) ∧
    constB3Paper 1 0 0 < constB3 1 0 0 0 := by
  refine ⟨?_, ⟨condC1_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · rw [constB1Paper_def, constB1_def]; norm_num
  · rw [greenZero_of_le 10 10 1 (zero_le_one)]; norm_num
  · have hp0 : Fourier.samarskiiIonkinP 0 = 1 := by rw [Fourier.samarskiiIonkinP_def]; norm_num
    rw [constB3Paper_def, constB3_def, hp0]
    dsimp only
    have hrho : 0 < rhoBound 0 0 := rhoBound_pos (condC1_iff.mpr ⟨le_rfl, le_rfl, by norm_num⟩)
    have hs : 0 < 1 + 2 * rhoBound 0 0 * (0 + 0 + 0 * 0) := by positivity
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 * 1)]
    nlinarith [sq_pos_of_pos hs]

/-- **Erratum 3c (`line 611`, Eq. `(29)`)**: Because `(29)` omits `|2 p(β)|`, the printed norm
inequality `‖Φ₁,even(z)‖ ≤ constA3Paper + constB3Paper ‖a‖ ‖u‖` is false on `E_T^3` (here at
`T = 1, δ₁ = δ₂ = 0, β = -1999/2001`, where `|2 p(β)| = 4000`, `φ = ψ = f = 0`, `a ≡ 1`, and `u` is
supported on the first odd mode). -/
theorem erratum3_printed_even_norm_bound_false :
    let β : ℝ := -(1999 / 2001)
    ∃ (hc1 : CondC1 0 0) (hβ : β ≠ -1) (hφ : CondC2 β (fun _ ↦ 0))
      (hψ : CondC3 β (fun _ ↦ 0)) (hf : CondC4 1 β (fun _ _ ↦ 0)) (z : ET3Space 1),
      constA3Paper 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) +
        constB3Paper 1 0 0 * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ <
        ‖phiEvenModes zero_lt_one hc1 hβ hφ hψ hf z‖ := by
  intro β
  have hc1 : CondC1 0 0 := condC1_iff.mpr ⟨le_rfl, le_rfl, by norm_num⟩
  have hβ : β ≠ -1 := by dsimp only [β]; norm_num
  have h0_φ : CondC2 β (fun _ ↦ 0) :=
    CondC2.of_contDiff contDiff_const (by ring) (by rw [deriv_const']) (by simp)
  have h0_ψ : CondC3 β (fun _ ↦ 0) :=
    CondC3.of_contDiff contDiff_const (by ring) (by rw [deriv_const'])
  have h0_f : CondC4 1 β (fun _ _ ↦ 0) :=
    CondC4.of_contDiff zero_lt_one contDiff_const fun _ _ ↦ ⟨by ring, by rw [deriv_const']⟩
  let z : ET3Space 1 :=
    ET3Space.mk' (B2Space3.mk' 0 (unitOddModeSeq 1) 0) (ContinuousMap.const (Set.Icc 0 1) 1)
  refine ⟨hc1, hβ, h0_φ, h0_ψ, h0_f, z, ?_⟩
  have hA3 : constA3Paper 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
    have hz1 : l2NormUnit (iteratedDerivWithin 3 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1)) = 0 :=
      l2NormUnit_zero_on fun _ hx ↦ iteratedDerivWithin_zero_Icc 3 hx
    have hz2 : l2NormUnit (iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1)) = 0 :=
      l2NormUnit_zero_on fun _ hx ↦ iteratedDerivWithin_zero_Icc 2 hx
    have hzw1 : l2NormUnit (fun x ↦
          iteratedDerivWithin 3 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x *
            (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
          3 * Fourier.samarskiiIonkinP β *
            iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x) = 0 :=
      l2NormUnit_zero_on fun x hx ↦ by
        rw [iteratedDerivWithin_zero_Icc 3 hx, iteratedDerivWithin_zero_Icc 2 hx]; ring
    have hzw2 : l2NormUnit (fun x ↦
          iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x *
            (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
          2 * Fourier.samarskiiIonkinP β *
            derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) x) = 0 :=
      l2NormUnit_zero_on fun x hx ↦ by
        rw [iteratedDerivWithin_zero_Icc 2 hx, derivWithin_zero_Icc x]; ring
    have hzf1 : l2NormRect 1 (fun p' : ℝ × ℝ ↦
          iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) p'.1 *
            (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
          2 * Fourier.samarskiiIonkinP β *
            derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) p'.1) = 0 :=
      l2NormRect_zero_on fun p' hp' ↦ by
        rw [iteratedDerivWithin_zero_Icc 2 (mem_rectDomain.mp hp').1, derivWithin_zero_Icc]; ring
    have hzf2 : l2NormRect 1 (fun p' : ℝ × ℝ ↦
          iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) p'.1) = 0 :=
      l2NormRect_zero_on fun p' hp' ↦ iteratedDerivWithin_zero_Icc 2 (mem_rectDomain.mp hp').1
    rw [constA3Paper_def]; dsimp only
    rw [hz1, hz2, hzw1, hzw2, hzf1, hzf2]; ring
  have hnorm_a : ‖ET3Space.a z‖ = 1 := by
    dsimp only [z]; rw [ET3Space.a_mk']; exact norm_const_one_Icc zero_le_one
  have hnorm_u : ‖ET3Space.u z‖ = 1 := by
    dsimp only [z]
    rw [ET3Space.u_mk', B2Space3.norm_eq, B2Space3.zeroMode_mk', B2Space3.oddModes_mk',
      B2Space3.evenModes_mk', norm_zero, norm_zero, zero_add, add_zero,
      unitOddModeSeq_norm zero_le_one]
  have hB3_lt_6 : constB3Paper 1 0 0 < 6 := by
    rw [constB3Paper_def]
    have hsq : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hr : rhoBound 0 0 = 1 := by rw [rhoBound_def]; norm_num
    rw [hr]; nlinarith
  have hLHS_lt : constA3Paper 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) +
      constB3Paper 1 0 0 * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ < 6 := by
    rw [hA3, hnorm_a, hnorm_u]; linarith
  have hlam : Fourier.samarskiiIonkinFreq 1 = 2 * Real.pi := by
    rw [Fourier.samarskiiIonkinFreq_succ]; ring
  have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos 0
  have hlam_ne : Fourier.samarskiiIonkinFreq 1 ≠ 0 := hlam_pos.ne'
  have hp_val : Fourier.samarskiiIonkinP β = 2000 := by
    rw [Fourier.samarskiiIonkinP_def]; dsimp only [β]; norm_num
  have hgreen0 : ∀ t τ : ℝ, greenMode 0 0 1 0 t τ =
      (1 / Fourier.samarskiiIonkinFreq 1) *
        Real.sin (Fourier.samarskiiIonkinFreq 1 * max 0 (t - τ)) := by
    intro t τ
    by_cases hle : t ≤ τ
    · rw [greenMode_of_le 0 0 1 0 hle, max_eq_left (sub_nonpos.mpr hle)]
      simp
    · rw [greenMode_of_lt 0 0 1 0 (not_le.mp hle),
        max_eq_right (sub_nonneg.mpr (not_le.mp hle).le), Nat.zero_add]
      ring
  have hcont_green : ∀ t : ℝ, Continuous (fun τ ↦ greenMode 0 0 1 0 t τ) := fun t ↦
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.max (continuous_const.sub continuous_id))))).congr
      fun τ ↦ (hgreen0 t τ).symm
  have hForcing : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 1 τ =
        1 / Fourier.samarskiiIonkinFreq 1 ^ 3 := fun τ hτ ↦ by
    change modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β)
      (ET3Space.evalA z) (2 * 0 + 1) τ = 1 / Fourier.samarskiiIonkinFreq 1 ^ 3
    rw [modalForcing_def, ET3Space.evalA_of_mem_Icc z hτ,
      B2Space3.samarskiiIonkinCoeff_eval_odd _ hβ hτ 0, B2Space3.oddCoeff_apply]
    have hfa : Fourier.samarskiiIonkinCoeff β (fun _ ↦ (0 : ℝ)) (2 * 0 + 1) = 0 := by
      rw [Fourier.samarskiiIonkinCoeff_def]; simp
    have ha1 : ET3Space.a z ⟨τ, hτ⟩ = 1 := by dsimp only [z]; rw [ET3Space.a_mk']; rfl
    have hu1 : (B2Space3.oddModes (ET3Space.u z) 0) ⟨τ, hτ⟩ = 1 := by
      dsimp only [z]; rw [ET3Space.u_mk', B2Space3.oddModes_mk']; rfl
    rw [hfa, ha1, hu1, Nat.zero_add]; ring
  have hForcing2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 2 τ = 0 :=
    fun τ hτ ↦ by
      change modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β)
        (ET3Space.evalA z) (2 * 0 + 2) τ = 0
      rw [modalForcing_def, B2Space3.samarskiiIonkinCoeff_eval_even _ hβ hτ 0,
        B2Space3.evenCoeff_apply]
      have hfa : Fourier.samarskiiIonkinCoeff β (fun _ ↦ (0 : ℝ)) (2 * 0 + 2) = 0 := by
        rw [Fourier.samarskiiIonkinCoeff_def]; simp
      have hu2 : (B2Space3.evenModes (ET3Space.u z) 0) ⟨τ, hτ⟩ = 0 := by
        dsimp only [z]; rw [ET3Space.u_mk', B2Space3.evenModes_mk']; rfl
      rw [hfa, hu2]; ring
  have hodd_val : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ =
        (1 - Real.cos (Fourier.samarskiiIonkinFreq 1 * τ)) / Fourier.samarskiiIonkinFreq 1 ^ 5 :=
    fun τ hτ ↦ by
      have hc0 : Fourier.samarskiiIonkinCoeff β (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by
        rw [Fourier.samarskiiIonkinCoeff_def]; simp
      rw [oddModalRHS_def, Nat.mul_zero, Nat.zero_add, hc0]
      simp only [zero_mul, zero_div, add_zero, mul_zero, zero_add]
      have hint1 : IntervalIntegrable (fun ξ ↦ greenMode 0 0 1 0 τ ξ *
          modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 1 ξ)
          volume 0 τ :=
        (((hcont_green τ).continuousOn.mul
          (continuousOn_modalForcing_eval h0_f z 1)).mono
          (by rw [Set.uIcc_of_le hτ.1]; exact Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun ξ ↦ greenMode 0 0 1 0 τ ξ *
          modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 1 ξ)
          volume τ 1 :=
        (((hcont_green τ).continuousOn.mul
          (continuousOn_modalForcing_eval h0_f z 1)).mono
          (by rw [Set.uIcc_of_le hτ.2]; exact Set.Icc_subset_Icc_left hτ.1)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hright : ∫ ξ in τ..1, greenMode 0 0 1 0 τ ξ *
          modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 1 ξ =
          0 := by
        rw [intervalIntegral.integral_congr fun ξ hξ ↦ ?_, intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hτ.2] at hξ
        rw [greenMode_of_le 0 0 1 0 hξ.1]; ring
      have hleft : ∫ ξ in (0 : ℝ)..τ, greenMode 0 0 1 0 τ ξ *
          modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 1 ξ =
          (1 - Real.cos (Fourier.samarskiiIonkinFreq 1 * τ)) /
            Fourier.samarskiiIonkinFreq 1 ^ 5 := by
        have hcongr : Set.EqOn (fun ξ ↦ greenMode 0 0 1 0 τ ξ *
              modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 1 ξ)
            (fun ξ ↦ (1 / Fourier.samarskiiIonkinFreq 1 ^ 4) *
              Real.sin (Fourier.samarskiiIonkinFreq 1 * (τ - ξ))) (Set.uIcc 0 τ) := fun ξ hξ ↦ by
          dsimp only
          rw [Set.uIcc_of_le hτ.1] at hξ
          rw [hForcing ξ ⟨hξ.1, hξ.2.trans hτ.2⟩]
          rcases lt_or_eq_of_le hξ.2 with hlt | rfl
          · rw [greenMode_of_lt 0 0 1 0 hlt, Nat.zero_add]; ring
          · rw [greenMode_of_le 0 0 1 0 le_rfl]; simp
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
        have hftc : ∫ ξ in (0 : ℝ)..τ, Real.sin (Fourier.samarskiiIonkinFreq 1 * (τ - ξ)) =
            (1 - Real.cos (Fourier.samarskiiIonkinFreq 1 * τ)) / Fourier.samarskiiIonkinFreq 1 := by
          let F : ℝ → ℝ := fun ξ ↦
            Real.cos (Fourier.samarskiiIonkinFreq 1 * (τ - ξ)) / Fourier.samarskiiIonkinFreq 1
          have hderiv : ∀ ξ ∈ Set.uIcc 0 τ,
              HasDerivAt F (Real.sin (Fourier.samarskiiIonkinFreq 1 * (τ - ξ))) ξ := fun ξ _ ↦ by
            have hlin : HasDerivAt (fun s ↦ Fourier.samarskiiIonkinFreq 1 * (τ - s))
                (-Fourier.samarskiiIonkinFreq 1) ξ :=
              (((hasDerivAt_const ξ τ).sub (hasDerivAt_id ξ)).const_mul
                (Fourier.samarskiiIonkinFreq 1)).congr_deriv (by ring)
            exact (hlin.cos.div_const (Fourier.samarskiiIonkinFreq 1)).congr_deriv
              (by field_simp [hlam_ne])
          have hcont : Continuous (fun ξ ↦ Real.sin (Fourier.samarskiiIonkinFreq 1 * (τ - ξ))) := by
            fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)]
          dsimp only [F]; rw [sub_self, mul_zero, Real.cos_zero, sub_zero]; ring
        rw [hftc]; ring
      rw [hleft, hright, add_zero]
  have heven_half : evenModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 (1 / 2) =
      -(2 * 2000) / (Fourier.samarskiiIonkinFreq 1 ^ 5 * Real.pi) := by
    have h0 : Fourier.samarskiiIonkinCoeff β (fun _ : ℝ ↦ (0 : ℝ)) 2 = 0 := by
      rw [Fourier.samarskiiIonkinCoeff_def]; simp
    have hF_zero : ∫ τ in (0 : ℝ)..1, greenMode 0 0 1 0 (1 / 2) τ *
        modalForcing β (fun _ _ ↦ 0) (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 2 τ =
        0 := by
      rw [intervalIntegral.integral_congr fun τ hτ ↦ ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le zero_le_one] at hτ
      rw [hForcing2 τ hτ, mul_zero]
    rw [evenModalRHS_def, Nat.mul_zero, Nat.zero_add, h0, hF_zero]
    simp only [zero_mul, zero_div, add_zero, mul_zero, zero_sub]
    have hc_odd : ContinuousOn (fun τ ↦
        oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ) (Set.Icc 0 1) :=
      continuousOn_oddModalRHS zero_lt_one h0_f z 0
    have hint1 : IntervalIntegrable (fun τ ↦ greenMode 0 0 1 0 (1 / 2) τ *
        oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ) volume 0 (1 / 2) :=
      (((hcont_green (1 / 2)).continuousOn.mul hc_odd).mono
        (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun τ ↦ greenMode 0 0 1 0 (1 / 2) τ *
        oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ) volume (1 / 2) 1 :=
      (((hcont_green (1 / 2)).continuousOn.mul hc_odd).mono
        (by rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
            exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hright : ∫ τ in (1 / 2 : ℝ)..1, greenMode 0 0 1 0 (1 / 2) τ *
        oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ = 0 := by
      rw [intervalIntegral.integral_congr fun τ hτ ↦ ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hτ
      rw [greenMode_of_le 0 0 1 0 hτ.1]; ring
    have hleft : ∫ τ in (0 : ℝ)..(1 / 2), greenMode 0 0 1 0 (1 / 2) τ *
        oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ =
        1 / (Fourier.samarskiiIonkinFreq 1 ^ 6 * Real.pi) := by
      have hcongr : Set.EqOn (fun τ ↦ greenMode 0 0 1 0 (1 / 2) τ *
            oddModalRHS 1 0 0 β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
              (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ)
          (fun τ ↦ (1 / Fourier.samarskiiIonkinFreq 1 ^ 6) *
            (Real.sin (2 * Real.pi * τ) * (1 - Real.cos (2 * Real.pi * τ))))
          (Set.uIcc 0 (1 / 2)) := fun τ hτ ↦ by
        dsimp only
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hτ
        rw [hodd_val τ ⟨hτ.1, hτ.2.trans (by norm_num)⟩]
        have hsin_eq : Real.sin (Fourier.samarskiiIonkinFreq 1 * (1 / 2 - τ)) =
            Real.sin (2 * Real.pi * τ) := by
          rw [hlam, show 2 * Real.pi * (1 / 2 - τ) = Real.pi - 2 * Real.pi * τ by ring,
            Real.sin_pi_sub]
        rcases lt_or_eq_of_le hτ.2 with hlt | rfl
        · rw [greenMode_of_lt 0 0 1 0 hlt, Nat.zero_add, hsin_eq, hlam]; ring
        · rw [greenMode_of_le 0 0 1 0 le_rfl,
            show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
          ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have hftc : ∫ τ in (0 : ℝ)..(1 / 2),
          Real.sin (2 * Real.pi * τ) * (1 - Real.cos (2 * Real.pi * τ)) = 1 / Real.pi := by
        let F : ℝ → ℝ := fun τ ↦
          (1 - Real.cos (2 * Real.pi * τ)) * (1 - Real.cos (2 * Real.pi * τ)) / (4 * Real.pi)
        have hderiv : ∀ τ ∈ Set.uIcc 0 (1 / 2 : ℝ),
            HasDerivAt F (Real.sin (2 * Real.pi * τ) * (1 - Real.cos (2 * Real.pi * τ))) τ :=
          fun τ _ ↦ by
            have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) τ :=
              ((hasDerivAt_id τ).const_mul (2 * Real.pi)).congr_deriv (by ring)
            have h1sub : HasDerivAt (fun s ↦ 1 - Real.cos (2 * Real.pi * s))
                (2 * Real.pi * Real.sin (2 * Real.pi * τ)) τ :=
              ((hasDerivAt_const τ 1).sub hlin.cos).congr_deriv (by ring)
            exact ((h1sub.mul h1sub).div_const (4 * Real.pi)).congr_deriv
              (by field_simp [Real.pi_ne_zero]; ring)
        have hcont : Continuous
            (fun τ ↦ Real.sin (2 * Real.pi * τ) * (1 - Real.cos (2 * Real.pi * τ))) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        dsimp only [F]
        rw [mul_zero, Real.cos_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
        field_simp [Real.pi_ne_zero]; ring
      rw [hftc]; ring
    rw [hleft, hright, add_zero, hp_val]; field_simp [hlam_ne, Real.pi_ne_zero]
  have hnorm_phi : 6 ≤ ‖phiEvenModes zero_lt_one hc1 hβ h0_φ h0_ψ h0_f z‖ := by
    have h1 := ContinuousMap.norm_coe_le_norm
      (phiEvenModes zero_lt_one hc1 hβ h0_φ h0_ψ h0_f z 0) ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 : ‖phiEvenModes zero_lt_one hc1 hβ h0_φ h0_ψ h0_f z 0‖ ≤
        ‖phiEvenModes zero_lt_one hc1 hβ h0_φ h0_ψ h0_f z‖ :=
      lp.norm_apply_le_norm (by norm_num) _ 0
    rw [phiEvenModes_apply, heven_half, Nat.zero_add] at h1
    have hval : ‖Fourier.samarskiiIonkinFreq 1 ^ 3 *
        (-(2 * 2000) / (Fourier.samarskiiIonkinFreq 1 ^ 5 * Real.pi))‖ =
        1000 / Real.pi ^ 3 := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hlam_pos, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 * 2000),
        abs_of_pos (mul_pos (pow_pos hlam_pos 5) Real.pi_pos), hlam]
      field_simp [Real.pi_ne_zero]; ring
    rw [hval] at h1
    have hpi6 : 6 ≤ 1000 / Real.pi ^ 3 := by
      rw [le_div_iff₀ (pow_pos Real.pi_pos 3)]
      have hpi_lt := Real.pi_lt_four
      have hp2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
      have hp3 : Real.pi ^ 3 ≤ 64 := by nlinarith [Real.pi_pos]
      linarith
    linarith
  linarith

/-- **Erratum 4 (`lines 430, 437`, Eqs. `(21)–(22)`)**: The printed coefficient recovery formulas
carry `-(1/2)` in place of `+(1/2)` in front of the modal series, strictly disagreeing with
`coeffRecoveryRHS` and failing `(7)` on the concrete $C^2$ mode `u = (0, e₀, 0)` in `B_{2,1}^3`. -/
theorem erratum4_printed_coeffRecovery_counterexample :
    (let φ := Fourier.samarskiiIonkinPrimal 2 1
     coeffRecoveryRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
       (fun _ ↦ 0) 0 = -(1 / 2) * Fourier.samarskiiIonkinFreq 1 ^ 2 ∧
     coeffRecoveryRHSPaper 1 0 0 2 φ (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
       (fun _ ↦ 0) 0 = (1 / 2) * Fourier.samarskiiIonkinFreq 1 ^ 2) ∧
    (∃ u : B2Space3 1, u ≠ 0 ∧ ∀ h : ℝ → ℝ, h = (fun _ ↦ 1) →
      iteratedDerivWithin 2 h (Set.Icc 0 1) 0 -
          iteratedDerivWithin 2 (fun x ↦ B2Space3.eval u 2 x 0) (Set.Icc 0 1) (1 / 2) ≠
        (-(1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) *
          (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          B2Space3.oddCoeff u k ⟨0, le_rfl, zero_le_one⟩) * h 0 + 0) := by
  have hβ : (2 : ℝ) ≠ -1 := by norm_num
  constructor
  · intro φ
    have hodd : ∀ k : ℕ, oddModalRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 0) k 0 = if k = 0 then 1 else 0 := fun k ↦ by
      rw [oddModalRHS_def]
      have hψk : Fourier.samarskiiIonkinCoeff 2 (fun _ : ℝ ↦ (0 : ℝ)) (2 * k + 1) = 0 := by
        rw [Fourier.samarskiiIonkinCoeff_def]; simp
      have hFk : ∀ τ, modalForcing 2 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
          (2 * k + 1) τ = 0 := fun τ ↦ by
        rw [modalForcing_def, Fourier.samarskiiIonkinCoeff_def]; simp
      have hφk : Fourier.samarskiiIonkinCoeff 2 φ (2 * k + 1) = if k = 0 then 1 else 0 := by
        have hc := Fourier.samarskiiIonkinCoeff_samarskiiIonkinPrimal hβ 1 (2 * k + 1)
        change Fourier.samarskiiIonkinCoeff 2 φ (2 * k + 1) = _ at hc
        rw [hc]; split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      rw [hφk, hψk]
      simp only [zero_div, zero_mul, add_zero, hFk, mul_zero, intervalIntegral.integral_zero]
      rw [rhoMode_def]
      split_ifs with hk
      · subst hk; simp
      · simp
    have hsum : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) k 0) =
        -(Fourier.samarskiiIonkinFreq 1 ^ 2) := by
      have heq : (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
            oddModalRHS 1 0 0 2 φ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) k 0) =
          fun k : ℕ ↦ if k = 0 then -(Fourier.samarskiiIonkinFreq 1 ^ 2) else 0 :=
        funext fun k ↦ by rw [hodd k]; split_ifs with hk <;> [subst hk; skip] <;> simp
      rw [heq]; simp
    have hh2 : iteratedDerivWithin 2 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) contDiffAt_const
        ⟨le_rfl, zero_le_one⟩]
      simp [iteratedDeriv_const]
    constructor
    · rw [coeffRecoveryRHS_def, hh2, hsum]; norm_num
    · rw [coeffRecoveryRHSPaper_def, hh2, hsum]; norm_num
  · refine ⟨B2Space3.mk' 0 (unitOddModeSeq 1) 0, fun h0 ↦ ?_, fun h hh ↦ ?_⟩
    · have hnorm := congrArg norm h0
      rw [B2Space3.norm_eq, B2Space3.zeroMode_mk', B2Space3.oddModes_mk', B2Space3.evenModes_mk',
        norm_zero, norm_zero, zero_add, add_zero, unitOddModeSeq_norm zero_le_one,
        norm_zero] at hnorm
      norm_num at hnorm
    · subst hh
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have hh2 : iteratedDerivWithin 2 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) contDiffAt_const
          h0_mem]
        simp [iteratedDeriv_const]
      have hsum : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
            B2Space3.oddCoeff (B2Space3.mk' 0 (unitOddModeSeq 1) 0) k ⟨0, h0_mem⟩) =
          -(1 / Fourier.samarskiiIonkinFreq 1) := by
        have heq : (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
              B2Space3.oddCoeff (B2Space3.mk' 0 (unitOddModeSeq 1) 0) k ⟨0, h0_mem⟩) =
            fun k : ℕ ↦ if k = 0 then -(1 / Fourier.samarskiiIonkinFreq 1) else 0 :=
          funext fun k ↦ by
            rw [B2Space3.oddCoeff_apply, B2Space3.oddModes_mk']
            by_cases hk : k = 0
            · subst hk
              have hu0 : (unitOddModeSeq 1) 0 ⟨0, h0_mem⟩ = 1 := rfl
              rw [hu0]; simp only [↓reduceIte]
              have hne := (Fourier.samarskiiIonkinFreq_succ_pos 0).ne'
              field_simp [hne]; ring
            · have hcoe : (unitOddModeSeq 1 : ℕ → TimeCont 1) k =
                  if k = 0 then ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1 else 0 := rfl
              simp [hcoe, hk]
        rw [heq]; simp
      rw [hh2, B2Space3.iteratedDerivWithin_two_eval_half _ hβ h0_mem, hsum]
      have hne := (Fourier.samarskiiIonkinFreq_succ_pos 0).ne'
      intro heq
      have hnz : 1 / Fourier.samarskiiIonkinFreq 1 = 0 := by linarith
      exact one_div_ne_zero hne hnz

/-- **Erratum 5 (`lines 690, 735`, Theorems 2 and 3)**: Omitting `A(T) + 1 ≤ R` allows
`0 ≤ R ≤ A(T) + 2` (here `R = 0`) even when all hypotheses of Theorems 2 and 3 hold (`0 < T`,
`C₁`–`C₅`, `β ≠ ±1`, compatibility, `(33)`, and Theorem 3's equivalence smallness bound), yet
`Metric.closedBall (0 : ET3Space T) R = {0}` contains neither an `IsAuxiliarySolution` nor an
`IsClassicalSolution` when `φ = X₁ ≠ 0`. -/
theorem erratum5_small_radius_no_solution :
    ∃ (T δ₁ δ₂ β R : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      0 < T ∧ CondC1 δ₁ δ₂ ∧ β ≠ -1 ∧ β ≠ 1 ∧ CondC2 β φ ∧ CondC3 β ψ ∧
      CondC4 T β f ∧ CondC5 T h ∧ CompatibilityConditions T δ₁ δ₂ φ ψ h f ∧
      constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1 ∧
      (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 * (constA T δ₁ δ₂ β φ ψ h f + 2) /
        (2 * (1 + δ₁) * (1 + δ₂)) < 1 ∧
      0 ≤ R ∧ R ≤ constA T δ₁ δ₂ β φ ψ h f + 2 ∧
      (¬ ∃ z ∈ Metric.closedBall (0 : ET3Space T) R,
        IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z)) ∧
      (¬ ∃ z ∈ Metric.closedBall (0 : ET3Space T) R,
        IsClassicalSolution T δ₁ δ₂ β φ ψ h f
          (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z)) := by
  let δ₁ : ℝ := 1 / 4
  let δ₂ : ℝ := 1 / 4
  let β : ℝ := 2
  let φ : ℝ → ℝ := Fourier.samarskiiIonkinPrimal 2 1
  let ψ : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun _ ↦ -(2 / 5)
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hc1 : CondC1 δ₁ δ₂ := condC1_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hβ : β ≠ -1 := by norm_num
  have hβ1 : β ≠ 1 := by norm_num
  have hφ : CondC2 β φ := by simpa only [one_mul] using condC2_of_smul_primal1 1
  have hψ : CondC3 β ψ := CondC3.of_contDiff contDiff_const (by ring) (by rw [deriv_const'])
  have hf₁ : CondC4 1 β f :=
    CondC4.of_contDiff zero_lt_one contDiff_const fun _ _ ↦ ⟨by ring, by rw [deriv_const']⟩
  have hh₁ : CondC5 1 h := CondC5.of_contDiff contDiff_const fun _ _ ↦ by norm_num
  obtain ⟨T, hT_mem, hrem⟩ :=
    remark1_small_time zero_lt_one hc1 hf₁ hh₁ (φ := φ) (ψ := ψ)
  obtain ⟨hT, -⟩ := hT_mem
  obtain ⟨hf, hh, hsmall, hcompat_small⟩ := hrem T ⟨hT, le_rfl⟩
  have hhalf := Fourier.samarskiiIonkinPrimal_two_mul_add_one_half hβ 0
  change Fourier.samarskiiIonkinPrimal 2 1 (1 / 2) = (1 / 2) * (-1 : ℝ) ^ (0 + 1) at hhalf
  norm_num at hhalf
  have hcompat : CompatibilityConditions T δ₁ δ₂ φ ψ h f := by
    rw [compatibilityConditions_iff]
    refine ⟨fun _ _ ↦ by simp [f], Fourier.integral_samarskiiIonkinPrimal_succ 2 0,
      by simp [ψ], ?_, ?_⟩
    · change -(2 / 5 : ℝ) + (1 / 4) * -(2 / 5) = φ (1 / 2)
      dsimp only [φ]; rw [hhalf]; norm_num
    · have hh_d : ∀ t ∈ Set.Icc (0 : ℝ) T, derivWithin h (Set.Icc 0 T) t = 0 := fun t ht ↦
        (hasDerivAt_const t (-(2 / 5 : ℝ))).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hT t ht)
      rw [hh_d 0 ⟨le_rfl, hT.le⟩, hh_d T ⟨hT.le, le_rfl⟩]
      dsimp only [ψ]; ring
  have hno_aux : ¬ ∃ z ∈ Metric.closedBall (0 : ET3Space T) 0,
      IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) := by
    rintro ⟨z, hz, haux⟩
    have hz0 : z = 0 := (ET3Space.mem_closedBall_zero_iff z 0).mp hz |> norm_le_zero_iff.mp
    subst hz0
    have hinit :=
      ((isAuxiliarySolution_iff.mp haux).2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩).1
    have h0_eval : ∀ t, B2Space3.eval (ET3Space.u (0 : ET3Space T)) 2 (1 / 2) t = 0 := fun t ↦ by
      rw [B2Space3.eval_def, ET3Space.zero_u]
      split_ifs with ht
      · have hm : ∀ k : ℕ, B2Space3.modeTerm (0 : B2Space3 T) 2 (1 / 2) ⟨t, ht⟩ k = 0 :=
          fun k ↦ by simp [B2Space3.modeTerm_def]
        rw [tsum_congr hm]; simp
      · rfl
    rw [h0_eval 0, h0_eval T] at hinit
    change 0 + δ₁ * 0 = φ (1 / 2) at hinit
    dsimp only [φ] at hinit
    linarith [hhalf]
  have hno_cls : ¬ ∃ z ∈ Metric.closedBall (0 : ET3Space T) 0,
      IsClassicalSolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) := by
    rintro ⟨z, hz, hcls⟩
    exact hno_aux ⟨z, hz,
      auxiliarySolution_of_classicalSolution hT (condC4_iff.mp hf).1 hcompat hcls⟩
  exact ⟨T, δ₁, δ₂, β, 0, φ, ψ, h, f, hT, hc1, hβ, hβ1, hφ, hψ, hf, hh, hcompat, hsmall,
    hcompat_small, le_rfl, by linarith [constA_nonneg hT.le hc1 β φ ψ h f], hno_aux, hno_cls⟩

end Papers.arxiv_2110_15578
