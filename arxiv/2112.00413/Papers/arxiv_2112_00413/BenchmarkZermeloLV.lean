module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.ControlReformulation
public import Papers.arxiv_2112_00413.SmoothingAndRK4
public import PaperLib.Analysis.ODE.LotkaVolterra

import Papers.arxiv_2112_00413.BenchmarkOscillator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 4.2–4.4 Zermelo and Lotka–Volterra Benchmark Problems

Formalization of the remaining three Section 4 optimal control problems from Bouchet, Audet, and
Bourdin (`arXiv:2112.00413v1`):

1. **First Zermelo Problem**: `zermelo1Bolza` parameterized over arbitrary
   river stream `s`, pointwise river-strip equivalence on `[0, T]`, width-10 parking-lot plateaus,
   general uncontrolled shore-infeasibility under upper-half repelling `s_2 ≤ 0`, qualitative
   repelling stream witness (`zermeloRepellingStream`) in continuous and discrete RK4, and
   `zermelo1Discrete`.
2. **Second Zermelo Problem**: `zermelo2Bolza` on `Ω = {T / 2, T}`,
   zero-plateau locus characterizations for targets `A, B`, and `zermelo2Discrete` showing that
   `R^{\{N/2, N\}}` satisfies `Ω ⊆ Λ` whereas `R^{\{N\}}` violates it.
3. **Lotka–Volterra Stabilization**: `lotkaVolterraBolza`, AC-to-ODE
   uniqueness and periodicity of the uncontrolled trajectory via
   `ODE.exists_pos_periodic_lotkaVolterra`, equilibrium invariance of `rk4Discretize`, and the
   subproblem gluing theorem explaining why `S(0, X₀, N, X_N)` is always mathematically feasible at
   any feasible `R^{\{N/2, N\}}` endpoint.

## Main declarations

- **First Zermelo**: `zermelo1Bolza`, `zermelo1Bolza_isAdmissible_iff`,
  `zermelo1_plateaus_eq`, `zermelo1_uncontrolled_infeasible_of_upper_repel`,
  `zermeloRepellingStream`, `zermelo1_repellingStream_continuous_witness`, `zermelo1Discrete`,
  `zermelo1_repellingStream_rk4_uncontrolled_infeasible`.
- **Second Zermelo**: `zermelo2TargetA`, `zermelo2WeightAlpha`,
  `zermelo2TargetB`, `zermelo2WeightBeta`, `zermelo2Bolza`, `zermelo2_zero_plateau_A_locus`,
  `zermelo2_zero_plateau_B_locus`, `zermelo2Discrete`, `zermelo2Discrete_midFinal_covers`,
  `zermelo2Discrete_finalState_fails_hOmega`.
- **Lotka–Volterra**: `lvInitX₀`, `lvEqXBar`,
  `lotkaVolterraBolza`, `lotkaVolterraBolza_dynamics_zero_eq`,
  `lotkaVolterra_uncontrolled_periodic`, `lotkaVolterra_uncontrolled_paper_witness`,
  `lotkaVolterraDiscrete`, `lotkaVolterraDiscrete_equilibrium_invariant`,
  `isSubproblemFeasible_glue_midFinal`, `lotkaVolterraDiscrete_subproblem_glue`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 4.2 (lines 1017–1075): `zermelo1Bolza`,
  `zermelo1Bolza_isAdmissible_iff`, `zermelo1_plateaus_eq`,
  `zermelo1_uncontrolled_infeasible_of_upper_repel`, `zermeloRepellingStream`,
  `zermelo1_repellingStream_continuous_witness`, `zermelo1Discrete`,
  `zermelo1_repellingStream_rk4_uncontrolled_infeasible`.
- Section 4.3 (lines 1084–1123): `zermelo2Bolza`,
  `zermelo2_zero_plateau_A_locus`, `zermelo2_zero_plateau_B_locus`, `zermelo2Discrete`,
  `zermelo2Discrete_midFinal_covers`, `zermelo2Discrete_finalState_fails_hOmega`.
- Section 4.4 (lines 1137–1217): `lotkaVolterraBolza`,
  `lotkaVolterraBolza_dynamics_zero_eq`, `lotkaVolterra_uncontrolled_periodic`,
  `lotkaVolterra_uncontrolled_paper_witness`, `lotkaVolterraDiscrete`,
  `lotkaVolterraDiscrete_equilibrium_invariant`, `isSubproblemFeasible_glue_midFinal`,
  `lotkaVolterraDiscrete_subproblem_glue`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00413

open Filter MeasureTheory Set
open scoped BigOperators

private lemma ac_coord_zlv {n : ℕ} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : AbsolutelyContinuousOnInterval x 0 T) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 T := by
  have hlip : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm, one_mul] using PiLp.norm_apply_le (w₁ - w₂) i
  exact hlip.comp_absolutelyContinuousOnInterval hx

/-! ### 1. First Zermelo Problem -/

section Zermelo1

/-- Continuous-time first Zermelo problem `(\mathcal{Z}_1)` parameterized over horizon `T`, river
width `yMax`, and river stream field `s : ℝ² → ℝ²`. -/
@[expose] noncomputable def zermelo1Bolza (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    BolzaControlProblem 2 2 {T} 4 2 where
  horizon := T
  x₀ := 0
  mayer xAt :=
    -(Int.floor ((xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩) 0 / 10) : ℝ)
  lagrange _ _ u := (1 / T) * u 0
  dynamics _ x u := WithLp.toLp 2
    ![s x 0 + u 0 * Real.cos (u 1), s x 1 + u 0 * Real.sin (u 1)]
  pathCon _ x u := WithLp.toLp 2 ![-x 1, x 1 - yMax, -u 0, u 0 - 1]
  termCon x := WithLp.toLp 2 ![x 1 - yMax, yMax - x 1]

theorem zermelo1Bolza_def (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    zermelo1Bolza T yMax s =
      { horizon := T
        x₀ := 0
        mayer := fun xAt ↦ -(Int.floor
          ((xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩) 0 / 10) : ℝ)
        lagrange := fun _ _ u ↦ (1 / T) * u 0
        dynamics := fun _ x u ↦ WithLp.toLp 2
          ![s x 0 + u 0 * Real.cos (u 1), s x 1 + u 0 * Real.sin (u 1)]
        pathCon := fun _ x u ↦ WithLp.toLp 2 ![-x 1, x 1 - yMax, -u 0, u 0 - 1]
        termCon := fun x ↦ WithLp.toLp 2 ![x 1 - yMax, yMax - x 1] } := rfl

@[simp, grind =] theorem zermelo1Bolza_horizon (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (zermelo1Bolza T yMax s).horizon = T := rfl

@[simp, grind =] theorem zermelo1Bolza_x₀ (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (zermelo1Bolza T yMax s).x₀ = 0 := rfl

@[simp, grind =] theorem zermelo1Bolza_dynamics (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    (zermelo1Bolza T yMax s).dynamics t x u = WithLp.toLp 2
      ![s x 0 + u 0 * Real.cos (u 1), s x 1 + u 0 * Real.sin (u 1)] := rfl

@[simp, grind =] theorem zermelo1Bolza_pathCon (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    (zermelo1Bolza T yMax s).pathCon t x u =
      WithLp.toLp 2 ![-x 1, x 1 - yMax, -u 0, u 0 - 1] := rfl

@[simp, grind =] theorem zermelo1Bolza_termCon (T yMax : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (zermelo1Bolza T yMax s).termCon x = WithLp.toLp 2 ![x 1 - yMax, yMax - x 1] := rfl

/-- Exact equivalence between `zermelo1Bolza` admissibility and pointwise river-strip confinement
`∀ t ∈ [0, T], 0 ≤ X t 1 ≤ yMax`, terminal shore equality `X T 1 = yMax`, and a.e. ODE / control
bounds (`0 < T`). -/
theorem zermelo1Bolza_isAdmissible_iff {T yMax : ℝ} (hT : 0 < T)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X U : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (zermelo1Bolza T yMax s).IsAdmissible X U ↔
      AbsolutelyContinuousOnInterval X 0 T ∧
      MeasureTheory.MemLp U ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
        HasDerivAt X ((zermelo1Bolza T yMax s).dynamics t (X t) (U t)) t) ∧
      X 0 = 0 ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ X t 1 ∧ X t 1 ≤ yMax) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), 0 ≤ U t 0 ∧ U t 0 ≤ 1) ∧
      X T 1 = yMax := by
  rw [BolzaControlProblem.isAdmissible_iff, zermelo1Bolza_horizon, zermelo1Bolza_x₀]
  refine and_congr_right fun hAC ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hX_cont : ContinuousOn X (Set.Icc 0 T) := Set.uIcc_of_le hT.le ▸ hAC.continuousOn
  have hpath : (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
        ∀ i : Fin 4, (zermelo1Bolza T yMax s).pathCon t (X t) (U t) i ≤ 0) ↔
      (∀ t ∈ Set.Icc 0 T, 0 ≤ X t 1 ∧ X t 1 ≤ yMax) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), 0 ≤ U t 0 ∧ U t 0 ≤ 1) := by
    have hcont1 : ContinuousOn (fun t ↦ -X t 1) (Set.Icc 0 T) :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hX_cont).neg
    have hcont2 : ContinuousOn (fun t ↦ X t 1 - yMax) (Set.Icc 0 T) :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hX_cont).sub
        continuousOn_const
    simp_rw [Fin.forall_fin_succ, zermelo1Bolza_pathCon]
    rw [eventually_and, eventually_and, eventually_and]
    simp only [IsEmpty.forall_iff, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [ae_Icc_nonpos_iff_forall_Icc hT hcont1, ae_Icc_nonpos_iff_forall_Icc hT hcont2]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨fun t ht ↦ ⟨by linarith [h0 t ht], by linarith [h1 t ht]⟩, ?_⟩
      filter_upwards [h2, h3] with t ht2 ht3
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hstrip, hu⟩
      refine ⟨fun t ht ↦ by linarith [(hstrip t ht).1], fun t ht ↦ by linarith [(hstrip t ht).2],
        ?_, ?_⟩
      · filter_upwards [hu] with t ht; linarith
      · filter_upwards [hu] with t ht; linarith
  have hterm : (∀ j : Fin 2, (zermelo1Bolza T yMax s).termCon (X T) j ≤ 0) ↔ X T 1 = yMax := by
    rw [Fin.forall_fin_two]
    simp only [zermelo1Bolza_termCon, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h
    · linarith
    · exact ⟨by linarith, by linarith⟩
  rw [hpath, hterm, and_assoc]

/-- Width-10 parking-lot plateaus of the first Zermelo Mayer cost `-⌊x(T) / 10⌋`: for `q : ℤ`,
`-⌊p 0 / 10⌋ = -(q : ℝ)` iff `10 * q ≤ p 0 ∧ p 0 < 10 * (q + 1)`. -/
theorem zermelo1_plateaus_eq (q : ℤ) :
    plateaus (fun p : EuclideanSpace ℝ (Fin 2) ↦ -(Int.floor (p 0 / 10) : ℝ)) (-(q : ℝ)) =
      {p | 10 * (q : ℝ) ≤ p 0 ∧ p 0 < 10 * ((q : ℝ) + 1)} := by
  ext p
  rw [mem_plateaus_iff, Set.mem_ofPred_eq, neg_inj, Int.cast_inj, Int.floor_eq_iff,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 10), div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- General continuous shore-infeasibility theorem for `(Z_1)`: for any `0 < T`, `0 < yMax`, and
any stream `s` with nonpositive vertical drift on the upper half of the river
(`∀ p, yMax / 2 ≤ p 1 → s p 1 ≤ 0`), no uncontrolled trajectory (`U = 0`) is admissible. -/
theorem zermelo1_uncontrolled_infeasible_of_upper_repel {T yMax : ℝ} (hT : 0 < T)
    (hyMax : 0 < yMax) (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hs : ∀ p : EuclideanSpace ℝ (Fin 2), yMax / 2 ≤ p 1 → s p 1 ≤ 0)
    (X : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ¬ (zermelo1Bolza T yMax s).IsAdmissible X 0 := by
  intro hAdm
  rw [zermelo1Bolza_isAdmissible_iff hT] at hAdm
  rcases hAdm with ⟨hX_ac, _, hderiv, hX0, _, _, hXT⟩
  let y : ℝ → ℝ := fun t ↦ X t 1
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T := ac_coord_zlv hX_ac 1
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := Set.uIcc_of_le hT.le ▸ hy_ac.continuousOn
  let S : Set ℝ := Set.Icc 0 T ∩ y ⁻¹' Set.Iic (yMax / 2)
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT.le⟩, by simp [y, hX0]; linarith⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ Set.Icc 0 T :=
    ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have htStar_in_S : tStar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have htStar_le_half : y tStar ≤ yMax / 2 := htStar_in_S.2
  have htStar_lt_T : tStar < T := by
    refine lt_of_le_of_ne htStar_mem.2 fun heq ↦ ?_
    have hyT : y T = yMax := hXT
    rw [← heq] at hyT
    linarith
  have hge_half : ∀ t ∈ Set.Icc tStar T, yMax / 2 ≤ y t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with ht_eq | hlt
    · by_contra hlt_half; push Not at hlt_half
      rw [← ht_eq] at hlt_half
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hy_cont tStar htStar_mem) (yMax / 2 - y tStar)
          (by linarith)
      let t1 : ℝ := min T (tStar + δ / 2)
      have ht1_mem : t1 ∈ Set.Icc 0 T :=
        ⟨htStar_mem.1.trans (le_min htStar_lt_T.le (by linarith)), min_le_left _ _⟩
      have ht1_dist : dist t1 tStar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min htStar_lt_T (by linarith)))]
        linarith [min_le_right T (tStar + δ / 2)]
      have ht1_y := hball ht1_mem ht1_dist
      rw [Real.dist_eq, abs_lt] at ht1_y
      have ht1_S : t1 ∈ S := ⟨ht1_mem, by change y t1 ≤ yMax / 2; linarith⟩
      have hle := le_csSup hS_bdd ht1_S
      linarith [lt_min htStar_lt_T (by linarith : tStar < tStar + δ / 2)]
    · by_contra hlt_half; push Not at hlt_half
      have ht_S : t ∈ S := ⟨⟨htStar_mem.1.trans hlt.le, ht.2⟩, hlt_half.le⟩
      exact absurd (le_csSup hS_bdd ht_S) (not_le.mpr hlt)
  have hsub : Set.uIcc tStar T ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le htStar_lt_T.le, Set.uIcc_of_le hT.le]
    exact fun t ht ↦ ⟨htStar_mem.1.trans ht.1, ht.2⟩
  have hftc := (hy_ac.mono hsub).integral_deriv_eq_sub
  have hae_nonpos : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc tStar T), deriv y t ≤ 0 := by
    have hIcc_sub : Set.Icc tStar T ⊆ Set.Icc 0 T := fun t ht ↦ ⟨htStar_mem.1.trans ht.1, ht.2⟩
    have hderiv_sub : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc tStar T),
        HasDerivAt X ((zermelo1Bolza T yMax s).dynamics t (X t) 0) t :=
      ae_mono (Measure.restrict_mono hIcc_sub le_rfl) hderiv
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv_sub ⊢
    filter_upwards [hderiv_sub] with t ht htmem
    have hproj := ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (ht htmem)).deriv
    change deriv y t = ((zermelo1Bolza T yMax s).dynamics t (X t) 0) 1 at hproj
    simp only [zermelo1Bolza_dynamics] at hproj
    rw [hproj]
    have hzero : (s (X t) 1 + (0 : EuclideanSpace ℝ (Fin 2)) 0 * Real.sin
        ((0 : EuclideanSpace ℝ (Fin 2)) 1)) = s (X t) 1 := by simp
    change s (X t) 1 + (0 : EuclideanSpace ℝ (Fin 2)) 0 * Real.sin
        ((0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 0
    rw [hzero]
    exact hs (X t) (hge_half t htmem)
  have hint_nonpos : (∫ t in tStar..T, deriv y t) ≤ 0 := by
    have hInt : IntervalIntegrable (deriv y) MeasureTheory.volume tStar T :=
      (hy_ac.mono hsub).intervalIntegrable_deriv
    calc (∫ t in tStar..T, deriv y t)
        ≤ ∫ _ in tStar..T, (0 : ℝ) :=
          intervalIntegral.integral_mono_ae_restrict htStar_lt_T.le hInt intervalIntegrable_const
            hae_nonpos
      _ = 0 := intervalIntegral.integral_zero
  have hy_diff : y T - y tStar ≤ 0 := hftc ▸ hint_nonpos
  have hyT : y T = yMax := hXT
  linarith

/-- Explicit qualitative shore-repelling stream field `s(x, y) = (-2, (yMax / 2 - y) / 10)`
(`s_1 < -1` exceeds motor power `u ≤ 1` in the channel while `s_2` repels from both shores toward
`yMax / 2`). -/
@[expose] noncomputable def zermeloRepellingStream (yMax : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2, (yMax / 2 - p 1) / 10]

@[simp, grind =] theorem zermeloRepellingStream_apply (yMax : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zermeloRepellingStream yMax p = WithLp.toLp 2 ![-2, (yMax / 2 - p 1) / 10] := rfl

/-- On `zermelo1Bolza 40 6 (zermeloRepellingStream 6)`, the uncontrolled trajectory is continuous
infeasible (`¬ IsAdmissible X 0` for all `X`), while a constant upward motor control `(u_c, π/2)`
is admissible (`IsAdmissible`). -/
theorem zermelo1_repellingStream_continuous_witness :
    let P := zermelo1Bolza 40 6 (zermeloRepellingStream 6)
    (∀ X, ¬ P.IsAdmissible X 0) ∧ ∃ X U, P.IsAdmissible X U := by
  dsimp only
  let P := zermelo1Bolza 40 6 (zermeloRepellingStream 6)
  have hinfeas : ∀ X, ¬ P.IsAdmissible X 0 :=
    zermelo1_uncontrolled_infeasible_of_upper_repel (by norm_num) (by norm_num)
      (zermeloRepellingStream 6) fun p hp ↦ by simp [zermeloRepellingStream_apply]; linarith
  refine ⟨hinfeas, ?_⟩
  let denom : ℝ := 1 - Real.exp (-4)
  have hexp4_lt : Real.exp (-4 : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h4 : (2 : ℝ) ^ 4 < Real.exp (4 : ℝ) := by
      calc (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h2 (by positivity) (by decide)
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)
  have hexp4_pos : 0 < Real.exp (-4 : ℝ) := Real.exp_pos _
  have hdenom_pos : 1 / 2 < denom := by dsimp only [denom]; linarith
  let u0 : ℝ := (6 / denom - 3) / 10
  have hu0_bounds : 0 ≤ u0 ∧ u0 ≤ 1 := by
    dsimp only [u0]
    have h1 : (6 : ℝ) / denom < 12 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have h2 : (6 : ℝ) < 6 / denom := (lt_div_iff₀ (by linarith)).mpr (by
      have : denom < 1 := by dsimp only [denom]; linarith
      nlinarith)
    constructor <;> linarith
  let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
    ![-2 * t, (3 + 10 * u0) * (1 - Real.exp (-t / 10))]
  let U : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![u0, Real.pi / 2]
  refine ⟨X, U, ?_⟩
  rw [zermelo1Bolza_isAdmissible_iff (by norm_num)]
  have hcd : ContDiff ℝ 1 X := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.mul contDiff_id
    · exact contDiff_const.mul (contDiff_const.sub ((contDiff_id.neg.div_const 10).exp))
  refine ⟨hcd.contDiffOn.absolutelyContinuousOnInterval, MeasureTheory.memLp_top_const _,
    ae_of_all _ fun t ↦ ?_, by ext i; fin_cases i <;> simp [X], fun t ht ↦ ?_,
    ae_of_all _ fun _ ↦ hu0_bounds, ?_⟩
  · have hd0 : HasDerivAt (fun s ↦ (-2 : ℝ) * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have hd1 : HasDerivAt (fun s ↦ (3 + 10 * u0) * (1 - Real.exp (-s / 10)))
        ((3 - (3 + 10 * u0) * (1 - Real.exp (-t / 10))) / 10 + u0) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-s / 10))
          (Real.exp (-t / 10) * (-1 / 10)) t :=
        ((hasDerivAt_id' t).neg.div_const 10).exp.congr_deriv (by simp)
      exact ((hexp.const_sub 1).const_mul (3 + 10 * u0)).congr_deriv (by ring)
    have hsum : X = fun s ↦ (-2 * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((3 + 10 * u0) * (1 - Real.exp (-s / 10))) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s; ext i; fin_cases i <;> simp [X, EuclideanSpace.single]
    have hdyn : P.dynamics t (X t) (U t) =
        (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((3 - (3 + 10 * u0) * (1 - Real.exp (-t / 10))) / 10 + u0) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [P, X, U, zermeloRepellingStream_apply, EuclideanSpace.single]
      ring
    rw [hdyn, hsum]
    exact (hd0.smul_const _).add (hd1.smul_const _)
  · have hexp_le : Real.exp (-t / 10) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hexp_ge : Real.exp (-4) ≤ Real.exp (-t / 10) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have hy_eq : X t 1 = 6 * ((1 - Real.exp (-t / 10)) / denom) := by
      simp only [X, Matrix.cons_val_one, Matrix.cons_val_fin_one, u0]
      rw [show (3 + 10 * ((6 / denom - 3) / 10)) = 6 / denom by ring]
      ring
    have hfrac_nn : 0 ≤ (1 - Real.exp (-t / 10)) / denom :=
      div_nonneg (by linarith) (by linarith)
    have hfrac_le : (1 - Real.exp (-t / 10)) / denom ≤ 1 :=
      (div_le_one (by linarith)).mpr (by dsimp only [denom]; linarith)
    rw [hy_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [X, Matrix.cons_val_one, Matrix.cons_val_fin_one, u0,
      show (-40 : ℝ) / 10 = -4 by norm_num]
    rw [show (3 + 10 * ((6 / denom - 3) / 10)) = 6 / denom by ring]
    change (6 / denom) * denom = 6
    exact div_mul_cancel₀ 6 (by linarith : denom ≠ 0)

/-- Discrete RK4 + left-rectangle first Zermelo problem on `N` steps (`Ω = {N}`). -/
noncomputable def zermelo1Discrete (N : ℕ) (hN : 0 < N) (T yMax : ℝ) (hT : 0 < T)
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    DiscreteControlProblem 2 2 N {N} (fun _ ↦ 4) 2 :=
  let P := zermelo1Bolza T yMax s
  let mayerDisc := rk4MayerFromCont P N {N} hT hN fun t ht ↦
    ⟨N, Finset.mem_singleton_self N, by
      obtain rfl := Finset.mem_singleton.mp ht
      simp only [P, zermelo1Bolza_horizon]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')⟩
  rk4Discretize P N {N} mayerDisc

private lemma zermelo1_repellingStream_rk4_aux (hN : 0 < 400) (hT : 0 < (40 : ℝ)) :
    let Pd := zermelo1Discrete 400 hN 40 6 hT (zermeloRepellingStream 6)
    Pd.uncontrolledTraj 400 1 < 3 ∧
      (∀ k ≤ 400, Pd.stateAt (Pd.reducedXVec 0) k = Pd.uncontrolledTraj k) ∧
      ¬ Pd.IsFeasible (Pd.reducedXVec 0) 0 ∧
      ∀ xVec, ¬ Pd.IsFeasible xVec 0 := by
  dsimp only
  let P := zermelo1Bolza 40 6 (zermeloRepellingStream 6)
  set Pd := zermelo1Discrete 400 hN 40 6 hT (zermeloRepellingStream 6)
  let ρ : ℝ := rk4StabilityPoly (-1 / 100 : ℝ)
  have hρ_bounds : 0 < ρ ∧ ρ < 1 := by dsimp only [ρ]; norm_num [rk4StabilityPoly_apply]
  have hy_step : ∀ k : ℕ, Pd.uncontrolledTraj (k + 1) 1 - 3 =
      ρ * (Pd.uncontrolledTraj k 1 - 3) := by
    intro k
    rw [Pd.uncontrolledTraj_succ]
    change (rk4Step (fun t z ↦ P.dynamics t z 0) (40 / 400 : ℝ) ((k : ℝ) * (40 / 400 : ℝ))
      (Pd.uncontrolledTraj k)) 1 - 3 = _
    let A : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun z ↦ WithLp.toLp 2 ![0, (-1 / 10 : ℝ) * z 1]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp; ring }
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 3 / 10]
    have hf : ∀ t z, P.dynamics t z 0 = A z + c := fun t z ↦ by
      ext i; fin_cases i <;> simp [P, A, c, zermeloRepellingStream_apply]; ring
    have hstep := rk4Step_of_affine A c (40 / 400 : ℝ) ((k : ℝ) * (40 / 400 : ℝ))
      (Pd.uncontrolledTraj k) hf
    have hA_iter : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ m : ℕ, 1 ≤ m →
        (A ^ m) (A z + c) 1 = (-1 / 10 : ℝ) ^ m * ((-1 / 10 : ℝ) * z 1 + 3 / 10) := by
      intro z m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp [A, c]
        | succ m' =>
          rw [pow_succ' A (m' + 1), mul_apply_eq_comp,
            show A ((A ^ (m' + 1)) (A z + c)) 1 = (-1 / 10 : ℝ) * (A ^ (m' + 1)) (A z + c) 1 by
              rfl,
            ih (Nat.succ_pos m'), pow_succ']
          ring
    have hA1 : A (A (Pd.uncontrolledTraj k) + c) 1 =
        (-1 / 10 : ℝ) * ((-1 / 10 : ℝ) * Pd.uncontrolledTraj k 1 + 3 / 10) := by
      simpa using hA_iter (Pd.uncontrolledTraj k) 1 le_rfl
    have hA2 := hA_iter (Pd.uncontrolledTraj k) 2 (by norm_num)
    have hA3 := hA_iter (Pd.uncontrolledTraj k) 3 (by norm_num)
    have hcoord1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hstep
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord1
    have hA_val : (A (Pd.uncontrolledTraj k)).ofLp 1 =
        (-1 / 10 : ℝ) * (Pd.uncontrolledTraj k).ofLp 1 := rfl
    have hc_val : c.ofLp 1 = 3 / 10 := rfl
    rw [hcoord1, hA1, hA2, hA3, hA_val, hc_val]
    dsimp only [ρ]; rw [rk4StabilityPoly_apply]; ring
  have hy_closed : ∀ k : ℕ, Pd.uncontrolledTraj k 1 = 3 - 3 * ρ ^ k := by
    intro k
    induction k with
    | zero =>
      rw [DiscreteControlProblem.uncontrolledTraj_zero]
      dsimp only [Pd, zermelo1Discrete]
      rw [rk4Discretize_x₀, zermelo1Bolza_x₀]
      norm_num
    | succ k ih =>
      have hk := hy_step k
      rw [ih] at hk
      rw [pow_succ]
      linarith
  have hy400 : Pd.uncontrolledTraj 400 1 < 3 := by
    rw [hy_closed]
    have hpow : 0 < ρ ^ 400 := pow_pos hρ_bounds.1 400
    linarith
  have hstate : ∀ k ≤ 400, Pd.stateAt (Pd.reducedXVec 0) k = Pd.uncontrolledTraj k :=
    fun k hk ↦ (Pd.stateAt_reducedXVec 0 hk).trans (Pd.reducedTraj_zero_eq_uncontrolledTraj k)
  have hno : ∀ xVec, ¬ Pd.IsFeasible xVec 0 := by
    intro xVec hfeas
    have hx := (Pd.isFeasible_iff_eq_reducedXVec_and_isReducedFeasible xVec 0).mp hfeas |>.1
    rw [DiscreteControlProblem.isFeasible_iff] at hfeas
    have ht1 := hfeas.2.2 1
    rw [hx, hstate 400 le_rfl] at ht1
    have hterm : Pd.termCon = P.termCon := rk4Discretize_termCon _ _ _ _
    rw [hterm] at ht1
    simp only [P, zermelo1Bolza_termCon, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht1
    linarith
  exact ⟨hy400, hstate, hno (Pd.reducedXVec 0), hno⟩

/-- In discrete RK4 on `zermeloRepellingStream 6` (`T = 40`, `N = 400`), the uncontrolled
initialization trajectory stays strictly below `yMax / 2 = 3` (`y_N < 3 < 6`) and is infeasible. -/
theorem zermelo1_repellingStream_rk4_uncontrolled_infeasible :
    let Pd := zermelo1Discrete 400 (by norm_num) 40 6 (by norm_num) (zermeloRepellingStream 6)
    Pd.uncontrolledTraj 400 1 < 3 ∧
      (∀ k ≤ 400, Pd.stateAt (Pd.reducedXVec 0) k = Pd.uncontrolledTraj k) ∧
      ¬ Pd.IsFeasible (Pd.reducedXVec 0) 0 ∧
      ∀ xVec, ¬ Pd.IsFeasible xVec 0 :=
  zermelo1_repellingStream_rk4_aux (by norm_num) (by norm_num)

end Zermelo1

/-! ### 2. Second Zermelo Problem -/

section Zermelo2

/-- Target `A = (-325, 0)` for the two-target Zermelo problem `zermelo2Bolza`. -/
@[expose] noncomputable def zermelo2TargetA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-325, 0]

/-- Weight vector `α = (1 / 20, 5 / 6)` for terminal target `A` in `zermelo2Bolza`. -/
@[expose] noncomputable def zermelo2WeightAlpha : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 20, 5 / 6]

/-- Midterm target `B = (-175, 6)` for the two-target Zermelo problem `zermelo2Bolza`. -/
@[expose] noncomputable def zermelo2TargetB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-175, 6]

/-- Weight vector `β = (1 / 20, 1 / 2)` for midterm target `B` in `zermelo2Bolza`. -/
@[expose] noncomputable def zermelo2WeightBeta : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 20, 1 / 2]

/-- Continuous-time second Zermelo problem `(\mathcal{Z}_2)` with Mayer node set
`Ω = {T / 2, T}` and weighted Euclidean discrete distances to `A` at `T` and `B` at `T / 2`. -/
@[expose] noncomputable def zermelo2Bolza (T yMax : ℝ)
    (A α B β : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    BolzaControlProblem 2 2 {T / 2, T} 4 1 where
  horizon := T
  x₀ := 0
  mayer xAt :=
    let xT := xAt ⟨T, Finset.mem_coe.mpr (by simp)⟩
    let xMid := xAt ⟨T / 2, Finset.mem_coe.mpr (by simp)⟩
    (Int.floor (weightedEuclidNorm α (xT - A)) : ℝ) +
      (Int.floor (weightedEuclidNorm β (xMid - B)) : ℝ)
  lagrange _ _ u := (1 / T) * u 0
  dynamics _ x u := WithLp.toLp 2
    ![s x 0 + u 0 * Real.cos (u 1), s x 1 + u 0 * Real.sin (u 1)]
  pathCon _ x u := WithLp.toLp 2 ![-x 1, x 1 - yMax, -u 0, u 0 - 1]
  termCon _ := 0

theorem zermelo2Bolza_def (T yMax : ℝ) (A α B β : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    zermelo2Bolza T yMax A α B β s =
      { horizon := T
        x₀ := 0
        mayer := fun xAt ↦
          let xT := xAt ⟨T, Finset.mem_coe.mpr (by simp)⟩
          let xMid := xAt ⟨T / 2, Finset.mem_coe.mpr (by simp)⟩
          (Int.floor (weightedEuclidNorm α (xT - A)) : ℝ) +
            (Int.floor (weightedEuclidNorm β (xMid - B)) : ℝ)
        lagrange := fun _ _ u ↦ (1 / T) * u 0
        dynamics := fun _ x u ↦ WithLp.toLp 2
          ![s x 0 + u 0 * Real.cos (u 1), s x 1 + u 0 * Real.sin (u 1)]
        pathCon := fun _ x u ↦ WithLp.toLp 2 ![-x 1, x 1 - yMax, -u 0, u 0 - 1]
        termCon := fun _ ↦ 0 } := rfl

@[simp, grind =] theorem zermelo2Bolza_horizon (T yMax : ℝ) (A α B β : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (zermelo2Bolza T yMax A α B β s).horizon = T := rfl

@[simp, grind =] theorem zermelo2Bolza_pathCon (T yMax : ℝ) (A α B β : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    (zermelo2Bolza T yMax A α B β s).pathCon t x u =
      WithLp.toLp 2 ![-x 1, x 1 - yMax, -u 0, u 0 - 1] := rfl

private lemma weightedEuclidNorm_zero_floor_coord0_bound {a₀ w₀ a₁ w₁ : ℝ} (hw₀ : 0 < w₀)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hfl : Int.floor (weightedEuclidNorm (WithLp.toLp 2 ![w₀, w₁])
      (p - WithLp.toLp 2 ![a₀, a₁])) = 0) :
    a₀ - 1 / w₀ < p 0 ∧ p 0 < a₀ + 1 / w₀ := by
  have hlt : weightedEuclidNorm (WithLp.toLp 2 ![w₀, w₁])
      (p - WithLp.toLp 2 ![a₀, a₁]) < 1 := by
    have h := (Int.floor_eq_iff.mp hfl).2
    norm_num at h
    exact h
  have hsq : weightedEuclidNorm (WithLp.toLp 2 ![w₀, w₁])
      (p - WithLp.toLp 2 ![a₀, a₁]) ^ 2 < 1 := by
    have hnn := weightedEuclidNorm_nonneg (WithLp.toLp 2 ![w₀, w₁])
      (p - WithLp.toLp 2 ![a₀, a₁])
    nlinarith
  rw [weightedEuclidNorm_sq, Fin.sum_univ_two] at hsq
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  have ht0 : (w₀ * (p 0 - a₀)) ^ 2 < 1 ^ 2 := by
    linarith [sq_nonneg (w₁ * (p 1 - a₁))]
  have habs := abs_lt_of_sq_lt_sq' ht0 zero_le_one
  have hinv : w₀ * (1 / w₀) = 1 := mul_one_div_cancel hw₀.ne'
  exact ⟨by nlinarith [habs.1], by nlinarith [habs.2]⟩

/-- Zero-plateau locus for `A = (-325, 0)` and `α = (1/20, 5/6)`: any state `p` in the
zero-plateau `⌊‖p - A‖_α⌋ = 0` satisfies `-345 < p 0 ∧ p 0 < -305` (inside `[-350, -225)`). -/
theorem zermelo2_zero_plateau_A_locus (p : EuclideanSpace ℝ (Fin 2)) :
    Int.floor (weightedEuclidNorm zermelo2WeightAlpha (p - zermelo2TargetA)) = 0 →
      -345 < p 0 ∧ p 0 < -305 := by
  intro hfl
  have hb := weightedEuclidNorm_zero_floor_coord0_bound (a₀ := -325) (w₀ := 1 / 20)
    (a₁ := 0) (w₁ := 5 / 6) (by norm_num) hfl
  constructor <;> linarith [hb.1, hb.2]

/-- Zero-plateau locus for `B = (-175, 6)` and `β = (1/20, 1/2)`: any state `p` in the
zero-plateau `⌊‖p - B‖_β⌋ = 0` satisfies `-195 < p 0 ∧ p 0 < -155` (inside `(-225, 0]`). -/
theorem zermelo2_zero_plateau_B_locus (p : EuclideanSpace ℝ (Fin 2)) :
    Int.floor (weightedEuclidNorm zermelo2WeightBeta (p - zermelo2TargetB)) = 0 →
      -195 < p 0 ∧ p 0 < -155 := by
  intro hfl
  have hb := weightedEuclidNorm_zero_floor_coord0_bound (a₀ := -175) (w₀ := 1 / 20)
    (a₁ := 6) (w₁ := 1 / 2) (by norm_num) hfl
  constructor <;> linarith [hb.1, hb.2]

/-- Discrete RK4 + left-rectangle second Zermelo problem on `N = 2 * M` steps with Mayer index
set `Ω = {M, 2 * M}`. -/
noncomputable def zermelo2Discrete (M : ℕ) (hM : 0 < M) (T yMax : ℝ) (hT : 0 < T)
    (A α B β : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    DiscreteControlProblem 2 2 (2 * M) {M, 2 * M} (fun _ ↦ 4) 1 :=
  let P := zermelo2Bolza T yMax A α B β s
  have hN : 0 < 2 * M := by omega
  let mayerDisc := rk4MayerFromCont P (2 * M) {M, 2 * M} hT hN fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · refine ⟨M, by simp, ?_⟩
      simp only [P, zermelo2Bolza_horizon, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [Nat.cast_ne_zero.mpr hM.ne']
    · obtain rfl := Finset.mem_singleton.mp ht'
      refine ⟨2 * M, by simp, ?_⟩
      simp only [P, zermelo2Bolza_horizon, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [Nat.cast_ne_zero.mpr hM.ne']
  rk4Discretize P (2 * M) {M, 2 * M} mayerDisc

/-- For `N = 2 * M` (`0 < M`), `midFinalLambda M` (`{M, 2 * M}`) covers `Ω = {M, 2 * M}`, so
both directions of the `R^{\{N/2, N\}}` equivalence apply to `zermelo2Discrete`. -/
theorem zermelo2Discrete_midFinal_covers (M : ℕ) (hM : 0 < M) (T yMax : ℝ) (hT : 0 < T)
    (A α B β : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (∀ k ∈ ({M, 2 * M} : Finset ℕ), ∃ i : Fin 2, midFinalLambda M i = k) ∧
      ((zermelo2Discrete M hM T yMax hT A α B β s).IsFWD →
        ∃ xVec uVec, (zermelo2Discrete M hM T yMax hT A α B β s).IsOptimal xVec uVec ∧
          let Pd := zermelo2Discrete M hM T yMax hT A α B β s
          let hΩ := midFinalLambda_hΩ (by intro k hk; simpa using hk)
          Pd.IsLambdaReformFWD (by norm_num : 0 < 2) (midFinalLambda M) hΩ ∧
          Pd.IsLambdaReformOpt (by norm_num : 0 < 2) (midFinalLambda M) hΩ
            (fun i ↦ Pd.stateAt xVec (midFinalLambda M i))) := by
  refine ⟨midFinalLambda_hΩ (by intro k hk; simpa using hk), fun hFWD ↦ ?_⟩
  obtain ⟨xVec, uVec, hOpt⟩ := (DiscreteControlProblem.isFWD_iff_exists_isOptimal _).mp hFWD
  have h := midFinal_fwd_of_primal (zermelo2Discrete M hM T yMax hT A α B β s) hM
    (by intro k hk; simpa using hk) hFWD hOpt
  exact ⟨xVec, uVec, hOpt, h.1, h.2.1⟩

/-- For `N = 2 * M` (`0 < M`), the singleton partition `finalStateLambda (2 * M)` (`{2 * M}`) fails
the required inclusion `Ω ⊆ range Λ` for `Ω = {M, 2 * M}`. -/
theorem zermelo2Discrete_finalState_fails_hOmega (M : ℕ) (hM : 0 < M) :
    ∃ k ∈ ({M, 2 * M} : Finset ℕ), ∀ i : Fin 1, finalStateLambda (2 * M) i ≠ k :=
  ⟨M, by simp, fun i ↦ by rw [finalStateLambda_apply]; omega⟩

end Zermelo2

/-! ### 3. Lotka–Volterra Stabilization Problem -/

section LotkaVolterra

/-- Benchmark initial condition `X₀ = (9 / 4, 17 / 4)` for `lotkaVolterraBolza`. -/
@[expose] noncomputable def lvInitX₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, 17 / 4]

/-- Benchmark equilibrium `X̄ = (1, 1)` for `lotkaVolterraBolza`. -/
@[expose] noncomputable def lvEqXBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Continuous-time truncated Lotka–Volterra stabilization problem `(\mathcal{LV})`. -/
@[expose] noncomputable def lotkaVolterraBolza (T : ℝ) (x₀ xBar α : EuclideanSpace ℝ (Fin 2)) :
    BolzaControlProblem 2 1 {T} 2 1 where
  horizon := T
  x₀ := x₀
  mayer xAt :=
    (Int.floor (weightedEuclidNorm α
      (xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩ - xBar)) : ℝ)
  lagrange _ _ u := (1 / T) * u 0
  dynamics _ x u := WithLp.toLp 2 ![x 0 * (x 1 - xBar 1 - u 0), x 1 * (xBar 0 - x 0)]
  pathCon _ _ u := WithLp.toLp 2 ![-u 0, u 0 - 1 / 4]
  termCon _ := 0

theorem lotkaVolterraBolza_def (T : ℝ) (x₀ xBar α : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraBolza T x₀ xBar α =
      { horizon := T
        x₀ := x₀
        mayer := fun xAt ↦ (Int.floor (weightedEuclidNorm α
          (xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩ - xBar)) : ℝ)
        lagrange := fun _ _ u ↦ (1 / T) * u 0
        dynamics := fun _ x u ↦
          WithLp.toLp 2 ![x 0 * (x 1 - xBar 1 - u 0), x 1 * (xBar 0 - x 0)]
        pathCon := fun _ _ u ↦ WithLp.toLp 2 ![-u 0, u 0 - 1 / 4]
        termCon := fun _ ↦ 0 } := rfl

@[simp, grind =] theorem lotkaVolterraBolza_horizon (T : ℝ)
    (x₀ xBar α : EuclideanSpace ℝ (Fin 2)) :
    (lotkaVolterraBolza T x₀ xBar α).horizon = T := rfl

@[simp, grind =] theorem lotkaVolterraBolza_x₀ (T : ℝ)
    (x₀ xBar α : EuclideanSpace ℝ (Fin 2)) :
    (lotkaVolterraBolza T x₀ xBar α).x₀ = x₀ := rfl

@[simp, grind =] theorem lotkaVolterraBolza_dynamics (T : ℝ)
    (x₀ xBar α : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    (lotkaVolterraBolza T x₀ xBar α).dynamics t x u =
      WithLp.toLp 2 ![x 0 * (x 1 - xBar 1 - u 0), x 1 * (xBar 0 - x 0)] := rfl

/-- Exact equality between zero-control `lotkaVolterraBolza` dynamics and
`ODE.lotkaVolterraField`. -/
theorem lotkaVolterraBolza_dynamics_zero_eq (T : ℝ) (x₀ xBar α : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (lotkaVolterraBolza T x₀ xBar α).dynamics t x 0 =
      ODE.lotkaVolterraField (xBar 0) (xBar 1) x := by
  ext i; fin_cases i <;> simp [ODE.lotkaVolterraField_apply]

/-- For `0 < T`, `xBar ∈ ODE.posOrthant2D`, and `x₀ ∈ ODE.posOrthant2D`, any admissible
uncontrolled trajectory `(X, 0)` of `lotkaVolterraBolza T x₀ xBar α` coincides on `[0, T]` with
the global `T_per`-periodic ODE solution `γ` of `ODE.lotkaVolterraField` starting at `x₀`,
preserving `ODE.posOrthant2D` and `ODE.lotkaVolterraEnergy` (and non-constant when `x₀ ≠ xBar`).
-/
theorem lotkaVolterra_uncontrolled_periodic {T : ℝ} (hT : 0 < T)
    {x₀ xBar : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ ODE.posOrthant2D)
    (hxBar : xBar ∈ ODE.posOrthant2D) (α : EuclideanSpace ℝ (Fin 2))
    {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hAdm : (lotkaVolterraBolza T x₀ xBar α).IsAdmissible X 0) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T_per : ℝ), 0 < T_per ∧
      ODE.IsNonautPeriodicODESol T_per (fun _ ↦ ODE.lotkaVolterraField (xBar 0) (xBar 1)) γ ∧
      Set.EqOn X γ (Set.Icc 0 T) ∧
      (∀ t : ℝ, γ t ∈ ODE.posOrthant2D) ∧
      (∀ t : ℝ, ODE.lotkaVolterraEnergy (xBar 0) (xBar 1) (γ t) =
        ODE.lotkaVolterraEnergy (xBar 0) (xBar 1) x₀) ∧
      (x₀ ≠ WithLp.toLp 2 ![xBar 0, xBar 1] → ∃ t : ℝ, γ t ≠ x₀) := by
  rw [BolzaControlProblem.isAdmissible_iff, lotkaVolterraBolza_horizon, lotkaVolterraBolza_x₀]
    at hAdm
  rcases hAdm with ⟨hX_ac, _, hderiv, hX0, _, _⟩
  have hX_cont : ContinuousOn X (Set.Icc 0 T) := Set.uIcc_of_le hT.le ▸ hX_ac.continuousOn
  have hcont_f : Continuous (ODE.lotkaVolterraField (xBar 0) (xBar 1)) :=
    (ODE.contDiff_lotkaVolterraField (xBar 0) (xBar 1)).continuous
  have hderiv_lv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
      HasDerivAt X (ODE.lotkaVolterraField (xBar 0) (xBar 1) (X t)) t := by
    filter_upwards [hderiv] with t ht
    have ht' := ht
    rw [Pi.zero_apply, lotkaVolterraBolza_dynamics_zero_eq] at ht'
    exact ht'
  have hwd := hasDerivWithinAt_Icc_of_ac_ae_continuous hT.le hX_ac
    (hcont_f.comp_continuousOn hX_cont) hderiv_lv
  have hX_sol : ODE.IsLocalForwardODESol (ODE.lotkaVolterraField (xBar 0) (xBar 1)) Set.univ x₀ T
      X :=
    ⟨hT.le, hX0, fun _ _ ↦ Set.mem_univ _, hwd⟩
  rw [ODE.mem_posOrthant2D_iff] at hxBar
  obtain ⟨γ, T_per, hTper, hper, hγ0, hmem, hE, hnc, _⟩ :=
    ODE.exists_pos_periodic_lotkaVolterra hxBar.1 hxBar.2 hx₀
  have hγ_sol : ODE.IsLocalForwardODESol (ODE.lotkaVolterraField (xBar 0) (xBar 1)) Set.univ x₀ T
      γ :=
    ⟨hT.le, hγ0, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ (hper.2 t).hasDerivWithinAt⟩
  have hEq := ODE.eqOn_Icc_of_locallyLipschitzOn
    (ODE.locallyLipschitzOn_lotkaVolterraField (xBar 0) (xBar 1) Set.univ) hX_sol hγ_sol
  exact ⟨γ, T_per, hTper, hper, hEq, hmem, hE, hnc⟩

/-- Concrete paper-parameter witness at `T = 60`, `x₀ = (9 / 4, 17 / 4)`, `x̄ = (1, 1)`: every
admissible uncontrolled trajectory is the restriction of a non-constant `T_per`-periodic orbit
staying inside `ODE.posOrthant2D` with constant `ODE.lotkaVolterraEnergy 1 1`. -/
theorem lotkaVolterra_uncontrolled_paper_witness (α : EuclideanSpace ℝ (Fin 2))
    {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hAdm : (lotkaVolterraBolza 60 lvInitX₀ lvEqXBar α).IsAdmissible X 0) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T_per : ℝ), 0 < T_per ∧
      ODE.IsNonautPeriodicODESol T_per (fun _ ↦ ODE.lotkaVolterraField 1 1) γ ∧
      Set.EqOn X γ (Set.Icc 0 60) ∧ (∃ t : ℝ, γ t ≠ lvInitX₀) ∧
      (∀ t : ℝ, γ t ∈ ODE.posOrthant2D) := by
  have hx₀ : lvInitX₀ ∈ ODE.posOrthant2D := by rw [ODE.mem_posOrthant2D_iff]; norm_num [lvInitX₀]
  have hxBar : lvEqXBar ∈ ODE.posOrthant2D := by rw [ODE.mem_posOrthant2D_iff]; norm_num [lvEqXBar]
  have hne : lvInitX₀ ≠ WithLp.toLp 2 ![lvEqXBar 0, lvEqXBar 1] := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [lvInitX₀, lvEqXBar] at h0
  obtain ⟨γ, T_per, hTper, hper, hEq, hmem, _, hnc⟩ :=
    lotkaVolterra_uncontrolled_periodic (by norm_num : (0 : ℝ) < 60) hx₀ hxBar α hAdm
  exact ⟨γ, T_per, hTper, by simpa [lvEqXBar] using hper, hEq, hnc hne, hmem⟩

/-- Discrete RK4 + left-rectangle Lotka–Volterra stabilization problem on `N` steps (`Ω = {N}`).
-/
noncomputable def lotkaVolterraDiscrete (N : ℕ) (hN : 0 < N) (T : ℝ) (hT : 0 < T)
    (x₀ xBar α : EuclideanSpace ℝ (Fin 2)) :
    DiscreteControlProblem 2 1 N {N} (fun _ ↦ 2) 1 :=
  let P := lotkaVolterraBolza T x₀ xBar α
  let mayerDisc := rk4MayerFromCont P N {N} hT hN fun t ht ↦
    ⟨N, Finset.mem_singleton_self N, by
      obtain rfl := Finset.mem_singleton.mp ht
      simp only [P, lotkaVolterraBolza_horizon]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')⟩
  rk4Discretize P N {N} mayerDisc

/-- When started at equilibrium `x₀ = xBar`, the uncontrolled RK4 trajectory of
`lotkaVolterraDiscrete` remains fixed at `xBar` for all steps `k`. -/
theorem lotkaVolterraDiscrete_equilibrium_invariant (N : ℕ) (hN : 0 < N) (T : ℝ) (hT : 0 < T)
    (xBar α : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (lotkaVolterraDiscrete N hN T hT xBar xBar α).uncontrolledTraj k = xBar := by
  refine rk4Discretize_equilibrium_invariant (lotkaVolterraBolza T xBar xBar α) N {N} _ ?_ k
  intro t
  rw [lotkaVolterraBolza_dynamics_zero_eq, ODE.lotkaVolterraField_def]
  ext i; fin_cases i <;> simp

/-- Subproblem feasibility gluing for `DiscreteControlProblem`: for `N = 2 * M` (`0 < M`),
any feasible half-horizon pairs `(xMid₁, uBlock₁)` for `S(0, x_0, M, x_M)` and `(xMid₂, uBlock₂)`
for `S(M, x_M, 2 * M, x_N)` paste into a feasible pair `(xMid, uBlock)` for the single full-horizon
subproblem `S(0, x_0, 2 * M, x_N)` with objective equal to the sum of the two block objectives. -/
theorem isSubproblemFeasible_glue_midFinal {n m M : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m (2 * M) Ω d dN) (hM : 0 < M)
    (x0 xM xN : EuclideanSpace ℝ (Fin n))
    (xMid₁ : Fin (M - 0 - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock₁ : Fin (M - 0) → EuclideanSpace ℝ (Fin m))
    (xMid₂ : Fin (2 * M - M - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock₂ : Fin (2 * M - M) → EuclideanSpace ℝ (Fin m))
    (h1 : P.IsSubproblemFeasible 0 M x0 xM xMid₁ uBlock₁)
    (h2 : P.IsSubproblemFeasible M (2 * M) xM xN xMid₂ uBlock₂) :
    let xMid : Fin (2 * M - 0 - 1) → EuclideanSpace ℝ (Fin n) := fun t ↦
      if hlt : t.1 < M - 1 then xMid₁ ⟨t.1, by omega⟩
      else if heq : t.1 = M - 1 then xM
      else xMid₂ ⟨t.1 - M, by have := t.2; omega⟩
    let uBlock : Fin (2 * M - 0) → EuclideanSpace ℝ (Fin m) := fun t ↦
      if hlt : t.1 < M then uBlock₁ ⟨t.1, by omega⟩
      else uBlock₂ ⟨t.1 - M, by have := t.2; omega⟩
    P.IsSubproblemFeasible 0 (2 * M) x0 xN xMid uBlock ∧
      P.subproblemObj 0 (2 * M) x0 xN xMid uBlock =
        P.subproblemObj 0 M x0 xM xMid₁ uBlock₁ +
          P.subproblemObj M (2 * M) xM xN xMid₂ uBlock₂ := by
  intro xMid uBlock
  have hlast₁ : blockStateAt x0 xM xMid₁ M = xM :=
    (congrArg (blockStateAt x0 xM xMid₁) (Nat.sub_zero M).symm).trans
      (blockStateAt_last x0 xM hM xMid₁)
  have hlast₂ : blockStateAt xM xN xMid₂ M = xN :=
    (congrArg (blockStateAt xM xN xMid₂) (show 2 * M - M = M by omega).symm).trans
      (blockStateAt_last xM xN (by omega) xMid₂)
  have hlastFull : blockStateAt x0 xN xMid (M + M) = xN :=
    (congrArg (blockStateAt x0 xN xMid) (show M + M = 2 * M - 0 by omega)).trans
      (blockStateAt_last x0 xN (by omega) xMid)
  have hstate_lt : ∀ s : ℕ, s ≤ M →
      blockStateAt x0 xN xMid s = blockStateAt x0 xM xMid₁ s := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rcases lt_or_eq_of_le hs with hlt | hsM
      · rw [blockStateAt_mid _ _ _ (Nat.pos_of_ne_zero hs0) (by omega),
          blockStateAt_mid _ _ _ (Nat.pos_of_ne_zero hs0) (by omega)]
        dsimp only [xMid]
        rw [dite_eq_left (by omega)]
      · subst s
        rw [blockStateAt_mid _ _ _ hM (by omega), hlast₁]
        dsimp only [xMid]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
  have hstate_ge : ∀ s : ℕ, s ≤ M →
      blockStateAt x0 xN xMid (M + s) = blockStateAt xM xN xMid₂ s := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [Nat.add_zero, blockStateAt_zero, hstate_lt M le_rfl, hlast₁]
    · rcases lt_or_eq_of_le hs with hlt | hsM
      · rw [blockStateAt_mid _ _ _ (by omega) (by omega),
          blockStateAt_mid _ _ _ (Nat.pos_of_ne_zero hs0) (by omega)]
        dsimp only [xMid]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; dsimp only; omega
      · subst s
        rw [hlastFull, hlast₂]
  have hctrl_lt : ∀ (t : Fin (2 * M - 0)) (ht : t.1 < M),
      uBlock t = uBlock₁ ⟨t.1, by omega⟩ := fun t ht ↦ dite_eq_left ht
  have hctrl_ge : ∀ (t : Fin (2 * M - 0)) (ht : M ≤ t.1),
      uBlock t = uBlock₂ ⟨t.1 - M, by have := t.2; omega⟩ := fun t ht ↦
    dite_eq_right (Nat.not_lt_of_ge ht)
  rw [P.isSubproblemFeasible_iff] at h1 h2 ⊢
  refine ⟨fun t ↦ ?_, ?_⟩
  · by_cases hlt : t.1 < M
    · have ht1 : t.1 + 1 ≤ M := hlt
      rw [hstate_lt t.1 hlt.le, hstate_lt (t.1 + 1) ht1, hctrl_lt t hlt]
      exact h1 ⟨t.1, by omega⟩
    · have hge : M ≤ t.1 := Nat.not_lt.mp hlt
      have hs : t.1 - M < 2 * M - M := by have := t.2; omega
      rw [zero_add,
        show t.1 + 1 = M + (t.1 - M + 1) by omega,
        hstate_ge (t.1 - M + 1) (by omega),
        show t.1 = M + (t.1 - M) by omega,
        hstate_ge (t.1 - M) (by omega), hctrl_ge t hge]
      simpa [show M + (t.1 - M) = t.1 by omega] using h2 ⟨t.1 - M, hs⟩
  · simp only [DiscreteControlProblem.subproblemObj_apply]
    let e : Fin (2 * M - 0) ≃ Fin (M - 0) ⊕ Fin (2 * M - M) :=
      (finCongr (by omega : 2 * M - 0 = (M - 0) + (2 * M - M))).trans finSumFinEquiv.symm
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ ?_) (Finset.sum_congr rfl fun t _ ↦ ?_)
    · have ht_val : (e.symm (.inl t)).1 = t.1 := by simp [e]
      have ht_lt : (e.symm (.inl t)).1 < M := by rw [ht_val]; exact t.2
      rw [ht_val, hstate_lt t.1 (by have := t.2; omega), hctrl_lt _ ht_lt]
      rfl
    · have ht_val : (e.symm (.inr t)).1 = M + t.1 := by simp [e]
      have ht_ge : M ≤ (e.symm (.inr t)).1 := by rw [ht_val]; omega
      rw [ht_val, show 0 + (M + t.1) = M + t.1 by omega,
        hstate_ge t.1 (by have := t.2; omega), hctrl_ge _ ht_ge]
      congr 2; ext; dsimp only; omega

/-- Specialization of `isSubproblemFeasible_glue_midFinal` to `lotkaVolterraDiscrete`:
for `N = 2 * M` (`0 < M`), if `(S(0, x₀, M, xM))` and `(S(M, xM, 2 * M, xN))` of `R^{\{N/2, N\}}`
are feasible, then `(S(0, x₀, 2 * M, xN))` of `R^{\{N\}}` is mathematically feasible (showing that
numerical non-convergence on `S(0, X₀, N, X_N)` reflects local infeasibility trapping of the
solver rather than mathematical infeasibility). -/
theorem lotkaVolterraDiscrete_subproblem_glue (M : ℕ) (hM : 0 < M) (T : ℝ) (hT : 0 < T)
    (x₀ xBar α xM xN : EuclideanSpace ℝ (Fin 2))
    (xMid₁ : Fin (M - 0 - 1) → EuclideanSpace ℝ (Fin 2))
    (uBlock₁ : Fin (M - 0) → EuclideanSpace ℝ (Fin 1))
    (xMid₂ : Fin (2 * M - M - 1) → EuclideanSpace ℝ (Fin 2))
    (uBlock₂ : Fin (2 * M - M) → EuclideanSpace ℝ (Fin 1))
    (h1 : (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α).IsSubproblemFeasible
      0 M x₀ xM xMid₁ uBlock₁)
    (h2 : (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α).IsSubproblemFeasible
      M (2 * M) xM xN xMid₂ uBlock₂) :
    ∃ xMid uBlock,
      (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α).IsSubproblemFeasible
        0 (2 * M) x₀ xN xMid uBlock ∧
      (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α).subproblemObj
        0 (2 * M) x₀ xN xMid uBlock =
        (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α).subproblemObj
          0 M x₀ xM xMid₁ uBlock₁ +
        (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α).subproblemObj
          M (2 * M) xM xN xMid₂ uBlock₂ :=
  let h := isSubproblemFeasible_glue_midFinal
    (lotkaVolterraDiscrete (2 * M) (by omega) T hT x₀ xBar α) hM x₀ xM xN xMid₁ uBlock₁ xMid₂
    uBlock₂ h1 h2
  ⟨_, _, h.1, h.2⟩

end LotkaVolterra

end Papers.arxiv_2112_00413
