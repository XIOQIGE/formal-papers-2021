module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/


public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall
public import Papers.arxiv_2102_06485.NewmarkStability
public import Papers.arxiv_2102_06485.PeridynamicModel

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Linear Periodic Peridynamic Evolution, Time Regularity, and One-Step Newmark Error

This module formalizes the linear periodic peridynamic evolution problem on $[0, T]$, automatic
$\mathcal{C}^4$ time regularity induced by boundedness of the nonlocal operator $\mathcal{L}$,
exponential existence and uniqueness, second- and fourth-order Banach-space Taylor remainder
estimates, and Lemma 3 (`\label{lm:sigma1}`, `\eqref{eq:normsigma1}`) from Luciano Lopez and
Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear peridynamic model on a
2D lamina"* (`arXiv:2102.06485v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.06485».IsLinearPeridynamicEvolution`,
  `Papers.«arxiv-2102.06485».contDiffOn_four_of_isLinearPeridynamicEvolution`,
  `Papers.«arxiv-2102.06485».norm_bound_of_isLinearPeridynamicEvolution`,
  `Papers.«arxiv-2102.06485».exists_isLinearPeridynamicEvolution_of_sobolev`,
  `Papers.«arxiv-2102.06485».eq_of_isLinearPeridynamicEvolution`:
  linear periodic peridynamic evolution on $[0, T]$, automatic $\mathcal{C}^4$ time regularity
  induced by boundedness of $\mathcal{L}$, Grönwall phase-space bounds, existence via operator
  exponentials, and uniqueness.
* `Papers.«arxiv-2102.06485».norm_newmark_taylor_remainder_le`,
  `Papers.«arxiv-2102.06485».norm_central_second_diff_remainder_le`,
  `Papers.«arxiv-2102.06485».norm_second_diff_second_deriv_le`:
  Banach-space Taylor remainder estimates for Newmark-$\beta$ and central second differences.
* `Papers.«arxiv-2102.06485».exists_not_lemma3_fixed_dt`,
  `Papers.«arxiv-2102.06485».lemma3_oneStep_projection_error`:
  fixed-$\Delta t$ refutation of `\eqref{eq:normsigma1}` without a $(\Delta t)^3 \le C (\Delta x)^2$
  coupling, and repaired Lemma 3 establishing
  $\|u_1^N - P_N u(\Delta t)\|_{H^2_p(V)} \le M (\Delta t)^3
  (\|u_0\|_{H^2_p(V)} + \|v_0\|_{H^2_p(V)})$.

## Source correspondence

* `arXiv:2102.06485v1`, Section 3.1 (`\label{sec:time-conv}`, lines 600--679):
  * `\label{lm:sigma1}` (`\eqref{eq:normsigma1}`): `exists_not_lemma3_fixed_dt`,
    `lemma3_oneStep_projection_error`.

## Formalization Notes

* In Lemma 3 (`\label{lm:sigma1}`, `\eqref{eq:normsigma1}`), bounding the
  $\mathcal{O}((\Delta t)^3)$
  Newmark truncation remainder by $M (\Delta x)^2$ at line 651 requires a CFL coupling
  $(\Delta t)^3 \le C (\Delta x)^2$; for any fixed $\Delta t > 0$, $\|u_1^N - P_N u(\Delta t)\|$
  remains strictly positive and independent of $N \ge 1$ on the fundamental cosine mode
  (`exists_not_lemma3_fixed_dt`), whereas the sharp bound is
  $M (\Delta t)^3 (\|u_0\| + \|v_0\|) \le M ((\Delta x)^2 + (\Delta t)^3) (\|u_0\| + \|v_0\|)$
  (`lemma3_oneStep_projection_error`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace Real

namespace Papers.arxiv_2102_06485

/-! ### Part 1. Linear Periodic Peridynamic Evolution and Automatic $C^4$ Time Regularity -/

section LinearEvolutionRegularity

/-- Solution predicate for the linear periodic 2D peridynamic evolution problem
`∂²_t u(t) = L(u(t))` on `[0, T]` in `PeriodicSobolev 2 L 2` (`0 < T`). -/
def IsLinearPeridynamicEvolution {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (T : ℝ) (u₀ v₀ : PeriodicSobolev 2 L 2) (u : ℝ → PeriodicSobolev 2 L 2) : Prop :=
  0 < T ∧ ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
    u 0 = u₀ ∧ derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
    ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 u (Set.Icc 0 T) t = linearPeridynamicCLM C hInt 2 (u t)

/-- Definitional expansion of `IsLinearPeridynamicEvolution`. -/
theorem isLinearPeridynamicEvolution_def {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (T : ℝ) (u₀ v₀ : PeriodicSobolev 2 L 2) (u : ℝ → PeriodicSobolev 2 L 2) :
    IsLinearPeridynamicEvolution C hInt T u₀ v₀ u ↔
      0 < T ∧ ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧ derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          iteratedDerivWithin 2 u (Set.Icc 0 T) t = linearPeridynamicCLM C hInt 2 (u t) := by rfl

/-- Equivalence characterization of `IsLinearPeridynamicEvolution`. -/
@[simp, grind =]
theorem isLinearPeridynamicEvolution_iff {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (T : ℝ) (u₀ v₀ : PeriodicSobolev 2 L 2) (u : ℝ → PeriodicSobolev 2 L 2) :
    IsLinearPeridynamicEvolution C hInt T u₀ v₀ u ↔
      0 < T ∧ ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧ derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          iteratedDerivWithin 2 u (Set.Icc 0 T) t = linearPeridynamicCLM C hInt 2 (u t) := by rfl

private theorem norm_multiplier_le_of_coeff {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (T : PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m) (σ : (Fin 2 → ℤ) → ℝ)
    (hcos : ∀ w k, torusCosCoeff (T w).val k = σ k * torusCosCoeff w.val k)
    (hsin : ∀ w k, torusSinCoeff (T w).val k = σ k * torusSinCoeff w.val k)
    {B : ℝ} (hB : 0 ≤ B) (hσ : ∀ k, |σ k| ≤ B) (w : PeriodicSobolev 2 L m) :
    ‖T w‖ ≤ B * ‖w‖ := by
  have hsq : ‖T w‖ ^ 2 ≤ (B * ‖w‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (T w))
      ((PeriodicSobolev.hasSum_norm_sq w).mul_left (B ^ 2))
    rw [hcos, hsin]
    have hw : 0 ≤ L ^ 2 * (1 + periodicFreqSq L k) ^ m :=
      mul_nonneg (pow_nonneg hL.out.le 2) (one_add_periodicFreqSq_pow_pos L m k).le
    have hσ2 : σ k ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ k) 2
    have hcs : 0 ≤ torusCosCoeff w.val k ^ 2 + torusSinCoeff w.val k ^ 2 := by positivity
    calc L ^ 2 * (1 + periodicFreqSq L k) ^ m *
            ((σ k * torusCosCoeff w.val k) ^ 2 + (σ k * torusSinCoeff w.val k) ^ 2)
        = σ k ^ 2 * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff w.val k ^ 2 + torusSinCoeff w.val k ^ 2)) := by ring
      _ ≤ B ^ 2 * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff w.val k ^ 2 + torusSinCoeff w.val k ^ 2)) :=
          mul_le_mul_of_nonneg_right hσ2 (mul_nonneg hw hcs)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg w))).1 hsq

/-- Operator norm bound `‖linearPeridynamicCLM C hInt m w‖ ≤ (2 * ∫ |C|) * ‖w‖`. -/
theorem norm_linearPeridynamicCLM_le {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (m : ℕ) (w : PeriodicSobolev 2 L m) :
    ‖linearPeridynamicCLM C hInt m w‖ ≤
      (2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L)) * ‖w‖ :=
  norm_multiplier_le_of_coeff (linearPeridynamicCLM C hInt m) (peridynamicSymbol L C)
    (torusCosCoeff_linearPeridynamicCLM C hInt m) (torusSinCoeff_linearPeridynamicCLM C hInt m)
    (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _))
    (abs_peridynamicSymbol_le hInt) w

/-- Operator norm bound `‖discretePeridynamicCLM C hInt m N w‖ ≤ (2 * ∫ |C|) * ‖w‖`. -/
theorem norm_discretePeridynamicCLM_le {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (m N : ℕ) (w : PeriodicSobolev 2 L m) :
    ‖discretePeridynamicCLM C hInt m N w‖ ≤
      (2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L)) * ‖w‖ := by
  rw [discretePeridynamicCLM_apply]
  exact (norm_projSNSobolev_le N (linearPeridynamicCLM C hInt m w)).trans
    (norm_linearPeridynamicCLM_le hInt m w)

private theorem norm_newmarkResolventCLM_le {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) (m N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (dt : ℝ)
    (w : PeriodicSobolev 2 L m) :
    ‖newmarkResolventCLM C hInt hNonneg m N hβ dt w‖ ≤ ‖w‖ := by
  simpa only [one_mul] using
    norm_multiplier_le_of_coeff (newmarkResolventCLM C hInt hNonneg m N hβ dt)
      (newmarkResolventSymbol L C N β dt)
      (torusCosCoeff_newmarkResolventCLM C hInt hNonneg m N hβ dt)
      (torusSinCoeff_newmarkResolventCLM C hInt hNonneg m N hβ dt)
      zero_le_one (abs_newmarkResolventSymbol_le_one hInt hNonneg N hβ dt) w

private theorem hasDerivWithinAt_clm_comp' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {f : ℝ → E} {f' : E}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ A (f τ)) (A f') s t :=
  A.hasFDerivAt.comp_hasDerivWithinAt t hf

/-- **Automatic $C^4$ time regularity of linear peridynamic evolutions**:
since `linearPeridynamicCLM C hInt 2` is a bounded linear operator, `ContDiffOn ℝ 2 u [0, T]` and
`∂²_t u = L(u)` automatically imply `ContDiffOn ℝ 4 u [0, T]` with explicit third and fourth
time derivatives. -/
theorem contDiffOn_four_of_isLinearPeridynamicEvolution {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} {hInt : Integrable C (periodicBoxMeasure 2 L)}
    {T : ℝ} {u₀ v₀ : PeriodicSobolev 2 L 2} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u) :
    ContDiffOn ℝ 4 u (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 3 u (Set.Icc 0 T) t =
          linearPeridynamicCLM C hInt 2 (derivWithin u (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 4 u (Set.Icc 0 T) t =
          linearPeridynamicCLM C hInt 2 (linearPeridynamicCLM C hInt 2 (u t))) := by
  rcases hu with ⟨hT, hu_c2, -, -, hu_pde⟩
  let s : Set ℝ := Set.Icc 0 T
  let L_op := linearPeridynamicCLM C hInt 2
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hT
  have hd1_c1 : ContDiffOn ℝ 1 (derivWithin u s) s := by
    have h2 := hu_c2
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs] at h2
    exact h2.2.2
  have hd2_c2 : ContDiffOn ℝ 2 (iteratedDerivWithin 2 u s) s :=
    (L_op.contDiff.comp_contDiffOn hu_c2).congr fun t ht ↦ hu_pde t ht
  have hd2_eq_dd : iteratedDerivWithin 2 u s = derivWithin (derivWithin u s) s := by
    funext t; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hd1_c3 : ContDiffOn ℝ 3 (derivWithin u s) s := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs]
    exact ⟨hd1_c1.differentiableOn (by decide), fun h ↦ by simp at h, hd2_eq_dd ▸ hd2_c2⟩
  have hu_c4 : ContDiffOn ℝ 4 u s := by
    rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs]
    exact ⟨(hu_c2.of_le one_le_two).differentiableOn (by decide), fun h ↦ by simp at h, hd1_c3⟩
  have hd3_eq : ∀ t ∈ s, iteratedDerivWithin 3 u s t = L_op (derivWithin u s t) := by
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun τ hτ ↦ hu_pde τ hτ) (hu_pde t ht)]
    have hd1_u : HasDerivWithinAt u (derivWithin u s t) s t :=
      ((hu_c2.of_le one_le_two).differentiableOn (by decide) t ht).hasDerivWithinAt
    exact (hasDerivWithinAt_clm_comp' L_op hd1_u).derivWithin (hs t ht)
  have hd4_eq : ∀ t ∈ s, iteratedDerivWithin 4 u s t = L_op (L_op (u t)) := by
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun τ hτ ↦ hd3_eq τ hτ) (hd3_eq t ht)]
    have hd2_u : HasDerivWithinAt (derivWithin u s) (iteratedDerivWithin 2 u s t) s t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hd1_c1.differentiableOn (by decide) t ht).hasDerivWithinAt
    rw [(hasDerivWithinAt_clm_comp' L_op hd2_u).derivWithin (hs t ht), hu_pde t ht]
  exact ⟨hu_c4, hd3_eq, hd4_eq⟩

private theorem phase_space_gronwall_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K) {u v a : ℝ → E}
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    (hv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt v (a t) (Set.Icc 0 T) t)
    (ha : ∀ t ∈ Set.Icc 0 T, ‖a t‖ ≤ K * ‖u t‖) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ≤ (‖u 0‖ + ‖v 0‖) * Real.exp ((1 + K) * T) ∧
      ‖v t‖ ≤ (‖u 0‖ + ‖v 0‖) * Real.exp ((1 + K) * T) := by
  let s : Set ℝ := Set.Icc 0 T
  let Z : ℝ → WithLp 2 (E × E) := fun t ↦ WithLp.toLp 2 (u t, v t)
  let Z' : ℝ → WithLp 2 (E × E) := fun t ↦ WithLp.toLp 2 (v t, a t)
  have hZ_norm (t : ℝ) : ‖Z t‖ = Real.sqrt (‖u t‖ ^ 2 + ‖v t‖ ^ 2) := by
    have hsq : ‖Z t‖ ^ 2 = ‖u t‖ ^ 2 + ‖v t‖ ^ 2 := by simp [Z, WithLp.prod_norm_sq_eq_of_L2]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hZ_deriv : ∀ t ∈ s, HasDerivWithinAt Z (Z' t) s t := fun t ht ↦
    hasDerivWithinAt_clm_comp'
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
      ((hu t ht).prodMk (hv t ht))
  have hZ0 : ‖Z 0‖ ≤ ‖u 0‖ + ‖v 0‖ := by
    have hsq : ‖Z 0‖ ^ 2 ≤ (‖u 0‖ + ‖v 0‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Z, WithLp.toLp_fst, WithLp.toLp_snd]
      nlinarith [norm_nonneg (u 0), norm_nonneg (v 0)]
    nlinarith [norm_nonneg (Z 0), norm_nonneg (u 0), norm_nonneg (v 0)]
  have hZ_bd : ∀ t ∈ s, ‖Z' t‖ ≤ (1 + K) * ‖Z t‖ + 0 := by
    intro t ht
    have h1 : ‖Z' t‖ ≤ ‖v t‖ + ‖a t‖ := by
      have hsq : ‖Z' t‖ ^ 2 ≤ (‖v t‖ + ‖a t‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Z', WithLp.toLp_fst, WithLp.toLp_snd]
        nlinarith [norm_nonneg (v t), norm_nonneg (a t)]
      nlinarith [norm_nonneg (Z' t), norm_nonneg (v t), norm_nonneg (a t)]
    have hu_le : ‖u t‖ ≤ ‖Z t‖ := by
      rw [hZ_norm]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hv_le : ‖v t‖ ≤ ‖Z t‖ := by
      rw [hZ_norm]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have ha_le : ‖a t‖ ≤ K * ‖Z t‖ := (ha t ht).trans (mul_le_mul_of_nonneg_left hu_le hK)
    linarith
  intro t ht
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (Set.left_mem_Icc.2 hT.le) hZ_deriv hZ0 hZ_bd t ht
  rw [sub_zero, abs_of_nonneg ht.1, gronwallBound_of_K_ne_0 (by linarith)] at hg
  simp only [zero_div, zero_mul, add_zero] at hg
  have hZ_le : ‖Z t‖ ≤ (‖u 0‖ + ‖v 0‖) * Real.exp ((1 + K) * T) :=
    hg.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (by positivity))
  exact ⟨(Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
    ((hZ_norm t).symm.trans_le hZ_le),
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans
      ((hZ_norm t).symm.trans_le hZ_le)⟩

/-- **Uniform phase-space and higher-derivative Grönwall bounds** for any solution of
`IsLinearPeridynamicEvolution C hInt T u₀ v₀ u`: with `γ = ∫ |C|` and
`B₀ = (‖u₀‖ + ‖v₀‖) * exp((1 + 2γ) T)`, `‖u t‖ ≤ B₀`, `‖∂_t u t‖ ≤ B₀`, and
`‖∂^k_t u t‖ ≤ (2γ)^{k-1} B₀` for `k = 2, 3, 4` on `[0, T]`. -/
theorem norm_bound_of_isLinearPeridynamicEvolution {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} {hInt : Integrable C (periodicBoxMeasure 2 L)}
    {T : ℝ} {u₀ v₀ : PeriodicSobolev 2 L 2} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u) :
    let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
    let B₀ : ℝ := (‖u₀‖ + ‖v₀‖) * Real.exp ((1 + 2 * γ) * T)
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ≤ B₀ ∧
      ‖derivWithin u (Set.Icc 0 T) t‖ ≤ B₀ ∧
      ‖iteratedDerivWithin 2 u (Set.Icc 0 T) t‖ ≤ (2 * γ) * B₀ ∧
      ‖iteratedDerivWithin 3 u (Set.Icc 0 T) t‖ ≤ (2 * γ) * B₀ ∧
      ‖iteratedDerivWithin 4 u (Set.Icc 0 T) t‖ ≤ (2 * γ) ^ 2 * B₀ := by
  intro γ B₀
  obtain ⟨-, hd3_eq, hd4_eq⟩ := contDiffOn_four_of_isLinearPeridynamicEvolution hu
  rcases hu with ⟨hT, hu_c2, hu0, hv0, hu_pde⟩
  let s : Set ℝ := Set.Icc 0 T
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hT
  have hγ_nn : 0 ≤ γ := integral_nonneg fun _ ↦ abs_nonneg _
  have hd1_c1 : ContDiffOn ℝ 1 (derivWithin u s) s := by
    have h2 := hu_c2
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs] at h2
    exact h2.2.2
  have hv_deriv : ∀ t ∈ s,
      HasDerivWithinAt (derivWithin u s) (iteratedDerivWithin 2 u s t) s t := by
    intro t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hd1_c1.differentiableOn (by decide) t ht).hasDerivWithinAt
  have hps := phase_space_gronwall_bound hT (mul_nonneg zero_le_two hγ_nn)
    (fun t ht ↦ ((hu_c2.of_le one_le_two).differentiableOn (by decide) t ht).hasDerivWithinAt)
    hv_deriv (fun t ht ↦ by rw [hu_pde t ht]; exact norm_linearPeridynamicCLM_le hInt 2 (u t))
  rw [hu0, hv0] at hps
  intro t ht
  obtain ⟨hu_t, hv_t⟩ := hps t ht
  have hd2_t : ‖iteratedDerivWithin 2 u s t‖ ≤ (2 * γ) * B₀ := by
    rw [hu_pde t ht]
    exact (norm_linearPeridynamicCLM_le hInt 2 (u t)).trans
      (mul_le_mul_of_nonneg_left hu_t (by positivity))
  have hd3_t : ‖iteratedDerivWithin 3 u s t‖ ≤ (2 * γ) * B₀ := by
    rw [hd3_eq t ht]
    exact (norm_linearPeridynamicCLM_le hInt 2 (derivWithin u s t)).trans
      (mul_le_mul_of_nonneg_left hv_t (by positivity))
  have hd4_t : ‖iteratedDerivWithin 4 u s t‖ ≤ (2 * γ) ^ 2 * B₀ := by
    rw [hd4_eq t ht, ← hu_pde t ht]
    calc ‖linearPeridynamicCLM C hInt 2 (iteratedDerivWithin 2 u s t)‖
        ≤ (2 * γ) * ‖iteratedDerivWithin 2 u s t‖ := norm_linearPeridynamicCLM_le hInt 2 _
      _ ≤ (2 * γ) * ((2 * γ) * B₀) := mul_le_mul_of_nonneg_left hd2_t (by positivity)
      _ = (2 * γ) ^ 2 * B₀ := by ring
  exact ⟨hu_t, hv_t, hd2_t, hd3_t, hd4_t⟩

/-- Uniqueness of solutions to `IsLinearPeridynamicEvolution C hInt T u₀ v₀`. -/
theorem eq_of_isLinearPeridynamicEvolution {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} {hInt : Integrable C (periodicBoxMeasure 2 L)}
    {T : ℝ} {u₀ v₀ : PeriodicSobolev 2 L 2} {u₁ u₂ : ℝ → PeriodicSobolev 2 L 2}
    (hu₁ : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u₁)
    (hu₂ : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u₂) :
    ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t := by
  let e : ℝ → PeriodicSobolev 2 L 2 := fun t ↦ u₁ t - u₂ t
  rcases hu₁ with ⟨hT, hc₁, hu10, hv10, hpde₁⟩
  rcases hu₂ with ⟨-, hc₂, hu20, hv20, hpde₂⟩
  let s : Set ℝ := Set.Icc 0 T
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hT
  have hd1_1 : ContDiffOn ℝ 1 (derivWithin u₁ s) s := by
    have h := hc₁
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs] at h
    exact h.2.2
  have hd1_2 : ContDiffOn ℝ 1 (derivWithin u₂ s) s := by
    have h := hc₂
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs] at h
    exact h.2.2
  have hd1_e : ∀ τ ∈ s, derivWithin e s τ = derivWithin u₁ s τ - derivWithin u₂ s τ := fun τ hτ ↦
    (((hc₁.of_le one_le_two).differentiableOn (by decide) τ hτ).hasDerivWithinAt.sub
      ((hc₂.of_le one_le_two).differentiableOn (by decide) τ hτ).hasDerivWithinAt).derivWithin
      (hs τ hτ)
  have hv0 : derivWithin e s 0 = 0 := by
    rw [hd1_e 0 (Set.left_mem_Icc.2 hT.le), hv10, hv20, sub_self]
  have he_pde : ∀ t ∈ s, iteratedDerivWithin 2 e s t = linearPeridynamicCLM C hInt 2 (e t) := by
    intro t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hd2_1 : HasDerivWithinAt (derivWithin u₁ s) (iteratedDerivWithin 2 u₁ s t) s t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hd1_1.differentiableOn (by decide) t ht).hasDerivWithinAt
    have hd2_2 : HasDerivWithinAt (derivWithin u₂ s) (iteratedDerivWithin 2 u₂ s t) s t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hd1_2.differentiableOn (by decide) t ht).hasDerivWithinAt
    have hsub_d2 : derivWithin (fun x ↦ derivWithin u₁ s x - derivWithin u₂ s x) s t =
        iteratedDerivWithin 2 u₁ s t - iteratedDerivWithin 2 u₂ s t :=
      (hd2_1.sub hd2_2).derivWithin (hs t ht)
    rw [derivWithin_congr hd1_e (hd1_e t ht), hsub_d2, hpde₁ t ht, hpde₂ t ht, ← map_sub]
  have hbd := norm_bound_of_isLinearPeridynamicEvolution (u₀ := 0) (v₀ := 0) (u := e)
    ⟨hT, hc₁.sub hc₂, by dsimp [e]; rw [hu10, hu20, sub_self], hv0, he_pde⟩
  intro t ht
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using (hbd t ht).1))

/-- Existence of a smooth global trajectory in `PeriodicSobolev 2 L m` (`m : ℕ`) solving
`u''(t) = linearPeridynamicCLM C hInt m (u t)` via the Banach-space operator exponential
on `PeriodicSobolev 2 L m × PeriodicSobolev 2 L m`, together with its projection to
`IsLinearPeridynamicEvolution` on `PeriodicSobolev 2 L 2`. -/
theorem exists_isLinearPeridynamicEvolution_of_sobolev {L : ℝ} [hL : Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 2 ≤ m) (u₀ v₀ : PeriodicSobolev 2 L m) :
    ∃ u_hi : ℝ → PeriodicSobolev 2 L m,
      ContDiff ℝ 2 u_hi ∧
      u_hi 0 = u₀ ∧ deriv u_hi 0 = v₀ ∧
      (∀ t : ℝ, iteratedDeriv 2 u_hi t = linearPeridynamicCLM C hInt m (u_hi t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        ‖u_hi t‖ ≤ (‖u₀‖ + ‖v₀‖) *
          Real.exp ((1 + 2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L)) * T)) ∧
      IsLinearPeridynamicEvolution C hInt T
        (PeriodicSobolev.toLower hm u₀) (PeriodicSobolev.toLower hm v₀)
        (fun t ↦ PeriodicSobolev.toLower hm (u_hi t)) := by
  let E := PeriodicSobolev 2 L m
  let A : E →L[ℝ] E := linearPeridynamicCLM C hInt m
  let G : (E × E) →L[ℝ] (E × E) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ E E)
      (A.comp (ContinuousLinearMap.fst ℝ E E))
  let ev1 : ((E × E) →L[ℝ] (E × E)) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.apply ℝ (E × E) (u₀, v₀))
  let ev2 : ((E × E) →L[ℝ] (E × E)) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.apply ℝ (E × E) (u₀, v₀))
  let u_hi : ℝ → E := fun t ↦ ev1 (NormedSpace.exp (t • G))
  let v_hi : ℝ → E := fun t ↦ ev2 (NormedSpace.exp (t • G))
  have hu_deriv (t : ℝ) : HasDerivAt u_hi (v_hi t) t := by
    change HasDerivAt (fun τ ↦ ev1 (NormedSpace.exp (τ • G))) (ev1 (G * NormedSpace.exp (t • G))) t
    exact ev1.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' G t)
  have hv_deriv (t : ℝ) : HasDerivAt v_hi (A (u_hi t)) t := by
    change HasDerivAt (fun τ ↦ ev2 (NormedSpace.exp (τ • G))) (ev2 (G * NormedSpace.exp (t • G))) t
    exact ev2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' G t)
  have hu_c2 : ContDiff ℝ 2 u_hi := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hu_deriv t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv u_hi = v_hi from funext fun t ↦ (hu_deriv t).deriv,
      show (↑(1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv v_hi = fun t ↦ A (u_hi t) from funext fun t ↦ (hv_deriv t).deriv]
    exact contDiff_zero.2 (A.continuous.comp
      (continuous_iff_continuousAt.2 fun t ↦ (hu_deriv t).differentiableAt.continuousAt))
  have hu0 : u_hi 0 = u₀ := by simp [u_hi, ev1]
  have hv0 : deriv u_hi 0 = v₀ := by rw [(hu_deriv 0).deriv]; simp [v_hi, ev2]
  have hd2_all (t : ℝ) : iteratedDeriv 2 u_hi t = A (u_hi t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv u_hi = v_hi from funext fun τ ↦ (hu_deriv τ).deriv, (hv_deriv t).deriv]
  let s : Set ℝ := Set.Icc 0 T
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hT
  let u_lo : ℝ → PeriodicSobolev 2 L 2 := fun t ↦ PeriodicSobolev.toLower hm (u_hi t)
  have hcomm (w : E) :
      PeriodicSobolev.toLower hm (A w) =
        linearPeridynamicCLM C hInt 2 (PeriodicSobolev.toLower hm w) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_toLower, torusCosCoeff_linearPeridynamicCLM,
        torusCosCoeff_linearPeridynamicCLM, PeriodicSobolev.val_toLower]
    · rw [PeriodicSobolev.val_toLower, torusSinCoeff_linearPeridynamicCLM,
        torusSinCoeff_linearPeridynamicCLM, PeriodicSobolev.val_toLower]
  have hu_lo_sol : IsLinearPeridynamicEvolution C hInt T
      (PeriodicSobolev.toLower hm u₀) (PeriodicSobolev.toLower hm v₀) u_lo := by
    refine ⟨hT, (PeriodicSobolev.toLower hm).contDiff.comp_contDiffOn hu_c2.contDiffOn,
      by simp [u_lo, hu0], ?_, fun t ht ↦ ?_⟩
    · rw [(hasDerivWithinAt_clm_comp' (PeriodicSobolev.toLower hm)
        (hu_deriv 0).hasDerivWithinAt).derivWithin (hs 0 (Set.left_mem_Icc.2 hT.le))]
      simp [v_hi, ev2]
    · have hd1_lo : ∀ τ ∈ s, derivWithin u_lo s τ = PeriodicSobolev.toLower hm (v_hi τ) :=
        fun τ hτ ↦ (hasDerivWithinAt_clm_comp' (PeriodicSobolev.toLower hm)
          (hu_deriv τ).hasDerivWithinAt).derivWithin (hs τ hτ)
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr hd1_lo (hd1_lo t ht),
        (hasDerivWithinAt_clm_comp' (PeriodicSobolev.toLower hm)
          (hv_deriv t).hasDerivWithinAt).derivWithin (hs t ht), hcomm]
  let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  have hγ_nn : 0 ≤ γ := integral_nonneg fun _ ↦ abs_nonneg _
  have hps := phase_space_gronwall_bound hT (mul_nonneg zero_le_two hγ_nn)
    (fun t _ ↦ (hu_deriv t).hasDerivWithinAt) (fun t _ ↦ (hv_deriv t).hasDerivWithinAt)
    (fun t _ ↦ norm_linearPeridynamicCLM_le hInt m (u_hi t))
  rw [hu0, show v_hi 0 = v₀ by simp [v_hi, ev2]] at hps
  exact ⟨u_hi, hu_c2, hu0, hv0, hd2_all, fun t ht ↦ (hps t ht).1, hu_lo_sol⟩

/-! #### Taylor Remainder Estimates for Newmark-$\beta$ and Central Second Differences -/

section TaylorRemainders

private theorem iteratedDerivWithin_eq_of_Icc_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b T : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    {k : ℕ} (hf : ContDiffOn ℝ k f (Set.Icc 0 T)) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    iteratedDerivWithin k f (Set.Icc a b) y = iteratedDerivWithin k f (Set.Icc 0 T) y := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  have hT : 0 < T := lt_of_le_of_lt ha (lt_of_lt_of_le hab hb)
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hf_k : ContDiffOn ℝ k f (Set.Icc 0 T) := hf.of_le (Nat.cast_le.2 (Nat.le_succ k))
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun τ hτ ↦ ih hf_k hτ) (ih hf_k hy)]
    have hdiff := hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.2 (Nat.lt_succ_self k))
      (uniqueDiffOn_Icc hT)
    exact ((hdiff y (hsub hy)).hasDerivWithinAt.mono hsub).derivWithin
      (uniqueDiffOn_Icc hab y hy)

private theorem iteratedDerivWithin_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t₀ sgn dt T : ℝ} (hT : 0 < T) (hdt : 0 < dt)
    (hmap : Set.MapsTo (fun r ↦ t₀ + sgn * r) (Set.Icc 0 dt) (Set.Icc 0 T))
    {k : ℕ} (hf : ContDiffOn ℝ k f (Set.Icc 0 T)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 dt) :
    iteratedDerivWithin k (fun r ↦ f (t₀ + sgn * r)) (Set.Icc 0 dt) τ =
      (sgn ^ k) • iteratedDerivWithin k f (Set.Icc 0 T) (t₀ + sgn * τ) := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    have hf_k : ContDiffOn ℝ k f (Set.Icc 0 T) := hf.of_le (Nat.cast_le.2 (Nat.le_succ k))
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun r hr ↦ ih hf_k hr) (ih hf_k hτ)]
    have hdiff := hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.2 (Nat.lt_succ_self k))
      (uniqueDiffOn_Icc hT)
    have hd_f : HasDerivWithinAt (iteratedDerivWithin k f (Set.Icc 0 T))
        (derivWithin (iteratedDerivWithin k f (Set.Icc 0 T)) (Set.Icc 0 T) (t₀ + sgn * τ))
        (Set.Icc 0 T) (t₀ + sgn * τ) :=
      (hdiff (t₀ + sgn * τ) (hmap hτ)).hasDerivWithinAt
    have hd_arg : HasDerivWithinAt (fun r ↦ t₀ + sgn * r) sgn (Set.Icc 0 dt) τ := by
      simpa using (((hasDerivAt_id τ).const_mul sgn).const_add t₀).hasDerivWithinAt
    rw [pow_succ, mul_smul]
    exact ((hd_f.scomp τ hd_arg hmap).const_smul (sgn ^ k)).derivWithin (uniqueDiffOn_Icc hdt τ hτ)

/-- **Second-order Newmark one-step Taylor remainder (`O(dt³)`)** (`\eqref{eq:Cauchy}`):
for `ContDiffOn ℝ 3 f (Set.Icc 0 T)`, `0 < dt ≤ T`, and `‖f'''‖ ≤ C₃`,
`‖f dt - (f 0 + dt • f'(0) + (dt ^ 2) • ((1 / 2 - β) • f''(0) + β • f''(dt)))‖ ≤
  (1 / 2 + |β|) * C₃ * dt ^ 3`. -/
theorem norm_newmark_taylor_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T dt C₃ : ℝ} (hdt : 0 < dt) (hdtT : dt ≤ T)
    (hf : ContDiffOn ℝ 3 f (Set.Icc 0 T))
    (hC₃ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 3 f (Set.Icc 0 T) t‖ ≤ C₃) (β : ℝ) :
    ‖f dt - (f 0 + dt • derivWithin f (Set.Icc 0 T) 0 +
      (dt ^ 2) • ((1 / 2 - β) • iteratedDerivWithin 2 f (Set.Icc 0 T) 0 +
        β • iteratedDerivWithin 2 f (Set.Icc 0 T) dt))‖ ≤
      (1 / 2 + |β|) * C₃ * dt ^ 3 := by
  have hT : 0 < T := lt_of_lt_of_le hdt hdtT
  have hsub : Set.Icc 0 dt ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hdtT
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 dt := Set.left_mem_Icc.2 hdt.le
  have hdt_mem : dt ∈ Set.Icc 0 dt := Set.right_mem_Icc.2 hdt.le
  have h1 := taylor_mean_remainder_bound (n := 2) (hf.mono hsub) hdt_mem fun y hy ↦ by
    rw [iteratedDerivWithin_eq_of_Icc_subset le_rfl hdt hdtT hf hy]; exact hC₃ y (hsub hy)
  have htay : taylorWithinEval f 2 (Set.Icc 0 dt) 0 dt =
      f 0 + dt • derivWithin f (Set.Icc 0 T) 0 +
        ((1 / 2 : ℝ) * dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hd1 : iteratedDerivWithin 1 f (Set.Icc 0 dt) 0 = derivWithin f (Set.Icc 0 T) 0 := by
      rw [iteratedDerivWithin_eq_of_Icc_subset le_rfl hdt hdtT (hf.of_le (by norm_num)) h0_mem,
        iteratedDerivWithin_one]
    have hd2 : iteratedDerivWithin 2 f (Set.Icc 0 dt) 0 =
        iteratedDerivWithin 2 f (Set.Icc 0 T) 0 :=
      iteratedDerivWithin_eq_of_Icc_subset le_rfl hdt hdtT (hf.of_le (by norm_num)) h0_mem
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDerivWithin_zero, one_smul, Nat.factorial_one, pow_one, sub_zero, hd1,
      Nat.factorial_two, Nat.cast_ofNat, one_div, hd2]
  rw [htay] at h1
  have hdiff_d2 : ‖iteratedDerivWithin 2 f (Set.Icc 0 T) dt -
      iteratedDerivWithin 2 f (Set.Icc 0 T) 0‖ ≤ C₃ * dt := by
    have hd2_diff := hf.differentiableOn_iteratedDerivWithin
      (Nat.cast_lt.2 (by decide : 2 < 3)) (uniqueDiffOn_Icc hT)
    simpa [Real.norm_eq_abs, abs_of_pos hdt, mul_comm] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun y hy ↦ (hd2_diff y (hsub hy)).hasDerivWithinAt.mono hsub)
        (fun y hy ↦ by rw [← iteratedDerivWithin_succ]; exact hC₃ y ⟨hy.1, hy.2.le.trans hdtT⟩)
        dt hdt_mem
  have hsplit : f dt - (f 0 + dt • derivWithin f (Set.Icc 0 T) 0 +
      (dt ^ 2) • ((1 / 2 - β) • iteratedDerivWithin 2 f (Set.Icc 0 T) 0 +
        β • iteratedDerivWithin 2 f (Set.Icc 0 T) dt)) =
      (f dt - (f 0 + dt • derivWithin f (Set.Icc 0 T) 0 +
        ((1 / 2 : ℝ) * dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) 0)) -
      (β * dt ^ 2) • (iteratedDerivWithin 2 f (Set.Icc 0 T) dt -
        iteratedDerivWithin 2 f (Set.Icc 0 T) 0) := by
    rw [sub_smul, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]; module
  have h2 : ‖(β * dt ^ 2) • (iteratedDerivWithin 2 f (Set.Icc 0 T) dt -
      iteratedDerivWithin 2 f (Set.Icc 0 T) 0)‖ ≤ |β| * C₃ * dt ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hdt]
    exact (mul_le_mul_of_nonneg_left hdiff_d2 (by positivity)).trans_eq (by ring)
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  simp only [Nat.factorial_two, Nat.cast_ofNat, sub_zero]; ring

/-- **Central second-difference Taylor remainder (`O(dt²)`)**:
for `ContDiffOn ℝ 4 f (Set.Icc 0 T)`, `0 < dt`, `0 ≤ t_prev`, `t_prev + 2 * dt ≤ T`, and
`‖f^{(4)}‖ ≤ C₄`,
`‖((dt ^ 2)⁻¹) • (f (t_prev + 2 * dt) - (2 : ℝ) • f (t_prev + dt) + f t_prev) -
  f''(t_prev + dt)‖ ≤ (C₄ / 3) * dt ^ 2`. -/
theorem norm_central_second_diff_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T t_prev dt C₄ : ℝ} (ht_prev : 0 ≤ t_prev) (hdt : 0 < dt)
    (ht_next : t_prev + 2 * dt ≤ T) (hf : ContDiffOn ℝ 4 f (Set.Icc 0 T))
    (hC₄ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 4 f (Set.Icc 0 T) t‖ ≤ C₄) :
    ‖((dt ^ 2)⁻¹) • (f (t_prev + 2 * dt) - (2 : ℝ) • f (t_prev + dt) + f t_prev) -
      iteratedDerivWithin 2 f (Set.Icc 0 T) (t_prev + dt)‖ ≤ (C₄ / 3) * dt ^ 2 := by
  have hT : 0 < T := by linarith
  let t₀ := t_prev + dt
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 dt := Set.left_mem_Icc.2 hdt.le
  have hdt_mem : dt ∈ Set.Icc 0 dt := Set.right_mem_Icc.2 hdt.le
  have hmapp : Set.MapsTo (fun r ↦ t₀ + 1 * r) (Set.Icc 0 dt) (Set.Icc 0 T) := fun r hr ↦
    ⟨by dsimp [t₀]; linarith [hr.1], by dsimp [t₀]; linarith [hr.2]⟩
  have hmapm : Set.MapsTo (fun r ↦ t₀ + (-1) * r) (Set.Icc 0 dt) (Set.Icc 0 T) := fun r hr ↦
    ⟨by dsimp [t₀]; linarith [hr.2], by dsimp [t₀]; linarith [hr.1]⟩
  let g_plus : ℝ → E := fun r ↦ f (t₀ + 1 * r)
  let g_minus : ℝ → E := fun r ↦ f (t₀ + (-1) * r)
  have hg_plus_c4 : ContDiffOn ℝ 4 g_plus (Set.Icc 0 dt) :=
    hf.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn) hmapp
  have hg_minus_c4 : ContDiffOn ℝ 4 g_minus (Set.Icc 0 dt) :=
    hf.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn) hmapm
  have hp_rem := taylor_mean_remainder_bound (n := 3) hg_plus_c4 hdt_mem
    fun y hy ↦ by
      change ‖iteratedDerivWithin 4 (fun r ↦ f (t₀ + 1 * r)) (Set.Icc 0 dt) y‖ ≤ C₄
      rw [iteratedDerivWithin_affine hT hdt hmapp hf hy, one_pow, one_smul]; exact hC₄ _ (hmapp hy)
  have hm_rem := taylor_mean_remainder_bound (n := 3) hg_minus_c4 hdt_mem
    fun y hy ↦ by
      change ‖iteratedDerivWithin 4 (fun r ↦ f (t₀ + (-1) * r)) (Set.Icc 0 dt) y‖ ≤ C₄
      rw [iteratedDerivWithin_affine hT hdt hmapm hf hy, norm_smul, Real.norm_eq_abs, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
      exact hC₄ _ (hmapm hy)
  have hp_tay : taylorWithinEval g_plus 3 (Set.Icc 0 dt) 0 dt =
      f t₀ + dt • iteratedDerivWithin 1 f (Set.Icc 0 T) t₀ +
        ((2 : ℝ)⁻¹ * dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) t₀ +
        ((6 : ℝ)⁻¹ * dt ^ 3) • iteratedDerivWithin 3 f (Set.Icc 0 T) t₀ := by
    have hd0 := iteratedDerivWithin_affine (k := 0) hT hdt hmapp (hf.of_le (by norm_num)) h0_mem
    have hd1 := iteratedDerivWithin_affine (k := 1) hT hdt hmapp (hf.of_le (by norm_num)) h0_mem
    have hd2 := iteratedDerivWithin_affine (k := 2) hT hdt hmapp (hf.of_le (by norm_num)) h0_mem
    have hd3 := iteratedDerivWithin_affine (k := 3) hT hdt hmapp (hf.of_le (by norm_num)) h0_mem
    dsimp only [g_plus]
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, hd2, hd3]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul, pow_one, sub_zero, mul_zero, add_zero,
      Nat.factorial_succ]
    norm_num
  have hm_tay : taylorWithinEval g_minus 3 (Set.Icc 0 dt) 0 dt =
      f t₀ - dt • iteratedDerivWithin 1 f (Set.Icc 0 T) t₀ +
        ((2 : ℝ)⁻¹ * dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) t₀ -
        ((6 : ℝ)⁻¹ * dt ^ 3) • iteratedDerivWithin 3 f (Set.Icc 0 T) t₀ := by
    have hd0 := iteratedDerivWithin_affine (k := 0) hT hdt hmapm (hf.of_le (by norm_num)) h0_mem
    have hd1 := iteratedDerivWithin_affine (k := 1) hT hdt hmapm (hf.of_le (by norm_num)) h0_mem
    have hd2 := iteratedDerivWithin_affine (k := 2) hT hdt hmapm (hf.of_le (by norm_num)) h0_mem
    have hd3 := iteratedDerivWithin_affine (k := 3) hT hdt hmapm (hf.of_le (by norm_num)) h0_mem
    dsimp only [g_minus]
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, hd2, hd3]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul, pow_one, sub_zero, mul_zero, add_zero,
      Nat.factorial_succ]
    norm_num; abel
  have hsum_eq : (g_plus dt - taylorWithinEval g_plus 3 (Set.Icc 0 dt) 0 dt) +
      (g_minus dt - taylorWithinEval g_minus 3 (Set.Icc 0 dt) 0 dt) =
      f (t_prev + 2 * dt) - (2 : ℝ) • f t₀ + f t_prev -
        (dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) t₀ := by
    rw [hp_tay, hm_tay, show g_plus dt = f (t_prev + 2 * dt) by dsimp [g_plus, t₀]; ring_nf,
      show g_minus dt = f t_prev by dsimp [g_minus, t₀]; ring_nf,
      show (dt ^ 2 : ℝ) = (2 : ℝ)⁻¹ * dt ^ 2 + (2 : ℝ)⁻¹ * dt ^ 2 by ring, add_smul]
    module
  have h4_bound : ‖f (t_prev + 2 * dt) - (2 : ℝ) • f t₀ + f t_prev -
      (dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) t₀‖ ≤ (C₄ / 3) * dt ^ 4 := by
    rw [← hsum_eq]
    refine (norm_add_le _ _).trans ((add_le_add hp_rem hm_rem).trans_eq ?_)
    have hfact : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfact]; ring
  have hscale : ((dt ^ 2)⁻¹) • (f (t_prev + 2 * dt) - (2 : ℝ) • f t₀ + f t_prev) -
      iteratedDerivWithin 2 f (Set.Icc 0 T) t₀ =
      ((dt ^ 2)⁻¹) • (f (t_prev + 2 * dt) - (2 : ℝ) • f t₀ + f t_prev -
        (dt ^ 2) • iteratedDerivWithin 2 f (Set.Icc 0 T) t₀) := by
    rw [smul_sub, inv_smul_smul₀ (pow_ne_zero 2 hdt.ne')]
  change ‖((dt ^ 2)⁻¹) • (f (t_prev + 2 * dt) - (2 : ℝ) • f t₀ + f t_prev) -
    iteratedDerivWithin 2 f (Set.Icc 0 T) t₀‖ ≤ (C₄ / 3) * dt ^ 2
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hdt]
  exact (mul_le_mul_of_nonneg_left h4_bound (by positivity)).trans_eq (by field_simp [hdt.ne'])

/-- Second-order central difference bound on `f''`:
`‖f''(t_prev + 2 * dt) - 2 • f''(t_prev + dt) + f''(t_prev)‖ ≤ 2 * C₄ * dt ^ 2`. -/
theorem norm_second_diff_second_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T t_prev dt C₄ : ℝ} (ht_prev : 0 ≤ t_prev) (hdt : 0 < dt)
    (ht_next : t_prev + 2 * dt ≤ T) (hf : ContDiffOn ℝ 4 f (Set.Icc 0 T))
    (hC₄ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin 4 f (Set.Icc 0 T) t‖ ≤ C₄) :
    ‖iteratedDerivWithin 2 f (Set.Icc 0 T) (t_prev + 2 * dt) -
      (2 : ℝ) • iteratedDerivWithin 2 f (Set.Icc 0 T) (t_prev + dt) +
      iteratedDerivWithin 2 f (Set.Icc 0 T) t_prev‖ ≤ 2 * C₄ * dt ^ 2 := by
  have hT : 0 < T := by linarith
  let t₀ := t_prev + dt
  let f₂ := iteratedDerivWithin 2 f (Set.Icc 0 T)
  let f₃ := iteratedDerivWithin 3 f (Set.Icc 0 T)
  have hd2_diff := hf.differentiableOn_iteratedDerivWithin
    (Nat.cast_lt.2 (by decide : 2 < 4)) (uniqueDiffOn_Icc hT)
  have hd3_diff := hf.differentiableOn_iteratedDerivWithin
    (Nat.cast_lt.2 (by decide : 3 < 4)) (uniqueDiffOn_Icc hT)
  have hf₃_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → ‖f₃ b - f₃ a‖ ≤ C₄ * (b - a) := by
    intro a b ha hab hb
    have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab), mul_comm] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun y hy ↦ (hd3_diff y (hsub hy)).hasDerivWithinAt.mono hsub)
        (fun y hy ↦ by
          rw [← iteratedDerivWithin_succ]
          exact hC₄ y ⟨ha.trans hy.1, hy.2.le.trans hb⟩)
        b (Set.right_mem_Icc.2 hab)
  let ψ : ℝ → E := fun r ↦ f₂ (t₀ + r) + f₂ (t₀ - r) - (2 : ℝ) • f₂ t₀
  have hψ_deriv : ∀ r ∈ Set.Icc 0 dt,
      HasDerivWithinAt ψ (f₃ (t₀ + r) - f₃ (t₀ - r)) (Set.Icc 0 dt) r := by
    intro r hr
    have hmap_p : Set.MapsTo (fun τ ↦ t₀ + τ) (Set.Icc 0 dt) (Set.Icc 0 T) := fun τ hτ ↦
      ⟨by dsimp [t₀]; linarith [hτ.1], by dsimp [t₀]; linarith [hτ.2]⟩
    have hmap_m : Set.MapsTo (fun τ ↦ t₀ - τ) (Set.Icc 0 dt) (Set.Icc 0 T) := fun τ hτ ↦
      ⟨by dsimp [t₀]; linarith [hτ.2], by dsimp [t₀]; linarith [hτ.1]⟩
    have hd_p : HasDerivWithinAt (fun τ ↦ f₂ (t₀ + τ)) (f₃ (t₀ + r)) (Set.Icc 0 dt) r := by
      have h1 : HasDerivWithinAt f₂ (f₃ (t₀ + r)) (Set.Icc 0 T) (t₀ + r) := by
        simpa [f₂, f₃, iteratedDerivWithin_succ] using
          (hd2_diff (t₀ + r) (hmap_p hr)).hasDerivWithinAt
      have h2 := h1.scomp r ((hasDerivAt_id r).const_add t₀).hasDerivWithinAt hmap_p
      rwa [one_smul] at h2
    have hd_m : HasDerivWithinAt (fun τ ↦ f₂ (t₀ - τ)) (-f₃ (t₀ - r)) (Set.Icc 0 dt) r := by
      have h1 : HasDerivWithinAt f₂ (f₃ (t₀ - r)) (Set.Icc 0 T) (t₀ - r) := by
        simpa [f₂, f₃, iteratedDerivWithin_succ] using
          (hd2_diff (t₀ - r) (hmap_m hr)).hasDerivWithinAt
      have h2 := h1.scomp r ((hasDerivAt_id r).const_sub t₀).hasDerivWithinAt hmap_m
      simpa [Function.comp_def, smul_eq_mul] using h2
    simpa [ψ, sub_eq_add_neg] using (hd_p.add hd_m).sub_const ((2 : ℝ) • f₂ t₀)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (C := C₄ * (2 * dt)) hψ_deriv
    (fun r hr ↦ by
      have h1 := hf₃_lip (t₀ - r) (t₀ + r) (by dsimp [t₀]; linarith [hr.2.le])
        (by linarith [hr.1]) (by dsimp [t₀]; linarith [hr.2.le])
      rw [show (t₀ + r) - (t₀ - r) = 2 * r by ring] at h1
      have hC4_nn : 0 ≤ C₄ := (norm_nonneg _).trans (hC₄ 0 (Set.left_mem_Icc.2 hT.le))
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2.le]) hC4_nn))
    dt (Set.right_mem_Icc.2 hdt.le)
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; simp; module
  have hψdt : ψ dt = iteratedDerivWithin 2 f (Set.Icc 0 T) (t_prev + 2 * dt) -
      (2 : ℝ) • iteratedDerivWithin 2 f (Set.Icc 0 T) (t_prev + dt) +
      iteratedDerivWithin 2 f (Set.Icc 0 T) t_prev := by
    dsimp [ψ, f₂, t₀]
    rw [show t_prev + dt + dt = t_prev + 2 * dt by ring, show t_prev + dt - dt = t_prev by ring]
    abel
  rw [hψ0, sub_zero, hψdt] at hmvt
  exact hmvt.trans_eq (by ring)

end TaylorRemainders

end LinearEvolutionRegularity

/-! ### Part 2. Lemma 3 (`\label{lm:sigma1}`) — Counterexample & Repaired One-Step Error -/

section Lemma3OneStepError

/-- Single-mode cosine element `cos(2π k₀ · x / L)` in `PeriodicSobolev 2 L m`. -/
def cosModeSobolev {L : ℝ} [Fact (0 < L)] (m : ℕ) (k₀ : Fin 2 → ℤ) :
    PeriodicSobolev 2 L m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = k₀ ∨ k = -k₀ then 1 else 0) (fun _ ↦ 0)
    (fun k ↦ by
      by_cases h1 : k = k₀
      · subst h1; simp
      · by_cases h2 : k = -k₀
        · subst h2; simp
        · simp [h1, h2, show -k ≠ k₀ from fun h ↦ h2 (by rw [← h, neg_neg]),
            show -k ≠ -k₀ from fun h ↦ h1 (neg_inj.1 h)])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2])

/-- Cosine Fourier coefficient of `cosModeSobolev m k₀` at mode `k`. -/
@[simp, grind =]
theorem torusCosCoeff_cosModeSobolev {L : ℝ} [Fact (0 < L)] (m : ℕ) (k₀ k : Fin 2 → ℤ) :
    torusCosCoeff (cosModeSobolev (L := L) m k₀).val k = if k = k₀ ∨ k = -k₀ then 1 else 0 := by
  simp [cosModeSobolev]

/-- Sine Fourier coefficient of `cosModeSobolev m k₀` at mode `k`. -/
@[simp, grind =]
theorem torusSinCoeff_cosModeSobolev {L : ℝ} [Fact (0 < L)] (m : ℕ) (k₀ k : Fin 2 → ℤ) :
    torusSinCoeff (cosModeSobolev (L := L) m k₀).val k = 0 := by
  simp [cosModeSobolev]

/-- `cosModeSobolev m k₀` is nonzero in `PeriodicSobolev 2 L m`. -/
theorem cosModeSobolev_ne_zero {L : ℝ} [hL : Fact (0 < L)] (m : ℕ) (k₀ : Fin 2 → ℤ) :
    cosModeSobolev (L := L) m k₀ ≠ 0 := by
  intro h0
  have hc := congrArg (fun w : PeriodicSobolev 2 L m ↦ torusCosCoeff w.val k₀) h0
  rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
    show torusCosCoeff (cosModeSobolev (L := L) m k₀).val k₀ = 1 by simp [cosModeSobolev]] at hc
  linarith

/-- `cosModeSobolev m k₀` is an eigenfunction of `linearPeridynamicCLM C hInt m` with eigenvalue
`peridynamicSymbol L C k₀`. -/
theorem linearPeridynamicCLM_cosModeSobolev {L : ℝ} [hL : Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (m : ℕ) (k₀ : Fin 2 → ℤ) :
    linearPeridynamicCLM C hInt m (cosModeSobolev m k₀) =
      (peridynamicSymbol L C k₀) • cosModeSobolev m k₀ := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_smul, torusCosCoeff_linearPeridynamicCLM,
      torusCosCoeff_smul_periodic hL.out]
    by_cases h1 : k = k₀
    · subst h1; simp [cosModeSobolev]
    · by_cases h2 : k = -k₀
      · subst h2; simp [cosModeSobolev]
      · simp [cosModeSobolev, h1, h2]
  · rw [PeriodicSobolev.val_smul, torusSinCoeff_linearPeridynamicCLM,
      torusSinCoeff_smul_periodic hL.out]
    simp [cosModeSobolev]

/-- Standing-wave cosine evolution `t ↦ cos(√(-σ(k₀)) t) • cosModeSobolev 2 k₀` solves
`IsLinearPeridynamicEvolution C hInt T` with zero initial velocity. -/
theorem isLinearPeridynamicEvolution_cosMode {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (k₀ : Fin 2 → ℤ) (hlam : 0 < -peridynamicSymbol L C k₀) :
    let freq := Real.sqrt (-peridynamicSymbol L C k₀)
    IsLinearPeridynamicEvolution C hInt T (cosModeSobolev 2 k₀) 0
      (fun t ↦ Real.cos (freq * t) • cosModeSobolev 2 k₀) := by
  intro freq
  let lam := -peridynamicSymbol L C k₀
  let u₀ : PeriodicSobolev 2 L 2 := cosModeSobolev 2 k₀
  let u : ℝ → PeriodicSobolev 2 L 2 := fun t ↦ Real.cos (freq * t) • u₀
  have hfreq_sq : freq ^ 2 = lam := Real.sq_sqrt hlam.le
  have hd1 (t : ℝ) : HasDerivAt u ((-freq * Real.sin (freq * t)) • u₀) t := by
    have harg : HasDerivAt (fun τ ↦ freq * τ) freq t := by
      simpa using (hasDerivAt_id t).const_mul freq
    simpa [u, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_cos (freq * t)).comp t harg).smul_const u₀
  have hd2 (t : ℝ) : HasDerivAt (fun τ ↦ (-freq * Real.sin (freq * τ)) • u₀)
      ((-lam * Real.cos (freq * t)) • u₀) t := by
    have harg : HasDerivAt (fun τ ↦ freq * τ) freq t := by
      simpa using (hasDerivAt_id t).const_mul freq
    have hsin : HasDerivAt (fun τ ↦ -freq * Real.sin (freq * τ))
        (-freq * (Real.cos (freq * t) * freq)) t :=
      ((Real.hasDerivAt_sin (freq * t)).comp t harg).const_mul (-freq)
    rw [show -freq * (Real.cos (freq * t) * freq) = -lam * Real.cos (freq * t) by
      calc -freq * (Real.cos (freq * t) * freq) = -(freq ^ 2) * Real.cos (freq * t) := by ring
        _ = -lam * Real.cos (freq * t) := by rw [hfreq_sq]] at hsin
    exact hsin.smul_const u₀
  let s : Set ℝ := Set.Icc 0 T
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hT
  have hd1_eq : ∀ t ∈ s, derivWithin u s t = (-freq * Real.sin (freq * t)) • u₀ := fun t ht ↦
    (hd1 t).hasDerivWithinAt.derivWithin (hs t ht)
  refine ⟨hT, ?_, by simp only [mul_zero, Real.cos_zero, one_smul], ?_, fun t ht ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun t _ ↦ (hd1 t).hasDerivWithinAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    have hc1 : ContDiff ℝ 1 (fun τ ↦ (-freq) • Real.sin (freq * τ)) :=
      ((Real.contDiff_sin (n := 1)).comp ((contDiff_const (n := 1)).mul contDiff_id)).const_smul
        (-freq)
    exact (hc1.smul contDiff_const).contDiffOn.congr fun t ht ↦ by
      simpa [smul_eq_mul] using hd1_eq t ht
  · rw [hd1_eq 0 (Set.left_mem_Icc.2 hT.le)]; simp
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1_eq (hd1_eq t ht),
      (hd2 t).hasDerivWithinAt.derivWithin (hs t ht)]
    dsimp only [u]
    rw [map_smul, linearPeridynamicCLM_cosModeSobolev, smul_smul]
    congr 1; dsimp only [lam]; ring

private theorem cos_lt_one_sub_quarter_div {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Real.cos θ < (1 - θ ^ 2 / 4) / (1 + θ ^ 2 / 4) := by
  have hcos' : deriv Real.cos = fun x ↦ -Real.sin x :=
    funext fun x ↦ (Real.hasDerivAt_cos x).deriv
  have hsin' : deriv Real.sin = Real.cos :=
    funext fun x ↦ (Real.hasDerivAt_sin x).deriv
  have hneg_sin' : deriv (fun x ↦ -Real.sin x) = fun x ↦ -Real.cos x :=
    funext fun x ↦ ((Real.hasDerivAt_sin x).neg).deriv
  have hneg_cos' : deriv (fun x ↦ -Real.cos x) = Real.sin :=
    funext fun x ↦ by simp
  have hcos_le : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 5 / 24 := by
    have hrem := taylor_mean_remainder_bound (f := Real.cos) (a := 0) (b := θ) (C := 1) (x := θ)
      (n := 4) ((Real.contDiff_cos (n := 5)).contDiffOn) (Set.right_mem_Icc.2 hθ0.le)
      fun y hy ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ0)
          ((Real.contDiff_cos (n := 5)).contDiffAt) hy]
        have hd5 : iteratedDeriv 5 Real.cos y = -Real.sin y := by
          rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
            iteratedDeriv_one, hcos', hneg_sin', hneg_cos', hsin', hcos']
        rw [hd5, Real.norm_eq_abs, abs_neg]
        exact Real.abs_sin_le_one y
    have htay : taylorWithinEval Real.cos 4 (Set.Icc 0 θ) 0 θ =
        1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hd1 : iteratedDerivWithin 1 Real.cos (Set.Icc 0 θ) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ0)
          ((Real.contDiff_cos (n := 1)).contDiffAt) ⟨le_rfl, hθ0.le⟩,
          iteratedDeriv_one, hcos']; simp
      have hd2 : iteratedDerivWithin 2 Real.cos (Set.Icc 0 θ) 0 = -1 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ0)
          ((Real.contDiff_cos (n := 2)).contDiffAt) ⟨le_rfl, hθ0.le⟩,
          iteratedDeriv_succ, iteratedDeriv_one, hcos', hneg_sin']; simp
      have hd3 : iteratedDerivWithin 3 Real.cos (Set.Icc 0 θ) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ0)
          ((Real.contDiff_cos (n := 3)).contDiffAt) ⟨le_rfl, hθ0.le⟩,
          iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          hcos', hneg_sin', hneg_cos']; simp
      have hd4 : iteratedDerivWithin 4 Real.cos (Set.Icc 0 θ) 0 = 1 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ0)
          ((Real.contDiff_cos (n := 4)).contDiffAt) ⟨le_rfl, hθ0.le⟩,
          iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          hcos', hneg_sin', hneg_cos', hsin']; simp
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, Real.cos_zero, smul_eq_mul, pow_one,
        sub_zero, hd1, hd2, Nat.factorial_succ, hd3, hd4]
      norm_num; ring
    rw [htay, Real.norm_eq_abs, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num,
      sub_zero, one_mul, show θ ^ (4 + 1) = θ ^ 5 by rfl] at hrem
    linarith [(abs_le.1 hrem).2]
  rw [lt_div_iff₀ (by positivity)]
  have hθ2_le : θ ^ 2 ≤ 1 := by nlinarith
  have hθ4_pos : 0 < θ ^ 4 := pow_pos hθ0 4
  have hθ5_le : θ ^ 5 ≤ θ ^ 4 := by
    calc θ ^ 5 = θ ^ 4 * θ := by ring
      _ ≤ θ ^ 4 * 1 := mul_le_mul_of_nonneg_left hθ1 hθ4_pos.le
      _ = θ ^ 4 := mul_one _
  have hθ6_le : θ ^ 6 ≤ θ ^ 4 := by
    calc θ ^ 6 = θ ^ 4 * θ ^ 2 := by ring
      _ ≤ θ ^ 4 * 1 := mul_le_mul_of_nonneg_left hθ2_le hθ4_pos.le
      _ = θ ^ 4 := mul_one _
  have hθ7_le : θ ^ 7 ≤ θ ^ 4 := by
    calc θ ^ 7 = θ ^ 5 * θ ^ 2 := by ring
      _ ≤ θ ^ 4 * 1 := mul_le_mul hθ5_le hθ2_le (sq_nonneg _) hθ4_pos.le
      _ = θ ^ 4 := mul_one _
  have hpoly :
      (1 - θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 5 / 24) * (1 + θ ^ 2 / 4) < 1 - θ ^ 2 / 4 := by
    rw [show (1 - θ ^ 2 / 2 + θ ^ 4 / 24 + θ ^ 5 / 24) * (1 + θ ^ 2 / 4) =
      1 - θ ^ 2 / 4 - θ ^ 4 / 12 + θ ^ 5 / 24 + θ ^ 6 / 96 + θ ^ 7 / 96 by ring]
    linarith
  exact (mul_le_mul_of_nonneg_right hcos_le (by positivity)).trans_lt hpoly

/-- **Counterexample to Lemma 3 (`\label{lm:sigma1}`, `\eqref{eq:normsigma1}`) at fixed
$\Delta t > 0$**:
for `tentMicromodulus L δ` (`0 < δ < L / 2`), initial displacement `u₀(x) = cos(2π x₁ / L)`,
`v₀ = 0`, `β = 1 / 4`, and a fixed small `dt > 0`, `‖uSeq 1 - projSNSobolev N (u dt)‖` is
strictly positive and independent of `N ≥ 1`, refuting `≤ M * (L / N)^2 * (‖u₀‖ + ‖v₀‖)` for all
`N ≥ 1` without a `dt³ ≤ C (Δx)²` coupling. -/
theorem exists_not_lemma3_fixed_dt {L δ T : ℝ} [hL : Fact (0 < L)]
    (hδ : 0 < δ) (_hδL : δ < L / 2) (hT : 0 < T) :
    let C := tentMicromodulus L δ
    let hInt := integrable_tentMicromodulus L δ
    ∃ (β dt : ℝ) (u₀ v₀ : PeriodicSobolev 2 L 2) (u : ℝ → PeriodicSobolev 2 L 2),
      0 ≤ β ∧ β ≤ 1 / 2 ∧ 0 < dt ∧ dt ≤ T ∧
      IsLinearPeridynamicEvolution C hInt T u₀ v₀ u ∧
      ¬ ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N u₀ → vSeq 0 = projSNSobolev N v₀ →
        ‖uSeq 1 - projSNSobolev N (u dt)‖ ≤ M * (L / (N : ℝ)) ^ 2 * (‖u₀‖ + ‖v₀‖) := by
  intro C hInt
  let k₁₀ : Fin 2 → ℤ := ![1, 0]
  have hk₁₀_ne0 : k₁₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k₁₀] at this
  let lam : ℝ := -peridynamicSymbol L C k₁₀
  have hlam_pos : 0 < lam := neg_peridynamicSymbol_tentMicromodulus_pos hL.out hδ hk₁₀_ne0
  let freq : ℝ := Real.sqrt lam
  have hfreq_pos : 0 < freq := Real.sqrt_pos.2 hlam_pos
  have hfreq_sq : freq ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  let dt : ℝ := min T freq⁻¹
  have hdt_pos : 0 < dt := lt_min hT (inv_pos.2 hfreq_pos)
  have hdt_le_T : dt ≤ T := min_le_left _ _
  let u₀ : PeriodicSobolev 2 L 2 := cosModeSobolev 2 k₁₀
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 (cosModeSobolev_ne_zero 2 k₁₀)
  let u : ℝ → PeriodicSobolev 2 L 2 := fun t ↦ Real.cos (freq * t) • u₀
  refine ⟨1 / 4, dt, u₀, 0, u, by norm_num, by norm_num, hdt_pos, hdt_le_T,
    isLinearPeridynamicEvolution_cosMode hT C hInt k₁₀ hlam_pos, ?_⟩
  rintro ⟨M, hM, hbound⟩
  let θ : ℝ := freq * dt
  have hθ_pos : 0 < θ := mul_pos hfreq_pos hdt_pos
  have hθ_le1 : θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hfreq_pos.le).trans_eq
      (mul_inv_cancel₀ hfreq_pos.ne')
  have hθ_sq : lam * dt ^ 2 = θ ^ 2 := by dsimp only [θ]; rw [mul_pow, hfreq_sq]
  let c : ℝ := (1 - θ ^ 2 / 4) / (1 + θ ^ 2 / 4)
  have hgap : 0 < (c - Real.cos θ) * ‖u₀‖ :=
    mul_pos (sub_pos.2 (cos_lt_one_sub_quarter_div hθ_pos hθ_le1)) hu₀_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.sqrt (M * ‖u₀‖ / ((c - Real.cos θ) * ‖u₀‖)) * L)
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have hk₁₀_mem : k₁₀ ∈ freqBox 2 N := by
    rw [mem_freqBox_iff]; intro i; fin_cases i <;> simp [k₁₀]; omega
  have hproj_u0 : projSNSobolev N u₀ = u₀ := by
    rw [← memTrigPoly_iff_projSNSobolev_eq, memTrigPoly_iff]
    intro k hk
    have h1 : k ≠ k₁₀ := fun h ↦ hk (h ▸ hk₁₀_mem)
    have h2 : k ≠ -k₁₀ := fun h ↦ hk (by simpa [h] using neg_mem_freqBox_iff.2 hk₁₀_mem)
    simp [u₀, cosModeSobolev, h1, h2]
  obtain ⟨⟨uSeq, vSeq⟩, ⟨hseq, huSeq0, hvSeq0⟩, _⟩ :=
    existsUnique_newmarkPeridynamicSeq C hInt (tentMicromodulus_nonneg L δ)
      2 N (by norm_num : (0 : ℝ) ≤ 1 / 4) dt (projSNSobolev N u₀) (projSNSobolev N 0)
  dsimp only at huSeq0 hvSeq0
  have hLN_u0 : discretePeridynamicCLM C hInt 2 N u₀ = (-lam) • u₀ := by
    rw [discretePeridynamicCLM_apply, linearPeridynamicCLM_cosModeSobolev, map_smul, hproj_u0]
    simp [lam]
  have huSeq1_eq : uSeq 1 = c • u₀ := by
    have h0 := ((isNewmarkPeridynamicSeq_iff C hInt 2 N (1 / 4) dt uSeq vSeq).1 hseq 0).1
    rw [huSeq0, hvSeq0, hproj_u0, map_zero, smul_zero, add_zero] at h0
    let A := ContinuousLinearMap.id ℝ (PeriodicSobolev 2 L 2) - ((1 / 4 : ℝ) * dt ^ 2) •
      discretePeridynamicCLM C hInt 2 N
    have hA1 : A (uSeq 1) = (1 - θ ^ 2 / 4) • u₀ := by
      simp only [A, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      conv_lhs => lhs; rw [h0]
      rw [hLN_u0, zero_add, smul_add, smul_smul, smul_smul,
        show dt ^ 2 * (1 / 2 - 1 / 4) * -lam = -(θ ^ 2 / 4) by linarith]
      module
    have hAc : A (c • u₀) = (1 - θ ^ 2 / 4) • u₀ := by
      simp only [A, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_smul, hLN_u0]
      conv_lhs => arg 2; lhs; rw [← one_smul ℝ u₀]
      rw [smul_smul, ← sub_smul, smul_smul]
      congr 1; dsimp only [c]
      have hden : 1 + θ ^ 2 / 4 ≠ 0 := by positivity
      rw [show (1 / 4 : ℝ) * dt ^ 2 * -lam = -(θ ^ 2 / 4) by linarith]; field_simp [hden]; ring
    calc uSeq 1
        = newmarkResolventCLM C hInt (tentMicromodulus_nonneg L δ) 2 N (by norm_num) dt
            (A (uSeq 1)) := (newmarkResolventCLM_sub_smul_apply _ _ _ 2 N _ dt (uSeq 1)).symm
      _ = newmarkResolventCLM C hInt (tentMicromodulus_nonneg L δ) 2 N (by norm_num) dt
            (A (c • u₀)) := by rw [hA1, hAc]
      _ = c • u₀ := newmarkResolventCLM_sub_smul_apply _ _ _ 2 N _ dt (c • u₀)
  have hbd := hbound hN1 hseq huSeq0 hvSeq0
  dsimp only at hbd
  have hproj_udt : projSNSobolev N (u dt) = Real.cos θ • u₀ := by
    dsimp only [u, θ]; rw [map_smul, hproj_u0]
  rw [huSeq1_eq, hproj_udt, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sub_pos.2 (cos_lt_one_sub_quarter_div hθ_pos hθ_le1)), norm_zero, add_zero] at hbd
  have hN_gt : Real.sqrt (M * ‖u₀‖ / ((c - Real.cos θ) * ‖u₀‖)) * L < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
  have hsq_gt :=
    pow_lt_pow_left₀ hN_gt (mul_nonneg (Real.sqrt_nonneg _) hL.out.le) (by decide : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_gt
  have hlt : M * (L / (N : ℝ)) ^ 2 * ‖u₀‖ < (c - Real.cos θ) * ‖u₀‖ := by
    have hdiv : (M * ‖u₀‖ * L ^ 2) / ((c - Real.cos θ) * ‖u₀‖) < (N : ℝ) ^ 2 := by
      simpa [div_mul_eq_mul_div] using hsq_gt
    have hmul := (div_lt_iff₀ hgap).1 hdiv
    rw [div_pow, show M * (L ^ 2 / (N : ℝ) ^ 2) * ‖u₀‖ =
      (M * ‖u₀‖ * L ^ 2) / (N : ℝ) ^ 2 by ring, div_lt_iff₀ (sq_pos_of_pos hN_pos)]
    linarith
  linarith

/-- **Repaired Lemma 3 (`\label{lm:sigma1}`, `\eqref{eq:normsigma1}`)**:
for `0 ≤ β ≤ 1 / 2`, `0 < dt ≤ T`, and initial discrete data `uSeq 0 = P_N u₀`,
`vSeq 0 = P_N v₀`, there exists `M > 0` independent of `N ≥ 1` and `dt` such that
`‖uSeq 1 - projSNSobolev N (u dt)‖ ≤ M * dt ^ 3 * (‖u₀‖ + ‖v₀‖)` and
`‖uSeq 1 - projSNSobolev N (u dt)‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 3) * (‖u₀‖ + ‖v₀‖)`. -/
theorem lemma3_oneStep_projection_error {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {β : ℝ} (hβ_lo : 0 ≤ β) (_hβ_hi : β ≤ 1 / 2)
    {u₀ v₀ : PeriodicSobolev 2 L 2} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u) :
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt → dt ≤ T →
      ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N u₀ → vSeq 0 = projSNSobolev N v₀ →
        ‖uSeq 1 - projSNSobolev N (u dt)‖ ≤ M * dt ^ 3 * (‖u₀‖ + ‖v₀‖) ∧
        ‖uSeq 1 - projSNSobolev N (u dt)‖ ≤
          M * ((L / (N : ℝ)) ^ 2 + dt ^ 3) * (‖u₀‖ + ‖v₀‖) := by
  let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  have hγ_nn : 0 ≤ γ := integral_nonneg fun _ ↦ abs_nonneg _
  let M : ℝ := (1 / 2 + β) * (2 * γ) * Real.exp ((1 + 2 * γ) * T) + 1
  refine ⟨M, by positivity, fun {N} _hN {dt} hdt hdtT {uSeq vSeq} hseq huSeq0 hvSeq0 ↦ ?_⟩
  obtain ⟨hu_c4, -, -⟩ := contDiffOn_four_of_isLinearPeridynamicEvolution hu
  have hbd := norm_bound_of_isLinearPeridynamicEvolution hu
  rcases hu with ⟨hT, -, hu0, hv0, hu_pde⟩
  let C₃ : ℝ := (2 * γ) * ((‖u₀‖ + ‖v₀‖) * Real.exp ((1 + 2 * γ) * T))
  have hrem := norm_newmark_taylor_remainder_le (f := u) (T := T) (dt := dt) (C₃ := C₃)
    hdt hdtT (hu_c4.of_le (by norm_num)) (fun t ht ↦ (hbd t ht).2.2.2.1) β
  rw [hu0, hv0, hu_pde 0 (Set.left_mem_Icc.2 hT.le),
    hu_pde dt ⟨hdt.le, hdtT⟩, abs_of_nonneg hβ_lo] at hrem
  let L_lin := linearPeridynamicCLM C hInt 2
  let L_N := discretePeridynamicCLM C hInt 2 N
  let P_N := projSNSobolev (d := 2) (L := L) (m := 2) N
  let R₁ := u dt - (u₀ + dt • v₀ +
    (dt ^ 2) • ((1 / 2 - β) • L_lin u₀ + β • L_lin (u dt)))
  have hPN_udt : P_N (u dt) = P_N u₀ + dt • P_N v₀ +
      (dt ^ 2) • ((1 / 2 - β) • L_N (P_N u₀) + β • L_N (P_N (u dt))) + P_N R₁ := by
    have hudt_eq : u dt = u₀ + dt • v₀ +
        (dt ^ 2) • ((1 / 2 - β) • L_lin u₀ + β • L_lin (u dt)) + R₁ := by dsimp only [R₁]; abel
    have hmap := congrArg P_N hudt_eq
    simp only [map_add, map_smul] at hmap
    rwa [← discretePeridynamicCLM_projSNSobolev C hInt 2 N u₀,
      ← discretePeridynamicCLM_projSNSobolev C hInt 2 N (u dt)] at hmap
  have huSeq1 : uSeq 1 = P_N u₀ + dt • P_N v₀ +
      (dt ^ 2) • ((1 / 2 - β) • L_N (P_N u₀) + β • L_N (uSeq 1)) := by
    have h0 := ((isNewmarkPeridynamicSeq_iff C hInt 2 N β dt uSeq vSeq).1 hseq 0).1
    rwa [huSeq0, hvSeq0] at h0
  let σ₁ : PeriodicSobolev 2 L 2 := uSeq 1 - P_N (u dt)
  have hres_eq : (ContinuousLinearMap.id ℝ (PeriodicSobolev 2 L 2) -
      (β * dt ^ 2) • L_N) σ₁ = -P_N R₁ := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    dsimp only [σ₁]
    conv_lhs => lhs; rw [huSeq1, hPN_udt]
    simp only [map_sub, smul_add, smul_smul]; module
  have hσ₁_norm : ‖σ₁‖ ≤ (1 / 2 + β) * C₃ * dt ^ 3 := by
    rw [show σ₁ = newmarkResolventCLM C hInt hNonneg 2 N hβ_lo dt (-P_N R₁) by
      rw [← hres_eq, newmarkResolventCLM_sub_smul_apply]]
    exact (norm_newmarkResolventCLM_le C hInt hNonneg 2 N hβ_lo dt _).trans
      ((norm_neg _).trans_le
        ((norm_projSNSobolev_le N R₁).trans (by simpa [R₁, L_lin, hu0] using hrem)))
  have hbound1 : ‖uSeq 1 - projSNSobolev N (u dt)‖ ≤ M * dt ^ 3 * (‖u₀‖ + ‖v₀‖) := by
    refine hσ₁_norm.trans ?_
    rw [show (1 / 2 + β) * C₃ * dt ^ 3 =
      ((1 / 2 + β) * (2 * γ) * Real.exp ((1 + 2 * γ) * T)) * dt ^ 3 * (‖u₀‖ + ‖v₀‖) by
      dsimp only [C₃]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (pow_nonneg hdt.le 3))
      (by positivity)
  refine ⟨hbound1, hbound1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
    (by positivity)

end Lemma3OneStepError

end Papers.arxiv_2102_06485
