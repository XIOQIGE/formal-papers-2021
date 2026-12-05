module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2102_06485.SobolevNonlinearOp

import Papers.arxiv_2102_06485.LinearEvolutionRegularity
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Semi-Discrete Spectral Convergence for the 2D Periodic Peridynamic Model

This module formalizes the $O((\Delta x)^{s - 1})$ convergence proofs for Theorem 1
(`\label{th:convergence}`, `\eqref{eq:order_conv}`) in both the linear ($r = 1$, $s \ge 1$)
and nonlinear odd-power ($r \ge 1$ odd, $s > 1$) regimes in two spatial dimensions from Luciano
Lopez and Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear peridynamic
model on a 2D lamina"* (`arXiv:2102.06485v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.06485».norm_phase_le_of_second_deriv_bound`:
  phase-space Grönwall inequality in $H^1_p(V) \times H^1_p(V)$ for second-order evolution
  errors.
* `Papers.«arxiv-2102.06485».theorem1_semiDiscrete_convergence_linear`:
  $O((\Delta x)^{s - 1})$ semi-discrete convergence in $X_1$ for the linear model ($r = 1$) across
  all real Sobolev orders $s \ge 1$.
* `Papers.«arxiv-2102.06485».theorem1_semiDiscrete_convergence_nonlinear`:
  $O((\Delta x)^{s' - 1})$ ($1 \le s' < s$) semi-discrete convergence in $X_1$ for the nonlinear
  odd-power model ($r \ge 1$ odd) across all real Sobolev orders $s > 1$ in two spatial dimensions.

## Source correspondence

* `arXiv:2102.06485v1`, Section 2.1 (`\label{sec:spectral}`, lines 526--540):
  * `\label{th:convergence}` (`\eqref{eq:order_conv}`):
    `norm_phase_le_of_second_deriv_bound`, `theorem1_semiDiscrete_convergence_linear`,
    `theorem1_semiDiscrete_convergence_nonlinear`

## Formalization Notes

* See `Papers.arxiv-2102.06485.SemiDiscreteScheme` (`README.md#formalization-notes`) for the
  projected forcing requirement in `\eqref{eq:scheme}` and the $H^s_p(V)$ norm interpretation in
  `\eqref{eq:order_conv}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2102_06485

/-! ### Part 3. Phase-Space Grönwall Bound and Linear Convergence (`r = 1`, `s ≥ 1`) -/

section LinearConvergence

/-- Phase-space Grönwall estimate in `H^1_p × H^1_p`: if `e : ℝ → PeriodicSobolev 2 L 1` is `C^2`
on `[0, t₁]` with `e 0 = 0`, `∂_t e 0 = 0`, and
`‖∂²_t e(t)‖ ≤ K * √(‖e(t)‖² + ‖∂_t e(t)‖²) + ε` (`0 ≤ K`, `0 ≤ ε`), then
`√(‖e(t)‖² + ‖∂_t e(t)‖²) ≤ ε * t₁ * exp((1 + K) * t₁)` for all `t ∈ [0, t₁]`. -/
theorem norm_phase_le_of_second_deriv_bound {L t₁ K ε : ℝ} [Fact (0 < L)]
    (ht₁ : 0 < t₁) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    {e : ℝ → PeriodicSobolev 2 L 1} (he : ContDiffOn ℝ 2 e (Set.Icc 0 t₁))
    (he0 : e 0 = 0) (hv0 : derivWithin e (Set.Icc 0 t₁) 0 = 0)
    (hacc : ∀ t ∈ Set.Icc 0 t₁,
      ‖iteratedDerivWithin 2 e (Set.Icc 0 t₁) t‖ ≤
        K * Real.sqrt (‖e t‖ ^ 2 + ‖derivWithin e (Set.Icc 0 t₁) t‖ ^ 2) + ε) :
    ∀ t ∈ Set.Icc 0 t₁,
      Real.sqrt (‖e t‖ ^ 2 + ‖derivWithin e (Set.Icc 0 t₁) t‖ ^ 2) ≤
        ε * t₁ * Real.exp ((1 + K) * t₁) := by
  let Z : ℝ → WithLp 2 (PeriodicSobolev 2 L 1 × PeriodicSobolev 2 L 1) := fun t ↦
    WithLp.toLp 2 (e t, derivWithin e (Set.Icc 0 t₁) t)
  let Z' : ℝ → WithLp 2 (PeriodicSobolev 2 L 1 × PeriodicSobolev 2 L 1) := fun t ↦
    WithLp.toLp 2 (derivWithin e (Set.Icc 0 t₁) t, iteratedDerivWithin 2 e (Set.Icc 0 t₁) t)
  have hZ_norm (t : ℝ) :
      ‖Z t‖ = Real.sqrt (‖e t‖ ^ 2 + ‖derivWithin e (Set.Icc 0 t₁) t‖ ^ 2) := by
    have hsq : ‖Z t‖ ^ 2 = ‖e t‖ ^ 2 + ‖derivWithin e (Set.Icc 0 t₁) t‖ ^ 2 := by
      simp [Z, WithLp.prod_norm_sq_eq_of_L2]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hudiff := uniqueDiffOn_Icc ht₁
  have hZ_deriv : ∀ t ∈ Set.Icc 0 t₁, HasDerivWithinAt Z (Z' t) (Set.Icc 0 t₁) t := by
    intro t ht
    have hd1 : HasDerivWithinAt e (derivWithin e (Set.Icc 0 t₁) t) (Set.Icc 0 t₁) t :=
      ((he.of_le one_le_two).differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have he_succ : ContDiffOn ℝ ((1 : ℕ) + 1) e (Set.Icc 0 t₁) := he
    have hv_c1 : ContDiffOn ℝ 1 (derivWithin e (Set.Icc 0 t₁)) (Set.Icc 0 t₁) :=
      ((contDiffOn_succ_iff_derivWithin hudiff).1 he_succ).2.2
    have hd2 : HasDerivWithinAt (derivWithin e (Set.Icc 0 t₁))
        (iteratedDerivWithin 2 e (Set.Icc 0 t₁) t) (Set.Icc 0 t₁) t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hv_c1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (PeriodicSobolev 2 L 1)
      (PeriodicSobolev 2 L 1)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      (hd1.prodMk hd2)
  have hZ0 : ‖Z 0‖ ≤ 0 := by simp [Z, he0, hv0]
  have hZ_bound : ∀ t ∈ Set.Icc 0 t₁, ‖Z' t‖ ≤ (1 + K) * ‖Z t‖ + ε := by
    intro t ht
    have h1 : ‖Z' t‖ ≤ ‖derivWithin e (Set.Icc 0 t₁) t‖ +
        ‖iteratedDerivWithin 2 e (Set.Icc 0 t₁) t‖ := by
      have hsq : ‖Z' t‖ ^ 2 ≤ (‖derivWithin e (Set.Icc 0 t₁) t‖ +
          ‖iteratedDerivWithin 2 e (Set.Icc 0 t₁) t‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [Z', WithLp.toLp_fst, WithLp.toLp_snd]
        nlinarith [norm_nonneg (derivWithin e (Set.Icc 0 t₁) t),
          norm_nonneg (iteratedDerivWithin 2 e (Set.Icc 0 t₁) t)]
      nlinarith [norm_nonneg (Z' t), norm_nonneg (derivWithin e (Set.Icc 0 t₁) t),
        norm_nonneg (iteratedDerivWithin 2 e (Set.Icc 0 t₁) t)]
    have h2 : ‖derivWithin e (Set.Icc 0 t₁) t‖ ≤ ‖Z t‖ := by
      rw [hZ_norm]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h3 := hacc t ht
    rw [← hZ_norm] at h3
    linarith
  intro t ht
  rw [← hZ_norm]
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (Set.left_mem_Icc.2 ht₁.le) hZ_deriv hZ0 hZ_bound t ht
  rw [sub_zero, abs_of_nonneg ht.1] at hg
  refine hg.trans ((TauCeti.gronwallBound_zero_le_mul_exp (by linarith) hε).trans ?_)
  have ht_le : t ≤ t₁ := ht.2
  have hexp : Real.exp ((1 + K) * t) ≤ Real.exp ((1 + K) * t₁) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht_le (by linarith))
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht_le hε) hexp
    (Real.exp_pos _).le (mul_nonneg hε ht₁.le)

private theorem iteratedDerivWithin_two_Icc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ T : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) {f : ℝ → E}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 t₁) :
    iteratedDerivWithin 2 f (Set.Icc 0 t₁) t = iteratedDerivWithin 2 f (Set.Icc 0 T) t := by
  have hsub : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁T
  have hudiff1 := uniqueDiffOn_Icc ht₁
  have hudiffT := uniqueDiffOn_Icc (ht₁.trans_le ht₁T)
  have hd1 : ∀ τ ∈ Set.Icc 0 t₁,
      derivWithin f (Set.Icc 0 t₁) τ = derivWithin f (Set.Icc 0 T) τ := fun τ hτ ↦
    (((hf.of_le one_le_two).differentiableOn (by norm_num) τ (hsub hτ)).hasDerivWithinAt.mono
      hsub).derivWithin (hudiff1 τ hτ)
  have hf1_T : ContDiffOn ℝ 1 (derivWithin f (Set.Icc 0 T)) (Set.Icc 0 T) :=
    ((contDiffOn_succ_iff_derivWithin hudiffT).1 (hf : ContDiffOn ℝ (1 + 1) _ _)).2.2
  have hd2_T : HasDerivWithinAt (derivWithin f (Set.Icc 0 T))
      (iteratedDerivWithin 2 f (Set.Icc 0 T) t) (Set.Icc 0 T) t := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hf1_T.differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact ((hd2_T.mono hsub).congr hd1 (hd1 t ht)).derivWithin (hudiff1 t ht)

private theorem eN_second_deriv_val_eq {T t₁ L s : ℝ} [Fact (0 < L)]
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (h1s : 1 ≤ s) (N : ℕ)
    {C : UnitAddTorus (Fin 2) → ℝ} {r : ℕ}
    {b_ext : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L)}
    {u₀ v₀ : PeriodicSobolevReal 2 L s}
    {u : ℝ → PeriodicSobolevReal 2 L s}
    {uN : ℝ → PeriodicSobolev 2 L 1}
    (hu_sol : IsPeriodicPeridynamicSolution T L s h1s C r b_ext u₀ v₀ u)
    (huN_sol : IsProjectedSpectralSemiDiscreteSolution T L N C r b_ext
      (PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) u₀))
      (PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) v₀)) uN) :
    let u₁ : ℝ → PeriodicSobolev 2 L 1 := fun t ↦
      PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t))
    let eN : ℝ → PeriodicSobolev 2 L 1 := fun t ↦ projSNSobolev N (u₁ t) - uN t
    ContDiffOn ℝ 2 eN (Set.Icc 0 t₁) ∧
      eN 0 = 0 ∧
      derivWithin eN (Set.Icc 0 t₁) 0 = 0 ∧
      ∀ t ∈ Set.Icc 0 t₁,
        (iteratedDerivWithin 2 eN (Set.Icc 0 t₁) t).val =
          projSNL2 N (periodicPeridynamicL2 L C r (u t).val -
            periodicPeridynamicL2 L C r (uN t).val) := by
  rw [isPeriodicPeridynamicSolution_def] at hu_sol
  rw [isProjectedSpectralSemiDiscreteSolution_def] at huN_sol
  rcases hu_sol with ⟨-, hu_c1, hu1_c2_T, hu0, hv0, hu_pde⟩
  rcases huN_sol with ⟨-, huN_c2_T, -, huN0, hvN0, huN_pde⟩
  have hsub : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁T
  let h1_emb : PeriodicSobolevReal 2 L s →L[ℝ] PeriodicSobolev 2 L 1 :=
    (PeriodicSobolevReal.equivNat 2 L 1).toLinearIsometry.toContinuousLinearMap.comp
      (PeriodicSobolevReal.toLower (by exact_mod_cast h1s))
  have hh1_emb_apply (w : PeriodicSobolevReal 2 L s) :
      h1_emb w = PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) w) := rfl
  let u₁ : ℝ → PeriodicSobolev 2 L 1 := fun t ↦ h1_emb (u t)
  have hu1_fun_eq :
      (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t))) = u₁ :=
    funext fun t ↦ (hh1_emb_apply (u t)).symm
  rw [hu1_fun_eq] at hu1_c2_T hu_pde
  have hu1_c2 : ContDiffOn ℝ 2 u₁ (Set.Icc 0 t₁) := hu1_c2_T.mono hsub
  have huN_c2 : ContDiffOn ℝ 2 uN (Set.Icc 0 t₁) := huN_c2_T.mono hsub
  let pN : ℝ → PeriodicSobolev 2 L 1 := fun t ↦ projSNSobolev N (u₁ t)
  let eN : ℝ → PeriodicSobolev 2 L 1 := fun t ↦ pN t - uN t
  have hpN_c2 : ContDiffOn ℝ 2 pN (Set.Icc 0 t₁) :=
    (projSNSobolev N).contDiff.comp_contDiffOn hu1_c2
  have heN_c2 : ContDiffOn ℝ 2 eN (Set.Icc 0 t₁) := hpN_c2.sub huN_c2
  have hudiff := uniqueDiffOn_Icc ht₁
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t₁ := Set.left_mem_Icc.2 ht₁.le
  have heN0 : eN 0 = 0 := by
    dsimp only [eN, pN, u₁]; rw [hh1_emb_apply, hu0, huN0, sub_self]
  have hvN0' : derivWithin eN (Set.Icc 0 t₁) 0 = 0 := by
    have hd_u : HasDerivWithinAt u (derivWithin u (Set.Icc 0 T) 0) (Set.Icc 0 t₁) 0 :=
      ((((memEvolutionC1_iff T u).1 hu_c1).differentiableOn (by norm_num) 0
        (hsub h0_mem)).hasDerivWithinAt).mono hsub
    have hd_pN : HasDerivWithinAt pN
        ((projSNSobolev N) (h1_emb (derivWithin u (Set.Icc 0 T) 0))) (Set.Icc 0 t₁) 0 :=
      (projSNSobolev N).hasFDerivAt.comp_hasDerivWithinAt 0
        (h1_emb.hasFDerivAt.comp_hasDerivWithinAt 0 hd_u)
    have hd_uN : HasDerivWithinAt uN (derivWithin uN (Set.Icc 0 T) 0) (Set.Icc 0 t₁) 0 :=
      (((huN_c2_T.of_le one_le_two).differentiableOn (by norm_num) 0
        (hsub h0_mem)).hasDerivWithinAt).mono hsub
    change derivWithin (pN - uN) (Set.Icc 0 t₁) 0 = 0
    rw [(hd_pN.sub hd_uN).derivWithin (hudiff 0 h0_mem), hv0, hh1_emb_apply, hvN0, sub_self]
  refine ⟨heN_c2, heN0, hvN0', fun t ht ↦ ?_⟩
  have hu1_d1_c1 : ContDiffOn ℝ 1 (derivWithin u₁ (Set.Icc 0 t₁)) (Set.Icc 0 t₁) :=
    ((contDiffOn_succ_iff_derivWithin hudiff).1 (hu1_c2 : ContDiffOn ℝ (1 + 1) _ _)).2.2
  have hd2_u1 : HasDerivWithinAt (derivWithin u₁ (Set.Icc 0 t₁))
      (iteratedDerivWithin 2 u₁ (Set.Icc 0 t₁) t) (Set.Icc 0 t₁) t := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hu1_d1_c1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hpN_d1_eq : ∀ τ ∈ Set.Icc 0 t₁,
      derivWithin pN (Set.Icc 0 t₁) τ = projSNSobolev N (derivWithin u₁ (Set.Icc 0 t₁) τ) :=
    fun τ hτ ↦ ((projSNSobolev N).hasFDerivAt.comp_hasDerivWithinAt τ
      (((hu1_c2.of_le one_le_two).differentiableOn (by norm_num) τ
        hτ).hasDerivWithinAt)).derivWithin (hudiff τ hτ)
  have hd2_pN := ((projSNSobolev N).hasFDerivAt.comp_hasDerivWithinAt t hd2_u1).congr
    hpN_d1_eq (hpN_d1_eq t ht)
  have hpN_d2 : iteratedDerivWithin 2 pN (Set.Icc 0 t₁) t =
      projSNSobolev N (iteratedDerivWithin 2 u₁ (Set.Icc 0 t₁) t) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact hd2_pN.derivWithin (hudiff t ht)
  have huN_d1_c1 : ContDiffOn ℝ 1 (derivWithin uN (Set.Icc 0 t₁)) (Set.Icc 0 t₁) :=
    ((contDiffOn_succ_iff_derivWithin hudiff).1 (huN_c2 : ContDiffOn ℝ (1 + 1) _ _)).2.2
  have hd2_uN : HasDerivWithinAt (derivWithin uN (Set.Icc 0 t₁))
      (iteratedDerivWithin 2 uN (Set.Icc 0 t₁) t) (Set.Icc 0 t₁) t := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (huN_d1_c1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hd1_eN_eq : ∀ τ ∈ Set.Icc 0 t₁,
      derivWithin eN (Set.Icc 0 t₁) τ =
        derivWithin pN (Set.Icc 0 t₁) τ - derivWithin uN (Set.Icc 0 t₁) τ :=
    fun τ hτ ↦ derivWithin_sub
      ((hpN_c2.of_le one_le_two).differentiableOn (by norm_num) τ hτ)
      ((huN_c2.of_le one_le_two).differentiableOn (by norm_num) τ hτ)
  have heN_d2 : iteratedDerivWithin 2 eN (Set.Icc 0 t₁) t =
      iteratedDerivWithin 2 pN (Set.Icc 0 t₁) t - iteratedDerivWithin 2 uN (Set.Icc 0 t₁) t := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, hpN_d2]
    exact ((hd2_pN.sub hd2_uN).congr hd1_eN_eq (hd1_eN_eq t ht)).derivWithin (hudiff t ht)
  change (iteratedDerivWithin 2 eN (Set.Icc 0 t₁) t).val = _
  rw [heN_d2, hpN_d2, iteratedDerivWithin_two_Icc_eq ht₁ ht₁T hu1_c2_T ht,
    iteratedDerivWithin_two_Icc_eq ht₁ ht₁T huN_c2_T ht, PeriodicSobolev.val_sub,
    val_projSNSobolev, hu_pde t (hsub ht), huN_pde t (hsub ht), map_add,
    add_sub_add_right_eq_sub]
  exact (map_sub (projSNL2 N) _ _).symm

/-- **Theorem 1 (`\label{th:convergence}`, `\eqref{eq:order_conv}`), linear case
(`r = 1`, `s ≥ 1`)**: for `a < b` (`L = b - a`), `0 < T`, `1 ≤ s`, and an integrable
micromodulus `C`, every solution `u ∈ X_s` of the linear periodic peridynamic problem and its
projected spectral semi-discrete approximation `u^N` (`1 ≤ N`) satisfy
`‖u - u^N‖_{X_1} ≤ M * ((b - a) / N)^{s - 1} * ‖u‖_{X_s}` with `M > 0` independent of `N` and
`u`. -/
theorem theorem1_semiDiscrete_convergence_linear {a b T s : ℝ} (hab : a < b) (hT : 0 < T)
    (h1s : 1 ≤ s) {C : UnitAddTorus (Fin 2) → ℝ}
    (hInt : Integrable C (periodicBoxMeasure 2 (b - a))) :
    have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
    let L := b - a
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∀ {b_ext : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L)}
        {u₀ v₀ : PeriodicSobolevReal 2 L s}
        {u : ℝ → PeriodicSobolevReal 2 L s}
        {uN : ℝ → PeriodicSobolev 2 L 1},
        IsPeriodicPeridynamicSolution T L s h1s C 1 b_ext u₀ v₀ u →
        IsProjectedSpectralSemiDiscreteSolution T L N C 1 b_ext
          (PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) u₀))
          (PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) v₀)) uN →
        evolutionNorm T
          (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t)) - uN t) ≤
          M * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u := by
  let _ : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  dsimp only
  obtain ⟨M_proj, hMp_pos, hproj_bd⟩ := exists_evolutionNorm_projErrorCLM_le hab hT h1s
  let K_op : ℝ := 2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 (b - a))
  have hKop_nonneg : 0 ≤ K_op := mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _)
  let M : ℝ := M_proj * (1 + K_op * T * Real.exp ((1 + K_op) * T))
  refine ⟨M, mul_pos hMp_pos (by positivity), fun {N} hN {b_ext u₀ v₀ u uN} hu_sol huN_sol ↦ ?_⟩
  have hu_c1 : MemEvolutionC1 T u := by
    rw [isPeriodicPeridynamicSolution_def] at hu_sol; exact hu_sol.2.1
  obtain ⟨heN_c2, heN0, hvN0', heN_d2⟩ := eN_second_deriv_val_eq hT le_rfl h1s N hu_sol huN_sol
  let u₁ : ℝ → PeriodicSobolev 2 (b - a) 1 := fun t ↦
    PeriodicSobolevReal.equivNat 2 (b - a) 1
      (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t))
  let eN : ℝ → PeriodicSobolev 2 (b - a) 1 := fun t ↦ projSNSobolev N (u₁ t) - uN t
  let ε : ℝ := K_op * evolutionNorm T (fun t ↦ projErrorCLM h1s N (u t))
  have herr_c1 : MemEvolutionC1 T (fun t ↦ projErrorCLM h1s N (u t)) :=
    (memEvolutionC1_iff T _).2
      ((projErrorCLM h1s N).contDiff.comp_contDiffOn ((memEvolutionC1_iff T u).1 hu_c1))
  have heN_acc : ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin 2 eN (Set.Icc 0 T) t‖ ≤
        K_op * Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2) + ε := by
    intro t ht
    have hacc_eq : iteratedDerivWithin 2 eN (Set.Icc 0 T) t =
        projSNSobolev N (linearPeridynamicCLM C hInt 1 (u₁ t - uN t)) := by
      apply PeriodicSobolev.ext
      rw [heN_d2 t ht, val_projSNSobolev]
      congr 1
      have hu_eq : (u t).val = (u₁ t).val := by
        dsimp only [u₁]; rw [PeriodicSobolevReal.val_equivNat, PeriodicSobolevReal.val_toLower]
      rw [hu_eq, periodicPeridynamicL2_one_eq hInt (u₁ t), periodicPeridynamicL2_one_eq hInt (uN t),
        ← PeriodicSobolev.val_sub, ← map_sub]
    have hsplit : u₁ t - uN t = projErrorCLM h1s N (u t) + eN t := by
      ext; simp [u₁, eN]
    have herr_t : ‖projErrorCLM h1s N (u t)‖ ≤
        evolutionNorm T (fun τ ↦ projErrorCLM h1s N (u τ)) :=
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
        (sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT herr_c1 ht)
    have heN_t : ‖eN t‖ ≤ Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    rw [hacc_eq]
    calc ‖projSNSobolev N (linearPeridynamicCLM C hInt 1 (u₁ t - uN t))‖
        ≤ ‖linearPeridynamicCLM C hInt 1 (u₁ t - uN t)‖ := norm_projSNSobolev_le N _
      _ ≤ K_op * ‖u₁ t - uN t‖ := norm_linearPeridynamicCLM_le hInt 1 (u₁ t - uN t)
      _ ≤ K_op * (‖projErrorCLM h1s N (u t)‖ + ‖eN t‖) :=
            mul_le_mul_of_nonneg_left (hsplit ▸ norm_add_le _ _) hKop_nonneg
      _ ≤ K_op * (evolutionNorm T (fun τ ↦ projErrorCLM h1s N (u τ)) +
            Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add herr_t heN_t) hKop_nonneg
      _ = K_op * Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2) + ε := by
            dsimp only [ε]; ring
  have hgron := norm_phase_le_of_second_deriv_bound hT hKop_nonneg
    (mul_nonneg hKop_nonneg (evolutionNorm_nonneg hT herr_c1)) heN_c2 heN0 hvN0' heN_acc
  have heN_ev : evolutionNorm T eN ≤
      K_op * T * Real.exp ((1 + K_op) * T) *
        evolutionNorm T (fun t ↦ projErrorCLM h1s N (u t)) := by
    refine evolutionNorm_le_of_sq_le hT.le
      (mul_nonneg (by positivity) (evolutionNorm_nonneg hT herr_c1)) fun t ht ↦ ?_
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgron t ht) 2
    rw [Real.sq_sqrt (by positivity)] at h1
    exact h1.trans_eq (by ring)
  have hfun_eq : (fun t ↦ u₁ t - uN t) = (fun t ↦ projErrorCLM h1s N (u t)) + eN := by
    ext t; simp [u₁, eN]
  have heN_c1 : MemEvolutionC1 T eN := (memEvolutionC1_iff T eN).2 (heN_c2.of_le one_le_two)
  change evolutionNorm T (fun t ↦ u₁ t - uN t) ≤ _
  rw [hfun_eq]
  have htot := (evolutionNorm_add_le hT herr_c1 heN_c1).trans (add_le_add_right heN_ev _)
  have hproj := hproj_bd hN hu_c1
  calc evolutionNorm T ((fun t ↦ projErrorCLM h1s N (u t)) + eN)
      ≤ (1 + K_op * T * Real.exp ((1 + K_op) * T)) *
          evolutionNorm T (fun t ↦ projErrorCLM h1s N (u t)) := by linarith [htot]
    _ ≤ (1 + K_op * T * Real.exp ((1 + K_op) * T)) *
          (M_proj * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u) :=
          mul_le_mul_of_nonneg_left hproj (by positivity)
    _ = M * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u := by dsimp only [M]; ring

end LinearConvergence

/-! ### Part 4. Nonlinear Odd-Power Convergence (`Odd r`, `s > 1`) -/

section NonlinearConvergence

private theorem exists_nat_bound_exp_sqrt_log_mul_rpow {A L δ : ℝ} (hA0 : 0 ≤ A) (hL : 0 < L)
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      Real.exp (A * Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ)) * (L / (N : ℝ)) ^ δ ≤ 1 := by
  let c : ℝ := δ * Real.log 2
  have hc : 0 < c := mul_pos hδ (Real.log_pos (by norm_num))
  let D : ℝ := δ * |Real.log L| + A + 1
  have hD : 0 < D := by positivity
  let K₀ : ℕ := Nat.ceil ((4 * D / c) ^ 2 + 4) + 1
  refine ⟨2 ^ K₀, Nat.one_le_two_pow, fun {N} hN ↦ ?_⟩
  have hN_ne : N ≠ 0 := by have := Nat.one_le_two_pow (n := K₀); omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN_ne)
  have hk_ge : K₀ ≤ Nat.log 2 N :=
    (Nat.log_pow (by norm_num : 1 < 2) K₀) ▸ Nat.log_mono_right hN
  let k : ℕ := Nat.log 2 N
  have hk_ge1 : 1 ≤ k := by dsimp only [k, K₀] at hk_ge ⊢; omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk_gt : (4 * D / c) ^ 2 + 4 < (k : ℝ) := by
    have h1 : (4 * D / c) ^ 2 + 4 ≤ Nat.ceil ((4 * D / c) ^ 2 + 4) := Nat.le_ceil _
    have h2 : (Nat.ceil ((4 * D / c) ^ 2 + 4) : ℝ) < K₀ := by
      dsimp only [K₀]; push_cast; linarith
    have h3 : (K₀ : ℝ) ≤ k := Nat.cast_le.2 hk_ge
    linarith
  have hk_gt4 : (4 : ℝ) < (k : ℝ) := by nlinarith [sq_nonneg (4 * D / c)]
  have h2pow_le : ((2 : ℝ) ^ k) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 hN_ne)
  have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_rpow zero_lt_two, Real.rpow_natCast]
    exact Real.log_le_log (by positivity) h2pow_le
  have hsqrt_le : A * Real.sqrt ((k + 2 : ℕ) : ℝ) ≤ c * (k : ℝ) - δ * |Real.log L| := by
    have h2D_lt_ck : 2 * D < c * (k : ℝ) := by
      have hk1 : 4 * D / c < (k : ℝ) := by nlinarith [sq_nonneg (4 * D / c - 1)]
      have hck : 4 * D < k * c := (div_lt_iff₀ hc).1 hk1
      linarith
    have hrhs_pos : 0 < c * (k : ℝ) - δ * |Real.log L| := by
      dsimp only [D] at h2D_lt_ck; linarith
    have hsq : (A * Real.sqrt ((k + 2 : ℕ) : ℝ)) ^ 2 ≤ (c * (k : ℝ) - δ * |Real.log L|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hA_le_D : A ≤ D := by
        dsimp only [D]; linarith [mul_nonneg hδ.le (abs_nonneg (Real.log L))]
      have h1 : A ^ 2 * ((k + 2 : ℕ) : ℝ) ≤ 2 * D ^ 2 * (k : ℝ) := by
        push_cast
        have hA2 : A ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hA0 hA_le_D 2
        have hD2_nn : 0 ≤ D ^ 2 := sq_nonneg D
        have hk2 : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith
        calc A ^ 2 * ((k : ℝ) + 2)
            ≤ D ^ 2 * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_right hA2 (by positivity)
          _ ≤ D ^ 2 * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hk2 hD2_nn
          _ = 2 * D ^ 2 * (k : ℝ) := by ring
      have h2 : 16 * D ^ 2 < c ^ 2 * (k : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hk_gt (sq_pos_of_pos hc)
        have hdiv : c ^ 2 * ((4 * D / c) ^ 2 + 4) = 16 * D ^ 2 + 4 * c ^ 2 := by
          field_simp [hc.ne']; ring
        nlinarith [sq_pos_of_pos hc]
      have h2k : 2 * D ^ 2 * (k : ℝ) ≤ (c * (k : ℝ) - D) ^ 2 := by
        have hck_sq : 16 * D ^ 2 * (k : ℝ) ≤ (c * (k : ℝ)) ^ 2 := by
          calc 16 * D ^ 2 * (k : ℝ)
              ≤ (c ^ 2 * (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right h2.le hk_pos.le
            _ = (c * (k : ℝ)) ^ 2 := by ring
        have hhalf : c * (k : ℝ) / 2 ≤ c * (k : ℝ) - D := by linarith
        have hhalf_sq : (c * (k : ℝ)) ^ 2 / 4 ≤ (c * (k : ℝ) - D) ^ 2 := by
          have : (c * (k : ℝ) / 2) ^ 2 ≤ (c * (k : ℝ) - D) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hhalf 2
          linarith
        have hDk_nn : 0 ≤ D ^ 2 * (k : ℝ) := by positivity
        linarith
      have h3 : c * (k : ℝ) - D ≤ c * (k : ℝ) - δ * |Real.log L| := by dsimp only [D]; linarith
      have h4 : (c * (k : ℝ) - D) ^ 2 ≤ (c * (k : ℝ) - δ * |Real.log L|) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h3 2
      linarith
    nlinarith [mul_nonneg hA0 (Real.sqrt_nonneg ((k + 2 : ℕ) : ℝ))]
  have hexp_arg : A * Real.sqrt ((k + 2 : ℕ) : ℝ) + δ * Real.log (L / (N : ℝ)) ≤ 0 := by
    rw [Real.log_div hL.ne' hN_pos.ne']
    have hlogL : Real.log L ≤ |Real.log L| := le_abs_self _
    have hδ_log : δ * (Real.log L - Real.log (N : ℝ)) ≤ δ * |Real.log L| - c * (k : ℝ) := by
      dsimp only [c]; nlinarith
    linarith
  rw [Real.rpow_def_of_pos (div_pos hL hN_pos), ← Real.exp_add,
    mul_comm (Real.log (L / (N : ℝ))) δ]
  exact (Real.exp_le_exp.2 hexp_arg).trans_eq Real.exp_zero

private lemma sub_eq_projErrorCLM_add {L s : ℝ} [Fact (0 < L)] (h1s : 1 ≤ s) (N : ℕ)
    (u : PeriodicSobolevReal 2 L s) (uN : PeriodicSobolev 2 L 1) :
    let u₁ : PeriodicSobolev 2 L 1 :=
      PeriodicSobolevReal.equivNat 2 L 1 (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) u)
    u₁ - uN = projErrorCLM h1s N u + (projSNSobolev N u₁ - uN) := by
  ext; simp

private theorem nonlinear_gronwall_on_subinterval {a b T s s' s_mid R₁ B S C_ag_s C_ag_mid C_bg
    M_proj_1 M_proj_mid K₁ K₂ : ℝ} (hab : a < b) [Fact (0 < b - a)]
    (hT : 0 < T) (hs : 1 < s)
    (hs's : s' < s) (hsmid_lt_s : s_mid < s)
    (hs_mid_eq : s_mid = 1 + (s - s') / 2)
    {r : ℕ} (hr : Odd r) {C : UnitAddTorus (Fin 2) → ℝ}
    (hC_even : ∀ z, C (-z) = C z) (hInt : Integrable C (periodicBoxMeasure 2 (b - a)))
    (hCags_pos : 0 < C_ag_s) (hCagm_pos : 0 < C_ag_mid) (hCbg_pos : 0 < C_bg)
    (hMp1_pos : 0 < M_proj_1) (hMpm_pos : 0 < M_proj_mid)
    (hK₁_pos : 0 < K₁) (hK₂_pos : 0 < K₂)
    (hB_eq : B = 1 + C_ag_s * R₁) (hS_eq : S = 2 * R₁ + 1)
    (hAg_s : ∀ u : PeriodicSobolevReal 2 (b - a) s,
      ∃ uCont : C(UnitAddTorus (Fin 2), ℝ),
        (u.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)] uCont ∧
        ∀ x, |uCont x| ≤ C_ag_s * ‖u‖)
    (hAg_mid : ∀ u : PeriodicSobolevReal 2 (b - a) s_mid,
      ∃ uCont : C(UnitAddTorus (Fin 2), ℝ),
        (u.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)] uCont ∧
        ∀ x, |uCont x| ≤ C_ag_mid * ‖u‖)
    (hBG : ∀ {N : ℕ}, 1 ≤ N → ∀ u : PeriodicSobolev 2 (b - a) 1,
      MemTrigPoly N u.val →
      ∃ uCont : C(UnitAddTorus (Fin 2), ℝ),
        (u.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)] uCont ∧
        ∀ x, |uCont x| ≤ C_bg * Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ) * ‖u‖)
    (hproj1_bd : ∀ {N : ℕ}, 1 ≤ N → ∀ {u : ℝ → PeriodicSobolevReal 2 (b - a) s},
      MemEvolutionC1 T u →
      evolutionNorm T (fun t ↦ projErrorCLM (le_of_lt hs) N (u t)) ≤
        M_proj_1 * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u)
    (hprojm_bd : ∀ {N : ℕ}, 1 ≤ N → ∀ u : PeriodicSobolevReal 2 (b - a) s,
      ‖PeriodicSobolevReal.toLower (by exact_mod_cast le_of_lt hsmid_lt_s) u -
        projSNReal N (PeriodicSobolevReal.toLower (by exact_mod_cast le_of_lt hsmid_lt_s) u)‖ ≤
        M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) * ‖u‖)
    (hOpDiff : ∀ (F G : PeriodicSobolev 2 (b - a) 1) (fCont gCont : C(UnitAddTorus (Fin 2), ℝ)),
      ‖F‖ + ‖G‖ ≤ S →
      (F.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)] fCont →
      (G.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)] gCont →
      (∀ x, |fCont x| ≤ B) → (∀ x, |gCont x| ≤ B) →
      ∀ {Mfg : ℝ}, 0 ≤ Mfg → (∀ x, |fCont x - gCont x| ≤ Mfg) →
      ∃ Φ : PeriodicSobolev 2 (b - a) 1,
        (Φ.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)]
          (fun x ↦ periodicPeridynamicOp (b - a) C r fCont x -
            periodicPeridynamicOp (b - a) C r gCont x) ∧
        ‖Φ‖ ≤ K₁ * ‖F - G‖ + K₂ * Mfg)
    {N : ℕ} (hN_ge1 : 1 ≤ N) (hdx_le1 : (b - a) / (N : ℝ) ≤ 1)
    {b_ext : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 (b - a))}
    {u₀ v₀ : PeriodicSobolevReal 2 (b - a) s}
    {u : ℝ → PeriodicSobolevReal 2 (b - a) s}
    {uN : ℝ → PeriodicSobolev 2 (b - a) 1}
    (hu_ev_R₁ : evolutionNorm T u ≤ R₁)
    (hu_sol : IsPeriodicPeridynamicSolution T (b - a) s (le_of_lt hs) C r b_ext u₀ v₀ u)
    (huN_sol : IsProjectedSpectralSemiDiscreteSolution T (b - a) N C r b_ext
      (PeriodicSobolevReal.equivNat 2 (b - a) 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast le_of_lt hs) u₀))
      (PeriodicSobolevReal.equivNat 2 (b - a) 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast le_of_lt hs) v₀)) uN)
    (eN : ℝ → PeriodicSobolev 2 (b - a) 1)
    (heN_eq : eN = fun t ↦ projSNSobolev N (PeriodicSobolevReal.equivNat 2 (b - a) 1
      (PeriodicSobolevReal.toLower (by exact_mod_cast le_of_lt hs) (u t))) - uN t)
    (heN_c2_T : ContDiffOn ℝ 2 eN (Set.Icc 0 T))
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T)
    (hboot : ∀ t ∈ Set.Icc 0 t₁,
      Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2) ≤
        ((C_bg + 1) * Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ))⁻¹) :
    ∀ t ∈ Set.Icc 0 t₁,
      let logFactor := Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ)
      let δ := (s - s') / 4
      let C_err := K₁ * M_proj_1 + K₂ * C_ag_mid * M_proj_mid
      let C_boot := C_err * T * Real.exp ((1 + K₁) * T)
      Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2) ≤
        C_boot * Real.exp ((K₂ * C_bg * logFactor) * T) *
          ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ *
          ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by
  subst heN_eq
  have hL : 0 < b - a := sub_pos.2 hab
  have h1s : 1 ≤ s := le_of_lt hs
  have h1s_nat : ((1 : ℕ) : ℝ) ≤ s := by exact_mod_cast h1s
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hdx_pos : 0 < (b - a) / (N : ℝ) := div_pos hL hN_pos
  have hu_c1 : MemEvolutionC1 T u := by
    rw [isPeriodicPeridynamicSolution_def] at hu_sol; exact hu_sol.2.1
  have hu_ev_nn : 0 ≤ evolutionNorm T u := evolutionNorm_nonneg hT hu_c1
  have huN_trig : ∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val := by
    rw [isProjectedSpectralSemiDiscreteSolution_def] at huN_sol; exact huN_sol.2.2.1
  let u₁ : ℝ → PeriodicSobolev 2 (b - a) 1 := fun t ↦
    PeriodicSobolevReal.equivNat 2 (b - a) 1 (PeriodicSobolevReal.toLower h1s_nat (u t))
  let eN : ℝ → PeriodicSobolev 2 (b - a) 1 := fun t ↦ projSNSobolev N (u₁ t) - uN t
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2)
  have heN_trig {t : ℝ} (ht : t ∈ Set.Icc 0 T) : MemTrigPoly N (eN t).val := by
    rw [memTrigPoly_iff]
    intro k hk
    simp only [eN, PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic hL,
      torusSinCoeff_sub_periodic hL, torusCosCoeff_projSNSobolev, torusSinCoeff_projSNSobolev,
      hk, ↓reduceIte, zero_sub, neg_eq_zero]
    exact (memTrigPoly_iff N (uN t).val).1 (huN_trig t ht) k hk
  let logFactor : ℝ := Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ)
  have hlogF_ge1 : 1 ≤ logFactor := by
    dsimp only [logFactor]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.zero_le (Nat.log 2 N)])
  let θ : ℝ := ((C_bg + 1) * logFactor)⁻¹
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [inv_le_one_iff₀]
    right
    nlinarith
  have herr_c1 : MemEvolutionC1 T (fun t ↦ projErrorCLM h1s N (u t)) :=
    (memEvolutionC1_iff T _).2
      ((projErrorCLM h1s N).contDiff.comp_contDiffOn ((memEvolutionC1_iff T u).1 hu_c1))
  have hsub : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁T
  have hudiff1 := uniqueDiffOn_Icc ht₁
  obtain ⟨heN_c2, heN0, hvN0', heN_d2⟩ := eN_second_deriv_val_eq ht₁ ht₁T h1s N hu_sol huN_sol
  have hderiv_eq : ∀ t ∈ Set.Icc 0 t₁,
      derivWithin eN (Set.Icc 0 t₁) t = derivWithin eN (Set.Icc 0 T) t := fun t ht ↦
    (((heN_c2_T.of_le one_le_two).differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt.mono
      hsub).derivWithin (hudiff1 t ht)
  let δ : ℝ := (s - s') / 4
  let C_err : ℝ := K₁ * M_proj_1 + K₂ * C_ag_mid * M_proj_mid
  let C_boot : ℝ := C_err * T * Real.exp ((1 + K₁) * T)
  let K_lin : ℝ := K₁ + K₂ * C_bg * logFactor
  have hKlin_nn : 0 ≤ K_lin := by positivity
  let ε_step : ℝ := C_err * ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ *
    ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u
  have hε_nn : 0 ≤ ε_step := by positivity
  have heN_acc : ∀ t ∈ Set.Icc 0 t₁,
      ‖iteratedDerivWithin 2 eN (Set.Icc 0 t₁) t‖ ≤
        K_lin * Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 t₁) t‖ ^ 2) + ε_step := by
    intro t ht
    have htT : t ∈ Set.Icc 0 T := hsub ht
    have hu_norm_t : ‖u t‖ ≤ evolutionNorm T u :=
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
        (sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hu_c1 htT)
    have hu1_norm_t : ‖u₁ t‖ ≤ evolutionNorm T u := by
      calc ‖u₁ t‖ = ‖PeriodicSobolevReal.toLower h1s_nat (u t)‖ :=
            (PeriodicSobolevReal.equivNat 2 (b - a) 1).norm_map _
        _ ≤ ‖u t‖ := PeriodicSobolevReal.norm_toLower_le h1s_nat (u t)
        _ ≤ evolutionNorm T u := hu_norm_t
    have heN_norm_t : ‖eN t‖ ≤ φ t :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have heN_le_θ : ‖eN t‖ ≤ θ := heN_norm_t.trans (hboot t ht)
    have heN_le_1 : ‖eN t‖ ≤ 1 := heN_le_θ.trans hθ_le1
    have hpN_norm_t : ‖projSNSobolev N (u₁ t)‖ ≤ evolutionNorm T u :=
      (norm_projSNSobolev_le N (u₁ t)).trans hu1_norm_t
    have huN_norm_t : ‖uN t‖ ≤ evolutionNorm T u + 1 := by
      have h1 : uN t = projSNSobolev N (u₁ t) - eN t := by dsimp only [eN]; abel
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add hpN_norm_t heN_le_1)
    have hsum_norm_t : ‖u₁ t‖ + ‖uN t‖ ≤ S := by
      rw [hS_eq]; linarith
    obtain ⟨uCont, hu_ae, hu_sup⟩ := hAg_s (u t)
    obtain ⟨eNCont, heN_ae, heN_sup⟩ := hBG hN_ge1 (eN t) (heN_trig htT)
    let pNu : PeriodicSobolevReal 2 (b - a) s := projSNReal N (u t)
    obtain ⟨pNuCont, hpNu_ae, hpNu_sup⟩ := hAg_s pNu
    have hpNu_val_lp : pNu.val = (projSNSobolev N (u₁ t)).val := by
      dsimp only [pNu, u₁]
      rw [val_projSNReal, val_projSNSobolev, PeriodicSobolevReal.val_equivNat,
        PeriodicSobolevReal.val_toLower]
    let uNCont : C(UnitAddTorus (Fin 2), ℝ) := pNuCont - eNCont
    have huN_ae : ((uN t).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)]
        uNCont := by
      have h1 : uN t = projSNSobolev N (u₁ t) - eN t := by dsimp only [eN]; abel
      rw [h1, PeriodicSobolev.val_sub, ← hpNu_val_lp]
      filter_upwards [hpNu_ae, heN_ae, Lp.coeFn_sub pNu.val (eN t).val] with x hx1 hx2 hsub
      rw [hsub, Pi.sub_apply, hx1, hx2]; rfl
    have hu1_ae : ((u₁ t).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 (b - a)]
        uCont := by
      dsimp only [u₁]
      rw [PeriodicSobolevReal.val_equivNat, PeriodicSobolevReal.val_toLower]
      exact hu_ae
    have hu_B : ∀ x, |uCont x| ≤ B := fun x ↦ by
      rw [hB_eq]
      have h1 := (hu_sup x).trans (mul_le_mul_of_nonneg_left (hu_norm_t.trans hu_ev_R₁)
        hCags_pos.le)
      linarith
    have heNCont_le1 : ∀ x, |eNCont x| ≤ 1 := fun x ↦ by
      have h1 := (heN_sup x).trans (mul_le_mul_of_nonneg_left heN_le_θ
        (mul_nonneg hCbg_pos.le (by linarith)))
      have h2 : C_bg * logFactor * θ ≤ 1 := by
        dsimp only [θ]
        rw [← div_eq_mul_inv, div_le_one (mul_pos (by linarith) (by linarith))]
        nlinarith
      exact h1.trans h2
    have huN_B : ∀ x, |uNCont x| ≤ B := fun x ↦ by
      have hp_norm : ‖pNu‖ ≤ R₁ := (norm_projSNReal_le N (u t)).trans (hu_norm_t.trans hu_ev_R₁)
      have hp_bd : |pNuCont x| ≤ C_ag_s * R₁ :=
        (hpNu_sup x).trans (mul_le_mul_of_nonneg_left hp_norm hCags_pos.le)
      dsimp only [uNCont]; rw [hB_eq]
      simp only [ContinuousMap.sub_apply]
      exact (abs_sub _ _).trans (by linarith [heNCont_le1 x])
    let u_mid : PeriodicSobolevReal 2 (b - a) s_mid :=
      PeriodicSobolevReal.toLower (by exact_mod_cast le_of_lt hsmid_lt_s) (u t)
    obtain ⟨dMidCont, hdMid_ae, hdMid_sup⟩ := hAg_mid (u_mid - projSNReal N u_mid)
    have hpNu_mid_lp : (projSNReal N u_mid).val = pNu.val := by
      dsimp only [pNu, u_mid]
      rw [val_projSNReal, val_projSNReal, PeriodicSobolevReal.val_toLower]
    have hu_sub_uN_cont_eq : ∀ x, uCont x - uNCont x = dMidCont x + eNCont x := by
      have hae : (fun x ↦ uCont x - uNCont x) =ᵐ[MeasureTheory.volume]
          fun x ↦ dMidCont x + eNCont x := by
        have hae_box : (fun x ↦ uCont x - uNCont x) =ᵐ[periodicBoxMeasure 2 (b - a)]
            fun x ↦ dMidCont x + eNCont x := by
          have hd_val : (u_mid - projSNReal N u_mid).val = u_mid.val - pNu.val := by
            rw [← hpNu_mid_lp]; rfl
          filter_upwards [hu_ae, hpNu_ae, heN_ae, hdMid_ae,
            Lp.coeFn_sub u_mid.val pNu.val] with x hxu hxp hxe hxd hsub
          rw [hd_val, hsub, Pi.sub_apply] at hxd
          have hum_x : (u_mid.val : UnitAddTorus (Fin 2) → ℝ) x =
              ((u t).val : UnitAddTorus (Fin 2) → ℝ) x := by
            dsimp only [u_mid]; rw [PeriodicSobolevReal.val_toLower]
          rw [hum_x, hxu, hxp] at hxd
          simp only [uNCont, ContinuousMap.sub_apply]
          linarith
        exact (ae_periodicBoxMeasure_iff hL).1 hae_box
      exact fun x ↦ congrFun ((Continuous.ae_eq_iff_eq MeasureTheory.volume
        (uCont.continuous.sub uNCont.continuous) (dMidCont.continuous.add eNCont.continuous)).1
        hae) x
    let Mfg : ℝ := C_ag_mid * M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) *
      evolutionNorm T u + C_bg * logFactor * ‖eN t‖
    have hMfg_nn : 0 ≤ Mfg := by positivity
    have hMfg : ∀ x, |uCont x - uNCont x| ≤ Mfg := fun x ↦ by
      rw [hu_sub_uN_cont_eq x]
      have hd_mesh : ‖u_mid - projSNReal N u_mid‖ ≤
          M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) * ‖u t‖ :=
        hprojm_bd hN_ge1 (u t)
      have hd1 : |dMidCont x| ≤ C_ag_mid * M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) *
          evolutionNorm T u := by
        calc |dMidCont x| ≤ C_ag_mid * ‖u_mid - projSNReal N u_mid‖ := hdMid_sup x
          _ ≤ C_ag_mid * (M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) * ‖u t‖) := by gcongr
          _ ≤ C_ag_mid * (M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) *
                evolutionNorm T u) := by gcongr
          _ = _ := by ring
      have he1 : |eNCont x| ≤ C_bg * logFactor * ‖eN t‖ := heN_sup x
      dsimp only [Mfg]
      exact (abs_add_le _ _).trans (add_le_add hd1 he1)
    obtain ⟨Φ, hΦ_ae, hΦ_norm⟩ := hOpDiff (u₁ t) (uN t) uCont uNCont hsum_norm_t
      hu1_ae huN_ae hu_B huN_B hMfg_nn hMfg
    have hacc_eq : iteratedDerivWithin 2 eN (Set.Icc 0 t₁) t = projSNSobolev N Φ := by
      apply PeriodicSobolev.ext
      rw [heN_d2 t ht, val_projSNSobolev]
      congr 1
      have hop_u := periodicPeridynamicL2_ae_eq_of_continuous hL hC_even hInt hr.pos hu_ae
      have hop_uN := periodicPeridynamicL2_ae_eq_of_continuous hL hC_even hInt hr.pos huN_ae
      have hdiff_ae : ((periodicPeridynamicL2 (b - a) C r (u t).val -
            periodicPeridynamicL2 (b - a) C r (uN t).val :
            Lp ℝ 2 (periodicBoxMeasure 2 (b - a))) : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
          periodicBoxMeasure 2 (b - a)] Φ.val := by
        filter_upwards [hop_u, hop_uN, hΦ_ae,
          Lp.coeFn_sub (periodicPeridynamicL2 (b - a) C r (u t).val)
            (periodicPeridynamicL2 (b - a) C r (uN t).val)] with x h1 h2 h3 hsub
        rw [hsub, Pi.sub_apply, h1, h2, h3]
      exact Lp.ext hdiff_ae
    have herr_t : ‖projErrorCLM h1s N (u t)‖ ≤
        M_proj_1 * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u :=
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
        ((sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT herr_c1 htT).trans
          (hproj1_bd hN_ge1 hu_c1))
    have hsplit : u₁ t - uN t = projErrorCLM h1s N (u t) + eN t := by
      ext; simp [u₁, eN]
    have hdiff_norm : ‖u₁ t - uN t‖ ≤
        M_proj_1 * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u + ‖eN t‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add herr_t le_rfl)
    have hpow1 : ((b - a) / (N : ℝ)) ^ (s - 1) ≤
        ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ (s' - 1) := by
      rw [← Real.rpow_add hdx_pos, ← Real.rpow_add hdx_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hdx_pos hdx_le1 (by dsimp only [δ]; linarith)
    have hpow2 : ((b - a) / (N : ℝ)) ^ (s - s_mid) =
        ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ (s' - 1) := by
      rw [← Real.rpow_add hdx_pos, ← Real.rpow_add hdx_pos]
      congr 1; rw [hs_mid_eq]; dsimp only [δ]; ring
    have heN_t_sub : ‖eN t‖ ≤
        Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 t₁) t‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    rw [hacc_eq]
    calc ‖projSNSobolev N Φ‖
        ≤ ‖Φ‖ := norm_projSNSobolev_le N Φ
      _ ≤ K₁ * ‖u₁ t - uN t‖ + K₂ * Mfg := hΦ_norm
      _ ≤ K₁ * (M_proj_1 * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u + ‖eN t‖) +
            K₂ * (C_ag_mid * M_proj_mid * ((b - a) / (N : ℝ)) ^ (s - s_mid) *
              evolutionNorm T u + C_bg * logFactor * ‖eN t‖) := by
            gcongr
      _ ≤ K₁ * (M_proj_1 * (((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ *
              ((b - a) / (N : ℝ)) ^ (s' - 1)) * evolutionNorm T u + ‖eN t‖) +
            K₂ * (C_ag_mid * M_proj_mid * (((b - a) / (N : ℝ)) ^ δ *
              ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ (s' - 1)) *
              evolutionNorm T u + C_bg * logFactor * ‖eN t‖) := by
            rw [hpow2]
            gcongr
      _ = K_lin * ‖eN t‖ + ε_step := by
            dsimp only [K_lin, ε_step, C_err]; ring
      _ ≤ K_lin * Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 t₁) t‖ ^ 2) + ε_step :=
            add_le_add (mul_le_mul_of_nonneg_left heN_t_sub hKlin_nn) le_rfl
  have hgron := norm_phase_le_of_second_deriv_bound ht₁ hKlin_nn hε_nn heN_c2 heN0 hvN0' heN_acc
  intro t ht
  have h1 := hgron t ht
  rw [hderiv_eq t ht] at h1
  change φ t ≤ _
  have hexp_le : Real.exp ((1 + K_lin) * t₁) ≤
      Real.exp ((1 + K₁) * T) * Real.exp ((K₂ * C_bg * logFactor) * T) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hK_nn : 0 ≤ 1 + K_lin := by positivity
    calc (1 + K_lin) * t₁ ≤ (1 + K_lin) * T := mul_le_mul_of_nonneg_left ht₁T hK_nn
      _ = (1 + K₁) * T + (K₂ * C_bg * logFactor) * T := by dsimp only [K_lin]; ring
  calc φ t
      ≤ ε_step * t₁ * Real.exp ((1 + K_lin) * t₁) := h1
    _ ≤ ε_step * T * (Real.exp ((1 + K₁) * T) * Real.exp ((K₂ * C_bg * logFactor) * T)) := by
          gcongr
    _ = C_boot * Real.exp ((K₂ * C_bg * logFactor) * T) *
          ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ *
          ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by
          dsimp only [C_boot, ε_step]; ring

private lemma evolutionNorm_projErrorCLM_rpow_le {L T s s' M_proj : ℝ} [Fact (0 < L)]
    (hT : 0 < T) (h1s : 1 ≤ s) (hs's : s' < s) (hMp_pos : 0 < M_proj)
    {N : ℕ} (hdx_pos : 0 < L / (N : ℝ)) (hdx_le1 : L / (N : ℝ) ≤ 1)
    {u : ℝ → PeriodicSobolevReal 2 L s} (hu_c1 : MemEvolutionC1 T u)
    (hproj_bd : evolutionNorm T (fun t ↦ projErrorCLM h1s N (u t)) ≤
      M_proj * (L / (N : ℝ)) ^ (s - 1) * evolutionNorm T u) :
    evolutionNorm T (fun t ↦ projErrorCLM h1s N (u t)) ≤
      M_proj * (L / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by
  have hu_ev_nn : 0 ≤ evolutionNorm T u := evolutionNorm_nonneg hT hu_c1
  have hpow_le : (L / (N : ℝ)) ^ (s - 1) ≤ (L / (N : ℝ)) ^ (s' - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hdx_pos hdx_le1 (by linarith)
  exact hproj_bd.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hMp_pos.le) hu_ev_nn)

private lemma nonlinear_bootstrap_on_Icc {T θ : ℝ} (hθ_pos : 0 < θ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) (hφ0 : φ 0 = 0)
    (hboot_strict : ∀ {t₁ : ℝ}, 0 < t₁ → t₁ ≤ T →
      (∀ t ∈ Set.Icc 0 t₁, φ t ≤ θ) → ∀ t ∈ Set.Icc 0 t₁, φ t < θ) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ θ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad, hφ_bad⟩ := hnot
  let S_bad : Set ℝ := {t ∈ Set.Icc 0 T | θ ≤ φ t}
  have hS_closed : IsClosed S_bad :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S_bad.Nonempty := ⟨t_bad, ht_bad, hφ_bad.le⟩
  have hS_bdd : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
  let t₁ : ℝ := sInf S_bad
  have ht₁_mem : t₁ ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ ?_
    have h := ht₁_mem.2; rw [← h0, hφ0] at h; linarith
  have hboot_t₁ : ∀ t ∈ Set.Icc 0 t₁, φ t ≤ θ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ', hδ'_pos, hcont'⟩ := Metric.continuousOn_iff.1 hφ_cont t₁ ht₁_mem.1 ε hε
      let τ : ℝ := max 0 (t₁ - δ' / 2)
      have hτ_lt : τ < t₁ := max_lt ht₁_pos (by linarith)
      have hτ_Icc : τ ∈ Set.Icc 0 T := ⟨le_max_left _ _, hτ_lt.le.trans ht₁_mem.1.2⟩
      have hτ_dist : dist τ t₁ < δ' := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hτ_lt)]
        have : t₁ - δ' / 2 ≤ τ := le_max_right _ _
        linarith
      have hτ_lt_θ : φ τ < θ := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (csInf_le hS_bdd ⟨hτ_Icc, hge⟩) hτ_lt
      have hdist_φ : |φ τ - φ t₁| < ε := by simpa [Real.dist_eq] using hcont' τ hτ_Icc hτ_dist
      linarith [(abs_sub_lt_iff.1 hdist_φ).2]
    · by_contra hgt
      push Not at hgt
      have hle := csInf_le hS_bdd ⟨⟨ht.1, ht_lt.le.trans ht₁_mem.1.2⟩, hgt.le⟩
      linarith
  have hstrict := hboot_strict ht₁_pos ht₁_mem.1.2 hboot_t₁ t₁ (Set.right_mem_Icc.2 ht₁_pos.le)
  linarith [ht₁_mem.2]

/-- **Theorem 1 (`\label{th:convergence}`, `\eqref{eq:order_conv}`), nonlinear odd-power 2D case
(`Odd r`, `s > 1`)**: for `a < b` (`L = b - a`), `0 < T`, `1 < s`, `Odd r`, an even integrable
micromodulus `C`, an evolution bound `R : ℝ`, and any Sobolev exponent `1 ≤ s' < s` arbitrarily
close to `s`, there exist `N₀ ≥ 1` and `M > 0` (independent of `N`, `b_ext`, `u₀`, `v₀`, `u`, `u^N`)
such that for all `N ≥ N₀`, every solution `u ∈ X_s` of `\eqref{eq:nonlinperid}` with
`‖u‖_{X_s} ≤ R` and its projected spectral semi-discrete approximation `u^N` satisfy
`‖u - u^N‖_{X_1} ≤ M * ((b - a) / N)^{s' - 1} * ‖u‖_{X_s}` (closing the critical 2D
$H^1_p(V) \cap L^\infty(V)$ bootstrap via the discrete Brézis--Gallouët inequality). -/
theorem theorem1_semiDiscrete_convergence_nonlinear {a b T s : ℝ} (hab : a < b) (hT : 0 < T)
    (hs : 1 < s) {r : ℕ} (hr : Odd r) {C : UnitAddTorus (Fin 2) → ℝ}
    (hC_even : ∀ z, C (-z) = C z) (hInt : Integrable C (periodicBoxMeasure 2 (b - a)))
    (R : ℝ) {s' : ℝ} (h1s' : 1 ≤ s') (hs's : s' < s) :
    have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
    let L := b - a
    let h1s : 1 ≤ s := le_of_lt hs
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ M > 0, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {b_ext : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L)}
        {u₀ v₀ : PeriodicSobolevReal 2 L s}
        {u : ℝ → PeriodicSobolevReal 2 L s}
        {uN : ℝ → PeriodicSobolev 2 L 1},
        evolutionNorm T u ≤ R →
        IsPeriodicPeridynamicSolution T L s h1s C r b_ext u₀ v₀ u →
        IsProjectedSpectralSemiDiscreteSolution T L N C r b_ext
          (PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) u₀))
          (PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) v₀)) uN →
        evolutionNorm T
          (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t)) - uN t) ≤
          M * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by
  let _ : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  dsimp only
  have hL : 0 < b - a := sub_pos.2 hab
  have h1s : 1 ≤ s := le_of_lt hs
  let s_mid : ℝ := 1 + (s - s') / 2
  have hs_mid_gt1 : 1 < s_mid := by dsimp only [s_mid]; linarith
  have hsmid_lt_s : s_mid < s := by dsimp only [s_mid]; linarith
  obtain ⟨C_ag_s, hCags_pos, hAg_s⟩ :=
    PeriodicSobolevReal.exists_continuous_rep_of_one_lt_two (L := b - a) hs
  obtain ⟨C_ag_mid, hCagm_pos, hAg_mid⟩ :=
    PeriodicSobolevReal.exists_continuous_rep_of_one_lt_two (L := b - a) hs_mid_gt1
  obtain ⟨C_bg, hCbg_pos, hBG⟩ := exists_continuous_rep_memTrigPoly_le_sqrt_log (b - a)
  obtain ⟨M_proj_1, hMp1_pos, hproj1_bd⟩ := exists_evolutionNorm_projErrorCLM_le hab hT h1s
  obtain ⟨M_proj_mid, hMpm_pos, hprojm_bd⟩ :=
    exists_norm_sub_projSNReal_mesh_le (d := 2) hab (le_of_lt hsmid_lt_s)
  let R₁ : ℝ := max 1 R
  have hR₁_ge1 : 1 ≤ R₁ := le_max_left 1 R
  let B : ℝ := 1 + C_ag_s * R₁
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith [mul_pos hCags_pos (by linarith : 0 < R₁)]
  let S : ℝ := 2 * R₁ + 1
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨K₁, hK₁_pos, K₂, hK₂_pos, hOpDiff⟩ :=
    exists_periodicPeridynamicOp_diff_periodicSobolev1 (L := b - a) hC_even hInt hr hB1 hS0
  let C_err : ℝ := K₁ * M_proj_1 + K₂ * C_ag_mid * M_proj_mid
  have hCerr_pos : 0 < C_err := by positivity
  let A_log : ℝ := (K₂ * C_bg + 1) * T + 1
  have hAlog_pos : 0 < A_log := by positivity
  let δ : ℝ := (s - s') / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let C_boot : ℝ := C_err * T * Real.exp ((1 + K₁) * T)
  have hCboot_pos : 0 < C_boot := by positivity
  obtain ⟨N₁, hN₁_ge1, hAsymp⟩ := exists_nat_bound_exp_sqrt_log_mul_rpow hAlog_pos.le hL hδ_pos
  let K_small : ℝ := C_boot * R₁ * (C_bg + 1) + 2
  have hKsmall_gt1 : 1 < K_small := by
    dsimp only [K_small]
    linarith [mul_nonneg (mul_nonneg hCboot_pos.le (by linarith : 0 ≤ R₁))
      (by linarith : 0 ≤ C_bg + 1)]
  let m_exp : ℕ := Nat.ceil δ⁻¹ + 1
  have hm_exp_pos : 0 < m_exp := by positivity
  let N_scale : ℕ := Nat.ceil (((b - a) + 1) * K_small ^ m_exp) + 2
  let N₀ : ℕ := max N₁ N_scale
  have hN₀_ge1 : 1 ≤ N₀ := hN₁_ge1.trans (le_max_left _ _)
  let M : ℝ := M_proj_1 + C_boot
  refine ⟨N₀, hN₀_ge1, M, by positivity, fun {N} hN {b_ext u₀ v₀ u uN} huR hu_sol huN_sol ↦ ?_⟩
  have hN1_le : N₁ ≤ N := (le_max_left N₁ N_scale).trans hN
  have hN_ge1 : 1 ≤ N := hN₀_ge1.trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hdx_pos : 0 < (b - a) / (N : ℝ) := div_pos hL hN_pos
  have hN_gt_scale : ((b - a) + 1) * K_small ^ m_exp < (N : ℝ) := by
    have h1 : ((b - a) + 1) * K_small ^ m_exp ≤ Nat.ceil (((b - a) + 1) * K_small ^ m_exp) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (((b - a) + 1) * K_small ^ m_exp) : ℝ) < N_scale := by
      dsimp only [N_scale]; push_cast; linarith
    have h3 : (N_scale : ℝ) ≤ N := Nat.cast_le.2 ((le_max_right N₁ N_scale).trans hN)
    linarith
  have hdx_le1 : (b - a) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    have hKpow : (1 : ℝ) ≤ K_small ^ m_exp := one_le_pow₀ hKsmall_gt1.le
    nlinarith
  have hdx_delta_lt : ((b - a) / (N : ℝ)) ^ δ < K_small⁻¹ := by
    have h1 : (b - a) / (N : ℝ) < (K_small ^ m_exp)⁻¹ := by
      rw [lt_inv_comm₀ hdx_pos (by positivity), inv_div, lt_div_iff₀ hL]
      calc K_small ^ m_exp * (b - a)
          ≤ K_small ^ m_exp * ((b - a) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((b - a) + 1) * K_small ^ m_exp := by ring
        _ < (N : ℝ) := hN_gt_scale
    have h2 : ((b - a) / (N : ℝ)) ^ δ < ((K_small ^ m_exp)⁻¹) ^ δ :=
      Real.rpow_lt_rpow hdx_pos.le h1 hδ_pos
    have h3 : ((K_small ^ m_exp)⁻¹) ^ δ ≤ K_small⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      refine inv_anti₀ (by linarith) ?_
      have h1_le : (1 : ℝ) ≤ (m_exp : ℝ) * δ := by
        have hm1 : δ⁻¹ ≤ (m_exp : ℝ) :=
          (Nat.le_ceil δ⁻¹).trans (by dsimp only [m_exp]; push_cast; linarith)
        have hmul := mul_le_mul_of_nonneg_right hm1 hδ_pos.le
        rwa [inv_mul_cancel₀ hδ_pos.ne'] at hmul
      calc K_small = K_small ^ (1 : ℝ) := (Real.rpow_one K_small).symm
        _ ≤ K_small ^ ((m_exp : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le hKsmall_gt1.le h1_le
    exact h2.trans_le h3
  have hu_c1 : MemEvolutionC1 T u := by
    rw [isPeriodicPeridynamicSolution_def] at hu_sol; exact hu_sol.2.1
  have hu_ev_nn : 0 ≤ evolutionNorm T u := evolutionNorm_nonneg hT hu_c1
  have hu_ev_R₁ : evolutionNorm T u ≤ R₁ := huR.trans (le_max_right 1 R)
  have huN_c2_T : ContDiffOn ℝ 2 uN (Set.Icc 0 T) := by
    rw [isProjectedSpectralSemiDiscreteSolution_def] at huN_sol; exact huN_sol.2.1
  have huN_trig : ∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val := by
    rw [isProjectedSpectralSemiDiscreteSolution_def] at huN_sol; exact huN_sol.2.2.1
  let u₁ : ℝ → PeriodicSobolev 2 (b - a) 1 := fun t ↦
    PeriodicSobolevReal.equivNat 2 (b - a) 1
      (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t))
  let eN : ℝ → PeriodicSobolev 2 (b - a) 1 := fun t ↦ projSNSobolev N (u₁ t) - uN t
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2)
  have hφ_nonneg (t : ℝ) : 0 ≤ φ t := Real.sqrt_nonneg _
  have heN_trig {t : ℝ} (ht : t ∈ Set.Icc 0 T) : MemTrigPoly N (eN t).val := by
    rw [memTrigPoly_iff]
    intro k hk
    simp only [eN, PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic hL,
      torusSinCoeff_sub_periodic hL, torusCosCoeff_projSNSobolev, torusSinCoeff_projSNSobolev,
      hk, ↓reduceIte, zero_sub, neg_eq_zero]
    exact (memTrigPoly_iff N (uN t).val).1 (huN_trig t ht) k hk
  let logFactor : ℝ := Real.sqrt ((Nat.log 2 N + 2 : ℕ) : ℝ)
  have hlogF_ge1 : 1 ≤ logFactor := by
    dsimp only [logFactor]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.zero_le (Nat.log 2 N)])
  let θ : ℝ := ((C_bg + 1) * logFactor)⁻¹
  have hθ_pos : 0 < θ := inv_pos.2 (mul_pos (by linarith) (by linarith))
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [inv_le_one_iff₀]
    right
    nlinarith
  have herr_c1 : MemEvolutionC1 T (fun t ↦ projErrorCLM h1s N (u t)) :=
    (memEvolutionC1_iff T _).2
      ((projErrorCLM h1s N).contDiff.comp_contDiffOn ((memEvolutionC1_iff T u).1 hu_c1))
  obtain ⟨heN_c2_T, heN0_T, hvN0_T, -⟩ := eN_second_deriv_val_eq hT le_rfl h1s N hu_sol huN_sol
  change ContDiffOn ℝ 2 eN (Set.Icc 0 T) at heN_c2_T
  change eN 0 = 0 at heN0_T
  change derivWithin eN (Set.Icc 0 T) 0 = 0 at hvN0_T
  have hasymp1 : Real.exp ((K₂ * C_bg * logFactor) * T) * ((b - a) / (N : ℝ)) ^ δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (Real.rpow_nonneg hdx_pos.le _)).trans (hAsymp hN1_le)
    dsimp only [A_log]
    have hlog_nn : 0 ≤ logFactor := by positivity
    have hK2_nn : 0 ≤ K₂ * C_bg := by positivity
    nlinarith
  have hasymp2 : Real.exp ((K₂ * C_bg * logFactor) * T) * logFactor *
      ((b - a) / (N : ℝ)) ^ δ ≤ 1 := by
    have hlog_exp : logFactor ≤ Real.exp logFactor := by
      have h1 : logFactor ≤ logFactor + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp _)
    have hexp_prod : Real.exp ((K₂ * C_bg * logFactor) * T) * logFactor ≤
        Real.exp (A_log * logFactor) := by
      calc Real.exp ((K₂ * C_bg * logFactor) * T) * logFactor
          ≤ Real.exp ((K₂ * C_bg * logFactor) * T) * Real.exp logFactor := by gcongr
        _ = Real.exp ((K₂ * C_bg * logFactor) * T + logFactor) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (A_log * logFactor) := by
              refine Real.exp_le_exp.2 ?_
              dsimp only [A_log]
              have hlog_nn : 0 ≤ logFactor := by positivity
              have hK2_nn : 0 ≤ K₂ * C_bg := by positivity
              nlinarith
    exact (mul_le_mul_of_nonneg_right hexp_prod (Real.rpow_nonneg hdx_pos.le _)).trans
      (hAsymp hN1_le)
  have hboot_strict {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T)
      (hboot : ∀ t ∈ Set.Icc 0 t₁, φ t ≤ θ) :
      ∀ t ∈ Set.Icc 0 t₁, φ t < θ := by
    intro t ht
    have h1 := nonlinear_gronwall_on_subinterval hab hT hs hs's hsmid_lt_s rfl hr
      hC_even hInt hCags_pos hCagm_pos hCbg_pos hMp1_pos hMpm_pos hK₁_pos hK₂_pos rfl rfl
      hAg_s hAg_mid hBG hproj1_bd hprojm_bd hOpDiff hN_ge1 hdx_le1 hu_ev_R₁ hu_sol huN_sol
      eN rfl heN_c2_T ht₁ ht₁T hboot t ht
    have hpow_s' : ((b - a) / (N : ℝ)) ^ (s' - 1) ≤ 1 :=
      Real.rpow_le_one hdx_pos.le hdx_le1 (by linarith)
    have hprod : φ t * ((C_bg + 1) * logFactor) < 1 := by
      calc φ t * ((C_bg + 1) * logFactor)
          ≤ (C_boot * Real.exp ((K₂ * C_bg * logFactor) * T) *
              ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ *
              ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u) *
              ((C_bg + 1) * logFactor) := by gcongr
        _ = (C_boot * evolutionNorm T u * (C_bg + 1) * ((b - a) / (N : ℝ)) ^ (s' - 1)) *
              (Real.exp ((K₂ * C_bg * logFactor) * T) * logFactor *
                ((b - a) / (N : ℝ)) ^ δ) * ((b - a) / (N : ℝ)) ^ δ := by ring
        _ ≤ (C_boot * R₁ * (C_bg + 1) * 1) * 1 * ((b - a) / (N : ℝ)) ^ δ := by
              gcongr
        _ < (C_boot * R₁ * (C_bg + 1) + 2) * K_small⁻¹ := by
              rw [mul_one, mul_one]
              refine mul_lt_mul_of_pos_of_nonneg' (by linarith) hdx_delta_lt.le
                (by positivity) (by positivity)
        _ = K_small * K_small⁻¹ := rfl
        _ = 1 := mul_inv_cancel₀ (by linarith)
    dsimp only [θ]
    rw [← lt_div_iff₀ (mul_pos (by linarith) (by linarith)), one_div] at hprod
    exact hprod
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn
      ((heN_c2_T.continuousOn.norm.pow 2).add
        (((heN_c2_T.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc hT)
          le_rfl).norm.pow 2))
  have hφ0 : φ 0 = 0 := by simp [φ, heN0_T, hvN0_T]
  have hboot_all : ∀ t ∈ Set.Icc 0 T, φ t ≤ θ :=
    nonlinear_bootstrap_on_Icc hθ_pos hφ_cont hφ0 hboot_strict
  have heN_ev : evolutionNorm T eN ≤
      C_boot * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by
    refine evolutionNorm_le_of_sq_le hT.le (by positivity) fun t ht ↦ ?_
    have h1 := nonlinear_gronwall_on_subinterval hab hT hs hs's hsmid_lt_s rfl hr
      hC_even hInt hCags_pos hCagm_pos hCbg_pos hMp1_pos hMpm_pos hK₁_pos hK₂_pos rfl rfl
      hAg_s hAg_mid hBG hproj1_bd hprojm_bd hOpDiff hN_ge1 hdx_le1 hu_ev_R₁ hu_sol huN_sol
      eN rfl heN_c2_T hT le_rfl hboot_all t ht
    have h2 : φ t ≤ C_boot * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by
      have hdx_d_le1 : ((b - a) / (N : ℝ)) ^ δ ≤ 1 := Real.rpow_le_one hdx_pos.le hdx_le1 hδ_pos.le
      calc φ t
          ≤ C_boot * Real.exp ((K₂ * C_bg * logFactor) * T) *
              ((b - a) / (N : ℝ)) ^ δ * ((b - a) / (N : ℝ)) ^ δ *
              ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := h1
        _ = C_boot * (Real.exp ((K₂ * C_bg * logFactor) * T) * ((b - a) / (N : ℝ)) ^ δ) *
              ((b - a) / (N : ℝ)) ^ δ *
              ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by ring
        _ ≤ C_boot * 1 * 1 * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by gcongr
        _ = C_boot * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u := by rw [mul_one, mul_one]
    have hsq_φ : φ t ^ 2 = ‖eN t‖ ^ 2 + ‖derivWithin eN (Set.Icc 0 T) t‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [← hsq_φ]
    exact (pow_le_pow_left₀ (hφ_nonneg t) h2 2).trans_eq (by rw [mul_pow])
  have hfun_eq : (fun t ↦ u₁ t - uN t) = (fun t ↦ projErrorCLM h1s N (u t)) + eN :=
    funext fun t ↦ sub_eq_projErrorCLM_add h1s N (u t) (uN t)
  have heN_c1 : MemEvolutionC1 T eN := (memEvolutionC1_iff T eN).2 (heN_c2_T.of_le one_le_two)
  have hproj_s' := evolutionNorm_projErrorCLM_rpow_le hT h1s hs's hMp1_pos hdx_pos hdx_le1 hu_c1
    (hproj1_bd hN_ge1 hu_c1)
  change evolutionNorm T (fun t ↦ u₁ t - uN t) ≤ _
  rw [hfun_eq]
  have hadd_le : evolutionNorm T ((fun t ↦ projErrorCLM h1s N (u t)) + eN) ≤
      M_proj_1 * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u +
        C_boot * ((b - a) / (N : ℝ)) ^ (s' - 1) * evolutionNorm T u :=
    (evolutionNorm_add_le hT herr_c1 heN_c1).trans (add_le_add hproj_s' heN_ev)
  exact hadd_le.trans_eq (by dsimp only [M]; rw [add_mul, add_mul])

end NonlinearConvergence

end Papers.arxiv_2102_06485
