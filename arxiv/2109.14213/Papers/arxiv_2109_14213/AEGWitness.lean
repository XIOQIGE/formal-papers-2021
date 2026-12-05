/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.AEGDRD

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Verbatim Lemma D.7 and Non-Vacuity Witnesses for AEG and AEG-DRD

Verbatim proof of Lemma D.7 (`lemma_aeg_five`, ``, `main.tex:1012-1014`) under
Assumption 1(3) (`‖V(z; ξ)‖_∞ ≤ δ`) together with concrete finite-dimensional stochastic witnesses
demonstrating joint satisfiability and non-triviality of all hypotheses of Theorem D.2 (`thm_aeg` /
`thm_aeg_sqrt_rate` in `AEG.lean`) and Theorem D.3 (`thm_aeg_oneside` / `thm_aeg_oneside_sqrt_rate`
in `AEGDRD.lean`):

- `lemma_aeg_five`: exact expected adaptive weighted noise bound `≤ δ σ² / m + 4 d δ N^α` under
  Assumption 1(3) (`|g k ω i| ≤ δ` and `|gHat k ω i| ≤ δ`).
- `exists_nontrivial_aeg`: 2D bilinear saddle-game stochastic run (`V = -GameTheory.planarSkew`)
  on a fair coin (`Bool`) with `d = 2, m = 1, N = 1, L = 1, G = 2, D = 2, δ = 4, α = 1 / 2, η = 1,
  σ = 1`, strictly distinct shadow iterates `zHat 1 true ≠ zHat 1 false`, and verification of the
  `thm_aeg_sqrt_rate` convergence bound.
- `exists_nontrivial_aeg_oneside`: 2D two-block non-monotone saddle-game stochastic run
  (`V(x, y) = (-x, y)`) satisfying `IsOneSidedMVI V 0` while failing `IsStandardMVI V zStar` at
  every `zStar`, with strictly distinct shadow iterates `zHat 1 true ≠ zHat 1 false` and
  verification of the `thm_aeg_oneside_sqrt_rate` convergence bound.
-/

public section

namespace Papers.arxiv_2109_14213

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section AEGWitnesses

private noncomputable def aegCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def aegCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_aegCoinMeasure :
    IsProbabilityMeasure aegCoinMeasure where
  measure_univ := by
    simp only [aegCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma stronglyMeasurable_top_bool_aeg {E : Type*} [TopologicalSpace E] (f : Bool → E) :
    StronglyMeasurable[⊤] f := by
  have heq : f = fun b ↦ if b = true then f true else f false := by
    funext b; cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite (by trivial : MeasurableSet[⊤] {b : Bool | b = true})
    stronglyMeasurable_const stronglyMeasurable_const

private lemma memLp_bool_aeg {E : Type*} [NormedAddCommGroup E] (μ : Measure Bool)
    [IsProbabilityMeasure μ] (f : Bool → E) : MemLp f 2 μ :=
  MemLp.of_bound (stronglyMeasurable_top_bool_aeg f |>.mono le_top).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖)
    (ae_of_all μ fun b ↦ by cases b <;> simp)

private lemma unbiased_coin_noise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : E) :
    let noise : Bool → E := fun b ↦ if b then u else -u
    aegCoinMeasure[noise | ⊥] =ᵐ[aegCoinMeasure] 0 := by
  intro noise
  let : IsProbabilityMeasure aegCoinMeasure := isProbabilityMeasure_aegCoinMeasure
  have hint : ∀ (c : ℝ≥0∞) (a : Bool), c ≠ ⊤ → Integrable noise (c • Measure.dirac a) :=
    fun c a hc ↦ Integrable.smul_measure Integrable.of_finite hc
  rw [condExp_bot]
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  simp only [Pi.zero_apply, aegCoinMeasure]
  rw [integral_add_measure (hint _ true (by simp)) (hint _ false (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, noise, ↓reduceIte, Bool.false_eq_true, smul_neg, add_neg_cancel]

private lemma aeg_norm_smul_diagMul_diagInv_le {d : ℕ} {w : Fin d → ℝ} {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hw : ∀ i, δ ≤ w i) (u : EuclideanSpace ℝ (Fin d)) :
    ‖η • diagMul (diagInv w) u‖ ≤ η * ‖u‖ / δ := by
  have hsq : ‖η • diagMul (diagInv w) u‖ ^ 2 ≤ (η * ‖u‖ / δ) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη, mul_pow, norm_sq_eq_sum_sq]
    have hcoord : ∑ i : Fin d, (diagMul (diagInv w) u i) ^ 2 ≤ ‖u‖ ^ 2 / δ ^ 2 := by
      rw [norm_sq_eq_sum_sq, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [diagMul_apply, diagInv_apply, mul_pow]
      rw [inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ)
        (pow_le_pow_left₀ hδ.le (hw i) 2)
    calc
      η ^ 2 * ∑ i : Fin d, (diagMul (diagInv w) u i) ^ 2
          ≤ η ^ 2 * (‖u‖ ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left hcoord (sq_nonneg η)
      _ = (η * ‖u‖ / δ) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma aeg_norm_fst_le_prod {n₁ n₂ : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [prod_norm_sq_eq]; linarith [sq_nonneg ‖z.snd‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

/-- Concrete 2D bilinear saddle-game stochastic witness verifying all hypotheses and the
`thm_aeg_sqrt_rate` conclusion of Theorem D.2 (`thm-aeg`, `main.tex:698-715`) jointly
(`d = 2, m = 1, N = 1, L = 1, G = 2, D = 2, δ = 4, α = 1 / 2, η = 1, σ = 1`), with strictly
random shadow iterates `zHat 1 true ≠ zHat 1 false`. -/
theorem exists_nontrivial_aeg :
    let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -GameTheory.planarSkew x
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (z zHat g gHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      IsStandardMVI V 0 ∧
      (∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ k < 1, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) 1 1 2) ∧
      (∀ k < 1, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) 1 1 2) ∧
      (∀ k < 1, ∀ ω,
        zHat (k + 1) ω = z k ω + (1 : ℝ) • diagMul (diagInv (aegWeightH 4 (g · ω) (gHat · ω) k))
          (g k ω)) ∧
      (∀ k < 1, ∀ ω,
        z (k + 1) ω = z k ω + (1 : ℝ) • diagMul (diagInv (aegWeightS 4 (g · ω) (gHat · ω) k))
          (gHat k ω)) ∧
      (∀ k ≤ 1, ∀ ω, ‖z k ω - 0‖ ≤ 2) ∧
      (∀ k < 1, ∀ ω (i : Fin 2),
        aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ∧
      zHat 1 true ≠ zHat 1 false ∧
      (1 / (1 : ℝ)) * ∫ ω, ∑ k ∈ Finset.range 1,
        diagNormSq (diagInv (aegWeightH 4 (g · ω) (gHat · ω) k)) (V (z k ω)) ∂μ ≤ 2396 := by
  intro V
  let : IsProbabilityMeasure aegCoinMeasure := isProbabilityMeasure_aegCoinMeasure
  let z₀_pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hz0_norm : ‖z₀_pt‖ = 1 := by
    have hsq : ‖z₀_pt‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]; simp [z₀_pt]
    nlinarith [norm_nonneg z₀_pt]
  let noise0 : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then z₀_pt else -z₀_pt
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun k b ↦ if k = 0 then V z₀_pt + noise0 b else 0
  let zHat1 : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ z₀_pt + (1 : ℝ) • diagMul (diagInv (aegWeightH 4 (g · b) (fun _ ↦ 0) 0)) (g 0 b)
  let zHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun k b ↦ if k = 1 then zHat1 b else z₀_pt
  let gHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun k b ↦ if k = 0 then V (zHat1 b) else 0
  let z : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun k b ↦
      if k = 0 then z₀_pt
      else z₀_pt + (1 : ℝ) • diagMul (diagInv (aegWeightS 4 (g · b) (gHat · b) 0)) (gHat 0 b)
  have hmvi : IsStandardMVI V 0 := by
    refine isStandardMVI_iff.mpr fun x ↦ ?_
    simp only [V, sub_zero, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Fin.isValue, GameTheory.planarSkew_apply_zero,
      GameTheory.planarSkew_apply_one]
    linarith
  have hLip : ∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖ := by
    intro u v
    have hh := GameTheory.lipschitzWith_one_planarSkew.dist_le_mul u v
    have hneg : V u - V v = -(GameTheory.planarSkew u - GameTheory.planarSkew v) := by
      dsimp only [V]; abel
    rw [hneg, norm_neg]
    simpa only [NNReal.coe_one, dist_eq_norm] using hh
  have hV0 : V 0 = 0 := isStandardMVI_eq_zero_at_sol zero_le_one hLip hmvi
  have hV_norm : ∀ u, ‖V u‖ ≤ ‖u‖ := fun u ↦ by
    simpa only [hV0, sub_zero, one_mul] using hLip u 0
  have hnoise_norm : ∀ b, ‖noise0 b‖ = 1 := by
    rintro (_ | _) <;> simp [noise0, hz0_norm]
  have hg0_bdd : ∀ b, ‖g 0 b‖ ≤ 2 := fun b ↦ by
    simp only [g, ↓reduceIte]
    have hVz : ‖V z₀_pt‖ ≤ 1 := (hV_norm z₀_pt).trans_eq hz0_norm
    linarith [norm_add_le (V z₀_pt) (noise0 b), hnoise_norm b]
  have hH0_eq : ∀ b, aegWeightH 4 (g · b) (gHat · b) 0 = aegWeightH 4 (g · b) (fun _ ↦ 0) 0 :=
    fun b ↦ by ext i; simp [aegWeightH_apply, aegCumNormPre_apply]
  have hzHat1_bdd : ∀ b, ‖zHat1 b‖ ≤ 2 := fun b ↦ by
    have hH_ge : ∀ i, (4 : ℝ) ≤ aegWeightH 4 (g · b) (fun _ ↦ 0) 0 i :=
      fun i ↦ le_aegWeightH 4 (g · b) (fun _ ↦ 0) 0 i
    have hstep : ‖(1 : ℝ) • diagMul (diagInv (aegWeightH 4 (g · b) (fun _ ↦ 0) 0)) (g 0 b)‖ ≤
        1 * 2 / 4 :=
      (aeg_norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hH_ge _).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg0_bdd b) zero_le_one)
          (by norm_num))
    have htri : ‖zHat1 b‖ ≤ ‖z₀_pt‖ +
        ‖(1 : ℝ) • diagMul (diagInv (aegWeightH 4 (g · b) (fun _ ↦ 0) 0)) (g 0 b)‖ :=
      norm_add_le _ _
    linarith [hz0_norm]
  have hgHat0_bdd : ∀ b, ‖gHat 0 b‖ ≤ 2 := fun b ↦ by
    simp only [gHat, ↓reduceIte]
    exact (hV_norm (zHat1 b)).trans (hzHat1_bdd b)
  have hg_bo : ∀ k < 1,
      BatchOracleEval aegCoinFiltration (2 * k) aegCoinMeasure V (z k) (g k) 1 1 2 :=
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      have hz0_eq : z 0 = fun _ ↦ z₀_pt := rfl
      refine
        { batch_pos := le_rfl
          z_meas := by rw [hz0_eq]; exact stronglyMeasurable_const
          g_meas := stronglyMeasurable_top_bool_aeg _
          g_int := (memLp_bool_aeg aegCoinMeasure _).integrable one_le_two
          z_int := by rw [hz0_eq]; exact integrable_const (μ := aegCoinMeasure) (V z₀_pt)
          err_L2 := by
            have heq : (fun ω ↦ g 0 ω - V (z 0 ω)) = noise0 := by
              ext ω; simp [g, z]
            rw [heq]; exact memLp_bool_aeg aegCoinMeasure noise0
          unbiased := by
            have heq : (fun ω ↦ g 0 ω - V (z 0 ω)) = noise0 := by
              ext ω; simp [g, z]
            rw [heq]; exact unbiased_coin_noise z₀_pt
          var_le := by
            have hnorm : ∀ ω, ‖g 0 ω - V (z 0 ω)‖ ^ 2 = 1 := fun ω ↦ by
              simp only [g, z, ↓reduceIte, add_sub_cancel_left]; rw [hnoise_norm ω, one_pow]
            simp_rw [hnorm]
            simp only [integral_const, probReal_univ, one_smul, one_pow, Nat.cast_one, div_one,
              le_refl]
          g_bdd := hg0_bdd }
  have hgHat_bo : ∀ k < 1,
      BatchOracleEval aegCoinFiltration (2 * k + 1) aegCoinMeasure V (zHat (k + 1)) (gHat k)
        1 1 2 :=
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      refine
        { batch_pos := le_rfl
          z_meas := stronglyMeasurable_top_bool_aeg _
          g_meas := stronglyMeasurable_top_bool_aeg _
          g_int := (memLp_bool_aeg aegCoinMeasure _).integrable one_le_two
          z_int := (memLp_bool_aeg aegCoinMeasure _).integrable one_le_two
          err_L2 := by
            have heq : (fun ω ↦ gHat 0 ω - V (zHat 1 ω)) = fun _ ↦ 0 := by
              ext ω; simp [gHat, zHat]
            rw [heq]; exact memLp_const 0
          unbiased := by
            have heq : (fun ω ↦ gHat 0 ω - V (zHat 1 ω)) = 0 := by
              ext ω; simp [gHat, zHat]
            rw [heq, condExp_zero]
          var_le := by
            have hnorm : ∀ ω, ‖gHat 0 ω - V (zHat 1 ω)‖ ^ 2 = 0 := fun ω ↦ by
              simp [gHat, zHat]
            simp_rw [hnorm]
            simp only [integral_zero, one_pow, Nat.cast_one, div_one, zero_le_one]
          g_bdd := hgHat0_bdd }
  have hzHat_step : ∀ k < 1, ∀ ω,
      zHat (k + 1) ω = z k ω + (1 : ℝ) • diagMul (diagInv (aegWeightH 4 (g · ω) (gHat · ω) k))
        (g k ω) := fun k hk ω ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [zHat, z, ↓reduceIte, zHat1, hH0_eq ω]
  have hz_step : ∀ k < 1, ∀ ω,
      z (k + 1) ω = z k ω + (1 : ℝ) • diagMul (diagInv (aegWeightS 4 (g · ω) (gHat · ω) k))
        (gHat k ω) := fun k hk ω ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  have hz_bdd : ∀ k ≤ 1, ∀ ω, ‖z k ω - 0‖ ≤ 2 := fun k hk ω ↦ by
    rw [sub_zero]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [z, ↓reduceIte]; linarith [hz0_norm]
    · simp only [z, Nat.one_ne_zero, ↓reduceIte]
      have hS_ge : ∀ i, (4 : ℝ) ≤ aegWeightS 4 (g · ω) (gHat · ω) 0 i :=
        fun i ↦ le_aegWeightS 4 (g · ω) (gHat · ω) 0 i
      have hstep : ‖(1 : ℝ) • diagMul (diagInv (aegWeightS 4 (g · ω) (gHat · ω) 0)) (gHat 0 ω)‖ ≤
          1 * 2 / 4 :=
        (aeg_norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hS_ge _).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgHat0_bdd ω) zero_le_one)
            (by norm_num))
      have htri : ‖z₀_pt + (1 : ℝ) •
          diagMul (diagInv (aegWeightS 4 (g · ω) (gHat · ω) 0)) (gHat 0 ω)‖ ≤
          ‖z₀_pt‖ +
            ‖(1 : ℝ) • diagMul (diagInv (aegWeightS 4 (g · ω) (gHat · ω) 0)) (gHat 0 ω)‖ :=
        norm_add_le _ _
      linarith [hz0_norm]
  have hcum : ∀ k < 1, ∀ ω (i : Fin 2),
      aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    intro k hk ω i
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [aegCumNormPost_apply, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
      Real.one_rpow, mul_one]
    have hg_sq : (g 0 ω i) ^ 2 ≤ 4 := by
      have h1 : |g 0 ω i| ≤ 2 := (PiLp.norm_apply_le (g 0 ω) i).trans (hg0_bdd ω)
      have h2 := pow_le_pow_left₀ (abs_nonneg (g 0 ω i)) h1 2
      simpa [sq_abs] using h2.trans (by norm_num)
    have hgHat_sq : (gHat 0 ω i) ^ 2 ≤ 4 := by
      have h1 : |gHat 0 ω i| ≤ 2 := (PiLp.norm_apply_le (gHat 0 ω) i).trans (hgHat0_bdd ω)
      have h2 := pow_le_pow_left₀ (abs_nonneg (gHat 0 ω i)) h1 2
      simpa [sq_abs] using h2.trans (by norm_num)
    calc
      Real.sqrt ((g 0 ω i) ^ 2 + (gHat 0 ω i) ^ 2) ≤ Real.sqrt (8 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = 8 := Real.sqrt_sq (by norm_num)
      _ = 2 * 4 := by norm_num
  have hrate := thm_aeg_sqrt_rate (d := 2) (m := 1) (N := 1) le_rfl le_rfl hmvi
    (L := 1) (G := 2) (D := 2) (δ := 4) (α := 1 / 2) (η := 1) (σ := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num) le_rfl
    one_pos (by norm_num) hLip hg_bo hgHat_bo hzHat_step hz_step hz_bdd hcum
  have hrate_num : (1 / (1 : ℝ)) * ∫ ω, ∑ k ∈ Finset.range 1,
      diagNormSq (diagInv (aegWeightH 4 (g · ω) (gHat · ω) k)) (V (z k ω)) ∂aegCoinMeasure ≤
      2396 := by
    simp only [Nat.cast_one] at hrate
    exact hrate.trans_eq (by norm_num [Real.sqrt_one])
  have hne : zHat 1 true ≠ zHat 1 false := by
    have hgT0 : (g 0 true) 0 = 1 := by
      simp [g, V, z₀_pt, noise0, GameTheory.planarSkew_apply_zero]
    have hgF0 : (g 0 false) 0 = -1 := by
      simp [g, V, z₀_pt, noise0, GameTheory.planarSkew_apply_zero]
    have hz00 : z₀_pt 0 = 1 := by simp [z₀_pt]
    have hT0 : (zHat 1 true) 0 = 6 / 5 := by
      simp only [zHat, ↓reduceIte, zHat1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        diagMul_apply, diagInv_apply, aegWeightH_apply, aegCumNormPre_apply, Finset.range_zero,
        Finset.sum_empty, add_zero, zero_add, Finset.sum_range_one, hgT0, hz00]
      norm_num [Real.sqrt_one]
    have hF0 : (zHat 1 false) 0 = 4 / 5 := by
      simp only [zHat, ↓reduceIte, zHat1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        diagMul_apply, diagInv_apply, aegWeightH_apply, aegCumNormPre_apply, Finset.range_zero,
        Finset.sum_empty, add_zero, zero_add, Finset.sum_range_one, hgF0, hz00]
      norm_num [Real.sqrt_one]
    intro h
    have h0 := congrArg (fun u ↦ u 0) h
    linarith
  exact ⟨aegCoinMeasure, aegCoinFiltration, z, zHat, g, gHat, isProbabilityMeasure_aegCoinMeasure,
    hmvi, hLip, hg_bo, hgHat_bo, hzHat_step, hz_step, hz_bdd, hcum, hne, hrate_num⟩

/-- Concrete 2D (`n₁ = 1, n₂ = 1`) non-monotone saddle-game stochastic witness for
`thm_aeg_oneside` / `thm_aeg_oneside_sqrt_rate` (`main.tex:738-756`, `V(x, y) = (-x, y)`),
satisfying `IsOneSidedMVI V 0` while failing `IsStandardMVI V zStar` at **every** `zStar`, with
strictly random shadow iterates `zHat 1 true ≠ zHat 1 false`. -/
theorem exists_nontrivial_aeg_oneside :
    let V : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      fun z ↦ WithLp.toLp 2 (-z.fst, z.snd)
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (z zHat g gHat :
        ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧
      IsOneSidedMVI V 0 ∧
      (∀ zStar, ¬ IsStandardMVI V zStar) ∧
      (∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ k < 1, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) 1 1 2) ∧
      (∀ k < 1, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) 1 1 2) ∧
      (∀ k < 1, ∀ ω,
        zHat (k + 1) ω = WithLp.toLp 2
          ((z k ω).fst + (1 : ℝ) • diagMul (diagInv (aegDrdWeightA 4 (g · ω) (gHat · ω) k))
              (g k ω).fst,
            (z k ω).snd + ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (aegDrdWeightB 4 (g · ω) (gHat · ω) k)) (g k ω).snd)) ∧
      (∀ k < 1, ∀ ω,
        z (k + 1) ω = WithLp.toLp 2
          ((z k ω).fst + (1 : ℝ) • diagMul (diagInv (aegDrdWeightC 4 (g · ω) (gHat · ω) k))
              (gHat k ω).fst,
            (z k ω).snd + ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (aegDrdWeightD 4 (g · ω) (gHat · ω) k)) (gHat k ω).snd)) ∧
      (∀ k ≤ 1, ∀ ω, ‖z k ω - 0‖ ≤ 2) ∧
      (∀ k < 1, ∀ ω (i : Fin 1),
        aegDrdCumNormPostX (g · ω) (gHat · ω) k i ≤ 2 * 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∀ k < 1, ∀ ω (l : Fin 1),
        aegDrdCumNormPostY (g · ω) (gHat · ω) k l ≤ 2 * 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ∧
      zHat 1 true ≠ zHat 1 false ∧
      (1 / (1 : ℝ)) * ∫ ω, ∑ k ∈ Finset.range 1,
        diagNormSq (diagInv (aegDrdWeightC 4 (g · ω) (gHat · ω) k)) ((V (z k ω)).fst) ∂μ ≤
        2440 := by
  intro V
  let : IsProbabilityMeasure aegCoinMeasure := isProbabilityMeasure_aegCoinMeasure
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let z₀_pt : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (e1, 0)
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [norm_sq_eq_sum_sq]; simp [e1]
    nlinarith [norm_nonneg e1]
  have hz0_norm : ‖z₀_pt‖ = 1 := by
    have hsq : ‖z₀_pt‖ ^ 2 = 1 := by
      rw [prod_norm_sq_eq]
      change ‖e1‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1
      rw [he1_norm, norm_zero]; norm_num
    nlinarith [norm_nonneg z₀_pt]
  let noise0 : Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun b ↦ if b then z₀_pt else -z₀_pt
  let g : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b ↦ if k = 0 then V z₀_pt + noise0 b else 0
  let zHat1 : Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun b ↦ WithLp.toLp 2
      (z₀_pt.fst + (1 : ℝ) • diagMul (diagInv (aegDrdWeightA 4 (g · b) (fun _ ↦ 0) 0))
          (g 0 b).fst,
        z₀_pt.snd + ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (aegDrdWeightB 4 (g · b) (fun _ ↦ 0) 0)) (g 0 b).snd)
  let zHat : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b ↦ if k = 1 then zHat1 b else z₀_pt
  let gHat : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b ↦ if k = 0 then V (zHat1 b) else 0
  let z : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b ↦
      if k = 0 then z₀_pt
      else WithLp.toLp 2
        (z₀_pt.fst + (1 : ℝ) • diagMul (diagInv (aegDrdWeightC 4 (g · b) (gHat · b) 0))
            (gHat 0 b).fst,
          z₀_pt.snd + ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightD 4 (g · b) (gHat · b) 0)) (gHat 0 b).snd)
  have hmvi : IsOneSidedMVI V 0 := by
    refine isOneSidedMVI_iff.mpr fun w ↦ ?_
    change ⟪-w.fst, w.fst - 0⟫_ℝ ≤ 0
    rw [sub_zero, inner_neg_left, real_inner_self_eq_norm_sq, neg_nonpos]
    exact sq_nonneg _
  have hnot_std : ∀ zStar, ¬ IsStandardMVI V zStar := by
    intro zStar hstd
    let dlt : ℝ := if 0 ≤ zStar.snd 0 then 1 else -1
    let y : EuclideanSpace ℝ (Fin 1) := zStar.snd + WithLp.toLp 2 (fun _ ↦ dlt)
    let zTest : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (zStar.fst, y)
    have hle := isStandardMVI_iff.mp hstd zTest
    rw [WithLp.prod_inner_apply] at hle
    change ⟪(V zTest).fst, zTest.fst - zStar.fst⟫_ℝ +
      ⟪(V zTest).snd, zTest.snd - zStar.snd⟫_ℝ ≤ 0 at hle
    have hf : ⟪(V zTest).fst, zTest.fst - zStar.fst⟫_ℝ = 0 := by
      change ⟪-zStar.fst, zStar.fst - zStar.fst⟫_ℝ = 0
      simp
    have hs : ⟪(V zTest).snd, zTest.snd - zStar.snd⟫_ℝ = y 0 * dlt := by
      change ⟪y, y - zStar.snd⟫_ℝ = _
      have hsub : y - zStar.snd = WithLp.toLp 2 (fun _ ↦ dlt) := by dsimp only [y]; abel
      rw [hsub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp [mul_comm]
    rw [hf, zero_add, hs] at hle
    have hy0 : y 0 = zStar.snd 0 + dlt := rfl
    rw [hy0] at hle
    by_cases h0 : 0 ≤ zStar.snd 0
    · simp only [dlt, h0, ↓reduceIte] at hle; linarith
    · simp only [dlt, h0, ↓reduceIte] at hle; linarith
  have hLip : ∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖ := by
    intro u v
    have hsq : ‖V u - V v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [prod_norm_sq_eq, prod_norm_sq_eq]
      change ‖-u.fst - -v.fst‖ ^ 2 + ‖u.snd - v.snd‖ ^ 2 =
        ‖u.fst - v.fst‖ ^ 2 + ‖u.snd - v.snd‖ ^ 2
      rw [show -u.fst - -v.fst = -(u.fst - v.fst) by abel, norm_neg]
    have h1 : ‖V u - V v‖ ≤ ‖u - v‖ := by nlinarith [norm_nonneg (V u - V v), norm_nonneg (u - v)]
    simpa only [one_mul] using h1
  have hV_norm : ∀ u, ‖V u‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖V u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [prod_norm_sq_eq, prod_norm_sq_eq]
      change ‖-u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2
      rw [norm_neg]
    nlinarith [norm_nonneg (V u), norm_nonneg u]
  have hnoise_norm : ∀ b, ‖noise0 b‖ = 1 := by
    rintro (_ | _) <;> simp [noise0, hz0_norm]
  have hg0_bdd : ∀ b, ‖g 0 b‖ ≤ 2 := fun b ↦ by
    simp only [g, ↓reduceIte]
    have hVz : ‖V z₀_pt‖ = 1 := (hV_norm z₀_pt).trans hz0_norm
    linarith [norm_add_le (V z₀_pt) (noise0 b), hnoise_norm b]
  have hA0_eq : ∀ b, aegDrdWeightA 4 (g · b) (gHat · b) 0 =
      aegDrdWeightA 4 (g · b) (fun _ ↦ 0) 0 := fun b ↦ by
    ext i; simp [aegDrdWeightA_apply]
  have hB0_eq : ∀ b, aegDrdWeightB 4 (g · b) (gHat · b) 0 =
      aegDrdWeightB 4 (g · b) (fun _ ↦ 0) 0 := fun b ↦ by
    ext l; simp [aegDrdWeightB_apply]
  have hgsnd : ∀ b, (g 0 b).snd = 0 := fun b ↦ by
    cases b <;> simp [g, V, z₀_pt, noise0]
  have hzHat1_snd : ∀ b, (zHat1 b).snd = 0 := fun b ↦ by
    dsimp only [zHat1]
    change z₀_pt.snd + _ = 0
    rw [show z₀_pt.snd = (0 : EuclideanSpace ℝ (Fin 1)) from rfl, hgsnd b]
    ext l; simp
  have hzHat1_bdd : ∀ b, ‖zHat1 b‖ ≤ 2 := fun b ↦ by
    have hA_ge : ∀ i, (4 : ℝ) ≤ aegDrdWeightA 4 (g · b) (fun _ ↦ 0) 0 i :=
      fun i ↦ le_aegDrdWeightA 4 _ _ 0 i
    have hgfst : ‖(g 0 b).fst‖ ≤ 2 := (aeg_norm_fst_le_prod _).trans (hg0_bdd b)
    have hstepX : ‖(zHat1 b).fst - z₀_pt.fst‖ ≤ 1 * 2 / 4 := by
      have heq : (zHat1 b).fst - z₀_pt.fst =
          (1 : ℝ) • diagMul (diagInv (aegDrdWeightA 4 (g · b) (fun _ ↦ 0) 0)) (g 0 b).fst := by
        dsimp only [zHat1]; change z₀_pt.fst + _ - z₀_pt.fst = _; rw [add_sub_cancel_left]
      rw [heq]
      exact (aeg_norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hA_ge _).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgfst zero_le_one) (by norm_num))
    have hx_le : ‖(zHat1 b).fst‖ ≤ 3 / 2 := by
      have htri : ‖(zHat1 b).fst‖ ≤ ‖(zHat1 b).fst - z₀_pt.fst‖ + ‖z₀_pt.fst‖ := by
        simpa [sub_add_cancel] using norm_add_le ((zHat1 b).fst - z₀_pt.fst) z₀_pt.fst
      have hz0f : ‖z₀_pt.fst‖ = 1 := he1_norm
      linarith
    have hsq : ‖zHat1 b‖ ^ 2 ≤ 2 ^ 2 := by
      rw [prod_norm_sq_eq, hzHat1_snd b, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
      nlinarith [norm_nonneg (zHat1 b).fst]
    nlinarith [norm_nonneg (zHat1 b)]
  have hgHat0_bdd : ∀ b, ‖gHat 0 b‖ ≤ 2 := fun b ↦ by
    simp only [gHat, ↓reduceIte, hV_norm]; exact hzHat1_bdd b
  have hgHat0_snd : ∀ b, (gHat 0 b).snd = 0 := fun b ↦ by
    simp only [gHat, ↓reduceIte]
    change (zHat1 b).snd = 0
    exact hzHat1_snd b
  have hg_bo : ∀ k < 1,
      BatchOracleEval aegCoinFiltration (2 * k) aegCoinMeasure V (z k) (g k) 1 1 2 :=
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      have hz0_eq : z 0 = fun _ ↦ z₀_pt := rfl
      refine
        { batch_pos := le_rfl
          z_meas := by rw [hz0_eq]; exact stronglyMeasurable_const
          g_meas := stronglyMeasurable_top_bool_aeg _
          g_int := (memLp_bool_aeg aegCoinMeasure _).integrable one_le_two
          z_int := by rw [hz0_eq]; exact integrable_const (μ := aegCoinMeasure) (V z₀_pt)
          err_L2 := by
            have heq : (fun ω ↦ g 0 ω - V (z 0 ω)) = noise0 := by
              ext ω; simp [g, z]
            rw [heq]; exact memLp_bool_aeg aegCoinMeasure noise0
          unbiased := by
            have heq : (fun ω ↦ g 0 ω - V (z 0 ω)) = noise0 := by
              ext ω; simp [g, z]
            rw [heq]; exact unbiased_coin_noise z₀_pt
          var_le := by
            have hnorm : ∀ ω, ‖g 0 ω - V (z 0 ω)‖ ^ 2 = 1 := fun ω ↦ by
              simp only [g, z, ↓reduceIte, add_sub_cancel_left]; rw [hnoise_norm ω, one_pow]
            simp_rw [hnorm]
            simp only [integral_const, probReal_univ, one_smul, one_pow, Nat.cast_one, div_one,
              le_refl]
          g_bdd := hg0_bdd }
  have hgHat_bo : ∀ k < 1,
      BatchOracleEval aegCoinFiltration (2 * k + 1) aegCoinMeasure V (zHat (k + 1)) (gHat k)
        1 1 2 :=
    fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      refine
        { batch_pos := le_rfl
          z_meas := stronglyMeasurable_top_bool_aeg _
          g_meas := stronglyMeasurable_top_bool_aeg _
          g_int := (memLp_bool_aeg aegCoinMeasure _).integrable one_le_two
          z_int := (memLp_bool_aeg aegCoinMeasure _).integrable one_le_two
          err_L2 := by
            have heq : (fun ω ↦ gHat 0 ω - V (zHat 1 ω)) = fun _ ↦ 0 := by
              ext ω; simp [gHat, zHat]
            rw [heq]; exact memLp_const 0
          unbiased := by
            have heq : (fun ω ↦ gHat 0 ω - V (zHat 1 ω)) = 0 := by
              ext ω; simp [gHat, zHat]
            rw [heq, condExp_zero]
          var_le := by
            have hnorm : ∀ ω, ‖gHat 0 ω - V (zHat 1 ω)‖ ^ 2 = 0 := fun ω ↦ by
              simp [gHat, zHat]
            simp_rw [hnorm]
            simp only [integral_zero, one_pow, Nat.cast_one, div_one, zero_le_one]
          g_bdd := hgHat0_bdd }
  have hzHat_step : ∀ k < 1, ∀ ω,
      zHat (k + 1) ω = WithLp.toLp 2
        ((z k ω).fst + (1 : ℝ) • diagMul (diagInv (aegDrdWeightA 4 (g · ω) (gHat · ω) k))
            (g k ω).fst,
          (z k ω).snd + ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightB 4 (g · ω) (gHat · ω) k)) (g k ω).snd) := by
    intro k hk ω
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [zHat, z, ↓reduceIte, zHat1, hA0_eq ω, hB0_eq ω]
  have hz_step : ∀ k < 1, ∀ ω,
      z (k + 1) ω = WithLp.toLp 2
        ((z k ω).fst + (1 : ℝ) • diagMul (diagInv (aegDrdWeightC 4 (g · ω) (gHat · ω) k))
            (gHat k ω).fst,
          (z k ω).snd + ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightD 4 (g · ω) (gHat · ω) k)) (gHat k ω).snd) := by
    intro k hk ω
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  have hz_bdd : ∀ k ≤ 1, ∀ ω, ‖z k ω - 0‖ ≤ 2 := fun k hk ω ↦ by
    rw [sub_zero]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [z, ↓reduceIte]; linarith [hz0_norm]
    · have hC_ge : ∀ i, (4 : ℝ) ≤ aegDrdWeightC 4 (g · ω) (gHat · ω) 0 i :=
        fun i ↦ le_aegDrdWeightC 4 _ _ 0 i
      have hgfst : ‖(gHat 0 ω).fst‖ ≤ 2 := (aeg_norm_fst_le_prod _).trans (hgHat0_bdd ω)
      have hstepX : ‖(z 1 ω).fst - z₀_pt.fst‖ ≤ 1 * 2 / 4 := by
        have heq : (z 1 ω).fst - z₀_pt.fst =
            (1 : ℝ) • diagMul (diagInv (aegDrdWeightC 4 (g · ω) (gHat · ω) 0)) (gHat 0 ω).fst := by
          simp only [z, Nat.one_ne_zero, ↓reduceIte]
          change z₀_pt.fst + _ - z₀_pt.fst = _
          rw [add_sub_cancel_left]
        rw [heq]
        exact (aeg_norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hC_ge _).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgfst zero_le_one) (by norm_num))
      have hz1_snd : (z 1 ω).snd = 0 := by
        simp only [z, Nat.one_ne_zero, ↓reduceIte]
        change z₀_pt.snd + _ = 0
        rw [show z₀_pt.snd = (0 : EuclideanSpace ℝ (Fin 1)) from rfl, hgHat0_snd ω]
        ext l; simp
      have hx_le : ‖(z 1 ω).fst‖ ≤ 3 / 2 := by
        have htri : ‖(z 1 ω).fst‖ ≤ ‖(z 1 ω).fst - z₀_pt.fst‖ + ‖z₀_pt.fst‖ := by
          simpa [sub_add_cancel] using norm_add_le ((z 1 ω).fst - z₀_pt.fst) z₀_pt.fst
        have hz0f : ‖z₀_pt.fst‖ = 1 := he1_norm
        linarith
      have hsq : ‖z 1 ω‖ ^ 2 ≤ 2 ^ 2 := by
        rw [prod_norm_sq_eq, hz1_snd, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
        nlinarith [norm_nonneg (z 1 ω).fst]
      nlinarith [norm_nonneg (z 1 ω)]
  have hcumX : ∀ k < 1, ∀ ω (i : Fin 1),
      aegDrdCumNormPostX (g · ω) (gHat · ω) k i ≤ 2 * 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    intro k hk ω i
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [aegDrdCumNormPostX_apply, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.cast_one, Real.one_rpow, mul_one]
    have hg_sq : ((g 0 ω).fst i) ^ 2 ≤ 4 := by
      have h1 : |(g 0 ω).fst i| ≤ 2 :=
        (PiLp.norm_apply_le (g 0 ω).fst i).trans ((aeg_norm_fst_le_prod _).trans (hg0_bdd ω))
      have h2 := pow_le_pow_left₀ (abs_nonneg ((g 0 ω).fst i)) h1 2
      simpa [sq_abs] using h2.trans (by norm_num)
    have hgHat_sq : ((gHat 0 ω).fst i) ^ 2 ≤ 4 := by
      have h1 : |(gHat 0 ω).fst i| ≤ 2 :=
        (PiLp.norm_apply_le (gHat 0 ω).fst i).trans
          ((aeg_norm_fst_le_prod _).trans (hgHat0_bdd ω))
      have h2 := pow_le_pow_left₀ (abs_nonneg ((gHat 0 ω).fst i)) h1 2
      simpa [sq_abs] using h2.trans (by norm_num)
    calc
      Real.sqrt (((g 0 ω).fst i) ^ 2 + ((gHat 0 ω).fst i) ^ 2) ≤ Real.sqrt (8 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = 8 := Real.sqrt_sq (by norm_num)
      _ = 2 * 4 := by norm_num
  have hcumY : ∀ k < 1, ∀ ω (l : Fin 1),
      aegDrdCumNormPostY (g · ω) (gHat · ω) k l ≤ 2 * 4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    intro k hk ω l
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [aegDrdCumNormPostY_apply, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.cast_one, Real.one_rpow, mul_one]
    have hgs : (g 0 ω).snd l = 0 := by rw [hgsnd ω]; rfl
    have hgHs : (gHat 0 ω).snd l = 0 := by rw [hgHat0_snd ω]; rfl
    rw [hgs, hgHs]
    norm_num [Real.sqrt_zero]
  have hrate := thm_aeg_oneside_sqrt_rate (n₁ := 1) (n₂ := 1) (m := 1) (N := 1) le_rfl le_rfl hmvi
    (L := 1) (G := 2) (D := 2) (δ := 4) (α := 1 / 2) (η := 1) (σ := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num) le_rfl
    one_pos (by norm_num) hLip hg_bo hgHat_bo hzHat_step hz_step hz_bdd hcumX hcumY
  have hrate_num : (1 / (1 : ℝ)) * ∫ ω, ∑ k ∈ Finset.range 1,
      diagNormSq (diagInv (aegDrdWeightC 4 (g · ω) (gHat · ω) k)) ((V (z k ω)).fst)
        ∂aegCoinMeasure ≤ 2440 := by
    simp only [Nat.cast_one] at hrate
    exact hrate.trans_eq (by norm_num [Real.sqrt_one])
  have hne : zHat 1 true ≠ zHat 1 false := by
    have hgT0 : (g 0 true).fst 0 = 0 := by simp [g, V, z₀_pt, noise0, e1]
    have hgF0 : (g 0 false).fst 0 = -2 := by simp [g, V, z₀_pt, noise0, e1]; norm_num
    have hz00 : z₀_pt.fst 0 = 1 := rfl
    have hT0 : (zHat 1 true).fst 0 = 1 := by
      simp only [zHat, ↓reduceIte, zHat1]
      change z₀_pt.fst 0 + ((1 : ℝ) • diagMul (diagInv (aegDrdWeightA 4 (g · true) (fun _ ↦ 0) 0))
        (g 0 true).fst) 0 = 1
      simp only [PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply, aegDrdWeightA_apply,
        aegDrdCumNormPreX_apply, Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
        Finset.sum_range_one, hgT0, hz00]
      norm_num [Real.sqrt_zero]
    have hF0 : (zHat 1 false).fst 0 = 2 / 3 := by
      simp only [zHat, ↓reduceIte, zHat1]
      change z₀_pt.fst 0 + ((1 : ℝ) • diagMul (diagInv (aegDrdWeightA 4 (g · false) (fun _ ↦ 0) 0))
        (g 0 false).fst) 0 = 2 / 3
      simp only [PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply, aegDrdWeightA_apply,
        aegDrdCumNormPreX_apply, Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
        Finset.sum_range_one, hgF0, hz00]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [h4]
    intro h
    have h0 := congrArg (fun u ↦ u.fst 0) h
    linarith
  exact ⟨aegCoinMeasure, aegCoinFiltration, z, zHat, g, gHat, isProbabilityMeasure_aegCoinMeasure,
    hmvi, hnot_std, hLip, hg_bo, hgHat_bo, hzHat_step, hz_step, hz_bdd, hcumX, hcumY, hne,
    hrate_num⟩

end AEGWitnesses

/-! ### Verbatim Lemma D.7 (``, `main.tex:1012-1014`) under Assumption 1(3) -/

section LemmaAEGFive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrable_finset_sum_aeg {ι : Type*} (s : Finset ι) {μ : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        (fun ω ↦ f a ω) + fun ω ↦ ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aeg {ι : Type*} (s : Finset ι) {μ : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int := integrable_finset_sum_aeg s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_range_two_mul_aeg {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n), f t = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ (fun k ↦ f (2 * k) + f (2 * k + 1)) m, add_assoc]

private lemma sq_le_sq_of_abs_le_aeg {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h' := abs_le.mp h
  nlinarith

/-- Single-coordinate telescoping noise bound `≤ 2 * B` under `|⟪gSeq t ω, e⟫_ℝ| ≤ δ`. -/
private lemma sum_integral_coord_noise_linf_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} (hV_cont : Continuous V) {zSeq gSeq : ℕ → Ω → E}
    {m T : ℕ} {σ G δ B : ℝ} (hδ : 0 < δ) {e : E} (he : ‖e‖ ≤ 1)
    (hEval : ∀ t < T, BatchOracleEval ℱ t μ V (zSeq t) (gSeq t) m σ G)
    (hg_inf : ∀ t < T, ∀ ω, |⟪gSeq t ω, e⟫_ℝ| ≤ δ)
    (hBdd : ∀ ω, Real.sqrt (∑ j ∈ Finset.range T, ⟪gSeq j ω, e⟫_ℝ ^ 2) ≤ B) :
    (∀ t < T, Integrable (fun ω ↦ ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 /
      (δ + Real.sqrt (∑ j ∈ Finset.range (t + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2))) μ) ∧
    ∑ t ∈ Finset.range T, ∫ ω, ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 /
      (δ + Real.sqrt (∑ j ∈ Finset.range (t + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2)) ∂μ ≤ 2 * B := by
  let U : ℕ → Ω → ℝ := fun t ω ↦ Real.sqrt (∑ j ∈ Finset.range t, ⟪gSeq j ω, e⟫_ℝ ^ 2)
  let W : ℕ → Ω → ℝ := fun t ω ↦ (δ + U t ω)⁻¹
  have hU_nn : ∀ t ω, 0 ≤ U t ω := fun t ω ↦ Real.sqrt_nonneg _
  have hU_mono : ∀ t ω, U t ω ≤ U (t + 1) ω := fun t ω ↦
    Real.sqrt_le_sqrt (by rw [Finset.sum_range_succ]; linarith [sq_nonneg ⟪gSeq t ω, e⟫_ℝ])
  have hU_meas : ∀ t ≤ T, StronglyMeasurable[ℱ t] (U t) := fun t ht ↦
    Real.continuous_sqrt.comp_stronglyMeasurable
      (Finset.stronglyMeasurable_fun_sum (Finset.range t) fun j hj ↦
        ((((innerSL ℝ).flip e).continuous.comp_stronglyMeasurable
          (((hEval j ((Finset.mem_range.mp hj).trans_le ht)).g_meas).mono
            (ℱ.mono (by have := Finset.mem_range.mp hj; omega : j + 1 ≤ t)))).pow 2))
  have hW_meas : ∀ t ≤ T, StronglyMeasurable[ℱ t] (W t) := fun t ht ↦
    ((stronglyMeasurable_const.add (hU_meas t ht)).measurable.inv).stronglyMeasurable
  have hW_nn : ∀ t ω, 0 ≤ W t ω := fun t ω ↦ inv_nonneg.mpr (by linarith [hU_nn t ω])
  have hW_bdd : ∀ t ω, W t ω ≤ δ⁻¹ := fun t ω ↦ inv_anti₀ hδ (by linarith [hU_nn t ω])
  have herr_e_sq : ∀ t < T, ∀ ω,
      ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 ≤ ‖gSeq t ω - V (zSeq t ω)‖ ^ 2 := fun t _ ω ↦
    sq_le_sq_of_abs_le_aeg ((abs_real_inner_le_norm _ _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hint_w_err : ∀ t < T, ∀ {F : Ω → ℝ}, AEStronglyMeasurable F μ →
      (∀ ω, 0 ≤ F ω) → (∀ ω, F ω ≤ δ⁻¹) →
      Integrable (fun ω ↦ F ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) μ := by
    intro t ht F hFm hFnn hFle
    have herr_sq_int :=
      (memLp_two_iff_integrable_sq_norm (hEval t ht).err_L2.aestronglyMeasurable).mp
        (hEval t ht).err_L2
    have haesm : AEStronglyMeasurable
        (fun ω ↦ F ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) μ := by
      rw [show (fun ω ↦ F ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) =
          F * fun ω ↦ ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 by ext ω; simp]
      exact hFm.mul ((((innerSL ℝ).flip e).continuous.comp_aestronglyMeasurable
        (hEval t ht).err_L2.aestronglyMeasurable).pow 2)
    refine Integrable.mono' (herr_sq_int.const_mul δ⁻¹) haesm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hFnn ω) (sq_nonneg _))]
    exact mul_le_mul (hFle ω) (herr_e_sq t ht ω) (sq_nonneg _) (inv_nonneg.mpr hδ.le)
  have hint_term : ∀ t < T, Integrable (fun ω ↦ ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 /
      (δ + U (t + 1) ω)) μ := fun t ht ↦
    (hint_w_err t ht ((hW_meas (t + 1) (by omega)).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (hW_nn (t + 1)) (hW_bdd (t + 1))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [W]; rw [div_eq_inv_mul])
  refine ⟨hint_term, ?_⟩
  have hint_Wg : ∀ t < T, Integrable (fun ω ↦ W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) μ := by
    intro t ht
    have haesm : AEStronglyMeasurable (fun ω ↦ W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) μ := by
      rw [show (fun ω ↦ W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) =
          W t * fun ω ↦ ⟪gSeq t ω, e⟫_ℝ ^ 2 by ext ω; simp]
      exact ((hW_meas t ht.le).mono (ℱ.le t)).aestronglyMeasurable.mul
        ((((innerSL ℝ).flip e).continuous.comp_aestronglyMeasurable
          (hEval t ht).g_int.aestronglyMeasurable).pow 2)
    refine Integrable.of_bound haesm (δ⁻¹ * δ ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW_nn t ω) (sq_nonneg _))]
    exact mul_le_mul (hW_bdd t ω) (sq_le_sq_of_abs_le_aeg (hg_inf t ht ω))
      (sq_nonneg _) (inv_nonneg.mpr hδ.le)
  have hstep_le : ∀ t ∈ Finset.range T,
      ∫ ω, ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 / (δ + U (t + 1) ω) ∂μ ≤
        ∫ ω, W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ∂μ := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hmono := integral_mono (hint_term t ht_lt)
      (hint_w_err t ht_lt ((hW_meas t ht_lt.le).mono (ℱ.le t)).aestronglyMeasurable
        (hW_nn t) (hW_bdd t))
      (fun ω ↦ by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (by linarith [hU_nn t ω]) (by linarith [hU_mono t ω])) (sq_nonneg _))
    exact hmono.trans (batchOracleEval_weighted_coord_err_sq_le hV_cont (hEval t ht_lt) e
      (hW_meas t ht_lt.le) (hW_nn t) (inv_nonneg.mpr hδ.le) (hW_bdd t))
  have hpw_sum : ∀ ω, ∑ t ∈ Finset.range T, W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ 2 * B := by
    intro ω
    have hterm_le : ∀ t ∈ Finset.range T,
        W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ 2 * (U (t + 1) ω - U t ω) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hden_pos : 0 < δ + U t ω := by linarith [hU_nn t ω]
      have hUsq_t : U t ω ^ 2 = ∑ j ∈ Finset.range t, ⟪gSeq j ω, e⟫_ℝ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hUsq_t1 : U (t + 1) ω ^ 2 = ∑ j ∈ Finset.range (t + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hdiff_sq : ⟪gSeq t ω, e⟫_ℝ ^ 2 = U (t + 1) ω ^ 2 - U t ω ^ 2 := by
        rw [hUsq_t1, hUsq_t, Finset.sum_range_succ]; ring
      have hg_sq : ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ δ ^ 2 := sq_le_sq_of_abs_le_aeg (hg_inf t ht_lt ω)
      have hUt1_le : U (t + 1) ω ≤ U t ω + δ :=
        (abs_le_of_sq_le_sq' (by nlinarith [hU_nn t ω, hδ]) (by linarith [hU_nn t ω])).2
      calc
        W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2
            = (U (t + 1) ω - U t ω) * ((U (t + 1) ω + U t ω) * (δ + U t ω)⁻¹) := by
              dsimp only [W]; rw [hdiff_sq]; ring
        _ ≤ (U (t + 1) ω - U t ω) * ((2 * (δ + U t ω)) * (δ + U t ω)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden_pos.le))
                (sub_nonneg.mpr (hU_mono t ω))
        _ = 2 * (U (t + 1) ω - U t ω) := by field_simp [hden_pos.ne']
    have hsum := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ U t ω) T,
      show U 0 ω = 0 by simp [U], sub_zero] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (hBdd ω) (by norm_num))
  have hint_sum : ∑ t ∈ Finset.range T, ∫ ω, W t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ∂μ ≤ 2 * B := by
    rw [← integral_finset_sum_aeg (Finset.range T) (fun t ht ↦ hint_Wg t (Finset.mem_range.mp ht))]
    exact (integral_mono
      (integrable_finset_sum_aeg _ fun t ht ↦ hint_Wg t (Finset.mem_range.mp ht))
      (integrable_const _) hpw_sum).trans_eq (by simp)
  exact (Finset.sum_le_sum hstep_le).trans hint_sum

/-- Verbatim Lemma D.7 (``, `main.tex:1012-1014`): under Assumption 1(3)
(`‖V(z; ξ)‖_∞ ≤ δ`, giving `|g k ω i| ≤ δ` and `|gHat k ω i| ≤ δ`) and the cumulative-gradient
bound `aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * δ * (k + 1)^α`,
`𝔼 ∑_{k=0}^{N-1} (‖ε_k‖_{H_k⁻¹}² + ‖ε̂_k‖_{S_k⁻¹}²) ≤ δ σ² / m + 4 d δ N^α`. -/
theorem lemma_aeg_five {d : ℕ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV_cont : Continuous V)
    {z zHat g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m N : ℕ} (hN : 1 ≤ N) {σ G δ α : ℝ} (hδ : 0 < δ)
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hg_inf : ∀ k < N, ∀ ω (i : Fin d), |g k ω i| ≤ δ)
    (hgHat_inf : ∀ k < N, ∀ ω (i : Fin d), |gHat k ω i| ≤ δ)
    (hcum : ∀ k < N, ∀ ω (i : Fin d),
      aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) μ) ∧
    ∑ k ∈ Finset.range N, ∫ ω,
      (diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) ∂μ ≤
      δ * σ ^ 2 / (m : ℝ) + 4 * (d : ℝ) * δ * (N : ℝ) ^ α := by
  let zSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ if t % 2 = 0 then z (t / 2) else zHat (t / 2 + 1)
  let gSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ if t % 2 = 0 then g (t / 2) else gHat (t / 2)
  have hz_even : ∀ k, zSeq (2 * k) = z k := fun k ↦ by simp [zSeq, show (2 * k) / 2 = k by omega]
  have hg_even : ∀ k, gSeq (2 * k) = g k := fun k ↦ by simp [gSeq, show (2 * k) / 2 = k by omega]
  have hz_odd : ∀ k, zSeq (2 * k + 1) = zHat (k + 1) := fun k ↦ by
    simp [zSeq, show (2 * k + 1) / 2 = k by omega]
  have hg_odd : ∀ k, gSeq (2 * k + 1) = gHat k := fun k ↦ by
    simp [gSeq, show (2 * k + 1) / 2 = k by omega]
  have hEval : ∀ t < 2 * N, BatchOracleEval ℱ t μ V (zSeq t) (gSeq t) m σ G := by
    intro t ht; by_cases hev : t % 2 = 0
    · rw [show t = 2 * (t / 2) by omega, hz_even, hg_even]; exact hg (t / 2) (by omega)
    · rw [show t = 2 * (t / 2) + 1 by omega, hz_odd, hg_odd]; exact hgHat (t / 2) (by omega)
  have hsingle_inner : ∀ (u : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = u i := fun u i ↦ by
    simp [EuclideanSpace.inner_single_right]
  have hsingle_norm : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    intro i
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_eq_sum_sq, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hcoord : ∀ i : Fin d,
      (∀ k < N, Integrable (fun ω ↦
        (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ * (g k ω i - (V (z k ω)) i) ^ 2) μ) ∧
      (∀ k < N, Integrable (fun ω ↦
        (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
          (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2) μ) ∧
      ∑ k ∈ Finset.range N,
        ((∫ ω, (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ *
            (g k ω i - (V (z k ω)) i) ^ 2 ∂μ) +
          (∫ ω, (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
            (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2 ∂μ)) ≤
        4 * δ * (N : ℝ) ^ α := by
    intro i
    have hsum_even : ∀ n ω, ∑ j ∈ Finset.range (2 * n), (gSeq j ω i) ^ 2 =
        ∑ j ∈ Finset.range n, (g j ω i) ^ 2 + ∑ j ∈ Finset.range n, (gHat j ω i) ^ 2 := by
      intro n ω; rw [sum_range_two_mul_aeg (fun j ↦ (gSeq j ω i) ^ 2) n, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hg_even, hg_odd]
    have hsum_odd : ∀ k ω, ∑ j ∈ Finset.range (2 * k + 1), (gSeq j ω i) ^ 2 =
        ∑ j ∈ Finset.range (k + 1), (g j ω i) ^ 2 + ∑ j ∈ Finset.range k, (gHat j ω i) ^ 2 := by
      intro k ω
      rw [Finset.sum_range_succ, hsum_even k ω, hg_even,
        Finset.sum_range_succ (fun j ↦ (g j ω i) ^ 2) k]; ring
    have hsum_post : ∀ k ω, ∑ j ∈ Finset.range (2 * k + 2), (gSeq j ω i) ^ 2 =
        ∑ j ∈ Finset.range (k + 1), (g j ω i) ^ 2 +
          ∑ j ∈ Finset.range (k + 1), (gHat j ω i) ^ 2 := fun k ω ↦ by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, hsum_even (k + 1) ω]
    have hinf_seq : ∀ t < 2 * N, ∀ ω, |⟪gSeq t ω, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ δ := by
      intro t ht ω; rw [hsingle_inner]; by_cases hev : t % 2 = 0
      · rw [show t = 2 * (t / 2) by omega, hg_even]; exact hg_inf (t / 2) (by omega) ω i
      · rw [show t = 2 * (t / 2) + 1 by omega, hg_odd]; exact hgHat_inf (t / 2) (by omega) ω i
    have hBdd : ∀ ω,
        Real.sqrt (∑ j ∈ Finset.range (2 * N), ⟪gSeq j ω, EuclideanSpace.single i 1⟫_ℝ ^ 2) ≤
        2 * δ * (N : ℝ) ^ α := by
      intro ω
      have hc := hcum (N - 1) (Nat.sub_lt hN zero_lt_one) ω i
      simp only [aegCumNormPost_apply, Nat.sub_add_cancel hN] at hc
      simpa only [hsingle_inner, hsum_even N ω] using hc
    obtain ⟨hint, htot⟩ := sum_integral_coord_noise_linf_le hV_cont hδ (hsingle_norm i)
      hEval hinf_seq hBdd
    simp only [hsingle_inner, PiLp.sub_apply] at hint htot
    refine ⟨fun k hk ↦ (hint (2 * k) (by omega)).congr (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [hz_even, hg_even, hsum_odd k ω, div_eq_inv_mul,
          aegWeightH_apply, aegCumNormPre_apply]),
      fun k hk ↦ (hint (2 * k + 1) (by omega)).congr (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [hz_odd, hg_odd, show (2 * k + 1) + 1 = 2 * k + 2 by omega, hsum_post k ω,
          div_eq_inv_mul, aegWeightS_apply, aegCumNormPost_apply]), ?_⟩
    rw [sum_range_two_mul_aeg _ N] at htot
    refine (Eq.trans_le (Finset.sum_congr rfl fun k _ ↦ ?_) htot).trans_eq (by ring)
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [hz_even, hg_even, hsum_odd k ω, div_eq_inv_mul,
          aegWeightH_apply, aegCumNormPre_apply])
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [hz_odd, hg_odd, show (2 * k + 1) + 1 = 2 * k + 2 by omega, hsum_post k ω,
          div_eq_inv_mul, aegWeightS_apply, aegCumNormPost_apply])
  have h1_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω))) μ := by
    intro k hk; simp only [diagNormSq_apply, diagInv_apply, PiLp.sub_apply]
    exact integrable_finset_sum_aeg Finset.univ fun i _ ↦ (hcoord i).1 k hk
  have h2_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) μ := by
    intro k hk; simp only [diagNormSq_apply, diagInv_apply, PiLp.sub_apply]
    exact integrable_finset_sum_aeg Finset.univ fun i _ ↦ (hcoord i).2.1 k hk
  refine ⟨fun k hk ↦ (h1_int k hk).add (h2_int k hk), ?_⟩
  have hswap :
      ∑ k ∈ Finset.range N, ∫ ω,
        (diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
        diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
          (gHat k ω - V (zHat (k + 1) ω))) ∂μ =
      ∑ i : Fin d, ∑ k ∈ Finset.range N,
        ((∫ ω, (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ *
            (g k ω i - (V (z k ω)) i) ^ 2 ∂μ) +
          (∫ ω, (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
            (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2 ∂μ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [integral_add (h1_int k hk_lt) (h2_int k hk_lt)]
    simp only [diagNormSq_apply, diagInv_apply, PiLp.sub_apply]
    rw [integral_finset_sum_aeg Finset.univ (fun i _ ↦ (hcoord i).1 k hk_lt),
      integral_finset_sum_aeg Finset.univ (fun i _ ↦ (hcoord i).2.1 k hk_lt),
      ← Finset.sum_add_distrib]
  rw [hswap]
  have hsum4 : ∑ i : Fin d, ∑ k ∈ Finset.range N,
      ((∫ ω, (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ * (g k ω i - (V (z k ω)) i) ^ 2 ∂μ) +
        (∫ ω, (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
          (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2 ∂μ)) ≤
      4 * (d : ℝ) * δ * (N : ℝ) ^ α :=
    (Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hvar_nn : 0 ≤ δ * σ ^ 2 / (m : ℝ) := by positivity
  linarith

end LemmaAEGFive

end Papers.arxiv_2109_14213
