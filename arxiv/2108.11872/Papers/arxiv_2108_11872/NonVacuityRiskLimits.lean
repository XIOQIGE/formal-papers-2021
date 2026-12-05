module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.RiskLimits
public import Papers.arxiv_2108_11872.Setup

import Papers.arxiv_2108_11872.FastDecayExpSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Joint Non-Vacuity Witness for Iterated Risk-Limit Theorems

Explicit diagonal Gaussian sequence witness showing that all hypotheses of the slow power-law,
fast exponential-decay, and fast power-law iterated asymptotic risk-limit theorems are jointly
satisfiable under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_11872.nonvacuity_risk_limits`: joint sequence witness for
  `slow_decay_riskLimit_combined`, `fast_decay_riskLimit_exp`, and `fast_decay_riskLimit_poly`.

## Source correspondence

- Joint satisfiability verification for Corollaries `RiskLimit:Formal` and
  `RiskLimit:Lower:Formal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2108_11872

/-! ### Diagonal Gaussian and Floor/Ceil Sequence Helpers -/

private lemma gaussian_square_optLam (r : ℕ) [NeZero r] (X : Matrix (Fin r) (Fin r) ℝ)
    (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel r r X σ 1 hσ one_pos).optLam = σ ^ 2 := by
  rw [LinearRegressionModel.optLam_def]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  change σ ^ 2 * (r : ℝ) / (1 * (r : ℝ)) = σ ^ 2
  field_simp

private lemma rpow_neg_antitone_fin {r : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Antitone (fun i : Fin r => ((i : ℕ) + 1 : ℝ) ^ (-α)) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]) (neg_nonpos.mpr hα)

private lemma exp_neg_antitone_fin {r : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Antitone (fun i : Fin r => Real.exp (-ρ * (i : ℝ))) := by
  intro i j hij
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hij) (neg_nonpos.mpr hρ))

private lemma eventually_floor_two_thirds_ge_ceil_five_eighths :
    ∀ᶠ k : ℕ in atTop,
      2 ≤ Nat.floor (((k : ℝ) - 1) ^ (2 / 3 : ℝ)) ∧
        Nat.ceil (((k : ℝ) - 1) ^ (5 / 8 : ℝ)) ≤ Nat.floor (((k : ℝ) - 1) ^ (2 / 3 : ℝ)) := by
  have ht_sub : Tendsto (fun k : ℕ => (k : ℝ) - 1) atTop atTop :=
    tendsto_atTop.mpr fun B =>
      (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) (B + 1)).mono fun _ h => by
        linarith
  have ht58 : Tendsto (fun k : ℕ => ((k : ℝ) - 1) ^ (5 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp ht_sub
  have ht124 : Tendsto (fun k : ℕ => ((k : ℝ) - 1) ^ (1 / 24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp ht_sub
  have ht23 : Tendsto (fun k : ℕ => ((k : ℝ) - 1) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp ht_sub
  filter_upwards [eventually_ge_atTop 2, (tendsto_atTop.mp ht58) 1,
    (tendsto_atTop.mp ht124) 2, (tendsto_atTop.mp ht23) 2] with k hk2 h58 h124 h23
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hge2 : 2 ≤ Nat.floor (((k : ℝ) - 1) ^ (2 / 3 : ℝ)) :=
    Nat.le_floor (by simpa using h23)
  have hsplit : ((k : ℝ) - 1) ^ (2 / 3 : ℝ) =
      ((k : ℝ) - 1) ^ (5 / 8 : ℝ) * ((k : ℝ) - 1) ^ (1 / 24 : ℝ) := by
    rw [← Real.rpow_add hk1_pos]
    congr 1
    norm_num
  have hdiff : ((k : ℝ) - 1) ^ (5 / 8 : ℝ) + 1 ≤ ((k : ℝ) - 1) ^ (2 / 3 : ℝ) := by
    have hmul : ((k : ℝ) - 1) ^ (5 / 8 : ℝ) * 1 ≤
        ((k : ℝ) - 1) ^ (5 / 8 : ℝ) * (((k : ℝ) - 1) ^ (1 / 24 : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hceil_lt : (Nat.ceil (((k : ℝ) - 1) ^ (5 / 8 : ℝ)) : ℝ) <
      ((k : ℝ) - 1) ^ (5 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil_le : Nat.ceil (((k : ℝ) - 1) ^ (5 / 8 : ℝ)) ≤
      Nat.floor (((k : ℝ) - 1) ^ (2 / 3 : ℝ)) :=
    Nat.le_floor (hceil_lt.le.trans hdiff)
  exact ⟨hge2, hceil_le⟩

/-! ### Iterated Asymptotic Risk-Limits Joint Non-Vacuity Witness -/

/-- Joint sequence non-vacuity witness for `slow_decay_riskLimit_combined`,
`fast_decay_riskLimit_exp`, and `fast_decay_riskLimit_poly` on diagonal Gaussian regression model
sequences. -/
theorem nonvacuity_risk_limits :
    ∃ (α_slow α_fast ρ γ δ δ' δ'' eps : ℝ)
      (j : ℕ → ℕ) (lamStar lamMin η : ℕ → ℝ)
      (n d : ℕ → ℕ → ℕ) (_ : ∀ k m, NeZero (n k m)) (_ : ∀ k m, NeZero (d k m))
      (M_slow M_exp M_poly :
        ∀ k m, LinearRegressionModel (n k m) (d k m)
          ((Fin (n k m) → ℝ) × (Fin (d k m) → ℝ))),
      0 < α_slow ∧ α_slow < 1 ∧ 1 < α_fast ∧ 0 < ρ ∧ 0 < γ ∧
      0 < δ ∧ δ < 1 ∧ 0 < δ' ∧ δ' < 1 / 2 ∧ 0 < δ'' ∧ δ'' < 1 / 2 - δ' ∧
      0 < eps ∧ eps < 1 ∧
      (∀ᶠ k : ℕ in atTop, 2 ≤ j k ∧ j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ))) ∧
      (∀ᶠ k : ℕ in atTop,
        Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
          j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ''))) ∧
      (∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))) ∧
      (∀ k, lamMin k = lamStar k / 2) ∧
      (∀ k, η k = ((k : ℝ) * lamMin k)⁻¹) ∧
      (∀ᶠ k in atTop, Tendsto (n k) atTop atTop) ∧
      (∀ᶠ k in atTop, ∀ m, (d k m : ℝ) / (n k m : ℝ) = γ) ∧
      (∀ᶠ k in atTop, ∀ m, (M_slow k m).sampleCov.rank = min (d k m) (n k m)) ∧
      (∀ᶠ k in atTop, ∀ m (i : Fin (M_slow k m).sampleCov.rank),
        (M_slow k m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α_slow)) ∧
      (∀ᶠ k in atTop, ∀ m, (M_slow k m).optLam = lamStar k) ∧
      (∀ᶠ k in atTop, ∀ m, (M_slow k m).ψ = 1) ∧
      (∀ᶠ k in atTop, ∀ m, (M_exp k m).sampleCov.rank = min (d k m) (n k m)) ∧
      (∀ᶠ k in atTop, ∀ m (i : Fin (M_exp k m).sampleCov.rank),
        (M_exp k m).posEigenvalues i = Real.exp (-ρ * (i : ℝ))) ∧
      (∀ᶠ k in atTop, ∀ m, (M_exp k m).optLam = lamStar k) ∧
      (∀ᶠ k in atTop, ∀ m, (M_exp k m).ψ = 1) ∧
      (∀ᶠ k in atTop, ∀ m, (M_poly k m).sampleCov.rank = min (d k m) (n k m)) ∧
      (∀ᶠ k in atTop, ∀ m (i : Fin (M_poly k m).sampleCov.rank),
        (M_poly k m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α_fast)) ∧
      (∀ᶠ k in atTop, ∀ m, (M_poly k m).optLam = lamStar k) ∧
      (∀ᶠ k in atTop, ∀ m, (M_poly k m).ψ = 1) ∧
      Tendsto (fun k => limsup (fun m =>
          (M_slow k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
        atTop (𝓝 0) ∧
      Tendsto (fun k => liminf (fun m =>
          (M_exp k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
        atTop atTop ∧
      Tendsto (fun k => liminf (fun m =>
          (M_poly k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
        atTop atTop := by
  let α_slow : ℝ := 1 / 2
  let α_fast : ℝ := 2
  let ρ : ℝ := 1
  let γ : ℝ := 1
  let δ : ℝ := 1 / 4
  let δ' : ℝ := 1 / 8
  let δ'' : ℝ := 1 / 4
  let eps : ℝ := 1 / 2
  let j : ℕ → ℕ := fun k => Nat.floor (((k : ℝ) - 1) ^ (2 / 3 : ℝ))
  let lamStar : ℕ → ℝ := fun k => 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))
  let lamMin : ℕ → ℝ := fun k => lamStar k / 2
  let η : ℕ → ℝ := fun k => ((k : ℝ) * lamMin k)⁻¹
  let n : ℕ → ℕ → ℕ := fun _ m => m + 1
  let d : ℕ → ℕ → ℕ := fun _ m => m + 1
  have hlamStar_pos : ∀ k : ℕ, 2 ≤ k → 0 < lamStar k := by
    intro k hk
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hj_nn : (0 : ℝ) ≤ j k := Nat.cast_nonneg (j k)
    dsimp [lamStar, eps]
    exact div_pos (by linarith) (by linarith)
  let σ : ℕ → ℝ := fun k => if 2 ≤ k then Real.sqrt (lamStar k) else 1
  have hσ_pos : ∀ k : ℕ, 0 < σ k := by
    intro k
    by_cases hk : 2 ≤ k
    · simpa [σ, hk] using Real.sqrt_pos.mpr (hlamStar_pos k hk)
    · simp [σ, hk]
  let s_slow : ∀ m : ℕ, Fin (m + 1) → ℝ := fun _ i => ((i : ℕ) + 1 : ℝ) ^ (-α_slow)
  let s_exp : ∀ m : ℕ, Fin (m + 1) → ℝ := fun _ i => Real.exp (-ρ * (i : ℝ))
  let s_poly : ∀ m : ℕ, Fin (m + 1) → ℝ := fun _ i => ((i : ℕ) + 1 : ℝ) ^ (-α_fast)
  have hs_slow_pos : ∀ m i, 0 < s_slow m i := fun m i => by dsimp [s_slow]; positivity
  have hs_exp_pos : ∀ m i, 0 < s_exp m i := fun m i => Real.exp_pos _
  have hs_poly_pos : ∀ m i, 0 < s_poly m i := fun m i => by dsimp [s_poly]; positivity
  have hs_slow_anti : ∀ m, Antitone (s_slow m) :=
    fun _ => rpow_neg_antitone_fin (by dsimp [α_slow]; norm_num)
  have hs_exp_anti : ∀ m, Antitone (s_exp m) :=
    fun _ => exp_neg_antitone_fin (by dsimp [ρ]; norm_num)
  have hs_poly_anti : ∀ m, Antitone (s_poly m) :=
    fun _ => rpow_neg_antitone_fin (by dsimp [α_fast]; norm_num)
  let M_slow : ∀ k m, LinearRegressionModel (n k m) (d k m)
      ((Fin (n k m) → ℝ) × (Fin (d k m) → ℝ)) :=
    fun k m => gaussianLinearModel (m + 1) (m + 1)
      (Matrix.diagonal fun i => Real.sqrt (((m + 1 : ℕ) : ℝ) * s_slow m i))
      (σ k) 1 (hσ_pos k) one_pos
  let M_exp : ∀ k m, LinearRegressionModel (n k m) (d k m)
      ((Fin (n k m) → ℝ) × (Fin (d k m) → ℝ)) :=
    fun k m => gaussianLinearModel (m + 1) (m + 1)
      (Matrix.diagonal fun i => Real.sqrt (((m + 1 : ℕ) : ℝ) * s_exp m i))
      (σ k) 1 (hσ_pos k) one_pos
  let M_poly : ∀ k m, LinearRegressionModel (n k m) (d k m)
      ((Fin (n k m) → ℝ) × (Fin (d k m) → ℝ)) :=
    fun k m => gaussianLinearModel (m + 1) (m + 1)
      (Matrix.diagonal fun i => Real.sqrt (((m + 1 : ℕ) : ℝ) * s_poly m i))
      (σ k) 1 (hσ_pos k) one_pos
  have hj_slow : ∀ᶠ k : ℕ in atTop, 2 ≤ j k ∧ j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ)) := by
    filter_upwards [eventually_ge_atTop 2, eventually_floor_two_thirds_ge_ceil_five_eighths] with
      k hk2 ⟨hge2, _⟩
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hrpow : ((k : ℝ) - 1) ^ (2 / 3 : ℝ) ≤ ((k : ℝ) - 1) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [δ]; norm_num)
    exact ⟨hge2, Nat.floor_mono hrpow⟩
  have hj_fast : ∀ᶠ k : ℕ in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')) := by
    filter_upwards [eventually_ge_atTop 2, eventually_floor_two_thirds_ge_ceil_five_eighths] with
      k hk2 ⟨_, hceil⟩
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hceil' : Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k := by
      dsimp [δ', j]; rw [show (1 / 2 + 1 / 8 : ℝ) = 5 / 8 by norm_num]; exact hceil
    have hrpow : ((k : ℝ) - 1) ^ (2 / 3 : ℝ) ≤ ((k : ℝ) - 1) ^ (1 - δ'') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [δ'']; norm_num)
    exact ⟨hceil', Nat.floor_mono hrpow⟩
  have hn_tend : ∀ᶠ k in atTop, Tendsto (n k) atTop atTop :=
    Eventually.of_forall fun _ =>
      tendsto_atTop_mono (fun m => by dsimp [n]; omega) tendsto_id
  have hd_ratio : ∀ᶠ k in atTop, ∀ m, (d k m : ℝ) / (n k m : ℝ) = γ :=
    Eventually.of_forall fun _ m => by
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [d, n, γ]
      exact div_self hne
  have hr_slow : ∀ᶠ k in atTop, ∀ m, (M_slow k m).sampleCov.rank = min (d k m) (n k m) :=
    Eventually.of_forall fun k m => by
      dsimp [M_slow, d, n]
      rw [diag_gaussian_rank (m + 1) (s_slow m) (hs_slow_pos m) (σ k) (hσ_pos k), min_self]
  have hr_exp : ∀ᶠ k in atTop, ∀ m, (M_exp k m).sampleCov.rank = min (d k m) (n k m) :=
    Eventually.of_forall fun k m => by
      dsimp [M_exp, d, n]
      rw [diag_gaussian_rank (m + 1) (s_exp m) (hs_exp_pos m) (σ k) (hσ_pos k), min_self]
  have hr_poly : ∀ᶠ k in atTop, ∀ m, (M_poly k m).sampleCov.rank = min (d k m) (n k m) :=
    Eventually.of_forall fun k m => by
      dsimp [M_poly, d, n]
      rw [diag_gaussian_rank (m + 1) (s_poly m) (hs_poly_pos m) (σ k) (hσ_pos k), min_self]
  have heig_slow : ∀ᶠ k in atTop, ∀ m (i : Fin (M_slow k m).sampleCov.rank),
      (M_slow k m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α_slow) :=
    Eventually.of_forall fun k m i =>
      diag_gaussian_posEigenvalues (m + 1) (s_slow m) (hs_slow_pos m) (hs_slow_anti m)
        (σ k) (hσ_pos k) i
  have heig_exp : ∀ᶠ k in atTop, ∀ m (i : Fin (M_exp k m).sampleCov.rank),
      (M_exp k m).posEigenvalues i = Real.exp (-ρ * (i : ℝ)) :=
    Eventually.of_forall fun k m i =>
      diag_gaussian_posEigenvalues (m + 1) (s_exp m) (hs_exp_pos m) (hs_exp_anti m)
        (σ k) (hσ_pos k) i
  have heig_poly : ∀ᶠ k in atTop, ∀ m (i : Fin (M_poly k m).sampleCov.rank),
      (M_poly k m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α_fast) :=
    Eventually.of_forall fun k m i =>
      diag_gaussian_posEigenvalues (m + 1) (s_poly m) (hs_poly_pos m) (hs_poly_anti m)
        (σ k) (hσ_pos k) i
  have hopt_slow : ∀ᶠ k in atTop, ∀ m, (M_slow k m).optLam = lamStar k := by
    filter_upwards [eventually_ge_atTop 2] with k hk m
    dsimp [M_slow]
    rw [gaussian_square_optLam (m + 1) _ (σ k) (hσ_pos k)]
    simp only [σ, hk, ↓reduceIte]
    exact Real.sq_sqrt (hlamStar_pos k hk).le
  have hopt_exp : ∀ᶠ k in atTop, ∀ m, (M_exp k m).optLam = lamStar k := by
    filter_upwards [eventually_ge_atTop 2] with k hk m
    dsimp [M_exp]
    rw [gaussian_square_optLam (m + 1) _ (σ k) (hσ_pos k)]
    simp only [σ, hk, ↓reduceIte]
    exact Real.sq_sqrt (hlamStar_pos k hk).le
  have hopt_poly : ∀ᶠ k in atTop, ∀ m, (M_poly k m).optLam = lamStar k := by
    filter_upwards [eventually_ge_atTop 2] with k hk m
    dsimp [M_poly]
    rw [gaussian_square_optLam (m + 1) _ (σ k) (hσ_pos k)]
    simp only [σ, hk, ↓reduceIte]
    exact Real.sq_sqrt (hlamStar_pos k hk).le
  have hψ_slow : ∀ᶠ k in atTop, ∀ m, (M_slow k m).ψ = 1 :=
    Eventually.of_forall fun _ _ => rfl
  have hψ_exp : ∀ᶠ k in atTop, ∀ m, (M_exp k m).ψ = 1 :=
    Eventually.of_forall fun _ _ => rfl
  have hψ_poly : ∀ᶠ k in atTop, ∀ m, (M_poly k m).ψ = 1 :=
    Eventually.of_forall fun _ _ => rfl
  have hα_slow0 : 0 < α_slow := by dsimp [α_slow]; norm_num
  have hα_slow1 : α_slow < 1 := by dsimp [α_slow]; norm_num
  have hα_fast : 1 < α_fast := by dsimp [α_fast]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hγ0 : 0 < γ := by dsimp [γ]; norm_num
  have hδ0 : 0 < δ := by dsimp [δ]; norm_num
  have hδ1 : δ < 1 := by dsimp [δ]; norm_num
  have hδ'0 : 0 < δ' := by dsimp [δ']; norm_num
  have hδ'1 : δ' < 1 / 2 := by dsimp [δ']; norm_num
  have hδ''0 : 0 < δ'' := by dsimp [δ'']; norm_num
  have hδ''1 : δ'' < 1 / 2 - δ' := by dsimp [δ'', δ']; norm_num
  have heps0 : 0 < eps := by dsimp [eps]; norm_num
  have heps1 : eps < 1 := by dsimp [eps]; norm_num
  have hlim_slow := slow_decay_riskLimit_combined hα_slow0 hα_slow1 hγ0 hδ0 hδ1 heps0 heps1
    hj_slow (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) M_slow hn_tend hd_ratio hr_slow
    heig_slow hopt_slow hψ_slow
  have hlim_exp := fast_decay_riskLimit_exp hρ0 hγ0 hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
    hj_fast (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) M_exp hn_tend hd_ratio hr_exp
    heig_exp hopt_exp hψ_exp
  have hlim_poly := fast_decay_riskLimit_poly hα_fast hγ0 hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
    hj_fast (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) M_poly hn_tend hd_ratio hr_poly
    heig_poly hopt_poly hψ_poly
  exact ⟨α_slow, α_fast, ρ, γ, δ, δ', δ'', eps, j, lamStar, lamMin, η, n, d,
    fun _ _ => inferInstance, fun _ _ => inferInstance, M_slow, M_exp, M_poly,
    hα_slow0, hα_slow1, hα_fast, hρ0, hγ0, hδ0, hδ1, hδ'0, hδ'1, hδ''0, hδ''1, heps0, heps1,
    hj_slow, hj_fast, fun _ => rfl, fun _ => rfl, fun _ => rfl, hn_tend, hd_ratio,
    hr_slow, heig_slow, hopt_slow, hψ_slow, hr_exp, heig_exp, hopt_exp, hψ_exp,
    hr_poly, heig_poly, hopt_poly, hψ_poly, hlim_slow, hlim_exp, hlim_poly⟩

end Papers.arxiv_2108_11872
