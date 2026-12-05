module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, "Convergence of a spectral
   regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
   smoothness", arXiv:2109.02870, https://arxiv.org/abs/2109.02870, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126666. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.BackwardHeat

import PaperLib.Analysis.Sobolev.PeriodicBox.PowerSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Iterative Scheme and Cesàro Convergence for Backward Semilinear Reaction-Diffusion

Formalizes Section 3 of `prob4.tex` on a periodic box `Ω = ∏ j, (a j, b j)` (`s > d / 2`):
1. Time grid, kernel, stabilization: `timeGrid`, `gammaCoeff`, `gammaBar`, `stabConst`.
2. Duhamel operator, iteration, Cesàro: `backwardDuhamelOp`, `iterStep`, `iterSol`, `cesaroMean`.
3. Weighted contraction & co-coercivity: `sqrtGammaOp`, `invSqrtGammaOp`,
   `monotone_lipschitz_cocoercive`, `norm_invSqrtGammaOp_iterStep_sub_le`.
4. Repaired Theorems 9 & 10: `thm9_repaired`, `thm10_repaired`.
5. Michaelis–Menten remark & witness: `michaelisMenten`, `rem_michaelis_menten`,
   `thm10_repaired_witness`.

## Main declarations

* `Papers.arxiv_2109_02870.timeGrid`, `Papers.arxiv_2109_02870.timeGrid_mem_Ico`,
  `Papers.arxiv_2109_02870.gammaCoeff`, `Papers.arxiv_2109_02870.gammaBar`,
  `Papers.arxiv_2109_02870.gammaCoeff_eq_div`, `Papers.arxiv_2109_02870.gammaCoeff_zero`,
  `Papers.arxiv_2109_02870.gammaCoeff_pos`,
  `Papers.arxiv_2109_02870.gammaCoeff_antitone_left`,
  `Papers.arxiv_2109_02870.gammaCoeff_monotone_right`,
  `Papers.arxiv_2109_02870.gammaCoeff_le_gammaBar`,
  `Papers.arxiv_2109_02870.gammaCoeff_le_mul_exp`, `Papers.arxiv_2109_02870.stabConst`,
  `Papers.arxiv_2109_02870.stabConst_pos`, `Papers.arxiv_2109_02870.backwardDuhamelOp`,
  `Papers.arxiv_2109_02870.backwardDuhamelOp_coeff`,
  `Papers.arxiv_2109_02870.spectralCutProjReal_backwardDuhamelOp`,
  `Papers.arxiv_2109_02870.iterStep`, `Papers.arxiv_2109_02870.iterSol`,
  `Papers.arxiv_2109_02870.spectralCutProjReal_iterSol`,
  `Papers.arxiv_2109_02870.cesaroMean`,
  `Papers.arxiv_2109_02870.sqrtGammaOp`, `Papers.arxiv_2109_02870.invSqrtGammaOp`,
  `Papers.arxiv_2109_02870.monotone_lipschitz_cocoercive`,
  `Papers.arxiv_2109_02870.norm_invSqrtGammaOp_iterStep_sub_le`,
  `Papers.arxiv_2109_02870.thm9_repaired`, `Papers.arxiv_2109_02870.thm10_repaired`,
  `Papers.arxiv_2109_02870.michaelisMenten`, `Papers.arxiv_2109_02870.rem_michaelis_menten`,
  `Papers.arxiv_2109_02870.thm10_repaired_witness`

## Source correspondence

* `prob4.tex` (Section 3, lines 816–1055): `\label{eq:3.2}`, Michaelis–Menten remark.

## Formalization Notes

1. In `\label{thm:9}` and `\label{thm:10}`, the source assumes `0 < L₀ ≤ ∂_w F(w)` while clamping
   `F` to `F_{M_ε}` (derivative zero outside `[-M_ε, M_ε]`) and commutes `F_{M_ε}(u)` with
   spectral projections. The repaired theorems use global monotonicity and `L₁`-Lipschitz
   continuity of `F_cut` and contract in the `γ_ε^{-1/2}`-weighted `L²` norm via co-coercivity.
2. In `\label{thm:10}`, the claimed Cesàro rate `C (μ̄ / R) ^ R` fails in general; the repaired
   statement proves the sharp `O(1 / R)` rate.
3. In lines 1049–1055, `\sup_{|w| ≤ M} a b / (b + w)² ≤ a / b` fails for negative `w`; the
   repaired remark restricts to nonnegative concentrations `w ∈ [0, M]`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_02870

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

/-! ### 1. Time Grid, Backward Duhamel Kernel, and Stabilization Constant -/

section TimeGridAndKernel

/-- Backward discrete time grid `t_n = T - n * (T / N)` on `[0, T]`. -/
def timeGrid (T : ℝ) (N n : ℕ) : ℝ := T - (n : ℝ) * (T / (N : ℝ))

theorem timeGrid_def (T : ℝ) (N n : ℕ) : timeGrid T N n = T - (n : ℝ) * (T / (N : ℝ)) := by rfl
@[simp] theorem timeGrid_zero (T : ℝ) (N : ℕ) : timeGrid T N 0 = T := by simp [timeGrid_def]

/-- At `n = N ≥ 1`, `timeGrid T N N = 0`. -/
theorem timeGrid_self {T : ℝ} {N : ℕ} (hN : 1 ≤ N) : timeGrid T N N = 0 := by
  rw [timeGrid_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), sub_self]

/-- For `0 ≤ T`, `n ↦ timeGrid T N n` is antitone. -/
theorem timeGrid_antitone {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : Antitone (timeGrid T N) := fun m n h ↦ by
  rw [timeGrid_def, timeGrid_def]
  have hdiv : 0 ≤ T / (N : ℝ) := div_nonneg hT (Nat.cast_nonneg N)
  have hm : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 h; nlinarith

/-- For `0 < T`, `1 ≤ N`, and `1 ≤ n ≤ N`, `timeGrid T N n` lies in `[0, T)`. -/
theorem timeGrid_mem_Ico {T : ℝ} (hT : 0 < T) {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n)
    (hnN : n ≤ N) : timeGrid T N n ∈ Set.Ico 0 T := by
  have hdiv : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.2 (by omega))
  have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  rw [Set.mem_Ico, timeGrid_def]
  exact ⟨sub_nonneg.2 ((mul_le_mul_of_nonneg_right hnN' hdiv.le).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)))),
    sub_lt_self _ (mul_pos (by exact_mod_cast hn1) hdiv)⟩

/-- Backward Duhamel kernel `γ(t, T, λ) = ∫ s in t..T, exp ((s - t) * λ)`. -/
def gammaCoeff (t T lam : ℝ) : ℝ := ∫ s in t..T, Real.exp ((s - t) * lam)
theorem gammaCoeff_def (t T lam : ℝ) :
    gammaCoeff t T lam = ∫ s in t..T, Real.exp ((s - t) * lam) := by rfl

/-- Upper bound `γ̄(t, T, C) = C⁻¹ * (exp ((T - t) * C) - 1)`. -/
def gammaBar (t T C : ℝ) : ℝ := C⁻¹ * (Real.exp ((T - t) * C) - 1)
theorem gammaBar_def (t T C : ℝ) : gammaBar t T C = C⁻¹ * (Real.exp ((T - t) * C) - 1) := by rfl

private lemma gammaCoeff_eq_integral_zero (t T lam : ℝ) :
    gammaCoeff t T lam = ∫ x in (0 : ℝ)..(T - t), Real.exp (x * lam) := by
  rw [gammaCoeff_def]; simpa only [sub_self] using
    intervalIntegral.integral_comp_sub_right (a := t) (b := T) (fun x ↦ Real.exp (x * lam)) t

@[simp] theorem gammaCoeff_self (t lam : ℝ) : gammaCoeff t t lam = 0 := by simp [gammaCoeff_def]
@[simp] theorem gammaCoeff_zero (t T : ℝ) : gammaCoeff t T 0 = T - t := by simp [gammaCoeff_def]

/-- Closed-form evaluation of `gammaCoeff t T lam` for `lam ≠ 0`. -/
theorem gammaCoeff_eq_div {t T lam : ℝ} (hlam : lam ≠ 0) :
    gammaCoeff t T lam = (Real.exp ((T - t) * lam) - 1) / lam := by
  rw [gammaCoeff_eq_integral_zero]
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) (T - t),
      HasDerivAt (fun y : ℝ ↦ Real.exp (y * lam) / lam) (Real.exp (x * lam)) x := fun x _ ↦ by
    simpa [mul_div_cancel_right₀ _ hlam] using ((hasDerivAt_id x).mul_const lam).exp.div_const lam
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x * lam)).intervalIntegrable _ _),
    zero_mul, Real.exp_zero, sub_div]

/-- When `C ≠ 0`, `gammaBar t T C = gammaCoeff t T C`. -/
theorem gammaBar_eq_gammaCoeff {t T C : ℝ} (hC : C ≠ 0) : gammaBar t T C = gammaCoeff t T C := by
  rw [gammaBar_def, gammaCoeff_eq_div hC, div_eq_inv_mul, mul_comm]

/-- For `t < T`, `0 < gammaCoeff t T lam`. -/
theorem gammaCoeff_pos {t T lam : ℝ} (htT : t < T) : 0 < gammaCoeff t T lam := by
  rw [gammaCoeff_def]; exact intervalIntegral.integral_pos htT (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨t, Set.left_mem_Icc.2 htT.le, Real.exp_pos _⟩

/-- For `t ≤ T`, `0 ≤ gammaCoeff t T lam`. -/
theorem gammaCoeff_nonneg {t T lam : ℝ} (htT : t ≤ T) : 0 ≤ gammaCoeff t T lam := by
  rw [gammaCoeff_def]; exact intervalIntegral.integral_nonneg htT fun _ _ ↦ (Real.exp_pos _).le

/-- `t ↦ gammaCoeff t T lam` is antitone on `ℝ`. -/
theorem gammaCoeff_antitone_left {t₁ t₂ T lam : ℝ} (ht : t₁ ≤ t₂) :
    gammaCoeff t₂ T lam ≤ gammaCoeff t₁ T lam := by
  rw [gammaCoeff_eq_integral_zero, gammaCoeff_eq_integral_zero]
  have hint : ∀ a b, IntervalIntegrable (fun x : ℝ ↦ Real.exp (x * lam)) volume a b := fun _ _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (T - t₂)) (hint (T - t₂) (T - t₁))]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg (sub_le_sub_left ht T) fun _ _ ↦ (Real.exp_pos _).le)

/-- `lam ↦ gammaCoeff t T lam` is monotone on `ℝ`. -/
theorem gammaCoeff_monotone_right {t T lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    gammaCoeff t T lam₁ ≤ gammaCoeff t T lam₂ := by
  rw [gammaCoeff_def, gammaCoeff_def]
  have hint : ∀ l, IntervalIntegrable (fun s : ℝ ↦ Real.exp ((s - t) * l)) volume t T := fun _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rcases le_or_gt t T with htT | hTt
  · exact intervalIntegral.integral_mono_on htT (hint lam₁) (hint lam₂) fun s hs ↦
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlam (sub_nonneg.2 hs.1))
  · rw [intervalIntegral.integral_symm T t, intervalIntegral.integral_symm T t, neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on hTt.le (hint lam₂).symm (hint lam₁).symm fun s hs ↦
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hlam (sub_nonpos.2 hs.2))

/-- For `0 < C` and `lam ≤ C`, `gammaCoeff t T lam ≤ gammaBar t T C`. -/
theorem gammaCoeff_le_gammaBar {t T lam C : ℝ} (hC : 0 < C) (hlam : lam ≤ C) :
    gammaCoeff t T lam ≤ gammaBar t T C :=
  (gammaCoeff_monotone_right hlam).trans_eq (gammaBar_eq_gammaCoeff hC.ne').symm

/-- For `0 < C` and `t ≤ T`, `0 ≤ gammaBar t T C`. -/
theorem gammaBar_nonneg {t T C : ℝ} (hC : 0 < C) (htT : t ≤ T) : 0 ≤ gammaBar t T C := by
  rw [gammaBar_eq_gammaCoeff hC.ne']; exact gammaCoeff_nonneg htT

/-- Uniform exponential bound `gammaCoeff t T lam ≤ (T - t) * exp (max (T - t) 0 * max C 0)`
for `t ≤ T` and `lam ≤ C`. -/
theorem gammaCoeff_le_mul_exp {t T lam C : ℝ} (htT : t ≤ T) (hlam : lam ≤ C) :
    gammaCoeff t T lam ≤ (T - t) * Real.exp (max (T - t) 0 * max C 0) := by
  rw [gammaCoeff_def]
  refine (intervalIntegral.integral_mono_on htT
    ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
    fun s hs ↦ Real.exp_le_exp.2 ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
  exact (mul_le_mul_of_nonneg_left (hlam.trans (le_max_left C 0)) (sub_nonneg.2 hs.1)).trans
    (mul_le_mul_of_nonneg_right ((sub_le_sub_right hs.2 t).trans (le_max_left _ _))
      (le_max_right C 0))

private lemma abs_gammaCoeff_le {t T lam C : ℝ} (hlam0 : 0 ≤ lam) (hlamC : lam ≤ C) :
    |gammaCoeff t T lam| ≤ |T - t| * Real.exp (max (T - t) 0 * max C 0) := by
  rcases le_or_gt t T with htT | hTt
  · rw [abs_of_nonneg (gammaCoeff_nonneg htT), abs_of_nonneg (sub_nonneg.2 htT)]
    exact gammaCoeff_le_mul_exp htT hlamC
  · rw [gammaCoeff_def, intervalIntegral.integral_symm T t, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hTt.le fun _ _ ↦ (Real.exp_pos _).le),
      abs_of_neg (sub_neg.2 hTt), neg_sub]
    have hle1 : ∫ s in T..t, Real.exp ((s - t) * lam) ≤ (t - T) * 1 := by
      refine (intervalIntegral.integral_mono_on hTt.le ?_ intervalIntegrable_const fun s hs ↦
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs.2) hlam0)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
    exact hle1.trans (mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg (le_max_right _ _) (le_max_right _ _))) (sub_nonneg.2 hTt.le))

/-- Stabilization constant `K(L₁, t_n, T, C) = max (γ̄(t_n, T, C) * L₁) (exp (T * C))`. -/
def stabConst (L₁ t_n T C : ℝ) : ℝ := max (gammaBar t_n T C * L₁) (Real.exp (T * C))

theorem stabConst_def (L₁ t_n T C : ℝ) :
    stabConst L₁ t_n T C = max (gammaBar t_n T C * L₁) (Real.exp (T * C)) := by rfl
theorem le_stabConst_left (L₁ t_n T C : ℝ) : gammaBar t_n T C * L₁ ≤ stabConst L₁ t_n T C :=
  le_max_left _ _
theorem exp_le_stabConst (L₁ t_n T C : ℝ) : Real.exp (T * C) ≤ stabConst L₁ t_n T C :=
  le_max_right _ _

/-- For `0 < T` and `0 < C`, `1 < stabConst L₁ t_n T C`. -/
theorem one_lt_stabConst (L₁ t_n : ℝ) {T C : ℝ} (hT : 0 < T) (hC : 0 < C) :
    1 < stabConst L₁ t_n T C :=
  (Real.one_lt_exp_iff.2 (mul_pos hT hC)).trans_le (exp_le_stabConst L₁ t_n T C)

/-- For `0 < T` and `0 < C`, `0 < stabConst L₁ t_n T C`. -/
theorem stabConst_pos (L₁ t_n : ℝ) {T C : ℝ} (hT : 0 < T) (hC : 0 < C) :
    0 < stabConst L₁ t_n T C := zero_lt_one.trans (one_lt_stabConst L₁ t_n hT hC)

end TimeGridAndKernel

/-! ### 2. Backward Duhamel Multiplier Operator, Iterative Scheme, and Cesàro Means -/

section MultiplierAndScheme

private lemma one_le_one_add_freqSq {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    1 ≤ 1 + freqSq L k := le_add_of_nonneg_right (freqSq_nonneg L k)

private lemma realSubmoduleMultiplier_pt_le {d : ℕ} {L : Fin d → ℝ} {r s B : ℝ}
    {m : (Fin d → ℤ) → ℝ} (hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ B)
    (u : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    normWeight L s k * ‖(m k : ℂ) * u.coeff k‖ ≤ B * (normWeight L r k * ‖u.coeff k‖) := by
  have hwt : normWeight L s k = normWeight L r k * sobolevWeight L (s - r) k := by
    rw [normWeight_def, normWeight_def, mul_assoc (Real.sqrt _), ← sobolevWeight_add]; congr 2; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hwt,
    show normWeight L r k * sobolevWeight L (s - r) k * (|m k| * ‖u.coeff k‖) =
      (sobolevWeight L (s - r) k * |m k|) * (normWeight L r k * ‖u.coeff k‖) by ring]
  exact mul_le_mul_of_nonneg_right (hm k) (mul_nonneg (normWeight_nonneg L r k) (norm_nonneg _))

private lemma realSubmodule_norm_le_of_forall {d : ℕ} {L : Fin d → ℝ} {r s B : ℝ}
    {u : realSubmodule L r} {v : realSubmodule L s} (hB : 0 ≤ B)
    (h : ∀ k, normWeight L s k * ‖v.1.coeff k‖ ≤ B * (normWeight L r k * ‖u.1.coeff k‖)) :
    ‖v‖ ≤ B * ‖u‖ := by
  have hsq : ∀ {q : ℝ} (w : PeriodicBoxSobolev L q),
      HasSum (fun k ↦ (normWeight L q k * ‖w.coeff k‖) ^ 2) (‖w‖ ^ 2) := fun w ↦ by
    convert hasSum_norm_sq w using 2 with k; rw [mul_pow, normWeight_sq]
  have hle : ‖v‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
    rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (hsq v.1) ((hsq u.1).mul_left (B ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

private def realSubmoduleMultiplierCLM {d : ℕ} (L : Fin d → ℝ) (r s : ℝ)
    (m : (Fin d → ℤ) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ B) (heven : ∀ k, m (-k) = m k) :
    realSubmodule L r →L[ℝ] realSubmodule L s :=
  let toSob (u : realSubmodule L r) : PeriodicBoxSobolev L s :=
    { coeff := fun k ↦ (m k : ℂ) * u.1.coeff k
      memℓp := (u.1.memℓp.const_smul B).mono' fun k ↦ by
        rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (normWeight_nonneg L s k),
          Real.norm_of_nonneg (normWeight_nonneg L r k), Real.norm_of_nonneg hB]
        exact realSubmoduleMultiplier_pt_le hm u.1 k }
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨toSob u, by
        rw [mem_realSubmodule]; ext k; rw [conj_coeff]
        change starRingEnd ℂ ((m (-k) : ℂ) * u.1.coeff (-k)) = (m k : ℂ) * u.1.coeff k
        rw [heven k, map_mul, Complex.conj_ofReal, ← conj_coeff, mem_realSubmodule.1 u.2]⟩
      map_add' := fun u v ↦ Subtype.ext <| by
        ext k; change (m k : ℂ) * (u.1.coeff k + v.1.coeff k) =
          (m k : ℂ) * u.1.coeff k + (m k : ℂ) * v.1.coeff k; ring
      map_smul' := fun c u ↦ Subtype.ext <| by
        ext k; change (m k : ℂ) * (c • u).1.coeff k = (c • toSob u).coeff k
        simp only [Submodule.coe_smul_of_tower, real_smul_coeff]; ring }
    B fun u ↦ realSubmodule_norm_le_of_forall hB fun k ↦ realSubmoduleMultiplier_pt_le hm u.1 k

private lemma realSubmoduleMultiplierCLM_coeff {d : ℕ} {L : Fin d → ℝ} {r s : ℝ}
    {m : (Fin d → ℤ) → ℝ} {B : ℝ} {hB : 0 ≤ B}
    {hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ B} {heven : ∀ k, m (-k) = m k}
    (u : realSubmodule L r) (k : Fin d → ℤ) :
    ((realSubmoduleMultiplierCLM L r s m B hB hm heven u : realSubmodule L s) :
      PeriodicBoxSobolev L s).coeff k = (m k : ℂ) * (u : PeriodicBoxSobolev L r).coeff k := by rfl

private lemma norm_realSubmoduleMultiplierCLM_le {d : ℕ} {L : Fin d → ℝ} {r s : ℝ}
    {m : (Fin d → ℤ) → ℝ} {B : ℝ} {hB : 0 ≤ B}
    {hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ B} {heven : ∀ k, m (-k) = m k}
    {B' : ℝ} (hB' : 0 ≤ B') (hm' : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ B')
    (u : realSubmodule L r) :
    ‖realSubmoduleMultiplierCLM L r s m B hB hm heven u‖ ≤ B' * ‖u‖ :=
  realSubmodule_norm_le_of_forall hB' fun k ↦ realSubmoduleMultiplier_pt_le hm' u.1 k

private lemma inner_realSubmoduleMultiplierCLM_left {d : ℕ} {L : Fin d → ℝ} {r : ℝ}
    {m : (Fin d → ℤ) → ℝ} {B : ℝ} {hB : 0 ≤ B}
    {hm : ∀ k, sobolevWeight L (r - r) k * |m k| ≤ B} {heven : ∀ k, m (-k) = m k}
    (u v : realSubmodule L r) :
    ⟪realSubmoduleMultiplierCLM L r r m B hB hm heven u, v⟫_ℝ =
      ⟪u, realSubmoduleMultiplierCLM L r r m B hB hm heven v⟫_ℝ := by
  apply Complex.ofReal_injective; rw [← real_inner_coe_eq, ← real_inner_coe_eq]
  refine (hasSum_inner _ v.1).unique ?_; convert hasSum_inner u.1 _ using 2 with k
  simp only [realSubmoduleMultiplierCLM_coeff, map_mul, Complex.conj_ofReal]; ring

private lemma sobolevWeight_cut_le {d : ℕ} (L : Fin d → ℝ) (s C : ℝ) {k : Fin d → ℤ}
    (hk : 1 + freqSq L k ≤ C) : sobolevWeight L s k ≤ max C 1 ^ (max s 0 / 2) := by
  rw [sobolevWeight_def]; rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_left ((one_le_one_add_freqSq L k).trans hk)]
    exact Real.rpow_le_rpow (zero_lt_one.trans_le (one_le_one_add_freqSq L k)).le hk (by linarith)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_freqSq L k)
      (by linarith)).trans (Real.one_le_rpow (le_max_right C 1) (by positivity))

private lemma backwardDuhamelOp_multiplier_bound {d : ℕ} (L : Fin d → ℝ) (s t T C : ℝ)
    (k : Fin d → ℤ) :
    sobolevWeight L (s - 0) k *
        |if 1 + freqSq L k ≤ C then gammaCoeff t T (1 + freqSq L k) else 0| ≤
      max C 1 ^ (max s 0 / 2) * (|T - t| * Real.exp (max (T - t) 0 * max C 0)) := by
  rw [sub_zero]; split_ifs with hk
  · exact mul_le_mul (sobolevWeight_cut_le L s C hk)
      (abs_gammaCoeff_le (zero_le_one.trans (one_le_one_add_freqSq L k)) hk) (abs_nonneg _)
      (Real.rpow_nonneg (by positivity) _)
  · rw [abs_zero, mul_zero]; positivity

/-- Backward Duhamel multiplier operator `realSubmodule L 0 →L[ℝ] realSubmodule L s`
multiplying mode `k` by `gammaCoeff t T (1 + freqSq L k)` when `1 + freqSq L k ≤ C`. -/
def backwardDuhamelOp {d : ℕ} (L : Fin d → ℝ) (s t T C : ℝ) :
    realSubmodule L 0 →L[ℝ] realSubmodule L s :=
  realSubmoduleMultiplierCLM L 0 s
    (fun k ↦ if 1 + freqSq L k ≤ C then gammaCoeff t T (1 + freqSq L k) else 0)
    (max C 1 ^ (max s 0 / 2) * (|T - t| * Real.exp (max (T - t) 0 * max C 0)))
    (by positivity) (backwardDuhamelOp_multiplier_bound L s t T C) (fun k ↦ by simp [freqSq_neg])

theorem backwardDuhamelOp_def {d : ℕ} (L : Fin d → ℝ) (s t T C : ℝ)
    (u : realSubmodule L 0) (k : Fin d → ℤ) :
    ((backwardDuhamelOp L s t T C u : realSubmodule L s) : PeriodicBoxSobolev L s).coeff k =
      if 1 + freqSq L k ≤ C then
        (gammaCoeff t T (1 + freqSq L k) : ℂ) * (u : PeriodicBoxSobolev L 0).coeff k
      else 0 := by rw [backwardDuhamelOp, realSubmoduleMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem backwardDuhamelOp_coeff {d : ℕ} (L : Fin d → ℝ) (s t T C : ℝ)
    (u : realSubmodule L 0) (k : Fin d → ℤ) :
    ((backwardDuhamelOp L s t T C u : realSubmodule L s) : PeriodicBoxSobolev L s).coeff k =
      if 1 + freqSq L k ≤ C then
        (gammaCoeff t T (1 + freqSq L k) : ℂ) * (u : PeriodicBoxSobolev L 0).coeff k
      else 0 := backwardDuhamelOp_def L s t T C u k

@[simp] theorem spectralCutProjReal_backwardDuhamelOp {d : ℕ} (L : Fin d → ℝ) (s t T C : ℝ)
    (u : realSubmodule L 0) :
    spectralCutProjReal L s C (backwardDuhamelOp L s t T C u) = backwardDuhamelOp L s t T C u := by
  apply Subtype.ext; ext k
  simp only [coe_spectralCutProjReal, spectralCutProj_coeff, backwardDuhamelOp_coeff]
  split_ifs <;> rfl

/-- Operator norm bound for `backwardDuhamelOp` when `t ≤ T`, `1 ≤ C`, and `0 ≤ s`. -/
theorem norm_backwardDuhamelOp_le {d : ℕ} (L : Fin d → ℝ) {s t T C : ℝ}
    (hs : 0 ≤ s) (htT : t ≤ T) (hC : 1 ≤ C) (u : realSubmodule L 0) :
    ‖backwardDuhamelOp L s t T C u‖ ≤ C ^ (s / 2) * gammaBar t T C * ‖u‖ := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine norm_realSubmoduleMultiplierCLM_le
    (mul_nonneg (Real.rpow_nonneg hC0.le _) (gammaBar_nonneg hC0 htT)) (fun k ↦ ?_) u
  rw [sub_zero]; split_ifs with hk
  · rw [abs_of_nonneg (gammaCoeff_nonneg htT)]
    exact mul_le_mul (by simpa [max_eq_left hC, max_eq_left hs] using sobolevWeight_cut_le L s C hk)
      (gammaCoeff_le_gammaBar hC0 hk) (gammaCoeff_nonneg htT) (Real.rpow_nonneg hC0.le _)
  · rw [abs_zero, mul_zero]; exact mul_nonneg (Real.rpow_nonneg hC0.le _) (gammaBar_nonneg hC0 htT)

section IterScheme

variable {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
  (F_cut : ℝ → ℝ) (hFc : Continuous F_cut) (t T C K : ℝ)
  (gTε : realSubmodule (fun j ↦ b j - a j) 0)

/-- One-step fixed-point operator of the backward reaction-diffusion iterative scheme. -/
def iterStep (u : realSubmodule (fun j ↦ b j - a j) s) :
    realSubmodule (fun j ↦ b j - a j) s :=
  let L := fun j ↦ b j - a j
  (K + 1)⁻¹ • (K • u + backwardHeatCutLiftReal L 0 s (T - t) C gTε -
    backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc u))

theorem iterStep_def (u : realSubmodule (fun j ↦ b j - a j) s) :
    iterStep a b hab hs F_cut hFc t T C K gTε u =
      (K + 1)⁻¹ • (K • u + backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C gTε -
        backwardDuhamelOp (fun j ↦ b j - a j) s t T C (realComposeReal a b hab hs F_cut hFc u)) :=
  by rfl

/-- `iterStep` preserves the range of `spectralCutProjReal _ s C`. -/
theorem spectralCutProjReal_iterStep {u : realSubmodule (fun j ↦ b j - a j) s}
    (hu : spectralCutProjReal (fun j ↦ b j - a j) s C u = u) :
    spectralCutProjReal (fun j ↦ b j - a j) s C (iterStep a b hab hs F_cut hFc t T C K gTε u) =
      iterStep a b hab hs F_cut hFc t T C K gTε u := by
  rw [iterStep_def, map_smul, map_sub, map_add, map_smul, hu,
    spectralCutProjReal_backwardHeatCutLiftReal, spectralCutProjReal_backwardDuhamelOp]

/-- Iterative solution sequence `{u_ε^{r, n}}_{r ∈ ℕ}` starting from `u⁰ = 0`. -/
def iterSol : ℕ → realSubmodule (fun j ↦ b j - a j) s
  | 0 => 0
  | r + 1 => iterStep a b hab hs F_cut hFc t T C K gTε (iterSol r)

@[simp] theorem iterSol_zero : iterSol a b hab hs F_cut hFc t T C K gTε 0 = 0 := by rfl

theorem iterSol_succ (r : ℕ) : iterSol a b hab hs F_cut hFc t T C K gTε (r + 1) =
    (K + 1)⁻¹ • (K • iterSol a b hab hs F_cut hFc t T C K gTε r +
      backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C gTε -
      backwardDuhamelOp (fun j ↦ b j - a j) s t T C
        (realComposeReal a b hab hs F_cut hFc (iterSol a b hab hs F_cut hFc t T C K gTε r))) :=
  by rfl

/-- Every iterate `iterSol ... r` lies in `ran(spectralCutProjReal L s C)`. -/
@[simp] theorem spectralCutProjReal_iterSol (r : ℕ) :
    spectralCutProjReal (fun j ↦ b j - a j) s C (iterSol a b hab hs F_cut hFc t T C K gTε r) =
      iterSol a b hab hs F_cut hFc t T C K gTε r := by
  induction r with
  | zero => exact map_zero _
  | succ r ih => exact spectralCutProjReal_iterStep a b hab hs F_cut hFc t T C K gTε ih

end IterScheme

/-- Characterization of fixed points of `iterStep` when `K + 1 ≠ 0`. -/
theorem iterStep_eq_self_iff {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F_cut : ℝ → ℝ) (hFc : Continuous F_cut) (t T C : ℝ) {K : ℝ}
    (hK : K + 1 ≠ 0) (gTε : realSubmodule (fun j ↦ b j - a j) 0)
    (u : realSubmodule (fun j ↦ b j - a j) s) :
    iterStep a b hab hs F_cut hFc t T C K gTε u = u ↔
      u = backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C gTε -
        backwardDuhamelOp (fun j ↦ b j - a j) s t T C (realComposeReal a b hab hs F_cut hFc u) := by
  rw [iterStep_def, add_sub_assoc]; constructor
  · intro h; have hmul := congrArg ((K + 1) • ·) h
    rw [smul_smul, mul_inv_cancel₀ hK, one_smul, add_smul, one_smul] at hmul
    exact (add_left_cancel hmul).symm
  · intro h
    calc (K + 1)⁻¹ • (K • u + (backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C gTε -
            backwardDuhamelOp (fun j ↦ b j - a j) s t T C (realComposeReal a b hab hs F_cut hFc u)))
        = (K + 1)⁻¹ • (K • u + (1 : ℝ) • u) := by rw [← h, one_smul]
      _ = u := by rw [← add_smul, smul_smul, inv_mul_cancel₀ hK, one_smul]

/-- Cesàro mean `R⁻¹ • ∑ r ∈ range (R + 1), u r`. -/
def cesaroMean {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) (R : ℕ) : E :=
  (R : ℝ)⁻¹ • ∑ r ∈ Finset.range (R + 1), u r

theorem cesaroMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) (R : ℕ) :
    cesaroMean u R = (R : ℝ)⁻¹ • ∑ r ∈ Finset.range (R + 1), u r := by rfl

/-- Quantitative `O(1 / R)` Cesàro error bound for any geometrically convergent sequence. -/
theorem norm_cesaroMean_sub_le_of_geometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u_bar : E} {C_geom μ : ℝ}
    (hC : 0 ≤ C_geom) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hgeom : ∀ r : ℕ, ‖u r - u_bar‖ ≤ C_geom * μ ^ r) {R : ℕ} (hR : 1 ≤ R) :
    ‖cesaroMean u R - u_bar‖ ≤ (C_geom / (1 - μ) + ‖u_bar‖) / (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.2 (by omega)
  have hgs : ∑ r ∈ Finset.range (R + 1), μ ^ r ≤ (1 - μ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (sub_pos.2 hμ1), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hμ0 _)
  have hsum : ‖∑ r ∈ Finset.range (R + 1), (u r - u_bar)‖ ≤ C_geom / (1 - μ) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun r _ ↦ hgeom r).trans <| by
      rw [← Finset.mul_sum, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hgs hC
  have hdiff : cesaroMean u R - u_bar =
      (R : ℝ)⁻¹ • ((∑ r ∈ Finset.range (R + 1), (u r - u_bar)) + u_bar) := by
    rw [cesaroMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      sub_add_eq_sub_sub, sub_add_cancel, smul_sub, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hsum le_rfl))
    (inv_nonneg.2 hR_pos.le)

end MultiplierAndScheme

/-! ### 3. Weighted Hilbert Contraction and Baillon–Haddad Co-coercivity -/

section WeightedContraction

private lemma sqrtGamma_multiplier_bound {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (0 - 0) k *
        |if 1 + freqSq L k ≤ C then Real.sqrt (gammaCoeff t T (1 + freqSq L k)) else 0| ≤
      Real.sqrt (max (T - t) 0 * Real.exp (max (T - t) 0 * max C 0)) := by
  rw [sub_self, sobolevWeight_zero_left, one_mul]; split_ifs with hk
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; apply Real.sqrt_le_sqrt
    rcases le_or_gt t T with htT | hTt
    · exact (gammaCoeff_le_mul_exp htT hk).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hle : gammaCoeff t T (1 + freqSq L k) ≤ 0 := by
        rw [gammaCoeff_def, intervalIntegral.integral_symm T t]
        exact neg_nonpos.2 (intervalIntegral.integral_nonneg hTt.le fun _ _ ↦ (Real.exp_pos _).le)
      exact hle.trans (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
  · rw [abs_zero]; exact Real.sqrt_nonneg _

/-- Fourier multiplier `realSubmodule L 0 →L[ℝ] realSubmodule L 0` multiplying mode `k` by
`√(gammaCoeff t T (1 + freqSq L k))` when `1 + freqSq L k ≤ C` and `0` otherwise. -/
def sqrtGammaOp {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) :
    realSubmodule L 0 →L[ℝ] realSubmodule L 0 :=
  realSubmoduleMultiplierCLM L 0 0
    (fun k ↦ if 1 + freqSq L k ≤ C then Real.sqrt (gammaCoeff t T (1 + freqSq L k)) else 0)
    (Real.sqrt (max (T - t) 0 * Real.exp (max (T - t) 0 * max C 0))) (Real.sqrt_nonneg _)
    (sqrtGamma_multiplier_bound L t T C) (fun k ↦ by simp [freqSq_neg])

theorem sqrtGammaOp_def {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (u : realSubmodule L 0)
    (k : Fin d → ℤ) :
    ((sqrtGammaOp L t T C u : realSubmodule L 0) : PeriodicBoxSobolev L 0).coeff k =
      if 1 + freqSq L k ≤ C then
        (Real.sqrt (gammaCoeff t T (1 + freqSq L k)) : ℂ) * (u : PeriodicBoxSobolev L 0).coeff k
      else 0 := by rw [sqrtGammaOp, realSubmoduleMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem sqrtGammaOp_coeff {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (u : realSubmodule L 0)
    (k : Fin d → ℤ) :
    ((sqrtGammaOp L t T C u : realSubmodule L 0) : PeriodicBoxSobolev L 0).coeff k =
      if 1 + freqSq L k ≤ C then
        (Real.sqrt (gammaCoeff t T (1 + freqSq L k)) : ℂ) * (u : PeriodicBoxSobolev L 0).coeff k
      else 0 := sqrtGammaOp_def L t T C u k

/-- `sqrtGammaOp` is self-adjoint on `realSubmodule L 0`. -/
theorem inner_sqrtGammaOp_left {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (u v : realSubmodule L 0) :
    ⟪sqrtGammaOp L t T C u, v⟫_ℝ = ⟪u, sqrtGammaOp L t T C v⟫_ℝ :=
  inner_realSubmoduleMultiplierCLM_left u v

/-- Operator norm bound `‖sqrtGammaOp L t T C u‖ ≤ √(gammaBar t T C) * ‖u‖`. -/
theorem norm_sqrtGammaOp_le {d : ℕ} (L : Fin d → ℝ) (t T : ℝ) {C : ℝ} (hC : 0 < C)
    (u : realSubmodule L 0) : ‖sqrtGammaOp L t T C u‖ ≤ Real.sqrt (gammaBar t T C) * ‖u‖ := by
  refine norm_realSubmoduleMultiplierCLM_le (Real.sqrt_nonneg _) (fun k ↦ ?_) u
  rw [sub_zero, sobolevWeight_zero_left, one_mul]; split_ifs with hk
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (gammaCoeff_le_gammaBar hC hk)
  · rw [abs_zero]; exact Real.sqrt_nonneg _

/-- Squared norm bound `‖sqrtGammaOp L t T C u‖ ^ 2 ≤ gammaBar t T C * ‖u‖ ^ 2`. -/
theorem norm_sq_sqrtGammaOp_le {d : ℕ} (L : Fin d → ℝ) {t T C : ℝ} (hC : 0 < C) (htT : t ≤ T)
    (u : realSubmodule L 0) : ‖sqrtGammaOp L t T C u‖ ^ 2 ≤ gammaBar t T C * ‖u‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sqrtGammaOp_le L t T hC u) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (gammaBar_nonneg hC htT)])

private lemma invSqrtGamma_multiplier_bound {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (0 - 0) k *
        |if 1 + freqSq L k ≤ C then (Real.sqrt (gammaCoeff t T (1 + freqSq L k)))⁻¹ else 0| ≤
      if t < T then (Real.sqrt (gammaCoeff t T 1))⁻¹ else 0 := by
  rw [sub_self, sobolevWeight_zero_left, one_mul]; split_ifs with hk htT
  · rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.2 (gammaCoeff_pos htT))
      (Real.sqrt_le_sqrt (gammaCoeff_monotone_right (one_le_one_add_freqSq L k)))
  · have hle : gammaCoeff t T (1 + freqSq L k) ≤ 0 := by
      rw [gammaCoeff_def, intervalIntegral.integral_symm T t]
      exact neg_nonpos.2 (intervalIntegral.integral_nonneg (not_lt.1 htT)
        fun _ _ ↦ (Real.exp_pos _).le)
    rw [Real.sqrt_eq_zero_of_nonpos hle, inv_zero, abs_zero]
  · rw [abs_zero]; exact inv_nonneg.2 (Real.sqrt_nonneg _)
  · rw [abs_zero]

/-- Inverse square-root Duhamel multiplier `invSqrtGammaOp L t T C` on `realSubmodule L 0`. -/
def invSqrtGammaOp {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) :
    realSubmodule L 0 →L[ℝ] realSubmodule L 0 :=
  realSubmoduleMultiplierCLM L 0 0
    (fun k ↦ if 1 + freqSq L k ≤ C then (Real.sqrt (gammaCoeff t T (1 + freqSq L k)))⁻¹ else 0)
    (if t < T then (Real.sqrt (gammaCoeff t T 1))⁻¹ else 0)
    (by split_ifs <;> positivity) (invSqrtGamma_multiplier_bound L t T C)
    (fun k ↦ by simp [freqSq_neg])

theorem invSqrtGammaOp_def {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (u : realSubmodule L 0)
    (k : Fin d → ℤ) :
    ((invSqrtGammaOp L t T C u : realSubmodule L 0) : PeriodicBoxSobolev L 0).coeff k =
      if 1 + freqSq L k ≤ C then
        ((Real.sqrt (gammaCoeff t T (1 + freqSq L k)))⁻¹ : ℂ) *
          (u : PeriodicBoxSobolev L 0).coeff k
      else 0 := by rw [invSqrtGammaOp, realSubmoduleMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem invSqrtGammaOp_coeff {d : ℕ} (L : Fin d → ℝ) (t T C : ℝ) (u : realSubmodule L 0)
    (k : Fin d → ℤ) :
    ((invSqrtGammaOp L t T C u : realSubmodule L 0) : PeriodicBoxSobolev L 0).coeff k =
      if 1 + freqSq L k ≤ C then
        ((Real.sqrt (gammaCoeff t T (1 + freqSq L k)))⁻¹ : ℂ) *
          (u : PeriodicBoxSobolev L 0).coeff k
      else 0 := invSqrtGammaOp_def L t T C u k

/-- Operator norm bound for `invSqrtGammaOp` when `t < T`. -/
theorem norm_invSqrtGammaOp_le {d : ℕ} (L : Fin d → ℝ) {t T : ℝ} (htT : t < T) (C : ℝ)
    (u : realSubmodule L 0) : ‖invSqrtGammaOp L t T C u‖ ≤ (Real.sqrt (gammaCoeff t T 1))⁻¹ * ‖u‖ :=
  norm_realSubmoduleMultiplierCLM_le (by positivity) (fun k ↦ by
    simpa only [htT, ↓reduceIte] using invSqrtGamma_multiplier_bound L t T C k) u

/-- Exact cancellation `invSqrtGammaOp (inclusion (backwardDuhamelOp y)) = sqrtGammaOp y`. -/
theorem invSqrtGammaOp_backwardDuhamelOp {d : ℕ} (L : Fin d → ℝ) {s t T C : ℝ}
    (htT : t < T) (hs0 : 0 ≤ s) (y : realSubmodule L 0) :
    invSqrtGammaOp L t T C (inclusionReal L hs0 (backwardDuhamelOp L s t T C y)) =
      sqrtGammaOp L t T C y := by
  apply Subtype.ext; ext k
  simp only [invSqrtGammaOp_coeff, coe_inclusionReal, inclusion_coeff, backwardDuhamelOp_coeff,
    sqrtGammaOp_coeff]
  split_ifs with hk
  · have hpos : 0 < gammaCoeff t T (1 + freqSq L k) := gammaCoeff_pos htT
    have hcancel : (Real.sqrt (gammaCoeff t T (1 + freqSq L k)))⁻¹ *
        gammaCoeff t T (1 + freqSq L k) = Real.sqrt (gammaCoeff t T (1 + freqSq L k)) := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hpos.le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_mul]
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hcancel]
  · simp

/-- Exact inversion on the spectral cutoff range:
`sqrtGammaOp (invSqrtGammaOp w) = spectralCutProjReal L 0 C w` for `t < T`. -/
theorem sqrtGammaOp_invSqrtGammaOp {d : ℕ} (L : Fin d → ℝ) {t T C : ℝ} (htT : t < T)
    (w : realSubmodule L 0) :
    sqrtGammaOp L t T C (invSqrtGammaOp L t T C w) = spectralCutProjReal L 0 C w := by
  apply Subtype.ext; ext k
  simp only [sqrtGammaOp_coeff, invSqrtGammaOp_coeff, coe_spectralCutProjReal,
    spectralCutProj_coeff]
  split_ifs with hk
  · rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (gammaCoeff_pos htT)).ne', Complex.ofReal_one, one_mul]
  · simp

/-- Norm upper bound `‖invSqrtGammaOp (ι u)‖ ≤ (√(gammaCoeff t T 1))⁻¹ * ‖u‖`. -/
theorem norm_invSqrtGammaOp_inclusionReal_le {d : ℕ} (L : Fin d → ℝ) {s t T C : ℝ}
    (hs0 : 0 ≤ s) (htT : t < T) (u : realSubmodule L s) :
    ‖invSqrtGammaOp L t T C (inclusionReal L hs0 u)‖ ≤ (Real.sqrt (gammaCoeff t T 1))⁻¹ * ‖u‖ :=
  (norm_invSqrtGammaOp_le L htT C _).trans
    (mul_le_mul_of_nonneg_left (norm_inclusionReal_le hs0 u) (by positivity))

/-- Norm equivalence lower bound on `ran(spectralCutProjReal L s C)`:
`‖u‖ ≤ C ^ (s / 2) * √(gammaBar t T C) * ‖invSqrtGammaOp (ι u)‖`. -/
theorem norm_le_of_norm_invSqrtGammaOp_inclusionReal {d : ℕ} (L : Fin d → ℝ) {s t T C : ℝ}
    (hs0 : 0 ≤ s) (htT : t < T) (hC : 1 ≤ C) {u : realSubmodule L s}
    (hu : spectralCutProjReal L s C u = u) :
    ‖u‖ ≤ C ^ (s / 2) * Real.sqrt (gammaBar t T C) *
      ‖invSqrtGammaOp L t T C (inclusionReal L hs0 u)‖ := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h1 := norm_le_rpow_mul_inclusionReal_of_spectralCutProjReal (hrs := hs0) hC hu
  rw [sub_zero] at h1
  have hid : inclusionReal L hs0 u =
      sqrtGammaOp L t T C (invSqrtGammaOp L t T C (inclusionReal L hs0 u)) := by
    rw [sqrtGammaOp_invSqrtGammaOp L htT, ← spectralCutProjReal_comm_inclusionReal hs0 C u, hu]
  have h2 := norm_sqrtGammaOp_le L t T hC0 (invSqrtGammaOp L t T C (inclusionReal L hs0 u))
  rw [← hid] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hC0.le _)).trans_eq (by ring))

/-- **Baillon–Haddad co-coercivity** for monotone `L₁`-Lipschitz functions on `ℝ`:
`(g a - g b) ^ 2 ≤ L₁ * ((a - b) * (g a - g b))`. -/
theorem monotone_lipschitz_cocoercive {g : ℝ → ℝ} {L₁ : ℝ} (hg_mono : Monotone g)
    (hg_lip : ∀ a b, |g a - g b| ≤ L₁ * |a - b|) (a b : ℝ) :
    (g a - g b) ^ 2 ≤ L₁ * ((a - b) * (g a - g b)) := by
  have hlip := hg_lip a b
  rcases le_total a b with hab | hba
  · have hga := hg_mono hab; rw [abs_sub_comm (g a), abs_of_nonneg (sub_nonneg.2 hga),
      abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab)] at hlip; nlinarith [sub_nonneg.2 hga]
  · have hgb := hg_mono hba; rw [abs_of_nonneg (sub_nonneg.2 hgb),
      abs_of_nonneg (sub_nonneg.2 hba)] at hlip; nlinarith [sub_nonneg.2 hgb]

private lemma integrable_mul_of_ae {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (w₁ w₂ : realSubmodule (fun j ↦ b j - a j) 0) (f₁ f₂ : (Fin d → ℝ) → ℝ)
    (h1 : (toL2 a b hab w₁.1 : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦ (f₁ x : ℂ))
    (h2 : (toL2 a b hab w₂.1 : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦ (f₂ x : ℂ)) :
    Integrable (fun x ↦ f₁ x * f₂ x) (volume.restrict (boxDomain a b)) ∧
      ⟪w₁, w₂⟫_ℝ = ∫ x in boxDomain a b, f₁ x * f₂ x := by
  let μ := volume.restrict (boxDomain a b)
  have hprod : (fun x ↦ ⟪toL2 a b hab w₁.1 x, toL2 a b hab w₂.1 x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ((f₁ x * f₂ x : ℝ) : ℂ) := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  have hintC := (L2.integrable_inner (toL2 a b hab w₁.1) (toL2 a b hab w₂.1)).congr hprod
  refine ⟨by simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp hintC, ?_⟩
  rw [real_inner_eq_re, ← inner_toL2 a b hab, L2.inner_def, integral_congr_ae hprod,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintC]; rfl

private lemma real_inner_and_sq_realComposeReal_sub {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {F_cut : ℝ → ℝ} (hFc : Continuous F_cut) (hF_mono : Monotone F_cut)
    {L₁ : ℝ} (hF_lip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ L₁ * |ξ₁ - ξ₂|)
    (u v : realSubmodule (fun j ↦ b j - a j) s) :
    let L := fun j ↦ b j - a j; let ι := inclusionReal L (nonneg_of_div_two_lt hs)
    let ΔF := realComposeReal a b hab hs F_cut hFc u - realComposeReal a b hab hs F_cut hFc v
    0 ≤ ⟪ι (u - v), ΔF⟫_ℝ ∧ ‖ΔF‖ ^ 2 ≤ L₁ * ⟪ι (u - v), ΔF⟫_ℝ := by
  let L := fun j ↦ b j - a j; let μ := volume.restrict (boxDomain a b)
  let ι := inclusionReal L (nonneg_of_div_two_lt hs)
  let ΔF := realComposeReal a b hab hs F_cut hFc u - realComposeReal a b hab hs F_cut hFc v
  let f₁ : (Fin d → ℝ) → ℝ := fun x ↦ realEval a b u x - realEval a b v x
  let f₂ : (Fin d → ℝ) → ℝ := fun x ↦ F_cut (realEval a b u x) - F_cut (realEval a b v x)
  have hf₁ : (toL2 a b hab (ι (u - v)).1 : (Fin d → ℝ) → ℂ) =ᵐ[μ] fun x ↦ (f₁ x : ℂ) := by
    filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs (u.1 - v.1)] with x hx
    rw [coe_inclusionReal, Submodule.coe_sub, hx, eval_sub a b hs, eval_coe_realSubmodule,
      eval_coe_realSubmodule, Complex.ofReal_sub]
  have hf₂ : (toL2 a b hab ΔF.1 : (Fin d → ℝ) → ℂ) =ᵐ[μ] fun x ↦ (f₂ x : ℂ) := by
    have hsub : (toL2 a b hab ΔF.1 : (Fin d → ℝ) → ℂ) =ᵐ[μ]
        fun x ↦ toL2 a b hab (realComposeReal a b hab hs F_cut hFc u).1 x -
          toL2 a b hab (realComposeReal a b hab hs F_cut hFc v).1 x := by
      change (toL2 a b hab ((realComposeReal a b hab hs F_cut hFc u).1 -
        (realComposeReal a b hab hs F_cut hFc v).1) : (Fin d → ℝ) → ℂ) =ᵐ[μ] _
      rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hsub, toL2_realCompose_ae_eq a b hab hs F_cut hFc u.1,
      toL2_realCompose_ae_eq a b hab hs F_cut hFc v.1] with x hx1 hxu hxv
    rw [hx1, coe_realComposeReal, coe_realComposeReal, hxu, hxv,
      ← realEval_def a b u x, ← realEval_def a b v x, Complex.ofReal_sub]
  obtain ⟨hint_r, hinner⟩ := integrable_mul_of_ae a b hab (ι (u - v)) ΔF f₁ f₂ hf₁ hf₂
  obtain ⟨hint_l, hnorm_in⟩ := integrable_mul_of_ae a b hab ΔF ΔF f₂ f₂ hf₂ hf₂
  have hnorm : ‖ΔF‖ ^ 2 = ∫ x in boxDomain a b, f₂ x * f₂ x := by
    rw [← real_inner_self_eq_norm_sq, hnorm_in]
  refine ⟨hinner ▸ integral_nonneg fun x ↦ ?_, ?_⟩
  · rcases le_total (realEval a b u x) (realEval a b v x) with huv | hvu
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 huv) (sub_nonpos.2 (hF_mono huv))
    · exact mul_nonneg (sub_nonneg.2 hvu) (sub_nonneg.2 (hF_mono hvu))
  · rw [hnorm, hinner, ← integral_const_mul]
    exact integral_mono hint_l (hint_r.const_mul L₁) fun x ↦ (sq (f₂ x)) ▸
      monotone_lipschitz_cocoercive hF_mono hF_lip (realEval a b u x) (realEval a b v x)

/-- **Weighted Hilbert contraction**: on `ran(spectralCutProjReal L s C)`, for `t < T`, `1 ≤ C`,
`0 ≤ L₁`, `K ≥ gammaBar t T C * L₁`, and monotone `L₁`-Lipschitz `F_cut`, `iterStep` contracts in
the `‖invSqrtGammaOp (ι ·)‖` norm with factor `K / (K + 1)`. -/
theorem norm_invSqrtGammaOp_iterStep_sub_le {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {F_cut : ℝ → ℝ} (hFc : Continuous F_cut) (hF_mono : Monotone F_cut)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (hF_lip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ L₁ * |ξ₁ - ξ₂|)
    {t T C K : ℝ} (htT : t < T) (hC : 1 ≤ C) (hK : gammaBar t T C * L₁ ≤ K)
    (gTε : realSubmodule (fun j ↦ b j - a j) 0)
    {u v : realSubmodule (fun j ↦ b j - a j) s}
    (hu : spectralCutProjReal (fun j ↦ b j - a j) s C u = u)
    (hv : spectralCutProjReal (fun j ↦ b j - a j) s C v = v) :
    ‖invSqrtGammaOp (fun j ↦ b j - a j) t T C
        (inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs)
          (iterStep a b hab hs F_cut hFc t T C K gTε u -
           iterStep a b hab hs F_cut hFc t T C K gTε v))‖ ≤
      (K / (K + 1)) *
        ‖invSqrtGammaOp (fun j ↦ b j - a j) t T C
          (inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u - v))‖ := by
  let L := fun j ↦ b j - a j; have hs0 := nonneg_of_div_two_lt hs
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hK0 : 0 ≤ K := (mul_nonneg (gammaBar_nonneg hC0 htT.le) hL₁).trans hK
  have hK1 : 0 < K + 1 := by linarith
  let ι := inclusionReal L hs0
  let ΔF := realComposeReal a b hab hs F_cut hFc u - realComposeReal a b hab hs F_cut hFc v
  let p := invSqrtGammaOp L t T C (ι (u - v)); let q := sqrtGammaOp L t T C ΔF
  have hstep_sub :
      invSqrtGammaOp L t T C (ι (iterStep a b hab hs F_cut hFc t T C K gTε u -
        iterStep a b hab hs F_cut hFc t T C K gTε v)) = (K + 1)⁻¹ • (K • p - q) := by
    have hdiff : iterStep a b hab hs F_cut hFc t T C K gTε u -
        iterStep a b hab hs F_cut hFc t T C K gTε v =
        (K + 1)⁻¹ • (K • (u - v) - backwardDuhamelOp L s t T C ΔF) := by
      rw [iterStep_def, iterStep_def, ← smul_sub]
      congr 1; rw [sub_sub_sub_comm, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    rw [hdiff, map_smul, map_smul, map_sub, map_smul, map_sub, map_smul,
      invSqrtGammaOp_backwardDuhamelOp L htT hs0 ΔF]
  have hinner_eq : ⟪p, q⟫_ℝ = ⟪ι (u - v), ΔF⟫_ℝ := by
    dsimp only [p, q]
    rw [← inner_sqrtGammaOp_left, sqrtGammaOp_invSqrtGammaOp L htT,
      ← spectralCutProjReal_comm_inclusionReal hs0 C (u - v), map_sub, hu, hv]
  obtain ⟨hinn_nn, hlip_sq⟩ :=
    real_inner_and_sq_realComposeReal_sub a b hab hs hFc hF_mono hF_lip u v
  rw [← hinner_eq] at hinn_nn hlip_sq
  have hq_sq : ‖q‖ ^ 2 ≤ K * ⟪p, q⟫_ℝ :=
    ((norm_sq_sqrtGammaOp_le L hC0 htT.le ΔF).trans
      (mul_le_mul_of_nonneg_left hlip_sq (gammaBar_nonneg hC0 htT.le))).trans
      ((by ring : gammaBar t T C * (L₁ * ⟪p, q⟫_ℝ) = (gammaBar t T C * L₁) * ⟪p, q⟫_ℝ) ▸
        mul_le_mul_of_nonneg_right hK hinn_nn)
  have hsq : ‖K • p - q‖ ^ 2 ≤ (K * ‖p‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hK0, inner_smul_left,
      starRingEnd_apply, star_trivial, mul_pow]; nlinarith [mul_nonneg hK0 hinn_nn]
  have hkp : ‖K • p - q‖ ≤ K * ‖p‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg p)) two_ne_zero).1 hsq
  rw [hstep_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK1.le), div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hkp (inv_nonneg.2 hK1.le)

end WeightedContraction

/-! ### 4. Repaired Theorems 9 and 10 -/

section RepairedTheorems

/-- Ratio `K / (K + 1)` lies in `(0, 1)` whenever `0 < K`. -/
theorem ratio_mem_Ioo_of_pos {K : ℝ} (hK : 0 < K) : K / (K + 1) ∈ Set.Ioo 0 1 :=
  ⟨div_pos hK (by linarith), (div_lt_one (by linarith)).2 (lt_add_one K)⟩

private theorem thm10_of_ge {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F_cut : ℝ → ℝ) (hFc : Continuous F_cut)
    (hF_mono : Monotone F_cut) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hF_lip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ L₁ * |ξ₁ - ξ₂|)
    {t T C K : ℝ} (htT : t < T) (hC : 1 ≤ C) (hK0 : 0 ≤ K) (hK : gammaBar t T C * L₁ ≤ K)
    (gTε : realSubmodule (fun j ↦ b j - a j) 0) :
    let L := fun j ↦ b j - a j
    ∃ u_bar : realSubmodule L s,
      (u_bar = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
        backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc u_bar)) ∧
      (∀ w : realSubmodule L s,
        w = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
          backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc w) → w = u_bar) ∧
      (∃ C_geom ≥ 0, ∀ r : ℕ,
        ‖iterSol a b hab hs F_cut hFc t T C K gTε r - u_bar‖ ≤ C_geom * (K / (K + 1)) ^ r) ∧
      (∃ C_ces ≥ 0, ∀ R : ℕ, 1 ≤ R →
        ‖cesaroMean (iterSol a b hab hs F_cut hFc t T C K gTε) R - u_bar‖ ≤ C_ces / (R : ℝ)) := by
  let L := fun j ↦ b j - a j; have hs0 := nonneg_of_div_two_lt hs
  let ι := inclusionReal L hs0; let u := iterSol a b hab hs F_cut hFc t T C K gTε
  let Tstep := iterStep a b hab hs F_cut hFc t T C K gTε; let μ : ℝ := K / (K + 1)
  have hK1 : 0 < K + 1 := by linarith
  have hμ0 : 0 ≤ μ := div_nonneg hK0 hK1.le
  have hμ1 : μ < 1 := (div_lt_one hK1).2 (lt_add_one K)
  let D : ℝ := C ^ (s / 2) * Real.sqrt (gammaBar t T C)
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hC) _) (Real.sqrt_nonneg _)
  let d₀ : ℝ := ‖invSqrtGammaOp L t T C (ι (u 1 - u 0))‖
  have hw_step : ∀ r : ℕ, ‖invSqrtGammaOp L t T C (ι (u (r + 1) - u r))‖ ≤ d₀ * μ ^ r := by
    intro r
    induction r with
    | zero => simp [d₀]
    | succ r ih =>
      exact (norm_invSqrtGammaOp_iterStep_sub_le a b hab hs hFc hF_mono hL₁ hF_lip
        htT hC hK gTε (spectralCutProjReal_iterSol a b hab hs F_cut hFc t T C K gTε (r + 1))
        (spectralCutProjReal_iterSol a b hab hs F_cut hFc t T C K gTε r)).trans
        ((mul_le_mul_of_nonneg_left ih hμ0).trans_eq (by ring))
  have hstep_bd : ∀ r : ℕ, ‖u r - u (r + 1)‖ ≤ (D * d₀) * μ ^ r := fun r ↦ by
    rw [norm_sub_rev]
    exact (norm_le_of_norm_invSqrtGammaOp_inclusionReal L hs0 htT hC (by
        rw [map_sub, spectralCutProjReal_iterSol, spectralCutProjReal_iterSol])).trans
      ((mul_le_mul_of_nonneg_left (hw_step r) hD).trans_eq (by ring))
  obtain ⟨u_bar, hu_lim⟩ :=
    cauchySeq_tendsto_of_complete (SeminormedAddCommGroup.cauchySeq_of_le_geometric hμ1 hstep_bd)
  have hgeom : ∀ r : ℕ, ‖u r - u_bar‖ ≤ (D * d₀ / (1 - μ)) * μ ^ r := fun r ↦ by
    have hdist := dist_le_of_le_geometric_of_tendsto μ (D * d₀) hμ1
      (fun n ↦ by simpa only [dist_eq_norm] using hstep_bd n) hu_lim r
    rw [dist_eq_norm] at hdist; exact hdist.trans_eq (by ring)
  have hTstep_cont : Continuous Tstep := by
    have hcomp : Continuous fun w : realSubmodule L s ↦ realComposeReal a b hab hs F_cut hFc w := by
      refine Metric.continuous_iff.2 fun w₀ ε hε ↦ ⟨ε / (L₁ + 1), by positivity, fun w hw ↦ ?_⟩
      rw [dist_eq_norm] at hw ⊢
      have hlip := (norm_realComposeReal_sub_le a b hab hs F_cut hFc w w₀ hL₁ hF_lip).trans
        (mul_le_mul_of_nonneg_left (norm_inclusionReal_le hs0 _) hL₁)
      exact (hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_lt
        ((mul_lt_mul_of_pos_left hw (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
    exact ((continuous_const_smul K).add continuous_const).sub
      ((backwardDuhamelOp L s t T C).continuous.comp hcomp) |>.const_smul (K + 1)⁻¹
  have hTstep_fix : Tstep u_bar = u_bar := tendsto_nhds_unique
    (hTstep_cont.continuousAt.tendsto.comp hu_lim) ((tendsto_add_atTop_iff_nat 1).2 hu_lim)
  have hfix : u_bar = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
      backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc u_bar) :=
    (iterStep_eq_self_iff a b hab hs F_cut hFc t T C hK1.ne' gTε u_bar).1 hTstep_fix
  have huniq : ∀ w : realSubmodule L s,
      w = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
        backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc w) →
      w = u_bar := fun w hw ↦ by
    have hproj : ∀ z : realSubmodule L s, z = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
        backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc z) →
        spectralCutProjReal L s C z = z := fun z hz ↦ by
      conv_lhs => rw [hz]
      rw [map_sub, spectralCutProjReal_backwardHeatCutLiftReal,
        spectralCutProjReal_backwardDuhamelOp, ← hz]
    have hTw : Tstep w = w := (iterStep_eq_self_iff a b hab hs F_cut hFc t T C hK1.ne' gTε w).2 hw
    have hcon := norm_invSqrtGammaOp_iterStep_sub_le a b hab hs hFc hF_mono hL₁ hF_lip
      htT hC hK gTε (hproj w hw) (hproj u_bar hfix)
    change ‖invSqrtGammaOp L t T C (ι (Tstep w - Tstep u_bar))‖ ≤ _ at hcon
    rw [hTw, hTstep_fix] at hcon
    have hzero_w : ‖invSqrtGammaOp L t T C (ι (w - u_bar))‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.2 hμ1)) (norm_nonneg _)
    have hnorm0 := norm_le_of_norm_invSqrtGammaOp_inclusionReal L hs0 htT hC
      (by rw [map_sub, hproj w hw, hproj u_bar hfix] :
        spectralCutProjReal L s C (w - u_bar) = w - u_bar)
    change ‖w - u_bar‖ ≤ D * ‖invSqrtGammaOp L t T C (ι (w - u_bar))‖ at hnorm0
    rw [hzero_w, mul_zero] at hnorm0; exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)
  have hC_geom : 0 ≤ D * d₀ / (1 - μ) :=
    div_nonneg (mul_nonneg hD (norm_nonneg _)) (sub_pos.2 hμ1).le
  exact ⟨u_bar, hfix, huniq, ⟨D * d₀ / (1 - μ), hC_geom, hgeom⟩,
    ⟨_, add_nonneg (div_nonneg hC_geom (sub_pos.2 hμ1).le) (norm_nonneg u_bar),
      fun R hR ↦ norm_cesaroMean_sub_le_of_geometric hC_geom hμ0 hμ1 hgeom (R := R) hR⟩⟩

/-- **Repaired Theorem 10**: under global monotonicity and `L₁`-Lipschitz continuity of `F_cut`,
`0 ≤ t < T`, `1 ≤ C`, and `K = stabConst L₁ t T C`, there exists a unique fixed point `u_bar` of
the backward Duhamel cutoff equation, `iterSol` converges geometrically to `u_bar` in `Hˢ` with
factor `K / (K + 1) ∈ (0, 1)`, and its Cesàro mean converges to `u_bar` at rate `O(1 / R)`. -/
theorem thm10_repaired {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F_cut : ℝ → ℝ) (hFc : Continuous F_cut)
    (hF_mono : Monotone F_cut) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hF_lip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ L₁ * |ξ₁ - ξ₂|)
    {t T C : ℝ} (ht0 : 0 ≤ t) (htT : t < T) (hC : 1 ≤ C)
    (gTε : realSubmodule (fun j ↦ b j - a j) 0) :
    let L := fun j ↦ b j - a j; let K := stabConst L₁ t T C
    ∃ u_bar : realSubmodule L s,
      (u_bar = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
        backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc u_bar)) ∧
      (∀ w : realSubmodule L s,
        w = backwardHeatCutLiftReal L 0 s (T - t) C gTε -
          backwardDuhamelOp L s t T C (realComposeReal a b hab hs F_cut hFc w) → w = u_bar) ∧
      (∃ C_geom ≥ 0, ∀ r : ℕ,
        ‖iterSol a b hab hs F_cut hFc t T C K gTε r - u_bar‖ ≤ C_geom * (K / (K + 1)) ^ r) ∧
      (∃ C_ces ≥ 0, ∀ R : ℕ, 1 ≤ R →
        ‖cesaroMean (iterSol a b hab hs F_cut hFc t T C K gTε) R - u_bar‖ ≤ C_ces / (R : ℝ)) :=
  thm10_of_ge a b hab hs F_cut hFc hF_mono hL₁ hF_lip htT hC
    (stabConst_pos L₁ t (ht0.trans_lt htT) (zero_lt_one.trans_le hC)).le
    (le_stabConst_left L₁ t T C) gTε

/-- **Repaired Theorem 9**: under global monotonicity and `L₁`-Lipschitz continuity of `F_cut`,
`0 ≤ t < T`, `1 ≤ C`, and `K = stabConst L₁ t T C`, `{iterSol ... r}` is uniformly bounded in
`Hˢ`. -/
theorem thm9_repaired {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F_cut : ℝ → ℝ) (hFc : Continuous F_cut)
    (hF_mono : Monotone F_cut) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hF_lip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ L₁ * |ξ₁ - ξ₂|)
    {t T C : ℝ} (ht0 : 0 ≤ t) (htT : t < T) (hC : 1 ≤ C)
    (gTε : realSubmodule (fun j ↦ b j - a j) 0) :
    let K := stabConst L₁ t T C
    ∃ M_bd, ∀ r : ℕ, ‖iterSol a b hab hs F_cut hFc t T C K gTε r‖ ≤ M_bd := by
  let K := stabConst L₁ t T C
  have hratio :=
    ratio_mem_Ioo_of_pos (stabConst_pos L₁ t (ht0.trans_lt htT) (zero_lt_one.trans_le hC))
  obtain ⟨u_bar, _, _, ⟨C_geom, hCg, hgeom⟩, _⟩ :=
    thm10_repaired a b hab hs F_cut hFc hF_mono hL₁ hF_lip ht0 htT hC gTε
  refine ⟨C_geom + ‖u_bar‖, fun r ↦ ?_⟩
  have hpow : (K / (K + 1)) ^ r ≤ 1 := pow_le_one₀ hratio.1.le hratio.2.le
  calc ‖iterSol a b hab hs F_cut hFc t T C K gTε r‖
      = ‖(iterSol a b hab hs F_cut hFc t T C K gTε r - u_bar) + u_bar‖ := by abel_nf
    _ ≤ ‖iterSol a b hab hs F_cut hFc t T C K gTε r - u_bar‖ + ‖u_bar‖ := norm_add_le _ _
    _ ≤ C_geom * 1 + ‖u_bar‖ := add_le_add
        ((hgeom r).trans (mul_le_mul_of_nonneg_left hpow hCg)) le_rfl
    _ = C_geom + ‖u_bar‖ := by rw [mul_one]

end RepairedTheorems

/-! ### 5. Michaelis–Menten Nonlinearity and Intended-Domain Non-Vacuity Witness -/

section MichaelisMenten

/-- Michaelis–Menten reaction nonlinearity `u ↦ a * u / (b + u)`. -/
def michaelisMenten (a b u : ℝ) : ℝ := a * u / (b + u)

theorem michaelisMenten_def (a b u : ℝ) : michaelisMenten a b u = a * u / (b + u) := by rfl

/-- Continuity of `x ↦ michaelisMenten a b (max x 0)` for `0 < b`. -/
theorem continuous_michaelisMenten_max {a b : ℝ} (hb : 0 < b) :
    Continuous fun x : ℝ ↦ michaelisMenten a b (max x 0) :=
  (continuous_const.mul (continuous_id.max continuous_const)).div
    (continuous_const.add (continuous_id.max continuous_const))
    fun x ↦ by linarith [le_max_right x 0]

/-- **Remark (Michaelis–Menten bounds)**: for `a > 0`, `b > 0`, on `[0, M]`,
`michaelisMenten a b` has derivative `a * b / (b + w) ^ 2` lying in `[a * b / (b + M) ^ 2, a / b]`,
is monotone on `[0, ∞)`, and is `(a / b)`-Lipschitz on `[0, M]`. -/
theorem rem_michaelis_menten {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M : ℝ} :
    (∀ w ∈ Set.Icc 0 M, HasDerivAt (michaelisMenten a b) (a * b / (b + w) ^ 2) w ∧
      a * b / (b + M) ^ 2 ≤ a * b / (b + w) ^ 2 ∧ a * b / (b + w) ^ 2 ≤ a / b) ∧
    MonotoneOn (michaelisMenten a b) (Set.Ici 0) ∧
    (∀ u ∈ Set.Icc 0 M, ∀ v ∈ Set.Icc 0 M,
      |michaelisMenten a b u - michaelisMenten a b v| ≤ (a / b) * |u - v|) := by
  have hdiff_id : ∀ u v : ℝ, b + u ≠ 0 → b + v ≠ 0 → michaelisMenten a b u - michaelisMenten a b v =
      a * b * (u - v) / ((b + u) * (b + v)) := fun u v hu hv ↦ by
    rw [michaelisMenten_def, michaelisMenten_def]; field_simp [hu, hv]; ring
  refine ⟨fun w hw ↦ ⟨?_, ?_, ?_⟩, fun u hu v hv huv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hnum : HasDerivAt (fun x : ℝ ↦ a * x) a w := by simpa using (hasDerivAt_id w).const_mul a
    have hden : HasDerivAt (fun x : ℝ ↦ b + x) 1 w := by simpa using (hasDerivAt_id w).const_add b
    change HasDerivAt (fun x ↦ a * x / (b + x)) (a * b / (b + w) ^ 2) w
    convert hnum.div hden (add_pos_of_pos_of_nonneg hb hw.1).ne' using 1; ring
  · exact div_le_div_of_nonneg_left (mul_pos ha hb).le
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg hb hw.1))
      (pow_le_pow_left₀ (add_pos_of_pos_of_nonneg hb hw.1).le (by linarith [hw.2]) 2)
  · exact (div_le_div_of_nonneg_left (mul_pos ha hb).le (sq_pos_of_pos hb)
      (pow_le_pow_left₀ hb.le (le_add_of_nonneg_right hw.1) 2)).trans_eq (by field_simp [hb.ne'])
  · have hbu := add_pos_of_pos_of_nonneg hb hu; have hbv := add_pos_of_pos_of_nonneg hb hv
    rw [← sub_nonneg, hdiff_id v u hbv.ne' hbu.ne']
    exact div_nonneg (mul_nonneg (mul_pos ha hb).le (sub_nonneg.2 huv)) (mul_pos hbv hbu).le
  · have hbu := add_pos_of_pos_of_nonneg hb hu.1; have hbv := add_pos_of_pos_of_nonneg hb hv.1
    rw [hdiff_id u v hbu.ne' hbv.ne', abs_div, abs_mul, abs_of_pos (mul_pos ha hb),
      abs_of_pos (mul_pos hbu hbv), ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left (mul_pos ha hb).le
      (sq_pos_of_pos hb) (by nlinarith [hu.1, hv.1, hb.le])).trans_eq (by field_simp [hb.ne']))
      (abs_nonneg _)

/-- Non-vacuity witness on `(0, 2π)` (`d = 1`, `s = 1 > 1 / 2`) using `michaelisMenten 1 1
(max x 0)` and nonzero constant mode `unitReal`: `thm10_repaired` yields `u_bar ≠ 0`. -/
theorem thm10_repaired_witness :
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![2 * Real.pi]
    let F_cut : ℝ → ℝ := fun x ↦ michaelisMenten 1 1 (max x 0)
    ∃ gTε : realSubmodule (fun j ↦ b j - a j) 0, gTε ≠ 0 ∧
      ∃ u_bar : realSubmodule (fun j ↦ b j - a j) 1, u_bar ≠ 0 ∧
        u_bar = backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 1 (1 - 1 / 2) 2 gTε -
          backwardDuhamelOp (fun j ↦ b j - a j) 1 (1 / 2) 1 2
            (realComposeReal a b (fun j ↦ by fin_cases j; dsimp [a, b]; linarith [Real.pi_pos])
              (by norm_num) F_cut (continuous_michaelisMenten_max zero_lt_one) u_bar) := by
  intro a b F_cut
  have hab : ∀ j, a j < b j := fun j ↦ by fin_cases j; dsimp [a, b]; linarith [Real.pi_pos]
  have hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
  have hFc : Continuous F_cut := continuous_michaelisMenten_max zero_lt_one
  have hmono : Monotone F_cut := fun x y hxy ↦ (rem_michaelis_menten zero_lt_one
    zero_lt_one (M := max x 0 ⊔ max y 0)).2.1 (le_max_right x 0) (le_max_right y 0)
    (max_le_max hxy le_rfl)
  have hlip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ 1 * |ξ₁ - ξ₂| := fun ξ₁ ξ₂ ↦ by
    have hbound := ((rem_michaelis_menten (a := 1) (b := 1) zero_lt_one zero_lt_one
      (M := max (max ξ₁ 0) (max ξ₂ 0))).2.2) (max ξ₁ 0)
      ⟨le_max_right _ _, le_max_left _ _⟩ (max ξ₂ 0) ⟨le_max_right _ _, le_max_right _ _⟩
    rw [div_one] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs ξ₁ ξ₂ 0) zero_le_one)
  let L := fun j ↦ b j - a j; let gTε : realSubmodule L 0 := unitReal L 0
  have hgTε_ne : gTε ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun z : realSubmodule L 0 ↦ z.1.coeff 0) h0; simp [gTε] at hc
  obtain ⟨u_bar, hfix, _, _, _⟩ := thm10_repaired a b hab hs F_cut hFc hmono zero_le_one hlip
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) gTε
  have hu_ne : u_bar ≠ 0 := fun hu0 ↦ by
    have hzero_F : realComposeReal a b hab hs F_cut hFc 0 = 0 := by
      have hle := norm_realComposeReal_le a b hab hs F_cut hFc 0 (M := 1) (B := 0) fun t ↦ by
        simp only [F_cut, michaelisMenten_def, one_mul, add_zero]
        have hm : 0 ≤ max t 0 := le_max_right t 0
        rw [abs_of_nonneg (div_nonneg hm (by linarith))]
        exact (div_le_self hm (by linarith)).trans (max_le (le_abs_self t) (abs_nonneg t))
      simp only [map_zero, norm_zero, mul_zero, add_zero] at hle; exact norm_le_zero_iff.1 hle
    have h0' := hfix; rw [hu0, hzero_F, map_zero, sub_zero] at h0'
    have hc := congrArg (fun z : realSubmodule L 1 ↦ z.1.coeff 0) h0'
    simp only [Submodule.coe_zero, zero_coeff, coe_backwardHeatCutLiftReal,
      backwardHeatCutLift_coeff, freqSq_zero, add_zero, gTε, unitReal_coeff, ↓reduceIte,
      mul_one] at hc
    split_ifs at hc with hk
    · exact (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hc.symm
    · exact hk (by norm_num)
  exact ⟨gTε, hgTε_ne, u_bar, hu_ne, hfix⟩

end MichaelisMenten

end Papers.arxiv_2109_02870
