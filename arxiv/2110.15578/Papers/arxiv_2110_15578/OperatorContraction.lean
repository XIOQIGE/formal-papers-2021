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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2110_15578.CoupledEstimates
public import Papers.arxiv_2110_15578.ModalSystem

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2110_15578.Equivalence

/-!
# Nonlinear Modal Operator and Shared Estimate Helpers for `arXiv:2110.15578`

This module constructs the nonlinear modal operator $\Phi = (\Phi_1, \Phi_2) : E_T^3 \to E_T^3$
from `(20)` and `(22)`, proves fixed-point equivalence with `IsModalOperatorSolution`, and
provides shared continuity, $L^2/\ell^2$ norm, and pointwise/difference modal estimates used in
the contraction mapping arguments for Mehdiyeva, Mehraliyev, and Azizbayov (`arXiv:2110.15578v1`),
verified under standard Lean axioms.

## Source correspondence

- Nonlinear modal operator $\Phi = (\Phi_1, \Phi_2)$ `(20), (22)`: `phiZeroMode`, `phiOddModes`,
  `phiEvenModes`, `phiOne`, `phiTwo`, `phiOp`, and `phiOp_fixedPoint_iff_isModalOperatorSolution`.
- Shared continuity, norm, and difference modal estimates: `continuousOn_modalForcing_eval`,
  `modeSeq2_norm_le_of_add4`, `modeSeq2_norm_le_comb2`, `norm_modeSeq2_div_freq_le`,
  `abs_integral_greenMode_mul_le`, `integral_abs_le_sqrt_mul_sqrt_sq`, `hom_freq_cubed_abs_le`,
  `integral_abs_modalForcing_le`, `abs_coeff_eval_zero_le`, `abs_coeff_eval_odd_le`,
  `abs_coeff_eval_even_le`, `oddModalRHS_pt_bound`, `evenModalRHS_pt_bound`,
  `sub_modalForcing_eval_eq`, and `integral_abs_sub_modalForcing_eval_le`.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Continuity, Norms, and Shared Modal Estimates -/

private noncomputable def greenModeCts (δ₁ δ₂ T : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (rhoMode δ₁ δ₂ T k * Fourier.samarskiiIonkinFreq (k + 1))) *
    (δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - p.2)) *
        Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * p.1) +
      δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - p.2)) *
        Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * p.1) +
      δ₁ * δ₂ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (p.1 - p.2))) +
    (1 / Fourier.samarskiiIonkinFreq (k + 1)) *
      Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * max 0 (p.1 - p.2))

private lemma greenModeCts_eq (δ₁ δ₂ T : ℝ) (k : ℕ) (t τ : ℝ) :
    greenMode δ₁ δ₂ T k t τ = greenModeCts δ₁ δ₂ T k (t, τ) := by
  dsimp only [greenModeCts]
  by_cases hle : t ≤ τ
  · rw [greenMode_of_le δ₁ δ₂ T k hle, max_eq_left (sub_nonpos.mpr hle)]
    simp only [mul_zero, Real.sin_zero, add_zero]
  · rw [greenMode_of_lt δ₁ δ₂ T k (not_le.mp hle), max_eq_right (sub_nonneg.mpr (not_le.mp hle).le)]

private lemma continuous_greenModeCts (δ₁ δ₂ T : ℝ) (k : ℕ) :
    Continuous (greenModeCts δ₁ δ₂ T k) := by
  unfold greenModeCts
  fun_prop

/-- Continuity of the modal Green's integral $\int_0^T G_{k+1}(t, \tau) g(\tau)\,d\tau$ on
$[0, T]$. -/
theorem continuousOn_integral_greenMode_mul {δ₁ δ₂ T : ℝ} (hT : 0 < T) (k : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ) (Set.Icc 0 T) := by
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ greenMode δ₁ δ₂ T k p.2 p.1)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    ((continuous_greenModeCts δ₁ δ₂ T k).comp continuous_swap).continuousOn.congr fun p _ ↦
      greenModeCts_eq δ₁ δ₂ T k p.2 p.1
  exact intervalIntegral.continuousOn_integral_upper_of_continuousOn
    (hG.mul (hg.comp continuousOn_fst fun _ hp ↦ hp.1))
    ⟨le_rfl, hT.le⟩ continuousOn_const fun _ _ ↦ ⟨hT.le, le_rfl⟩

/-- Continuity of the $n$-th Samarskii–Ionkin spatial coefficient $t \mapsto U_n(t)$ on $[0, T]$.
-/
theorem continuousOn_coeff_rect {T : ℝ} (β : ℝ) {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (rectDomain T)) (n : ℕ) :
    ContinuousOn (fun t ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ U x t) n) (Set.Icc 0 T) := by
  have heq : (fun t ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ U x t) n) =
      fun t ↦ ∫ x in (0 : ℝ)..1, U x t * Fourier.samarskiiIonkinDual β n x :=
    funext fun t ↦ Fourier.samarskiiIonkinCoeff_def β (fun x ↦ U x t) n
  rw [heq]
  exact continuousOn_integral_mul_right hU
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn

/-- Continuity of the modal forcing term $F_n(t; z)$ on $[0, T]$ for `z : ET3Space T`. -/
theorem continuousOn_modalForcing_eval {T β : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : CondC4 T β f) (z : ET3Space T) (n : ℕ) :
    ContinuousOn (modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) n)
      (Set.Icc 0 T) :=
  ((ET3Space.continuousOn_evalA z).mul (continuousOn_coeff_rect β
    (B2Space3.continuousOn_eval (ET3Space.u z) β) n) |>.add
    (continuousOn_coeff_rect β (condC4_iff.mp hf).1 n)).congr fun _ _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, modalForcing_def]

/-- Continuity of the zero-mode integral operator component on $[0, T]$. -/
theorem continuousOn_zeroModalRHS {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hf : CondC4 T β f) (z : ET3Space T) :
    ContinuousOn
      (zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z))
      (Set.Icc 0 T) := by
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hlin : Continuous (fun t : ℝ ↦ Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0) := by
    fun_prop
  have hcont : ContinuousOn (Function.uncurry fun τ t ↦ greenZero δ₁ δ₂ T t τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    ((continuous_greenZero hδ₁ hδ₂ T).comp continuous_swap).continuousOn.mul
      ((continuousOn_modalForcing_eval hf z 0).comp continuousOn_fst fun _ hp ↦ hp.1)
  have hint := intervalIntegral.continuousOn_integral_upper_of_continuousOn hcont
    ⟨le_rfl, hT.le⟩ continuousOn_const fun _ _ ↦ ⟨hT.le, le_rfl⟩
  exact (hlin.continuousOn.add hint).congr fun _ _ ↦ by simp only [Pi.add_apply, zeroModalRHS_def]

/-- Continuity of the odd-mode integral operator component $k$ on $[0, T]$. -/
theorem continuousOn_oddModalRHS {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hf : CondC4 T β f) (z : ET3Space T) (k : ℕ) :
    ContinuousOn
      (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k)
      (Set.Icc 0 T) := by
  have hhom : Continuous (fun t : ℝ ↦
      (1 / rhoMode δ₁ δ₂ T k) * (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) *
          (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
            δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) +
        (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / Fourier.samarskiiIonkinFreq (k + 1)) *
          (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) -
            δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))))) := by fun_prop
  have hint := continuousOn_integral_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) hT k
    (continuousOn_modalForcing_eval hf z (2 * k + 1))
  exact (hhom.continuousOn.add hint).congr fun _ _ ↦ by simp only [Pi.add_apply, oddModalRHS_def]

/-- Continuity of the coupled even-mode integral operator component $k$ on $[0, T]$. -/
theorem continuousOn_evenModalRHS {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hf : CondC4 T β f) (z : ET3Space T) (k : ℕ) :
    ContinuousOn
      (evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k)
      (Set.Icc 0 T) := by
  have hhom : Continuous (fun t : ℝ ↦
      (1 / rhoMode δ₁ δ₂ T k) * (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2) *
          (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
            δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) +
        (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2) / Fourier.samarskiiIonkinFreq (k + 1)) *
          (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) -
            δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))))) := by fun_prop
  have hint1 := continuousOn_integral_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) hT k
    (continuousOn_modalForcing_eval hf z (2 * k + 2))
  have hint2 := continuousOn_integral_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) hT k
    (continuousOn_oddModalRHS (δ₁ := δ₁) (δ₂ := δ₂) (β := β) (φ := φ) (ψ := ψ) hT hf z k)
  exact ((hhom.continuousOn.add hint1).sub ((continuousOn_const (c :=
    2 * Fourier.samarskiiIonkinP β * Fourier.samarskiiIonkinFreq (k + 1))).mul hint2)).congr
      fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, evenModalRHS_def]

private lemma memLp_modeSeq2_of_add4 {T : ℝ} (w : ℕ → TimeCont T)
    {a₁ a₂ a₃ a₄ : ℕ → ℝ} (hs₁ : Summable (fun k ↦ a₁ k ^ 2))
    (hs₂ : Summable (fun k ↦ a₂ k ^ 2)) (hs₃ : Summable (fun k ↦ a₃ k ^ 2))
    (hs₄ : Summable (fun k ↦ a₄ k ^ 2))
    (hpt : ∀ k : ℕ, ‖w k‖ ≤ a₁ k + a₂ k + a₃ k + a₄ k) :
    Memℓp w (2 : ℝ≥0∞) := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (((hs₁.add hs₂).add hs₃ |>.add hs₄).mul_left 4)
  exact (pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2).trans (by
    nlinarith [sq_nonneg (a₁ k - a₂ k), sq_nonneg (a₁ k - a₃ k), sq_nonneg (a₁ k - a₄ k),
      sq_nonneg (a₂ k - a₃ k), sq_nonneg (a₂ k - a₄ k), sq_nonneg (a₃ k - a₄ k)])

private lemma summable_add_sq {u v : ℕ → ℝ} (hu : Summable (fun k ↦ u k ^ 2))
    (hv : Summable (fun k ↦ v k ^ 2)) : Summable (fun k ↦ (u k + v k) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by nlinarith [sq_nonneg (u k - v k)]) ((hu.add hv).mul_left 2)

private lemma lp_norm_real_eq_sqrt (v : lp (fun _ : ℕ ↦ ℝ) 2) (hv : ∀ k, 0 ≤ v k) :
    ‖v‖ = Real.sqrt (∑' k : ℕ, v k ^ 2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow]
  congr 1; exact tsum_congr fun k ↦ by rw [Real.norm_of_nonneg (hv k), Real.rpow_two]

/-- $\ell^2$ norm bound on a `ModeSeq2 T` sequence dominated modewise by a four-term sum of
nonnegative square-summable sequences. -/
theorem modeSeq2_norm_le_of_add4 {T : ℝ} (w : ModeSeq2 T)
    {a₁ a₂ a₃ a₄ : ℕ → ℝ} {C₁ C₂ C₃ C₄ : ℝ}
    (hs₁ : Summable (fun k ↦ a₁ k ^ 2)) (hs₂ : Summable (fun k ↦ a₂ k ^ 2))
    (hs₃ : Summable (fun k ↦ a₃ k ^ 2)) (hs₄ : Summable (fun k ↦ a₄ k ^ 2))
    (ht₁ : Real.sqrt (∑' k : ℕ, a₁ k ^ 2) ≤ C₁) (ht₂ : Real.sqrt (∑' k : ℕ, a₂ k ^ 2) ≤ C₂)
    (ht₃ : Real.sqrt (∑' k : ℕ, a₃ k ^ 2) ≤ C₃) (ht₄ : Real.sqrt (∑' k : ℕ, a₄ k ^ 2) ≤ C₄)
    (hpt : ∀ k : ℕ, ‖w k‖ ≤ a₁ k + a₂ k + a₃ k + a₄ k)
    (ha₁ : ∀ k, 0 ≤ a₁ k) (ha₂ : ∀ k, 0 ≤ a₂ k)
    (ha₃ : ∀ k, 0 ≤ a₃ k) (ha₄ : ∀ k, 0 ≤ a₄ k) : ‖w‖ ≤ C₁ + C₂ + C₃ + C₄ := by
  let v₁ : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨a₁, memℓp_gen (by simpa [Real.norm_of_nonneg (ha₁ _)] using hs₁)⟩
  let v₂ : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨a₂, memℓp_gen (by simpa [Real.norm_of_nonneg (ha₂ _)] using hs₂)⟩
  let v₃ : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨a₃, memℓp_gen (by simpa [Real.norm_of_nonneg (ha₃ _)] using hs₃)⟩
  let v₄ : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨a₄, memℓp_gen (by simpa [Real.norm_of_nonneg (ha₄ _)] using hs₄)⟩
  have hw_le : ‖w‖ ≤ ‖v₁ + v₂ + v₃ + v₄‖ := lp.norm_mono (by norm_num) fun k ↦ by
    have hv_eq : (v₁ + v₂ + v₃ + v₄) k = a₁ k + a₂ k + a₃ k + a₄ k := rfl
    rw [Real.norm_of_nonneg (by linarith [ha₁ k, ha₂ k, ha₃ k, ha₄ k]), hv_eq]; exact hpt k
  have h1 : ‖v₁‖ ≤ C₁ := (lp_norm_real_eq_sqrt v₁ ha₁).symm ▸ ht₁
  have h2 : ‖v₂‖ ≤ C₂ := (lp_norm_real_eq_sqrt v₂ ha₂).symm ▸ ht₂
  have h3 : ‖v₃‖ ≤ C₃ := (lp_norm_real_eq_sqrt v₃ ha₃).symm ▸ ht₃
  have h4 : ‖v₄‖ ≤ C₄ := (lp_norm_real_eq_sqrt v₄ ha₄).symm ▸ ht₄
  have htri : ‖v₁ + v₂ + v₃ + v₄‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ :=
    (norm_add_le _ _).trans (by
      gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
  linarith

/-- $\ell^2$ norm bound on a `ModeSeq2 T` sequence dominated modewise by a nonnegative linear
combination of two `ModeSeq2 T` norms. -/
theorem modeSeq2_norm_le_comb2 {T : ℝ} (w u₁ u₂ : ModeSeq2 T) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpt : ∀ k : ℕ, ‖w k‖ ≤ c₁ * ‖u₁ k‖ + c₂ * ‖u₂ k‖) :
    ‖w‖ ≤ c₁ * ‖u₁‖ + c₂ * ‖u₂‖ := by
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := c₁ • lp.toNorm u₁ + c₂ • lp.toNorm u₂
  have hw_le : ‖w‖ ≤ ‖v‖ := lp.norm_mono (by norm_num) fun k ↦ by
    have hvk : (v : ℕ → ℝ) k = c₁ * ‖u₁ k‖ + c₂ * ‖u₂ k‖ := rfl
    have hnn : 0 ≤ c₁ * ‖u₁ k‖ + c₂ * ‖u₂ k‖ := by positivity
    change ‖w k‖ ≤ ‖(v : ℕ → ℝ) k‖
    rw [hvk, Real.norm_of_nonneg hnn]
    exact hpt k
  have htri : ‖v‖ ≤ c₁ * ‖u₁‖ + c₂ * ‖u₂‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂,
        lp.norm_toNorm, lp.norm_toNorm])
  exact hw_le.trans htri

/-- Frequency-weighted $\ell^2$ estimate $\sqrt{\sum_k (\|w_k\| / \lambda_{k+1})^2} \le \|w\|$
for `w : ModeSeq2 T` since $\lambda_{k+1} \ge \pi \ge 1$. -/
theorem norm_modeSeq2_div_freq_le {T : ℝ} (w : ModeSeq2 T) :
    Real.sqrt (∑' k : ℕ, (‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) ≤ ‖w‖ := by
  have hdiv : ∀ k : ℕ, (‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 ≤ ‖w k‖ ^ 2 := fun k ↦ by
    have hlam1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
      rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) hlam1) 2
  have hw_sum : Summable (fun k : ℕ ↦ ‖w k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hts : ∑' k : ℕ, (‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 ≤ ∑' k : ℕ, ‖w k‖ ^ 2 :=
    Summable.tsum_le_tsum hdiv (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdiv hw_sum) hw_sum
  have hw_norm : ‖w‖ = Real.sqrt (∑' k : ℕ, ‖w k‖ ^ 2) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
      ← Real.sqrt_eq_rpow]; congr 1; exact tsum_congr fun k ↦ by rw [Real.rpow_two]
  rw [hw_norm]; exact Real.sqrt_le_sqrt hts

/-- Uniform Green's integral estimate $|\int_0^T G_{k+1}(t, \tau) g(\tau)\,d\tau| \le
(1 + 2\rho(\delta_1+\delta_2+\delta_1\delta_2))\lambda_{k+1}^{-1} \int_0^T |g(\tau)|\,d\tau$.
-/
theorem abs_integral_greenMode_mul_le {δ₁ δ₂ T : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂)
    (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (t : ℝ) :
    |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ| ≤
      ((1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) / Fourier.samarskiiIonkinFreq (k + 1)) *
        ∫ τ in (0 : ℝ)..T, |g τ| := by
  let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hG_c : Continuous (fun τ ↦ greenMode δ₁ δ₂ T k t τ) :=
    ((continuous_greenModeCts δ₁ δ₂ T k).comp (continuous_const.prodMk continuous_id)).congr
      fun τ ↦ (greenModeCts_eq δ₁ δ₂ T k t τ).symm
  have hG_int : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ * g τ) volume 0 T :=
    ((hG_c.continuousOn.mul hg).mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hg_abs : IntervalIntegrable (fun τ ↦ (s / lam) * |g τ|) volume 0 T :=
    ((hg.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable).const_mul _
  calc |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ|
      ≤ ∫ τ in (0 : ℝ)..T, |greenMode δ₁ δ₂ T k t τ * g τ| :=
        intervalIntegral.abs_integral_le_integral_abs hT.le
    _ ≤ ∫ τ in (0 : ℝ)..T, (s / lam) * |g τ| := by
        refine intervalIntegral.integral_mono_on hT.le hG_int.norm hg_abs fun τ _ ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_greenMode_le hc1 T k t τ) (abs_nonneg _)
    _ = (s / lam) * ∫ τ in (0 : ℝ)..T, |g τ| := intervalIntegral.integral_const_mul _ _

/-- Cauchy–Schwarz bound $\int_0^T |g(\tau)|\,d\tau \le \sqrt{T} (\int_0^T g(\tau)^2\,d\tau)^{1/2}$
for continuous functions on $[0, T]$. -/
theorem integral_abs_le_sqrt_mul_sqrt_sq {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∫ τ in (0 : ℝ)..T, |g τ| ≤ Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T, g τ ^ 2) := by
  let I₁ : ℝ := ∫ τ in (0 : ℝ)..T, |g τ|
  let I₂ : ℝ := ∫ τ in (0 : ℝ)..T, g τ ^ 2
  let s : ℝ := I₁ / T
  have h1 : IntervalIntegrable (fun τ ↦ |g τ|) volume 0 T :=
    (hg.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have h2 : IntervalIntegrable (fun τ ↦ g τ ^ 2) volume 0 T :=
    ((hg.pow 2).mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hsq_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, (|g τ| - s) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hrew : (fun τ ↦ (|g τ| - s) ^ 2) = fun τ ↦ g τ ^ 2 - 2 * s * |g τ| + s ^ 2 := by
    ext τ; rw [sub_sq, sq_abs]; ring
  rw [hrew, intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * s)))
      intervalIntegrable_const, intervalIntegral.integral_sub h2
      (h1.const_mul (2 * s)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsq_nn
  change 0 ≤ I₂ - 2 * s * I₁ + T * s ^ 2 at hsq_nn
  have hid : I₂ - 2 * s * I₁ + T * s ^ 2 = I₂ - I₁ ^ 2 / T := by
    dsimp [s]; field_simp [hT.ne']; ring
  rw [hid] at hsq_nn
  have hmul : I₁ ^ 2 ≤ T * I₂ := by
    have := mul_le_mul_of_nonneg_right (sub_nonneg.mp hsq_nn) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  rw [← Real.sqrt_mul hT.le]; exact Real.le_sqrt_of_sq_le hmul

/-- Weighted pointwise bound on the homogeneous modal oscillator term multiplied by
$\lambda_{k+1}^3$. -/
theorem hom_freq_cubed_abs_le {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ}
    (hc1 : CondC1 δ₁ δ₂) (k n : ℕ) {t : ℝ} :
    Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        |(1 / rhoMode δ₁ δ₂ T k) * (Fourier.samarskiiIonkinCoeff β φ n *
            (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
              δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) +
          (Fourier.samarskiiIonkinCoeff β ψ n / Fourier.samarskiiIonkinFreq (k + 1)) *
            (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) -
              δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))))| ≤
      rhoBound δ₁ δ₂ * (1 + δ₂) *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ n| +
        rhoBound δ₁ δ₂ * (1 + δ₁) *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ n| := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let r := rhoBound δ₁ δ₂
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hlam_pos : 0 < lam := Fourier.samarskiiIonkinFreq_succ_pos k
  have hrk_pos : 0 < rhoMode δ₁ δ₂ T k := rhoMode_pos hc1 T k
  have hrk_le : 1 / rhoMode δ₁ δ₂ T k ≤ r := inv_rhoMode_le_rhoBound hc1 T k
  have hr_nn : 0 ≤ r := (rhoBound_pos hc1).le
  have hcos_sum : |Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))| ≤ 1 + δ₂ := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hδ₂]
    exact add_le_add (Real.abs_cos_le_one _) (mul_le_of_le_one_right hδ₂ (Real.abs_cos_le_one _))
  have hsin_sum : |Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))| ≤ 1 + δ₁ := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hδ₁]
    exact add_le_add (Real.abs_sin_le_one _) (mul_le_of_le_one_right hδ₁ (Real.abs_sin_le_one _))
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hrk_pos)]
  have h1 : lam ^ 3 * (1 / rhoMode δ₁ δ₂ T k) * |Fourier.samarskiiIonkinCoeff β φ n *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t)))| ≤
      r * (1 + δ₂) * |lam ^ 3 * Fourier.samarskiiIonkinCoeff β φ n| := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hlam_pos]
    calc lam ^ 3 * (1 / rhoMode δ₁ δ₂ T k) * (|Fourier.samarskiiIonkinCoeff β φ n| *
            |Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))|)
        ≤ lam ^ 3 * r * (|Fourier.samarskiiIonkinCoeff β φ n| * (1 + δ₂)) := by gcongr
      _ = r * (1 + δ₂) * (lam ^ 3 * |Fourier.samarskiiIonkinCoeff β φ n|) := by ring
  have h2 : lam ^ 3 * (1 / rhoMode δ₁ δ₂ T k) * |(Fourier.samarskiiIonkinCoeff β ψ n / lam) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))| ≤
      r * (1 + δ₁) * |lam ^ 2 * Fourier.samarskiiIonkinCoeff β ψ n| := by
    rw [abs_mul, abs_div, abs_of_pos hlam_pos, abs_mul, abs_pow, abs_of_pos hlam_pos]
    have hid : lam ^ 3 * (1 / rhoMode δ₁ δ₂ T k) * (|Fourier.samarskiiIonkinCoeff β ψ n| / lam *
          |Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))|) =
        (1 / rhoMode δ₁ δ₂ T k) * |Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))| *
          (lam ^ 2 * |Fourier.samarskiiIonkinCoeff β ψ n|) := by field_simp [hlam_pos.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hrk_le hsin_sum (abs_nonneg _) hr_nn)
      (by positivity)
  have htri := abs_add_le
    (Fourier.samarskiiIonkinCoeff β φ n * (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))))
    ((Fourier.samarskiiIonkinCoeff β ψ n / lam) *
      (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))))
  nlinarith [mul_nonneg (pow_nonneg hlam_pos.le 3) (one_div_nonneg.mpr hrk_pos.le)]

/-- $L^1(0, T)$ estimate on the modal forcing term $F_n(\tau; z)$ when $|u_n(\tau)| \le
w / \lambda_{k+1}^3$. -/
theorem integral_abs_modalForcing_le {T β : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T) (hf : CondC4 T β f)
    (z : ET3Space T) (k n : ℕ) {w : ℝ}
    (hu_bd : ∀ τ ∈ Set.Icc 0 T,
      |Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) n| ≤
        w / Fourier.samarskiiIonkinFreq (k + 1) ^ 3) :
    ∫ τ in (0 : ℝ)..T,
      |modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) n τ| ≤
      T * (‖ET3Space.a z‖ * w / Fourier.samarskiiIonkinFreq (k + 1) ^ 3) +
      Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
        (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) ^ 2) /
        Fourier.samarskiiIonkinFreq (k + 1) ^ 2 := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hlam_pos : 0 < lam := Fourier.samarskiiIonkinFreq_succ_pos k
  have hfc := continuousOn_modalForcing_eval hf z n
  have hf_cont_c : ContinuousOn (fun τ ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n)
      (Set.Icc 0 T) := continuousOn_coeff_rect β (condC4_iff.mp hf).1 n
  have hu_cont_c : ContinuousOn (fun τ ↦ ET3Space.evalA z τ *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) n)
      (Set.Icc 0 T) :=
    (ET3Space.continuousOn_evalA z).mul
      (continuousOn_coeff_rect β (B2Space3.continuousOn_eval (ET3Space.u z) β) n)
  have h1 : IntervalIntegrable (fun τ ↦ |ET3Space.evalA z τ *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) n|)
      volume 0 T :=
    (hu_cont_c.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have h2 : IntervalIntegrable (fun τ ↦ |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n|)
      volume 0 T :=
    (hf_cont_c.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hsplit : ∫ τ in (0 : ℝ)..T,
      |modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) n τ| ≤
      (∫ τ in (0 : ℝ)..T, |ET3Space.evalA z τ *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) n|) +
      ∫ τ in (0 : ℝ)..T, |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n| := by
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_mono_on hT.le
      ((hfc.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable) (h1.add h2) fun τ _ ↦ ?_
    rw [modalForcing_def]; exact abs_add_le _ _
  have hu_int : ∫ τ in (0 : ℝ)..T, |ET3Space.evalA z τ *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) n| ≤
      T * (‖ET3Space.a z‖ * w / lam ^ 3) := by
    have hbd : ∀ τ ∈ Set.Icc 0 T, |ET3Space.evalA z τ *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) n| ≤
        ‖ET3Space.a z‖ * (w / lam ^ 3) := fun τ hτ ↦ by
      rw [abs_mul, ET3Space.evalA_of_mem_Icc z hτ, ← Real.norm_eq_abs]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (hu_bd τ hτ) (abs_nonneg _)
        (norm_nonneg _)
    have hmono := intervalIntegral.integral_mono_on hT.le h1
      (intervalIntegrable_const (c := ‖ET3Space.a z‖ * (w / lam ^ 3))) hbd
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_assoc'] using hmono
  have hf_int : ∫ τ in (0 : ℝ)..T, |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n| ≤
      Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
        (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) ^ 2) / lam ^ 2 := by
    have hsq := integral_abs_le_sqrt_mul_sqrt_sq hT hf_cont_c
    have heq : ∫ τ in (0 : ℝ)..T,
        (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) ^ 2 =
        lam ^ 4 * ∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq, show lam ^ 4 = (lam ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _)]
    calc ∫ τ in (0 : ℝ)..T, |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n|
        ≤ Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) ^ 2) := hsq
      _ = _ := by field_simp [hlam_pos.ne']
  exact hsplit.trans (add_le_add hu_int hf_int)

/-- Uniform bound on the zero-mode coefficient of `B2Space3.eval u β` at $t \in [0, T]$. -/
theorem abs_coeff_eval_zero_le {T β : ℝ} (hβ : β ≠ -1) (u : B2Space3 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval u β x t) 0| ≤ ‖B2Space3.zeroMode u‖ := by
  rw [B2Space3.samarskiiIonkinCoeff_eval_zero u hβ ht, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm (B2Space3.zeroMode u) ⟨t, ht⟩

/-- Pointwise bound $|u_{2k+1}(t)| \le \|(\mathrm{oddModes}\,u)_k\| / \lambda_{k+1}^3$ at
$t \in [0, T]$. -/
theorem abs_coeff_eval_odd_le {T β : ℝ} (hβ : β ≠ -1) (u : B2Space3 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : ℕ) :
    |Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval u β x t) (2 * k + 1)| ≤
      ‖B2Space3.oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) ^ 3 := by
  have hlam := Fourier.samarskiiIonkinFreq_succ_pos k
  rw [B2Space3.samarskiiIonkinCoeff_eval_odd u hβ ht k, B2Space3.oddCoeff_apply, abs_div,
    abs_pow, abs_of_pos hlam, ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    (ContinuousMap.norm_coe_le_norm (B2Space3.oddModes u k) ⟨t, ht⟩) (pow_nonneg hlam.le 3)

/-- Pointwise bound $|u_{2(k+1)}(t)| \le \|(\mathrm{evenModes}\,u)_k\| / \lambda_{k+1}^3$ at
$t \in [0, T]$. -/
theorem abs_coeff_eval_even_le {T β : ℝ} (hβ : β ≠ -1) (u : B2Space3 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : ℕ) :
    |Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval u β x t) (2 * k + 2)| ≤
      ‖B2Space3.evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) ^ 3 := by
  have hlam := Fourier.samarskiiIonkinFreq_succ_pos k
  rw [B2Space3.samarskiiIonkinCoeff_eval_even u hβ ht k, B2Space3.evenCoeff_apply, abs_div,
    abs_pow, abs_of_pos hlam, ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    (ContinuousMap.norm_coe_le_norm (B2Space3.evenModes u k) ⟨t, ht⟩) (pow_nonneg hlam.le 3)

/-- Modewise pointwise bound on $\lambda_{k+1}^3 |\Phi_{1,\mathrm{odd},k}(z)(t)|$ for
$t \in [0, T]$. -/
theorem oddModalRHS_pt_bound {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hf : CondC4 T β f)
    (z : ET3Space T) (k : ℕ) (t : ℝ) :
    Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        |oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t| ≤
      rhoBound δ₁ δ₂ * (1 + δ₂) *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)| +
        rhoBound δ₁ δ₂ * (1 + δ₁) *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)| +
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2) +
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T *
          (‖ET3Space.a z‖ * ‖B2Space3.oddModes (ET3Space.u z) k‖ /
            Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
  have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
  have hhom := hom_freq_cubed_abs_le (T := T) (φ := φ) (ψ := ψ) (β := β) hc1 k (2 * k + 1) (t := t)
  have hG := abs_integral_greenMode_mul_le hT hc1 k
    (continuousOn_modalForcing_eval hf z (2 * k + 1)) t
  have hF := integral_abs_modalForcing_le hT hf z k (2 * k + 1)
    (fun _ hτ ↦ abs_coeff_eval_odd_le hβ (ET3Space.u z) hτ k)
  have hr_nn : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1
  have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
  have hs_nn : 0 ≤ s := by positivity
  have hinhom : lam ^ 3 * |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 1) τ| ≤
      s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
        (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2) +
      s * T * (‖ET3Space.a z‖ * ‖B2Space3.oddModes (ET3Space.u z) k‖ / lam) := by
    have h1 := mul_le_mul_of_nonneg_left
      (hG.trans (mul_le_mul_of_nonneg_left hF (div_nonneg hs_nn hlam_pos.le)))
      (pow_nonneg hlam_pos.le 3)
    refine h1.trans_eq ?_
    dsimp only [lam, s]; field_simp [hlam_pos.ne']; ring
  rw [oddModalRHS_def]
  have htri := abs_add_le
    ((1 / rhoMode δ₁ δ₂ T k) * (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
      (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))))
    (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 1) τ)
  have hmul_tri := mul_le_mul_of_nonneg_left htri (pow_nonneg hlam_pos.le 3)
  linarith

/-- Modewise pointwise bound on $\lambda_{k+1}^3 |\Phi_{1,\mathrm{even},k}(z)(t)|$ for
$t \in [0, T]$. -/
theorem evenModalRHS_pt_bound {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hf : CondC4 T β f)
    (z : ET3Space T) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        |evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t| ≤
      (rhoBound δ₁ δ₂ * (1 + δ₂) *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)| +
        |2 * Fourier.samarskiiIonkinP β| * rhoOne δ₁ δ₂ T *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|) +
      (rhoBound δ₁ δ₂ * (1 + δ₁) *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)| +
        |2 * Fourier.samarskiiIonkinP β| * rhoTwo δ₁ δ₂ T *
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|) +
      ((1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2) +
        |2 * Fourier.samarskiiIonkinP β| *
          (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T * Real.sqrt T *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)) +
      (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T * ‖ET3Space.a z‖ *
        (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          |2 * Fourier.samarskiiIonkinP β| *
            (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T *
            (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1))) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
  have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
  have hr_nn : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1
  have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
  have hs_nn : 0 ≤ s := by positivity
  have hhom2 := hom_freq_cubed_abs_le (T := T) (φ := φ) (ψ := ψ) (β := β) hc1 k (2 * k + 2) (t := t)
  have hG2_raw := abs_integral_greenMode_mul_le hT hc1 k
    (continuousOn_modalForcing_eval hf z (2 * k + 2)) t
  have hF2 := integral_abs_modalForcing_le hT hf z k (2 * k + 2)
    (fun _ hτ ↦ abs_coeff_eval_even_le hβ (ET3Space.u z) hτ k)
  have hG2 : lam ^ 3 * |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 2) τ| ≤
      s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
        (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2) +
      s * T * ‖ET3Space.a z‖ * (‖B2Space3.evenModes (ET3Space.u z) k‖ / lam) := by
    have h1 := mul_le_mul_of_nonneg_left
      (hG2_raw.trans (mul_le_mul_of_nonneg_left hF2 (div_nonneg hs_nn hlam_pos.le)))
      (pow_nonneg hlam_pos.le 3)
    refine h1.trans_eq ?_
    dsimp only [lam, s]; field_simp [hlam_pos.ne']; ring
  let homOdd : ℝ → ℝ := harmonicModalHom T δ₁ δ₂
    (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1))
    (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)) k
  let greenOdd : ℝ → ℝ := fun τ ↦ ∫ ξ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k τ ξ *
    modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 1) ξ
  have hhomOdd_cont : ContinuousOn homOdd (Set.Icc 0 T) := by
    have hc : Continuous (fun t ↦ (1 / rhoMode δ₁ δ₂ T k) *
        (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) *
            (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
              δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) +
          (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / Fourier.samarskiiIonkinFreq (k + 1)) *
            (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) -
              δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))))) := by fun_prop
    exact hc.continuousOn.congr fun t _ ↦ by
      dsimp only [homOdd]; rw [harmonicModalHom_def]
  have hgreenOdd_cont : ContinuousOn greenOdd (Set.Icc 0 T) :=
    continuousOn_integral_greenMode_mul hT k (continuousOn_modalForcing_eval hf z (2 * k + 1))
  have hodd_split : ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k τ =
      (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * homOdd τ) +
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * greenOdd τ := by
    have hG_c : Continuous (fun τ ↦ greenMode δ₁ δ₂ T k t τ) :=
      ((continuous_greenModeCts δ₁ δ₂ T k).comp (continuous_const.prodMk continuous_id)).congr
        fun τ ↦ (greenModeCts_eq δ₁ δ₂ T k t τ).symm
    have hi1 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ * homOdd τ) volume 0 T :=
      ((hG_c.continuousOn.mul hhomOdd_cont).mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ * greenOdd τ) volume 0 T :=
      ((hG_c.continuousOn.mul hgreenOdd_cont).mono
        (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      dsimp only [homOdd, greenOdd]; rw [oddModalRHS_def, harmonicModalHom_def]; ring
  have hhom_int : lam ^ 4 * |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * homOdd τ| ≤
      rhoOne δ₁ δ₂ T * |lam ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)| +
        rhoTwo δ₁ δ₂ T * |lam ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)| := by
    dsimp only [homOdd]; rw [integral_greenMode_mul_harmonicModalHom]
    have htri := abs_add_le
      (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) * coupledHomOne T δ₁ δ₂ k t)
      ((Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) * coupledHomTwo T δ₁ δ₂ k t)
    have hmul_tri := mul_le_mul_of_nonneg_left htri (pow_nonneg hlam_pos.le 4)
    have hid1 : lam ^ 4 * |Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) *
        coupledHomOne T δ₁ δ₂ k t| =
        |lam ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)| *
          |lam * coupledHomOne T δ₁ δ₂ k t| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hlam_pos]; dsimp only [lam]; ring
    have hid2 : lam ^ 4 * |(Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) *
        coupledHomTwo T δ₁ δ₂ k t| =
        |lam ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)| *
          |lam * coupledHomTwo T δ₁ δ₂ k t| := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hlam_pos]
      dsimp only [lam]; field_simp [hlam_pos.ne']
    rw [mul_add, hid1, hid2] at hmul_tri
    have h1 := mul_le_mul_of_nonneg_left (abs_freq_mul_coupledHomOne_le hT hc1 k ht)
      (abs_nonneg (lam ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)))
    have h2 := mul_le_mul_of_nonneg_left (abs_freq_mul_coupledHomTwo_le hT hc1 k ht)
      (abs_nonneg (lam ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)))
    linarith
  have hgreenOdd_bd : ∀ τ ∈ Set.Icc 0 T, |greenOdd τ| ≤ (s / lam) *
      (T * (‖ET3Space.a z‖ * ‖B2Space3.oddModes (ET3Space.u z) k‖ / lam ^ 3) +
        Real.sqrt T * Real.sqrt (∫ s' in (0 : ℝ)..T,
          (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x s') (2 * k + 1)) ^ 2) /
          lam ^ 2) := fun τ _ ↦
    (abs_integral_greenMode_mul_le hT hc1 k
        (continuousOn_modalForcing_eval hf z (2 * k + 1)) τ).trans
      (mul_le_mul_of_nonneg_left (integral_abs_modalForcing_le hT hf z k (2 * k + 1)
        (fun _ hs' ↦ abs_coeff_eval_odd_le hβ (ET3Space.u z) hs' k))
        (div_nonneg hs_nn hlam_pos.le))
  have hgreen_int : lam ^ 4 * |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * greenOdd τ| ≤
      s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
        (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2) +
      s ^ 2 * T ^ 2 * ‖ET3Space.a z‖ * (‖B2Space3.oddModes (ET3Space.u z) k‖ / lam) := by
    have hG := abs_integral_greenMode_mul_le hT hc1 k hgreenOdd_cont t
    have hgi : IntervalIntegrable (fun τ ↦ |greenOdd τ|) volume 0 T :=
      (hgreenOdd_cont.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hT.le hgi intervalIntegrable_const hgreenOdd_bd
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have h1 := mul_le_mul_of_nonneg_left
      (hG.trans (mul_le_mul_of_nonneg_left hmono (div_nonneg hs_nn hlam_pos.le)))
      (pow_nonneg hlam_pos.le 4)
    refine h1.trans_eq ?_
    dsimp only [lam, s]; field_simp [hlam_pos.ne']; ring
  have hcoup : lam ^ 3 * |2 * Fourier.samarskiiIonkinP β * lam *
      ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k τ| ≤
      |2 * Fourier.samarskiiIonkinP β| *
        (rhoOne δ₁ δ₂ T * |lam ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)| +
          rhoTwo δ₁ δ₂ T * |lam ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)| +
          s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
            (lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2) +
          s ^ 2 * T ^ 2 * ‖ET3Space.a z‖ * (‖B2Space3.oddModes (ET3Space.u z) k‖ / lam)) := by
    have hid : lam ^ 3 * |2 * Fourier.samarskiiIonkinP β * lam *
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k τ| =
        |2 * Fourier.samarskiiIonkinP β| * (lam ^ 4 *
          |(∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * homOdd τ) +
            ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * greenOdd τ|) := by
      rw [abs_mul, abs_mul, abs_of_pos hlam_pos, hodd_split]
      dsimp only [lam]; ring
    have htri := abs_add_le
      (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * homOdd τ)
      (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * greenOdd τ)
    have hmul := mul_le_mul_of_nonneg_left htri (pow_nonneg hlam_pos.le 4)
    rw [mul_add] at hmul
    rw [hid]
    exact mul_le_mul_of_nonneg_left
      (hmul.trans ((add_le_add hhom_int hgreen_int).trans_eq (by ring))) (abs_nonneg _)
  rw [evenModalRHS_def]
  have htri1 := abs_sub
    ((1 / rhoMode δ₁ δ₂ T k) * (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2) *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
      (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2) / lam) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))) +
      ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 2) τ)
    (2 * Fourier.samarskiiIonkinP β * lam * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k τ)
  have htri2 := abs_add_le
    ((1 / rhoMode δ₁ δ₂ T k) * (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2) *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
      (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2) / lam) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))))
    (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) (2 * k + 2) τ)
  have htot := mul_le_mul_of_nonneg_left (htri1.trans (add_le_add htri2 le_rfl))
    (pow_nonneg hlam_pos.le 3)
  linarith

/-- Bilinear algebraic decomposition of the modal forcing difference $F_n(\tau; z_1) -
F_n(\tau; z_2)$ for $\tau \in [0, T]$. -/
theorem sub_modalForcing_eval_eq {T β : ℝ} (f : ℝ → ℝ → ℝ) (z₁ z₂ : ET3Space T)
    (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) n τ -
      modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) n τ =
      ET3Space.evalA z₁ τ *
        Fourier.samarskiiIonkinCoeff β
          (fun x ↦ B2Space3.eval (ET3Space.u z₁ - ET3Space.u z₂) β x τ) n +
      ET3Space.evalA (z₁ - z₂) τ *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z₂) β x τ) n := by
  rw [modalForcing_def, modalForcing_def]
  have hcoeff_sub :
      Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z₁) β x τ) n -
        Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z₂) β x τ) n =
      Fourier.samarskiiIonkinCoeff β
        (fun x ↦ B2Space3.eval (ET3Space.u z₁ - ET3Space.u z₂) β x τ) n := by
    have hlin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        B2Space3.eval (ET3Space.u z₁) β x τ - B2Space3.eval (ET3Space.u z₂) β x τ =
        B2Space3.eval (ET3Space.u z₁ - ET3Space.u z₂) β x τ := fun x _ ↦ by
      rw [B2Space3.eval_of_mem_Icc (ET3Space.u z₁) β x hτ,
        B2Space3.eval_of_mem_Icc (ET3Space.u z₂) β x hτ,
        B2Space3.eval_of_mem_Icc (ET3Space.u z₁ - ET3Space.u z₂) β x hτ,
        B2Space3.sub_zeroMode, ContinuousMap.sub_apply]
      have hts : (∑' k, B2Space3.modeTerm (ET3Space.u z₁) β x ⟨τ, hτ⟩ k) -
          (∑' k, B2Space3.modeTerm (ET3Space.u z₂) β x ⟨τ, hτ⟩ k) =
          ∑' k, B2Space3.modeTerm (ET3Space.u z₁ - ET3Space.u z₂) β x ⟨τ, hτ⟩ k := by
        rw [← (B2Space3.summable_modeTerm (ET3Space.u z₁) β x ⟨τ, hτ⟩).tsum_sub
          (B2Space3.summable_modeTerm (ET3Space.u z₂) β x ⟨τ, hτ⟩)]
        exact tsum_congr fun k ↦ by
          simp only [B2Space3.modeTerm_def, B2Space3.oddCoeff_def, B2Space3.evenCoeff_def,
            B2Space3.sub_oddModes, B2Space3.sub_evenModes, lp.coeFn_sub, Pi.sub_apply,
            ContinuousMap.sub_apply]
          ring
      rw [sub_mul]; linear_combination hts
    have hi : ∀ u : B2Space3 T, IntervalIntegrable
        (fun x ↦ B2Space3.eval u β x τ * Fourier.samarskiiIonkinDual β n x) volume 0 1 :=
      fun u ↦ ((B2Space3.continuousOn_eval u β).comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx ↦ mem_rectDomain.mpr ⟨hx, hτ⟩) |>.mul
        (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn |>.mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    rw [Fourier.samarskiiIonkinCoeff_def, Fourier.samarskiiIonkinCoeff_def,
      Fourier.samarskiiIonkinCoeff_def, ← intervalIntegral.integral_sub (hi _) (hi _)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx; rw [← hlin x hx]; ring
  have ha_eq : ET3Space.evalA z₁ τ - ET3Space.evalA z₂ τ = ET3Space.evalA (z₁ - z₂) τ := by
    rw [ET3Space.evalA_of_mem_Icc z₁ hτ, ET3Space.evalA_of_mem_Icc z₂ hτ,
      ET3Space.evalA_of_mem_Icc (z₁ - z₂) hτ, ET3Space.sub_a, ContinuousMap.sub_apply]
  rw [← hcoeff_sub, ← ha_eq]; ring

/-- Continuity of the modal forcing difference $F_n(\cdot; z_1) - F_n(\cdot; z_2)$ on $[0, T]$.
-/
theorem continuousOn_sub_modalForcing_eval {T β : ℝ} (f : ℝ → ℝ → ℝ) (z₁ z₂ : ET3Space T)
    (n : ℕ) :
    ContinuousOn (fun τ ↦
      modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) n τ -
        modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) n τ)
      (Set.Icc 0 T) :=
  (((ET3Space.continuousOn_evalA z₁).mul (continuousOn_coeff_rect β
      (B2Space3.continuousOn_eval (ET3Space.u z₁ - ET3Space.u z₂) β) n)).add
    ((ET3Space.continuousOn_evalA (z₁ - z₂)).mul (continuousOn_coeff_rect β
      (B2Space3.continuousOn_eval (ET3Space.u z₂) β) n))).congr fun τ hτ ↦ by
    simp only [Pi.add_apply, Pi.mul_apply]
    exact sub_modalForcing_eval_eq (β := β) f z₁ z₂ n hτ

/-- Bilinear $L^1(0, T)$ bound on the modal forcing difference $F_n(\tau; z_1) - F_n(\tau; z_2)$. -/
theorem integral_abs_sub_modalForcing_eval_le {T β : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ → ℝ) (z₁ z₂ : ET3Space T) (n : ℕ) {M₁ M₂ : ℝ}
    (hM₁ : ∀ t ∈ Set.Icc 0 T,
      |Fourier.samarskiiIonkinCoeff β
        (fun x ↦ B2Space3.eval (ET3Space.u z₁ - ET3Space.u z₂) β x t) n| ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 T,
      |Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z₂) β x t) n| ≤ M₂) :
    ∫ τ in (0 : ℝ)..T,
      |modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) n τ -
        modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) n τ| ≤
      T * (‖ET3Space.a z₁‖ * M₁ + ‖ET3Space.a z₁ - ET3Space.a z₂‖ * M₂) := by
  have hg_int : IntervalIntegrable (fun τ ↦
      |modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) n τ -
        modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) n τ|)
      volume 0 T :=
    ((continuousOn_sub_modalForcing_eval (β := β) f z₁ z₂ n).abs.mono
      (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hT.le hg_int
    (intervalIntegrable_const (μ := volume)
      (c := ‖ET3Space.a z₁‖ * M₁ + ‖ET3Space.a z₁ - ET3Space.a z₂‖ * M₂))
    fun τ hτ ↦ by
      rw [sub_modalForcing_eval_eq f z₁ z₂ n hτ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, ET3Space.evalA_of_mem_Icc z₁ hτ,
        ET3Space.evalA_of_mem_Icc (z₁ - z₂) hτ, ET3Space.sub_a, ← Real.norm_eq_abs,
        ← Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul (ContinuousMap.norm_coe_le_norm (ET3Space.a z₁) ⟨τ, hτ⟩)
          (hM₁ τ hτ) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (ContinuousMap.norm_coe_le_norm (ET3Space.a z₁ - ET3Space.a z₂) ⟨τ, hτ⟩)
          (hM₂ τ hτ) (abs_nonneg _) (norm_nonneg _))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono

private lemma oddModalRHS_memLp {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    Memℓp (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 3) •
      (⟨fun s ↦ oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
          (ET3Space.evalA z) k s.1,
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_oddModalRHS hT hf z k)⟩ :
          TimeCont T)) (2 : ℝ≥0∞) := by
  let a₁ : ℕ → ℝ := fun k ↦ rhoBound δ₁ δ₂ * (1 + δ₂) *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|
  let a₂ : ℕ → ℝ := fun k ↦ rhoBound δ₁ δ₂ * (1 + δ₁) *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|
  let a₃ : ℕ → ℝ := fun k ↦ (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T *
    Real.sqrt (∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)
  let a₄ : ℕ → ℝ := fun k ↦ (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T *
    (‖ET3Space.a z‖ * ‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1))
  have hr : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1
  have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
  have hpt : ∀ k : ℕ, ‖(Fourier.samarskiiIonkinFreq (k + 1) ^ 3) •
      (⟨fun s ↦ oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
          (ET3Space.evalA z) k s.1,
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_oddModalRHS hT hf z k)⟩ :
          TimeCont T)‖ ≤ a₁ k + a₂ k + a₃ k + a₄ k := fun k ↦ by
    have hlam_nn : 0 ≤ Fourier.samarskiiIonkinFreq (k + 1) :=
      (Fourier.samarskiiIonkinFreq_succ_pos k).le
    have hnn : 0 ≤ a₁ k + a₂ k + a₃ k + a₄ k := by dsimp only [a₁, a₂, a₃, a₄]; positivity
    refine (ContinuousMap.norm_le _ hnn).mpr fun s ↦ ?_
    change |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * oddModalRHS T δ₁ δ₂ β φ ψ f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1| ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Fourier.samarskiiIonkinFreq_succ_pos k).le 3)]
    exact oddModalRHS_pt_bound hT hc1 hβ hf z k s.1
  have hs₁ : Summable (fun k ↦ a₁ k ^ 2) := by
    simpa only [a₁, mul_pow, sq_abs] using (condC2_modal_estimates hβ hφ).1.1.mul_left _
  have hs₂ : Summable (fun k ↦ a₂ k ^ 2) := by
    simpa only [a₂, mul_pow, sq_abs] using (condC3_modal_estimates hβ hψ).1.1.mul_left _
  have hs₃ : Summable (fun k ↦ a₃ k ^ 2) := by
    have heq : (fun k ↦ a₃ k ^ 2) = fun k ↦ ((1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) *
        Real.sqrt T) ^ 2 * ∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2 :=
      funext fun k ↦ by
        dsimp only [a₃]; rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le
          fun _ _ ↦ sq_nonneg _)]
    rw [heq]; exact (condC4_odd_modal_l2_bound hT hf).1.mul_left _
  have hs₄ : Summable (fun k ↦ a₄ k ^ 2) := by
    have h := (lp.memℓp (B2Space3.oddModes (ET3Space.u z))).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (h.mul_left
      (((1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T * ‖ET3Space.a z‖) ^ 2))
    have hlam1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
      rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
    calc a₄ k ^ 2 ≤ ((1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T *
          (‖ET3Space.a z‖ * ‖B2Space3.oddModes (ET3Space.u z) k‖)) ^ 2 := by
            dsimp only [a₄]; gcongr; rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hlam1) (norm_nonneg _)
      _ = _ := by ring
  exact memLp_modeSeq2_of_add4 _ hs₁ hs₂ hs₃ hs₄ hpt

private lemma evenModalRHS_memLp {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    Memℓp (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 3) •
      (⟨fun s ↦ evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
          (ET3Space.evalA z) k s.1,
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_evenModalRHS hT hf z k)⟩ :
          TimeCont T)) (2 : ℝ≥0∞) := by
  let p2 := |2 * Fourier.samarskiiIonkinP β|
  let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
  let a₁ : ℕ → ℝ := fun k ↦ rhoBound δ₁ δ₂ * (1 + δ₂) *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)| +
    p2 * rhoOne δ₁ δ₂ T *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|
  let a₂ : ℕ → ℝ := fun k ↦ rhoBound δ₁ δ₂ * (1 + δ₁) *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)| +
    p2 * rhoTwo δ₁ δ₂ T *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|
  let a₃ : ℕ → ℝ := fun k ↦ s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
    (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2) +
    p2 * s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)
  let a₄ : ℕ → ℝ := fun k ↦ s * T * ‖ET3Space.a z‖ *
    (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
      p2 * s * T * (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)))
  have hr : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1
  have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
  have hr1 : 0 ≤ rhoOne δ₁ δ₂ T := rhoOne_nonneg hT.le hδ₁ hδ₂
  have hr2 : 0 ≤ rhoTwo δ₁ δ₂ T := rhoTwo_nonneg hT.le hδ₁ hδ₂
  have hpt : ∀ k : ℕ, ‖(Fourier.samarskiiIonkinFreq (k + 1) ^ 3) •
      (⟨fun pt ↦ evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
          (ET3Space.evalA z) k pt.1,
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_evenModalRHS hT hf z k)⟩ :
          TimeCont T)‖ ≤ a₁ k + a₂ k + a₃ k + a₄ k := fun k ↦ by
    have hlam_nn : 0 ≤ Fourier.samarskiiIonkinFreq (k + 1) :=
      (Fourier.samarskiiIonkinFreq_succ_pos k).le
    have hnn : 0 ≤ a₁ k + a₂ k + a₃ k + a₄ k := by dsimp only [a₁, a₂, a₃, a₄, p2, s]; positivity
    refine (ContinuousMap.norm_le _ hnn).mpr fun pt ↦ ?_
    change |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * evenModalRHS T δ₁ δ₂ β φ ψ f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k pt.1| ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Fourier.samarskiiIonkinFreq_succ_pos k).le 3)]
    exact evenModalRHS_pt_bound hT hc1 hβ hf z k pt.2
  have hs₁ : Summable (fun k ↦ a₁ k ^ 2) := summable_add_sq
    (by
      have h := (condC2_modal_estimates hβ hφ).1.2
      have heq : (fun k ↦ (rhoBound δ₁ δ₂ * (1 + δ₂) * |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
          Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)|) ^ 2) = fun k ↦
          (rhoBound δ₁ δ₂ * (1 + δ₂)) ^ 2 * (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * (k + 1))) ^ 2 :=
        funext fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_pow, sq_abs]
      rw [heq]; exact h.mul_left _)
    (by simpa only [mul_pow, sq_abs] using (condC2_modal_estimates hβ hφ).1.1.mul_left _)
  have hs₂ : Summable (fun k ↦ a₂ k ^ 2) := summable_add_sq
    (by
      have h := (condC3_modal_estimates hβ hψ).1.2
      have heq : (fun k ↦ (rhoBound δ₁ δ₂ * (1 + δ₁) * |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)|) ^ 2) = fun k ↦
          (rhoBound δ₁ δ₂ * (1 + δ₁)) ^ 2 * (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * (k + 1))) ^ 2 :=
        funext fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_pow, sq_abs]
      rw [heq]; exact h.mul_left _)
    (by simpa only [mul_pow, sq_abs] using (condC3_modal_estimates hβ hψ).1.1.mul_left _)
  have hs₃ : Summable (fun k ↦ a₃ k ^ 2) := summable_add_sq
    (by
      have heq : (fun k ↦ (s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2)) ^ 2) =
          fun k ↦ (s * Real.sqrt T) ^ 2 * ∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
              Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2 :=
        funext fun k ↦ by
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
      rw [heq]; exact (condC4_even_modal_l2_bound hT hβ hf).1.mul_left _)
    (by
      have heq : (fun k ↦ (p2 * s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)) ^ 2) =
          fun k ↦ (p2 * s ^ 2 * T * Real.sqrt T) ^ 2 * ∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
              Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2 :=
        funext fun k ↦ by
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
      rw [heq]; exact (condC4_odd_modal_l2_bound hT hf).1.mul_left _)
  have hs₄ : Summable (fun k ↦ a₄ k ^ 2) := by
    have ho := (lp.memℓp (B2Space3.oddModes (ET3Space.u z))).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have he := (lp.memℓp (B2Space3.evenModes (ET3Space.u z))).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ho he
    have hdiv_le : ∀ (w : ModeSeq2 T) (k : ℕ),
        (‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 ≤ ‖w k‖ ^ 2 := fun w k ↦ by
      have hlam1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
        rw [Fourier.samarskiiIonkinFreq_succ]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
      exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) hlam1) 2
    have h1 : Summable (fun k ↦ (s * T * ‖ET3Space.a z‖ *
        (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1))) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
        rw [mul_pow (s * T * ‖ET3Space.a z‖)]
        exact mul_le_mul_of_nonneg_left (hdiv_le (B2Space3.evenModes (ET3Space.u z)) k)
          (sq_nonneg _))
        (he.mul_left ((s * T * ‖ET3Space.a z‖) ^ 2))
    have h2 : Summable (fun k ↦ (s * T * ‖ET3Space.a z‖ * (p2 * s * T *
        (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)))) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
        rw [mul_pow (s * T * ‖ET3Space.a z‖), mul_pow (p2 * s * T)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdiv_le (B2Space3.oddModes (ET3Space.u z)) k)
            (sq_nonneg _)) (sq_nonneg _))
        ((ho.mul_left ((p2 * s * T) ^ 2)).mul_left ((s * T * ‖ET3Space.a z‖) ^ 2))
    have heq : (fun k ↦ a₄ k ^ 2) = fun k ↦
        (s * T * ‖ET3Space.a z‖ * (‖B2Space3.evenModes (ET3Space.u z) k‖ /
            Fourier.samarskiiIonkinFreq (k + 1)) +
          s * T * ‖ET3Space.a z‖ * (p2 * s * T * (‖B2Space3.oddModes (ET3Space.u z) k‖ /
            Fourier.samarskiiIonkinFreq (k + 1)))) ^ 2 :=
      funext fun k ↦ by dsimp only [a₄]; ring
    rw [heq]; exact summable_add_sq h1 h2
  exact memLp_modeSeq2_of_add4 _ hs₁ hs₂ hs₃ hs₄ hpt

/-! ### 2. Operator Definitions and Fixed-Point Equivalence `(20)`, `(22)` -/

/-- Zero-mode component of $\Phi_1(z)$ in `TimeCont T`. -/
noncomputable def phiZeroMode {T δ₁ δ₂ β : ℝ} (φ ψ : ℝ → ℝ) {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hf : CondC4 T β f) (z : ET3Space T) : TimeCont T :=
  ⟨fun s ↦ zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) s.1,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_zeroModalRHS hT hc1 hf z)⟩

@[simp] theorem phiZeroMode_apply {T δ₁ δ₂ β : ℝ} (φ ψ : ℝ → ℝ) {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hf : CondC4 T β f) (z : ET3Space T)
    (s : Set.Icc (0 : ℝ) T) :
    phiZeroMode φ ψ hT hc1 hf z s =
      zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) s.1 := by
  rfl

/-- Odd-mode sequence component of $\Phi_1(z)$ in `ModeSeq2 T`. -/
noncomputable def phiOddModes {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) : ModeSeq2 T :=
  ⟨fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 3) •
    (⟨fun s ↦ oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
        (ET3Space.evalA z) k s.1,
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_oddModalRHS hT hf z k)⟩ :
        TimeCont T),
    oddModalRHS_memLp hT hc1 hβ hφ hψ hf z⟩

@[simp] theorem phiOddModes_apply {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    phiOddModes hT hc1 hβ hφ hψ hf z k s =
      Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1 := by
  rfl

/-- Even-mode sequence component of $\Phi_1(z)$ in `ModeSeq2 T`. -/
noncomputable def phiEvenModes {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) : ModeSeq2 T :=
  ⟨fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 3) •
    (⟨fun s ↦ evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
        (ET3Space.evalA z) k s.1,
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_evenModalRHS hT hf z k)⟩ :
        TimeCont T),
    evenModalRHS_memLp hT hc1 hβ hφ hψ hf z⟩

@[simp] theorem phiEvenModes_apply {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    phiEvenModes hT hc1 hβ hφ hψ hf z k s =
      Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1 := by
  rfl

/-- First operator component $\Phi_1(z) \in B_{2,T}^3$ from `(20)`. -/
noncomputable def phiOne {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) : B2Space3 T :=
  B2Space3.mk' (phiZeroMode φ ψ hT hc1 hf z) (phiOddModes hT hc1 hβ hφ hψ hf z)
    (phiEvenModes hT hc1 hβ hφ hψ hf z)

theorem phiOne_def {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    phiOne hT hc1 hβ hφ hψ hf z =
      B2Space3.mk' (phiZeroMode φ ψ hT hc1 hf z) (phiOddModes hT hc1 hβ hφ hψ hf z)
        (phiEvenModes hT hc1 hβ hφ hψ hf z) := by rfl

private lemma continuousOn_coeffRecoveryRHS {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    ContinuousOn
      (coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z))
      (Set.Icc 0 T) := by
  let w := phiOddModes hT hc1 hβ hφ hψ hf z
  obtain ⟨hhC2, hhne⟩ := condC5_iff.mp hh
  have hh2_cont : ContinuousOn (iteratedDerivWithin 2 h (Set.Icc 0 T)) (Set.Icc 0 T) :=
    hhC2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
  have hf_half_cont : ContinuousOn (fun t ↦ f (1 / 2) t) (Set.Icc 0 T) := by
    have hfc := (condC4_iff.mp hf).1; rw [rectDomain_def] at hfc
    exact hfc.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦
      ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hterm_cont : ∀ k : ℕ, ContinuousOn (fun t ↦
      (-1 : ℝ) ^ (k + 1) * Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t)
      (Set.Icc 0 T) := fun k ↦ continuousOn_const.mul (continuousOn_oddModalRHS hT hf z k)
  have hbd : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(-1 : ℝ) ^ (k + 1) * Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t‖ ≤
      ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1) := fun k t ht ↦ by
    have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
    have hwt : |w k ⟨t, ht⟩| ≤ ‖w k‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (w k) ⟨t, ht⟩
    rw [phiOddModes_apply] at hwt
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos hlam_pos]
    have hid : Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        |oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t| =
        |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t| /
          Fourier.samarskiiIonkinFreq (k + 1) := by
      rw [abs_mul, abs_pow, abs_of_pos hlam_pos]; field_simp [hlam_pos.ne']
    rw [hid]; exact div_le_div_of_nonneg_right hwt hlam_pos.le
  have hsum_cont := continuousOn_tsum hterm_cont (ModeSeq2.summable_norm_div_freq w) hbd
  exact ((hhC2.continuousOn.inv₀ hhne).mul ((hh2_cont.sub hf_half_cont).add
    ((continuousOn_const (c := (1 / 2 : ℝ))).mul hsum_cont))).congr fun _ _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, coeffRecoveryRHS_def]

/-- Second operator component $\Phi_2(z) \in C([0, T], \mathbb{R})$ from `(22)`. -/
noncomputable def phiTwo {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) : TimeCont T :=
  ⟨fun s ↦ coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) s.1,
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_coeffRecoveryRHS hT hc1 hβ hφ hψ hf hh z)⟩

@[simp] theorem phiTwo_apply {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) (s : Set.Icc (0 : ℝ) T) :
    phiTwo hT hc1 hβ hφ hψ hf hh z s =
      coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z)
        s.1 := by
  rfl

/-- Total nonlinear modal operator $\Phi = (\Phi_1, \Phi_2) : E_T^3 \to E_T^3$ from `(20), (22)`. -/
noncomputable def phiOp {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) : ET3Space T :=
  ET3Space.mk' (phiOne hT hc1 hβ hφ hψ hf z) (phiTwo hT hc1 hβ hφ hψ hf hh z)

theorem phiOp_def {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    phiOp hT hc1 hβ hφ hψ hf hh z =
      ET3Space.mk' (phiOne hT hc1 hβ hφ hψ hf z) (phiTwo hT hc1 hβ hφ hψ hf hh z) := by rfl

@[simp] theorem phiOp_u {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    ET3Space.u (phiOp hT hc1 hβ hφ hψ hf hh z) = phiOne hT hc1 hβ hφ hψ hf z := by
  rw [phiOp_def, ET3Space.u_mk']

@[simp] theorem phiOp_a {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    ET3Space.a (phiOp hT hc1 hβ hφ hψ hf hh z) = phiTwo hT hc1 hβ hφ hψ hf hh z := by
  rw [phiOp_def, ET3Space.a_mk']

theorem phiOp_oddCoeff_apply {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    B2Space3.oddCoeff (ET3Space.u (phiOp hT hc1 hβ hφ hψ hf hh z)) k s =
      oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1 := by
  rw [phiOp_u, phiOne_def, B2Space3.oddCoeff_apply, B2Space3.oddModes_mk', phiOddModes_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 3 (Fourier.samarskiiIonkinFreq_succ_ne_zero k))

theorem phiOp_evenCoeff_apply {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    B2Space3.evenCoeff (ET3Space.u (phiOp hT hc1 hβ hφ hψ hf hh z)) k s =
      evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1 := by
  rw [phiOp_u, phiOne_def, B2Space3.evenCoeff_apply, B2Space3.evenModes_mk', phiEvenModes_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 3 (Fourier.samarskiiIonkinFreq_succ_ne_zero k))

/-- Fixed points of `phiOp` are precisely the solutions to `IsModalOperatorSolution`. -/
theorem phiOp_fixedPoint_iff_isModalOperatorSolution {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ)
    (hψ : CondC3 β ψ) (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    phiOp hT hc1 hβ hφ hψ hf hh z = z ↔ IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z := by
  rw [isModalOperatorSolution_iff]
  constructor
  · intro hfix t ht
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · have h0 := congrArg (fun w ↦ B2Space3.zeroMode (ET3Space.u w) ⟨t, ht⟩) hfix
      rw [phiOp_u, phiOne_def, B2Space3.zeroMode_mk', phiZeroMode_apply] at h0
      exact h0.symm
    · have h1 := congrArg (fun w ↦ B2Space3.oddCoeff (ET3Space.u w) k ⟨t, ht⟩) hfix
      rw [phiOp_oddCoeff_apply] at h1
      exact h1.symm
    · have h2 := congrArg (fun w ↦ B2Space3.evenCoeff (ET3Space.u w) k ⟨t, ht⟩) hfix
      rw [phiOp_evenCoeff_apply] at h2
      exact h2.symm
    · have ha := congrArg (fun w ↦ ET3Space.a w ⟨t, ht⟩) hfix
      rw [phiOp_a, phiTwo_apply] at ha
      exact ha.symm
  · intro hsol
    refine ET3Space.ext (B2Space3.ext ?_ (lp.ext (funext fun k ↦ ?_))
      (lp.ext (funext fun k ↦ ?_))) ?_
    · ext s
      rw [phiOp_u, phiOne_def, B2Space3.zeroMode_mk', phiZeroMode_apply]
      exact (hsol s.1 s.2).1.symm
    · ext s
      rw [phiOp_u, phiOne_def, B2Space3.oddModes_mk', phiOddModes_apply]
      have h1 := (hsol s.1 s.2).2.1 k; rw [B2Space3.oddCoeff_apply] at h1
      rw [← h1]
      exact mul_div_cancel₀ _ (pow_ne_zero 3 (Fourier.samarskiiIonkinFreq_succ_ne_zero k))
    · ext s
      rw [phiOp_u, phiOne_def, B2Space3.evenModes_mk', phiEvenModes_apply]
      have h2 := (hsol s.1 s.2).2.2.1 k; rw [B2Space3.evenCoeff_apply] at h2
      rw [← h2]
      exact mul_div_cancel₀ _ (pow_ne_zero 3 (Fourier.samarskiiIonkinFreq_succ_ne_zero k))
    · ext s
      rw [phiOp_a, phiTwo_apply]; exact (hsol s.1 s.2).2.2.2.symm

end Papers.arxiv_2110_15578
