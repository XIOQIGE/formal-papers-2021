module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Kalman-Riccati Algebra for ARMA$(a,c)$ AGN Channels

Core definitions, algebraic ARMA$(a,c)$ state-space equivalence, scalar Kalman-filter and
difference/algebraic Riccati operators, detectability/stabilizability predicates, and
single-step Joseph/contraction identities for `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.armaInitState`, `Papers.arxiv_2106_04969.armaStateSeq`,
  `Papers.arxiv_2106_04969.armaNoiseSeq`,
  `Papers.arxiv_2106_04969.armaNoiseSeq_eq_iff_arma_recurrence`: deterministic ARMA$(a,c)$
  state-space equivalence.
- `Papers.arxiv_2106_04969.innovVar`, `Papers.arxiv_2106_04969.kalmanGain`,
  `Papers.arxiv_2106_04969.errCoeff`, `Papers.arxiv_2106_04969.dreStep`,
  `Papers.arxiv_2106_04969.dreSeq`, `Papers.arxiv_2106_04969.tiDreSeq`,
  `Papers.arxiv_2106_04969.isARESol`, `Papers.arxiv_2106_04969.isStabilizingARE`:
  time-varying and time-invariant scalar Kalman-Riccati recursions and ARE predicates.
- `Papers.arxiv_2106_04969.IsDetectable`, `Papers.arxiv_2106_04969.IsUnitCircleControllable`,
  `Papers.arxiv_2106_04969.IsStabilizable`: control-theoretic stability conditions and explicit
  parameter equivalences.
- `Papers.arxiv_2106_04969.dreStep_eq_joseph`, `Papers.arxiv_2106_04969.dreStep_eq_reduced`,
  `Papers.arxiv_2106_04969.dreStep_sub_dreStep`, `Papers.arxiv_2106_04969.dreStep_mono`,
  `Papers.arxiv_2106_04969.abs_errCoeff_lt_one_of_isARESol_of_pos`,
  `Papers.arxiv_2106_04969.abs_errCoeff_lt_one_of_isARESol_of_pos_of_isDetectable`,
  `Papers.arxiv_2106_04969.abs_errCoeff_mul_le_of_isARESol`,
  `Papers.arxiv_2106_04969.are_poly_equiv`,
  `Papers.arxiv_2106_04969.are_power_innov_identity`: core Riccati identities.
- `Papers.arxiv_2106_04969.powerObj`, `Papers.arxiv_2106_04969.infoObj`:
  single-letter power and mutual-information objectives.

## Source correspondence

- Section 1 (`\label{sect:intro}`, equations `\ref{ar_1}`–`\ref{ar_4}`, state form,
  `\ref{AR}`, `\ref{MA}`) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.
- Section 2 (`\label{sec:th}`, equations `\ref{Q_1_11_s1}`, `\ref{i_error_s1}`, `\ref{DRE_TV}`,
  `\ref{DRE}`, `\ref{DRE_TI_gae}`, `\ref{notation}`, Definition 2.1,
  Definition `\ref{def:det-stab}`).

## Formalization Notes

None in the core definitions of this file.
-/

@[expose] public section

namespace Papers.arxiv_2106_04969

/-! ### 1. Deterministic ARMA$(a,c)$ noise and state-space equivalence -/

section ARMAStateSpace

/-- Initial state $S_0 = (c V_{-1} - a W_{-1}) / (c - a)$ converting an $\mathrm{ARMA}(a,c)$
recursion into first-order state-space form (for $c \neq a$). -/
noncomputable def armaInitState (a c v₀ w₀ : ℝ) : ℝ :=
  (c * v₀ - a * w₀) / (c - a)

/-- Definitional unfolding of `armaInitState`. -/
theorem armaInitState_def (a c v₀ w₀ : ℝ) :
    armaInitState a c v₀ w₀ = (c * v₀ - a * w₀) / (c - a) := rfl

/-- Evaluation of `armaInitState`. -/
@[simp, grind =]
theorem armaInitState_apply (a c v₀ w₀ : ℝ) :
    armaInitState a c v₀ w₀ = (c * v₀ - a * w₀) / (c - a) := rfl

/-- Deterministic state trajectory $S_0 = s$, $S_{k+1} = c S_k + W_k$. -/
def armaStateSeq (s c : ℝ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => c * armaStateSeq s c W k + W k

/-- Base case $S_0 = s$ of `armaStateSeq`. -/
@[simp, grind =]
theorem armaStateSeq_zero (s c : ℝ) (W : ℕ → ℝ) : armaStateSeq s c W 0 = s := rfl

/-- Step equation $S_{k+1} = c S_k + W_k$ of `armaStateSeq`. -/
@[simp, grind =]
theorem armaStateSeq_succ (s c : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    armaStateSeq s c W (k + 1) = c * armaStateSeq s c W k + W k := rfl

/-- Deterministic noise realization $V_k = (c - a) S_k + W_k$ from `armaStateSeq`. -/
def armaNoiseSeq (a c s : ℝ) (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c - a) * armaStateSeq s c W k + W k

/-- Definitional unfolding of `armaNoiseSeq`. -/
theorem armaNoiseSeq_def (a c s : ℝ) (W : ℕ → ℝ) :
    armaNoiseSeq a c s W = fun k ↦ (c - a) * armaStateSeq s c W k + W k := rfl

/-- Coordinate evaluation of `armaNoiseSeq`. -/
@[simp, grind =]
theorem armaNoiseSeq_apply (a c s : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    armaNoiseSeq a c s W k = (c - a) * armaStateSeq s c W k + W k := rfl

/-- Initial step $V_0 = c V_{-1} + W_0 - a W_{-1}$ for the state-space realization starting at
`armaInitState a c v₀ w₀` when $c \neq a$. -/
theorem armaNoiseSeq_zero_eq {a c : ℝ} (hcne : c ≠ a) (v₀ w₀ : ℝ) (W : ℕ → ℝ) :
    armaNoiseSeq a c (armaInitState a c v₀ w₀) W 0 = c * v₀ + W 0 - a * w₀ := by
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hcne
  simp only [armaNoiseSeq_apply, armaStateSeq_zero, armaInitState_apply]
  field_simp [hca]
  ring

/-- Recurrence step $V_{k+1} = c V_k + W_{k+1} - a W_k$ for `armaNoiseSeq`. -/
theorem armaNoiseSeq_succ_eq (a c s : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    armaNoiseSeq a c s W (k + 1) =
      c * armaNoiseSeq a c s W k + W (k + 1) - a * W k := by
  simp only [armaNoiseSeq_apply, armaStateSeq_succ]
  ring

/-- Equivalence between the $\mathrm{ARMA}(a,c)$ recurrence and its state-space realization when
$c \neq a$. -/
theorem armaNoiseSeq_eq_iff_arma_recurrence {a c : ℝ} (hcne : c ≠ a) (v₀ w₀ : ℝ)
    (W V : ℕ → ℝ) :
    (∀ k, V k = armaNoiseSeq a c (armaInitState a c v₀ w₀) W k) ↔
      (V 0 = c * v₀ + W 0 - a * w₀ ∧
        ∀ k, V (k + 1) = c * V k + W (k + 1) - a * W k) := by
  refine ⟨fun hV ↦ ⟨?_, fun k ↦ ?_⟩, fun ⟨h0, hstep⟩ k ↦ ?_⟩
  · rw [hV 0, armaNoiseSeq_zero_eq hcne]
  · rw [hV (k + 1), hV k, armaNoiseSeq_succ_eq]
  · induction k with
    | zero => rw [h0, armaNoiseSeq_zero_eq hcne]
    | succ k ih => rw [hstep k, ih, armaNoiseSeq_succ_eq]

end ARMAStateSpace

/-! ### 2. Kalman-filter, Riccati, and control-theoretic operators -/

section KalmanRiccatiDefs

/-- Innovation variance $(\Lambda + c - a)^2 K + K_Z + K_W$ of the scalar Kalman step. -/
def innovVar (a c kW K lam kZ : ℝ) : ℝ :=
  (lam + c - a) ^ 2 * K + kZ + kW

/-- Definitional unfolding of `innovVar`. -/
theorem innovVar_def (a c kW K lam kZ : ℝ) :
    innovVar a c kW K lam kZ = (lam + c - a) ^ 2 * K + kZ + kW := rfl

/-- Evaluation of `innovVar`. -/
@[simp, grind =]
theorem innovVar_apply (a c kW K lam kZ : ℝ) :
    innovVar a c kW K lam kZ = (lam + c - a) ^ 2 * K + kZ + kW := rfl

/-- Scalar Kalman filter gain
$M(K, \Lambda, K_Z) = (K_W + c K (\Lambda + c - a)) / (K_Z + K_W + (\Lambda + c - a)^2 K)$. -/
noncomputable def kalmanGain (a c kW K lam kZ : ℝ) : ℝ :=
  (kW + c * K * (lam + c - a)) / innovVar a c kW K lam kZ

/-- Definitional unfolding of `kalmanGain`. -/
theorem kalmanGain_def (a c kW K lam kZ : ℝ) :
    kalmanGain a c kW K lam kZ =
      (kW + c * K * (lam + c - a)) / innovVar a c kW K lam kZ := rfl

/-- Evaluation of `kalmanGain`. -/
@[simp, grind =]
theorem kalmanGain_apply (a c kW K lam kZ : ℝ) :
    kalmanGain a c kW K lam kZ =
      (kW + c * K * (lam + c - a)) / innovVar a c kW K lam kZ := rfl

/-- Error-dynamics coefficient $F(K, \Lambda, K_Z) = c - M(K, \Lambda, K_Z) (\Lambda + c - a)$. -/
noncomputable def errCoeff (a c kW K lam kZ : ℝ) : ℝ :=
  c - kalmanGain a c kW K lam kZ * (lam + c - a)

/-- Definitional unfolding of `errCoeff`. -/
theorem errCoeff_def (a c kW K lam kZ : ℝ) :
    errCoeff a c kW K lam kZ = c - kalmanGain a c kW K lam kZ * (lam + c - a) := rfl

/-- Evaluation of `errCoeff`. -/
@[simp, grind =]
theorem errCoeff_apply (a c kW K lam kZ : ℝ) :
    errCoeff a c kW K lam kZ = c - kalmanGain a c kW K lam kZ * (lam + c - a) := rfl

/-- One-step scalar difference Riccati operator $f(K, \Lambda, K_Z)$. -/
noncomputable def dreStep (a c kW K lam kZ : ℝ) : ℝ :=
  c ^ 2 * K + kW - (kW + c * K * (lam + c - a)) ^ 2 / innovVar a c kW K lam kZ

/-- Definitional unfolding of `dreStep`. -/
theorem dreStep_def (a c kW K lam kZ : ℝ) :
    dreStep a c kW K lam kZ =
      c ^ 2 * K + kW - (kW + c * K * (lam + c - a)) ^ 2 / innovVar a c kW K lam kZ := rfl

/-- Evaluation of `dreStep`. -/
@[simp, grind =]
theorem dreStep_apply (a c kW K lam kZ : ℝ) :
    dreStep a c kW K lam kZ =
      c ^ 2 * K + kW - (kW + c * K * (lam + c - a)) ^ 2 / innovVar a c kW K lam kZ := rfl

/-- Time-varying difference Riccati recursion $K_0 = K_{\mathrm{init}}$,
$K_{k+1} = \mathrm{dreStep}(K_k, \Lambda_k, K_{Z,k})$. -/
noncomputable def dreSeq (a c kW K₀ : ℝ) (lamSeq kZSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => K₀
  | k + 1 => dreStep a c kW (dreSeq a c kW K₀ lamSeq kZSeq k) (lamSeq k) (kZSeq k)

/-- Base step of `dreSeq`. -/
@[simp, grind =]
theorem dreSeq_zero (a c kW K₀ : ℝ) (lamSeq kZSeq : ℕ → ℝ) :
    dreSeq a c kW K₀ lamSeq kZSeq 0 = K₀ := rfl

/-- Inductive step of `dreSeq`. -/
@[simp, grind =]
theorem dreSeq_succ (a c kW K₀ : ℝ) (lamSeq kZSeq : ℕ → ℝ) (k : ℕ) :
    dreSeq a c kW K₀ lamSeq kZSeq (k + 1) =
      dreStep a c kW (dreSeq a c kW K₀ lamSeq kZSeq k) (lamSeq k) (kZSeq k) := rfl

/-- Time-invariant difference Riccati sequence $K_k^o$ with initial condition $K_0^o = K_0$. -/
noncomputable def tiDreSeq (a c kW K₀ lam kZ : ℝ) : ℕ → ℝ :=
  dreSeq a c kW K₀ (fun _ ↦ lam) (fun _ ↦ kZ)

/-- Definitional unfolding of `tiDreSeq`. -/
theorem tiDreSeq_def (a c kW K₀ lam kZ : ℝ) :
    tiDreSeq a c kW K₀ lam kZ = dreSeq a c kW K₀ (fun _ ↦ lam) (fun _ ↦ kZ) := rfl

/-- Base step of `tiDreSeq`. -/
@[simp, grind =]
theorem tiDreSeq_zero (a c kW K₀ lam kZ : ℝ) :
    tiDreSeq a c kW K₀ lam kZ 0 = K₀ := rfl

/-- Inductive step of `tiDreSeq`. -/
@[simp, grind =]
theorem tiDreSeq_succ (a c kW K₀ lam kZ : ℝ) (k : ℕ) :
    tiDreSeq a c kW K₀ lam kZ (k + 1) =
      dreStep a c kW (tiDreSeq a c kW K₀ lam kZ k) lam kZ := rfl

/-- Observation coefficient $C = \Lambda + c - a$. -/
def obsMatrixC (a c lam : ℝ) : ℝ := lam + c - a

/-- Definitional unfolding of `obsMatrixC`. -/
theorem obsMatrixC_def (a c lam : ℝ) : obsMatrixC a c lam = lam + c - a := rfl

/-- Evaluation of `obsMatrixC`. -/
@[simp, grind =]
theorem obsMatrixC_apply (a c lam : ℝ) : obsMatrixC a c lam = lam + c - a := rfl

/-- Effective noise variance $R = K_Z + K_W$. -/
def ctrlR (kW kZ : ℝ) : ℝ := kZ + kW

/-- Definitional unfolding of `ctrlR`. -/
theorem ctrlR_def (kW kZ : ℝ) : ctrlR kW kZ = kZ + kW := rfl

/-- Evaluation of `ctrlR`. -/
@[simp, grind =]
theorem ctrlR_apply (kW kZ : ℝ) : ctrlR kW kZ = kZ + kW := rfl

/-- Control input weight $B = 1 - K_W (K_Z + K_W)^{-1}$. -/
noncomputable def ctrlB (kW kZ : ℝ) : ℝ := 1 - kW / ctrlR kW kZ

/-- Definitional unfolding of `ctrlB`. -/
theorem ctrlB_def (kW kZ : ℝ) : ctrlB kW kZ = 1 - kW / ctrlR kW kZ := rfl

/-- Evaluation of `ctrlB`. -/
@[simp, grind =]
theorem ctrlB_apply (kW kZ : ℝ) : ctrlB kW kZ = 1 - kW / ctrlR kW kZ := rfl

/-- Reduced system transition coefficient $A^* = c - K_W R^{-1} C$. -/
noncomputable def ctrlAStar (a c kW lam kZ : ℝ) : ℝ :=
  c - kW / ctrlR kW kZ * obsMatrixC a c lam

/-- Definitional unfolding of `ctrlAStar`. -/
theorem ctrlAStar_def (a c kW lam kZ : ℝ) :
    ctrlAStar a c kW lam kZ = c - kW / ctrlR kW kZ * obsMatrixC a c lam := rfl

/-- Evaluation of `ctrlAStar`. -/
@[simp, grind =]
theorem ctrlAStar_apply (a c kW lam kZ : ℝ) :
    ctrlAStar a c kW lam kZ = c - kW / ctrlR kW kZ * obsMatrixC a c lam := rfl

/-- Square-root control coupling $B^{*,1/2} = \sqrt{K_W B}$. -/
noncomputable def ctrlBStarHalf (kW kZ : ℝ) : ℝ := √(kW * ctrlB kW kZ)

/-- Definitional unfolding of `ctrlBStarHalf`. -/
theorem ctrlBStarHalf_def (kW kZ : ℝ) :
    ctrlBStarHalf kW kZ = √(kW * ctrlB kW kZ) := rfl

/-- Evaluation of `ctrlBStarHalf`. -/
@[simp, grind =]
theorem ctrlBStarHalf_apply (kW kZ : ℝ) :
    ctrlBStarHalf kW kZ = √(kW * ctrlB kW kZ) := rfl

/-- A nonnegative real number $K \ge 0$ is a solution to the generalized algebraic Riccati
equation (ARE). -/
def isARESol (a c kW lam kZ K : ℝ) : Prop :=
  0 ≤ K ∧ dreStep a c kW K lam kZ = K

/-- Definitional unfolding of `isARESol`. -/
@[simp, grind =]
theorem isARESol_iff (a c kW lam kZ K : ℝ) :
    isARESol a c kW lam kZ K ↔ 0 ≤ K ∧ dreStep a c kW K lam kZ = K := Iff.rfl

/-- A nonnegative ARE solution $K \ge 0$ is stabilizing if $|F(K, \Lambda, K_Z)| < 1$. -/
def isStabilizingARE (a c kW lam kZ K : ℝ) : Prop :=
  isARESol a c kW lam kZ K ∧ |errCoeff a c kW K lam kZ| < 1

/-- Definitional unfolding of `isStabilizingARE`. -/
@[simp, grind =]
theorem isStabilizingARE_iff (a c kW lam kZ K : ℝ) :
    isStabilizingARE a c kW lam kZ K ↔
      isARESol a c kW lam kZ K ∧ |errCoeff a c kW K lam kZ| < 1 := Iff.rfl

/-- Detectability of the pair $\{A, C\} = \{c, \Lambda + c - a\}$. -/
def IsDetectable (a c lam : ℝ) : Prop :=
  ∃ G : ℝ, |c - G * obsMatrixC a c lam| < 1

/-- Definitional unfolding of `IsDetectable`. -/
theorem isDetectable_def (a c lam : ℝ) :
    IsDetectable a c lam = ∃ G : ℝ, |c - G * obsMatrixC a c lam| < 1 := rfl

/-- Unit-circle controllability of the pair $\{A^*, B^{*,1/2}\}$. -/
def IsUnitCircleControllable (a c kW lam kZ : ℝ) : Prop :=
  ∃ G : ℝ, |ctrlAStar a c kW lam kZ - ctrlBStarHalf kW kZ * G| ≠ 1

/-- Definitional unfolding of `IsUnitCircleControllable`. -/
theorem isUnitCircleControllable_def (a c kW lam kZ : ℝ) :
    IsUnitCircleControllable a c kW lam kZ =
      ∃ G : ℝ, |ctrlAStar a c kW lam kZ - ctrlBStarHalf kW kZ * G| ≠ 1 := rfl

/-- Stabilizability of the pair $\{A^*, B^{*,1/2}\}$. -/
def IsStabilizable (a c kW lam kZ : ℝ) : Prop :=
  ∃ G : ℝ, |ctrlAStar a c kW lam kZ - ctrlBStarHalf kW kZ * G| < 1

/-- Definitional unfolding of `IsStabilizable`. -/
theorem isStabilizable_def (a c kW lam kZ : ℝ) :
    IsStabilizable a c kW lam kZ =
      ∃ G : ℝ, |ctrlAStar a c kW lam kZ - ctrlBStarHalf kW kZ * G| < 1 := rfl

/-- Single-stage channel input power $\Lambda^2 K + K_Z$. -/
def powerObj (lam kZ K : ℝ) : ℝ := lam ^ 2 * K + kZ

/-- Definitional unfolding of `powerObj`. -/
theorem powerObj_def (lam kZ K : ℝ) : powerObj lam kZ K = lam ^ 2 * K + kZ := rfl

/-- Evaluation of `powerObj`. -/
@[simp, grind =]
theorem powerObj_apply (lam kZ K : ℝ) : powerObj lam kZ K = lam ^ 2 * K + kZ := rfl

/-- Single-stage directed information term
$\frac{1}{2} \log\bigl(((\Lambda + c - a)^2 K + K_Z + K_W) / K_W\bigr)$. -/
noncomputable def infoObj (a c kW lam kZ K : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (innovVar a c kW K lam kZ / kW)

/-- Definitional unfolding of `infoObj`. -/
theorem infoObj_def (a c kW lam kZ K : ℝ) :
    infoObj a c kW lam kZ K = (1 / 2 : ℝ) * Real.log (innovVar a c kW K lam kZ / kW) := rfl

/-- Evaluation of `infoObj`. -/
@[simp, grind =]
theorem infoObj_apply (a c kW lam kZ K : ℝ) :
    infoObj a c kW lam kZ K = (1 / 2 : ℝ) * Real.log (innovVar a c kW K lam kZ / kW) := rfl

end KalmanRiccatiDefs

/-! ### 3. Core Riccati identities, monotonicity, and stability characterizations -/

section KalmanRiccatiAlgebra

/-- Lower bound `kW ≤ innovVar a c kW K lam kZ` when `0 ≤ K` and `0 ≤ kZ`. -/
theorem kW_le_innovVar {a c kW K lam kZ : ℝ} (hK : 0 ≤ K) (hkZ : 0 ≤ kZ) :
    kW ≤ innovVar a c kW K lam kZ := by
  have hsq : 0 ≤ (lam + c - a) ^ 2 * K := mul_nonneg (sq_nonneg _) hK
  simp only [innovVar_apply]
  linarith

/-- Strict positivity of `innovVar` when `0 < kW`, `0 ≤ K`, and `0 ≤ kZ`. -/
theorem innovVar_pos {a c kW K lam kZ : ℝ} (hkW : 0 < kW) (hK : 0 ≤ K) (hkZ : 0 ≤ kZ) :
    0 < innovVar a c kW K lam kZ :=
  lt_of_lt_of_le hkW (kW_le_innovVar hK hkZ)

/-- Strict positivity of `ctrlR kW kZ` when `0 < kW` and `0 ≤ kZ`. -/
theorem ctrlR_pos {kW kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) : 0 < ctrlR kW kZ := by
  simp only [ctrlR_apply]
  linarith

/-- Simplified ratio formula $B = K_Z / (K_Z + K_W)$ when $K_Z + K_W \neq 0$. -/
theorem ctrlB_eq_div {kW kZ : ℝ} (hR : ctrlR kW kZ ≠ 0) :
    ctrlB kW kZ = kZ / ctrlR kW kZ := by
  simp only [ctrlB_apply, ctrlR_apply] at hR ⊢
  field_simp [hR]
  ring

/-- Nonnegativity of `infoObj` when `0 < kW`, `0 ≤ K`, and `0 ≤ kZ`. -/
theorem infoObj_nonneg {a c kW lam kZ K : ℝ} (hkW : 0 < kW) (hK : 0 ≤ K) (hkZ : 0 ≤ kZ) :
    0 ≤ infoObj a c kW lam kZ K := by
  have hge : 1 ≤ innovVar a c kW K lam kZ / kW :=
    (one_le_div hkW).mpr (kW_le_innovVar hK hkZ)
  simp only [infoObj_apply]
  exact mul_nonneg (by positivity) (Real.log_nonneg hge)

/-- Joseph-stabilized quadratic form of `dreStep`:
$\mathrm{dreStep}(K) = F(K)^2 K + M(K)^2 K_Z + (1 - M(K))^2 K_W$. -/
theorem dreStep_eq_joseph {a c kW K lam kZ : ℝ} (hI : innovVar a c kW K lam kZ ≠ 0) :
    dreStep a c kW K lam kZ =
      errCoeff a c kW K lam kZ ^ 2 * K +
        kalmanGain a c kW K lam kZ ^ 2 * kZ +
        (1 - kalmanGain a c kW K lam kZ) ^ 2 * kW := by
  simp only [dreStep_apply, errCoeff_apply, kalmanGain_apply]
  field_simp [hI]
  simp only [innovVar_apply]
  ring

/-- Nonnegativity of `dreStep` when `0 < kW`, `0 ≤ K`, and `0 ≤ kZ`. -/
theorem dreStep_nonneg {a c kW K lam kZ : ℝ} (hkW : 0 < kW) (hK : 0 ≤ K) (hkZ : 0 ≤ kZ) :
    0 ≤ dreStep a c kW K lam kZ := by
  have hI : innovVar a c kW K lam kZ ≠ 0 := (innovVar_pos hkW hK hkZ).ne'
  rw [dreStep_eq_joseph hI]
  positivity

/-- Nonnegativity along the time-varying DRE recursion `dreSeq`. -/
theorem dreSeq_nonneg {a c kW K₀ : ℝ} {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW) (hK₀ : 0 ≤ K₀)
    (hkZ : ∀ k, 0 ≤ kZSeq k) (k : ℕ) : 0 ≤ dreSeq a c kW K₀ lamSeq kZSeq k := by
  induction k with
  | zero => simpa only [dreSeq_zero] using hK₀
  | succ k ih =>
      rw [dreSeq_succ]
      exact dreStep_nonneg hkW ih (hkZ k)

/-- Nonnegativity along the time-invariant DRE recursion `tiDreSeq`. -/
theorem tiDreSeq_nonneg {a c kW K₀ lam kZ : ℝ} (hkW : 0 < kW) (hK₀ : 0 ≤ K₀) (hkZ : 0 ≤ kZ)
    (k : ℕ) : 0 ≤ tiDreSeq a c kW K₀ lam kZ k := by
  rw [tiDreSeq_def]
  exact dreSeq_nonneg hkW hK₀ (fun _ ↦ hkZ) k

/-- Upper bound `dreStep K ≤ c ^ 2 * K + kW` when `0 < kW`, `0 ≤ K`, and `0 ≤ kZ`. -/
theorem dreStep_le_linear {a c kW K lam kZ : ℝ} (hkW : 0 < kW) (hK : 0 ≤ K) (hkZ : 0 ≤ kZ) :
    dreStep a c kW K lam kZ ≤ c ^ 2 * K + kW := by
  have hI : 0 < innovVar a c kW K lam kZ := innovVar_pos hkW hK hkZ
  have hq : 0 ≤ (kW + c * K * (lam + c - a)) ^ 2 / innovVar a c kW K lam kZ := by positivity
  simp only [dreStep_apply]
  linarith

/-- Control-reduced expression $F(K) = R A^* / (R + C^2 K)$ for `errCoeff`. -/
theorem errCoeff_eq_ctrl {a c kW K lam kZ : ℝ} (hR : ctrlR kW kZ ≠ 0)
    (hI : innovVar a c kW K lam kZ ≠ 0) :
    errCoeff a c kW K lam kZ =
      ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW K lam kZ := by
  simp only [errCoeff_apply, kalmanGain_apply, ctrlAStar_apply]
  field_simp [hR, hI]
  simp only [ctrlR_apply, obsMatrixC_apply, innovVar_apply]
  ring

/-- Control-reduced expression $f(K) = (A^*)^2 R K / (R + C^2 K) + K_W K_Z / R$ for `dreStep`. -/
theorem dreStep_eq_reduced {a c kW K lam kZ : ℝ} (hR : ctrlR kW kZ ≠ 0)
    (hI : innovVar a c kW K lam kZ ≠ 0) :
    dreStep a c kW K lam kZ =
      ctrlAStar a c kW lam kZ ^ 2 * ctrlR kW kZ * K / innovVar a c kW K lam kZ +
        kW * kZ / ctrlR kW kZ := by
  simp only [dreStep_apply, ctrlAStar_apply]
  field_simp [hR, hI]
  simp only [ctrlR_apply, obsMatrixC_apply, innovVar_apply]
  ring

/-- Exact two-point Riccati difference identity $f(K_1) - f(K_2) = F(K_1) F(K_2) (K_1 - K_2)$. -/
theorem dreStep_sub_dreStep {a c kW K₁ K₂ lam kZ : ℝ} (hR : ctrlR kW kZ ≠ 0)
    (hI₁ : innovVar a c kW K₁ lam kZ ≠ 0) (hI₂ : innovVar a c kW K₂ lam kZ ≠ 0) :
    dreStep a c kW K₁ lam kZ - dreStep a c kW K₂ lam kZ =
      errCoeff a c kW K₁ lam kZ * errCoeff a c kW K₂ lam kZ * (K₁ - K₂) := by
  rw [dreStep_eq_reduced hR hI₁, dreStep_eq_reduced hR hI₂, errCoeff_eq_ctrl hR hI₁,
    errCoeff_eq_ctrl hR hI₂]
  field_simp [hI₁, hI₂, hR]
  simp only [innovVar_apply, ctrlR_apply]
  ring

/-- Monotonicity of `dreStep` in the covariance argument on $[0, \infty)$. -/
theorem dreStep_mono {a c kW lam kZ K₁ K₂ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) (hK₁ : 0 ≤ K₁)
    (h12 : K₁ ≤ K₂) : dreStep a c kW K₁ lam kZ ≤ dreStep a c kW K₂ lam kZ := by
  have hK₂ : 0 ≤ K₂ := hK₁.trans h12
  have hR : ctrlR kW kZ ≠ 0 := (ctrlR_pos hkW hkZ).ne'
  have hI₁ : 0 < innovVar a c kW K₁ lam kZ := innovVar_pos hkW hK₁ hkZ
  have hI₂ : 0 < innovVar a c kW K₂ lam kZ := innovVar_pos hkW hK₂ hkZ
  have hdiff := dreStep_sub_dreStep (a := a) (c := c) (kW := kW) (K₁ := K₂) (K₂ := K₁)
    (lam := lam) (kZ := kZ) hR hI₂.ne' hI₁.ne'
  rw [errCoeff_eq_ctrl hR hI₂.ne', errCoeff_eq_ctrl hR hI₁.ne'] at hdiff
  have hprod : 0 ≤ (ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW K₂ lam kZ) *
      (ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW K₁ lam kZ) := by
    have hnum : (ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW K₂ lam kZ) *
        (ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW K₁ lam kZ) =
        (ctrlR kW kZ * ctrlAStar a c kW lam kZ) ^ 2 /
          (innovVar a c kW K₂ lam kZ * innovVar a c kW K₁ lam kZ) := by ring
    rw [hnum]
    positivity
  linarith [mul_nonneg hprod (sub_nonneg.mpr h12)]

/-- Monotonicity of `tiDreSeq` starting from `K₀ = 0`: $K_k^o \le K_{k+1}^o$. -/
theorem tiDreSeq_zero_mono {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) (k : ℕ) :
    tiDreSeq a c kW 0 lam kZ k ≤ tiDreSeq a c kW 0 lam kZ (k + 1) := by
  induction k with
  | zero =>
      rw [tiDreSeq_zero, tiDreSeq_succ, tiDreSeq_zero]
      exact dreStep_nonneg hkW le_rfl hkZ
  | succ k ih =>
      rw [tiDreSeq_succ, tiDreSeq_succ]
      exact dreStep_mono hkW hkZ (tiDreSeq_nonneg hkW le_rfl hkZ k) ih

/-- Characterization of detectability of $\{c, \Lambda + c - a\}$: either $\Lambda + c - a \neq 0$
or $|c| < 1$. -/
theorem isDetectable_iff {a c lam : ℝ} :
    IsDetectable a c lam ↔ obsMatrixC a c lam ≠ 0 ∨ |c| < 1 := by
  rw [isDetectable_def]
  constructor
  · rintro ⟨G, hG⟩
    by_cases hC : obsMatrixC a c lam = 0
    · right
      rw [hC, mul_zero, sub_zero] at hG
      exact hG
    · exact Or.inl hC
  · rintro (hC | hc)
    · refine ⟨c / obsMatrixC a c lam, ?_⟩
      rw [div_mul_cancel₀ _ hC, sub_self, abs_zero]
      exact zero_lt_one
    · exact ⟨0, by simpa using hc⟩

/-- Characterization of unit-circle controllability of $\{A^*, B^{*,1/2}\}$: either $0 < K_Z$ or
$|\Lambda - a| \neq 1$. -/
theorem isUnitCircleControllable_iff {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) :
    IsUnitCircleControllable a c kW lam kZ ↔ 0 < kZ ∨ |lam - a| ≠ 1 := by
  rw [isUnitCircleControllable_def]
  have hR : 0 < ctrlR kW kZ := ctrlR_pos hkW hkZ
  have hB : ctrlBStarHalf kW kZ = √(kW * kZ / ctrlR kW kZ) := by
    rw [ctrlBStarHalf_apply, ctrlB_eq_div hR.ne', mul_div_assoc']
  rcases hkZ.eq_or_lt with rfl | hpos
  · have hB0 : ctrlBStarHalf kW 0 = 0 := by
      rw [hB, mul_zero, zero_div, Real.sqrt_zero]
    have hA : ctrlAStar a c kW lam 0 = a - lam := by
      simp only [ctrlAStar_apply, ctrlR_apply, obsMatrixC_apply, zero_add, div_self hkW.ne',
        one_mul]
      ring
    rw [hB0, hA]
    simp [abs_sub_comm]
  · have hBpos : 0 < ctrlBStarHalf kW kZ := by
      rw [hB]
      exact Real.sqrt_pos.mpr (div_pos (mul_pos hkW hpos) hR)
    constructor
    · intro _; exact Or.inl hpos
    · intro _
      refine ⟨ctrlAStar a c kW lam kZ / ctrlBStarHalf kW kZ, ?_⟩
      rw [mul_div_cancel₀ _ hBpos.ne', sub_self, abs_zero]
      exact zero_ne_one

/-- Characterization of stabilizability of $\{A^*, B^{*,1/2}\}$: either $0 < K_Z$ or
$|\Lambda - a| < 1$. -/
theorem isStabilizable_iff {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) :
    IsStabilizable a c kW lam kZ ↔ 0 < kZ ∨ |lam - a| < 1 := by
  rw [isStabilizable_def]
  have hR : 0 < ctrlR kW kZ := ctrlR_pos hkW hkZ
  have hB : ctrlBStarHalf kW kZ = √(kW * kZ / ctrlR kW kZ) := by
    rw [ctrlBStarHalf_apply, ctrlB_eq_div hR.ne', mul_div_assoc']
  rcases hkZ.eq_or_lt with rfl | hpos
  · have hB0 : ctrlBStarHalf kW 0 = 0 := by
      rw [hB, mul_zero, zero_div, Real.sqrt_zero]
    have hA : ctrlAStar a c kW lam 0 = a - lam := by
      simp only [ctrlAStar_apply, ctrlR_apply, obsMatrixC_apply, zero_add, div_self hkW.ne',
        one_mul]
      ring
    rw [hB0, hA]
    simp [abs_sub_comm]
  · have hBpos : 0 < ctrlBStarHalf kW kZ := by
      rw [hB]
      exact Real.sqrt_pos.mpr (div_pos (mul_pos hkW hpos) hR)
    constructor
    · intro _; exact Or.inl hpos
    · intro _
      refine ⟨ctrlAStar a c kW lam kZ / ctrlBStarHalf kW kZ, ?_⟩
      rw [mul_div_cancel₀ _ hBpos.ne', sub_self, abs_zero]
      exact zero_lt_one

/-- Stabilizability implies unit-circle controllability. -/
theorem IsStabilizable.isUnitCircleControllable {a c kW lam kZ : ℝ}
    (hstab : IsStabilizable a c kW lam kZ) :
    IsUnitCircleControllable a c kW lam kZ := by
  obtain ⟨G, hG⟩ := hstab
  exact ⟨G, hG.ne⟩

/-- Evaluation of `dreStep` at $K = 0$. -/
theorem dreStep_zero_eq {a c kW lam kZ : ℝ} (hR : ctrlR kW kZ ≠ 0) :
    dreStep a c kW 0 lam kZ = kW * kZ / ctrlR kW kZ := by
  simp only [dreStep_apply, innovVar_apply, ctrlR_apply] at hR ⊢
  field_simp [hR]
  ring

/-- At $K = 0$ and $K_Z = 0$ with $0 < K_W$, the error coefficient equals $a - \Lambda$. -/
theorem errCoeff_zero_kZ_zero {a c kW lam : ℝ} (hkW : 0 < kW) :
    errCoeff a c kW 0 lam 0 = a - lam := by
  simp only [errCoeff_apply, kalmanGain_apply, innovVar_apply]
  field_simp [hkW.ne']
  ring

/-- Polynomial form of the algebraic Riccati fixed-point equation `dreStep K = K` whenever
`innovVar K ≠ 0`. -/
theorem are_poly_equiv {a c kW K lam kZ : ℝ} (hI : innovVar a c kW K lam kZ ≠ 0) :
    dreStep a c kW K lam kZ = K ↔
      obsMatrixC a c lam ^ 2 * K ^ 2 -
          (kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * kZ) * K - kW * kZ = 0 := by
  have hpoly :
      (c ^ 2 * K + kW) * innovVar a c kW K lam kZ -
          (kW + c * K * (lam + c - a)) ^ 2 - K * innovVar a c kW K lam kZ =
        -(obsMatrixC a c lam ^ 2 * K ^ 2 -
            (kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * kZ) * K - kW * kZ) := by
    simp only [innovVar_apply, obsMatrixC_apply]
    ring
  rw [dreStep_apply, sub_eq_iff_eq_add, eq_comm, add_comm]
  constructor
  · intro h
    have h1 := congrArg (· * innovVar a c kW K lam kZ) h
    rw [add_mul, div_mul_cancel₀ _ hI] at h1
    linarith [hpoly]
  · intro h
    have h0 : (c ^ 2 * K + kW) * innovVar a c kW K lam kZ -
        (kW + c * K * (lam + c - a)) ^ 2 - K * innovVar a c kW K lam kZ = 0 := by
      rw [hpoly, h, neg_zero]
    field_simp [hI]
    linarith

/-- Polynomial characterization of `isARESol` when `0 < kW` and `0 ≤ kZ`. -/
theorem isARESol_iff_poly {a c kW lam kZ K : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) :
    isARESol a c kW lam kZ K ↔
      0 ≤ K ∧
        obsMatrixC a c lam ^ 2 * K ^ 2 -
            (kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * kZ) * K - kW * kZ = 0 := by
  rw [isARESol_iff]
  constructor
  · rintro ⟨hK, hfix⟩
    exact ⟨hK, (are_poly_equiv (innovVar_pos hkW hK hkZ).ne').mp hfix⟩
  · rintro ⟨hK, hpoly⟩
    exact ⟨hK, (are_poly_equiv (innovVar_pos hkW hK hkZ).ne').mpr hpoly⟩

/-- Any strictly positive ARE solution with $K_Z > 0$ and $K_W > 0$ is automatically stabilizing. -/
theorem abs_errCoeff_lt_one_of_isARESol_of_pos {a c kW lam kZ K : ℝ}
    (hkW : 0 < kW) (hkZ : 0 < kZ) (hK : 0 < K) (hARE : isARESol a c kW lam kZ K) :
    |errCoeff a c kW K lam kZ| < 1 := by
  have hI : 0 < innovVar a c kW K lam kZ := innovVar_pos hkW hK.le hkZ.le
  have hj := dreStep_eq_joseph (a := a) (c := c) (kW := kW) (K := K) (lam := lam) (kZ := kZ) hI.ne'
  rw [hARE.2] at hj
  set M := kalmanGain a c kW K lam kZ
  set F := errCoeff a c kW K lam kZ
  have hpos : 0 < M ^ 2 * kZ + (1 - M) ^ 2 * kW := by
    by_cases hM : M = 0
    · simp [hM, hkW]
    · have h1 : 0 < M ^ 2 * kZ := mul_pos (sq_pos_iff.mpr hM) hkZ
      have h2 : 0 ≤ (1 - M) ^ 2 * kW := by positivity
      linarith
  have hF2 : F ^ 2 < 1 := by
    have hmul : (1 - F ^ 2) * K = M ^ 2 * kZ + (1 - M) ^ 2 * kW := by linarith
    have hdiff : 0 < (1 - F ^ 2) * K := hmul.symm ▸ hpos
    have : 0 < 1 - F ^ 2 := pos_of_mul_pos_left hdiff hK.le
    linarith
  have hsq : |F| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hF2
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

/-- Any strictly positive ARE solution under detectability and $K_Z \ge 0$ is stabilizing. -/
theorem abs_errCoeff_lt_one_of_isARESol_of_pos_of_isDetectable {a c kW lam kZ K : ℝ}
    (hkW : 0 < kW) (hkZ : 0 ≤ kZ) (hK : 0 < K) (hdet : IsDetectable a c lam)
    (hARE : isARESol a c kW lam kZ K) :
    |errCoeff a c kW K lam kZ| < 1 := by
  rcases hkZ.eq_or_lt with rfl | hkZ_pos
  · have hI : 0 < innovVar a c kW K lam 0 := innovVar_pos hkW hK.le le_rfl
    have hj := dreStep_eq_joseph (a := a) (c := c) (kW := kW) (K := K) (lam := lam) (kZ := 0)
      hI.ne'
    rw [hARE.2] at hj
    set M := kalmanGain a c kW K lam 0
    set F := errCoeff a c kW K lam 0
    have hnonneg : 0 ≤ (1 - M) ^ 2 * kW := by positivity
    have hF_le : F ^ 2 ≤ 1 := by
      have hmul : (1 - F ^ 2) * K = (1 - M) ^ 2 * kW := by linarith
      have : 0 ≤ 1 - F ^ 2 := nonneg_of_mul_nonneg_left (hmul.symm ▸ hnonneg) hK
      linarith
    rcases hF_le.eq_or_lt with hF1 | hFlt
    · exfalso
      have hmul : (1 - F ^ 2) * K = (1 - M) ^ 2 * kW := by linarith
      rw [hF1, sub_self, zero_mul] at hmul
      have hM1 : M = 1 := by
        have hsq : (1 - M) ^ 2 = 0 := (mul_eq_zero.mp hmul.symm).resolve_right hkW.ne'
        linarith [sq_eq_zero_iff.mp hsq]
      have hC_num : M = (kW + c * K * obsMatrixC a c lam) / innovVar a c kW K lam 0 := rfl
      rw [hM1] at hC_num
      have hM_eq : innovVar a c kW K lam 0 = kW + c * K * obsMatrixC a c lam := by
        field_simp [hI.ne'] at hC_num
        linarith
      have hC_sq : obsMatrixC a c lam * (obsMatrixC a c lam - c) * K = 0 := by
        have hv : innovVar a c kW K lam 0 = obsMatrixC a c lam ^ 2 * K + kW := by
          simp [innovVar_apply, obsMatrixC_apply]
        linarith
      rcases mul_eq_zero.mp hC_sq with hC0 | hK0
      · rcases mul_eq_zero.mp hC0 with hCzero | hCeqc
        · have hc : |c| < 1 := by
            rcases (isDetectable_iff).mp hdet with hne | hc
            · exact absurd hCzero hne
            · exact hc
          have hFc : F = c := by
            change c - M * obsMatrixC a c lam = c
            rw [hCzero, mul_zero, sub_zero]
          have hFlt1 : F ^ 2 < 1 := by
            rw [hFc]
            nlinarith [(abs_lt.mp hc).1, (abs_lt.mp hc).2]
          linarith
        · have hC0' : lam - a = 0 := by
            have : obsMatrixC a c lam = lam + c - a := rfl
            linarith
          have hpoly := (isARESol_iff_poly hkW le_rfl).mp hARE |>.2
          have hzero : obsMatrixC a c lam ^ 2 * K ^ 2 + kW * K = 0 := by
            have h' : obsMatrixC a c lam ^ 2 * K ^ 2 -
                (kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * 0) * K - kW * 0 = 0 := hpoly
            rw [hC0'] at h'
            linarith
          have : 0 < obsMatrixC a c lam ^ 2 * K ^ 2 + kW * K := by
            have h1 : 0 ≤ obsMatrixC a c lam ^ 2 * K ^ 2 := by positivity
            have h2 : 0 < kW * K := mul_pos hkW hK
            linarith
          linarith
      · exact hK.ne' hK0
    · have hsq : |F| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hFlt
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  · exact abs_errCoeff_lt_one_of_isARESol_of_pos hkW hkZ_pos hK hARE

/-- One-step contraction factor bound along `errCoeff` relative to a stabilizing ARE solution:
when $K^\infty > 0$ solves the ARE with $K_Z > 0$, for every $K \ge 0$,
$|F(K) F(K^\infty)| \le 1 - (K_W K_Z / R) / K^\infty < 1$. -/
theorem abs_errCoeff_mul_le_of_isARESol {a c kW lam kZ K Kinf : ℝ}
    (hkW : 0 < kW) (hkZ : 0 < kZ) (hK : 0 ≤ K) (hKinf : 0 < Kinf)
    (hARE : isARESol a c kW lam kZ Kinf) :
    |errCoeff a c kW K lam kZ * errCoeff a c kW Kinf lam kZ| ≤
      1 - (kW * kZ / ctrlR kW kZ) / Kinf := by
  have hR : 0 < ctrlR kW kZ := ctrlR_pos hkW hkZ.le
  have hIK : 0 < innovVar a c kW K lam kZ := innovVar_pos hkW hK hkZ.le
  have hIinf : 0 < innovVar a c kW Kinf lam kZ := innovVar_pos hkW hKinf.le hkZ.le
  have hred := dreStep_eq_reduced (a := a) (c := c) (kW := kW) (K := Kinf) (lam := lam) (kZ := kZ)
    hR.ne' hIinf.ne'
  rw [hARE.2] at hred
  have hratio : ctrlAStar a c kW lam kZ ^ 2 * ctrlR kW kZ / innovVar a c kW Kinf lam kZ =
      1 - (kW * kZ / ctrlR kW kZ) / Kinf := by
    have h1 := congrArg (· / Kinf) hred
    rw [div_self hKinf.ne', add_div] at h1
    have h2 : ctrlAStar a c kW lam kZ ^ 2 * ctrlR kW kZ * Kinf /
          innovVar a c kW Kinf lam kZ / Kinf =
        ctrlAStar a c kW lam kZ ^ 2 * ctrlR kW kZ / innovVar a c kW Kinf lam kZ := by
      field_simp [hIinf.ne', hKinf.ne']
    linarith
  have hFK : errCoeff a c kW K lam kZ =
      ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW K lam kZ :=
    errCoeff_eq_ctrl hR.ne' hIK.ne'
  have hFinf : errCoeff a c kW Kinf lam kZ =
      ctrlR kW kZ * ctrlAStar a c kW lam kZ / innovVar a c kW Kinf lam kZ :=
    errCoeff_eq_ctrl hR.ne' hIinf.ne'
  have hprod :
      errCoeff a c kW K lam kZ * errCoeff a c kW Kinf lam kZ =
        (ctrlR kW kZ / innovVar a c kW K lam kZ) *
          (ctrlAStar a c kW lam kZ ^ 2 * ctrlR kW kZ / innovVar a c kW Kinf lam kZ) := by
    rw [hFK, hFinf]
    ring
  rw [hprod, hratio]
  have hq : 0 ≤ ctrlR kW kZ / innovVar a c kW K lam kZ := by positivity
  have hq1 : ctrlR kW kZ / innovVar a c kW K lam kZ ≤ 1 := by
    rw [div_le_one hIK, innovVar_apply, ctrlR_apply]
    have hsq : 0 ≤ (lam + c - a) ^ 2 * K := mul_nonneg (sq_nonneg _) hK
    linarith
  have hr : 0 ≤ 1 - (kW * kZ / ctrlR kW kZ) / Kinf := by
    rw [← hratio]
    positivity
  rw [abs_of_nonneg (mul_nonneg hq hr)]
  exact mul_le_of_le_one_left hr hq1

/-- Exact polynomial relation eliminating $K_Z$ and `innovVar` at any ARE fixed point
`dreStep K = K`: for $u = \Lambda K$ and $P = \Lambda^2 K + K_Z$,
$((c^2 - 1) K + K_W) P = c^2 u^2 + 2 (a K_W + (c - a) K) u + (c - a)^2 K^2 + (1 - a^2) K_W K$.
-/
theorem are_power_innov_identity {a c kW K lam kZ : ℝ} (hI : innovVar a c kW K lam kZ ≠ 0)
    (hfix : dreStep a c kW K lam kZ = K) :
    ((c ^ 2 - 1) * K + kW) * powerObj lam kZ K =
      c ^ 2 * (lam * K) ^ 2 + 2 * (a * kW + (c - a) * K) * (lam * K) +
        (c - a) ^ 2 * K ^ 2 + (1 - a ^ 2) * kW * K := by
  have hpoly := (are_poly_equiv hI).mp hfix
  simp only [powerObj_apply, obsMatrixC_apply] at hpoly ⊢
  nlinarith [sq_nonneg K, sq_nonneg lam, hpoly]

end KalmanRiccatiAlgebra

end Papers.arxiv_2106_04969
