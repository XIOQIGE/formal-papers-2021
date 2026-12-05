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

public import Papers.arxiv_2106_04969.Defs
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.Probability.ConditionalExpectation

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequential Kalman-Filter Model for AGN Channels with ARMA Noise

Finite-horizon sequential Gaussian probability model, ARMA$(a,c)$ noise state and specializations,
generalized Kalman-filter error recursion, conditional expectation optimality, innovation
independence, average power, and differential entropy for `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.OmegaFin`, `Papers.arxiv_2106_04969.seqProb`,
  `Papers.arxiv_2106_04969.wFin`, `Papers.arxiv_2106_04969.zFin`,
  `Papers.arxiv_2106_04969.armaStateFin`, `Papers.arxiv_2106_04969.armaNoiseFin`,
  `Papers.arxiv_2106_04969.kfErrSeq`, `Papers.arxiv_2106_04969.kfErrFin`,
  `Papers.arxiv_2106_04969.kfStateHatFin`, `Papers.arxiv_2106_04969.kfInputFin`,
  `Papers.arxiv_2106_04969.kfOutputFin`, `Papers.arxiv_2106_04969.kfInnovFin`,
  `Papers.arxiv_2106_04969.seqPower`, `Papers.arxiv_2106_04969.seqInfo`:
  sequential Gaussian probability model and Kalman-filter random variables.
- `Papers.arxiv_2106_04969.variance_kfErrFin`,
  `Papers.arxiv_2106_04969.indepFun_kfErrFin_pastOutput`,
  `Papers.arxiv_2106_04969.condExp_armaStateFin_eq_kfStateHatFin`,
  `Papers.arxiv_2106_04969.iIndepFun_kfInnovFin`,
  `Papers.arxiv_2106_04969.hasLaw_kfInnovFin`,
  `Papers.arxiv_2106_04969.seqPower_eq_avg_integral_sq`,
  `Papers.arxiv_2106_04969.diffEntropy_kfOutputFin_sub_armaNoiseFin`:
  Kalman-filter optimality, independent Gaussian innovations, power, and mutual information.

## Source correspondence

- Section 1 (`\label{sect:intro}`, `\ref{ar_1}`–`\ref{ar_4}`, `\ref{AR}`, `\ref{MA}`) and
  Section 2.1 (`\ref{Q_1_3_s1_a}`–`\ref{IH}`) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.

## Formalization Notes

None for the finite-horizon sequential Kalman-filter model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2106_04969

/-! ### 1. Finite-horizon sequential probability space and Kalman-filter definitions -/

section SequentialDefs

/-- Sample space $\Omega_n = (\mathbb{R} \times \mathbb{R})^n$ carrying the driving Gaussian
innovation pairs $(W_t, Z_t)_{t < n}$. -/
abbrev OmegaFin (n : ℕ) : Type := Fin n → ℝ × ℝ

/-- Product Gaussian measure on `OmegaFin n` under which $(W_t)_{t < n}$ are i.i.d.
$\mathcal{N}(0, K_W)$ and $(Z_t)_{t < n}$ are independent $\mathcal{N}(0, K_{Z,t})$. -/
noncomputable def seqProb (n : ℕ) (kW : ℝ) (kZSeq : ℕ → ℝ) : Measure (OmegaFin n) :=
  Measure.pi fun t : Fin n ↦
    (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq t.val).toNNReal)

/-- Definitional unfolding of `seqProb`. -/
theorem seqProb_def (n : ℕ) (kW : ℝ) (kZSeq : ℕ → ℝ) :
    seqProb n kW kZSeq =
      Measure.pi fun t : Fin n ↦
        (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq t.val).toNNReal) := rfl

instance instIsProbabilityMeasureSeqProb (n : ℕ) (kW : ℝ) (kZSeq : ℕ → ℝ) :
    IsProbabilityMeasure (seqProb n kW kZSeq) := by
  rw [seqProb_def]
  infer_instance

/-- Driving Gaussian noise coordinate $W_t(\omega)$ on `OmegaFin n`. -/
def wFin {n : ℕ} (t : Fin n) (ω : OmegaFin n) : ℝ := (ω t).1

/-- Definitional unfolding of `wFin`. -/
theorem wFin_def {n : ℕ} (t : Fin n) : wFin t = fun ω : OmegaFin n ↦ (ω t).1 := rfl

/-- Coordinate evaluation of `wFin`. -/
@[simp, grind =]
theorem wFin_apply {n : ℕ} (t : Fin n) (ω : OmegaFin n) : wFin t ω = (ω t).1 := rfl

/-- Auxiliary channel input innovation coordinate $Z_t(\omega)$ on `OmegaFin n`. -/
def zFin {n : ℕ} (t : Fin n) (ω : OmegaFin n) : ℝ := (ω t).2

/-- Definitional unfolding of `zFin`. -/
theorem zFin_def {n : ℕ} (t : Fin n) : zFin t = fun ω : OmegaFin n ↦ (ω t).2 := rfl

/-- Coordinate evaluation of `zFin`. -/
@[simp, grind =]
theorem zFin_apply {n : ℕ} (t : Fin n) (ω : OmegaFin n) : zFin t ω = (ω t).2 := rfl

/-- Finite-horizon ARMA$(a,c)$ noise state $S_t(\omega)$ with deterministic initial state
$S_0 = s$ and $S_{t+1} = c S_t + W_t$. -/
def armaStateFin {n : ℕ} (s c : ℝ) (t : Fin n) (ω : OmegaFin n) : ℝ :=
  armaStateSeq s c (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0) t.val

/-- Definitional unfolding of `armaStateFin`. -/
theorem armaStateFin_def {n : ℕ} (s c : ℝ) (t : Fin n) (ω : OmegaFin n) :
    armaStateFin s c t ω =
      armaStateSeq s c (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0) t.val := rfl

/-- Initial state $S_0 = s$ of `armaStateFin`. -/
@[simp, grind =]
theorem armaStateFin_zero {n : ℕ} (s c : ℝ) (h0 : 0 < n) (ω : OmegaFin n) :
    armaStateFin s c ⟨0, h0⟩ ω = s := rfl

/-- State transition $S_{k+1} = c S_k + W_k$ of `armaStateFin`. -/
theorem armaStateFin_succ {n : ℕ} (s c : ℝ) {k : ℕ} (hk : k + 1 < n) (ω : OmegaFin n) :
    armaStateFin s c ⟨k + 1, hk⟩ ω =
      c * armaStateFin s c ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  simp only [armaStateFin_def, armaStateSeq_succ, dite_eq_left (Nat.lt_of_succ_lt hk)]

/-- Finite-horizon ARMA$(a,c)$ noise process $V_t(\omega) = (c - a) S_t(\omega) + W_t(\omega)$. -/
def armaNoiseFin {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaFin n) : ℝ :=
  (c - a) * armaStateFin s c t ω + wFin t ω

/-- Definitional unfolding of `armaNoiseFin`. -/
theorem armaNoiseFin_def {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaFin n) :
    armaNoiseFin a c s t ω = (c - a) * armaStateFin s c t ω + wFin t ω := rfl

/-- Coordinate evaluation of `armaNoiseFin`. -/
@[simp, grind =]
theorem armaNoiseFin_apply {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaFin n) :
    armaNoiseFin a c s t ω = (c - a) * armaStateFin s c t ω + wFin t ω := rfl

/-- Identification of `armaNoiseFin` with `armaNoiseSeq`. -/
theorem armaNoiseFin_eq_armaNoiseSeq {n : ℕ} (a c s : ℝ) (t : Fin n) (ω : OmegaFin n) :
    armaNoiseFin a c s t ω =
      armaNoiseSeq a c s (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0) t.val := by
  simp only [armaNoiseFin_apply, armaStateFin_def, armaNoiseSeq_apply, dite_eq_left t.isLt]

/-- Initial ARMA$(a,c)$ noise identity $V_0 = c v_0 + W_0 - a w_0$ when $c \neq a$ and
$s = \mathrm{armaInitState}\, a\, c\, v_0\, w_0$. -/
theorem armaNoiseFin_zero_eq {n : ℕ} {a c : ℝ} (hcne : c ≠ a) (v₀ w₀ : ℝ) (h0 : 0 < n)
    (ω : OmegaFin n) :
    armaNoiseFin a c (armaInitState a c v₀ w₀) ⟨0, h0⟩ ω =
      c * v₀ + wFin ⟨0, h0⟩ ω - a * w₀ := by
  rw [armaNoiseFin_eq_armaNoiseSeq]
  simpa [dite_eq_left h0] using
    armaNoiseSeq_zero_eq hcne v₀ w₀ (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0)

/-- Recurrence $V_{k+1} = c V_k + W_{k+1} - a W_k$ for `armaNoiseFin`. -/
theorem armaNoiseFin_succ_eq {n : ℕ} (a c s : ℝ) {k : ℕ} (hk : k + 1 < n) (ω : OmegaFin n) :
    armaNoiseFin a c s ⟨k + 1, hk⟩ ω =
      c * armaNoiseFin a c s ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        wFin ⟨k + 1, hk⟩ ω - a * wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  rw [armaNoiseFin_eq_armaNoiseSeq, armaNoiseFin_eq_armaNoiseSeq]
  simpa [dite_eq_left hk, dite_eq_left (Nat.lt_of_succ_lt hk)] using
    armaNoiseSeq_succ_eq a c s (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0) k

/-- $\mathrm{AR}(c)$ specialization ($a = 0$) of `armaNoiseFin` at $t = 0$ with $S_0 = v_0$. -/
theorem armaNoiseFin_ar_zero {n : ℕ} (c v₀ : ℝ) (h0 : 0 < n) (ω : OmegaFin n) :
    armaNoiseFin 0 c v₀ ⟨0, h0⟩ ω = c * v₀ + wFin ⟨0, h0⟩ ω := by
  simp [armaNoiseFin_apply]

/-- $\mathrm{AR}(c)$ recurrence ($a = 0$) for `armaNoiseFin`. -/
theorem armaNoiseFin_ar_succ {n : ℕ} (c s : ℝ) {k : ℕ} (hk : k + 1 < n) (ω : OmegaFin n) :
    armaNoiseFin 0 c s ⟨k + 1, hk⟩ ω =
      c * armaNoiseFin 0 c s ⟨k, Nat.lt_of_succ_lt hk⟩ ω + wFin ⟨k + 1, hk⟩ ω := by
  simpa using armaNoiseFin_succ_eq 0 c s hk ω

/-- $\mathrm{MA}(a)$ specialization ($c = 0$) of `armaNoiseFin` at $t = 0$ with $S_0 = w_0$. -/
theorem armaNoiseFin_ma_zero {n : ℕ} (a w₀ : ℝ) (h0 : 0 < n) (ω : OmegaFin n) :
    armaNoiseFin a 0 w₀ ⟨0, h0⟩ ω = wFin ⟨0, h0⟩ ω - a * w₀ := by
  simp only [armaNoiseFin_apply, armaStateFin_zero]
  ring

/-- $\mathrm{MA}(a)$ recurrence ($c = 0$) for `armaNoiseFin`. -/
theorem armaNoiseFin_ma_succ {n : ℕ} (a s : ℝ) {k : ℕ} (hk : k + 1 < n) (ω : OmegaFin n) :
    armaNoiseFin a 0 s ⟨k + 1, hk⟩ ω =
      wFin ⟨k + 1, hk⟩ ω - a * wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  simpa using armaNoiseFin_succ_eq a 0 s hk ω

/-- Deterministic Kalman estimation error recursion $E_0 = 0$,
$E_{k+1} = F_k E_k - M_k (Z_k + W_k) + W_k$. -/
noncomputable def kfErrSeq (a c kW : ℝ) (lamSeq kZSeq W Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let K := dreSeq a c kW 0 lamSeq kZSeq k
      errCoeff a c kW K (lamSeq k) (kZSeq k) * kfErrSeq a c kW lamSeq kZSeq W Z k -
        kalmanGain a c kW K (lamSeq k) (kZSeq k) * (Z k + W k) + W k

/-- Base case $E_0 = 0$ of `kfErrSeq`. -/
@[simp, grind =]
theorem kfErrSeq_zero (a c kW : ℝ) (lamSeq kZSeq W Z : ℕ → ℝ) :
    kfErrSeq a c kW lamSeq kZSeq W Z 0 = 0 := rfl

/-- Step equation of `kfErrSeq`. -/
@[simp, grind =]
theorem kfErrSeq_succ (a c kW : ℝ) (lamSeq kZSeq W Z : ℕ → ℝ) (k : ℕ) :
    kfErrSeq a c kW lamSeq kZSeq W Z (k + 1) =
      errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          kfErrSeq a c kW lamSeq kZSeq W Z k -
        kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          (Z k + W k) + W k := rfl

/-- Kalman estimation error $E_t(\omega) = S_t(\omega) - \widehat{S}_t(\omega)$ on `OmegaFin n`. -/
noncomputable def kfErrFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) : ℝ :=
  kfErrSeq a c kW lamSeq kZSeq
    (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0)
    (fun k ↦ if h : k < n then zFin ⟨k, h⟩ ω else 0) t.val

/-- Definitional unfolding of `kfErrFin`. -/
theorem kfErrFin_def {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfErrFin a c kW lamSeq kZSeq t ω =
      kfErrSeq a c kW lamSeq kZSeq
        (fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0)
        (fun k ↦ if h : k < n then zFin ⟨k, h⟩ ω else 0) t.val := rfl

/-- Base case $E_0(\omega) = 0$ of `kfErrFin`. -/
@[simp, grind =]
theorem kfErrFin_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (h0 : 0 < n)
    (ω : OmegaFin n) : kfErrFin a c kW lamSeq kZSeq ⟨0, h0⟩ ω = 0 := rfl

/-- Inductive step of `kfErrFin`. -/
theorem kfErrFin_succ {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) {k : ℕ} (hk : k + 1 < n)
    (ω : OmegaFin n) :
    kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩ ω =
      errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          kfErrFin a c kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩ ω -
        kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          (zFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω + wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω) +
        wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  simp only [kfErrFin_def, kfErrSeq_succ, dite_eq_left (Nat.lt_of_succ_lt hk)]

/-- Kalman state estimate $\widehat{S}_t(\omega) = S_t(\omega) - E_t(\omega)$ on `OmegaFin n`. -/
noncomputable def kfStateHatFin {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) : ℝ :=
  armaStateFin s c t ω - kfErrFin a c kW lamSeq kZSeq t ω

/-- Definitional unfolding of `kfStateHatFin`. -/
theorem kfStateHatFin_def {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfStateHatFin a c s kW lamSeq kZSeq t ω =
      armaStateFin s c t ω - kfErrFin a c kW lamSeq kZSeq t ω := rfl

/-- Coordinate evaluation of `kfStateHatFin`. -/
@[simp, grind =]
theorem kfStateHatFin_apply {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfStateHatFin a c s kW lamSeq kZSeq t ω =
      armaStateFin s c t ω - kfErrFin a c kW lamSeq kZSeq t ω := rfl

/-- Initial state estimate $\widehat{S}_0(\omega) = s$. -/
theorem kfStateHatFin_zero {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (h0 : 0 < n)
    (ω : OmegaFin n) : kfStateHatFin a c s kW lamSeq kZSeq ⟨0, h0⟩ ω = s := by
  simp [kfStateHatFin_apply]

/-- Sequential channel input $X_t(\omega) = \Lambda_t E_t(\omega) + Z_t(\omega)$. -/
noncomputable def kfInputFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) : ℝ :=
  lamSeq t.val * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω

/-- Definitional unfolding of `kfInputFin`. -/
theorem kfInputFin_def {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfInputFin a c kW lamSeq kZSeq t ω =
      lamSeq t.val * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω := rfl

/-- Coordinate evaluation of `kfInputFin`. -/
@[simp, grind =]
theorem kfInputFin_apply {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfInputFin a c kW lamSeq kZSeq t ω =
      lamSeq t.val * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω := rfl

/-- Initial channel input $X_0(\omega) = Z_0(\omega)$. -/
theorem kfInputFin_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (h0 : 0 < n)
    (ω : OmegaFin n) :
    kfInputFin a c kW lamSeq kZSeq ⟨0, h0⟩ ω = zFin ⟨0, h0⟩ ω := by
  simp [kfInputFin_apply]

/-- Sequential channel output $Y_t(\omega) = X_t(\omega) + V_t(\omega)$. -/
noncomputable def kfOutputFin {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) : ℝ :=
  kfInputFin a c kW lamSeq kZSeq t ω + armaNoiseFin a c s t ω

/-- Definitional unfolding of `kfOutputFin`. -/
theorem kfOutputFin_def {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfOutputFin a c s kW lamSeq kZSeq t ω =
      kfInputFin a c kW lamSeq kZSeq t ω + armaNoiseFin a c s t ω := rfl

/-- Coordinate evaluation of `kfOutputFin`. -/
@[simp, grind =]
theorem kfOutputFin_apply {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfOutputFin a c s kW lamSeq kZSeq t ω =
      kfInputFin a c kW lamSeq kZSeq t ω + armaNoiseFin a c s t ω := rfl

/-- Initial channel output $Y_0(\omega) = Z_0(\omega) + (c - a) s + W_0(\omega)$. -/
theorem kfOutputFin_zero {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (h0 : 0 < n)
    (ω : OmegaFin n) :
    kfOutputFin a c s kW lamSeq kZSeq ⟨0, h0⟩ ω =
      zFin ⟨0, h0⟩ ω + (c - a) * s + wFin ⟨0, h0⟩ ω := by
  simp only [kfOutputFin_apply, kfInputFin_zero, armaNoiseFin_apply, armaStateFin_zero]
  ring

/-- Sequential Kalman innovation
$I_t(\omega) = (\Lambda_t + c - a) E_t(\omega) + Z_t(\omega) + W_t(\omega)$. -/
noncomputable def kfInnovFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) : ℝ :=
  (lamSeq t.val + c - a) * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω + wFin t ω

/-- Definitional unfolding of `kfInnovFin`. -/
theorem kfInnovFin_def {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfInnovFin a c kW lamSeq kZSeq t ω =
      (lamSeq t.val + c - a) * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω + wFin t ω := rfl

/-- Coordinate evaluation of `kfInnovFin`. -/
@[simp, grind =]
theorem kfInnovFin_apply {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfInnovFin a c kW lamSeq kZSeq t ω =
      (lamSeq t.val + c - a) * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω + wFin t ω := rfl

/-- Initial innovation $I_0(\omega) = Z_0(\omega) + W_0(\omega)$. -/
theorem kfInnovFin_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (h0 : 0 < n)
    (ω : OmegaFin n) :
    kfInnovFin a c kW lamSeq kZSeq ⟨0, h0⟩ ω = zFin ⟨0, h0⟩ ω + wFin ⟨0, h0⟩ ω := by
  simp [kfInnovFin_apply]

/-- Innovation identity $I_t = Y_t - (c - a) \widehat{S}_t$. -/
theorem kfInnovFin_eq_output_sub {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) (ω : OmegaFin n) :
    kfInnovFin a c kW lamSeq kZSeq t ω =
      kfOutputFin a c s kW lamSeq kZSeq t ω -
        (c - a) * kfStateHatFin a c s kW lamSeq kZSeq t ω := by
  simp only [kfInnovFin_apply, kfOutputFin_apply, kfInputFin_apply, armaNoiseFin_apply,
    kfStateHatFin_apply]
  ring

/-- Kalman filter state-estimate recursion $\widehat{S}_{k+1} = c \widehat{S}_k + M_k I_k$. -/
theorem kfStateHatFin_succ {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) {k : ℕ}
    (hk : k + 1 < n) (ω : OmegaFin n) :
    kfStateHatFin a c s kW lamSeq kZSeq ⟨k + 1, hk⟩ ω =
      c * kfStateHatFin a c s kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          kfInnovFin a c kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  simp only [kfStateHatFin_apply, armaStateFin_succ, kfErrFin_succ, kfInnovFin_apply,
    errCoeff_apply]
  ring

/-- Finite-horizon average input power
$\frac{1}{n} \sum_{t=0}^{n-1} (\Lambda_t^2 K_t + K_{Z,t})$. -/
noncomputable def seqPower (n : ℕ) (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, (lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val)

/-- Definitional unfolding of `seqPower`. -/
theorem seqPower_def (n : ℕ) (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) :
    seqPower n a c kW lamSeq kZSeq =
      (n : ℝ)⁻¹ *
        ∑ t : Fin n, (lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val) := rfl

/-- Evaluation of `seqPower`. -/
@[simp, grind =]
theorem seqPower_apply (n : ℕ) (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) :
    seqPower n a c kW lamSeq kZSeq =
      (n : ℝ)⁻¹ *
        ∑ t : Fin n, (lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val) := rfl

/-- Finite-horizon directed information
$\frac{1}{2} \sum_{t=0}^{n-1} \log\bigl(\mathrm{innovVar}(K_t, \Lambda_t, K_{Z,t}) / K_W\bigr)$. -/
noncomputable def seqInfo (a c kW : ℝ) (n : ℕ) (lamSeq kZSeq : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : Fin n,
    Real.log (innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val)
      (kZSeq t.val) / kW)

/-- Definitional unfolding of `seqInfo`. -/
theorem seqInfo_def (a c kW : ℝ) (n : ℕ) (lamSeq kZSeq : ℕ → ℝ) :
    seqInfo a c kW n lamSeq kZSeq =
      (1 / 2 : ℝ) * ∑ t : Fin n,
        Real.log (innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val)
          (kZSeq t.val) / kW) := rfl

/-- Evaluation of `seqInfo`. -/
@[simp, grind =]
theorem seqInfo_apply (a c kW : ℝ) (n : ℕ) (lamSeq kZSeq : ℕ → ℝ) :
    seqInfo a c kW n lamSeq kZSeq =
      (1 / 2 : ℝ) * ∑ t : Fin n,
        Real.log (innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val)
          (kZSeq t.val) / kW) := rfl

/-- Nonnegativity of `seqInfo` when `0 < kW` and `∀ t, 0 ≤ kZSeq t`. -/
theorem seqInfo_nonneg {a c kW : ℝ} {n : ℕ} {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW)
    (hkZ : ∀ t, 0 ≤ kZSeq t) : 0 ≤ seqInfo a c kW n lamSeq kZSeq := by
  rw [seqInfo_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
  have hK : 0 ≤ dreSeq a c kW 0 lamSeq kZSeq t.val := dreSeq_nonneg hkW le_rfl hkZ t.val
  exact Real.log_nonneg ((one_le_div hkW).mpr (kW_le_innovVar hK (hkZ t.val)))

end SequentialDefs

/-! ### 2. Gaussian affine toolkit and covariance/entropy helpers -/

section AffineGaussianToolkit

private def IsAffineMap {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = L x + c

private lemma isAffineMap_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) :
    IsAffineMap (fun _ : E ↦ c) := ⟨0, c, fun _ ↦ by simp⟩

private lemma isAffineMap_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) :
    IsAffineMap L := ⟨L, 0, fun _ ↦ by simp⟩

private lemma isAffineMap_add {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineMap f) (hg : IsAffineMap g) : IsAffineMap (fun x ↦ f x + g x) := by
  rcases hf with ⟨Lf, cf, hfeq⟩; rcases hg with ⟨Lg, cg, hgeq⟩
  exact ⟨Lf + Lg, cf + cg, fun x ↦ by simp only [LinearMap.add_apply, hfeq, hgeq]; ring⟩

private lemma isAffineMap_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineMap f) (hg : IsAffineMap g) : IsAffineMap (fun x ↦ f x - g x) := by
  rcases hf with ⟨Lf, cf, hfeq⟩; rcases hg with ⟨Lg, cg, hgeq⟩
  exact ⟨Lf - Lg, cf - cg, fun x ↦ by simp only [LinearMap.sub_apply, hfeq, hgeq]; ring⟩

private lemma isAffineMap_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) {f : E → ℝ}
    (hf : IsAffineMap f) : IsAffineMap (fun x ↦ a * f x) := by
  rcases hf with ⟨Lf, cf, hfeq⟩
  exact ⟨a • Lf, a * cf, fun x ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, hfeq]; ring⟩

private lemma hasGaussianLaw_of_isAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsGaussian P]
    {f : E → ℝ} (hf : IsAffineMap f) : HasGaussianLaw f P := by
  rcases hf with ⟨L, c, hfeq⟩
  let Lc : E →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have hfeq' : f = (fun y ↦ y + c) ∘ Lc := funext hfeq
  have hmap : P.map f = (P.map Lc).map (fun y ↦ y + c) := by
    rw [hfeq', ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact ⟨(by rw [hfeq']; fun_prop : Measurable f).aemeasurable, by rw [hmap]; infer_instance⟩

private lemma memLp_two_of_isAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsGaussian P]
    {f : E → ℝ} (hf : IsAffineMap f) : MemLp f 2 P :=
  (hasGaussianLaw_of_isAffineMap hf).memLp_two

private lemma measurable_of_isAffineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : IsAffineMap f) : Measurable f := by
  rcases hf with ⟨L, c, hfeq⟩
  let Lc : E →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  rw [show f = fun x ↦ Lc x + c from funext hfeq]; fun_prop

private lemma hasGaussianLaw_prod_pi_of_isAffineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m n : ℕ} {P : Measure E} [IsGaussian P] {X : Fin m → E → ℝ} {Y : Fin n → E → ℝ}
    (hX : ∀ i, IsAffineMap (X i)) (hY : ∀ j, IsAffineMap (Y j)) :
    HasGaussianLaw (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) P := by
  choose LX cX hXeq using hX; choose LY cY hYeq using hY
  let L : E →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun i ↦ ⟨LX i, (LX i).continuous_of_finiteDimensional⟩).prod
      (ContinuousLinearMap.pi fun j ↦ ⟨LY j, (LY j).continuous_of_finiteDimensional⟩)
  let c : (Fin m → ℝ) × (Fin n → ℝ) := (cX, cY)
  have hfeq : (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) = (fun y ↦ y + c) ∘ L := by
    ext ω <;> simp [L, c, hXeq, hYeq]
  have hmap : P.map (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) =
      (P.map L).map (fun y ↦ y + c) := by rw [hfeq, ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact ⟨(by rw [hfeq]; fun_prop : Measurable _).aemeasurable, by rw [hmap]; infer_instance⟩

private lemma hasGaussianLaw_toLp_of_isAffineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {P : Measure E} [IsGaussian P] {X : Fin n → E → ℝ}
    (hX : ∀ i, IsAffineMap (X i)) :
    HasGaussianLaw (WithLp.toLp 2 ∘ fun ω i ↦ X i ω) P := by
  choose LX cX hXeq using hX
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ⟨LX i, (LX i).continuous_of_finiteDimensional⟩)
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 cX
  have hfeq : (WithLp.toLp 2 ∘ fun ω i ↦ X i ω) = (fun y ↦ y + c) ∘ L := by
    ext ω i; simp [L, c, hXeq]
  have hmap : P.map (WithLp.toLp 2 ∘ fun ω i ↦ X i ω) = (P.map L).map (fun y ↦ y + c) := by
    rw [hfeq, ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact ⟨(by rw [hfeq]; fun_prop : Measurable _).aemeasurable, by rw [hmap]; infer_instance⟩

private lemma measurable_toLp_of_isAffineMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {X : Fin n → E → ℝ} (hX : ∀ i, IsAffineMap (X i)) :
    Measurable (WithLp.toLp 2 ∘ fun ω i ↦ X i ω) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_of_isAffineMap (hX i))

private lemma eq_multivariateGaussian_of_isGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsGaussian μ] {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hm : ∫ x, x ∂μ = m) (hcov : TauCeti.covMatrix μ = S) : μ = multivariateGaussian m S := by
  apply IsGaussian.ext
  · simpa only [id_eq] using hm.trans integral_id_multivariateGaussian.symm
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix μ IsGaussian.memLp_two_id x y, hcov,
      covarianceBilin_multivariateGaussian hS x y]
    simp [Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]

private lemma cov_linear2_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b : ℝ) {X Y W : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hW : MemLp W 2 P) :
    cov[fun ω ↦ a * X ω + b * Y ω, W; P] = a * cov[X, W; P] + b * cov[Y, W; P] := by
  rw [show (fun ω ↦ a * X ω + b * Y ω) = (a • X) + (b • Y) from rfl,
    covariance_add_left (hX.const_smul a) (hY.const_smul b) hW,
    covariance_smul_left, covariance_smul_left]

private lemma cov_linear2_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b : ℝ) {X Y W : Ω → ℝ} (hW : MemLp W 2 P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[W, fun ω ↦ a * X ω + b * Y ω; P] = a * cov[W, X; P] + b * cov[W, Y; P] := by
  rw [covariance_comm, cov_linear2_left a b hX hY hW, covariance_comm X W, covariance_comm Y W]

private lemma cov_linear3_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b c : ℝ) {X Y Z W : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) :
    cov[fun ω ↦ a * X ω + b * Y ω + c * Z ω, W; P] =
      a * cov[X, W; P] + b * cov[Y, W; P] + c * cov[Z, W; P] := by
  have hXY : MemLp (fun ω ↦ a * X ω + b * Y ω) 2 P := (hX.const_smul a).add (hY.const_smul b)
  rw [show (fun ω ↦ a * X ω + b * Y ω + c * Z ω) = (fun ω ↦ a * X ω + b * Y ω) + (c • Z) from rfl,
    covariance_add_left hXY (hZ.const_smul c) hW,
    cov_linear2_left a b hX hY hW, covariance_smul_left]

private lemma cov_linear3_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b c : ℝ) {X Y Z W : Ω → ℝ}
    (hW : MemLp W 2 P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    cov[W, fun ω ↦ a * X ω + b * Y ω + c * Z ω; P] =
      a * cov[W, X; P] + b * cov[W, Y; P] + c * cov[W, Z; P] := by
  rw [covariance_comm, cov_linear3_left a b c hX hY hZ hW,
    covariance_comm X W, covariance_comm Y W, covariance_comm Z W]

private lemma var_linear2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b : ℝ) {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : cov[X, Y; P] = 0) :
    Var[fun ω ↦ a * X ω + b * Y ω; P] = a ^ 2 * Var[X; P] + b ^ 2 * Var[Y; P] := by
  have hlin : MemLp (fun ω ↦ a * X ω + b * Y ω) 2 P := (hX.const_smul a).add (hY.const_smul b)
  rw [← covariance_self hlin.aemeasurable, cov_linear2_left a b hX hY hlin,
    cov_linear2_right a b hX hX hY, cov_linear2_right a b hY hX hY, hXY,
    show cov[Y, X; P] = 0 by rw [covariance_comm]; exact hXY,
    covariance_self hX.aemeasurable, covariance_self hY.aemeasurable]
  ring

private lemma var_linear3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b c : ℝ) {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hXY : cov[X, Y; P] = 0) (hXZ : cov[X, Z; P] = 0) (hYZ : cov[Y, Z; P] = 0) :
    Var[fun ω ↦ a * X ω + b * Y ω + c * Z ω; P] =
      a ^ 2 * Var[X; P] + b ^ 2 * Var[Y; P] + c ^ 2 * Var[Z; P] := by
  have hXY' : MemLp (fun ω ↦ a * X ω + b * Y ω) 2 P := (hX.const_smul a).add (hY.const_smul b)
  have hXZ_cov : cov[fun ω ↦ a * X ω + b * Y ω, Z; P] = 0 := by
    rw [cov_linear2_left a b hX hY hZ, hXZ, hYZ]; ring
  rw [show (fun ω ↦ a * X ω + b * Y ω + c * Z ω) = fun ω ↦ 1 * (a * X ω + b * Y ω) + c * Z ω
      from funext fun ω ↦ by ring,
    var_linear2 1 c hXY' hZ hXZ_cov, var_linear2 a b hX hY hXY]
  ring

private lemma armaStateSeq_linear_rep (s c : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    armaStateSeq s c W k =
      c ^ k * s + ∑ j ∈ Finset.range k, c ^ (k - 1 - j) * W j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [armaStateSeq_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_mul, mul_add, Finset.mul_sum]
      have hpow : ∑ j ∈ Finset.range k, c * (c ^ (k - 1 - j) * W j) =
          ∑ j ∈ Finset.range k, c ^ (k - j) * W j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k - j = (k - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hpow]
      ring

private noncomputable def armaLowerMat (n : ℕ) (c coeff : ℝ) (g : ℕ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun t j ↦
    if t = j then 1 else if j.val < t.val then coeff * c ^ (t.val - 1 - j.val) * g j.val else 0

private lemma armaLowerMat_isLowerTriangular (n : ℕ) (c coeff : ℝ) (g : ℕ → ℝ) :
    (armaLowerMat n c coeff g).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  dsimp only [armaLowerMat, Matrix.of_apply]
  split_ifs with h1 h2
  · exact absurd h1 hij'.ne
  · exact absurd h2 (not_lt.mpr hij'.le)
  · rfl

private lemma armaLowerMat_diag (n : ℕ) (c coeff : ℝ) (g : ℕ → ℝ) (t : Fin n) :
    armaLowerMat n c coeff g t t = 1 := by
  simp [armaLowerMat]

private lemma armaLowerMat_mulVec (n : ℕ) (s c coeff : ℝ) (g : ℕ → ℝ) (u : Fin n → ℝ)
    (t : Fin n) :
    (armaLowerMat n c coeff g).toEuclideanLin (WithLp.toLp 2 u) t + coeff * c ^ t.val * s =
      coeff * armaStateSeq s c (fun j ↦ if hj : j < n then g j * u ⟨j, hj⟩ else 0) t.val +
        u t := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, armaLowerMat, Matrix.of_apply,
    armaStateSeq_linear_rep]
  have hpt : ∀ j : Fin n,
      (if t = j then (1 : ℝ)
        else if j.val < t.val then coeff * c ^ (t.val - 1 - j.val) * g j.val else 0) * u j =
      (if j = t then u t else 0) +
        (if j.val < t.val then coeff * (c ^ (t.val - 1 - j.val) * (g j.val * u j)) else 0) := by
    intro j
    rcases lt_trichotomy j.val t.val with hlt | heq | hgt
    · have hne : j ≠ t := Fin.ne_of_val_ne hlt.ne
      simp [hne, hne.symm, hlt, mul_assoc]
    · have hjt : j = t := Fin.ext heq
      subst hjt
      simp
    · have hne : j ≠ t := Fin.ne_of_val_ne hgt.ne'
      have hnl : ¬ j.val < t.val := not_lt.mpr hgt.le
      simp [hne, hne.symm, hnl]
  have hsum1 : ∑ j : Fin n,
      (if t = j then (1 : ℝ)
        else if j.val < t.val then coeff * c ^ (t.val - 1 - j.val) * g j.val else 0) * u j =
      u t + ∑ j : Fin n,
        (if j.val < t.val then coeff * (c ^ (t.val - 1 - j.val) * (g j.val * u j)) else 0) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let term : ℕ → ℝ := fun j ↦
    c ^ (t.val - 1 - j) * (if hj : j < n then g j * u ⟨j, hj⟩ else 0)
  have hsum2 : ∑ j : Fin n,
      (if j.val < t.val then coeff * (c ^ (t.val - 1 - j.val) * (g j.val * u j)) else 0) =
      coeff * ∑ j ∈ Finset.range t.val, term j := by
    have hcongr : ∑ j : Fin n,
        (if j.val < t.val then coeff * (c ^ (t.val - 1 - j.val) * (g j.val * u j)) else 0) =
        ∑ j : Fin n, (if j.val < t.val then coeff * term j.val else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · dsimp only [term]; rw [dite_eq_left j.isLt]
      · rfl
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ if j < t.val then coeff * term j else 0) n,
      ← Finset.sum_filter, show (Finset.range n).filter (· < t.val) = Finset.range t.val by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := t.isLt; omega,
      Finset.mul_sum]
  rw [hsum1, hsum2]
  ring

private lemma diffEntropy_lowerUnitriangular_affine {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    {U T : Ω → EuclideanSpace ℝ (Fin n)} {D : Fin n → ℝ} (hD : ∀ t, 0 < D t)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular) (hLdiag : ∀ t, L t t = 1)
    (c : EuclideanSpace ℝ (Fin n)) (hUm : Measurable U)
    (hU : P.map U = multivariateGaussian 0 (Matrix.diagonal D))
    (hTU : ∀ ω, T ω = L.toEuclideanLin (U ω) + c) :
    InformationTheory.multivariateDiffEntropy (P.map T) =
      (((Fintype.card (Fin n) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * ∑ t : Fin n, Real.log (D t) : ℝ) : EReal) := by
  have hD_pd : (Matrix.diagonal D).PosDef := Matrix.posDef_diagonal_iff.mpr hD
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_eq_one fun t _ ↦ hLdiag t
  have hL_unit : IsUnit L := L.isUnit_iff_isUnit_det.mpr (hL_det ▸ isUnit_one)
  have hL_inj : Function.Injective L.vecMul := Matrix.vecMul_injective_of_isUnit hL_unit
  have hS_pd : (L * Matrix.diagonal D * Lᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_pd.mul_mul_conjTranspose_same hL_inj
  have hT_eq : T = (fun x ↦ L.toEuclideanLin x + c) ∘ U := funext hTU
  have hT_map : P.map T = multivariateGaussian c (L * Matrix.diagonal D * Lᵀ) := by
    rw [hT_eq, ← Measure.map_map (by fun_prop) hUm, hU]
    simpa using TauCeti.Probability.map_affine_multivariateGaussian 0 hD_pd.posSemidef L c
  have hS_det : (L * Matrix.diagonal D * Lᵀ).det = ∏ t : Fin n, D t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, Matrix.det_diagonal]
    ring
  rw [hT_map, InformationTheory.multivariateDiffEntropy_multivariateGaussian c hS_pd, hS_det,
    Real.log_prod fun t _ ↦ (hD t).ne']

end AffineGaussianToolkit

/-! ### 3. Sequential Kalman-filter optimality, independent innovations, and entropy -/

section SequentialKalmanProofs

private instance isGaussian_seqProb (n : ℕ) (kW : ℝ) (kZSeq : ℕ → ℝ) :
    IsGaussian (seqProb n kW kZSeq) := by
  let μ : Fin n → Measure (ℝ × ℝ) := fun t ↦
    (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq t.val).toNNReal)
  have h_eval : ∀ t, HasGaussianLaw (fun ω : OmegaFin n ↦ ω t) (seqProb n kW kZSeq) := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, by
      rw [seqProb_def, (measurePreserving_eval μ t).map_eq]; infer_instance⟩
  have h_indep : iIndepFun (fun t (ω : OmegaFin n) ↦ ω t) (seqProb n kW kZSeq) := by
    rw [seqProb_def]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_id : HasGaussianLaw (id : OmegaFin n → OmegaFin n) (seqProb n kW kZSeq) :=
    h_indep.hasGaussianLaw h_eval
  simpa using h_id.isGaussian_map

private lemma hasLaw_wFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    HasLaw (wFin t) (gaussianReal 0 kW.toNNReal) (seqProb n kW kZSeq) where
  aemeasurable := (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
  map_eq := by
    let μ : Fin n → Measure (ℝ × ℝ) := fun j ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq j.val).toNNReal)
    rw [wFin_def, seqProb_def, show (fun ω : OmegaFin n ↦ (ω t).1) = Prod.fst ∘ (fun ω ↦ ω t)
      from rfl, ← Measure.map_map measurable_fst (measurable_pi_apply t),
      (measurePreserving_eval μ t).map_eq, measurePreserving_fst.map_eq]

private lemma hasLaw_zFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    HasLaw (zFin t) (gaussianReal 0 (kZSeq t.val).toNNReal) (seqProb n kW kZSeq) where
  aemeasurable := (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
  map_eq := by
    let μ : Fin n → Measure (ℝ × ℝ) := fun j ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq j.val).toNNReal)
    rw [zFin_def, seqProb_def, show (fun ω : OmegaFin n ↦ (ω t).2) = Prod.snd ∘ (fun ω ↦ ω t)
      from rfl, ← Measure.map_map measurable_snd (measurable_pi_apply t),
      (measurePreserving_eval μ t).map_eq, measurePreserving_snd.map_eq]

private lemma integral_wFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, wFin t ω ∂seqProb n kW kZSeq = 0 := by
  rw [(hasLaw_wFin kW kZSeq t).integral_eq, integral_id_gaussianReal]

private lemma integral_zFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, zFin t ω ∂seqProb n kW kZSeq = 0 := by
  rw [(hasLaw_zFin kW kZSeq t).integral_eq, integral_id_gaussianReal]

private lemma variance_wFin {n : ℕ} {kW : ℝ} (hkW : 0 ≤ kW) (kZSeq : ℕ → ℝ) (t : Fin n) :
    Var[wFin t; seqProb n kW kZSeq] = kW := by
  rw [(hasLaw_wFin kW kZSeq t).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hkW]

private lemma variance_zFin {n : ℕ} (kW : ℝ) {kZSeq : ℕ → ℝ} (hkZ : ∀ k, 0 ≤ kZSeq k)
    (t : Fin n) : Var[zFin t; seqProb n kW kZSeq] = kZSeq t.val := by
  rw [(hasLaw_zFin kW kZSeq t).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (hkZ t.val)]

private lemma isAffineMap_wFin {n : ℕ} (t : Fin n) : IsAffineMap (wFin t) :=
  isAffineMap_linear
    { toFun := fun (ω : OmegaFin n) ↦ (ω t).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma isAffineMap_zFin {n : ℕ} (t : Fin n) : IsAffineMap (zFin t) :=
  isAffineMap_linear
    { toFun := fun (ω : OmegaFin n) ↦ (ω t).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma iIndepFun_coord_seqProb {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) :
    iIndepFun (fun i (ω : OmegaFin n) ↦ ω i) (seqProb n kW kZSeq) := by
  rw [seqProb_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma indepFun_wFin_zFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t j : Fin n) :
    wFin t ⟂ᵢ[seqProb n kW kZSeq] zFin j := by
  rcases eq_or_ne t j with rfl | htj
  · let μ : Fin n → Measure (ℝ × ℝ) := fun i ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq i.val).toNNReal)
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (hasLaw_wFin kW kZSeq t).aemeasurable (hasLaw_zFin kW kZSeq t).aemeasurable).mpr ?_
    have hmap : (seqProb n kW kZSeq).map (fun ω ↦ (wFin t ω, zFin t ω)) = μ t := by
      rw [show (fun ω : OmegaFin n ↦ (wFin t ω, zFin t ω)) = fun ω ↦ ω t from rfl, seqProb_def]
      exact (measurePreserving_eval μ t).map_eq
    rw [hmap, (hasLaw_wFin kW kZSeq t).map_eq, (hasLaw_zFin kW kZSeq t).map_eq]
  · exact ((iIndepFun_coord_seqProb kW kZSeq).indepFun htj).comp measurable_fst measurable_snd

private lemma cov_wFin_ne {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) {t j : Fin n} (htj : t ≠ j) :
    cov[wFin t, wFin j; seqProb n kW kZSeq] = 0 :=
  (((iIndepFun_coord_seqProb kW kZSeq).indepFun htj).comp
      measurable_fst measurable_fst).covariance_eq_zero
    (memLp_two_of_isAffineMap (isAffineMap_wFin t)) (memLp_two_of_isAffineMap (isAffineMap_wFin j))

private lemma cov_zFin_ne {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) {t j : Fin n} (htj : t ≠ j) :
    cov[zFin t, zFin j; seqProb n kW kZSeq] = 0 :=
  (((iIndepFun_coord_seqProb kW kZSeq).indepFun htj).comp
      measurable_snd measurable_snd).covariance_eq_zero
    (memLp_two_of_isAffineMap (isAffineMap_zFin t)) (memLp_two_of_isAffineMap (isAffineMap_zFin j))

private lemma cov_wFin_zFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t j : Fin n) :
    cov[wFin t, zFin j; seqProb n kW kZSeq] = 0 :=
  (indepFun_wFin_zFin kW kZSeq t j).covariance_eq_zero
    (memLp_two_of_isAffineMap (isAffineMap_wFin t)) (memLp_two_of_isAffineMap (isAffineMap_zFin j))

private lemma isAffineMap_armaStateFin {n : ℕ} (s c : ℝ) (t : Fin n) :
    IsAffineMap (armaStateFin s c t) := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show armaStateFin s c ⟨0, hk⟩ = fun _ ↦ s from funext fun ω ↦ armaStateFin_zero s c hk ω]
      exact isAffineMap_const s
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [show armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + wFin ⟨k, hk'⟩ ω from
        funext fun ω ↦ armaStateFin_succ s c hk ω]
      exact isAffineMap_add (isAffineMap_const_mul c (ih hk')) (isAffineMap_wFin ⟨k, hk'⟩)

private lemma isAffineMap_armaNoiseFin {n : ℕ} (a c s : ℝ) (t : Fin n) :
    IsAffineMap (armaNoiseFin a c s t) :=
  isAffineMap_add (isAffineMap_const_mul (c - a) (isAffineMap_armaStateFin s c t))
    (isAffineMap_wFin t)

private lemma isAffineMap_kfErrFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    IsAffineMap (kfErrFin a c kW lamSeq kZSeq t) := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω]
      exact isAffineMap_const 0
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩ = fun ω ↦
          errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩ ω -
            kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              (zFin ⟨k, hk'⟩ ω + wFin ⟨k, hk'⟩ ω) + wFin ⟨k, hk'⟩ ω from
        funext fun ω ↦ kfErrFin_succ a c kW lamSeq kZSeq hk ω]
      exact isAffineMap_add
        (isAffineMap_sub (isAffineMap_const_mul _ (ih hk'))
          (isAffineMap_const_mul _ (isAffineMap_add (isAffineMap_zFin _) (isAffineMap_wFin _))))
        (isAffineMap_wFin _)

private lemma isAffineMap_kfStateHatFin {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : IsAffineMap (kfStateHatFin a c s kW lamSeq kZSeq t) :=
  isAffineMap_sub (isAffineMap_armaStateFin s c t) (isAffineMap_kfErrFin a c kW lamSeq kZSeq t)

private lemma isAffineMap_kfInputFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : IsAffineMap (kfInputFin a c kW lamSeq kZSeq t) :=
  isAffineMap_add (isAffineMap_const_mul _ (isAffineMap_kfErrFin a c kW lamSeq kZSeq t))
    (isAffineMap_zFin t)

private lemma isAffineMap_kfOutputFin {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : IsAffineMap (kfOutputFin a c s kW lamSeq kZSeq t) :=
  isAffineMap_add (isAffineMap_kfInputFin a c kW lamSeq kZSeq t) (isAffineMap_armaNoiseFin a c s t)

private lemma isAffineMap_kfInnovFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : IsAffineMap (kfInnovFin a c kW lamSeq kZSeq t) :=
  isAffineMap_add
    (isAffineMap_add (isAffineMap_const_mul _ (isAffineMap_kfErrFin a c kW lamSeq kZSeq t))
      (isAffineMap_zFin t))
    (isAffineMap_wFin t)

private lemma kfErrFin_succ_eq_linear3 {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩ = fun ω ↦
      errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          kfErrFin a c kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        (1 - kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        (-kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          zFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  ext ω
  rw [kfErrFin_succ a c kW lamSeq kZSeq hk ω]
  ring

private lemma cov_kfErrFin_succ_left {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {k : ℕ} (hk : k + 1 < n) {U : OmegaFin n → ℝ} (hU : MemLp U 2 (seqProb n kW kZSeq)) :
    cov[kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩, U; seqProb n kW kZSeq] =
      errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          cov[kfErrFin a c kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩, U; seqProb n kW kZSeq] +
        (1 - kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          cov[wFin ⟨k, Nat.lt_of_succ_lt hk⟩, U; seqProb n kW kZSeq] +
        (-kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          cov[zFin ⟨k, Nat.lt_of_succ_lt hk⟩, U; seqProb n kW kZSeq] := by
  have hk' : k < n := Nat.lt_of_succ_lt hk
  rw [kfErrFin_succ_eq_linear3 a c kW lamSeq kZSeq hk]
  exact cov_linear3_left _ _ _
    (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩))
    (memLp_two_of_isAffineMap (isAffineMap_wFin ⟨k, hk'⟩))
    (memLp_two_of_isAffineMap (isAffineMap_zFin ⟨k, hk'⟩)) hU

private lemma integral_kfErrFin_eq_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : ∫ ω, kfErrFin a c kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = 0 := by
  let P := seqProb n kW kZSeq
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hE : Integrable (kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq _)).integrable
          one_le_two
      have hZ : Integrable (zFin ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineMap (isAffineMap_zFin _)).integrable one_le_two
      have hW : Integrable (wFin ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineMap (isAffineMap_wFin _)).integrable one_le_two
      set F := errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)
      set M := kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)
      have h1 : Integrable (fun ω ↦ F * kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩ ω +
          (1 - M) * wFin ⟨k, hk'⟩ ω) P := (hE.const_mul F).add (hW.const_mul (1 - M))
      rw [kfErrFin_succ_eq_linear3 a c kW lamSeq kZSeq hk]
      dsimp only
      rw [integral_add h1 (hZ.const_mul (-M)), integral_add (hE.const_mul F) (hW.const_mul (1 - M)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ih hk', integral_wFin, integral_zFin]
      ring

private lemma integral_kfInputFin_eq_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : ∫ ω, kfInputFin a c kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = 0 := by
  let P := seqProb n kW kZSeq
  have hE : Integrable (kfErrFin a c kW lamSeq kZSeq t) P :=
    (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t)).integrable one_le_two
  have hZ : Integrable (zFin t) P :=
    (memLp_two_of_isAffineMap (isAffineMap_zFin t)).integrable one_le_two
  simp only [kfInputFin_def]
  rw [integral_add (hE.const_mul _) hZ, integral_const_mul, integral_kfErrFin_eq_zero,
    integral_zFin, mul_zero, add_zero]

private lemma integral_kfInnovFin_eq_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : ∫ ω, kfInnovFin a c kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = 0 := by
  let P := seqProb n kW kZSeq
  have hE : Integrable (kfErrFin a c kW lamSeq kZSeq t) P :=
    (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t)).integrable one_le_two
  have hZ : Integrable (zFin t) P :=
    (memLp_two_of_isAffineMap (isAffineMap_zFin t)).integrable one_le_two
  have hW : Integrable (wFin t) P :=
    (memLp_two_of_isAffineMap (isAffineMap_wFin t)).integrable one_le_two
  have h1 : Integrable (fun ω ↦ (lamSeq t.val + c - a) * kfErrFin a c kW lamSeq kZSeq t ω +
      zFin t ω) P := (hE.const_mul _).add hZ
  simp only [kfInnovFin_def]
  rw [integral_add h1 hW, integral_add (hE.const_mul _) hZ,
    integral_const_mul, integral_kfErrFin_eq_zero, integral_zFin, integral_wFin]
  ring

private lemma cov_kfErrFin_wFin_eq_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {t j : Fin n} (htj : t.val ≤ j.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, wFin j; seqProb n kW kZSeq] = 0 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω]
      exact covariance_const_left 0
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hkj : (⟨k, hk'⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv htj; omega
      rw [cov_kfErrFin_succ_left a c kW lamSeq kZSeq hk
          (memLp_two_of_isAffineMap (isAffineMap_wFin j)),
        ih hk' (Nat.le_of_succ_le htj), cov_wFin_ne kW kZSeq hkj,
        show cov[zFin ⟨k, hk'⟩, wFin j; seqProb n kW kZSeq] = 0 by
          rw [covariance_comm]; exact cov_wFin_zFin kW kZSeq j ⟨k, hk'⟩]
      ring

private lemma cov_kfErrFin_zFin_eq_zero {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {t j : Fin n} (htj : t.val ≤ j.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, zFin j; seqProb n kW kZSeq] = 0 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω]
      exact covariance_const_left 0
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hkj : (⟨k, hk'⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv htj; omega
      rw [cov_kfErrFin_succ_left a c kW lamSeq kZSeq hk
          (memLp_two_of_isAffineMap (isAffineMap_zFin j)),
        ih hk' (Nat.le_of_succ_le htj), cov_wFin_zFin kW kZSeq ⟨k, hk'⟩ j,
        cov_zFin_ne kW kZSeq hkj]
      ring

/-- Covariance (variance) of the Kalman estimation error $E_t$ equals the DRE sequence
`dreSeq a c kW 0 lamSeq kZSeq t.val`. -/
theorem variance_kfErrFin {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW)
    (hkZ : ∀ k, 0 ≤ kZSeq k) (t : Fin n) :
    Var[kfErrFin a c kW lamSeq kZSeq t; seqProb n kW kZSeq] =
      dreSeq a c kW 0 lamSeq kZSeq t.val := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω,
        ← covariance_self aemeasurable_const, covariance_const_left]
      simp
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      set K := dreSeq a c kW 0 lamSeq kZSeq k
      have hI : innovVar a c kW K (lamSeq k) (kZSeq k) ≠ 0 :=
        (innovVar_pos hkW (dreSeq_nonneg hkW le_rfl hkZ k) (hkZ k)).ne'
      rw [kfErrFin_succ_eq_linear3 a c kW lamSeq kZSeq hk,
        var_linear3 _ _ _
          (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩))
          (memLp_two_of_isAffineMap (isAffineMap_wFin ⟨k, hk'⟩))
          (memLp_two_of_isAffineMap (isAffineMap_zFin ⟨k, hk'⟩))
          (cov_kfErrFin_wFin_eq_zero a c kW lamSeq kZSeq le_rfl)
          (cov_kfErrFin_zFin_eq_zero a c kW lamSeq kZSeq le_rfl)
          (cov_wFin_zFin kW kZSeq ⟨k, hk'⟩ ⟨k, hk'⟩),
        ih hk', variance_wFin hkW.le kZSeq, variance_zFin kW hkZ,
        dreSeq_succ, dreStep_eq_joseph hI]
      change errCoeff a c kW K (lamSeq k) (kZSeq k) ^ 2 * K +
          (1 - kalmanGain a c kW K (lamSeq k) (kZSeq k)) ^ 2 * kW +
          (-kalmanGain a c kW K (lamSeq k) (kZSeq k)) ^ 2 * kZSeq k = _
      ring

private lemma cov_wFin_kfInnovFin_of_lt {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {j m : Fin n} (hjm : j.val < m.val) :
    cov[wFin m, kfInnovFin a c kW lamSeq kZSeq j; seqProb n kW kZSeq] = 0 := by
  let P := seqProb n kW kZSeq
  have hjm_ne : j ≠ m := Fin.ne_of_val_ne hjm.ne
  have hIeq : kfInnovFin a c kW lamSeq kZSeq j = fun ω ↦
      (lamSeq j.val + c - a) * kfErrFin a c kW lamSeq kZSeq j ω + 1 * zFin j ω + 1 * wFin j ω :=
    funext fun ω ↦ by simp [kfInnovFin_apply]
  rw [hIeq, cov_linear3_right (lamSeq j.val + c - a) 1 1
      (memLp_two_of_isAffineMap (isAffineMap_wFin m))
      (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq j))
      (memLp_two_of_isAffineMap (isAffineMap_zFin j))
      (memLp_two_of_isAffineMap (isAffineMap_wFin j)),
    show cov[wFin m, kfErrFin a c kW lamSeq kZSeq j; P] = 0 by
      rw [covariance_comm]; exact cov_kfErrFin_wFin_eq_zero a c kW lamSeq kZSeq hjm.le,
    cov_wFin_zFin, cov_wFin_ne kW kZSeq hjm_ne.symm]
  ring

private lemma cov_zFin_kfInnovFin_of_lt {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {j m : Fin n} (hjm : j.val < m.val) :
    cov[zFin m, kfInnovFin a c kW lamSeq kZSeq j; seqProb n kW kZSeq] = 0 := by
  let P := seqProb n kW kZSeq
  have hjm_ne : j ≠ m := Fin.ne_of_val_ne hjm.ne
  have hIeq : kfInnovFin a c kW lamSeq kZSeq j = fun ω ↦
      (lamSeq j.val + c - a) * kfErrFin a c kW lamSeq kZSeq j ω + 1 * zFin j ω + 1 * wFin j ω :=
    funext fun ω ↦ by simp [kfInnovFin_apply]
  rw [hIeq, cov_linear3_right (lamSeq j.val + c - a) 1 1
      (memLp_two_of_isAffineMap (isAffineMap_zFin m))
      (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq j))
      (memLp_two_of_isAffineMap (isAffineMap_zFin j))
      (memLp_two_of_isAffineMap (isAffineMap_wFin j)),
    show cov[zFin m, kfErrFin a c kW lamSeq kZSeq j; P] = 0 by
      rw [covariance_comm]; exact cov_kfErrFin_zFin_eq_zero a c kW lamSeq kZSeq hjm.le,
    cov_zFin_ne kW kZSeq hjm_ne.symm,
    show cov[zFin m, wFin j; P] = 0 by
      rw [covariance_comm]; exact cov_wFin_zFin kW kZSeq j m]
  ring

private lemma cov_kfErrFin_kfInnovFin_eq_zero {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) {t k : Fin n} (hkt : k.val < t.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, kfInnovFin a c kW lamSeq kZSeq k;
      seqProb n kW kZSeq] = 0 := by
  let P := seqProb n kW kZSeq
  obtain ⟨m, hm⟩ := t
  obtain ⟨j, hj⟩ := k
  dsimp only at hkt
  induction m with
  | zero => omega
  | succ m ih =>
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hIj : MemLp (kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩) 2 P :=
        memLp_two_of_isAffineMap (isAffineMap_kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩)
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkt) with hjm | rfl
      · rw [cov_kfErrFin_succ_left a c kW lamSeq kZSeq hm hIj, ih hm' hjm,
          cov_wFin_kfInnovFin_of_lt a c kW lamSeq kZSeq hjm,
          cov_zFin_kfInnovFin_of_lt a c kW lamSeq kZSeq hjm]
        ring
      · set K := dreSeq a c kW 0 lamSeq kZSeq j
        set C := lamSeq j + c - a
        set Ivar := innovVar a c kW K (lamSeq j) (kZSeq j)
        have hIpos : 0 < Ivar := innovVar_pos hkW (dreSeq_nonneg hkW le_rfl hkZ j) (hkZ j)
        have hEm : MemLp (kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩) 2 P :=
          memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq _)
        have hZm : MemLp (zFin ⟨j, hm'⟩) 2 P := memLp_two_of_isAffineMap (isAffineMap_zFin _)
        have hWm : MemLp (wFin ⟨j, hm'⟩) 2 P := memLp_two_of_isAffineMap (isAffineMap_wFin _)
        have hEW : cov[kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩, wFin ⟨j, hm'⟩; P] = 0 :=
          cov_kfErrFin_wFin_eq_zero a c kW lamSeq kZSeq le_rfl
        have hEZ : cov[kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩, zFin ⟨j, hm'⟩; P] = 0 :=
          cov_kfErrFin_zFin_eq_zero a c kW lamSeq kZSeq le_rfl
        have hWZ : cov[wFin ⟨j, hm'⟩, zFin ⟨j, hm'⟩; P] = 0 := cov_wFin_zFin kW kZSeq _ _
        have hIeq : kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩ = fun ω ↦
            C * kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩ ω +
              1 * zFin ⟨j, hm'⟩ ω + 1 * wFin ⟨j, hm'⟩ ω := by
          ext ω; simp [kfInnovFin_apply, C]
        have hEI : cov[kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩,
            kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩; P] = C * K := by
          rw [hIeq, cov_linear3_right C 1 1 hEm hEm hZm hWm, covariance_self hEm.aemeasurable,
            variance_kfErrFin hkW hkZ ⟨j, hm'⟩, hEZ, hEW]
          ring
        have hWI : cov[wFin ⟨j, hm'⟩, kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩; P] = kW := by
          rw [hIeq, cov_linear3_right C 1 1 hWm hEm hZm hWm,
            show cov[wFin ⟨j, hm'⟩, kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩; P] = 0 by
              rw [covariance_comm]; exact hEW,
            hWZ, covariance_self hWm.aemeasurable, variance_wFin hkW.le kZSeq]
          ring
        have hZI : cov[zFin ⟨j, hm'⟩, kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩; P] = kZSeq j := by
          rw [hIeq, cov_linear3_right C 1 1 hZm hEm hZm hWm,
            show cov[zFin ⟨j, hm'⟩, kfErrFin a c kW lamSeq kZSeq ⟨j, hm'⟩; P] = 0 by
              rw [covariance_comm]; exact hEZ,
            covariance_self hZm.aemeasurable, variance_zFin kW hkZ,
            show cov[zFin ⟨j, hm'⟩, wFin ⟨j, hm'⟩; P] = 0 by
              rw [covariance_comm]; exact hWZ]
          ring
        rw [cov_kfErrFin_succ_left a c kW lamSeq kZSeq hm hIj, hEI, hWI, hZI]
        simp only [errCoeff_apply, kalmanGain_apply]
        have hIdef : Ivar = C ^ 2 * K + kZSeq j + kW := rfl
        change (c - (kW + c * K * C) / Ivar * C) * (C * K) +
            (1 - (kW + c * K * C) / Ivar) * kW + -((kW + c * K * C) / Ivar) * kZSeq j = 0
        field_simp [hIpos.ne']
        rw [hIdef]
        ring

private lemma cov_kfInnovFin_ne_eq_zero {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) {t k : Fin n} (htk : t ≠ k) :
    cov[kfInnovFin a c kW lamSeq kZSeq t, kfInnovFin a c kW lamSeq kZSeq k;
      seqProb n kW kZSeq] = 0 := by
  let P := seqProb n kW kZSeq
  have haux : ∀ {u v : Fin n}, v.val < u.val →
      cov[kfInnovFin a c kW lamSeq kZSeq u, kfInnovFin a c kW lamSeq kZSeq v; P] = 0 := by
    intro u v hvu
    have hIu_eq : kfInnovFin a c kW lamSeq kZSeq u = fun ω ↦
        (lamSeq u.val + c - a) * kfErrFin a c kW lamSeq kZSeq u ω + 1 * zFin u ω + 1 * wFin u ω :=
      funext fun ω ↦ by simp [kfInnovFin_apply]
    rw [hIu_eq, cov_linear3_left (lamSeq u.val + c - a) 1 1
        (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq u))
        (memLp_two_of_isAffineMap (isAffineMap_zFin u))
        (memLp_two_of_isAffineMap (isAffineMap_wFin u))
        (memLp_two_of_isAffineMap (isAffineMap_kfInnovFin a c kW lamSeq kZSeq v)),
      cov_kfErrFin_kfInnovFin_eq_zero hkW hkZ hvu,
      cov_zFin_kfInnovFin_of_lt a c kW lamSeq kZSeq hvu,
      cov_wFin_kfInnovFin_of_lt a c kW lamSeq kZSeq hvu]
    ring
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htk) with hlt | hgt
  · rw [covariance_comm]; exact haux hlt
  · exact haux hgt

private lemma variance_kfInnovFin {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) (t : Fin n) :
    Var[kfInnovFin a c kW lamSeq kZSeq t; seqProb n kW kZSeq] =
      innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val) (kZSeq t.val) := by
  have heq : kfInnovFin a c kW lamSeq kZSeq t = fun ω ↦
      (lamSeq t.val + c - a) * kfErrFin a c kW lamSeq kZSeq t ω + 1 * zFin t ω + 1 * wFin t ω :=
    funext fun ω ↦ by simp [kfInnovFin_apply]
  rw [heq, var_linear3 (lamSeq t.val + c - a) 1 1
      (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t))
      (memLp_two_of_isAffineMap (isAffineMap_zFin t))
      (memLp_two_of_isAffineMap (isAffineMap_wFin t))
      (cov_kfErrFin_zFin_eq_zero a c kW lamSeq kZSeq le_rfl)
      (cov_kfErrFin_wFin_eq_zero a c kW lamSeq kZSeq le_rfl)
      (by rw [covariance_comm]; exact cov_wFin_zFin kW kZSeq t t),
    variance_kfErrFin hkW hkZ t, variance_zFin kW hkZ, variance_wFin hkW.le kZSeq,
    innovVar_apply]
  ring

private lemma cov_kfErrFin_kfStateHatFin_eq_zero {n : ℕ} {a c kW : ℝ} (s : ℝ)
    {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k)
    {t j : Fin n} (hjt : j.val ≤ t.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, kfStateHatFin a c s kW lamSeq kZSeq j;
      seqProb n kW kZSeq] = 0 := by
  obtain ⟨m, hm⟩ := j
  dsimp only at hjt
  induction m with
  | zero =>
      rw [show kfStateHatFin a c s kW lamSeq kZSeq ⟨0, hm⟩ = fun _ ↦ s from
        funext fun ω ↦ kfStateHatFin_zero a c s kW lamSeq kZSeq hm ω]
      exact covariance_const_right s
  | succ m ih =>
      have hm' : m < n := Nat.lt_of_succ_lt hm
      set M := kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq m) (lamSeq m) (kZSeq m)
      have heq : kfStateHatFin a c s kW lamSeq kZSeq ⟨m + 1, hm⟩ = fun ω ↦
          c * kfStateHatFin a c s kW lamSeq kZSeq ⟨m, hm'⟩ ω +
            M * kfInnovFin a c kW lamSeq kZSeq ⟨m, hm'⟩ ω :=
        funext fun ω ↦ kfStateHatFin_succ a c s kW lamSeq kZSeq hm ω
      rw [heq, cov_linear2_right c M
          (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t))
          (memLp_two_of_isAffineMap (isAffineMap_kfStateHatFin a c s kW lamSeq kZSeq ⟨m, hm'⟩))
          (memLp_two_of_isAffineMap (isAffineMap_kfInnovFin a c kW lamSeq kZSeq ⟨m, hm'⟩)),
        ih hm' (Nat.le_of_succ_le hjt),
        cov_kfErrFin_kfInnovFin_eq_zero hkW hkZ (by dsimp only; omega)]
      ring

private lemma cov_kfErrFin_kfOutputFin_eq_zero {n : ℕ} {a c kW : ℝ} (s : ℝ)
    {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k)
    {t j : Fin n} (hjt : j.val < t.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, kfOutputFin a c s kW lamSeq kZSeq j;
      seqProb n kW kZSeq] = 0 := by
  have heq : kfOutputFin a c s kW lamSeq kZSeq j = fun ω ↦
      1 * kfInnovFin a c kW lamSeq kZSeq j ω +
        (c - a) * kfStateHatFin a c s kW lamSeq kZSeq j ω := by
    ext ω; linarith [kfInnovFin_eq_output_sub a c s kW lamSeq kZSeq j ω]
  rw [heq, cov_linear2_right 1 (c - a)
      (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t))
      (memLp_two_of_isAffineMap (isAffineMap_kfInnovFin a c kW lamSeq kZSeq j))
      (memLp_two_of_isAffineMap (isAffineMap_kfStateHatFin a c s kW lamSeq kZSeq j)),
    cov_kfErrFin_kfInnovFin_eq_zero hkW hkZ hjt,
    cov_kfErrFin_kfStateHatFin_eq_zero s hkW hkZ hjt.le]
  ring

/-- Independence of the Kalman estimation error $E_t$ from past channel outputs $Y^{t-1}$. -/
theorem indepFun_kfErrFin_pastOutput {n : ℕ} {a c kW : ℝ} (s : ℝ) {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) (t : Fin n) :
    IndepFun (kfErrFin a c kW lamSeq kZSeq t)
      (fun ω (j : Fin t) ↦ kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩ ω)
      (seqProb n kW kZSeq) := by
  have hgauss := hasGaussianLaw_prod_pi_of_isAffineMap (P := seqProb n kW kZSeq)
    (X := fun (_ : Fin 1) ↦ kfErrFin a c kW lamSeq kZSeq t)
    (Y := fun (j : Fin t.val) ↦
      kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩)
    (fun _ ↦ isAffineMap_kfErrFin a c kW lamSeq kZSeq t)
    (fun j ↦ isAffineMap_kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩)
  have hind := hgauss.indepFun_of_covariance_eval fun _ j ↦
    cov_kfErrFin_kfOutputFin_eq_zero s hkW hkZ j.isLt
  exact hind.comp (measurable_pi_apply 0) measurable_id

private lemma measurable_kfStateHatFin_pastOutput {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (k : ℕ) (hk : k < n) :
    Measurable[MeasurableSpace.comap
        (fun (ω : OmegaFin n) (j : Fin k) ↦
          kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt hk⟩ ω) inferInstance]
      (kfStateHatFin a c s kW lamSeq kZSeq ⟨k, hk⟩) := by
  induction k with
  | zero =>
      rw [show kfStateHatFin a c s kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ s from
        funext fun ω ↦ kfStateHatFin_zero a c s kW lamSeq kZSeq hk ω]
      exact measurable_const
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      let fPast : OmegaFin n → (Fin k → ℝ) := fun ω j ↦
        kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt hk'⟩ ω
      let fCurr : OmegaFin n → (Fin (k + 1) → ℝ) := fun ω j ↦
        kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt hk⟩ ω
      have hle : MeasurableSpace.comap fPast inferInstance ≤
          MeasurableSpace.comap fCurr inferInstance := by
        have hcomp : fPast = (fun (v : Fin (k + 1) → ℝ) (j : Fin k) ↦ v (Fin.castSucc j)) ∘
            fCurr := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)).comap_le
      have hS_curr : Measurable[MeasurableSpace.comap fCurr inferInstance]
          (kfStateHatFin a c s kW lamSeq kZSeq ⟨k, hk'⟩) :=
        (ih hk').mono hle le_rfl
      have hY_curr : Measurable[MeasurableSpace.comap fCurr inferInstance]
          (kfOutputFin a c s kW lamSeq kZSeq ⟨k, hk'⟩) := by
        have hcomp : kfOutputFin a c s kW lamSeq kZSeq ⟨k, hk'⟩ =
            (fun (v : Fin (k + 1) → ℝ) ↦ v ⟨k, Nat.lt_succ_self k⟩) ∘ fCurr := rfl
        rw [hcomp]
        exact (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp
          (measurable_iff_comap_le.mpr le_rfl)
      have heq : kfStateHatFin a c s kW lamSeq kZSeq ⟨k + 1, hk⟩ = fun ω ↦
          (c - kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              (c - a)) * kfStateHatFin a c s kW lamSeq kZSeq ⟨k, hk'⟩ ω +
            kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              kfOutputFin a c s kW lamSeq kZSeq ⟨k, hk'⟩ ω := by
        ext ω
        rw [kfStateHatFin_succ a c s kW lamSeq kZSeq hk ω,
          kfInnovFin_eq_output_sub a c s kW lamSeq kZSeq ⟨k, hk'⟩ ω]
        ring
      rw [heq]
      exact (hS_curr.const_mul _).add (hY_curr.const_mul _)

private lemma integrable_kfStateHatFin {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : Integrable (kfStateHatFin a c s kW lamSeq kZSeq t) (seqProb n kW kZSeq) :=
  (memLp_two_of_isAffineMap (isAffineMap_kfStateHatFin a c s kW lamSeq kZSeq t)).integrable
    one_le_two

private lemma integrable_kfErrFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) : Integrable (kfErrFin a c kW lamSeq kZSeq t) (seqProb n kW kZSeq) :=
  (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t)).integrable one_le_two

private lemma measurable_kfErrFin_amb {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    Measurable (kfErrFin a c kW lamSeq kZSeq t) :=
  measurable_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t)

private lemma measurable_kfOutputFin_past_amb {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    (t : Fin n) :
    Measurable (fun (ω : OmegaFin n) (j : Fin t) ↦
      kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩ ω) :=
  measurable_pi_iff.mpr fun j ↦
    measurable_of_isAffineMap
      (isAffineMap_kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩)

/-- Conditional expectation optimality of the Kalman filter:
$\mathbb{E}[S_t \mid Y^{t-1}] = \widehat{S}_t$ almost surely under `seqProb`. -/
theorem condExp_armaStateFin_eq_kfStateHatFin {n : ℕ} {a c kW : ℝ} (s : ℝ)
    {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) (t : Fin n) :
    (seqProb n kW kZSeq)[armaStateFin s c t |
        MeasurableSpace.comap
          (fun ω (j : Fin t) ↦
            kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩ ω)
          inferInstance] =ᵐ[seqProb n kW kZSeq]
      kfStateHatFin a c s kW lamSeq kZSeq t := by
  let P := seqProb n kW kZSeq
  let fY : OmegaFin n → (Fin t → ℝ) := fun ω (j : Fin t) ↦
    kfOutputFin a c s kW lamSeq kZSeq ⟨j.val, lt_trans j.isLt t.isLt⟩ ω
  let mY : MeasurableSpace (OmegaFin n) := MeasurableSpace.comap fY inferInstance
  let mE : MeasurableSpace (OmegaFin n) :=
    MeasurableSpace.comap (kfErrFin a c kW lamSeq kZSeq t) inferInstance
  have hmY_le : mY ≤ (MeasurableSpace.pi : MeasurableSpace (OmegaFin n)) :=
    (measurable_kfOutputFin_past_amb a c s kW lamSeq kZSeq t).comap_le
  have hmE_le : mE ≤ (MeasurableSpace.pi : MeasurableSpace (OmegaFin n)) :=
    (measurable_kfErrFin_amb a c kW lamSeq kZSeq t).comap_le
  have hShat_meas : StronglyMeasurable[mY] (kfStateHatFin a c s kW lamSeq kZSeq t) :=
    (measurable_kfStateHatFin_pastOutput a c s kW lamSeq kZSeq t.val t.isLt).stronglyMeasurable
  have hShat_int : Integrable (kfStateHatFin a c s kW lamSeq kZSeq t) P :=
    integrable_kfStateHatFin a c s kW lamSeq kZSeq t
  have hErr_int : Integrable (kfErrFin a c kW lamSeq kZSeq t) P :=
    integrable_kfErrFin a c kW lamSeq kZSeq t
  have hind : Indep mE mY P :=
    (IndepFun_iff_Indep _ _ P).mp (indepFun_kfErrFin_pastOutput s hkW hkZ t)
  have hcond_err : P[kfErrFin a c kW lamSeq kZSeq t | mY] =ᵐ[P] 0 := by
    have h1 := condExp_indep_eq hmE_le hmY_le
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hind
    filter_upwards [h1] with ω hω
    dsimp only [P] at hω
    rw [integral_kfErrFin_eq_zero] at hω
    exact hω
  have hcond_hat : P[kfStateHatFin a c s kW lamSeq kZSeq t | mY] =ᵐ[P]
      kfStateHatFin a c s kW lamSeq kZSeq t :=
    (condExp_of_stronglyMeasurable hmY_le hShat_meas hShat_int).eventuallyEq
  have hsplit : armaStateFin s c t =
      kfStateHatFin a c s kW lamSeq kZSeq t + kfErrFin a c kW lamSeq kZSeq t := by
    ext ω; simp [kfStateHatFin_apply]
  rw [hsplit]
  filter_upwards [condExp_add hShat_int hErr_int mY, hcond_hat, hcond_err] with ω hadd h1 h2
  simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2
  linarith

/-- Mutual independence of the Kalman innovation sequence $(I_t)_{t < n}$. -/
theorem iIndepFun_kfInnovFin {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) :
    iIndepFun (fun t ω ↦ kfInnovFin a c kW lamSeq kZSeq t ω) (seqProb n kW kZSeq) := by
  have hgauss : HasGaussianLaw (fun ω (t : Fin n) ↦ kfInnovFin a c kW lamSeq kZSeq t ω)
      (seqProb n kW kZSeq) :=
    (hasGaussianLaw_toLp_of_isAffineMap
      (fun t ↦ isAffineMap_kfInnovFin a c kW lamSeq kZSeq t)).map_equiv
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  exact hgauss.iIndepFun_of_covariance_eq_zero fun t k htk ↦
    cov_kfInnovFin_ne_eq_zero hkW hkZ htk

/-- Marginal Gaussian law of each Kalman innovation
$I_t \sim \mathcal{N}(0, \mathrm{innovVar}(K_t, \Lambda_t, K_{Z,t}))$. -/
theorem hasLaw_kfInnovFin {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) (t : Fin n) :
    HasLaw (kfInnovFin a c kW lamSeq kZSeq t)
      (gaussianReal 0
        (innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val)
          (kZSeq t.val)).toNNReal)
      (seqProb n kW kZSeq) := by
  have hgauss := hasGaussianLaw_of_isAffineMap (P := seqProb n kW kZSeq)
    (isAffineMap_kfInnovFin a c kW lamSeq kZSeq t)
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, integral_kfInnovFin_eq_zero, variance_kfInnovFin hkW hkZ t]

/-- Average expected squared channel input equals `seqPower`. -/
theorem seqPower_eq_avg_integral_sq {n : ℕ} {a c kW : ℝ} {lamSeq kZSeq : ℕ → ℝ}
    (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) :
    (1 / (n : ℝ)) * ∑ t : Fin n, ∫ ω, (kfInputFin a c kW lamSeq kZSeq t ω) ^ 2 ∂seqProb n kW kZSeq =
      seqPower n a c kW lamSeq kZSeq := by
  let P := seqProb n kW kZSeq
  rw [seqPower_apply, one_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have heq : kfInputFin a c kW lamSeq kZSeq t =
      fun ω ↦ lamSeq t.val * kfErrFin a c kW lamSeq kZSeq t ω + 1 * zFin t ω :=
    funext fun ω ↦ by simp [kfInputFin_apply]
  have hvarX : Var[kfInputFin a c kW lamSeq kZSeq t; P] =
      lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val := by
    rw [heq, var_linear2 (lamSeq t.val) 1
        (memLp_two_of_isAffineMap (isAffineMap_kfErrFin a c kW lamSeq kZSeq t))
        (memLp_two_of_isAffineMap (isAffineMap_zFin t))
        (cov_kfErrFin_zFin_eq_zero a c kW lamSeq kZSeq le_rfl),
      variance_kfErrFin hkW hkZ t, variance_zFin kW hkZ]; ring
  have hsq : ∫ ω, (kfInputFin a c kW lamSeq kZSeq t ω) ^ 2 ∂P =
      Var[kfInputFin a c kW lamSeq kZSeq t; P] := by
    have hv := variance_eq_integral (memLp_two_of_isAffineMap (P := P)
      (isAffineMap_kfInputFin a c kW lamSeq kZSeq t)).aemeasurable
    rw [integral_kfInputFin_eq_zero] at hv; simpa only [sub_zero] using hv.symm
  rw [hsq, hvarX]

private lemma map_toLp_zeroMean_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsGaussian P]
    {n : ℕ} (X : Fin n → E → ℝ) (hX : ∀ t, IsAffineMap (X t)) (D : Fin n → ℝ)
    (hD : ∀ t, 0 ≤ D t) (hmean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t, Var[X t; P] = D t) (hcov : ∀ {i j}, i ≠ j → cov[X i, X j; P] = 0) :
    P.map (WithLp.toLp 2 ∘ fun ω t ↦ X t ω) = multivariateGaussian 0 (Matrix.diagonal D) := by
  let U : E → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ∘ fun ω t ↦ X t ω
  have hU_gauss : HasGaussianLaw U P := hasGaussianLaw_toLp_of_isAffineMap hX
  have hU_isG : IsGaussian (P.map U) := hU_gauss.isGaussian_map
  change P.map U = multivariateGaussian 0 (Matrix.diagonal D)
  refine @eq_multivariateGaussian_of_isGaussian (Fin n) _ _ (P.map U) hU_isG 0 (Matrix.diagonal D)
    (Matrix.posSemidef_diagonal_iff.mpr hD) ?_ ?_
  · ext t
    have hmap : ∫ x, x ∂(P.map U) = ∫ ω, U ω ∂P :=
      integral_map (f := fun x ↦ x) hU_gauss.aemeasurable aestronglyMeasurable_id
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) t).integral_comp_comm hU_gauss.integrable
    change (∫ x, x ∂(P.map U)).ofLp t = (0 : EuclideanSpace ℝ (Fin n)).ofLp t
    rw [hmap, PiLp.zero_apply]
    change (EuclideanSpace.proj (𝕜 := ℝ) t) (∫ ω, U ω ∂P) = 0; rw [← hc]; exact hmean t
  · ext i j
    rw [TauCeti.covMatrix_apply,
      covariance_map_fun (by fun_prop) (by fun_prop) hU_gauss.aemeasurable]
    change cov[X i, X j; P] = Matrix.diagonal D i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.diagonal_apply_eq,
        covariance_self (memLp_two_of_isAffineMap (hX i)).aemeasurable, hvar i]
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact hcov hij

/-- Joint differential-entropy evaluation for the sequential Kalman-filter channel:
$h(Y^n) - h(V^n) = \mathrm{seqInfo}$. -/
theorem diffEntropy_kfOutputFin_sub_armaNoiseFin {n : ℕ} {a c : ℝ} (s : ℝ) {kW : ℝ}
    {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 < kW) (hkZ : ∀ k, 0 ≤ kZSeq k) :
    InformationTheory.multivariateDiffEntropy
        ((seqProb n kW kZSeq).map
          (WithLp.toLp 2 ∘ fun ω t ↦ kfOutputFin a c s kW lamSeq kZSeq t ω)) -
      InformationTheory.multivariateDiffEntropy
        ((seqProb n kW kZSeq).map (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω)) =
      ((seqInfo a c kW n lamSeq kZSeq : ℝ) : EReal) := by
  let P := seqProb n kW kZSeq
  let cShift : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun t : Fin n ↦ (c - a) * c ^ t.val * s
  let U_W : OmegaFin n → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ∘ fun ω t ↦ wFin t ω
  let T_V : OmegaFin n → EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω
  have hU_W_law : P.map U_W = multivariateGaussian 0 (Matrix.diagonal (fun _ : Fin n ↦ kW)) :=
    map_toLp_zeroMean_diag wFin isAffineMap_wFin (fun _ ↦ kW) (fun _ ↦ hkW.le)
      (integral_wFin kW kZSeq) (variance_wFin hkW.le kZSeq) (cov_wFin_ne kW kZSeq)
  have hT_V_eq : ∀ ω, T_V ω = (armaLowerMat n c (c - a) (fun _ ↦ 1)).toEuclideanLin (U_W ω) +
      cShift := by
    intro ω; ext t
    simpa [T_V, U_W, cShift, armaNoiseFin_apply, armaStateFin_def] using
      (armaLowerMat_mulVec n s c (c - a) (fun _ ↦ 1) (fun j ↦ wFin j ω) t).symm
  have hV_ent := diffEntropy_lowerUnitriangular_affine (P := P) (U := U_W) (T := T_V)
    (fun _ ↦ hkW) (armaLowerMat_isLowerTriangular n c (c - a) _)
    (armaLowerMat_diag n c (c - a) _) cShift
    (measurable_toLp_of_isAffineMap isAffineMap_wFin) hU_W_law hT_V_eq
  let D_I : Fin n → ℝ := fun t ↦
    innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val) (kZSeq t.val)
  have hD_I_pos : ∀ t, 0 < D_I t := fun t ↦
    innovVar_pos hkW (dreSeq_nonneg hkW le_rfl hkZ t.val) (hkZ t.val)
  let U_I : OmegaFin n → EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ∘ fun ω t ↦ kfInnovFin a c kW lamSeq kZSeq t ω
  let T_Y : OmegaFin n → EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 ∘ fun ω t ↦ kfOutputFin a c s kW lamSeq kZSeq t ω
  let Mseq : ℕ → ℝ := fun k ↦
    kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)
  have hU_I_law : P.map U_I = multivariateGaussian 0 (Matrix.diagonal D_I) :=
    map_toLp_zeroMean_diag (kfInnovFin a c kW lamSeq kZSeq)
      (fun t ↦ isAffineMap_kfInnovFin a c kW lamSeq kZSeq t) D_I (fun t ↦ (hD_I_pos t).le)
      (integral_kfInnovFin_eq_zero a c kW lamSeq kZSeq) (variance_kfInnovFin hkW hkZ)
      (cov_kfInnovFin_ne_eq_zero hkW hkZ)
  have hShat_rep : ∀ (k : ℕ) (hk : k < n) (ω : OmegaFin n),
      kfStateHatFin a c s kW lamSeq kZSeq ⟨k, hk⟩ ω = armaStateSeq s c
        (fun j ↦ if hj : j < n then Mseq j * kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩ ω else 0)
        k := by
    intro k hk ω; induction k with
    | zero => simp
    | succ k ih =>
        have hk' : k < n := Nat.lt_of_succ_lt hk
        rw [kfStateHatFin_succ a c s kW lamSeq kZSeq hk ω, ih hk', armaStateSeq_succ,
          dite_eq_left hk']
  have hT_Y_eq : ∀ ω, T_Y ω = (armaLowerMat n c (c - a) Mseq).toEuclideanLin (U_I ω) +
      cShift := by
    intro ω; ext t
    have hY_eq : kfOutputFin a c s kW lamSeq kZSeq t ω =
        (c - a) * kfStateHatFin a c s kW lamSeq kZSeq t ω +
          kfInnovFin a c kW lamSeq kZSeq t ω := by
      linarith [kfInnovFin_eq_output_sub a c s kW lamSeq kZSeq t ω]
    have hmul := armaLowerMat_mulVec n s c (c - a) Mseq
      (fun j ↦ kfInnovFin a c kW lamSeq kZSeq j ω) t
    have hlhs : (T_Y ω).ofLp t = (c - a) * armaStateSeq s c
        (fun j ↦ if hj : j < n then Mseq j * kfInnovFin a c kW lamSeq kZSeq ⟨j, hj⟩ ω else 0)
        t.val + kfInnovFin a c kW lamSeq kZSeq t ω := by
      change kfOutputFin a c s kW lamSeq kZSeq t ω = _; rw [hY_eq, hShat_rep t.val t.isLt ω]
    rw [hlhs, ← hmul]; rfl
  have hY_ent := diffEntropy_lowerUnitriangular_affine (P := P) (U := U_I) (T := T_Y)
    hD_I_pos (armaLowerMat_isLowerTriangular n c (c - a) Mseq)
    (armaLowerMat_diag n c (c - a) Mseq) cShift
    (measurable_toLp_of_isAffineMap (fun t ↦ isAffineMap_kfInnovFin a c kW lamSeq kZSeq t))
    hU_I_law hT_Y_eq
  rw [show (WithLp.toLp 2 ∘ fun ω t ↦ kfOutputFin a c s kW lamSeq kZSeq t ω) = T_Y from rfl,
    show (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω) = T_V from rfl,
    hY_ent, hV_ent, ← EReal.coe_sub, EReal.coe_eq_coe_iff, seqInfo_apply]
  have hlog_sub : (2⁻¹ * ∑ t : Fin n, Real.log (D_I t)) - (2⁻¹ * ∑ _ : Fin n, Real.log kW) =
      (1 / 2 : ℝ) * ∑ t : Fin n, Real.log (D_I t / kW) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, one_div]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦
      (Real.log_div (hD_I_pos t).ne' hkW.ne').symm)
  linarith

end SequentialKalmanProofs
end Papers.arxiv_2106_04969
