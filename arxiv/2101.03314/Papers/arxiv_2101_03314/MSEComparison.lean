module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic MSE Comparison and Performance Theorems for 2PCE vs. 3PCE

This module formalizes Section IV-C, Table I, Theorem 1, Theorem 2, Appendices D–E, and the
Section V normalized MSE (NMSE) metrics of Wei, Zhao, Zhao, and Cai, *"Channel Estimation for
IRS-aided Multiuser Communications with Reduced Error Propagation"* (`arXiv:2101.03314v1`).

## Main declarations
- Integer-division block parameters `gammaParam` and `deltaParam` and their Euclidean-division
  identities (`gammaParam_mul_add_delta`, `deltaParam_eq_mod`, `two_le_gammaParam`,
  `one_le_deltaParam`).
- Closed-form asymptotic MSE formulas for the proposed two-phase channel estimation (2PCE)
  strategy (`mseDirect1_2P`, `mseReflected1_2P`, `mseDirectK_2P_caseA`,
  `mseDirectAll_2P_caseA`, `mseScaling_2P_caseA`, `mseDirectK_2P_caseB`,
  `mseDirectAll_2P_caseB`, `mseScaling_2P_caseB_paper`, `mseScaling_2P_caseB_repaired`) and the
  benchmark three-phase channel estimation (3PCE) strategy (`mseDirectAll_3P`,
  `mseReflected1_3P`, `mseScaling_3P_caseA`, `mseScaling_3P_caseB`).
- Theorem 1 (`M ≥ N` regime): `mseDirectAll_3P_sub_caseA`, `mseDirectAll_2P_caseA_le_3P`,
  `mseDirectAll_2P_caseA_lt_3P`, `mseReflected1_2P_lt_3P`, and `mseScaling_2P_caseA_lt_3P`.
- Theorem 2 (`M < N` regime): exact direct-channel comparison
  `mseDirectAll_2P_caseB_lt_3P_iff` and `mseDirectAll_2P_caseB_lt_3P_iff_of_two_le`,
  concrete counterexamples to the published direct-channel condition and scaling-factor MSE
  formula (`mseDirectAll_3P_lt_2P_caseB_counterexample_M2`,
  `mseDirectAll_3P_lt_2P_caseB_counterexample_M1`,
  `mseScaling_3P_lt_2P_caseB_paper_counterexample`,
  `mseScaling_2P_caseB_paper_neg_counterexample`, `appendixE_Bkb_neg_counterexample`), and the
  sharp repaired scaling-factor inequality `mseScaling_2P_caseB_repaired_lt_3P`.
- Section V normalized MSE metrics `nmseDirect` and `nmseReflected`, non-negativity, and
  invariance under common positive scalar factors (`nmseDirect_smul`, `nmseReflected_smul`,
  `nmseDirect1_2P_invariant_M`, `nmseReflected1_2P_invariant_M`).

## Source correspondence
- Section III-B2 & IV-B2: `gammaParam` ($\gamma = \lfloor (M+N)/M \rfloor$) and `deltaParam`
  ($\delta = N - (\gamma-1)M$).
- Section IV-A & IV-B: `mseDirect1_2P`, `mseReflected1_2P`, `mseDirectK_2P_caseA`,
  `mseScaling_2P_caseA`, `mseDirectK_2P_caseB`, and `mseScaling_2P_caseB_paper`.
- Section IV-C, Table I: `mseDirectAll_3P`, `mseReflected1_3P`, `mseScaling_3P_caseA`, and
  `mseScaling_3P_caseB`.
- Section IV-C, Theorem 1 & Appendix D: `mseDirectAll_3P_sub_caseA`,
  `mseDirectAll_2P_caseA_le_3P`, `mseReflected1_2P_lt_3P`, and `mseScaling_2P_caseA_lt_3P`.
- Section IV-C, Theorem 2 & Appendix E: `mseDirectAll_3P_sub_caseB`,
  `mseDirectAll_2P_caseB_lt_3P_iff`, `mseDirectAll_2P_caseB_lt_3P_iff_of_two_le`,
  counterexamples, and `mseScaling_2P_caseB_repaired_lt_3P`.
- Section V: `nmseDirect`, `nmseReflected`, and antenna-count invariance of single-user NMSEs.

## Formalization notes
1. **Direct-channel condition in Theorem 2 (`arXiv:2101.03314v1`, Section IV-C, Theorem 2) and
   Appendix E**: Theorem 2 states $\gamma < K + 2$ (a transposition of $K < \gamma + 2$ from
   Appendix E), which fails e.g. at $(M, N, K) = (2, 3, 5)$ where $\gamma = 2 < 7$ yet
   $\epsilon_{d,\text{3P}} < \epsilon_{d,\text{2P}}^b$. Moreover, Appendix E's condition
   $K < \gamma + 2$ is equivalent to the exact inequality $(K - 1)(N + 1) < N(\gamma + 1)$ only
   for $M \ge 2$; at $(M, N, K) = (1, 2, 4)$ we have $\gamma = 3$ and $K = 4 < 5$, yet
   $(4 - 1)(2 + 1) = 9 > 8 = 2(3 + 1)$ and $\epsilon_{d,\text{3P}} < \epsilon_{d,\text{2P}}^b$.
2. **Asymptotic scaling-factor MSE in the $M < N$ regime (`arXiv:2101.03314v1`, Section IV-B2
   & Appendix C/E)**: The published formula `mseScaling_2P_caseB_paper` uses miscomputed
   block-pseudoinverse weights $E_{Q,n}$, which can become negative (e.g. at $M = 40, N = 41,
   K = 2, p = \sigma^2 = l^{\text{UI}}_1 = l^{\text{IB}} = 1$ with unit second moments
   $s_{\mu,1} = 1, s_{\mu,\text{mid}} = 39, s_{\mu,\text{tail}} = 1$) and can exceed the 3PCE
   asymptotic MSE $\epsilon_{\bm{\mu}_k,\text{3P}}^b$ (e.g. at $M = 40, N = 41, K = 2,
   p = \sigma^2 = l^{\text{UI}}_1 = l^{\text{IB}} = 1, s_{\mu,1} = s_{\mu,\text{mid}} = 1,
   s_{\mu,\text{tail}} = 100$, or at $M = 20, N = 21, K = 2, p = \sigma^2 = l^{\text{IB}} = 1,
   l^{\text{UI}}_1 = 1/20, s_{\mu,1} = 1, s_{\mu,\text{mid}} = s_{\mu,\text{tail}} = 0$). Using
   the exact Moore-Penrose pseudoinverse weights $E_{Q,n} = 1/M$ ($n < \gamma$) and
   $E_{Q,\gamma} = 1/\delta$ yields `mseScaling_2P_caseB_repaired`, which is strictly smaller
   than `mseScaling_3P_caseB` for all $1 \le M < N$ and $K \ge 2$.
3. **Intermediate term $B_{k,b}$ in Appendix E (`arXiv:2101.03314v1`, Appendix E)**: Appendix E
   asserts $B_{k,b} > 0$, which fails when $N = 2$ and $K \ge 3$ for sufficiently large $\sigma^2$
   (e.g. $M = 1, N = 2, K = 5, p = l^{\text{UI}}_1 = l^{\text{IB}} = 1, \sigma^2 = 10$, giving
   $B_{k,b} = -4/13 < 0$). Grouping $A_{k,b} + B_{k,b} > 0$ repairs the proof for all $N \ge 2$
   and $K \ge 2$.
4. **Boundary $N = 1$ direct-channel MSE equality in Theorem 1 (`arXiv:2101.03314v1`, Section IV-C,
   Theorem 1, line 1405, vs. Appendix D, line 1963)**: Theorem 1 states that for $M \ge N$ the 2PCE
   strategy has strictly lower MSEs for all channels, whereas at $N = 1$ the total direct-channel
   MSE equals the 3PCE direct-channel MSE (`mseDirectAll_2P_caseA_eq_3P_of_N_eq_one`, matching
   `\ge 0` in Appendix D line 1963); strict inequality holds for all $2 \le N \le M$
   (`mseDirectAll_2P_caseA_lt_3P`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03314

/-! ### Integer Division Parameters -/

/-- Block count parameter $\gamma = \lfloor (M + N) / M \rfloor$ for Phase II when $M < N$. -/
def gammaParam (M N : ℕ) : ℕ :=
  (M + N) / M

/-- Remainder reflecting-element count $\delta = N - (\gamma - 1) M$ in the final Phase II block. -/
def deltaParam (M N : ℕ) : ℕ :=
  N - (gammaParam M N - 1) * M

/-- Definitional unfolding of `gammaParam`. -/
theorem gammaParam_def (M N : ℕ) : gammaParam M N = (M + N) / M := rfl

/-- Definitional unfolding of `deltaParam`. -/
theorem deltaParam_def (M N : ℕ) : deltaParam M N = N - (gammaParam M N - 1) * M := rfl

/-- For $M \ge 1$, $\gamma = 1 + \lfloor N / M \rfloor$. -/
theorem gammaParam_eq_one_add_div {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    gammaParam M N = 1 + N / M := by
  have h1 : M + N = N + 1 * M := by omega
  rw [gammaParam, h1, Nat.add_mul_div_right N 1 hM, Nat.add_comm]

/-- For $M \ge 1$, $\delta = N \bmod M$. -/
theorem deltaParam_eq_mod {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    deltaParam M N = N % M := by
  have hsub : gammaParam M N - 1 = N / M := by
    rw [gammaParam_eq_one_add_div hM, Nat.add_sub_cancel_left]
  rw [deltaParam, hsub, Nat.mul_comm]
  exact Nat.sub_eq_of_eq_add ((Nat.div_add_mod N M).symm.trans (Nat.add_comm _ _))

/-- Euclidean division identity $(\gamma - 1) M + \delta = N$ for $M \ge 1$. -/
theorem gammaParam_mul_add_delta {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    (gammaParam M N - 1) * M + deltaParam M N = N := by
  have hsub : gammaParam M N - 1 = N / M := by
    rw [gammaParam_eq_one_add_div hM, Nat.add_sub_cancel_left]
  rw [hsub, deltaParam_eq_mod hM N, Nat.mul_comm, Nat.div_add_mod]

/-- For $M \ge 1$, $\gamma \ge 1$. -/
theorem one_le_gammaParam {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    1 ≤ gammaParam M N := by
  rw [gammaParam_eq_one_add_div hM]
  exact Nat.le_add_right 1 (N / M)

/-- For $1 \le M < N$, $\gamma \ge 2$. -/
theorem two_le_gammaParam {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    2 ≤ gammaParam M N := by
  have h1 : 1 ≤ N / M := Nat.div_pos (by omega) hM
  rw [gammaParam_eq_one_add_div hM]
  exact Nat.add_le_add_left h1 1

/-- For $M \ge 1$ and $M \nmid N$, the remainder block size satisfies $\delta \ge 1$. -/
theorem one_le_deltaParam {M N : ℕ} (hM : 1 ≤ M) (hndvd : ¬ M ∣ N) :
    1 ≤ deltaParam M N := by
  rw [deltaParam_eq_mod hM N]
  have hne : N % M ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- For $M \ge 1$, the remainder block size satisfies $\delta < M$. -/
theorem deltaParam_lt {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    deltaParam M N < M := by
  rw [deltaParam_eq_mod hM N]
  exact Nat.mod_lt N hM

/-- For $2 \le M < N$, $\gamma < N$. -/
theorem gammaParam_lt_of_two_le {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N) :
    gammaParam M N < N := by
  have h1 : 1 ≤ M := by omega
  have hg : 2 ≤ gammaParam M N := two_le_gammaParam h1 hMN
  have heq : (gammaParam M N - 1) * M + deltaParam M N = N := gammaParam_mul_add_delta h1 N
  have hmul : (gammaParam M N - 1) * 2 ≤ (gammaParam M N - 1) * M :=
    Nat.mul_le_mul_left (gammaParam M N - 1) hM
  have hle : (gammaParam M N - 1) * 2 ≤ N :=
    le_trans hmul (le_trans (Nat.le_add_right _ _) heq.le)
  omega

/-- Real-valued form of $(\gamma - 1) M + \delta = N$ for $M \ge 1$. -/
theorem gammaParam_mul_add_delta_real {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ((gammaParam M N : ℝ) - 1) * (M : ℝ) + (deltaParam M N : ℝ) = (N : ℝ) := by
  have hg : 1 ≤ gammaParam M N := one_le_gammaParam hM N
  have hnat : (gammaParam M N - 1) * M + deltaParam M N = N := gammaParam_mul_add_delta hM N
  have hcast : (((gammaParam M N - 1) * M + deltaParam M N : ℕ) : ℝ) = (N : ℝ) :=
    congrArg Nat.cast hnat
  push_cast [Nat.cast_sub hg] at hcast
  exact hcast

/-! ### Asymptotic MSE Formulas for 2PCE and 3PCE -/

/-- Exact 2PCE MSE for estimating the typical user's direct channel $\mathbf{h}_{d,1}$. -/
noncomputable def mseDirect1_2P (M N : ℕ) (p σSq : ℝ) : ℝ :=
  M * σSq / (p * (N + 1))

/-- Definitional unfolding of `mseDirect1_2P`. -/
theorem mseDirect1_2P_def (M N : ℕ) (p σSq : ℝ) :
    mseDirect1_2P M N p σSq = M * σSq / (p * (N + 1)) := rfl

/-- Exact 2PCE MSE for estimating the typical user's reflected channel $\mathbf{H}_1$. -/
noncomputable def mseReflected1_2P (M N : ℕ) (p σSq : ℝ) : ℝ :=
  M * N * σSq / (p * (N + 1))

/-- Definitional unfolding of `mseReflected1_2P`. -/
theorem mseReflected1_2P_def (M N : ℕ) (p σSq : ℝ) :
    mseReflected1_2P M N p σSq = M * N * σSq / (p * (N + 1)) := rfl

/-- Exact 2PCE MSE for estimating each non-typical user's direct channel when $M \ge N$. -/
noncomputable def mseDirectK_2P_caseA (M K : ℕ) (p σSq : ℝ) : ℝ :=
  M * σSq / (2 * p * (K - 1))

/-- Definitional unfolding of `mseDirectK_2P_caseA`. -/
theorem mseDirectK_2P_caseA_def (M K : ℕ) (p σSq : ℝ) :
    mseDirectK_2P_caseA M K p σSq = M * σSq / (2 * p * (K - 1)) := rfl

/-- Total 2PCE MSE for estimating all $K$ direct channels when $M \ge N$. -/
noncomputable def mseDirectAll_2P_caseA (M N K : ℕ) (p σSq : ℝ) : ℝ :=
  mseDirect1_2P M N p σSq + (K - 1) * mseDirectK_2P_caseA M K p σSq

/-- Definitional unfolding of `mseDirectAll_2P_caseA`. -/
theorem mseDirectAll_2P_caseA_def (M N K : ℕ) (p σSq : ℝ) :
    mseDirectAll_2P_caseA M N K p σSq =
      mseDirect1_2P M N p σSq + (K - 1) * mseDirectK_2P_caseA M K p σSq := rfl

/-- Asymptotic 2PCE MSE for estimating a non-typical user's scaling vector $\boldsymbol{\mu}_k$
when $M \ge N$. -/
noncomputable def mseScaling_2P_caseA (M N K : ℕ) (p σSq lUI1 lIB sMuTot : ℝ) : ℝ :=
  σSq * (N + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) +
    M * σSq * sMuTot / (N * lUI1 * lIB * p * (N + 1) + M * σSq)

/-- Definitional unfolding of `mseScaling_2P_caseA`. -/
theorem mseScaling_2P_caseA_def (M N K : ℕ) (p σSq lUI1 lIB sMuTot : ℝ) :
    mseScaling_2P_caseA M N K p σSq lUI1 lIB sMuTot =
      σSq * (N + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) +
        M * σSq * sMuTot / (N * lUI1 * lIB * p * (N + 1) + M * σSq) := rfl

/-- Exact 2PCE MSE for estimating each non-typical user's direct channel when $M < N$. -/
noncomputable def mseDirectK_2P_caseB (M N : ℕ) (p σSq : ℝ) : ℝ :=
  M * σSq / (p * (gammaParam M N + 1))

/-- Definitional unfolding of `mseDirectK_2P_caseB`. -/
theorem mseDirectK_2P_caseB_def (M N : ℕ) (p σSq : ℝ) :
    mseDirectK_2P_caseB M N p σSq = M * σSq / (p * (gammaParam M N + 1)) := rfl

/-- Total 2PCE MSE for estimating all $K$ direct channels when $M < N$. -/
noncomputable def mseDirectAll_2P_caseB (M N K : ℕ) (p σSq : ℝ) : ℝ :=
  mseDirect1_2P M N p σSq + (K - 1) * mseDirectK_2P_caseB M N p σSq

/-- Definitional unfolding of `mseDirectAll_2P_caseB`. -/
theorem mseDirectAll_2P_caseB_def (M N K : ℕ) (p σSq : ℝ) :
    mseDirectAll_2P_caseB M N K p σSq =
      mseDirect1_2P M N p σSq + (K - 1) * mseDirectK_2P_caseB M N p σSq := rfl

/-- Published 2PCE asymptotic MSE expression for estimating $\boldsymbol{\mu}_k$ when $M < N$,
using the unadjusted weights $\delta \gamma^2 + 2\gamma + 2\delta - M$ and
$M\gamma^2 + (3M-1)\gamma + \delta$. -/
noncomputable def mseScaling_2P_caseB_paper
    (M N : ℕ) (p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ) : ℝ :=
  let γ : ℝ := gammaParam M N
  let δ : ℝ := deltaParam M N
  let w₁ : ℝ := δ * γ ^ 2 + 2 * γ + 2 * δ - M
  let w₂ : ℝ := M * γ ^ 2 + (3 * M - 1) * γ + δ
  σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) +
    w₁ * σSq * (sMu1 + sMuMid) /
      (p * δ * (γ + 1) ^ 2 * (N + 1) * lUI1 * lIB + w₁ * σSq) +
    w₂ * σSq * sMuTail /
      (p * δ * (γ + 1) ^ 2 * (N + 1) * lUI1 * lIB + w₂ * σSq)

/-- Definitional unfolding of `mseScaling_2P_caseB_paper`. -/
theorem mseScaling_2P_caseB_paper_def
    (M N : ℕ) (p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ) :
    mseScaling_2P_caseB_paper M N p σSq lUI1 lIB sMu1 sMuMid sMuTail =
      let γ : ℝ := gammaParam M N
      let δ : ℝ := deltaParam M N
      let w₁ : ℝ := δ * γ ^ 2 + 2 * γ + 2 * δ - M
      let w₂ : ℝ := M * γ ^ 2 + (3 * M - 1) * γ + δ
      σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) +
        w₁ * σSq * (sMu1 + sMuMid) /
          (p * δ * (γ + 1) ^ 2 * (N + 1) * lUI1 * lIB + w₁ * σSq) +
        w₂ * σSq * sMuTail /
          (p * δ * (γ + 1) ^ 2 * (N + 1) * lUI1 * lIB + w₂ * σSq) := rfl

/-- Repaired 2PCE asymptotic MSE expression for estimating $\boldsymbol{\mu}_k$ when $M < N$,
obtained from the exact Moore-Penrose pseudoinverse weights $E_{Q,n} = 1/M$ ($n < \gamma$) and
$E_{Q,\gamma} = 1/\delta$. -/
noncomputable def mseScaling_2P_caseB_repaired
    (M N : ℕ) (p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ) : ℝ :=
  σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) +
    σSq * (sMu1 + sMuMid) / (p * (N + 1) * lUI1 * lIB + σSq) +
    M * σSq * sMuTail / (p * deltaParam M N * (N + 1) * lUI1 * lIB + M * σSq)

/-- Definitional unfolding of `mseScaling_2P_caseB_repaired`. -/
theorem mseScaling_2P_caseB_repaired_def
    (M N : ℕ) (p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ) :
    mseScaling_2P_caseB_repaired M N p σSq lUI1 lIB sMu1 sMuMid sMuTail =
      σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) +
        σSq * (sMu1 + sMuMid) / (p * (N + 1) * lUI1 * lIB + σSq) +
        M * σSq * sMuTail / (p * deltaParam M N * (N + 1) * lUI1 * lIB + M * σSq) := rfl

/-- Contribution to the second-moment error term from a block pseudoinverse weight $E_{Q,n}$. -/
noncomputable def scalingTermFromEQWeight
    (M N : ℕ) (p σSq lUI1 lIB eqWeight sMu : ℝ) : ℝ :=
  M * σSq * eqWeight * sMu / (p * (N + 1) * lUI1 * lIB + M * σSq * eqWeight)

/-- Definitional unfolding of `scalingTermFromEQWeight`. -/
theorem scalingTermFromEQWeight_def
    (M N : ℕ) (p σSq lUI1 lIB eqWeight sMu : ℝ) :
    scalingTermFromEQWeight M N p σSq lUI1 lIB eqWeight sMu =
      M * σSq * eqWeight * sMu / (p * (N + 1) * lUI1 * lIB + M * σSq * eqWeight) := rfl

/-- Evaluating `scalingTermFromEQWeight` at the exact non-final block weight $E_{Q,n} = 1/M$
yields the first second-moment term of `mseScaling_2P_caseB_repaired`. -/
theorem scalingTermFromEQWeight_mid {M : ℕ} (hM : 1 ≤ M)
    (N : ℕ) (p σSq lUI1 lIB sMu : ℝ) :
    scalingTermFromEQWeight M N p σSq lUI1 lIB (1 / (M : ℝ)) sMu =
      σSq * sMu / (p * (N + 1) * lUI1 * lIB + σSq) := by
  have hM' : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact this.ne'
  unfold scalingTermFromEQWeight
  field_simp [hM']

/-- Evaluating `scalingTermFromEQWeight` at the exact final block weight $E_{Q,\gamma} = 1/\delta$
yields the tail second-moment term of `mseScaling_2P_caseB_repaired`. -/
theorem scalingTermFromEQWeight_tail {M N : ℕ} (hM : 1 ≤ M) (hndvd : ¬ M ∣ N)
    (p σSq lUI1 lIB sMu : ℝ) :
    scalingTermFromEQWeight M N p σSq lUI1 lIB (1 / (deltaParam M N : ℝ)) sMu =
      M * σSq * sMu / (p * deltaParam M N * (N + 1) * lUI1 * lIB + M * σSq) := by
  have hδ' : (deltaParam M N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (deltaParam M N : ℝ) := by exact_mod_cast one_le_deltaParam hM hndvd
    exact this.ne'
  unfold scalingTermFromEQWeight
  field_simp [hδ']

/-- Benchmark 3PCE MSE for estimating all $K$ direct channels. -/
noncomputable def mseDirectAll_3P (M : ℕ) (p σSq : ℝ) : ℝ :=
  M * σSq / p

/-- Definitional unfolding of `mseDirectAll_3P`. -/
theorem mseDirectAll_3P_def (M : ℕ) (p σSq : ℝ) :
    mseDirectAll_3P M p σSq = M * σSq / p := rfl

/-- Benchmark 3PCE MSE for estimating the typical user's reflected channel $\mathbf{H}_1$. -/
noncomputable def mseReflected1_3P (M K : ℕ) (p σSq : ℝ) : ℝ :=
  (1 + K) * M * σSq / (p * K)

/-- Definitional unfolding of `mseReflected1_3P`. -/
theorem mseReflected1_3P_def (M K : ℕ) (p σSq : ℝ) :
    mseReflected1_3P M K p σSq = (1 + K) * M * σSq / (p * K) := rfl

/-- Benchmark 3PCE asymptotic MSE for estimating $\boldsymbol{\mu}_k$ when $M \ge N$. -/
noncomputable def mseScaling_3P_caseA
    (M N K : ℕ) (p σSq lUI1 lIB sMu1 sMuRest : ℝ) : ℝ :=
  N * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) +
    K * (1 + K) * N * σSq /
      (K * (K + N) * M * σSq + p * M * N * K ^ 2 * lUI1 * lIB) +
    (K + N) * M * σSq * sMu1 / (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) +
    M * σSq * sMuRest / (p * N ^ 2 * lUI1 * lIB + M * σSq)

/-- Definitional unfolding of `mseScaling_3P_caseA`. -/
theorem mseScaling_3P_caseA_def
    (M N K : ℕ) (p σSq lUI1 lIB sMu1 sMuRest : ℝ) :
    mseScaling_3P_caseA M N K p σSq lUI1 lIB sMu1 sMuRest =
      N * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) +
        K * (1 + K) * N * σSq /
          (K * (K + N) * M * σSq + p * M * N * K ^ 2 * lUI1 * lIB) +
        (K + N) * M * σSq * sMu1 / (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) +
        M * σSq * sMuRest / (p * N ^ 2 * lUI1 * lIB + M * σSq) := rfl

/-- Benchmark 3PCE asymptotic MSE for estimating $\boldsymbol{\mu}_k$ when $M < N$. -/
noncomputable def mseScaling_3P_caseB
    (M N K : ℕ) (p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ) : ℝ :=
  K * (1 + K) * N * σSq /
      (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) +
    N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq) +
    M * σSq * sMuMid / (p * N * M * lUI1 * lIB + M * σSq) +
    (K + N) * M * σSq * sMu1 / (p * K * N * M * lUI1 * lIB + (K + N) * M * σSq) +
    M * σSq * sMuTail / (p * N * deltaParam M N * lUI1 * lIB + M * σSq)

/-- Definitional unfolding of `mseScaling_3P_caseB`. -/
theorem mseScaling_3P_caseB_def
    (M N K : ℕ) (p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ) :
    mseScaling_3P_caseB M N K p σSq lUI1 lIB sMu1 sMuMid sMuTail =
      K * (1 + K) * N * σSq /
          (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) +
        N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq) +
        M * σSq * sMuMid / (p * N * M * lUI1 * lIB + M * σSq) +
        (K + N) * M * σSq * sMu1 / (p * K * N * M * lUI1 * lIB + (K + N) * M * σSq) +
        M * σSq * sMuTail / (p * N * deltaParam M N * lUI1 * lIB + M * σSq) := rfl

/-! ### Private Algebraic Helpers -/

private lemma div_sub_div_pos_of_lt {num d₁ d₂ : ℝ}
    (hnum : 0 < num) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hlt : d₁ < d₂) :
    0 < num / d₁ - num / d₂ := by
  rw [sub_pos, div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

private lemma div_sub_div_nonneg_of_le {num d₁ d₂ : ℝ}
    (hnum : 0 ≤ num) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hle : d₁ ≤ d₂) :
    0 ≤ num / d₁ - num / d₂ := by
  rw [sub_nonneg, div_le_div_iff₀ hd₂ hd₁]
  nlinarith

private lemma inv_add_inv_ge_four_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a + b) ≤ 1 / a + 1 / b := by
  have hab : 0 < a + b := by linarith
  have h1 : 1 / a + 1 / b = (a + b) / (a * b) := by
    field_simp
    ring
  rw [h1, div_le_div_iff₀ hab (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

/-! ### Comparison in the $M \ge N$ Regime -/

/-- Exact difference between 3PCE and 2PCE total direct-channel MSE when $M \ge N$. -/
theorem mseDirectAll_3P_sub_caseA {M N K : ℕ} {p σSq : ℝ}
    (hK : 2 ≤ K) (hp : 0 < p) :
    mseDirectAll_3P M p σSq - mseDirectAll_2P_caseA M N K p σSq =
      (M * σSq / p) * (1 / 2 - 1 / ((N : ℝ) + 1)) := by
  have hK' : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hN' : (N : ℝ) + 1 ≠ 0 := by positivity
  have hp' : p ≠ 0 := hp.ne'
  unfold mseDirectAll_3P mseDirectAll_2P_caseA mseDirect1_2P mseDirectK_2P_caseA
  field_simp [hp', hN', hK']
  ring

/-- In the $M \ge N$ regime, the 2PCE total direct-channel MSE never exceeds the 3PCE MSE. -/
theorem mseDirectAll_2P_caseA_le_3P {M N K : ℕ} {p σSq : ℝ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (hK : 2 ≤ K) (hp : 0 < p) (hσ : 0 < σSq) :
    mseDirectAll_2P_caseA M N K p σSq ≤ mseDirectAll_3P M p σSq := by
  have hM : 1 ≤ M := le_trans hN hNM
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [← sub_nonneg, mseDirectAll_3P_sub_caseA hK hp]
  refine mul_nonneg (by positivity) ?_
  rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- In the $M \ge N$ regime with $N \ge 2$, the 2PCE total direct-channel MSE is strictly lower
than the 3PCE MSE. -/
theorem mseDirectAll_2P_caseA_lt_3P {M N K : ℕ} {p σSq : ℝ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hK : 2 ≤ K) (hp : 0 < p) (hσ : 0 < σSq) :
    mseDirectAll_2P_caseA M N K p σSq < mseDirectAll_3P M p σSq := by
  have hM : 1 ≤ M := by omega
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [← sub_pos, mseDirectAll_3P_sub_caseA hK hp]
  refine mul_pos (by positivity) ?_
  rw [sub_pos, div_lt_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- Boundary witness at $N = 1 \le M$ ($K \ge 2$, $p > 0$): the 2PCE total direct-channel MSE
equals the 3PCE total direct-channel MSE (`1 / 2 - 1 / (1 + 1) = 0`), so strict inequality fails
at $N = 1$. -/
theorem mseDirectAll_2P_caseA_eq_3P_of_N_eq_one {M K : ℕ} {p σSq : ℝ}
    (_hM : 1 ≤ M) (hK : 2 ≤ K) (hp : 0 < p) :
    mseDirectAll_2P_caseA M 1 K p σSq = mseDirectAll_3P M p σSq ∧
      ¬ mseDirectAll_2P_caseA M 1 K p σSq < mseDirectAll_3P M p σSq := by
  have hsub := mseDirectAll_3P_sub_caseA (M := M) (N := 1) (σSq := σSq) hK hp
  have heq : mseDirectAll_2P_caseA M 1 K p σSq = mseDirectAll_3P M p σSq := by
    norm_num at hsub
    linarith
  exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩

/-- The 2PCE MSE for estimating the typical user's reflected channel $\mathbf{H}_1$ is strictly
lower than the 3PCE MSE for all $M \ge 1$, $N \ge 1$, and $K \ge 2$. -/
theorem mseReflected1_2P_lt_3P {M N K : ℕ} {p σSq : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 2 ≤ K) (hp : 0 < p) (hσ : 0 < σSq) :
    mseReflected1_2P M N p σSq < mseReflected1_3P M K p σSq := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) < (K : ℝ) := by positivity
  have h1 : mseReflected1_2P M N p σSq = (M * σSq / p) * ((N : ℝ) / ((N : ℝ) + 1)) := by
    unfold mseReflected1_2P
    rw [div_mul_div_comm]
    ring
  have h2 : mseReflected1_3P M K p σSq = (M * σSq / p) * ((1 + (K : ℝ)) / (K : ℝ)) := by
    unfold mseReflected1_3P
    rw [div_mul_div_comm]
    ring
  rw [h1, h2]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_div_iff₀ (by positivity) hK']
  nlinarith

/-- First nonnegative term $A_{k,a}$ in the $M \ge N$ scaling-factor MSE difference. -/
private lemma appendixD_A_nonneg {M N K : ℕ} {p σSq lUI1 lIB sMu1 : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 2 ≤ K)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB) (hs1 : 0 ≤ sMu1) :
    0 ≤ (K + N) * M * σSq * sMu1 / (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) -
      M * σSq * sMu1 / (N * lUI1 * lIB * p * (N + 1) + M * σSq) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) < (K : ℝ) := by positivity
  have hKN : (0 : ℝ) < (K : ℝ) + (N : ℝ) := by linarith
  have h2eq : M * σSq * sMu1 / (N * lUI1 * lIB * p * (N + 1) + M * σSq) =
      ((K + N) * M * σSq * sMu1) /
        ((K + N) * (N * lUI1 * lIB * p * (N + 1) + M * σSq)) := by
    field_simp [hKN.ne']
  rw [h2eq]
  refine div_sub_div_nonneg_of_le (by positivity) (by positivity) (by positivity) ?_
  have hdiff : ((K : ℝ) + N) * (N * lUI1 * lIB * p * (N + 1) + M * σSq) -
      (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) =
      p * lUI1 * lIB * N * (N ^ 2 + N + K) := by ring
  linarith [show (0 : ℝ) < p * lUI1 * lIB * N * (N ^ 2 + N + K) by positivity]

/-- Second nonnegative term $B_{k,a}$ in the $M \ge N$ scaling-factor MSE difference. -/
private lemma appendixD_B_nonneg {M N : ℕ} {p σSq lUI1 lIB sMuRest : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB) (hsr : 0 ≤ sMuRest) :
    0 ≤ M * σSq * sMuRest / (p * N ^ 2 * lUI1 * lIB + M * σSq) -
      M * σSq * sMuRest / (N * lUI1 * lIB * p * (N + 1) + M * σSq) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine div_sub_div_nonneg_of_le (by positivity) (by positivity) (by positivity) ?_
  have hdiff : (N : ℝ) * lUI1 * lIB * p * (N + 1) + M * σSq -
      (p * N ^ 2 * lUI1 * lIB + M * σSq) = p * lUI1 * lIB * N := by ring
  linarith [show (0 : ℝ) < p * lUI1 * lIB * N by positivity]

/-- Positive term $C_{k,a}$ in the $M \ge N$ scaling-factor MSE difference when $N \ge 2$. -/
private lemma appendixD_C_pos {M N K : ℕ} {p σSq lUI1 lIB : ℝ}
    (hM : 1 ≤ M) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB) :
    0 < N * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) -
      σSq * (N + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have h1K : (0 : ℝ) < 1 + (K : ℝ) := by linarith
  have h1eq : (N : ℝ) * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) =
      (N * (N - 1) * (1 + K) * (N + 1) * σSq) /
        ((N + 1) * (K * M * σSq + p * K * M * N * lUI1 * lIB)) := by
    field_simp [hNp1.ne']
  have h2eq : σSq * ((N : ℝ) + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) =
      (N * (N - 1) * (1 + K) * (N + 1) * σSq) /
        ((N - 1) * (1 + K) * (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq))) := by
    field_simp [hN1.ne', h1K.ne']
  rw [h1eq, h2eq]
  refine div_sub_div_pos_of_lt (by positivity) (by positivity) (by positivity) ?_
  set n : ℝ := (N : ℝ) - 2
  set k : ℝ := (K : ℝ) - 2
  have hn : 0 ≤ n := by dsimp [n]; linarith
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hN_eq : (N : ℝ) = n + 2 := by dsimp [n]; ring
  have hK_eq : (K : ℝ) = k + 2 := by dsimp [k]; ring
  have hdiff : ((N : ℝ) - 1) * (1 + K) * (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) -
      (N + 1) * (K * M * σSq + p * K * M * N * lUI1 * lIB) =
      M * (p * (N + 1) * lUI1 * lIB *
            (2 * n * k ^ 2 + 7 * n * k + 4 * n + 2 * k ^ 2 + 6 * k + 2) +
          σSq * (2 * n * k ^ 2 + 7 * n * k + 4 * n + 2 * k ^ 2 + 5 * k)) := by
    rw [hN_eq, hK_eq]
    ring
  have hpos1 : 0 < 2 * n * k ^ 2 + 7 * n * k + 4 * n + 2 * k ^ 2 + 6 * k + 2 := by positivity
  have hnonneg2 : 0 ≤ 2 * n * k ^ 2 + 7 * n * k + 4 * n + 2 * k ^ 2 + 5 * k := by positivity
  linarith [show 0 < M * (p * (N + 1) * lUI1 * lIB *
      (2 * n * k ^ 2 + 7 * n * k + 4 * n + 2 * k ^ 2 + 6 * k + 2) +
    σSq * (2 * n * k ^ 2 + 7 * n * k + 4 * n + 2 * k ^ 2 + 5 * k)) by positivity]

/-- At $N = 1$, $D_{k,a}$ alone strictly dominates the first term of `mseScaling_2P_caseA`. -/
private lemma appendixD_D_sub_term1_pos_at_one {M K : ℕ} {p σSq lUI1 lIB : ℝ}
    (hM : 1 ≤ M) (hK : 2 ≤ K)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB) :
    0 < (K : ℝ) * (1 + K) * 1 * σSq /
          (K * (K + 1) * M * σSq + p * M * 1 * K ^ 2 * lUI1 * lIB) -
      σSq * ((1 : ℝ) + 1) * 1 / (2 * (K - 1) * M * (p * ((1 : ℝ) + 1) * lUI1 * lIB + σSq)) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have h1K : (0 : ℝ) < 1 + (K : ℝ) := by linarith
  have h1eq : (K : ℝ) * (1 + K) * 1 * σSq /
        (K * (K + 1) * M * σSq + p * M * 1 * K ^ 2 * lUI1 * lIB) =
      σSq / (M * (p * (K / (1 + K)) * lUI1 * lIB + σSq)) := by
    field_simp [hK0.ne', h1K.ne']
    ring
  have h2eq : σSq * ((1 : ℝ) + 1) * 1 / (2 * (K - 1) * M * (p * ((1 : ℝ) + 1) * lUI1 * lIB + σSq)) =
      σSq / (M * ((K - 1) * (2 * p * lUI1 * lIB + σSq))) := by
    field_simp [hM'.ne', hK1.ne']
    ring
  rw [h1eq, h2eq]
  refine div_sub_div_pos_of_lt hσ (by positivity) (by positivity) ?_
  have hfrac : (K : ℝ) / (1 + K) < 1 := by
    rw [div_lt_one h1K]
    linarith
  have hk_ge : (1 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have hpl : 0 < p * lUI1 * lIB := by positivity
  have hlt1 : p * ((K : ℝ) / (1 + K)) * lUI1 * lIB < 2 * (K - 1) * p * lUI1 * lIB := by
    have heq1 : p * ((K : ℝ) / (1 + K)) * lUI1 * lIB = (p * lUI1 * lIB) * ((K : ℝ) / (1 + K)) := by
      ring
    have heq2 : 2 * (K - 1) * p * lUI1 * lIB = (p * lUI1 * lIB) * (2 * ((K : ℝ) - 1)) := by
      ring
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_left (by linarith) hpl
  have hle2 : σSq ≤ (K - 1) * σSq := by nlinarith
  have hinner : p * ((K : ℝ) / (1 + K)) * lUI1 * lIB + σSq <
      (K - 1) * (2 * p * lUI1 * lIB + σSq) := by linarith
  exact mul_lt_mul_of_pos_left hinner hM'

/-- In the $M \ge N$ regime, the 2PCE asymptotic MSE for estimating the scaling vector
$\boldsymbol{\mu}_k$ is strictly lower than the 3PCE asymptotic MSE for all $M \ge N \ge 1$ and
$K \ge 2$. -/
theorem mseScaling_2P_caseA_lt_3P {M N K : ℕ} {p σSq lUI1 lIB sMu1 sMuRest : ℝ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (hK : 2 ≤ K)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB)
    (hs1 : 0 ≤ sMu1) (hsr : 0 ≤ sMuRest) :
    mseScaling_2P_caseA M N K p σSq lUI1 lIB (sMu1 + sMuRest) <
      mseScaling_3P_caseA M N K p σSq lUI1 lIB sMu1 sMuRest := by
  have hM : 1 ≤ M := le_trans hN hNM
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) < (K : ℝ) := by positivity
  have hA : 0 ≤ (K + N) * M * σSq * sMu1 / (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) -
      M * σSq * sMu1 / (N * lUI1 * lIB * p * (N + 1) + M * σSq) :=
    appendixD_A_nonneg hM hN hK hp hσ hl1 hlb hs1
  have hB : 0 ≤ M * σSq * sMuRest / (p * N ^ 2 * lUI1 * lIB + M * σSq) -
      M * σSq * sMuRest / (N * lUI1 * lIB * p * (N + 1) + M * σSq) :=
    appendixD_B_nonneg hM hN hp hσ hl1 hlb hsr
  have hsplit : M * σSq * (sMu1 + sMuRest) / (N * lUI1 * lIB * p * (N + 1) + M * σSq) =
      M * σSq * sMu1 / (N * lUI1 * lIB * p * (N + 1) + M * σSq) +
        M * σSq * sMuRest / (N * lUI1 * lIB * p * (N + 1) + M * σSq) := by
    rw [← add_div]
    ring
  rw [← sub_pos]
  unfold mseScaling_3P_caseA mseScaling_2P_caseA
  rw [hsplit]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · push_cast
    have h0 : (1 : ℝ) * (1 - 1) * (1 + K) * σSq /
        (K * M * σSq + p * K * M * 1 * lUI1 * lIB) = 0 := by ring
    have hCD : 0 < (K : ℝ) * (1 + K) * 1 * σSq /
          (K * (K + 1) * M * σSq + p * M * 1 * K ^ 2 * lUI1 * lIB) -
        σSq * ((1 : ℝ) + 1) * 1 /
          (2 * (K - 1) * M * (p * ((1 : ℝ) + 1) * lUI1 * lIB + σSq)) :=
      appendixD_D_sub_term1_pos_at_one hM hK hp hσ hl1 hlb
    have hident :
        ((1 : ℝ) * (1 - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * 1 * lUI1 * lIB) +
          K * (1 + K) * 1 * σSq /
            (K * (K + 1) * M * σSq + p * M * 1 * K ^ 2 * lUI1 * lIB) +
          (K + 1) * M * σSq * sMu1 / (p * 1 ^ 2 * K * lUI1 * lIB + (K + 1) * M * σSq) +
          M * σSq * sMuRest / (p * 1 ^ 2 * lUI1 * lIB + M * σSq)) -
        (σSq * (1 + 1) * 1 / (2 * (K - 1) * M * (p * (1 + 1) * lUI1 * lIB + σSq)) +
          (M * σSq * sMu1 / (1 * lUI1 * lIB * p * (1 + 1) + M * σSq) +
            M * σSq * sMuRest / (1 * lUI1 * lIB * p * (1 + 1) + M * σSq))) =
        (((K + (1 : ℕ)) * M * σSq * sMu1 /
            (p * (1 : ℕ) ^ 2 * K * lUI1 * lIB + (K + (1 : ℕ)) * M * σSq) -
          M * σSq * sMu1 / ((1 : ℕ) * lUI1 * lIB * p * ((1 : ℕ) + 1) + M * σSq)) +
         (M * σSq * sMuRest / (p * (1 : ℕ) ^ 2 * lUI1 * lIB + M * σSq) -
          M * σSq * sMuRest / ((1 : ℕ) * lUI1 * lIB * p * ((1 : ℕ) + 1) + M * σSq))) +
        (K * (1 + K) * 1 * σSq /
            (K * (K + 1) * M * σSq + p * M * 1 * K ^ 2 * lUI1 * lIB) -
          σSq * (1 + 1) * 1 / (2 * (K - 1) * M * (p * (1 + 1) * lUI1 * lIB + σSq))) := by
      push_cast
      rw [h0]
      ring
    rw [hident]
    linarith
  · have hC : 0 < N * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) -
        σSq * (N + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) :=
      appendixD_C_pos hM hN2 hK hp hσ hl1 hlb
    have hD : 0 < K * (1 + K) * N * σSq /
        (K * (K + N) * M * σSq + p * M * N * K ^ 2 * lUI1 * lIB) := by positivity
    have hident :
        (N * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) +
          K * (1 + K) * N * σSq /
            (K * (K + N) * M * σSq + p * M * N * K ^ 2 * lUI1 * lIB) +
          (K + N) * M * σSq * sMu1 / (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) +
          M * σSq * sMuRest / (p * N ^ 2 * lUI1 * lIB + M * σSq)) -
        (σSq * (N + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq)) +
          (M * σSq * sMu1 / (N * lUI1 * lIB * p * (N + 1) + M * σSq) +
            M * σSq * sMuRest / (N * lUI1 * lIB * p * (N + 1) + M * σSq))) =
        ((K + N) * M * σSq * sMu1 / (p * N ^ 2 * K * lUI1 * lIB + (K + N) * M * σSq) -
          M * σSq * sMu1 / (N * lUI1 * lIB * p * (N + 1) + M * σSq)) +
        (M * σSq * sMuRest / (p * N ^ 2 * lUI1 * lIB + M * σSq) -
          M * σSq * sMuRest / (N * lUI1 * lIB * p * (N + 1) + M * σSq)) +
        (N * (N - 1) * (1 + K) * σSq / (K * M * σSq + p * K * M * N * lUI1 * lIB) -
          σSq * (N + 1) * N / (2 * (K - 1) * M * (p * (N + 1) * lUI1 * lIB + σSq))) +
        K * (1 + K) * N * σSq /
          (K * (K + N) * M * σSq + p * M * N * K ^ 2 * lUI1 * lIB) := by ring
    rw [hident]
    linarith

/-! ### Comparison in the $M < N$ Regime: Direct Channels -/

/-- Exact difference between 3PCE and 2PCE total direct-channel MSE when $M < N$. -/
theorem mseDirectAll_3P_sub_caseB (M N K : ℕ) {p σSq : ℝ} (hp : 0 < p) :
    mseDirectAll_3P M p σSq - mseDirectAll_2P_caseB M N K p σSq =
      (M * σSq / p) * ((N : ℝ) / ((N : ℝ) + 1) - ((K : ℝ) - 1) / ((gammaParam M N : ℝ) + 1)) := by
  have hp' : p ≠ 0 := hp.ne'
  have hN' : (N : ℝ) + 1 ≠ 0 := by positivity
  have hG' : (gammaParam M N : ℝ) + 1 ≠ 0 := by positivity
  unfold mseDirectAll_3P mseDirectAll_2P_caseB mseDirect1_2P mseDirectK_2P_caseB
  field_simp [hp', hN', hG']
  ring

/-- Exact necessary and sufficient condition for 2PCE to achieve strictly lower total
direct-channel MSE than 3PCE when $M < N$. -/
theorem mseDirectAll_2P_caseB_lt_3P_iff {M N K : ℕ} {p σSq : ℝ}
    (hM : 1 ≤ M) (hK : 2 ≤ K) (hp : 0 < p) (hσ : 0 < σSq) :
    mseDirectAll_2P_caseB M N K p σSq < mseDirectAll_3P M p σSq ↔
      (K - 1) * (N + 1) < N * (gammaParam M N + 1) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK1 : 1 ≤ K := by omega
  have hN' : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hG' : (0 : ℝ) < (gammaParam M N : ℝ) + 1 := by positivity
  rw [← sub_pos, mseDirectAll_3P_sub_caseB M N K hp, mul_pos_iff_of_pos_left (by positivity),
    sub_pos, div_lt_div_iff₀ hG' hN']
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub hK1]
    norm_num
  have hiff : ((K - 1) * (N + 1) : ℕ) < N * (gammaParam M N + 1) ↔
      (((K - 1) * (N + 1) : ℕ) : ℝ) < ((N * (gammaParam M N + 1) : ℕ) : ℝ) :=
    Nat.cast_lt.symm
  rw [hiff]
  push_cast [hcast]
  rfl

/-- For $2 \le M < N$ and $K \ge 2$, the exact direct-channel comparison is equivalent to
$K < \gamma + 2$. -/
theorem mseDirectAll_2P_caseB_lt_3P_iff_of_two_le {M N K : ℕ} {p σSq : ℝ}
    (hM : 2 ≤ M) (hMN : M < N) (hK : 2 ≤ K) (hp : 0 < p) (hσ : 0 < σSq) :
    mseDirectAll_2P_caseB M N K p σSq < mseDirectAll_3P M p σSq ↔
      K < gammaParam M N + 2 := by
  rw [mseDirectAll_2P_caseB_lt_3P_iff (by omega) hK hp hσ]
  have hlt : gammaParam M N < N := gammaParam_lt_of_two_le hM hMN
  constructor
  · intro h
    by_contra hge
    have hKge : gammaParam M N + 1 ≤ K - 1 := by omega
    have hmul : (gammaParam M N + 1) * (N + 1) ≤ (K - 1) * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) hKge
    have hgt : N * (gammaParam M N + 1) < (gammaParam M N + 1) * (N + 1) := by
      have : (gammaParam M N + 1) * (N + 1) = N * (gammaParam M N + 1) + (gammaParam M N + 1) := by
        ring
      omega
    omega
  · intro hltK
    have hKle : K - 1 ≤ gammaParam M N := by omega
    have hmul : (K - 1) * (N + 1) ≤ gammaParam M N * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) hKle
    have hgt : gammaParam M N * (N + 1) < N * (gammaParam M N + 1) := by
      have h1 : gammaParam M N * (N + 1) = gammaParam M N * N + gammaParam M N := by ring
      have h2 : N * (gammaParam M N + 1) = gammaParam M N * N + N := by ring
      omega
    omega

/-- Counterexample to the published condition $\gamma < K + 2$ for direct channels when $M < N$:
at $(M, N, K) = (2, 3, 5)$ with $p = \sigma^2 = 1$, $\gamma = 2 < 7$ holds yet 3PCE achieves
strictly lower total direct-channel MSE than 2PCE. -/
theorem mseDirectAll_3P_lt_2P_caseB_counterexample_M2 :
    gammaParam 2 3 < 5 + 2 ∧
      mseDirectAll_3P 2 1 1 < mseDirectAll_2P_caseB 2 3 5 1 1 := by
  have hg : gammaParam 2 3 = 2 := by unfold gammaParam; norm_num
  refine ⟨by omega, ?_⟩
  unfold mseDirectAll_3P mseDirectAll_2P_caseB mseDirect1_2P mseDirectK_2P_caseB
  rw [hg]
  norm_num

/-- Counterexample showing that $K < \gamma + 2$ does not suffice when $M = 1$: at
$(M, N, K) = (1, 2, 4)$ with $p = \sigma^2 = 1$, $\gamma = 3$ and $K = 4 < 5$, yet 3PCE achieves
strictly lower total direct-channel MSE than 2PCE. -/
theorem mseDirectAll_3P_lt_2P_caseB_counterexample_M1 :
    4 < gammaParam 1 2 + 2 ∧
      mseDirectAll_3P 1 1 1 < mseDirectAll_2P_caseB 1 2 4 1 1 := by
  have hg : gammaParam 1 2 = 3 := by unfold gammaParam; norm_num
  refine ⟨by omega, ?_⟩
  unfold mseDirectAll_3P mseDirectAll_2P_caseB mseDirect1_2P mseDirectK_2P_caseB
  rw [hg]
  norm_num

/-! ### Comparison in the $M < N$ Regime: Scaling Vectors -/

/-- Counterexample to the published scaling-factor MSE inequality in the $M < N$ regime with all
denominators and second moments strictly positive: at $M = 40, N = 41, K = 2,
p = \sigma^2 = l^{\text{UI}}_1 = l^{\text{IB}} = 1, s_{\mu,1} = s_{\mu,\text{mid}} = 1,
s_{\mu,\text{tail}} = 100$, the published 2PCE formula `mseScaling_2P_caseB_paper` exceeds the
3PCE asymptotic MSE. -/
theorem mseScaling_3P_lt_2P_caseB_paper_counterexample :
    mseScaling_3P_caseB 40 41 2 1 1 1 1 1 1 100 <
      mseScaling_2P_caseB_paper 40 41 1 1 1 1 1 1 100 := by
  have hg : gammaParam 40 41 = 2 := by unfold gammaParam; norm_num
  have hd : deltaParam 40 41 = 1 := by rw [deltaParam_eq_mod (by omega)]
  unfold mseScaling_3P_caseB mseScaling_2P_caseB_paper
  dsimp only
  rw [hg, hd]
  norm_num

/-- Low-SNR counterexample showing that the published scaling-factor formula
`mseScaling_2P_caseB_paper` can exceed `mseScaling_3P_caseB` even when $s_{\mu,\text{mid}} =
s_{\mu,\text{tail}} = 0$ (at $M = 20, N = 21, K = 2, p = \sigma^2 = l^{\text{IB}} = 1,
l^{\text{UI}}_1 = 1/20, s_{\mu,1} = 1$). -/
theorem mseScaling_3P_lt_2P_caseB_paper_low_snr_counterexample :
    mseScaling_3P_caseB 20 21 2 1 1 (1 / 20) 1 1 0 0 <
      mseScaling_2P_caseB_paper 20 21 1 1 (1 / 20) 1 1 0 0 := by
  have hg : gammaParam 20 21 = 2 := by unfold gammaParam; norm_num
  have hd : deltaParam 20 21 = 1 := by rw [deltaParam_eq_mod (by omega)]
  unfold mseScaling_3P_caseB mseScaling_2P_caseB_paper
  dsimp only
  rw [hg, hd]
  norm_num

/-- Counterexample showing that the published formula `mseScaling_2P_caseB_paper` can take
strictly negative values for unit-variance scaling factors ($M = 40, N = 41, p = \sigma^2 =
l^{\text{UI}}_1 = l^{\text{IB}} = 1, s_{\mu,1} = 1, s_{\mu,\text{mid}} = 39,
s_{\mu,\text{tail}} = 1$). -/
theorem mseScaling_2P_caseB_paper_neg_counterexample :
    mseScaling_2P_caseB_paper 40 41 1 1 1 1 1 39 1 < 0 := by
  have hg : gammaParam 40 41 = 2 := by unfold gammaParam; norm_num
  have hd : deltaParam 40 41 = 1 := by rw [deltaParam_eq_mod (by omega)]
  unfold mseScaling_2P_caseB_paper
  dsimp only
  rw [hg, hd]
  norm_num

/-- Counterexample showing that the intermediate quantity $B_{k,b}$ can be strictly negative when
$N = 2$ and $K \ge 3$ (at $M = 1, N = 2, K = 5, p = l^{\text{UI}}_1 = l^{\text{IB}} = 1,
\sigma^2 = 10$). -/
theorem appendixE_Bkb_neg_counterexample :
    (2 : ℝ) * (2 - 1) * (1 + 5) * 10 / (1 * 2 * 1 * 5 * 1 * 1 + 5 * 1 * 10) -
      10 * 2 * (2 + 1) / (2 * 1 * 1 * (2 + 1) * 1 * 1 + 2 * 1 * 10) < 0 := by
  norm_num

/-- First two terms $A_{k,b} + B_{k,b}$ in the $M < N$ scaling-factor comparison are strictly
positive for all $M \ge 1$, $N \ge 2$, and $K \ge 2$. -/
private lemma appendixE_AB_pos {M N K : ℕ} {p σSq lUI1 lIB : ℝ}
    (hM : 1 ≤ M) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB) :
    0 < (K * (1 + K) * N * σSq /
          (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) +
        N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq)) -
      σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) := by
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  rcases eq_or_lt_of_le hN with rfl | hN3
  · push_cast
    set X : ℝ := p * lUI1 * lIB
    have hX : 0 < X := by positivity
    let a : ℝ := 2 * K * X + (K + 2) * σSq
    let b : ℝ := 2 * K * X + K * σSq
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hterm1 : (K : ℝ) * (1 + K) * 2 * σSq /
          (p * K ^ 2 * 2 * M * lUI1 * lIB + K * (K + 2) * M * σSq) =
        (2 * (K + 1) * σSq / M) * (1 / a) := by
      dsimp [a, X]
      field_simp [hK0.ne', hM'.ne']
      ring
    have hterm2 : (2 : ℝ) * (2 - 1) * (1 + K) * σSq /
          (p * 2 * M * K * lUI1 * lIB + K * M * σSq) =
        (2 * (K + 1) * σSq / M) * (1 / b) := by
      dsimp [b, X]
      field_simp [hK0.ne', hM'.ne']
      ring
    have hsum_ge : 4 * (K + 1) * σSq / (M * (2 * K * X + (K + 1) * σSq)) ≤
        (2 * (K + 1) * σSq / M) * (1 / a) + (2 * (K + 1) * σSq / M) * (1 / b) := by
      have ham := inv_add_inv_ge_four_div ha hb
      have hmul := mul_le_mul_of_nonneg_left ham (by positivity : 0 ≤ 2 * (K + 1) * σSq / M)
      have hab_eq : a + b = 2 * (2 * K * X + (K + 1) * σSq) := by dsimp [a, b]; ring
      have hrhs : (2 * (K + 1) * σSq / M) * (4 / (a + b)) =
          4 * (K + 1) * σSq / (M * (2 * K * X + (K + 1) * σSq)) := by
        rw [hab_eq]
        field_simp [hM'.ne']
      linarith [mul_add (2 * (K + 1) * σSq / M) (1 / a) (1 / b)]
    have h2p_eq : σSq * (2 : ℝ) * (2 + 1) / (2 * p * M * (2 + 1) * lUI1 * lIB + 2 * M * σSq) =
        3 * σSq / (M * (3 * X + σSq)) := by
      dsimp [X]
      field_simp [hM'.ne']
      ring
    have hstrict : 3 * σSq / (M * (3 * X + σSq)) <
        4 * (K + 1) * σSq / (M * (2 * K * X + (K + 1) * σSq)) := by
      have h1 : 3 * σSq / (M * (3 * X + σSq)) = (σSq / M) * (3 / (3 * X + σSq)) := by
        rw [div_mul_div_comm]
        ring
      have h2 : 4 * (K + 1) * σSq / (M * (2 * K * X + (K + 1) * σSq)) =
          (σSq / M) * (4 * (K + 1) / (2 * K * X + (K + 1) * σSq)) := by
        rw [div_mul_div_comm]
        ring
      rw [h1, h2]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [hterm1, hterm2, h2p_eq]
    linarith
  · have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have h1K : (0 : ℝ) < 1 + (K : ℝ) := by linarith
    have hA : 0 < K * (1 + K) * N * σSq /
        (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) := by positivity
    have h1eq : (N : ℝ) * (N - 1) * (1 + K) * σSq /
          (p * N * M * K * lUI1 * lIB + K * M * σSq) =
        (N * (N - 1) * (1 + K) * (N + 1) * σSq) /
          ((N + 1) * (p * N * M * K * lUI1 * lIB + K * M * σSq)) := by
      field_simp [hNp1.ne']
    have h2eq : σSq * (N : ℝ) * (N + 1) /
          (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) =
        (N * (N - 1) * (1 + K) * (N + 1) * σSq) /
          ((N - 1) * (1 + K) * (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq)) := by
      field_simp [hN1.ne', h1K.ne']
    have hB : 0 < N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq) -
        σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) := by
      rw [h1eq, h2eq]
      refine div_sub_div_pos_of_lt (by positivity) (by positivity) (by positivity) ?_
      have hdiff : ((N : ℝ) - 1) * (1 + K) * (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) -
          (N + 1) * (p * N * M * K * lUI1 * lIB + K * M * σSq) =
          M * (p * (N + 1) * lUI1 * lIB * ((N - 2) * K + 2 * (N - 1)) +
            σSq * ((N - 3) * K + 2 * (N - 1))) := by ring
      have hc1 : 0 < ((N : ℝ) - 2) * K + 2 * (N - 1) := by nlinarith
      have hc2 : 0 < ((N : ℝ) - 3) * K + 2 * (N - 1) := by nlinarith
      linarith [show 0 < M * (p * (N + 1) * lUI1 * lIB * ((N - 2) * K + 2 * (N - 1)) +
        σSq * ((N - 3) * K + 2 * (N - 1))) by positivity]
    linarith

/-- Sharp repaired scaling-factor MSE inequality in the $M < N$ regime: for all $1 \le M < N$
and $K \ge 2$, the repaired 2PCE asymptotic MSE is strictly lower than the 3PCE asymptotic MSE. -/
theorem mseScaling_2P_caseB_repaired_lt_3P {M N K : ℕ}
    {p σSq lUI1 lIB sMu1 sMuMid sMuTail : ℝ}
    (hM : 1 ≤ M) (hMN : M < N) (hK : 2 ≤ K)
    (hp : 0 < p) (hσ : 0 < σSq) (hl1 : 0 < lUI1) (hlb : 0 < lIB)
    (hs1 : 0 ≤ sMu1) (hsm : 0 ≤ sMuMid) (hst : 0 ≤ sMuTail) :
    mseScaling_2P_caseB_repaired M N p σSq lUI1 lIB sMu1 sMuMid sMuTail <
      mseScaling_3P_caseB M N K p σSq lUI1 lIB sMu1 sMuMid sMuTail := by
  have hN : 2 ≤ N := by omega
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (N : ℝ) := by positivity
  have hK' : (0 : ℝ) < (K : ℝ) := by positivity
  have hKN : (0 : ℝ) < (K : ℝ) + (N : ℝ) := by linarith
  have hδ : (0 : ℝ) ≤ (deltaParam M N : ℝ) := Nat.cast_nonneg _
  have hAB : 0 < (K * (1 + K) * N * σSq /
          (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) +
        N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq)) -
      σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) :=
    appendixE_AB_pos hM hN hK hp hσ hl1 hlb
  have hC : 0 ≤ (K + N) * M * σSq * sMu1 /
        (p * K * N * M * lUI1 * lIB + (K + N) * M * σSq) -
      σSq * sMu1 / (p * (N + 1) * lUI1 * lIB + σSq) := by
    have heq : σSq * sMu1 / (p * (N + 1) * lUI1 * lIB + σSq) =
        ((K + N) * M * σSq * sMu1) /
          ((K + N) * M * (p * (N + 1) * lUI1 * lIB + σSq)) := by
      field_simp [hKN.ne', hM'.ne']
    rw [heq]
    refine div_sub_div_nonneg_of_le (by positivity) (by positivity) (by positivity) ?_
    have hdiff : ((K : ℝ) + N) * M * (p * (N + 1) * lUI1 * lIB + σSq) -
        (p * K * N * M * lUI1 * lIB + (K + N) * M * σSq) =
        p * M * lUI1 * lIB * (N ^ 2 + N + K) := by ring
    linarith [show (0 : ℝ) < p * M * lUI1 * lIB * (N ^ 2 + N + K) by positivity]
  have hD : 0 ≤ M * σSq * sMuMid / (p * N * M * lUI1 * lIB + M * σSq) -
      σSq * sMuMid / (p * (N + 1) * lUI1 * lIB + σSq) := by
    have heq : σSq * sMuMid / (p * (N + 1) * lUI1 * lIB + σSq) =
        (M * σSq * sMuMid) / (M * (p * (N + 1) * lUI1 * lIB + σSq)) := by
      field_simp [hM'.ne']
    rw [heq]
    refine div_sub_div_nonneg_of_le (by positivity) (by positivity) (by positivity) ?_
    have hdiff : (M : ℝ) * (p * (N + 1) * lUI1 * lIB + σSq) -
        (p * N * M * lUI1 * lIB + M * σSq) = p * M * lUI1 * lIB := by ring
    linarith [show (0 : ℝ) < p * M * lUI1 * lIB by positivity]
  have hE : 0 ≤ M * σSq * sMuTail / (p * N * deltaParam M N * lUI1 * lIB + M * σSq) -
      M * σSq * sMuTail / (p * deltaParam M N * (N + 1) * lUI1 * lIB + M * σSq) := by
    refine div_sub_div_nonneg_of_le (by positivity) (by positivity) (by positivity) ?_
    have hdiff : p * (deltaParam M N : ℝ) * (N + 1) * lUI1 * lIB + M * σSq -
        (p * N * deltaParam M N * lUI1 * lIB + M * σSq) =
        p * deltaParam M N * lUI1 * lIB := by ring
    linarith [show (0 : ℝ) ≤ p * (deltaParam M N : ℝ) * lUI1 * lIB by positivity]
  have hsplit : σSq * (sMu1 + sMuMid) / (p * (N + 1) * lUI1 * lIB + σSq) =
      σSq * sMu1 / (p * (N + 1) * lUI1 * lIB + σSq) +
        σSq * sMuMid / (p * (N + 1) * lUI1 * lIB + σSq) := by
    rw [← add_div]
    ring
  rw [← sub_pos]
  unfold mseScaling_3P_caseB mseScaling_2P_caseB_repaired
  rw [hsplit]
  have hident :
      (K * (1 + K) * N * σSq /
          (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) +
        N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq) +
        M * σSq * sMuMid / (p * N * M * lUI1 * lIB + M * σSq) +
        (K + N) * M * σSq * sMu1 / (p * K * N * M * lUI1 * lIB + (K + N) * M * σSq) +
        M * σSq * sMuTail / (p * N * deltaParam M N * lUI1 * lIB + M * σSq)) -
      (σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq) +
        (σSq * sMu1 / (p * (N + 1) * lUI1 * lIB + σSq) +
          σSq * sMuMid / (p * (N + 1) * lUI1 * lIB + σSq)) +
        M * σSq * sMuTail / (p * deltaParam M N * (N + 1) * lUI1 * lIB + M * σSq)) =
      ((K * (1 + K) * N * σSq /
            (p * K ^ 2 * N * M * lUI1 * lIB + K * (K + N) * M * σSq) +
          N * (N - 1) * (1 + K) * σSq / (p * N * M * K * lUI1 * lIB + K * M * σSq)) -
        σSq * N * (N + 1) / (2 * p * M * (N + 1) * lUI1 * lIB + 2 * M * σSq)) +
      ((K + N) * M * σSq * sMu1 /
          (p * K * N * M * lUI1 * lIB + (K + N) * M * σSq) -
        σSq * sMu1 / (p * (N + 1) * lUI1 * lIB + σSq)) +
      (M * σSq * sMuMid / (p * N * M * lUI1 * lIB + M * σSq) -
        σSq * sMuMid / (p * (N + 1) * lUI1 * lIB + σSq)) +
      (M * σSq * sMuTail / (p * N * deltaParam M N * lUI1 * lIB + M * σSq) -
        M * σSq * sMuTail / (p * deltaParam M N * (N + 1) * lUI1 * lIB + M * σSq)) := by ring
  rw [hident]
  linarith

/-! ### Normalized MSE (NMSE) Metrics -/

/-- Squared Frobenius norm $\sum_{m,n} |A_{m,n}|^2$ of a complex $M \times N$ channel matrix. -/
noncomputable def frobeniusSqNorm {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N, ‖A m n‖ ^ 2

/-- Definitional unfolding of `frobeniusSqNorm`. -/
theorem frobeniusSqNorm_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusSqNorm A = ∑ m : Fin M, ∑ n : Fin N, ‖A m n‖ ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusSqNorm` coincides with the squared Mathlib Frobenius norm. -/
theorem frobeniusSqNorm_eq_norm_sq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusSqNorm A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul]
  · norm_num [frobeniusSqNorm]
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    positivity

/-- `frobeniusSqNorm` is nonnegative. -/
theorem frobeniusSqNorm_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ frobeniusSqNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Scaling a complex matrix by $c \in \mathbb{C}$ multiplies `frobeniusSqNorm` by $\|c\|^2$. -/
theorem frobeniusSqNorm_smul {M N : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusSqNorm (c • A) = ‖c‖ ^ 2 * frobeniusSqNorm A := by
  simp only [frobeniusSqNorm, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Normalized MSE for estimating a family of direct channels $\{\mathbf{h}_{d,k}\}_{k \in \iota}$:
$\mathrm{NMSE}_d = \frac{\sum_k \mathbb{E}[\|\hat{\mathbf{h}}_{d,k} - \mathbf{h}_{d,k}\|^2]}
{\sum_k \mathbb{E}[\|\mathbf{h}_{d,k}\|^2]}$. -/
noncomputable def nmseDirect {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M : ℕ}
    (hHat h : ι → Ω → EuclideanSpace ℂ (Fin M)) : ℝ :=
  (∑ k : ι, ∫ ω, ‖hHat k ω - h k ω‖ ^ 2 ∂μ) /
    (∑ k : ι, ∫ ω, ‖h k ω‖ ^ 2 ∂μ)

/-- Definitional unfolding of `nmseDirect`. -/
theorem nmseDirect_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M : ℕ}
    (hHat h : ι → Ω → EuclideanSpace ℂ (Fin M)) :
    nmseDirect μ hHat h =
      (∑ k : ι, ∫ ω, ‖hHat k ω - h k ω‖ ^ 2 ∂μ) /
        (∑ k : ι, ∫ ω, ‖h k ω‖ ^ 2 ∂μ) := rfl

/-- Normalized MSE for estimating a family of reflected channels $\{\mathbf{H}_k\}_{k \in \iota}$:
$\mathrm{NMSE}_r = \frac{\sum_k \mathbb{E}[\|\hat{\mathbf{H}}_k - \mathbf{H}_k\|_F^2]}
{\sum_k \mathbb{E}[\|\mathbf{H}_k\|_F^2]}$. -/
noncomputable def nmseReflected {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M N : ℕ}
    (HHat H : ι → Ω → Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  (∑ k : ι, ∫ ω, frobeniusSqNorm (HHat k ω - H k ω) ∂μ) /
    (∑ k : ι, ∫ ω, frobeniusSqNorm (H k ω) ∂μ)

/-- Definitional unfolding of `nmseReflected`. -/
theorem nmseReflected_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M N : ℕ}
    (HHat H : ι → Ω → Matrix (Fin M) (Fin N) ℂ) :
    nmseReflected μ HHat H =
      (∑ k : ι, ∫ ω, frobeniusSqNorm (HHat k ω - H k ω) ∂μ) /
        (∑ k : ι, ∫ ω, frobeniusSqNorm (H k ω) ∂μ) := rfl

/-- For a single-element index type (such as the typical user $U_1$), `nmseDirect` reduces to
the ratio of expected squared Euclidean error to expected squared channel norm. -/
theorem nmseDirect_unique {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] [Unique ι] {M : ℕ}
    (hHat h : ι → Ω → EuclideanSpace ℂ (Fin M)) :
    nmseDirect μ hHat h =
      (∫ ω, ‖hHat default ω - h default ω‖ ^ 2 ∂μ) / (∫ ω, ‖h default ω‖ ^ 2 ∂μ) := by
  simp only [nmseDirect, Finset.univ_unique, Finset.sum_singleton]

/-- For a single-element index type (such as the typical user $U_1$), `nmseReflected` reduces to
the ratio of expected squared Frobenius error to expected squared channel Frobenius norm. -/
theorem nmseReflected_unique {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] [Unique ι] {M N : ℕ}
    (HHat H : ι → Ω → Matrix (Fin M) (Fin N) ℂ) :
    nmseReflected μ HHat H =
      (∫ ω, frobeniusSqNorm (HHat default ω - H default ω) ∂μ) /
        (∫ ω, frobeniusSqNorm (H default ω) ∂μ) := by
  simp only [nmseReflected, Finset.univ_unique, Finset.sum_singleton]

/-- Direct-channel NMSE is always nonnegative. -/
theorem nmseDirect_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M : ℕ}
    (hHat h : ι → Ω → EuclideanSpace ℂ (Fin M)) :
    0 ≤ nmseDirect μ hHat h := by
  unfold nmseDirect
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun k _ => MeasureTheory.integral_nonneg fun ω => sq_nonneg _
  · exact Finset.sum_nonneg fun k _ => MeasureTheory.integral_nonneg fun ω => sq_nonneg _

/-- Reflected-channel NMSE is always nonnegative. -/
theorem nmseReflected_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M N : ℕ}
    (HHat H : ι → Ω → Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ nmseReflected μ HHat H := by
  unfold nmseReflected
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun k _ =>
      MeasureTheory.integral_nonneg fun ω => frobeniusSqNorm_nonneg _
  · exact Finset.sum_nonneg fun k _ =>
      MeasureTheory.integral_nonneg fun ω => frobeniusSqNorm_nonneg _

/-- `nmseDirect` is invariant under multiplying all channel realizations and estimates by any
nonzero complex scalar $c \neq 0$. -/
theorem nmseDirect_smul {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M : ℕ}
    (hHat h : ι → Ω → EuclideanSpace ℂ (Fin M)) {c : ℂ} (hc : c ≠ 0) :
    nmseDirect μ (fun k ω => c • hHat k ω) (fun k ω => c • h k ω) =
      nmseDirect μ hHat h := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hnum : (∑ k : ι, ∫ ω, ‖c • hHat k ω - c • h k ω‖ ^ 2 ∂μ) =
      ‖c‖ ^ 2 * ∑ k : ι, ∫ ω, ‖hHat k ω - h k ω‖ ^ 2 ∂μ := by
    simp_rw [← smul_sub, norm_smul, mul_pow, MeasureTheory.integral_const_mul, ← Finset.mul_sum]
  have hden : (∑ k : ι, ∫ ω, ‖c • h k ω‖ ^ 2 ∂μ) =
      ‖c‖ ^ 2 * ∑ k : ι, ∫ ω, ‖h k ω‖ ^ 2 ∂μ := by
    simp_rw [norm_smul, mul_pow, MeasureTheory.integral_const_mul, ← Finset.mul_sum]
  unfold nmseDirect
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

/-- `nmseReflected` is invariant under multiplying all reflected channel matrices and estimates by
any nonzero complex scalar $c \neq 0$. -/
theorem nmseReflected_smul {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {ι : Type*} [Fintype ι] {M N : ℕ}
    (HHat H : ι → Ω → Matrix (Fin M) (Fin N) ℂ) {c : ℂ} (hc : c ≠ 0) :
    nmseReflected μ (fun k ω => c • HHat k ω) (fun k ω => c • H k ω) =
      nmseReflected μ HHat H := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hnum : (∑ k : ι, ∫ ω, frobeniusSqNorm (c • HHat k ω - c • H k ω) ∂μ) =
      ‖c‖ ^ 2 * ∑ k : ι, ∫ ω, frobeniusSqNorm (HHat k ω - H k ω) ∂μ := by
    simp_rw [← smul_sub, frobeniusSqNorm_smul, MeasureTheory.integral_const_mul, ← Finset.mul_sum]
  have hden : (∑ k : ι, ∫ ω, frobeniusSqNorm (c • H k ω) ∂μ) =
      ‖c‖ ^ 2 * ∑ k : ι, ∫ ω, frobeniusSqNorm (H k ω) ∂μ := by
    simp_rw [frobeniusSqNorm_smul, MeasureTheory.integral_const_mul, ← Finset.mul_sum]
  unfold nmseReflected
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

private lemma nmse_ratio_mul_left {c err sig : ℝ} (hc : 0 < c) :
    (c * err) / (c * sig) = err / sig :=
  mul_div_mul_left err sig hc.ne'

/-- When the typical user's direct-channel expected squared norm scales linearly with $M$ as
$M l^{\mathrm{UB}}_1$, the normalized MSE $\mathrm{NMSE}_{d,1}$ of 2PCE is independent of $M$. -/
theorem nmseDirect1_2P_invariant_M {M N : ℕ} (hM : 1 ≤ M) (p σSq lUB1 : ℝ) :
    mseDirect1_2P M N p σSq / ((M : ℝ) * lUB1) = σSq / (p * (N + 1) * lUB1) := by
  have hM' : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact this.ne'
  unfold mseDirect1_2P
  rw [div_div]
  have hden : p * ((N : ℝ) + 1) * (M * lUB1) = M * (p * (N + 1) * lUB1) := by ring
  rw [hden, mul_div_mul_left _ _ hM']

/-- When the typical user's reflected-channel expected squared Frobenius norm scales linearly with
$M N$ as $M N l^{\mathrm{UI}}_1 l^{\mathrm{IB}}$, the normalized MSE $\mathrm{NMSE}_{r,1}$ of 2PCE
is independent of $M$. -/
theorem nmseReflected1_2P_invariant_M {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (p σSq lUI1 lIB : ℝ) :
    mseReflected1_2P M N p σSq / ((M : ℝ) * N * lUI1 * lIB) =
      σSq / (p * (N + 1) * lUI1 * lIB) := by
  have hM' : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact this.ne'
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact this.ne'
  unfold mseReflected1_2P
  rw [div_div]
  have hnum : (M : ℝ) * N * σSq = (M * N) * σSq := by ring
  have hden : p * ((N : ℝ) + 1) * (M * N * lUI1 * lIB) =
      (M * N) * (p * (N + 1) * lUI1 * lIB) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hM' hN')]

/-- When $M \ge N$ and each non-typical user's direct-channel expected squared norm scales as
$M l^{\mathrm{UB}}_k$, the normalized MSE $\mathrm{NMSE}_{d,k}$ of 2PCE is independent of $M$. -/
theorem nmseDirectK_2P_caseA_invariant_M {M K : ℕ} (hM : 1 ≤ M) (p σSq lUBk : ℝ) :
    mseDirectK_2P_caseA M K p σSq / ((M : ℝ) * lUBk) = σSq / (2 * p * (K - 1) * lUBk) := by
  have hM' : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact this.ne'
  unfold mseDirectK_2P_caseA
  rw [div_div]
  have hden : 2 * p * ((K : ℝ) - 1) * (M * lUBk) = M * (2 * p * (K - 1) * lUBk) := by ring
  rw [hden, mul_div_mul_left _ _ hM']

end Papers.arxiv_2101_03314
