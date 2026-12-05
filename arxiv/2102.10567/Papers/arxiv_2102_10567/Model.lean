/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Barnabé Monnot, Daniël
   Reijsbergen, Stratis Skoulakis, Georgios Piliouras, "Dynamical Analysis of the EIP-1559
   Ethereum Fee Market", arXiv:2102.10567 (v3), https://arxiv.org/abs/2102.10567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EIP-1559 Fee Market Model and Dynamical System Definitions

This module formalizes the EIP-1559 transaction fee market model and the core one-dimensional
dynamical-system definitions from Sections 2 and 3 of Leonardos et al. (`arXiv:2102.10567v3`).

## Main declarations

* `Papers.«arxiv-2102.10567».minerTip`: miner tip $\min\{f - b, p\}$ for a transaction bid $(f, p)$
  at base fee $b$.
* `Papers.«arxiv-2102.10567».InclusionReq`: minimum inclusion condition
  $\min\{f - b, p\} \ge \varepsilon$.
* `Papers.«arxiv-2102.10567».survivalFun`: survival function $\overline{F}(x) = 1 - F(x)$ of a real
  measure via `ProbabilityTheory.cdf`.
* `Papers.«arxiv-2102.10567».baseFeeStep`: single-block EIP-1559 base fee update rule
  $b \mapsto b (1 + d \cdot \frac{g - T/2}{T/2})$.
* `Papers.«arxiv-2102.10567».nonAtomicMap`: non-atomic (fluid) deterministic update map
  $g(b) = b + b d \min\{1, 2\lambda \overline{F}(b + \varepsilon) - 1\}$.
* `Papers.«arxiv-2102.10567».equilibriumBaseFee`: candidate stationary base fee
  $b^* = F^{-1}(1 - 1 / (2\lambda)) - \varepsilon$ using `MeasureTheory.Measure.quantile`.
* `Papers.«arxiv-2102.10567».IsStrictLyapunovFn`,
  `Papers.«arxiv-2102.10567».IsDirectionallyStable`,
  `Papers.«arxiv-2102.10567».thresholdStepSize`: strict Lyapunov/potential functions, directional
  stability of a fixed point along orbits, and the convergence step-size threshold $d_F$.

## Source correspondence

* `model.tex`: Eqs. (1), (2), (3), and (4).
* `theoretical_analysis.tex`: Definition 3.2 (Discrete Time Dynamical System), Definition 3.3
  (Directionally Stable Fixed Point), inverse distribution function $F^{-1}$, Eq. (7),
  Eq. (8), and threshold $d_F$ in Theorem 3.6.

## Formalization notes

See `README.md#formalization-notes` for domain conditions (e.g. restricting $b > 0$ in the infimum
defining $d_F$ and $0 < d < 1$ in stability statements).
-/

public section

namespace Papers.arxiv_2102_10567

open MeasureTheory ProbabilityTheory Set

section ModelDefinitions

/-- The miner's tip $\min\{f - b, p\}$ for a transaction with fee cap $f$, premium $p$, and block
base fee $b$ (`model.tex`, Eq. (1)). -/
def minerTip (f p b : ℝ) : ℝ :=
  min (f - b) p

/-- Definitional unfolding of `minerTip`. -/
theorem minerTip_def : minerTip = fun f p b ↦ min (f - b) p := by
  rfl

/-- Evaluation lemma for `minerTip`. -/
@[simp, grind =]
theorem minerTip_apply (f p b : ℝ) : minerTip f p b = min (f - b) p := by
  rfl

/-- Minimum inclusion requirement $\min\{f - b, p\} \ge \varepsilon$ for miner marginal cost
$\varepsilon$ (`model.tex`, Eq. (3)). -/
def InclusionReq (f p b eps : ℝ) : Prop :=
  eps ≤ minerTip f p b

/-- Definitional unfolding of `InclusionReq`. -/
theorem inclusionReq_def (f p b eps : ℝ) : InclusionReq f p b eps = (eps ≤ minerTip f p b) := by
  rfl

/-- Characterization of the minimum inclusion requirement: $\min\{f - b, p\} \ge \varepsilon$ if
and only if $b + \varepsilon \le f$ and $\varepsilon \le p$. -/
@[simp, grind =]
theorem inclusionReq_iff {f p b eps : ℝ} :
    InclusionReq f p b eps ↔ b + eps ≤ f ∧ eps ≤ p := by
  simp only [InclusionReq, minerTip, le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

/-- Non-strategic user specialization: bidding `(v, eps)` satisfies `InclusionReq v eps b eps` if
and only if `b + eps ≤ v`. -/
theorem inclusionReq_nonstrategic_iff {v b eps : ℝ} :
    InclusionReq v eps b eps ↔ b + eps ≤ v := by
  simp [inclusionReq_iff]

/-- Survival function $\overline{F}(x) = 1 - F(x)$ of a probability measure `μ` on `ℝ`, using
`ProbabilityTheory.cdf μ` (`model.tex`, Section 2.2). -/
noncomputable def survivalFun (μ : Measure ℝ) (x : ℝ) : ℝ :=
  1 - cdf μ x

/-- Definitional unfolding of `survivalFun`. -/
theorem survivalFun_def (μ : Measure ℝ) : survivalFun μ = fun x ↦ 1 - cdf μ x := by
  rfl

/-- Evaluation lemma for `survivalFun`. -/
@[simp, grind =]
theorem survivalFun_apply (μ : Measure ℝ) (x : ℝ) : survivalFun μ x = 1 - cdf μ x := by
  rfl

/-- Nonnegativity of `survivalFun`. -/
theorem survivalFun_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ survivalFun μ x := by
  rw [survivalFun_apply]
  exact sub_nonneg.mpr (cdf_le_one μ x)

/-- Upper bound `survivalFun μ x ≤ 1`. -/
theorem survivalFun_le_one (μ : Measure ℝ) (x : ℝ) : survivalFun μ x ≤ 1 := by
  rw [survivalFun_apply]
  exact sub_le_self 1 (cdf_nonneg μ x)

/-- Antitonicity of `survivalFun`. -/
theorem antitone_survivalFun (μ : Measure ℝ) : Antitone (survivalFun μ) :=
  fun _ _ hxy ↦ by
    rw [survivalFun_apply, survivalFun_apply]
    exact sub_le_sub_left (monotone_cdf μ hxy) 1

/-- Continuity of `survivalFun` when `cdf μ` is continuous. -/
theorem continuous_survivalFun {μ : Measure ℝ} (hμ : Continuous (cdf μ)) :
    Continuous (survivalFun μ) := by
  rw [survivalFun_def]
  exact continuous_const.sub hμ

/-- Single-block EIP-1559 base fee update rule
$b \mapsto b (1 + d \cdot \frac{g - T/2}{T/2})$ (`model.tex`, Eq. (2)). -/
noncomputable def baseFeeStep (d T g b : ℝ) : ℝ :=
  b * (1 + d * ((g - T / 2) / (T / 2)))

/-- Definitional unfolding of `baseFeeStep`. -/
theorem baseFeeStep_def :
    baseFeeStep = fun d T g b ↦ b * (1 + d * ((g - T / 2) / (T / 2))) := by
  rfl

/-- Evaluation lemma for `baseFeeStep`. -/
@[simp, grind =]
theorem baseFeeStep_apply (d T g b : ℝ) :
    baseFeeStep d T g b = b * (1 + d * ((g - T / 2) / (T / 2))) := by
  rfl

/-- Non-atomic (fluid) EIP-1559 base fee update map
$g(b) = b + b d \min\{1, 2\lambda \overline{F}(b + \varepsilon) - 1\}$
(`model.tex`, Eq. (4); `theoretical_analysis.tex`, Eq. (8)). -/
noncomputable def nonAtomicMap (μ : Measure ℝ) (d lam eps b : ℝ) : ℝ :=
  b + b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1)

/-- Definitional unfolding of `nonAtomicMap`. -/
theorem nonAtomicMap_def (μ : Measure ℝ) (d lam eps : ℝ) :
    nonAtomicMap μ d lam eps =
      fun b ↦ b + b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1) := by
  rfl

/-- Evaluation lemma for `nonAtomicMap`. -/
@[simp, grind =]
theorem nonAtomicMap_apply (μ : Measure ℝ) (d lam eps b : ℝ) :
    nonAtomicMap μ d lam eps b =
      b + b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1) := by
  rfl

/-- Multiplicative form `nonAtomicMap μ d lam eps b = b * (1 + d * min 1 (2 * lam * ... - 1))`. -/
theorem nonAtomicMap_eq_mul (μ : Measure ℝ) (d lam eps b : ℝ) :
    nonAtomicMap μ d lam eps b = b * (1 + d * min 1 (2 * lam * survivalFun μ (b + eps) - 1)) := by
  rw [nonAtomicMap_apply]
  ring

/-- Equivalence between the $T$-parameterized non-atomic arrival model
$b + b \frac{d}{T/2}(\min\{T, \lambda T \overline{F}(b + \varepsilon)\} - T/2)$ and
`nonAtomicMap` whenever $T > 0$ (`model.tex`, Eq. (4)). -/
theorem fluid_model_eq_nonAtomicMap {μ : Measure ℝ} {d lam eps T b : ℝ} (hT : 0 < T) :
    b + b * (d / (T / 2)) * (min T (lam * T * survivalFun μ (b + eps)) - T / 2) =
      nonAtomicMap μ d lam eps b := by
  have hT2 : 0 < T / 2 := half_pos hT
  have hT2_ne : T / 2 ≠ 0 := hT2.ne'
  rw [nonAtomicMap_apply]
  have hmin : (min T (lam * T * survivalFun μ (b + eps)) - T / 2) / (T / 2) =
      min 1 (2 * lam * survivalFun μ (b + eps) - 1) := by
    rw [sub_div, div_self hT2_ne, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hT2.le)]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    have hTdiv : T / (T / 2) = 2 := by field_simp
    have hlamdiv : lam * T * survivalFun μ (b + eps) / (T / 2) =
        2 * lam * survivalFun μ (b + eps) := by field_simp
    rw [hTdiv, hlamdiv, ← min_sub_sub_right]
    norm_num
  calc
    b + b * (d / (T / 2)) * (min T (lam * T * survivalFun μ (b + eps)) - T / 2)
      = b + b * d * ((min T (lam * T * survivalFun μ (b + eps)) - T / 2) / (T / 2)) := by ring
    _ = b + b * d * min 1 (2 * lam * survivalFun μ (b + eps) - 1) := by rw [hmin]

/-- When $\lambda = 1$ and $\varepsilon = 0$, `nonAtomicMap` simplifies to
$b (1 + d (2 \overline{F}(b) - 1)) = b (1 + d - 2 d F(b))$ (`theoretical_analysis.tex`, §3.2). -/
theorem nonAtomicMap_one_zero (μ : Measure ℝ) (d b : ℝ) :
    nonAtomicMap μ d 1 0 b = b * (1 + d - 2 * d * cdf μ b) := by
  rw [nonAtomicMap_eq_mul, add_zero, survivalFun_apply]
  have hle : 2 * 1 * (1 - cdf μ b) - 1 ≤ 1 := by linarith [cdf_nonneg μ b]
  rw [min_eq_right hle]
  ring

/-- Continuity of `nonAtomicMap μ d lam eps` whenever `cdf μ` is continuous. -/
theorem continuous_nonAtomicMap {μ : Measure ℝ} (hμ : Continuous (cdf μ)) (d lam eps : ℝ) :
    Continuous (nonAtomicMap μ d lam eps) := by
  rw [nonAtomicMap_def]
  have hsurv : Continuous (fun b : ℝ ↦ survivalFun μ (b + eps)) :=
    (continuous_survivalFun hμ).comp (continuous_id.add continuous_const)
  exact continuous_id.add ((continuous_id.mul continuous_const).mul
    (continuous_const.min ((continuous_const.mul hsurv).sub continuous_const)))

/-- Candidate equilibrium base fee $b^* = F^{-1}(1 - 1/(2\lambda)) - \varepsilon$ defined using
`MeasureTheory.Measure.quantile` (`theoretical_analysis.tex`, Eq. (7)). -/
noncomputable def equilibriumBaseFee (μ : Measure ℝ) (lam eps : ℝ) : ℝ :=
  μ.quantile (1 - 1 / (2 * lam)) - eps

/-- Definitional unfolding of `equilibriumBaseFee`. -/
theorem equilibriumBaseFee_def (μ : Measure ℝ) :
    equilibriumBaseFee μ = fun lam eps ↦ μ.quantile (1 - 1 / (2 * lam)) - eps := by
  rfl

/-- Evaluation lemma for `equilibriumBaseFee`. -/
@[simp, grind =]
theorem equilibriumBaseFee_apply (μ : Measure ℝ) (lam eps : ℝ) :
    equilibriumBaseFee μ lam eps = μ.quantile (1 - 1 / (2 * lam)) - eps := by
  rfl

/-- At $\lambda = 1$ and $\varepsilon = 0$, `equilibriumBaseFee` is `μ.quantile (1 / 2)`. -/
theorem equilibriumBaseFee_one_zero (μ : Measure ℝ) :
    equilibriumBaseFee μ 1 0 = μ.quantile (1 / 2) := by
  rw [equilibriumBaseFee_apply, sub_zero]
  norm_num

end ModelDefinitions

section DynamicalDefinitions

/-- A function $\Phi : \mathbb{R} \to \mathbb{R}$ is a strict Lyapunov (or potential) function for
$g : \mathbb{R} \to \mathbb{R}$ on a domain $S \subseteq \mathbb{R}$ if $\Phi(g(b)) < \Phi(b)$ for
every $b \in S$ that is not a fixed point of $g$ (`theoretical_analysis.tex`, §3.1). -/
def IsStrictLyapunovFn (g : ℝ → ℝ) (S : Set ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∀ b ∈ S, g b ≠ b → Phi (g b) < Phi b

/-- Definitional unfolding of `IsStrictLyapunovFn`. -/
theorem isStrictLyapunovFn_def (g : ℝ → ℝ) (S : Set ℝ) (Phi : ℝ → ℝ) :
    IsStrictLyapunovFn g S Phi = (∀ b ∈ S, g b ≠ b → Phi (g b) < Phi b) := by
  rfl

/-- Characterization of `IsStrictLyapunovFn`. -/
@[simp, grind =]
theorem isStrictLyapunovFn_iff {g : ℝ → ℝ} {S : Set ℝ} {Phi : ℝ → ℝ} :
    IsStrictLyapunovFn g S Phi ↔ ∀ b ∈ S, g b ≠ b → Phi (g b) < Phi b := by
  exact Iff.rfl

/-- A fixed point $b^*$ of $g : \mathbb{R} \to \mathbb{R}$ is *directionally stable* for the orbit
starting at $b_0$ if $(g(b_t) - b_t) / (b_t - b^*) < 0$ for every $t \in \mathbb{N}$ with
$b_t \ne b^*$ (`theoretical_analysis.tex`, Definition 3.3). -/
def IsDirectionallyStable (g : ℝ → ℝ) (b0 bStar : ℝ) : Prop :=
  Function.IsFixedPt g bStar ∧
    ∀ t : ℕ, g^[t] b0 ≠ bStar → (g (g^[t] b0) - g^[t] b0) / (g^[t] b0 - bStar) < 0

/-- Definitional unfolding of `IsDirectionallyStable`. -/
theorem isDirectionallyStable_def (g : ℝ → ℝ) (b0 bStar : ℝ) :
    IsDirectionallyStable g b0 bStar =
      (Function.IsFixedPt g bStar ∧
        ∀ t : ℕ, g^[t] b0 ≠ bStar → (g (g^[t] b0) - g^[t] b0) / (g^[t] b0 - bStar) < 0) := by
  rfl

/-- Characterization of `IsDirectionallyStable`. -/
@[simp, grind =]
theorem isDirectionallyStable_iff {g : ℝ → ℝ} {b0 bStar : ℝ} :
    IsDirectionallyStable g b0 bStar ↔
      Function.IsFixedPt g bStar ∧
        ∀ t : ℕ, g^[t] b0 ≠ bStar → (g (g^[t] b0) - g^[t] b0) / (g^[t] b0 - bStar) < 0 := by
  exact Iff.rfl

/-- Step-size convergence threshold
$d_F = \inf_{b > 0,\; b \ne b^*} \frac{(b^* / b)^2 - 1}{1 - 2 F(b)}$ where $b^* = F^{-1}(1/2)$
(`theoretical_analysis.tex`, Theorem 3.6). Note that restricting $b > 0$
matches the domain $\mathbb{R}_+ \to \mathbb{R}_+$ of the base fee dynamics in the proof. -/
noncomputable def thresholdStepSize (μ : Measure ℝ) : ℝ :=
  sInf {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ μ.quantile (1 / 2) ∧
    r = ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b)}

/-- Definitional unfolding of `thresholdStepSize`. -/
theorem thresholdStepSize_def (μ : Measure ℝ) :
    thresholdStepSize μ =
      sInf {r : ℝ | ∃ b : ℝ, 0 < b ∧ b ≠ μ.quantile (1 / 2) ∧
        r = ((μ.quantile (1 / 2) / b) ^ 2 - 1) / (1 - 2 * cdf μ b)} := by
  rfl

end DynamicalDefinitions

end Papers.arxiv_2102_10567
