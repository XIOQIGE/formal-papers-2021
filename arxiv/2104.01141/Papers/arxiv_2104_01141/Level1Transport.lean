module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, "Multilevel
   Iteration Method for Binary Stochastic Transport Problems", arXiv:2104.01141,
   https://arxiv.org/abs/2104.01141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01141.Benchmarks
public import Papers.arxiv_2104_01141.LowOrderHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Level 1 Duhamel Transport Solver and Inner Gauss–Seidel Operator

Formalization of the inner Level 1 high-order single-material transport subproblem, analytical
Duhamel characteristic inversion, existence and uniqueness, and inner material Gauss–Seidel sweep
operators for Dmitriy Y. Anistratov, *Multilevel Iteration Method for Binary Stochastic Transport
Problems*, arXiv:2104.01141 (Section 3), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_01141.highOrderSource`, `effAttenuation`, `duhamelTransportSolve`:
  exact analytical characteristic / Duhamel solution operator on $[0, X] \times [-1, 1]$ for the
  single-material high-order streaming-collision-exchange subproblem, with exact inflow boundary
  matching, spatial continuity, interior differentiability, pointwise satisfaction of
  `transportOpL`, and positivity preservation.
* `Papers.arxiv_2104_01141.IsSingleMaterialHighOrderSubproblem`, `IsLevel1GSSweepStep`,
  `IsLevel1GSCycles`, `level1GSOp`, `level1GSUpdateMat2`, `level1GSCycles`: relational and explicit
  operators for the inner Level 1 material Gauss–Seidel relaxation cycles, together with classical
  existence and Mean-Value-Theorem uniqueness (`IsSingleMaterialHighOrderSubproblem.unique`), and
  exact fixed-point invariance on classical LP BSM solutions.

## Source correspondence

* Section 3 (Algorithm 1, Level 1 inner Gauss–Seidel sweeps):
  `highOrderSource`, `effAttenuation`, `duhamelTransportSolve`,
  `IsSingleMaterialHighOrderSubproblem`, `IsLevel1GSSweepStep`, `IsLevel1GSCycles`, `level1GSOp`,
  `level1GSUpdateMat2`, `level1GSCycles`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01141

open MeasureTheory Set Filter
open scoped Topology

/-! ### High-Order Single-Material Effective Source and Characteristic Attenuation -/

/-- Effective right-hand-side source divided by $p_\ell$ for the single-material high-order
transport equation:
$S_\ell(x, \mu) = \frac{|\mu|}{\lambda_\ell}\psi_{\mathrm{other}}(x, \mu) +
\frac{1}{2}\sigma_{s,\ell}\phi_\ell(x) + \frac{1}{2}q_\ell(x)$. -/
noncomputable def highOrderSource (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (φStage : BinaryMaterial → ℝ → ℝ) (ψOther : ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x μ : ℝ) : ℝ :=
  (|μ| / M.chordLength ℓ) * ψOther x μ + (1 / 2) * M.sigmaS ℓ * φStage ℓ x + (1 / 2) * q ℓ x

lemma highOrderSource_def (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (φStage : BinaryMaterial → ℝ → ℝ) (ψOther : ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x μ : ℝ) :
    highOrderSource M q φStage ψOther ℓ x μ =
      (|μ| / M.chordLength ℓ) * ψOther x μ +
        (1 / 2) * M.sigmaS ℓ * φStage ℓ x + (1 / 2) * q ℓ x := rfl

/-- Multiplying `highOrderSource` by $p_\ell$ recovers the exact high-order right-hand side
$\frac{|\mu|}{\lambda_{\ell'}} p_{\ell'} \psi_{\mathrm{other}} + \frac{1}{2}\sigma_{s,\ell} p_\ell
\phi_\ell + \frac{1}{2} p_\ell q_\ell$ via Markov detailed balance
$p_\ell / \lambda_\ell = p_{\ell'} / \lambda_{\ell'}$. -/
lemma prob_mul_highOrderSource (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (φStage : BinaryMaterial → ℝ → ℝ) (ψOther : ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x μ : ℝ) :
    M.prob ℓ * highOrderSource M q φStage ψOther ℓ x μ =
      (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψOther x μ +
        (1 / 2) * M.sigmaS ℓ * M.prob ℓ * φStage ℓ x +
        (1 / 2) * M.prob ℓ * q ℓ x := by
  rw [highOrderSource_def]
  have hexch := M.prob_div_chordLength_other ℓ
  have h1 : M.prob ℓ * ((|μ| / M.chordLength ℓ) * ψOther x μ) =
      |μ| * (M.prob ℓ / M.chordLength ℓ) * ψOther x μ := by ring
  have h2 : (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψOther x μ =
      |μ| * (M.prob ℓ.other / M.chordLength ℓ.other) * ψOther x μ := by ring
  linarith [h1, h2, congrArg (fun z ↦ |μ| * z * ψOther x μ) hexch]

lemma highOrderSource_sub_other (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (φStage : BinaryMaterial → ℝ → ℝ) (ψA ψB : ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x μ : ℝ) :
    highOrderSource M q φStage ψA ℓ x μ - highOrderSource M q φStage ψB ℓ x μ =
      (|μ| / M.chordLength ℓ) * (ψA x μ - ψB x μ) := by
  simp only [highOrderSource_def]; ring

lemma highOrderSource_nonneg (M : BinaryStochasticMedium) {q φStage : BinaryMaterial → ℝ → ℝ}
    {ψOther : ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {x μ : ℝ}
    (hq : 0 ≤ q ℓ x) (hφ : 0 ≤ φStage ℓ x) (hψ : 0 ≤ ψOther x μ) :
    0 ≤ highOrderSource M q φStage ψOther ℓ x μ := by
  rw [highOrderSource_def]
  have h1 : 0 ≤ (|μ| / M.chordLength ℓ) * ψOther x μ :=
    mul_nonneg (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le) hψ
  have h2 : 0 ≤ (1 / 2 : ℝ) * M.sigmaS ℓ * φStage ℓ x :=
    mul_nonneg (mul_nonneg (by norm_num) (M.sigmaS_nonneg ℓ)) hφ
  have h3 : 0 ≤ (1 / 2 : ℝ) * q ℓ x := mul_nonneg (by norm_num) hq
  linarith

lemma continuousOn_highOrderSource_x (M : BinaryStochasticMedium)
    {q φStage : BinaryMaterial → ℝ → ℝ} {ψOther : ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} {μ : ℝ}
    (hq : ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψ : ContinuousOn (fun x ↦ ψOther x μ) (Icc 0 M.slabWidth)) :
    ContinuousOn (fun x ↦ highOrderSource M q φStage ψOther ℓ x μ) (Icc 0 M.slabWidth) :=
  ((continuousOn_const.mul hψ).add (continuousOn_const.mul hφ)).add (continuousOn_const.mul hq)

/-- Effective streaming-collision-exchange attenuation coefficient
$\alpha_\ell(\mu) = \sigma_{t,\ell} + |\mu| / \lambda_\ell$. -/
noncomputable def effAttenuation (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) (μ : ℝ) : ℝ :=
  M.sigmaT ℓ + |μ| / M.chordLength ℓ

lemma effAttenuation_def (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) (μ : ℝ) :
    effAttenuation M ℓ μ = M.sigmaT ℓ + |μ| / M.chordLength ℓ := rfl

lemma effAttenuation_nonneg (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) (μ : ℝ) :
    0 ≤ effAttenuation M ℓ μ :=
  add_nonneg (M.sigmaT_nonneg ℓ) (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le)

lemma effAttenuation_ge_sigmaT (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) (μ : ℝ) :
    M.sigmaT ℓ ≤ effAttenuation M ℓ μ :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le)

lemma effAttenuation_pos_of_ne_zero (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) {μ : ℝ}
    (hμ : μ ≠ 0) : 0 < effAttenuation M ℓ μ :=
  add_pos_of_nonneg_of_pos (M.sigmaT_nonneg ℓ) (div_pos (abs_pos.mpr hμ) (M.chordLength_pos ℓ))

lemma effAttenuation_pos_of_sigmaT_pos (M : BinaryStochasticMedium) {ℓ : BinaryMaterial}
    (hσ : 0 < M.sigmaT ℓ) (μ : ℝ) : 0 < effAttenuation M ℓ μ :=
  lt_of_lt_of_le hσ (effAttenuation_ge_sigmaT M ℓ μ)

lemma chordLength_mul_effAttenuation (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) (μ : ℝ) :
    M.chordLength ℓ * effAttenuation M ℓ μ = opticalChordThickness M ℓ + |μ| := by
  rw [effAttenuation_def, opticalChordThickness_def, mul_add,
    mul_div_cancel₀ _ (M.chordLength_pos ℓ).ne']

/-! ### Exact Analytical Duhamel / Characteristic Transport Solver -/

/-- Exact closed-form characteristic / Duhamel solution operator on $[0, X] \times [-1, 1]$ for the
single-material transport boundary-value problem
$\mu \partial_x \psi_\ell + (\sigma_{t,\ell} + |\mu|/\lambda_\ell) \psi_\ell = S(x, \mu)$ with
incoming boundary data `bc.psiInPos ℓ` at $x = 0$ ($\mu > 0$) and `bc.psiInNeg ℓ` at $x = X$
($\mu < 0$). -/
noncomputable def duhamelTransportSolve (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  if 0 < μ then
    Real.exp (-(effAttenuation M ℓ μ / μ) * x) * bc.psiInPos ℓ μ +
      (1 / μ) * ∫ y in (0 : ℝ)..x,
        Real.exp (-(effAttenuation M ℓ μ / μ) * (x - y)) * S y μ
  else if μ < 0 then
    Real.exp (-(effAttenuation M ℓ μ / |μ|) * (M.slabWidth - x)) * bc.psiInNeg ℓ μ +
      (1 / |μ|) * ∫ y in x..M.slabWidth,
        Real.exp (-(effAttenuation M ℓ μ / |μ|) * (y - x)) * S y μ
  else
    S x 0 / M.sigmaT ℓ

lemma duhamelTransportSolve_def (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) (x μ : ℝ) :
    duhamelTransportSolve M bc ℓ S x μ =
      if 0 < μ then
        Real.exp (-(effAttenuation M ℓ μ / μ) * x) * bc.psiInPos ℓ μ +
          (1 / μ) * ∫ y in (0 : ℝ)..x,
            Real.exp (-(effAttenuation M ℓ μ / μ) * (x - y)) * S y μ
      else if μ < 0 then
        Real.exp (-(effAttenuation M ℓ μ / |μ|) * (M.slabWidth - x)) * bc.psiInNeg ℓ μ +
          (1 / |μ|) * ∫ y in x..M.slabWidth,
            Real.exp (-(effAttenuation M ℓ μ / |μ|) * (y - x)) * S y μ
      else
        S x 0 / M.sigmaT ℓ := rfl

lemma duhamelTransportSolve_of_pos (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) (x : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    duhamelTransportSolve M bc ℓ S x μ =
      Real.exp (-(effAttenuation M ℓ μ / μ) * x) * bc.psiInPos ℓ μ +
        (1 / μ) * ∫ y in (0 : ℝ)..x,
          Real.exp (-(effAttenuation M ℓ μ / μ) * (x - y)) * S y μ := by
  simp [duhamelTransportSolve_def, hμ]

lemma duhamelTransportSolve_of_neg (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) (x : ℝ) {μ : ℝ} (hμ : μ < 0) :
    duhamelTransportSolve M bc ℓ S x μ =
      Real.exp (-(effAttenuation M ℓ μ / |μ|) * (M.slabWidth - x)) * bc.psiInNeg ℓ μ +
        (1 / |μ|) * ∫ y in x..M.slabWidth,
          Real.exp (-(effAttenuation M ℓ μ / |μ|) * (y - x)) * S y μ := by
  have hnp : ¬ 0 < μ := not_lt.mpr hμ.le
  simp [duhamelTransportSolve_def, hnp, hμ]

@[simp] lemma duhamelTransportSolve_zero (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelTransportSolve M bc ℓ S x 0 = S x 0 / M.sigmaT ℓ := by
  simp [duhamelTransportSolve_def]

lemma duhamelTransportSolve_congr_on (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) {S₁ S₂ : ℝ → ℝ → ℝ} {μ : ℝ}
    (hS : ∀ y ∈ Icc 0 M.slabWidth, S₁ y μ = S₂ y μ) {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) :
    duhamelTransportSolve M bc ℓ S₁ x μ = duhamelTransportSolve M bc ℓ S₂ x μ := by
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · rw [duhamelTransportSolve_of_pos M bc ℓ _ x hpos,
      duhamelTransportSolve_of_pos M bc ℓ _ x hpos]
    congr 2; refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy; rw [hS y ⟨hy.1, hy.2.trans hx.2⟩]
  · rw [duhamelTransportSolve_zero, duhamelTransportSolve_zero, hS x hx]
  · rw [duhamelTransportSolve_of_neg M bc ℓ _ x hneg,
      duhamelTransportSolve_of_neg M bc ℓ _ x hneg]
    congr 2; refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy; rw [hS y ⟨hx.1.trans hy.1, hy.2⟩]

private lemma duhamelTransportSolve_pos_factored (M : BinaryStochasticMedium)
    (bc : SlabBoundaryCond) (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    duhamelTransportSolve M bc ℓ S x μ =
      Real.exp (-(effAttenuation M ℓ μ / μ) * x) *
        (bc.psiInPos ℓ μ + (1 / μ) *
          ∫ y in (0 : ℝ)..x, Real.exp ((effAttenuation M ℓ μ / μ) * y) * S y μ) := by
  set r := effAttenuation M ℓ μ / μ
  rw [duhamelTransportSolve_of_pos M bc ℓ S x hμ]
  have hker : (fun y ↦ Real.exp (-r * (x - y)) * S y μ) =
      fun y ↦ Real.exp (-r * x) * (Real.exp (r * y) * S y μ) := funext fun y ↦ by
    rw [← mul_assoc, ← Real.exp_add]; congr 1
    simp [r]; ring
  rw [hker, intervalIntegral.integral_const_mul]
  set I := ∫ y in (0 : ℝ)..x, Real.exp (r * y) * S y μ
  ring

private lemma duhamelTransportSolve_neg_factored (M : BinaryStochasticMedium)
    (bc : SlabBoundaryCond) (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) {μ : ℝ} (hμ : μ < 0) (x : ℝ) :
    duhamelTransportSolve M bc ℓ S x μ =
      Real.exp ((effAttenuation M ℓ μ / |μ|) * x) *
        (Real.exp (-(effAttenuation M ℓ μ / |μ|) * M.slabWidth) * bc.psiInNeg ℓ μ +
          (1 / |μ|) * ∫ y in x..M.slabWidth,
            Real.exp (-(effAttenuation M ℓ μ / |μ|) * y) * S y μ) := by
  set r := effAttenuation M ℓ μ / |μ|
  rw [duhamelTransportSolve_of_neg M bc ℓ S x hμ]
  have hbc : Real.exp (-r * (M.slabWidth - x)) =
      Real.exp (r * x) * Real.exp (-r * M.slabWidth) := by
    rw [← Real.exp_add]; congr 1; ring
  have hker : (fun y ↦ Real.exp (-r * (y - x)) * S y μ) =
      fun y ↦ Real.exp (r * x) * (Real.exp (-r * y) * S y μ) := funext fun y ↦ by
    rw [← mul_assoc, ← Real.exp_add]; congr 1
    simp [r]; ring
  rw [hbc, hker, intervalIntegral.integral_const_mul]
  set I := ∫ y in x..M.slabWidth, Real.exp (-r * y) * S y μ
  ring

/-- Left inflow boundary matching: at $x = 0$ and $\mu > 0$, `duhamelTransportSolve` equals
`bc.psiInPos ℓ μ`. -/
@[simp] theorem duhamelTransportSolve_bc_left (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    duhamelTransportSolve M bc ℓ S 0 μ = bc.psiInPos ℓ μ := by
  rw [duhamelTransportSolve_of_pos M bc ℓ S 0 hμ, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, mul_zero, add_zero]

/-- Right inflow boundary matching: at $x = X$ and $\mu < 0$, `duhamelTransportSolve` equals
`bc.psiInNeg ℓ μ`. -/
@[simp] theorem duhamelTransportSolve_bc_right (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) (S : ℝ → ℝ → ℝ) {μ : ℝ} (hμ : μ < 0) :
    duhamelTransportSolve M bc ℓ S M.slabWidth μ = bc.psiInNeg ℓ μ := by
  rw [duhamelTransportSolve_of_neg M bc ℓ S M.slabWidth hμ, sub_self, mul_zero, Real.exp_zero,
    one_mul, intervalIntegral.integral_same, mul_zero, add_zero]

private lemma continuousOn_integral_from_left {X : ℝ} (hX : 0 ≤ X) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 X)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, g y) (Icc 0 X) := by
  obtain ⟨C, hC'⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  have hC : ∀ y ∈ Icc 0 X, ‖g y‖ ≤ C := fun y hy ↦ hC' ⟨y, hy, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0 ⟨le_rfl, hX⟩)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun z hz hxz ↦ ?_⟩
  have hint_x : IntervalIntegrable g volume 0 x :=
    (hg.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hint_z : IntervalIntegrable g volume 0 z :=
    (hg.mono (Icc_subset_Icc_right hz.2)).intervalIntegrable_of_Icc hz.1
  have hint_xz : IntervalIntegrable g volume x z :=
    (hg.mono (uIcc_subset_Icc hx hz)).intervalIntegrable
  have hsub : (∫ y in (0 : ℝ)..z, g y) - ∫ y in (0 : ℝ)..x, g y = ∫ y in x..z, g y := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_x hint_xz
    linarith
  rw [Real.dist_eq, hsub]
  have hbd : ‖∫ y in x..z, g y‖ ≤ C * |z - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      hC y (uIcc_subset_Icc hx hz (Ioc_subset_Icc_self hy))
  rw [Real.norm_eq_abs] at hbd
  have hlt : C * |z - x| < (C + 1) * (ε / (C + 1)) := by
    have hd : |z - x| < ε / (C + 1) := by simpa [Real.dist_eq] using hxz
    nlinarith [abs_nonneg (z - x)]
  exact hbd.trans_lt (hlt.trans_eq (mul_div_cancel₀ _ (by linarith)))

private lemma continuousOn_integral_to_right {X : ℝ} (hX : 0 ≤ X) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 X)) :
    ContinuousOn (fun x ↦ ∫ y in x..X, g y) (Icc 0 X) := by
  have heq : EqOn (fun x ↦ (∫ y in (0 : ℝ)..X, g y) - ∫ y in (0 : ℝ)..x, g y)
      (fun x ↦ ∫ y in x..X, g y) (Icc 0 X) := fun x hx ↦ by
    have h0x : IntervalIntegrable g volume 0 x :=
      (hg.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have hxX : IntervalIntegrable g volume x X :=
      (hg.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h0x hxX]; ring
  exact (continuousOn_const.sub (continuousOn_integral_from_left hX hg)).congr heq.symm

/-- Spatial continuity: for every angle $\mu$, if $x \mapsto S(x, \mu)$ is continuous on $[0, X]$,
then $x \mapsto \mathrm{duhamelTransportSolve}\ M\ bc\ \ell\ S\ x\ \mu$ is continuous on $[0, X]$.
-/
theorem continuousOn_duhamelTransportSolve_x (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) {S : ℝ → ℝ → ℝ} {μ : ℝ}
    (hS : ContinuousOn (fun x ↦ S x μ) (Icc 0 M.slabWidth)) :
    ContinuousOn (fun x ↦ duhamelTransportSolve M bc ℓ S x μ) (Icc 0 M.slabWidth) := by
  have hX : 0 ≤ M.slabWidth := M.slabWidth_pos.le
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · have hrw : (fun x ↦ duhamelTransportSolve M bc ℓ S x μ) = fun x ↦
        Real.exp (-(effAttenuation M ℓ μ / μ) * x) *
          (bc.psiInPos ℓ μ + (1 / μ) *
            ∫ y in (0 : ℝ)..x, Real.exp ((effAttenuation M ℓ μ / μ) * y) * S y μ) :=
      funext (duhamelTransportSolve_pos_factored M bc ℓ S hpos)
    rw [hrw]
    have hexp1 : ContinuousOn (fun x ↦ Real.exp (-(effAttenuation M ℓ μ / μ) * x))
        (Icc 0 M.slabWidth) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hexp2 : ContinuousOn (fun y ↦ Real.exp ((effAttenuation M ℓ μ / μ) * y) * S y μ)
        (Icc 0 M.slabWidth) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hS
    exact hexp1.mul (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_integral_from_left hX hexp2)))
  · have hrw : (fun x ↦ duhamelTransportSolve M bc ℓ S x 0) = fun x ↦ S x 0 / M.sigmaT ℓ :=
      funext fun x ↦ duhamelTransportSolve_zero M bc ℓ S x
    rw [hrw]; exact hS.div_const _
  · have hrw : (fun x ↦ duhamelTransportSolve M bc ℓ S x μ) = fun x ↦
        Real.exp ((effAttenuation M ℓ μ / |μ|) * x) *
          (Real.exp (-(effAttenuation M ℓ μ / |μ|) * M.slabWidth) * bc.psiInNeg ℓ μ +
            (1 / |μ|) * ∫ y in x..M.slabWidth,
              Real.exp (-(effAttenuation M ℓ μ / |μ|) * y) * S y μ) :=
      funext (duhamelTransportSolve_neg_factored M bc ℓ S hneg)
    rw [hrw]
    have hexp1 : ContinuousOn (fun x ↦ Real.exp ((effAttenuation M ℓ μ / |μ|) * x))
        (Icc 0 M.slabWidth) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hexp2 : ContinuousOn (fun y ↦ Real.exp (-(effAttenuation M ℓ μ / |μ|) * y) * S y μ)
        (Icc 0 M.slabWidth) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hS
    exact hexp1.mul (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_integral_to_right hX hexp2)))

/-- Interior spatial derivative of `duhamelTransportSolve` for $\mu > 0$. -/
lemma hasDerivAt_duhamelTransportSolve_pos (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) {S : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hS : ContinuousOn (fun y ↦ S y μ) (Icc 0 M.slabWidth))
    {x : ℝ} (hx : x ∈ Ioo 0 M.slabWidth) :
    HasDerivAt (fun y ↦ duhamelTransportSolve M bc ℓ S y μ)
      (-(effAttenuation M ℓ μ / μ) * duhamelTransportSolve M bc ℓ S x μ + (1 / μ) * S x μ) x := by
  set r := effAttenuation M ℓ μ / μ
  let g : ℝ → ℝ := fun y ↦ Real.exp (r * y) * S y μ
  have hg_cont : ContinuousOn g (Icc 0 M.slabWidth) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hS
  have hg_int : IntervalIntegrable g volume 0 x :=
    (hg_cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hg_cat : ContinuousAt g x := hg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      (μ := volume) isOpen_Ioo) (x := x) hx
  have hftc : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_cat
  have hexp : HasDerivAt (fun y ↦ Real.exp (-r * y)) (-r * Real.exp (-r * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-r)).exp
  have hinner : HasDerivAt (fun y ↦ bc.psiInPos ℓ μ + (1 / μ) * ∫ t in (0 : ℝ)..y, g t)
      ((1 / μ) * g x) x := by
    simpa using (hftc.const_mul (1 / μ)).const_add (bc.psiInPos ℓ μ)
  have hprod := hexp.mul hinner
  have hrw : (fun y ↦ duhamelTransportSolve M bc ℓ S y μ) =
      fun y ↦ Real.exp (-r * y) * (bc.psiInPos ℓ μ + (1 / μ) * ∫ t in (0 : ℝ)..y, g t) :=
    funext (duhamelTransportSolve_pos_factored M bc ℓ S hμ)
  rw [hrw]
  refine hprod.congr_deriv ?_
  have hexp_cancel : Real.exp (-r * x) * ((1 / μ) * g x) = (1 / μ) * S x μ := by
    dsimp only [g]
    calc Real.exp (-r * x) * ((1 / μ) * (Real.exp (r * x) * S x μ))
        = (1 / μ) * ((Real.exp (-r * x) * Real.exp (r * x)) * S x μ) := by ring
      _ = (1 / μ) * S x μ := by rw [← Real.exp_add]; simp
  rw [duhamelTransportSolve_pos_factored M bc ℓ S hμ x, hexp_cancel]; ring

/-- Interior spatial derivative of `duhamelTransportSolve` for $\mu < 0$. -/
lemma hasDerivAt_duhamelTransportSolve_neg (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) {S : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : μ < 0)
    (hS : ContinuousOn (fun y ↦ S y μ) (Icc 0 M.slabWidth))
    {x : ℝ} (hx : x ∈ Ioo 0 M.slabWidth) :
    HasDerivAt (fun y ↦ duhamelTransportSolve M bc ℓ S y μ)
      ((effAttenuation M ℓ μ / |μ|) * duhamelTransportSolve M bc ℓ S x μ -
        (1 / |μ|) * S x μ) x := by
  set r := effAttenuation M ℓ μ / |μ|
  let g : ℝ → ℝ := fun y ↦ Real.exp (-r * y) * S y μ
  have hg_cont : ContinuousOn g (Icc 0 M.slabWidth) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hS
  have hg_int : IntervalIntegrable g volume x M.slabWidth :=
    (hg_cont.mono (Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le
  have hg_cat : ContinuousAt g x := hg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      (μ := volume) isOpen_Ioo) (x := x) hx
  have hftc : HasDerivAt (fun y ↦ ∫ t in y..M.slabWidth, g t) (-g x) x :=
    intervalIntegral.integral_hasDerivAt_left hg_int hg_meas hg_cat
  have hexp : HasDerivAt (fun y ↦ Real.exp (r * y)) (r * Real.exp (r * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
  have hinner : HasDerivAt
      (fun y ↦ Real.exp (-r * M.slabWidth) * bc.psiInNeg ℓ μ +
        (1 / |μ|) * ∫ t in y..M.slabWidth, g t)
      ((1 / |μ|) * (-g x)) x := by
    simpa using (hftc.const_mul (1 / |μ|)).const_add
      (Real.exp (-r * M.slabWidth) * bc.psiInNeg ℓ μ)
  have hprod := hexp.mul hinner
  have hrw : (fun y ↦ duhamelTransportSolve M bc ℓ S y μ) = fun y ↦
      Real.exp (r * y) * (Real.exp (-r * M.slabWidth) * bc.psiInNeg ℓ μ +
        (1 / |μ|) * ∫ t in y..M.slabWidth, g t) :=
    funext (duhamelTransportSolve_neg_factored M bc ℓ S hμ)
  rw [hrw]
  refine hprod.congr_deriv ?_
  have hexp_cancel : Real.exp (r * x) * ((1 / |μ|) * (-g x)) = -((1 / |μ|) * S x μ) := by
    dsimp only [g]
    calc Real.exp (r * x) * ((1 / |μ|) * -(Real.exp (-r * x) * S x μ))
        = -((1 / |μ|) * ((Real.exp (r * x) * Real.exp (-r * x)) * S x μ)) := by ring
      _ = -((1 / |μ|) * S x μ) := by rw [← Real.exp_add]; simp
  rw [duhamelTransportSolve_neg_factored M bc ℓ S hμ x, hexp_cancel]; ring

/-- Interior differentiability of `duhamelTransportSolve` in $x \in (0, X)$ for every nonzero
direction cosine $\mu \neq 0$. -/
lemma differentiableAt_duhamelTransportSolve (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) {S : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hS : ContinuousOn (fun y ↦ S y μ) (Icc 0 M.slabWidth))
    {x : ℝ} (hx : x ∈ Ioo 0 M.slabWidth) :
    DifferentiableAt ℝ (fun y ↦ duhamelTransportSolve M bc ℓ S y μ) x := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · exact (hasDerivAt_duhamelTransportSolve_neg M bc ℓ hneg hS hx).differentiableAt
  · exact (hasDerivAt_duhamelTransportSolve_pos M bc ℓ hpos hS hx).differentiableAt

/-- Exact satisfaction of $\mathcal{L}_\ell(\mathrm{duhamelTransportSolve}) = S$ on $(0, X)$ for
every nonzero direction cosine $\mu \neq 0$. -/
theorem transportOpL_duhamelTransportSolve_of_ne_zero (M : BinaryStochasticMedium)
    (bc : SlabBoundaryCond) (ℓ : BinaryMaterial) {S : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hS : ContinuousOn (fun y ↦ S y μ) (Icc 0 M.slabWidth))
    {x : ℝ} (hx : x ∈ Ioo 0 M.slabWidth) :
    transportOpL M ℓ (duhamelTransportSolve M bc ℓ S) x μ = S x μ := by
  rw [transportOpL_def, ← effAttenuation_def]
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · rw [(hasDerivAt_duhamelTransportSolve_neg M bc ℓ hneg hS hx).deriv, abs_of_neg hneg]
    have hne : -μ ≠ 0 := neg_ne_zero.mpr hμ
    field_simp [hne]; ring
  · rw [(hasDerivAt_duhamelTransportSolve_pos M bc ℓ hpos hS hx).deriv]
    field_simp [hμ]; ring

/-- Full-angle satisfaction of $\mathcal{L}_\ell(\mathrm{duhamelTransportSolve}) = S$ across all
$\mu \in [-1, 1]$ (including $\mu = 0$) when $\sigma_{t,\ell} > 0$. -/
theorem transportOpL_duhamelTransportSolve (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    {ℓ : BinaryMaterial} (hσ : 0 < M.sigmaT ℓ) {S : ℝ → ℝ → ℝ}
    (hS : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun y ↦ S y μ) (Icc 0 M.slabWidth))
    {x : ℝ} (hx : x ∈ Ioo 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    transportOpL M ℓ (duhamelTransportSolve M bc ℓ S) x μ = S x μ := by
  rcases eq_or_ne μ 0 with rfl | hne
  · rw [transportOpL_def, zero_mul, zero_add, abs_zero, zero_div, add_zero,
      duhamelTransportSolve_zero, mul_div_cancel₀ _ hσ.ne']
  · exact transportOpL_duhamelTransportSolve_of_ne_zero M bc ℓ hne (hS μ hμ) hx

/-- Weighted high-order operator identity $\mathcal{L}_\ell(p_\ell u) = p_\ell S$ for
`duhamelTransportSolve`. -/
theorem transportOpL_prob_duhamelTransportSolve (M : BinaryStochasticMedium)
    (bc : SlabBoundaryCond) {ℓ : BinaryMaterial} (hσ : 0 < M.sigmaT ℓ) {S : ℝ → ℝ → ℝ}
    (hS : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun y ↦ S y μ) (Icc 0 M.slabWidth))
    {x : ℝ} (hx : x ∈ Ioo 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    transportOpL M ℓ (fun y ν ↦ M.prob ℓ * duhamelTransportSolve M bc ℓ S y ν) x μ =
      M.prob ℓ * S x μ := by
  rw [transportOpL_const_mul, transportOpL_duhamelTransportSolve M bc hσ hS hx hμ]

/-- Nonnegativity preservation of `duhamelTransportSolve`: nonnegative inflow boundary conditions
and a nonnegative source on $[0, X] \times [-1, 1]$ produce a nonnegative angular flux everywhere on
$[0, X] \times [-1, 1]$. -/
theorem duhamelTransportSolve_nonneg (M : BinaryStochasticMedium) (bc : SlabBoundaryCond)
    (ℓ : BinaryMaterial) {S : ℝ → ℝ → ℝ}
    (hbc_pos : ∀ μ ∈ Ioc (0 : ℝ) 1, 0 ≤ bc.psiInPos ℓ μ)
    (hbc_neg : ∀ μ ∈ Ico (-1 : ℝ) 0, 0 ≤ bc.psiInNeg ℓ μ)
    (hS : ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ S x μ)
    {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ duhamelTransportSolve M bc ℓ S x μ := by
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · rw [duhamelTransportSolve_of_pos M bc ℓ S x hpos]
    refine add_nonneg (mul_nonneg (Real.exp_pos _).le (hbc_pos μ ⟨hpos, hμ.2⟩))
      (mul_nonneg (div_nonneg zero_le_one hpos.le)
        (intervalIntegral.integral_nonneg hx.1 fun y hy ↦
          mul_nonneg (Real.exp_pos _).le (hS y ⟨hy.1, hy.2.trans hx.2⟩ μ hμ)))
  · rw [duhamelTransportSolve_zero]
    exact div_nonneg (hS x hx 0 hμ) (M.sigmaT_nonneg ℓ)
  · rw [duhamelTransportSolve_of_neg M bc ℓ S x hneg]
    refine add_nonneg (mul_nonneg (Real.exp_pos _).le (hbc_neg μ ⟨hμ.1, hneg⟩))
      (mul_nonneg (div_nonneg zero_le_one (abs_nonneg μ))
        (intervalIntegral.integral_nonneg hx.2 fun y hy ↦
          mul_nonneg (Real.exp_pos _).le (hS y ⟨hx.1.trans hy.1, hy.2⟩ μ hμ)))

private lemma integral_exp_linear {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ y in a..b, Real.exp (c * y)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun t ↦ Real.exp (c * t) / c) (Real.exp (c * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul c).exp
    exact (h1.div_const c).congr_deriv (mul_div_cancel_left₀ _ hc)
  have hint : IntervalIntegrable (fun y ↦ Real.exp (c * y)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]

/-- Exact Duhamel exponential kernel integral on $[0, x]$ for $\mu > 0$:
$\frac{1}{\mu} \int_0^x e^{-(\alpha/\mu)(x - y)}\,dy = \frac{1 - e^{-(\alpha/\mu)x}}{\alpha}$. -/
lemma duhamel_kernel_integral_pos (M : BinaryStochasticMedium) (ℓ : BinaryMaterial)
    {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    (1 / μ) * (∫ y in (0 : ℝ)..x, Real.exp (-(effAttenuation M ℓ μ / μ) * (x - y))) =
      (1 - Real.exp (-(effAttenuation M ℓ μ / μ) * x)) / effAttenuation M ℓ μ := by
  have hα : 0 < effAttenuation M ℓ μ := effAttenuation_pos_of_ne_zero M ℓ hμ.ne'
  set r := effAttenuation M ℓ μ / μ
  have hr : 0 < r := div_pos hα hμ
  have hker : (fun y ↦ Real.exp (-r * (x - y))) =
      fun y ↦ Real.exp (-r * x) * Real.exp (r * y) := funext fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  rw [hker, intervalIntegral.integral_const_mul, integral_exp_linear hr.ne' 0 x, mul_zero,
    Real.exp_zero]
  have hmr : μ * r = effAttenuation M ℓ μ := mul_div_cancel₀ _ hμ.ne'
  have hexp1 : Real.exp (-r * x) * Real.exp (r * x) = 1 := by rw [← Real.exp_add]; simp
  calc (1 / μ) * (Real.exp (-r * x) * ((Real.exp (r * x) - 1) / r))
      = (Real.exp (-r * x) * Real.exp (r * x) - Real.exp (-r * x)) / (μ * r) := by
        field_simp [hμ.ne', hr.ne']
    _ = (1 - Real.exp (-r * x)) / effAttenuation M ℓ μ := by
        rw [hexp1, hmr]

/-- Exact Duhamel exponential kernel integral on $[x, X]$ for $\mu < 0$:
$\frac{1}{|\mu|} \int_x^X e^{-(\alpha/|\mu|)(y - x)}\,dy =
\frac{1 - e^{-(\alpha/|\mu|)(X - x)}}{\alpha}$. -/
lemma duhamel_kernel_integral_neg (M : BinaryStochasticMedium) (ℓ : BinaryMaterial)
    {μ : ℝ} (hμ : μ < 0) (x : ℝ) :
    (1 / |μ|) * (∫ y in x..M.slabWidth, Real.exp (-(effAttenuation M ℓ μ / |μ|) * (y - x))) =
      (1 - Real.exp (-(effAttenuation M ℓ μ / |μ|) * (M.slabWidth - x))) /
        effAttenuation M ℓ μ := by
  have hα : 0 < effAttenuation M ℓ μ := effAttenuation_pos_of_ne_zero M ℓ hμ.ne
  have habs : 0 < |μ| := abs_pos.mpr hμ.ne
  set r := effAttenuation M ℓ μ / |μ|
  have hr : 0 < r := div_pos hα habs
  have hker : (fun y ↦ Real.exp (-r * (y - x))) =
      fun y ↦ Real.exp (r * x) * Real.exp (-r * y) := funext fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  rw [hker, intervalIntegral.integral_const_mul,
    integral_exp_linear (neg_ne_zero.mpr hr.ne') x M.slabWidth]
  have hmr : |μ| * r = effAttenuation M ℓ μ := mul_div_cancel₀ _ habs.ne'
  have hexp1 : Real.exp (r * x) * Real.exp (-r * x) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (r * x) * Real.exp (-r * M.slabWidth) =
      Real.exp (-r * (M.slabWidth - x)) := by rw [← Real.exp_add]; congr 1; ring
  calc (1 / |μ|) * (Real.exp (r * x) * ((Real.exp (-r * M.slabWidth) - Real.exp (-r * x)) / (-r)))
      = (Real.exp (r * x) * Real.exp (-r * x) -
          Real.exp (r * x) * Real.exp (-r * M.slabWidth)) / (|μ| * r) := by
        field_simp [habs.ne', hr.ne']; ring
    _ = (1 - Real.exp (-r * (M.slabWidth - x))) / effAttenuation M ℓ μ := by
        rw [hexp1, hexp2, hmr]

/-! ### Level 1 High-Order Subproblem, Uniqueness, and Inner Gauss–Seidel Relaxation -/

/-- Classical boundary-value subproblem for a single material $\ell$ in Level 1 of the multilevel
iteration: $\mathcal{L}_\ell(p_\ell \psi_\ell) = \frac{|\mu|}{\lambda_{\ell'}} p_{\ell'}
\psi_{\mathrm{other}} + \frac{1}{2}\sigma_{s,\ell} p_\ell \phi_\ell^{(s)} +
\frac{1}{2} p_\ell q_\ell$ on $(0, X) \times [-1, 1]$ with incoming boundary conditions `bc`. -/
structure IsSingleMaterialHighOrderSubproblem (M : BinaryStochasticMedium)
    (q : BinaryMaterial → ℝ → ℝ) (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ)
    (ψOther : ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (ψ : ℝ → ℝ → ℝ) : Prop where
  /-- Spatial continuity of $x \mapsto \psi(x, \mu)$ on $[0, X]$ for every $\mu \in [-1, 1]$. -/
  continuousOn_x : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψ x μ) (Icc 0 M.slabWidth)
  /-- Interior spatial differentiability of $y \mapsto \psi(y, \mu)$ for $\mu \neq 0$. -/
  differentiableAt_x : ∀ x ∈ Ioo 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, μ ≠ 0 →
    DifferentiableAt ℝ (fun y ↦ ψ y μ) x
  /-- Pointwise satisfaction of the high-order single-material transport equation on $(0, X)$. -/
  highOrder_eq : ∀ x ∈ Ioo 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
    transportOpL M ℓ (fun y ν ↦ M.prob ℓ * ψ y ν) x μ =
      (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψOther x μ +
        (1 / 2) * M.sigmaS ℓ * M.prob ℓ * φStage ℓ x +
        (1 / 2) * M.prob ℓ * q ℓ x
  /-- Left incoming boundary condition at $x = 0$ for $\mu \in (0, 1]$. -/
  bc_left : ∀ μ ∈ Ioc (0 : ℝ) 1, ψ 0 μ = bc.psiInPos ℓ μ
  /-- Right incoming boundary condition at $x = X$ for $\mu \in [-1, 0)$. -/
  bc_right : ∀ μ ∈ Ico (-1 : ℝ) 0, ψ M.slabWidth μ = bc.psiInNeg ℓ μ

/-- Existence theorem: when $\sigma_{t,\ell} > 0$ and the spatial slices of $q_\ell$, $\phi_\ell$,
and $\psi_{\mathrm{other}}$ are continuous on $[0, X]$, `duhamelTransportSolve` solves
`IsSingleMaterialHighOrderSubproblem`. -/
theorem duhamelTransportSolve_isSingleMaterialHighOrderSubproblem (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    {ψOther : ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} (hσ : 0 < M.sigmaT ℓ)
    (hq : ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψ : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψOther x μ) (Icc 0 M.slabWidth)) :
    IsSingleMaterialHighOrderSubproblem M q bc φStage ψOther ℓ
      (duhamelTransportSolve M bc ℓ (highOrderSource M q φStage ψOther ℓ)) := by
  have hS : ∀ μ ∈ Icc (-1 : ℝ) 1,
      ContinuousOn (fun x ↦ highOrderSource M q φStage ψOther ℓ x μ) (Icc 0 M.slabWidth) :=
    fun μ hμ ↦ continuousOn_highOrderSource_x M hq hφ (hψ μ hμ)
  refine ⟨fun μ hμ ↦ continuousOn_duhamelTransportSolve_x M bc ℓ (hS μ hμ),
    fun x hx μ hμ hne ↦ differentiableAt_duhamelTransportSolve M bc ℓ hne (hS μ hμ) hx,
    fun x hx μ hμ ↦ ?_,
    fun μ hμ ↦ duhamelTransportSolve_bc_left M bc ℓ _ hμ.1,
    fun μ hμ ↦ duhamelTransportSolve_bc_right M bc ℓ _ hμ.2⟩
  rw [transportOpL_prob_duhamelTransportSolve M bc hσ hS hx hμ,
    prob_mul_highOrderSource M q φStage ψOther ℓ x μ]

private lemma eq_zero_on_Icc_of_homogeneous_transportOpL (M : BinaryStochasticMedium)
    {ℓ : BinaryMaterial} (hσ : 0 < M.sigmaT ℓ) {w : ℝ → ℝ → ℝ}
    (hw_cont : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ w x μ) (Icc 0 M.slabWidth))
    (hw_diff : ∀ x ∈ Ioo 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, μ ≠ 0 →
      DifferentiableAt ℝ (fun y ↦ w y μ) x)
    (hw_eq : ∀ x ∈ Ioo 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, transportOpL M ℓ w x μ = 0)
    (hw_left : ∀ μ ∈ Ioc (0 : ℝ) 1, w 0 μ = 0)
    (hw_right : ∀ μ ∈ Ico (-1 : ℝ) 0, w M.slabWidth μ = 0) :
    ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, w x μ = 0 := by
  intro x hx μ hμ
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact hw_left μ ⟨hpos, hμ.2⟩
    · set r := effAttenuation M ℓ μ / μ
      let H : ℝ → ℝ := fun y ↦ Real.exp (r * y) * w y μ
      have hH_cont : ContinuousOn H (Icc 0 x) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hw_cont μ hμ)).mono (Icc_subset_Icc_right hx.2)
      have hH_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt H 0 y := fun y hy ↦ by
        have hy_slab : y ∈ Ioo 0 M.slabWidth := ⟨hy.1, hy.2.trans_le hx.2⟩
        have hexp : HasDerivAt (fun z ↦ Real.exp (r * z)) (r * Real.exp (r * y)) y := by
          simpa [mul_comm] using ((hasDerivAt_id y).const_mul r).exp
        have hw_d := (hw_diff y hy_slab μ hμ hpos.ne').hasDerivAt
        have hode := hw_eq y hy_slab μ hμ
        rw [transportOpL_def, ← effAttenuation_def] at hode
        refine (hexp.mul hw_d).congr_deriv ?_
        have hrel : deriv (fun z ↦ w z μ) y + r * w y μ = 0 := by
          dsimp only [r]; field_simp [hpos.ne']; linarith
        calc r * Real.exp (r * y) * w y μ + Real.exp (r * y) * deriv (fun z ↦ w z μ) y
            = Real.exp (r * y) * (deriv (fun z ↦ w z μ) y + r * w y μ) := by ring
          _ = 0 := by rw [hrel, mul_zero]
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hx0 hH_cont
        (fun y hy ↦ hH_deriv y hy)
      have hH0 : H 0 = 0 := by simp [H, hw_left μ ⟨hpos, hμ.2⟩]
      have hHx : H x = 0 := by
        rw [hH0, sub_zero, sub_zero] at hc
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hx0.ne'
      exact (mul_eq_zero.mp hHx).resolve_left (Real.exp_ne_zero _)
  · have h_ioo : ∀ y ∈ Ioo 0 M.slabWidth, w y 0 = 0 := fun y hy ↦ by
      have hode := hw_eq y hy 0 hμ
      rw [transportOpL_def, zero_mul, zero_add, abs_zero, zero_div, add_zero] at hode
      exact (mul_eq_zero.mp hode).resolve_left hσ.ne'
    have h_eqOn : EqOn (fun y ↦ w y 0) (fun _ ↦ 0) (Icc 0 M.slabWidth) := by
      intro y hy
      have hlim : Tendsto (fun z ↦ w z 0) (𝓝[Ioo 0 M.slabWidth] y) (𝓝 (w y 0)) :=
        ((hw_cont 0 hμ).continuousWithinAt hy).mono_left
          (nhdsWithin_mono y Ioo_subset_Icc_self)
      have hlim0 : Tendsto (fun z ↦ w z 0) (𝓝[Ioo 0 M.slabWidth] y) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (h_ioo z hz).symm)
      have : (𝓝[Ioo 0 M.slabWidth] y).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo M.slabWidth_pos.ne]
        exact hy
      exact tendsto_nhds_unique hlim hlim0
    exact h_eqOn hx
  · rcases eq_or_lt_of_le hx.2 with rfl | hxX
    · exact hw_right μ ⟨hμ.1, hneg⟩
    · set r := effAttenuation M ℓ μ / μ
      let H : ℝ → ℝ := fun y ↦ Real.exp (r * y) * w y μ
      have hH_cont : ContinuousOn H (Icc x M.slabWidth) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hw_cont μ hμ)).mono (Icc_subset_Icc_left hx.1)
      have hH_deriv : ∀ y ∈ Ioo x M.slabWidth, HasDerivAt H 0 y := fun y hy ↦ by
        have hy_slab : y ∈ Ioo 0 M.slabWidth := ⟨hx.1.trans_lt hy.1, hy.2⟩
        have hexp : HasDerivAt (fun z ↦ Real.exp (r * z)) (r * Real.exp (r * y)) y := by
          simpa [mul_comm] using ((hasDerivAt_id y).const_mul r).exp
        have hw_d := (hw_diff y hy_slab μ hμ hneg.ne).hasDerivAt
        have hode := hw_eq y hy_slab μ hμ
        rw [transportOpL_def, ← effAttenuation_def] at hode
        refine (hexp.mul hw_d).congr_deriv ?_
        have hrel : deriv (fun z ↦ w z μ) y + r * w y μ = 0 := by
          dsimp only [r]; field_simp [hneg.ne]; linarith
        calc r * Real.exp (r * y) * w y μ + Real.exp (r * y) * deriv (fun z ↦ w z μ) y
            = Real.exp (r * y) * (deriv (fun z ↦ w z μ) y + r * w y μ) := by ring
          _ = 0 := by rw [hrel, mul_zero]
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hxX hH_cont
        (fun y hy ↦ hH_deriv y hy)
      have hHX : H M.slabWidth = 0 := by simp [H, hw_right μ ⟨hμ.1, hneg⟩]
      have hHx : H x = 0 := by
        rw [hHX, zero_sub] at hc
        have hd0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hxX.ne')
        linarith
      exact (mul_eq_zero.mp hHx).resolve_left (Real.exp_ne_zero _)

/-- **Uniqueness of the single-material high-order BVP**: when $\sigma_{t,\ell} > 0$, any two
classical solutions of `IsSingleMaterialHighOrderSubproblem` agree identically on
$[0, X] \times [-1, 1]$. -/
theorem IsSingleMaterialHighOrderSubproblem.unique {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {φStage : BinaryMaterial → ℝ → ℝ}
    {ψOther : ℝ → ℝ → ℝ} {ℓ : BinaryMaterial} (hσ : 0 < M.sigmaT ℓ)
    {ψA ψB : ℝ → ℝ → ℝ}
    (hA : IsSingleMaterialHighOrderSubproblem M q bc φStage ψOther ℓ ψA)
    (hB : IsSingleMaterialHighOrderSubproblem M q bc φStage ψOther ℓ ψB)
    {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    ψA x μ = ψB x μ := by
  have hw := eq_zero_on_Icc_of_homogeneous_transportOpL M hσ (w := fun y ν ↦ ψA y ν - ψB y ν)
    (fun ν hν ↦ (hA.continuousOn_x ν hν).sub (hB.continuousOn_x ν hν))
    (fun y hy ν hν hne ↦ (hA.differentiableAt_x y hy ν hν hne).sub
      (hB.differentiableAt_x y hy ν hν hne))
    (fun y hy ν hν ↦ by
      have h1 := hA.highOrder_eq y hy ν hν
      have h2 := hB.highOrder_eq y hy ν hν
      rw [transportOpL_const_mul] at h1 h2
      have heq : transportOpL M ℓ ψA y ν = transportOpL M ℓ ψB y ν :=
        mul_left_cancel₀ (M.prob_ne_zero ℓ) (h1.trans h2.symm)
      rcases eq_or_ne ν 0 with rfl | hne
      · rw [transportOpL_def, zero_mul, zero_add] at heq ⊢
        rw [transportOpL_def, zero_mul, zero_add] at heq; linarith
      · have hds : deriv (fun z ↦ ψA z ν - ψB z ν) y =
            deriv (fun z ↦ ψA z ν) y - deriv (fun z ↦ ψB z ν) y :=
          deriv_sub (hA.differentiableAt_x y hy ν hν hne)
            (hB.differentiableAt_x y hy ν hν hne)
        rw [transportOpL_def, hds]
        rw [transportOpL_def, transportOpL_def] at heq; linarith)
    (fun ν hν ↦ by rw [hA.bc_left ν hν, hB.bc_left ν hν, sub_self])
    (fun ν hν ↦ by rw [hA.bc_right ν hν, hB.bc_right ν hν, sub_self])
    x hx μ hμ
  exact sub_eq_zero.mp hw

/-- Exact Duhamel representation of any solution to `IsSingleMaterialHighOrderSubproblem` when
$\sigma_{t,\ell} > 0$. -/
theorem IsSingleMaterialHighOrderSubproblem.eq_duhamelTransportSolve
    {M : BinaryStochasticMedium} {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond}
    {φStage : BinaryMaterial → ℝ → ℝ} {ψOther : ℝ → ℝ → ℝ} {ℓ : BinaryMaterial}
    (hσ : 0 < M.sigmaT ℓ)
    (hq : ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψOther : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψOther x μ) (Icc 0 M.slabWidth))
    {ψ : ℝ → ℝ → ℝ} (hsol : IsSingleMaterialHighOrderSubproblem M q bc φStage ψOther ℓ ψ)
    {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    ψ x μ = duhamelTransportSolve M bc ℓ (highOrderSource M q φStage ψOther ℓ) x μ :=
  hsol.unique hσ (duhamelTransportSolve_isSingleMaterialHighOrderSubproblem M bc hσ hq hφ hψOther)
    hx hμ

/-- Relational predicate for a single Level 1 inner Gauss–Seidel sweep over the two material
high-order transport equations: first update $\psi_1^{\mathrm{next}}$ from $\psi_2^{\mathrm{prev}}$
and $\phi_1^{(s)}$, then update $\psi_2^{\mathrm{next}}$ from the newly computed
$\psi_1^{\mathrm{next}}$ and $\phi_2^{(s)}$. -/
structure IsLevel1GSSweepStep (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ)
    (ψ2Prev ψ1Next ψ2Next : ℝ → ℝ → ℝ) : Prop where
  /-- Material 1 high-order solve driven by $\psi_2^{\mathrm{prev}}$ and $\phi_1^{(s)}$. -/
  step_mat1 : IsSingleMaterialHighOrderSubproblem M q bc φStage ψ2Prev .mat1 ψ1Next
  /-- Material 2 high-order solve driven by the updated $\psi_1^{\mathrm{next}}$ and
  $\phi_2^{(s)}$. -/
  step_mat2 : IsSingleMaterialHighOrderSubproblem M q bc φStage ψ1Next .mat2 ψ2Next

/-- Relational $n$-cycle Level 1 inner Gauss–Seidel relaxation chain starting from initial guess
`ψInit` (using `ψInit .mat2` on the first sweep when `nCycles ≥ 1`). -/
def IsLevel1GSCycles (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) :
    ℕ → (BinaryMaterial → ℝ → ℝ) → (BinaryMaterial → ℝ → ℝ → ℝ) →
      (BinaryMaterial → ℝ → ℝ → ℝ) → Prop
  | 0, _, ψInit, ψOut =>
      ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, ψOut ℓ x μ = ψInit ℓ x μ
  | n + 1, φStage, ψInit, ψOut =>
      ∃ ψMid : BinaryMaterial → ℝ → ℝ → ℝ,
        IsLevel1GSCycles M q bc n φStage ψInit ψMid ∧
        IsLevel1GSSweepStep M q bc φStage (ψMid .mat2) (ψOut .mat1) (ψOut .mat2)

lemma isLevel1GSCycles_zero_iff (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ)
    (ψInit ψOut : BinaryMaterial → ℝ → ℝ → ℝ) :
    IsLevel1GSCycles M q bc 0 φStage ψInit ψOut ↔
      ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1, ψOut ℓ x μ = ψInit ℓ x μ := Iff.rfl

lemma isLevel1GSCycles_succ_iff (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (n : ℕ) (φStage : BinaryMaterial → ℝ → ℝ)
    (ψInit ψOut : BinaryMaterial → ℝ → ℝ → ℝ) :
    IsLevel1GSCycles M q bc (n + 1) φStage ψInit ψOut ↔
      ∃ ψMid : BinaryMaterial → ℝ → ℝ → ℝ,
        IsLevel1GSCycles M q bc n φStage ψInit ψMid ∧
        IsLevel1GSSweepStep M q bc φStage (ψMid .mat2) (ψOut .mat1) (ψOut .mat2) := Iff.rfl

lemma isLevel1GSCycles_one_of_sweep (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ)
    (ψInit ψOut : BinaryMaterial → ℝ → ℝ → ℝ)
    (hsweep : IsLevel1GSSweepStep M q bc φStage (ψInit .mat2) (ψOut .mat1) (ψOut .mat2)) :
    IsLevel1GSCycles M q bc 1 φStage ψInit ψOut :=
  ⟨ψInit, fun _ _ _ _ _ ↦ rfl, hsweep⟩

/-- Every classical LP BSM transport solution `ψ` solves `IsSingleMaterialHighOrderSubproblem`
with its own material scalar fluxes `φStage ℓ x = scalarFluxMoment (ψ ℓ x)`. -/
theorem IsBSMTransportSolution.isSingleMaterialHighOrderSubproblem {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) :
    IsSingleMaterialHighOrderSubproblem M q bc
      (fun m y ↦ scalarFluxMoment (ψ m y)) (ψ ℓ.other) ℓ (ψ ℓ) :=
  ⟨fun μ hμ ↦ (hsol.continuousOn_flux ℓ).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx ↦ ⟨hx, hμ⟩),
    fun x hx μ hμ _ ↦ hsol.differentiableAt_x ℓ x (Ioo_subset_Icc_self hx) μ hμ,
    fun x hx μ hμ ↦ by
      have h := hsol.highOrder_eq ℓ (Ioo_subset_Icc_self hx) hμ; linarith,
    hsol.bc_left ℓ, hsol.bc_right ℓ⟩

/-- Every classical LP BSM transport solution is a stationary fixed point of
`IsLevel1GSSweepStep`. -/
theorem IsBSMTransportSolution.isLevel1GSSweepStep {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) :
    IsLevel1GSSweepStep M q bc (fun m y ↦ scalarFluxMoment (ψ m y))
      (ψ .mat2) (ψ .mat1) (ψ .mat2) :=
  ⟨hsol.isSingleMaterialHighOrderSubproblem .mat1,
    hsol.isSingleMaterialHighOrderSubproblem .mat2⟩

/-- Every classical LP BSM transport solution is a stationary fixed point of `IsLevel1GSCycles` for
every cycle count `nCycles : ℕ`. -/
theorem IsBSMTransportSolution.isLevel1GSCycles {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (nCycles : ℕ) :
    IsLevel1GSCycles M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ψ := by
  induction nCycles with
  | zero => exact fun _ _ _ _ _ ↦ rfl
  | succ n ih => exact ⟨ψ, ih, hsol.isLevel1GSSweepStep⟩

/-! ### Explicit Duhamel Gauss–Seidel Operator -/

/-- Explicit Level 1 Gauss–Seidel sweep operator mapping $\psi_2^{\mathrm{prev}}$ to the updated
material angular flux field $\psi^{\mathrm{next}}$ via exact Duhamel characteristic inversion. -/
noncomputable def level1GSOp (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ) (ψ2Prev : ℝ → ℝ → ℝ) :
    BinaryMaterial → ℝ → ℝ → ℝ :=
  let ψ1 := duhamelTransportSolve M bc .mat1 (highOrderSource M q φStage ψ2Prev .mat1)
  let ψ2 := duhamelTransportSolve M bc .mat2 (highOrderSource M q φStage ψ1 .mat2)
  fun
    | .mat1 => ψ1
    | .mat2 => ψ2

/-- Explicit material-2 inner Gauss–Seidel map $\psi_2^{(n-1)} \mapsto \psi_2^{(n)}$. -/
noncomputable def level1GSUpdateMat2 (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ) (ψ2Prev : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ :=
  level1GSOp M q bc φStage ψ2Prev .mat2

/-- Explicit $n$-cycle Level 1 Gauss–Seidel relaxation operator mapping `ψInit` to
$\psi_\ell^{(n, s+1/3)}$. -/
noncomputable def level1GSCycles (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) :
    ℕ → (BinaryMaterial → ℝ → ℝ) → (BinaryMaterial → ℝ → ℝ → ℝ) →
      (BinaryMaterial → ℝ → ℝ → ℝ)
  | 0, _, ψInit => ψInit
  | n + 1, φStage, ψInit =>
      level1GSOp M q bc φStage ((level1GSUpdateMat2 M q bc φStage)^[n] (ψInit .mat2))

lemma level1GSOp_mat1 (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ) (ψ2Prev : ℝ → ℝ → ℝ) :
    level1GSOp M q bc φStage ψ2Prev .mat1 =
      duhamelTransportSolve M bc .mat1 (highOrderSource M q φStage ψ2Prev .mat1) := rfl

lemma level1GSOp_mat2 (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ) (ψ2Prev : ℝ → ℝ → ℝ) :
    level1GSOp M q bc φStage ψ2Prev .mat2 =
      duhamelTransportSolve M bc .mat2
        (highOrderSource M q φStage (level1GSOp M q bc φStage ψ2Prev .mat1) .mat2) := rfl

lemma level1GSUpdateMat2_def (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ) (ψ2Prev : ℝ → ℝ → ℝ) :
    level1GSUpdateMat2 M q bc φStage ψ2Prev = level1GSOp M q bc φStage ψ2Prev .mat2 := rfl

lemma level1GSCycles_mat2_eq_iterate (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (n : ℕ) (φStage : BinaryMaterial → ℝ → ℝ)
    (ψInit : BinaryMaterial → ℝ → ℝ → ℝ) :
    level1GSCycles M q bc n φStage ψInit .mat2 =
      (level1GSUpdateMat2 M q bc φStage)^[n] (ψInit .mat2) := by
  cases n with
  | zero => rfl
  | succ k => simp [level1GSCycles, Function.iterate_succ_apply', level1GSUpdateMat2_def]

lemma level1GSOp_congr_on (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (φStage : BinaryMaterial → ℝ → ℝ) {ψA ψB : ℝ → ℝ → ℝ}
    {μ : ℝ} (hψ : ∀ y ∈ Icc 0 M.slabWidth, ψA y μ = ψB y μ)
    (ℓ : BinaryMaterial) {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) :
    level1GSOp M q bc φStage ψA ℓ x μ = level1GSOp M q bc φStage ψB ℓ x μ := by
  have h1 : ∀ y ∈ Icc 0 M.slabWidth,
      level1GSOp M q bc φStage ψA .mat1 y μ = level1GSOp M q bc φStage ψB .mat1 y μ := by
    intro y hy
    rw [level1GSOp_mat1, level1GSOp_mat1]
    exact duhamelTransportSolve_congr_on M bc .mat1 (fun z hz ↦ by
      simp only [highOrderSource_def, hψ z hz]) hy
  cases ℓ with
  | mat1 => exact h1 x hx
  | mat2 =>
    rw [level1GSOp_mat2, level1GSOp_mat2]
    exact duhamelTransportSolve_congr_on M bc .mat2 (fun z hz ↦ by
      simp only [highOrderSource_def, h1 z hz]) hx

lemma continuousOn_level1GSUpdateMat2_x (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    {ψ2Prev : ℝ → ℝ → ℝ} {μ : ℝ}
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψ2 : ContinuousOn (fun x ↦ ψ2Prev x μ) (Icc 0 M.slabWidth)) :
    ContinuousOn (fun x ↦ level1GSUpdateMat2 M q bc φStage ψ2Prev x μ) (Icc 0 M.slabWidth) := by
  have hc1 : ContinuousOn (fun x ↦ level1GSOp M q bc φStage ψ2Prev .mat1 x μ)
      (Icc 0 M.slabWidth) :=
    continuousOn_duhamelTransportSolve_x M bc .mat1
      (continuousOn_highOrderSource_x M (hq .mat1) (hφ .mat1) hψ2)
  exact continuousOn_duhamelTransportSolve_x M bc .mat2
    (continuousOn_highOrderSource_x M (hq .mat2) (hφ .mat2) hc1)

/-- `level1GSOp` satisfies `IsLevel1GSSweepStep` whenever $\sigma_{t,1}, \sigma_{t,2} > 0$ and the
spatial slices of $q$, $\phi^{(s)}$, and $\psi_2^{\mathrm{prev}}$ are continuous on $[0, X]$. -/
theorem level1GSOp_isLevel1GSSweepStep (M : BinaryStochasticMedium) {q : BinaryMaterial → ℝ → ℝ}
    (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ} {ψ2Prev : ℝ → ℝ → ℝ}
    (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψ2 : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψ2Prev x μ) (Icc 0 M.slabWidth)) :
    IsLevel1GSSweepStep M q bc φStage ψ2Prev
      (level1GSOp M q bc φStage ψ2Prev .mat1)
      (level1GSOp M q bc φStage ψ2Prev .mat2) := by
  have hs1 := duhamelTransportSolve_isSingleMaterialHighOrderSubproblem M bc (hσ .mat1)
    (hq .mat1) (hφ .mat1) hψ2
  have hs2 := duhamelTransportSolve_isSingleMaterialHighOrderSubproblem M bc (hσ .mat2)
    (hq .mat2) (hφ .mat2) hs1.continuousOn_x
  exact ⟨hs1, hs2⟩

/-- `level1GSCycles` satisfies `IsLevel1GSCycles` for every `n : ℕ` when $\sigma_{t,\ell} > 0$. -/
theorem level1GSCycles_isLevel1GSCycles (M : BinaryStochasticMedium) {q : BinaryMaterial → ℝ → ℝ}
    (bc : SlabBoundaryCond) (n : ℕ) {φStage : BinaryMaterial → ℝ → ℝ}
    {ψInit : BinaryMaterial → ℝ → ℝ → ℝ}
    (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (hψInit : ∀ μ ∈ Icc (-1 : ℝ) 1,
      ContinuousOn (fun x ↦ ψInit .mat2 x μ) (Icc 0 M.slabWidth)) :
    IsLevel1GSCycles M q bc n φStage ψInit (level1GSCycles M q bc n φStage ψInit) := by
  have hcont_iter : ∀ k : ℕ, ∀ μ ∈ Icc (-1 : ℝ) 1,
      ContinuousOn (fun x ↦ (level1GSUpdateMat2 M q bc φStage)^[k] (ψInit .mat2) x μ)
        (Icc 0 M.slabWidth) := fun k ↦ by
    induction k with
    | zero => exact hψInit
    | succ m ihm =>
      intro μ hμ; rw [Function.iterate_succ_apply']
      exact continuousOn_level1GSUpdateMat2_x M bc hq hφ (ihm μ hμ)
  induction n with
  | zero => exact fun _ _ _ _ _ ↦ rfl
  | succ k ih =>
    refine ⟨level1GSCycles M q bc k φStage ψInit, ih, ?_⟩
    rw [level1GSCycles_mat2_eq_iterate]
    exact level1GSOp_isLevel1GSSweepStep M bc hσ hq hφ (hcont_iter k)

/-- Exact fixed-point invariance of `level1GSCycles` on any classical LP BSM transport solution
when $\sigma_{t,\ell} > 0$. -/
theorem IsBSMTransportSolution.level1GSCycles_eq_self {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (hσ : ∀ ℓ, 0 < M.sigmaT ℓ)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth)) (nCycles : ℕ)
    {ℓ : BinaryMaterial} {x : ℝ} (hx : x ∈ Icc 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    level1GSCycles M q bc nCycles (fun m y ↦ scalarFluxMoment (ψ m y)) ψ ℓ x μ = ψ ℓ x μ := by
  set φ : BinaryMaterial → ℝ → ℝ := fun m y ↦ scalarFluxMoment (ψ m y)
  have hφ : ∀ m, ContinuousOn (φ m) (Icc 0 M.slabWidth) := fun m y hy ↦ by
    have hd := hsol.hasDerivWithinAt_weighted_integral m le_rfl (by norm_num) le_rfl
      (continuousOn_const (c := (1 : ℝ))) hy
    simpa [φ, scalarFluxMoment_def] using hd.continuousWithinAt
  have hψx : ∀ m, ∀ ν ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun y ↦ ψ m y ν) (Icc 0 M.slabWidth) :=
    fun m ν hν ↦ (hsol.isSingleMaterialHighOrderSubproblem m).continuousOn_x ν hν
  have hop_eq : ∀ m, ∀ y ∈ Icc 0 M.slabWidth, ∀ ν ∈ Icc (-1 : ℝ) 1,
      level1GSOp M q bc φ (ψ .mat2) m y ν = ψ m y ν := by
    have heq1 : ∀ y ∈ Icc 0 M.slabWidth, ∀ ν ∈ Icc (-1 : ℝ) 1,
        level1GSOp M q bc φ (ψ .mat2) .mat1 y ν = ψ .mat1 y ν := fun y hy ν hν ↦
      ((hsol.isSingleMaterialHighOrderSubproblem .mat1).eq_duhamelTransportSolve
        (hσ .mat1) (hq .mat1) (hφ .mat1) (hψx .mat2) hy hν).symm
    intro m y hy ν hν
    cases m with
    | mat1 => exact heq1 y hy ν hν
    | mat2 =>
      have hs2 := (level1GSOp_isLevel1GSSweepStep M bc hσ hq hφ (hψx .mat2)).step_mat2
      have hs2' : IsSingleMaterialHighOrderSubproblem M q bc φ (ψ .mat1) .mat2
          (level1GSOp M q bc φ (ψ .mat2) .mat2) :=
        ⟨hs2.continuousOn_x, hs2.differentiableAt_x, fun z hz ω hω ↦ by
          rw [← heq1 z (Ioo_subset_Icc_self hz) ω hω]; exact hs2.highOrder_eq z hz ω hω,
          hs2.bc_left, hs2.bc_right⟩
      exact hs2'.unique (hσ .mat2) (hsol.isSingleMaterialHighOrderSubproblem .mat2) hy hν
  have hiter_eq : ∀ k : ℕ, ∀ y ∈ Icc 0 M.slabWidth, ∀ ν ∈ Icc (-1 : ℝ) 1,
      (level1GSUpdateMat2 M q bc φ)^[k] (ψ .mat2) y ν = ψ .mat2 y ν := fun k ↦ by
    induction k with
    | zero => exact fun _ _ _ _ ↦ rfl
    | succ k ihk =>
      intro y hy ν hν
      rw [Function.iterate_succ_apply', level1GSUpdateMat2_def,
        level1GSOp_congr_on M q bc φ (fun z hz ↦ ihk z hz ν hν) .mat2 hy]
      exact hop_eq .mat2 y hy ν hν
  cases nCycles with
  | zero => rfl
  | succ k =>
    change level1GSOp M q bc φ ((level1GSUpdateMat2 M q bc φ)^[k] (ψ .mat2)) ℓ x μ = ψ ℓ x μ
    rw [level1GSOp_congr_on M q bc φ (fun z hz ↦ hiter_eq k z hz μ hμ) ℓ hx]
    exact hop_eq ℓ x hx μ hμ

end Papers.arxiv_2104_01141
