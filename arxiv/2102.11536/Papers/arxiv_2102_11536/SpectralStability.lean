module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2102_11536.Defs
public import Papers.arxiv_2102_11536.HighOrderAccuracy
public import Papers.arxiv_2102_11536.StabilityCFL

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2102_11536.FourthOrderAccuracy

/-!
# Full Schur / Spectral-Radius CFL Stability for Explicit High-Order Generalized-$\alpha$ Schemes

This module formalizes under standard Lean axioms (`Explicitrev4.tex`, Sections 3.2 and 4.1):
1. Full-$\Theta$ sign-duality (`charPolyBlock1_neg_eq_charPolyBlock2`) and positive Block-1
   degeneration $\Omega_{s1}^{\mathrm{exact}}(\rho, \rho) \to 0$ as $\rho \to 1^-$
   (`tendsto_exactStabilityLimit1_diag_zero`).
2. General Remark 3 inequalities $\Omega_{bi} \le \Omega_{si}^{\mathrm{exact}}$ and positivity
   for all $0 \le \rho_s \le \rho_b < 1$.
3. Sign-dual one-parameter families (`oneParamSignedFourthOrderParams`,
   `oneParamSignedHighOrderParams`) and order-independence (`orderIndependent_signedStageBlocks`).
4. Full Schur / spectral-radius CFL stability ($\|\lambda\| \le 1$ on
   $[0, \Omega_{si}^{\mathrm{exact}}]$) for Block 1, Block 2, and the $3k \times 3k$
   amplification matrix $G_k(\Theta)$, with a $k = 3$ non-vacuity witness
   (`exists_signedHighOrder_cfl_witness`).
-/

public section

namespace Papers.arxiv_2102_11536

open scoped Matrix Topology
open Filter

/-! ### 1. Sign-Duality Across All $\Theta$ and Positive Block-1 Degeneration -/

/-- **Full-$\Theta$ sign-duality between Block 1 and Block 2**: for any $\Theta$ and $\lambda$,
`charPolyBlock1` at $(-\rho_b, -\rho_s)$ with $\gamma_1 = \alpha_1 - 1/2$ coincides identically
with `charPolyBlock2` at $(\rho_b, \rho_s)$ with $\gamma_2 = \alpha_2 + 1/2$. -/
theorem charPolyBlock1_neg_eq_charPolyBlock2 {R : Type*} [Field R] [CharZero R]
    {rhob rhos : R} (hb : 1 + rhob ≠ 0) (hs : 1 + rhos ≠ 0)
    (hnum : 2 + (1 - rhob) * rhos ≠ 0) (theta lam : R) :
    charPolyBlock1 (paramAlpha1 (-rhob) (-rhos)) (paramBeta1 (-rhob) (-rhos))
      (paramAlpha1 (-rhob) (-rhos) - 1 / 2) theta lam =
    charPolyBlock2 (paramAlpha2 rhob rhos) (paramBeta2 rhob rhos)
      (paramAlpha2 rhob rhos + 1 / 2) theta lam := by
  have h1 : (-1 + -rhob) = -(1 + rhob) := by ring
  have h2 : (-1 + -rhos) = -(1 + rhos) := by ring
  have h3 : (-2 + -rhos + -rhob * -rhos) = -(2 + (1 - rhob) * rhos) := by ring
  have h4 : -2 - 3 * rhos + rhob * rhos - rhos ^ 2 + rhob * rhos ^ 2 =
      -((1 + rhos) * (2 + (1 - rhob) * rhos)) := by ring
  have h2eq : 2 + (1 - rhob) * rhos = 2 - rhob * rhos + rhos := by ring
  have _hnum' : 2 - rhob * rhos + rhos ≠ 0 := by convert hnum using 1; ring
  have _hb := hb
  have _hs := hs
  simp only [charPolyBlock1_def, charPolyBlock2_def, paramAlpha1_def, paramBeta1_def,
    paramAlpha2_def, paramBeta2_def]
  rw [h1, h2, h3, h4, h2eq]
  field_simp
  ring

/-- Along the diagonal $\rho_{b1} = \rho_{s1} = \rho$ with $\rho \ne 1$,
`exactStabilityLimit1 rho rho` simplifies to
$\frac{12(1 - \rho)(1 + \rho)(2 + \rho)}{10 + 15\rho + 6\rho^2 + \rho^3}$. -/
private lemma exactStabilityLimit1_diag_eq {R : Type*} [Field R] {rho : R} (hrho : rho ≠ 1) :
    exactStabilityLimit1 rho rho =
      (12 * (1 - rho) * (1 + rho) * (2 + rho)) /
        (10 + 15 * rho + 6 * rho ^ 2 + rho ^ 3) := by
  have h1 : 1 - rho ≠ 0 := sub_ne_zero.mpr hrho.symm
  rw [exactStabilityLimit1_def]
  have hnum : 4 * (1 - rho) * (2 - rho * rho - rho) * (3 + rho - rho - 3 * rho * rho) =
      (1 - rho) ^ 2 * (12 * (1 - rho) * (1 + rho) * (2 + rho)) := by ring
  have hden : 2 * (5 - rho ^ 2) - (5 + 13 * rho - rho ^ 2 - rho ^ 3) * rho +
      (1 + rho) ^ 3 * rho ^ 2 =
      (1 - rho) ^ 2 * (10 + 15 * rho + 6 * rho ^ 2 + rho ^ 3) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 h1)]

/-- **Degeneration of positive Block-1 stability limit ($\rho \to 1^-$)**:
$\Omega_{s1}^{\mathrm{exact}}(\rho, \rho) \to 0$ as $\rho \to 1^-$, whereas the sign-dual limit
$\Omega_{s1}^{\mathrm{exact}}(-\rho, -\rho) = \Omega_{s2}^{\mathrm{exact}}(\rho, \rho) \to 4$. -/
theorem tendsto_exactStabilityLimit1_diag_zero :
    Tendsto (fun rho : ℝ ↦ exactStabilityLimit1 rho rho)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  let g : ℝ → ℝ := fun rho ↦
    (12 * (1 - rho) * (1 + rho) * (2 + rho)) / (10 + 15 * rho + 6 * rho ^ 2 + rho ^ 3)
  have hcongr : ∀ rho ∈ Set.Iio (1 : ℝ), g rho = exactStabilityLimit1 rho rho := fun rho hrho ↦
    (exactStabilityLimit1_diag_eq (ne_of_lt hrho)).symm
  refine tendsto_nhdsWithin_congr hcongr (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have hcont : ContinuousAt g 1 := ContinuousAt.div₀ (by fun_prop) (by fun_prop) (by norm_num)
  simpa [g, show (12 * (1 - (1 : ℝ)) * (1 + 1) * (2 + 1)) /
      (10 + 15 * 1 + 6 * 1 ^ 2 + 1 ^ 3) = 0 by norm_num] using hcont.tendsto

/-! ### 2. General Remark 3 Inequalities ($\Omega_{bi} \le \Omega_{si}^{\mathrm{exact}}$) -/

/-- Positivity of the denominator of `exactStabilityLimit2` for $0 \le \rho_s \le \rho_b < 1$. -/
theorem exactStabilityLimit2_den_pos {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) :
    0 < 2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos +
      (1 - rhob) ^ 3 * rhos ^ 2 := by
  set x : ℝ := 1 - rhob; set y : ℝ := 1 - rhos
  have hx0 : 0 < x := sub_pos.mpr hb1
  have hx1 : x ≤ 1 := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hxy : x * y ≤ 1 := by nlinarith
  have hx2y : x ^ 2 * y ≤ 1 := by nlinarith
  rw [show 2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos +
      (1 - rhob) ^ 3 * rhos ^ 2 = x + 12 * x * (1 - y) + 2 * x * (1 - x * y) +
        x * (1 - x ^ 2 * y) + 8 * y + x ^ 3 * y ^ 2 by dsimp [x, y]; ring]
  linarith [show 0 ≤ 12 * x * (1 - y) by nlinarith, show 0 ≤ 2 * x * (1 - x * y) by nlinarith,
    show 0 ≤ x * (1 - x ^ 2 * y) by nlinarith, show 0 ≤ 8 * y + x ^ 3 * y ^ 2 by positivity]

/-- Positivity of the denominator of `exactStabilityLimit1` for $0 \le \rho_s \le \rho_b < 1$. -/
theorem exactStabilityLimit1_den_pos {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) :
    0 < 2 * (5 - rhob ^ 2) - (5 + 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos +
      (1 + rhob) ^ 3 * rhos ^ 2 := by
  set x : ℝ := 1 - rhob; set y : ℝ := 1 - rhos
  have hx0 : 0 < x := sub_pos.mpr hb1
  have hx1 : 0 ≤ 1 - x := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 ≤ 1 - y := by linarith
  have h3y : 0 ≤ 3 - y := by linarith
  rw [show 2 * (5 - rhob ^ 2) - (5 + 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos +
      (1 + rhob) ^ 3 * rhos ^ 2 = 2 * x ^ 2 * (1 - x) + 6 * x ^ 2 * (1 - y) ^ 2 +
        4 * x * y * (1 - x) + 12 * x * y * (1 - y) + 8 * y ^ 2 + x ^ 3 * y * (3 - y) by
    dsimp [x, y]; ring]
  linarith [show 0 ≤ 2 * x ^ 2 * (1 - x) by positivity,
    show 0 ≤ 6 * x ^ 2 * (1 - y) ^ 2 by positivity, show 0 ≤ 4 * x * y * (1 - x) by positivity,
    show 0 ≤ 12 * x * y * (1 - y) by positivity, show 0 < 8 * y ^ 2 by positivity,
    show 0 ≤ x ^ 3 * y * (3 - y) by positivity]

/-- **Remark 3 for Block 2**: for all $0 \le \rho_s \le \rho_b < 1$,
$\Omega_{b2}(\rho_b, \rho_s) \le \Omega_{s2}^{\mathrm{exact}}(\rho_b, \rho_s)$. -/
theorem bifurcationLimit2_le_exactStabilityLimit2 {rhob rhos : ℝ} (hs0 : 0 ≤ rhos)
    (hsb : rhos ≤ rhob) (hb1 : rhob < 1) :
    bifurcationLimit2 rhob rhos ≤ exactStabilityLimit2 rhob rhos := by
  have hden := exactStabilityLimit2_den_pos hs0 hsb hb1
  rw [exactStabilityLimit2_def, le_div_iff₀ hden]
  have hdiff : 4 * (1 + rhob) * (2 - rhob * rhos + rhos) * (3 - rhob + rhos - 3 * rhob * rhos) -
      bifurcationLimit2 rhob rhos * (2 * (5 - rhob ^ 2) +
        (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos + (1 - rhob) ^ 3 * rhos ^ 2) =
      bifurcationLimit2 rhob rhos * (1 - rhob) ^ 2 * (1 - rhos) * (2 + (1 - rhob) * rhos) := by
    rw [bifurcationLimit2_def]; ring
  have hb2 : 0 ≤ bifurcationLimit2 rhob rhos := by
    linarith [(bifurcationLimit2_bounds hs0 hsb hb1).1]
  have h1 : 0 ≤ 1 - rhos := by linarith
  have h2 : 0 ≤ 2 + (1 - rhob) * rhos := by nlinarith
  linarith [show 0 ≤ bifurcationLimit2 rhob rhos * (1 - rhob) ^ 2 * (1 - rhos) *
    (2 + (1 - rhob) * rhos) by positivity]

/-- **Remark 3 for Block 1**: for all $0 \le \rho_s \le \rho_b < 1$,
$\Omega_{b1}(\rho_b, \rho_s) \le \Omega_{s1}^{\mathrm{exact}}(\rho_b, \rho_s)$. -/
theorem bifurcationLimit1_le_exactStabilityLimit1 {rhob rhos : ℝ} (hs0 : 0 ≤ rhos)
    (hsb : rhos ≤ rhob) (hb1 : rhob < 1) :
    bifurcationLimit1 rhob rhos ≤ exactStabilityLimit1 rhob rhos := by
  have hden := exactStabilityLimit1_den_pos hs0 hsb hb1
  rw [exactStabilityLimit1_def, le_div_iff₀ hden]
  have hdiff : 4 * (1 - rhob) * (2 - rhob * rhos - rhos) * (3 + rhob - rhos - 3 * rhob * rhos) -
      bifurcationLimit1 rhob rhos * (2 * (5 - rhob ^ 2) -
        (5 + 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos + (1 + rhob) ^ 3 * rhos ^ 2) =
      bifurcationLimit1 rhob rhos * (1 + rhob) ^ 2 * (1 + rhos) * (2 - (1 + rhob) * rhos) := by
    rw [bifurcationLimit1_def]; ring
  have hb1_nonneg : 0 ≤ bifurcationLimit1 rhob rhos := (bifurcationLimit1_bounds hs0 hsb hb1).1
  have h1 : 0 ≤ 1 + rhob := by linarith
  have h2 : 0 ≤ 1 + rhos := by linarith
  have h3 : 0 ≤ 2 - (1 + rhob) * rhos := by nlinarith
  linarith [show 0 ≤ bifurcationLimit1 rhob rhos * (1 + rhob) ^ 2 * (1 + rhos) *
    (2 - (1 + rhob) * rhos) by positivity]

/-- Positivity of $\Omega_{s2}^{\mathrm{exact}}(\rho_b, \rho_s)$ for
$0 \le \rho_s \le \rho_b < 1$. -/
theorem exactStabilityLimit2_pos {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) : 0 < exactStabilityLimit2 rhob rhos := by
  have hb2 : 2 ≤ bifurcationLimit2 rhob rhos := (bifurcationLimit2_bounds hs0 hsb hb1).1
  linarith [bifurcationLimit2_le_exactStabilityLimit2 hs0 hsb hb1]

/-- Positivity of $\Omega_{s1}^{\mathrm{exact}}(\rho_b, \rho_s)$ for
$0 \le \rho_s \le \rho_b < 1$. -/
theorem exactStabilityLimit1_pos {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) : 0 < exactStabilityLimit1 rhob rhos := by
  have hb1_fac : bifurcationLimit1 rhob rhos =
      (1 - rhob) * ((1 - rhos) + (1 - rhob * rhos)) := by rw [bifurcationLimit1_def]; ring
  have h1 : 0 < 1 - rhob := sub_pos.mpr hb1
  have h2 : 0 < (1 - rhos) + (1 - rhob * rhos) := by nlinarith
  exact lt_of_lt_of_le (hb1_fac ▸ mul_pos h1 h2)
    (bifurcationLimit1_le_exactStabilityLimit1 hs0 hsb hb1)

/-! ### 3. Sign-Dual One-Parameter Family and Order-Independence ($k \ge 2$) -/

/-- Sign-dual one-parameter fourth-order explicit generalized-$\alpha$ parameters using
$(-\rho, -\rho)$ on Block 1 ($\alpha_{f1} = 1$) and $(+\rho, +\rho)$ on Block 2
($\alpha_{f2} = 0$). -/
@[expose] def oneParamSignedFourthOrderParams {R : Type*} [Field R] (rho tau : R) :
    FourthOrderParams R where
  alpha1 := paramAlpha1 (-rho) (-rho)
  alpha2 := paramAlpha2 rho rho
  alphaF1 := 1
  alphaF2 := 0
  beta1 := paramBeta1 (-rho) (-rho)
  beta2 := paramBeta2 rho rho
  gamma1 := 1 / 2 - 1 + paramAlpha1 (-rho) (-rho)
  gamma2 := 1 / 2 - 0 + paramAlpha2 rho rho
  tau := tau

/-- Definitional unfolding of `oneParamSignedFourthOrderParams`. -/
lemma oneParamSignedFourthOrderParams_def {R : Type*} [Field R] (rho tau : R) :
    oneParamSignedFourthOrderParams rho tau =
      { alpha1 := paramAlpha1 (-rho) (-rho), alpha2 := paramAlpha2 rho rho,
        alphaF1 := 1, alphaF2 := 0, beta1 := paramBeta1 (-rho) (-rho),
        beta2 := paramBeta2 rho rho, gamma1 := 1 / 2 - 1 + paramAlpha1 (-rho) (-rho),
        gamma2 := 1 / 2 - 0 + paramAlpha2 rho rho, tau := tau } :=
  rfl

/-- Sign-dual one-parameter $2k$-th order explicit generalized-$\alpha$ parameters using
$(-\rho, -\rho)$ and $\alpha_{fj} = 1$ on stages $j < k - 1$, and $(+\rho, +\rho)$ and
$\alpha_{f,k-1} = 0$ on stage $k - 1$. -/
@[expose] def oneParamSignedHighOrderParams (k : ℕ) {R : Type*} [Field R] (rho tau : R) :
    HighOrderParams k R where
  alpha := fun j ↦ if j.1 + 1 < k then paramAlpha1 (-rho) (-rho) else paramAlpha2 rho rho
  alphaF := fun j ↦ if j.1 + 1 < k then 1 else 0
  beta := fun j ↦ if j.1 + 1 < k then paramBeta1 (-rho) (-rho) else paramBeta2 rho rho
  gamma := fun j ↦
    1 / 2 - (if j.1 + 1 < k then (1 : R) else 0) +
      (if j.1 + 1 < k then paramAlpha1 (-rho) (-rho) else paramAlpha2 rho rho)
  tau := tau

/-- Definitional unfolding of `oneParamSignedHighOrderParams`. -/
lemma oneParamSignedHighOrderParams_def (k : ℕ) {R : Type*} [Field R] (rho tau : R) :
    oneParamSignedHighOrderParams k rho tau =
      { alpha := fun j ↦ if j.1 + 1 < k then paramAlpha1 (-rho) (-rho) else paramAlpha2 rho rho,
        alphaF := fun j ↦ if j.1 + 1 < k then 1 else 0,
        beta := fun j ↦ if j.1 + 1 < k then paramBeta1 (-rho) (-rho) else paramBeta2 rho rho,
        gamma := fun j ↦ 1 / 2 - (if j.1 + 1 < k then (1 : R) else 0) +
          (if j.1 + 1 < k then paramAlpha1 (-rho) (-rho) else paramAlpha2 rho rho),
        tau := tau } :=
  rfl

/-- Every member of `oneParamSignedFourthOrderParams` satisfies
`FourthOrderParams.IsFourthOrder`. -/
theorem oneParamSignedFourthOrderParams_isFourthOrder {R : Type*} [Field R] (rho tau : R) :
    (oneParamSignedFourthOrderParams rho tau).IsFourthOrder := ⟨rfl, rfl⟩

/-- Every member of `oneParamSignedHighOrderParams` satisfies `HighOrderParams.IsOrder2k`. -/
theorem oneParamSignedHighOrderParams_isOrder2k (k : ℕ) {R : Type*} [Field R] (rho tau : R) :
    (oneParamSignedHighOrderParams k rho tau).IsOrder2k := fun _ ↦ rfl

/-- Specializing `oneParamSignedHighOrderParams` to $k = 2$ agrees with
`(oneParamSignedFourthOrderParams rho tau).toHighOrder`. -/
theorem oneParamSignedFourthOrderParams_toHighOrder {R : Type*} [Field R] (rho tau : R) :
    (oneParamSignedFourthOrderParams rho tau).toHighOrder =
      oneParamSignedHighOrderParams 2 rho tau := by
  ext j <;> (try fin_cases j) <;> rfl

/-- Exact agreement between `highOrderDiagBlock` and `highOrderStageBlock`. -/
theorem highOrderDiagBlock_eq_highOrderStageBlock {k : ℕ} {R : Type*} [Field R]
    (p : HighOrderParams k R) (theta : R) (j : Fin k) :
    highOrderDiagBlock p.alpha p.beta p.gamma theta j = highOrderStageBlock k p theta j := by
  rw [highOrderDiagBlock_def, highOrderStageBlock_def]
  split_ifs
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [fourthOrderBlock1_def, stabilityBlock1_def, div_eq_inv_mul, mul_comm]
  · rw [fourthOrderBlock2_def, stabilityBlock2_def]

/-- **Order-independence of sign-dual amplification blocks**: for every $k \ge 2$, the set of
diagonal amplification blocks of `oneParamSignedHighOrderParams k rho tau` equals that of
$k = 2$. -/
theorem orderIndependent_signedStageBlocks {k : ℕ} (hk : 2 ≤ k) {R : Type*} [Field R]
    (rho tau theta : R) :
    Set.range (highOrderStageBlock k (oneParamSignedHighOrderParams k rho tau) theta) =
      Set.range (highOrderStageBlock 2 (oneParamSignedHighOrderParams 2 rho tau) theta) := by
  have hrange : ∀ m : ℕ, 2 ≤ m →
      Set.range (highOrderStageBlock m (oneParamSignedHighOrderParams m rho tau) theta) =
        {stabilityBlock1 (paramAlpha1 (-rho) (-rho)) (paramBeta1 (-rho) (-rho))
            (1 / 2 - 1 + paramAlpha1 (-rho) (-rho)) theta,
          stabilityBlock2 (paramAlpha2 rho rho) (paramBeta2 rho rho)
            (1 / 2 - 0 + paramAlpha2 rho rho) theta} := by
    intro m hm; ext M
    simp only [Set.mem_range, highOrderStageBlock_def, oneParamSignedHighOrderParams,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; split_ifs <;> simp
    · rintro (rfl | rfl)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have h0 : 0 + 1 < m := by omega
        dsimp only; simp only [h0, ↓reduceIte]
      · refine ⟨⟨m - 1, by omega⟩, ?_⟩
        have hm1 : ¬(m - 1 + 1 < m) := by omega
        dsimp only; simp only [hm1, ↓reduceIte]
  rw [hrange k hk, hrange 2 le_rfl]

/-! ### 4. Full Schur / Spectral-Radius CFL Stability ($\|\lambda\| \le 1$) -/

private lemma paramAlpha1_ofReal (rhob rhos : ℝ) :
    paramAlpha1 (rhob : ℂ) (rhos : ℂ) = ((paramAlpha1 rhob rhos : ℝ) : ℂ) := by
  simp only [paramAlpha1_def]; push_cast; rfl

private lemma paramBeta1_ofReal (rhob rhos : ℝ) :
    paramBeta1 (rhob : ℂ) (rhos : ℂ) = ((paramBeta1 rhob rhos : ℝ) : ℂ) := by
  simp only [paramBeta1_def]; push_cast; rfl

private lemma paramAlpha2_ofReal (rhob rhos : ℝ) :
    paramAlpha2 (rhob : ℂ) (rhos : ℂ) = ((paramAlpha2 rhob rhos : ℝ) : ℂ) := by
  simp only [paramAlpha2_def]; push_cast; rfl

private lemma paramBeta2_ofReal (rhob rhos : ℝ) :
    paramBeta2 (rhob : ℂ) (rhos : ℂ) = ((paramBeta2 rhob rhos : ℝ) : ℂ) := by
  simp only [paramBeta2_def]; push_cast; rfl

/-- Elementary complex degree-3 Routh–Hurwitz to Schur criterion via Möbius transform. -/
private lemma routhHurwitz_cubic_schur {a3 a2 a1 a0 : ℝ}
    (hd3 : 0 < a3 + a2 + a1 + a0)
    (hd2 : 0 < 3 * a3 + a2 - a1 - 3 * a0)
    (hd0 : 0 ≤ a3 - a2 + a1 - a0)
    (hrh : 0 < (3 * a3 + a2 - a1 - 3 * a0) * (3 * a3 - a2 - a1 + 3 * a0) -
      (a3 + a2 + a1 + a0) * (a3 - a2 + a1 - a0))
    {lam : ℂ}
    (hroot : (a3 : ℂ) * lam ^ 3 + (a2 : ℂ) * lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ) = 0) :
    ‖lam‖ ≤ 1 := by
  set d3 : ℝ := a3 + a2 + a1 + a0
  set d2 : ℝ := 3 * a3 + a2 - a1 - 3 * a0
  set d1 : ℝ := 3 * a3 - a2 - a1 + 3 * a0
  set d0 : ℝ := a3 - a2 + a1 - a0
  have hlam1 : lam ≠ 1 := by
    intro h; rw [h] at hroot
    have h0 : ((d3 : ℝ) : ℂ) = 0 := by dsimp [d3]; push_cast; linear_combination hroot
    exact hd3.ne' (Complex.ofReal_eq_zero.mp h0)
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  set z : ℂ := (lam + 1) / (lam - 1)
  have hz_sub : z - 1 ≠ 0 := by
    have hz1 : z - 1 = 2 / (lam - 1) := by dsimp [z]; field_simp; ring
    rw [hz1]; exact div_ne_zero two_ne_zero hlam_sub
  have hlam_eq : lam = (z + 1) / (z - 1) := by dsimp [z]; field_simp; ring
  have hQ : (d3 : ℂ) * z ^ 3 + (d2 : ℂ) * z ^ 2 + (d1 : ℂ) * z + (d0 : ℂ) = 0 := by
    have hmul : (lam - 1) ^ 3 *
        ((d3 : ℂ) * z ^ 3 + (d2 : ℂ) * z ^ 2 + (d1 : ℂ) * z + (d0 : ℂ)) = 0 := by
      have hpoly : (lam - 1) ^ 3 *
          ((d3 : ℂ) * z ^ 3 + (d2 : ℂ) * z ^ 2 + (d1 : ℂ) * z + (d0 : ℂ)) =
          8 * ((a3 : ℂ) * lam ^ 3 + (a2 : ℂ) * lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ)) := by
        dsimp [z, d3, d2, d1, d0]; push_cast; field_simp; ring
      rw [hpoly, hroot, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hlam_sub)
  have hz_re : z.re ≤ 0 := by
    by_contra! hx
    set x : ℝ := z.re
    set y : ℝ := z.im
    have hd1 : 0 < d1 := by
      have h30 : 0 ≤ d3 * d0 := mul_nonneg hd3.le hd0
      exact pos_of_mul_pos_right (by linarith) hd2.le
    by_cases hy : y = 0
    · have hz_real : z = (x : ℂ) := Complex.ext rfl (by simp [y, hy])
      rw [hz_real] at hQ
      have hQ_real : d3 * x ^ 3 + d2 * x ^ 2 + d1 * x + d0 = 0 := by
        rw [← Complex.ofReal_eq_zero]; push_cast; exact hQ
      have hpos : 0 < d3 * x ^ 3 + d2 * x ^ 2 + d1 * x + d0 := by positivity
      linarith
    · have hz_eq : z = (x : ℂ) + (y : ℂ) * Complex.I := Complex.ext (by simp [x]) (by simp [y])
      have hquad : z ^ 2 - 2 * (x : ℂ) * z + ((x ^ 2 + y ^ 2 : ℝ) : ℂ) = 0 := by
        rw [hz_eq]; push_cast; linear_combination (y : ℂ) ^ 2 * Complex.I_sq
      set c1 : ℝ := d1 - d3 * (x ^ 2 + y ^ 2) + 2 * x * (d2 + 2 * d3 * x)
      set c0 : ℝ := d0 - (d2 + 2 * d3 * x) * (x ^ 2 + y ^ 2)
      have hrem : (c1 : ℂ) * z + (c0 : ℂ) = 0 := by
        have hdiv : (d3 : ℂ) * z ^ 3 + (d2 : ℂ) * z ^ 2 + (d1 : ℂ) * z + (d0 : ℂ) =
            (z ^ 2 - 2 * (x : ℂ) * z + ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) *
              ((d3 : ℂ) * z + ((d2 + 2 * d3 * x : ℝ) : ℂ)) +
            ((c1 : ℂ) * z + (c0 : ℂ)) := by dsimp [c1, c0]; push_cast; ring
        rw [hquad, zero_mul, zero_add] at hdiv
        exact hdiv.symm.trans hQ
      have him : c1 * y = 0 := by
        have h0 := congrArg Complex.im hrem
        rw [hz_eq] at h0
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add] at h0
        exact h0
      have hc1 : c1 = 0 := (mul_eq_zero.mp him).resolve_right hy
      have hc0 : c0 = 0 := by
        rw [hc1] at hrem
        simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at hrem
        exact hrem
      have hrh_eq : d2 * d1 - d3 * d0 =
          d2 * c1 - d3 * c0 - 2 * x * ((d2 + d3 * x) ^ 2 + d3 ^ 2 * y ^ 2) := by
        dsimp [c1, c0]; ring
      rw [hc1, hc0, mul_zero, mul_zero, sub_zero, zero_sub] at hrh_eq
      have hnonneg : 0 ≤ 2 * x * ((d2 + d3 * x) ^ 2 + d3 ^ 2 * y ^ 2) := by positivity
      linarith
  rw [hlam_eq, norm_div]
  have hnsq : Complex.normSq (z + 1) ≤ Complex.normSq (z - 1) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, Complex.sub_re, Complex.sub_im]
    linarith
  exact div_le_one_of_le₀
    (by simpa only [Complex.norm_def] using Real.sqrt_le_sqrt hnsq) (norm_nonneg _)

/-- General real-parameter Schur stability for `charPolyBlock2` when $1/2 < a < b$,
$0 \le \Theta$, and $\Theta(8b - 4a - 2) \le 16a - 8$. -/
private lemma charPolyBlock2_real_params_root_norm_le_one {a b theta : ℝ}
    (ha : 1 / 2 < a) (hab : a < b) (htheta0 : 0 ≤ theta)
    (hd0 : theta * (8 * b - 4 * a - 2) ≤ 16 * a - 8) (lam : ℂ)
    (hroot : charPolyBlock2 (a : ℂ) (b : ℂ) ((a + 1 / 2 : ℝ) : ℂ) (theta : ℂ) lam = 0) :
    ‖lam‖ ≤ 1 := by
  by_cases htheta_eq : theta = 0
  · have ha_pos : 0 < a := by linarith
    have _ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hfac : charPolyBlock2 (a : ℂ) (b : ℂ) ((a + 1 / 2 : ℝ) : ℂ) (theta : ℂ) lam =
        2 * (a : ℂ) * (lam - 1) ^ 2 * (lam - ((1 - 1 / a : ℝ) : ℂ)) := by
      rw [htheta_eq]; simp only [charPolyBlock2_def]; push_cast; field_simp; ring
    rw [hfac, mul_eq_zero, mul_eq_zero] at hroot
    rcases hroot with (h0 | h1) | h2
    · exact absurd h0 (mul_ne_zero two_ne_zero _ha_ne)
    · have hlam1 : lam = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      simp [hlam1]
    · have hlam2 : lam = ((1 - 1 / a : ℝ) : ℂ) := sub_eq_zero.mp h2
      rw [hlam2, Complex.norm_real, Real.norm_eq_abs]
      exact (lowFreqSpectralBound_iff ha_pos).mpr ha.le
  · have htheta_pos : 0 < theta := lt_of_le_of_ne htheta0 (Ne.symm htheta_eq)
    have ha_pos : 0 < a := by linarith
    have hba : 0 < b - a := sub_pos.mpr hab
    set a3 : ℝ := 2 * a
    set a2 : ℝ := 2 * theta * b - 6 * a + 2
    set a1 : ℝ := theta * (-4 * b + 2 * a + 2) + 6 * a - 4
    set a0 : ℝ := theta * (2 * b - 2 * a) - 2 * a + 2
    have hcubic : (a3 : ℂ) * lam ^ 3 + (a2 : ℂ) * lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ) = 0 := by
      rw [← hroot]; dsimp [a3, a2, a1, a0]; simp only [charPolyBlock2_def]; push_cast; ring
    refine routhHurwitz_cubic_schur ?_ ?_ ?_ ?_ hcubic
    · rw [show a3 + a2 + a1 + a0 = 2 * theta by dsimp [a3, a2, a1, a0]; ring]; positivity
    · rw [show 3 * a3 + a2 - a1 - 3 * a0 = theta * (4 * a - 2) by dsimp [a3, a2, a1, a0]; ring]
      exact mul_pos htheta_pos (by linarith)
    · rw [show a3 - a2 + a1 - a0 = (16 * a - 8) - theta * (8 * b - 4 * a - 2) by
        dsimp [a3, a2, a1, a0]; ring]
      linarith
    · rw [show (3 * a3 + a2 - a1 - 3 * a0) * (3 * a3 - a2 - a1 + 3 * a0) -
          (a3 + a2 + a1 + a0) * (a3 - a2 + a1 - a0) = 32 * theta ^ 2 * a * (b - a) by
        dsimp [a3, a2, a1, a0]; ring]
      positivity

/-- **Block-2 complex Schur stability across $[0, \Omega_{s2}^{\mathrm{exact}}]$**:
for all $0 \le \rho_s \le \rho_b < 1$ and $0 \le \Theta \le \Omega_{s2}^{\mathrm{exact}}(\rho_b,
\rho_s)$, every complex root $\lambda \in \mathbb{C}$ of `charPolyBlock2` satisfies
$\|\lambda\| \le 1$. -/
theorem charPolyBlock2_complex_root_norm_le_one {rhob rhos theta : ℝ}
    (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob) (hb1 : rhob < 1)
    (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ exactStabilityLimit2 rhob rhos) (lam : ℂ)
    (hroot : charPolyBlock2 (paramAlpha2 rhob rhos : ℂ) (paramBeta2 rhob rhos : ℂ)
      ((paramAlpha2 rhob rhos + 1 / 2 : ℝ) : ℂ) (theta : ℂ) lam = 0) :
    ‖lam‖ ≤ 1 := by
  have hb_pos : 0 < 1 + rhob := by linarith
  have hs_pos : 0 < 1 + rhos := by linarith
  have h2_pos : 0 < 2 + (1 - rhob) * rhos := by nlinarith
  have _h2_ne : 2 - rhob * rhos + rhos ≠ 0 := by linarith
  have hden_pos : 0 < (1 + rhob) ^ 2 * (1 + rhos) * (2 + (1 - rhob) * rhos) := by positivity
  have hfac_den : -2 - 3 * rhos + rhob * rhos - rhos ^ 2 + rhob * rhos ^ 2 =
      -((1 + rhos) * (2 + (1 - rhob) * rhos)) := by ring
  have ha : 1 / 2 < paramAlpha2 rhob rhos := by
    have hsub : paramAlpha2 rhob rhos - 1 / 2 =
        ((1 - rhob) * (3 + rhos) + 2 * rhob * (1 - rhos)) / (2 * (1 + rhob) * (1 + rhos)) := by
      rw [paramAlpha2_def]; field_simp; ring
    have hnum_pos : 0 < (1 - rhob) * (3 + rhos) + 2 * rhob * (1 - rhos) := by nlinarith
    linarith [hsub ▸ div_pos hnum_pos (by positivity)]
  have hab : paramAlpha2 rhob rhos < paramBeta2 rhob rhos := by
    have hsub : paramBeta2 rhob rhos - paramAlpha2 rhob rhos =
        ((1 - rhob) * (1 - rhob * rhos) ^ 2) /
          ((1 + rhob) ^ 2 * (1 + rhos) * (2 + (1 - rhob) * rhos)) := by
      rw [paramBeta2_def, paramAlpha2_def, hfac_den]; field_simp; ring
    have h1mb : 0 < 1 - rhob := sub_pos.mpr hb1
    have h1mbs : 0 < 1 - rhob * rhos := by nlinarith
    linarith [hsub ▸ div_pos (by positivity) hden_pos]
  have hd0 : theta * (8 * paramBeta2 rhob rhos - 4 * paramAlpha2 rhob rhos - 2) ≤
      16 * paramAlpha2 rhob rhos - 8 := by
    set D2 : ℝ := 2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos +
      (1 - rhob) ^ 3 * rhos ^ 2
    set N2 : ℝ := 4 * (1 + rhob) * (2 - rhob * rhos + rhos) *
      (3 - rhob + rhos - 3 * rhob * rhos)
    have hD2_pos : 0 < D2 := exactStabilityLimit2_den_pos hs0 hsb hb1
    have htheta_mul : theta * D2 ≤ N2 := by
      rw [exactStabilityLimit2_def] at htheta1; exact (le_div_iff₀ hD2_pos).mp htheta1
    have hlhs : 8 * paramBeta2 rhob rhos - 4 * paramAlpha2 rhob rhos - 2 =
        (2 * D2) / ((1 + rhob) ^ 2 * (1 + rhos) * (2 + (1 - rhob) * rhos)) := by
      dsimp [D2]; rw [paramBeta2_def, paramAlpha2_def, hfac_den]; field_simp; ring
    have hrhs : 16 * paramAlpha2 rhob rhos - 8 =
        (2 * N2) / ((1 + rhob) ^ 2 * (1 + rhos) * (2 + (1 - rhob) * rhos)) := by
      dsimp [N2]; rw [paramAlpha2_def]; field_simp; ring
    rw [hlhs, hrhs, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  rw [paramAlpha2_ofReal, paramBeta2_ofReal] at hroot
  exact charPolyBlock2_real_params_root_norm_le_one ha hab htheta0 hd0 lam hroot

/-- **Block-1 complex Schur stability across $[0, \Omega_{s1}^{\mathrm{exact}}]$**:
for all $0 \le \rho_s \le \rho_b < 1$ and $0 \le \Theta \le \Omega_{s1}^{\mathrm{exact}}(\rho_b,
\rho_s)$, every complex root $\lambda \in \mathbb{C}$ of `charPolyBlock1` satisfies
$\|\lambda\| \le 1$. -/
theorem charPolyBlock1_complex_root_norm_le_one {rhob rhos theta : ℝ}
    (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob) (hb1 : rhob < 1)
    (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ exactStabilityLimit1 rhob rhos) (lam : ℂ)
    (hroot : charPolyBlock1 (paramAlpha1 rhob rhos : ℂ) (paramBeta1 rhob rhos : ℂ)
      ((paramAlpha1 rhob rhos - 1 / 2 : ℝ) : ℂ) (theta : ℂ) lam = 0) :
    ‖lam‖ ≤ 1 := by
  have h1mb_pos : 0 < 1 - rhob := sub_pos.mpr hb1
  have h1ms_pos : 0 < 1 - rhos := by linarith
  have _hb_neg : -1 + rhob ≠ 0 := by linarith
  have _hs_neg : -1 + rhos ≠ 0 := by linarith
  have h2_pos : 0 < 2 - (1 + rhob) * rhos := by nlinarith
  have _h2_neg : -2 + rhos + rhob * rhos ≠ 0 := by linarith
  have _h2_ne : 2 - rhob * rhos - rhos ≠ 0 := by linarith
  have hden_pos : 0 < (1 - rhob) ^ 2 * (1 - rhos) * (2 - (1 + rhob) * rhos) := by positivity
  rw [paramAlpha1_ofReal, paramBeta1_ofReal] at hroot
  set a : ℝ := paramAlpha1 rhob rhos
  set b : ℝ := paramBeta1 rhob rhos + paramAlpha1 rhob rhos
  have hroot2 : charPolyBlock2 (a : ℂ) (b : ℂ) ((a + 1 / 2 : ℝ) : ℂ) (theta : ℂ) lam = 0 := by
    rw [← hroot]; dsimp [a, b]; simp only [charPolyBlock1_def, charPolyBlock2_def]; push_cast; ring
  have ha : 1 / 2 < a := by
    have hsub : a - 1 / 2 =
        (3 * (1 - rhob * rhos) + (rhob - rhos)) / (2 * (1 - rhob) * (1 - rhos)) := by
      dsimp [a]; rw [paramAlpha1_def]; field_simp; ring
    have hnum_pos : 0 < 3 * (1 - rhob * rhos) + (rhob - rhos) := by nlinarith
    linarith [hsub ▸ div_pos hnum_pos (by nlinarith)]
  have hab : a < b := by
    have hsub : b - a = ((1 + rhob) * (1 - rhob * rhos) ^ 2) /
        ((1 - rhob) ^ 2 * (1 - rhos) * (2 - (1 + rhob) * rhos)) := by
      dsimp [a, b]; rw [paramBeta1_def]; field_simp; ring
    have h1pb : 0 < 1 + rhob := by linarith
    have h1mbs : 0 < 1 - rhob * rhos := by nlinarith
    linarith [hsub ▸ div_pos (by positivity) hden_pos]
  have hd0 : theta * (8 * b - 4 * a - 2) ≤ 16 * a - 8 := by
    set D1 : ℝ := 2 * (5 - rhob ^ 2) - (5 + 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos +
      (1 + rhob) ^ 3 * rhos ^ 2
    set N1 : ℝ := 4 * (1 - rhob) * (2 - rhob * rhos - rhos) *
      (3 + rhob - rhos - 3 * rhob * rhos)
    have hD1_pos : 0 < D1 := exactStabilityLimit1_den_pos hs0 hsb hb1
    have htheta_mul : theta * D1 ≤ N1 := by
      rw [exactStabilityLimit1_def] at htheta1; exact (le_div_iff₀ hD1_pos).mp htheta1
    have hlhs : 8 * b - 4 * a - 2 =
        (2 * D1) / ((1 - rhob) ^ 2 * (1 - rhos) * (2 - (1 + rhob) * rhos)) := by
      dsimp [D1, a, b]; rw [paramBeta1_def, paramAlpha1_def]; field_simp; ring
    have hrhs : 16 * a - 8 =
        (2 * N1) / ((1 - rhob) ^ 2 * (1 - rhos) * (2 - (1 + rhob) * rhos)) := by
      dsimp [N1, a]; rw [paramAlpha1_def]; field_simp; ring
    rw [hlhs, hrhs, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact charPolyBlock2_real_params_root_norm_le_one ha hab htheta0 hd0 lam hroot2

/-- **Full $3k \times 3k$ spectral-radius CFL stability theorem ($k \ge 2$)**: for any
$0 \le \rho < 1$ and $0 \le \Theta \le \Omega_{s2}^{\mathrm{exact}}(\rho, \rho)$, every complex
eigenvalue $\lambda \in \mathbb{C}$ of `highOrderAmpMatrix` for `oneParamSignedHighOrderParams`
satisfies $\|\lambda\| \le 1$. -/
theorem oneParamSignedHighOrder_eigenvalue_norm_le_one {k : ℕ} (hk : 2 ≤ k)
    {rho theta : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ exactStabilityLimit2 rho rho) (tau lam : ℂ)
    (heig : Matrix.det (lam • 1 -
      highOrderAmpMatrix k
        (oneParamSignedHighOrderParams k (rho : ℂ) tau).alpha
        (oneParamSignedHighOrderParams k (rho : ℂ) tau).beta
        (oneParamSignedHighOrderParams k (rho : ℂ) tau).gamma
        (theta : ℂ)) = 0) :
    ‖lam‖ ≤ 1 := by
  let p := oneParamSignedHighOrderParams k (rho : ℂ) tau
  obtain ⟨j, hj⟩ :=
    (highOrderAmpMatrix_eigenvalue_mem k p.alpha p.beta p.gamma (theta : ℂ) lam).mp heig
  rw [highOrderDiagBlock_eq_highOrderStageBlock p (theta : ℂ) j] at hj
  have hmem : highOrderStageBlock k p (theta : ℂ) j ∈
      Set.range (highOrderStageBlock 2
        (oneParamSignedHighOrderParams 2 (rho : ℂ) tau) (theta : ℂ)) := by
    rw [← orderIndependent_signedStageBlocks hk (rho : ℂ) tau (theta : ℂ)]
    exact ⟨j, rfl⟩
  obtain ⟨j2, hj2⟩ := hmem
  rw [← hj2] at hj
  have ha2_ge : 1 / 2 ≤ paramAlpha2 rho rho := paramAlpha2_ge_half hrho0 le_rfl hrho1
  have ha2_ne : ((paramAlpha2 rho rho : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hneg : -(rho : ℂ) = ((-rho : ℝ) : ℂ) := by push_cast; rfl
  have ha1_eq : paramAlpha1 (-(rho : ℂ)) (-(rho : ℂ)) = ((paramAlpha2 rho rho : ℝ) : ℂ) := by
    rw [hneg, paramAlpha1_ofReal, paramAlpha1_neg_eq_paramAlpha2]
  have ha2_eq : paramAlpha2 (rho : ℂ) (rho : ℂ) = ((paramAlpha2 rho rho : ℝ) : ℂ) :=
    paramAlpha2_ofReal rho rho
  have h3 : paramAlpha2 (rho : ℂ) (rho : ℂ) + 1 / 2 =
      ((paramAlpha2 rho rho + 1 / 2 : ℝ) : ℂ) := by rw [ha2_eq]; push_cast; ring
  have hroot2 : charPolyBlock2 (paramAlpha2 rho rho : ℂ) (paramBeta2 rho rho : ℂ)
      ((paramAlpha2 rho rho + 1 / 2 : ℝ) : ℂ) (theta : ℂ) lam = 0 := by
    obtain rfl | rfl : j2 = 0 ∨ j2 = 1 := by fin_cases j2 <;> simp
    · have hblock : highOrderStageBlock 2 (oneParamSignedHighOrderParams 2 (rho : ℂ) tau)
          (theta : ℂ) 0 = stabilityBlock1 (paramAlpha1 (-(rho : ℂ)) (-(rho : ℂ)))
            (paramBeta1 (-(rho : ℂ)) (-(rho : ℂ)))
            (paramAlpha1 (-(rho : ℂ)) (-(rho : ℂ)) - 1 / 2) (theta : ℂ) := by
        simp [highOrderStageBlock_def, oneParamSignedHighOrderParams]; ring_nf
      rw [hblock] at hj
      have ha1_ne : paramAlpha1 (-(rho : ℂ)) (-(rho : ℂ)) ≠ 0 := ha1_eq.symm ▸ ha2_ne
      have hcp1 : charPolyBlock1 (paramAlpha1 (-(rho : ℂ)) (-(rho : ℂ)))
          (paramBeta1 (-(rho : ℂ)) (-(rho : ℂ)))
          (paramAlpha1 (-(rho : ℂ)) (-(rho : ℂ)) - 1 / 2) (theta : ℂ) lam = 0 := by
        rw [← two_mul_alpha_mul_det_stabilityBlock1 ha1_ne, Matrix.scalar_apply,
          ← Matrix.smul_one_eq_diagonal, hj, mul_zero]
      have hb_ne : (1 : ℂ) + (rho : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + rho ≠ 0)
      have hnum_ne : (2 : ℂ) + (1 - (rho : ℂ)) * (rho : ℂ) ≠ 0 := by
        exact_mod_cast (by nlinarith : (2 : ℝ) + (1 - rho) * rho ≠ 0)
      have hdual := charPolyBlock1_neg_eq_charPolyBlock2 hb_ne hb_ne hnum_ne (theta : ℂ) lam
      rw [hcp1, h3] at hdual; exact hdual.symm
    · have hblock : highOrderStageBlock 2 (oneParamSignedHighOrderParams 2 (rho : ℂ) tau)
          (theta : ℂ) 1 = stabilityBlock2 (paramAlpha2 (rho : ℂ) (rho : ℂ))
            (paramBeta2 (rho : ℂ) (rho : ℂ))
            (paramAlpha2 (rho : ℂ) (rho : ℂ) + 1 / 2) (theta : ℂ) := by
        simp [highOrderStageBlock_def, oneParamSignedHighOrderParams]; ring_nf
      rw [hblock] at hj
      have ha2_ne' : paramAlpha2 (rho : ℂ) (rho : ℂ) ≠ 0 := ha2_eq.symm ▸ ha2_ne
      have hcp2 : charPolyBlock2 (paramAlpha2 (rho : ℂ) (rho : ℂ))
          (paramBeta2 (rho : ℂ) (rho : ℂ))
          (paramAlpha2 (rho : ℂ) (rho : ℂ) + 1 / 2) (theta : ℂ) lam = 0 := by
        rw [← two_mul_alpha_mul_det_stabilityBlock2 ha2_ne', Matrix.scalar_apply,
          ← Matrix.smul_one_eq_diagonal, hj, mul_zero]
      rw [h3] at hcp2; exact hcp2
  exact charPolyBlock2_complex_root_norm_le_one hrho0 le_rfl hrho1 htheta0 htheta1 lam hroot2

/-- Non-vacuity witness at $k = 3$, $\rho = 1/2$, and $\Theta = 3$, verifying
$0 < \Omega_{s2}^{\mathrm{exact}}(1/2, 1/2) = 108/31$,
$3 \le \Omega_{s2}^{\mathrm{exact}}(1/2, 1/2)$, and $\|\lambda\| \le 1$ for all eigenvalues. -/
theorem exists_signedHighOrder_cfl_witness :
    ∃ (k : ℕ) (rho theta : ℝ),
      2 ≤ k ∧ 0 ≤ rho ∧ rho < 1 ∧ 0 < exactStabilityLimit2 rho rho ∧
      0 ≤ theta ∧ theta ≤ exactStabilityLimit2 rho rho ∧
      ∀ (tau lam : ℂ),
        Matrix.det (lam • 1 -
          highOrderAmpMatrix k
            (oneParamSignedHighOrderParams k (rho : ℂ) tau).alpha
            (oneParamSignedHighOrderParams k (rho : ℂ) tau).beta
            (oneParamSignedHighOrderParams k (rho : ℂ) tau).gamma
            (theta : ℂ)) = 0 →
        ‖lam‖ ≤ 1 := by
  have hlim : exactStabilityLimit2 (1 / 2 : ℝ) (1 / 2) = 108 / 31 := by
    rw [exactStabilityLimit2_def]; norm_num
  have hpos : (0 : ℝ) < exactStabilityLimit2 (1 / 2) (1 / 2) := by linarith
  have hle : (3 : ℝ) ≤ exactStabilityLimit2 (1 / 2) (1 / 2) := by linarith
  refine ⟨3, 1 / 2, 3, by norm_num, by norm_num, by norm_num, hpos, by norm_num, hle,
    fun tau lam heig ↦ oneParamSignedHighOrder_eigenvalue_norm_le_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hle tau lam heig⟩

end Papers.arxiv_2102_11536
