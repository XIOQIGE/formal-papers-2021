module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_08825.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity

/-!
# Decoupled Fixed-Point Optimization and Locally Adaptive Algorithm (Section V.B, Theorem 4)

Formalizes the optimization, scheduling, and comparative-statics results of Section V.B and
Appendix F of `arXiv:2109.08825v1` (Yang, Arafa, Quek, Poor) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Decoupled fixed-point optimization (repaired Theorem 4, eqs. (38)–(39), Appendix F)**:
   `surrogateEffectiveSuccessProb`, `surrogateAvgAoIObj`, `localOptFixedPointGap`,
   `optimalLocalAccessProb`, unique global minimizer theorem on `(0, 1]`, and counterexamples for
   the dropped `a_j` numerator in (38)–(39) and the non-exact mass-transport equality claim in
   Appendix F (`equ:MasTrn`, `equ:FixPnt_PRF`; eqs. (60)–(62), lines 1002–1012).
2. **Algorithm 1 and Remarks 4–5**: `locallyAdaptiveFrameStep`, `locallyAdaptiveSchedule`,
   feasibility in `[0, 1]`, strict comparative statics (`Remark 4`), peak AoI minimization
   (`Remark 5`), log-throughput maximization (`L693`), and `a_j = 1` specialization (`L694–695`).

See `Papers.arxiv_2109_08825.LocallyAdaptive` for Section V.A local stopping-set access policies
and repaired Lemma 4 (`condExp_condTxSucProb_compact`).

## Source correspondence

* `AoI_RAN_TWC_v3.tex`:
  - Section V.B, Theorem 4 & Appendix F (lines 642–656, eqs. (38)–(39); lines 1002–1012,
    `equ:MasTrn`, `equ:FixPnt_PRF`, eqs. (60)–(62)).
  - Algorithm 1 (`agl:Sptmp_Schdul`, lines 661–676), Remarks 4–5 (lines 686–691), and lines
    693–695.

## Formalization Notes

1. **Theorem 4 (lines 644, 648, 1003, 1007, 1011)**: drops `a_j` from the sum numerators of
   (38)–(39) (`1 / (1 + D - a_j η)` instead of `a_j / (1 + D - a_j η)`), and claims exact
   equality in Appendix F (`equ:MasTrn`, line 1003) via mass transport inside a nonlinear
   reciprocal product despite spatially varying neighbor policies `γ_j`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section V.B (Theorem 4): Decoupled fixed-point optimization -/

/-- Decoupled effective transmission success probability `η * μ_eff(η)` from Appendix F
(`equ:MasTrn`; eq. (60), line 1003), with
`B = outsideWindowInterfConstAt theta r alpha lam aMean W y`. -/
def surrogateEffectiveSuccessProb {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    (a D : ι → ℝ) (eta : ℝ) : ℝ :=
  eta * Real.exp (-(theta * r ^ alpha / rho + B * eta)) * ∏ j ∈ S, (1 - eta * a j / (1 + D j))

/-- Defining equation for `surrogateEffectiveSuccessProb`. -/
theorem surrogateEffectiveSuccessProb_def {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    (a D : ι → ℝ) (eta : ℝ) :
    surrogateEffectiveSuccessProb theta r alpha rho B S a D eta =
      eta * Real.exp (-(theta * r ^ alpha / rho + B * eta)) *
        ∏ j ∈ S, (1 - eta * a j / (1 + D j)) := (rfl)

/-- Decoupled single-parameter average AoI surrogate objective in Appendix F
(`equ:MasTrn`; eq. (60), line 1003). -/
def surrogateAvgAoIObj {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    (a D : ι → ℝ) (eta : ℝ) : ℝ :=
  Real.exp (theta * r ^ alpha / rho + B * eta) / (eta * ∏ j ∈ S, (1 - eta * a j / (1 + D j)))

/-- Defining equation for `surrogateAvgAoIObj`. -/
theorem surrogateAvgAoIObj_def {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    (a D : ι → ℝ) (eta : ℝ) :
    surrogateAvgAoIObj theta r alpha rho B S a D eta =
      Real.exp (theta * r ^ alpha / rho + B * eta) /
        (eta * ∏ j ∈ S, (1 - eta * a j / (1 + D j))) := (rfl)

/-- Repaired Theorem 4 fixed-point residual `h(η)` in eq. (38), restoring `a_j` in the sum
numerator: `1 / η - ∑ j ∈ S, a_j / (1 + D_j - a_j * η) - B`. -/
def localOptFixedPointGap {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) (eta : ℝ) : ℝ :=
  1 / eta - ∑ j ∈ S, a j / (1 + D j - a j * eta) - B

/-- Defining equation for `localOptFixedPointGap`. -/
theorem localOptFixedPointGap_def {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) (eta : ℝ) :
    localOptFixedPointGap B S a D eta = 1 / eta - ∑ j ∈ S, a j / (1 + D j - a j * eta) - B :=
  (rfl)

/-- Unrepaired source eq. (38) fixed-point residual (`AoI_RAN_TWC_v3.tex:644, 1007, 1011`),
dropping `a_j` from the numerator of each neighbor term. -/
def sourceEq38FixedPointGap {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) (eta : ℝ) : ℝ :=
  1 / eta - ∑ j ∈ S, 1 / (1 + D j - a j * eta) - B

/-- Defining equation for `sourceEq38FixedPointGap`. -/
theorem sourceEq38FixedPointGap_def {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) (eta : ℝ) :
    sourceEq38FixedPointGap B S a D eta = 1 / eta - ∑ j ∈ S, 1 / (1 + D j - a j * eta) - B :=
  (rfl)

/-- Optimal locally adaptive channel access probability `η_W^* ∈ [0, 1]` solving Theorem 4. -/
def optimalLocalAccessProb {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) : ℝ :=
  sSup {eta ∈ Set.Ioc (0 : ℝ) 1 | 0 ≤ localOptFixedPointGap B S a D eta}

/-- Defining equation for `optimalLocalAccessProb`. -/
theorem optimalLocalAccessProb_def {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) :
    optimalLocalAccessProb B S a D =
      sSup {eta ∈ Set.Ioc (0 : ℝ) 1 | 0 ≤ localOptFixedPointGap B S a D eta} := (rfl)

private lemma one_add_D_sub_mul_pos {a D eta : ℝ} (ha1 : a ≤ 1) (hD : 0 < D)
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) : 0 < 1 + D - a * eta := by
  nlinarith [mul_le_mul ha1 heta1 heta0 zero_le_one]

/-- `surrogateAvgAoIObj` is the reciprocal of `surrogateEffectiveSuccessProb`. -/
theorem surrogateAvgAoIObj_eq_inv {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    (a D : ι → ℝ) (eta : ℝ) :
    surrogateAvgAoIObj theta r alpha rho B S a D eta =
      (surrogateEffectiveSuccessProb theta r alpha rho B S a D eta)⁻¹ := by
  rw [surrogateAvgAoIObj_def, surrogateEffectiveSuccessProb_def, Real.exp_neg]
  field_simp [Real.exp_ne_zero _]

/-- Strict positivity of `surrogateEffectiveSuccessProb` on `(0, 1]`. -/
theorem surrogateEffectiveSuccessProb_pos {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1) :
    0 < surrogateEffectiveSuccessProb theta r alpha rho B S a D eta := by
  rw [surrogateEffectiveSuccessProb_def]
  refine mul_pos (mul_pos heta.1 (Real.exp_pos _)) (Finset.prod_pos fun j hj ↦ ?_)
  have := one_add_D_sub_mul_pos (ha j hj).2 (hD j hj) heta.1.le heta.2
  rw [sub_pos, div_lt_one (by linarith [hD j hj])]; linarith [mul_comm eta (a j)]

/-- Under nonnegative parameters (`0 ≤ B`, `0 ≤ θ`, `0 < r`, `0 < ρ`),
`surrogateEffectiveSuccessProb` lies in `(0, 1]` for every `eta ∈ (0, 1]`. -/
theorem surrogateEffectiveSuccessProb_mem_Ioc {ι : Type*} {theta r alpha rho B : ℝ}
    (htheta : 0 ≤ theta) (hr : 0 < r) (hrho : 0 < rho) (hB : 0 ≤ B)
    (S : Finset ι) {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ j ∈ S, 0 < D j) {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1) :
    surrogateEffectiveSuccessProb theta r alpha rho B S a D eta ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta, ?_⟩
  rw [surrogateEffectiveSuccessProb_def]
  have hexp : Real.exp (-(theta * r ^ alpha / rho + B * eta)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (add_nonneg (div_nonneg (mul_nonneg htheta
      (Real.rpow_nonneg hr.le alpha)) hrho.le) (mul_nonneg hB heta.1.le)))
  have hfac_nn (j : ι) (hj : j ∈ S) : 0 ≤ 1 - eta * a j / (1 + D j) := sub_nonneg.mpr
    (div_le_one_of_le₀ (by nlinarith [(ha j hj).2, hD j hj, heta.1.le, heta.2])
      (by linarith [hD j hj]))
  exact (mul_le_mul ((mul_le_mul_of_nonneg_left hexp heta.1.le).trans (by linarith [heta.2]))
    (Finset.prod_le_one₀ hfac_nn fun j hj ↦ sub_le_self 1 (div_nonneg
      (mul_nonneg heta.1.le (ha j hj).1) (by linarith [hD j hj])))
    (Finset.prod_nonneg hfac_nn) zero_le_one).trans_eq (mul_one 1)

/-- Strict positivity of `surrogateAvgAoIObj` on `(0, 1]`. -/
theorem surrogateAvgAoIObj_pos {ι : Type*} (theta r alpha rho B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1) :
    0 < surrogateAvgAoIObj theta r alpha rho B S a D eta :=
  surrogateAvgAoIObj_eq_inv theta r alpha rho B S a D eta ▸
    inv_pos.mpr (surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta)

/-- Exact derivative formula for `surrogateEffectiveSuccessProb` on `(0, 1]`:
`d/dη p(η) = p(η) * localOptFixedPointGap B S a D η`. -/
theorem hasDerivAt_surrogateEffectiveSuccessProb {ι : Type*} (theta r alpha rho B : ℝ)
    (S : Finset ι) {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ j ∈ S, 0 < D j) {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (surrogateEffectiveSuccessProb theta r alpha rho B S a D)
      (surrogateEffectiveSuccessProb theta r alpha rho B S a D eta *
        localOptFixedPointGap B S a D eta) eta := by
  classical
  let e : ℝ → ℝ := fun t ↦ Real.exp (-(theta * r ^ alpha / rho + B * t))
  have he : HasDerivAt e (e eta * (-B)) eta := (by convert
    (((hasDerivAt_id' eta).const_mul B).const_add (theta * r ^ alpha / rho)).neg using 1; ring :
    HasDerivAt (fun t ↦ -(theta * r ^ alpha / rho + B * t)) (-B) eta).exp
  have hηe : HasDerivAt (fun t ↦ t * e t) (eta * e eta * (1 / eta - B)) eta := by
    convert (hasDerivAt_id' eta).mul he using 1; field_simp [heta.1.ne']; ring
  let f : ι → ℝ → ℝ := fun j t ↦ 1 - t * a j / (1 + D j)
  have hf (j : ι) (_ : j ∈ S) : HasDerivAt (f j) (-(a j / (1 + D j))) eta := by
    convert ((hasDerivAt_id' eta).mul_const (a j / (1 + D j))).const_sub 1 using 1 <;>
      [ext t; skip] <;> [dsimp only [f]; skip] <;> ring
  have hprod : HasDerivAt (fun t ↦ ∏ j ∈ S, f j t)
      ((∏ j ∈ S, f j eta) * (-∑ j ∈ S, a j / (1 + D j - a j * eta))) eta := by
    convert HasDerivAt.fun_finsetProd hf using 1
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1D : 1 + D j ≠ 0 := (by linarith [hD j hj] : 0 < 1 + D j).ne'
    have hden := (one_add_D_sub_mul_pos (ha j hj).2 (hD j hj) heta.1.le heta.2).ne'
    rw [smul_eq_mul, ← Finset.mul_prod_erase S (fun k ↦ f k eta) hj,
      show f j eta = (1 + D j - a j * eta) / (1 + D j) by dsimp only [f]; field_simp [h1D]]
    field_simp [h1D, hden]
  convert hηe.mul hprod using 1
  · ext t; simp only [Pi.mul_apply, surrogateEffectiveSuccessProb_def, e, f]
  · rw [surrogateEffectiveSuccessProb_def, localOptFixedPointGap_def]; ring

/-- Exact derivative formula for `surrogateAvgAoIObj` on `(0, 1]`:
`d/dη g(η) = - g(η) * localOptFixedPointGap B S a D η`. -/
theorem hasDerivAt_surrogateAvgAoIObj {ι : Type*} (theta r alpha rho B : ℝ)
    (S : Finset ι) {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ j ∈ S, 0 < D j) {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (surrogateAvgAoIObj theta r alpha rho B S a D)
      (-surrogateAvgAoIObj theta r alpha rho B S a D eta *
        localOptFixedPointGap B S a D eta) eta := by
  have hp_pos := surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta
  convert (hasDerivAt_surrogateEffectiveSuccessProb theta r alpha rho B S ha hD heta).inv
    hp_pos.ne' using 1
  · ext t; exact surrogateAvgAoIObj_eq_inv theta r alpha rho B S a D t
  · rw [surrogateAvgAoIObj_eq_inv]; field_simp [hp_pos.ne']

/-- Exact derivative of the log-throughput surrogate (`L693`):
`d/dη log p(η) = localOptFixedPointGap B S a D η`. -/
theorem hasDerivAt_log_surrogateEffectiveSuccessProb {ι : Type*} (theta r alpha rho B : ℝ)
    (S : Finset ι) {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ j ∈ S, 0 < D j) {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Real.log (surrogateEffectiveSuccessProb theta r alpha rho B S a D t))
      (localOptFixedPointGap B S a D eta) eta := by
  have hp_pos := surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta
  convert (hasDerivAt_surrogateEffectiveSuccessProb theta r alpha rho B S ha hD heta).log
    hp_pos.ne' using 1; field_simp [hp_pos.ne']

/-- `localOptFixedPointGap` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_localOptFixedPointGap {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j) :
    StrictAntiOn (localOptFixedPointGap B S a D) (Set.Ioc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
  simp only [localOptFixedPointGap_def]
  have hsum : ∑ j ∈ S, a j / (1 + D j - a j * x) ≤ ∑ j ∈ S, a j / (1 + D j - a j * y) :=
    Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (ha j hj).1
      (one_add_D_sub_mul_pos (ha j hj).2 (hD j hj) hy.1.le hy.2) (by nlinarith [(ha j hj).1])
  linarith [one_div_lt_one_div_of_lt hx.1 hxy]

/-- Continuity of `localOptFixedPointGap` on `(0, 1]`. -/
theorem continuousOn_localOptFixedPointGap {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j) :
    ContinuousOn (localOptFixedPointGap B S a D) (Set.Ioc (0 : ℝ) 1) :=
  (((continuousOn_const (s := Set.Ioc (0 : ℝ) 1)).div continuousOn_id fun _ hx ↦ hx.1.ne').sub
    (continuousOn_finsetSum S fun j hj ↦ (continuousOn_const (s := Set.Ioc (0 : ℝ) 1)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hx ↦ (one_add_D_sub_mul_pos (ha j hj).2 (hD j hj) hx.1.le hx.2).ne')).sub
    continuousOn_const

/-- `localOptFixedPointGap → +∞` as `η → 0⁺`. -/
theorem tendsto_localOptFixedPointGap_nhdsWithin_zero {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j) :
    Tendsto (localOptFixedPointGap B S a D) (𝓝[>] 0) atTop := by
  let M : ℝ := ∑ j ∈ S, a j / (1 + D j - a j) + B
  refine tendsto_atTop_mono' _ (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eta heta
    simp only [localOptFixedPointGap_def, one_div]
    have hsum : ∑ j ∈ S, a j / (1 + D j - a j * eta) ≤ ∑ j ∈ S, a j / (1 + D j - a j) :=
      Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (ha j hj).1
        (by simpa using one_add_D_sub_mul_pos (ha j hj).2 (hD j hj) zero_le_one le_rfl)
        (by have := mul_le_of_le_one_right (ha j hj).1 heta.2.le; linarith)
    dsimp only [M]; linarith)
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_add (tendsto_const_nhds (x := -M)))

private lemma exists_pos_localOptFixedPointGap {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j) :
    ∃ eta₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < localOptFixedPointGap B S a D eta₀ := by
  have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  exact (hmem.and ((tendsto_localOptFixedPointGap_nhdsWithin_zero B S ha hD).eventually
    (eventually_gt_atTop 0))).exists

private lemma exists_root_localOptFixedPointGap {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    (hlt : 1 < ∑ j ∈ S, a j / (1 + D j - a j) + B) :
    ∃ eta_star ∈ Set.Ioo (0 : ℝ) 1, localOptFixedPointGap B S a D eta_star = 0 := by
  obtain ⟨eta₀, heta₀, hpos⟩ := exists_pos_localOptFixedPointGap B S ha hD
  have h1_lt : localOptFixedPointGap B S a D 1 < 0 := by
    simp only [localOptFixedPointGap_def, div_one, mul_one]; linarith
  obtain ⟨eta_star, hs, hzero⟩ := intermediate_value_Icc' heta₀.2.le
    ((continuousOn_localOptFixedPointGap B S ha hD).mono fun _ (hx : _ ∈ Set.Icc eta₀ 1) ↦
      ⟨heta₀.1.trans_le hx.1, hx.2⟩) ⟨h1_lt.le, hpos.le⟩
  exact ⟨eta_star, ⟨heta₀.1.trans_le hs.1,
    lt_of_le_of_ne hs.2 fun h ↦ by rw [h] at hzero; linarith⟩, hzero⟩

/-- `optimalLocalAccessProb` always lies in `[0, 1]`. -/
theorem optimalLocalAccessProb_mem_Icc {ι : Type*} (B : ℝ) (S : Finset ι) (a D : ι → ℝ) :
    optimalLocalAccessProb B S a D ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sSup_nonneg fun _ hx ↦ hx.1.1.le, Real.sSup_le (fun _ hx ↦ hx.1.2) zero_le_one⟩

/-- Under standard positivity assumptions, `optimalLocalAccessProb` lies in `(0, 1]`. -/
theorem optimalLocalAccessProb_mem_Ioc {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j) :
    optimalLocalAccessProb B S a D ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨eta₀, heta₀, hpos⟩ := exists_pos_localOptFixedPointGap B S ha hD
  exact ⟨heta₀.1.trans_le (le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨⟨heta₀.1, heta₀.2.le⟩, hpos.le⟩),
    (optimalLocalAccessProb_mem_Icc B S a D).2⟩

/-- Boundary criterion for `optimalLocalAccessProb = 1` vs interior root in `(0, 1)`
(eq. (39)). -/
theorem optimalLocalAccessProb_eq_one_iff {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j) :
    optimalLocalAccessProb B S a D = 1 ↔ ∑ j ∈ S, a j / (1 + D j - a j) + B ≤ 1 := by
  constructor
  · intro heq; by_contra hlt
    obtain ⟨eta_star, heta_star, hzero⟩ :=
      exists_root_localOptFixedPointGap B S ha hD (lt_of_not_ge hlt)
    have hle : optimalLocalAccessProb B S a D ≤ eta_star :=
      Real.sSup_le (fun x hx ↦ not_lt.mp fun hxgt ↦ by
        linarith [strictAntiOn_localOptFixedPointGap B S ha hD
          ⟨heta_star.1, heta_star.2.le⟩ hx.1 hxgt, hx.2]) heta_star.1.le
    linarith [heta_star.2]
  · refine fun hle ↦ le_antisymm (optimalLocalAccessProb_mem_Ioc B S ha hD).2
      (le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨⟨zero_lt_one, le_rfl⟩, ?_⟩)
    simp only [localOptFixedPointGap_def, div_one, mul_one]; linarith

/-- At an interior optimum `1 < ∑ a_j / (1 + D_j - a_j) + B`, `optimalLocalAccessProb` lies in
`(0, 1)` and uniquely solves `localOptFixedPointGap = 0` on `(0, 1]`. -/
theorem localOptFixedPointGap_optimalLocalAccessProb_eq_zero {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    (hlt : 1 < ∑ j ∈ S, a j / (1 + D j - a j) + B) :
    optimalLocalAccessProb B S a D ∈ Set.Ioo (0 : ℝ) 1 ∧
      localOptFixedPointGap B S a D (optimalLocalAccessProb B S a D) = 0 := by
  obtain ⟨eta_star, heta_star, hzero⟩ := exists_root_localOptFixedPointGap B S ha hD hlt
  have hset_eq : {eta ∈ Set.Ioc (0 : ℝ) 1 | 0 ≤ localOptFixedPointGap B S a D eta} =
      Set.Ioc 0 eta_star := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    refine ⟨fun ⟨⟨hx0, hx1⟩, hgx⟩ ↦ ⟨hx0, not_lt.mp fun hgt ↦ by
      linarith [strictAntiOn_localOptFixedPointGap B S ha hD
        ⟨heta_star.1, heta_star.2.le⟩ ⟨hx0, hx1⟩ hgt]⟩,
      fun ⟨hx0, hx_le⟩ ↦ ⟨⟨hx0, hx_le.trans heta_star.2.le⟩, (eq_or_lt_of_le hx_le).elim
        (fun h ↦ h ▸ hzero.symm.le) fun h ↦ (hzero ▸ strictAntiOn_localOptFixedPointGap B S ha hD
          ⟨hx0, hx_le.trans heta_star.2.le⟩ ⟨heta_star.1, heta_star.2.le⟩ h).le⟩⟩
  suffices h : optimalLocalAccessProb B S a D = eta_star from ⟨h ▸ heta_star, h ▸ hzero⟩
  rw [optimalLocalAccessProb_def, hset_eq, csSup_Ioc heta_star.1]

/-- Any root `eta ∈ (0, 1]` of `localOptFixedPointGap` equals `optimalLocalAccessProb`. -/
theorem optimalLocalAccessProb_eq_of_root {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1)
    (hroot : localOptFixedPointGap B S a D eta = 0) :
    optimalLocalAccessProb B S a D = eta := by
  by_cases h1 : ∑ j ∈ S, a j / (1 + D j - a j) + B ≤ 1
  · have : eta = 1 := by_contra fun hne ↦ by
      have h1g : 0 ≤ localOptFixedPointGap B S a D 1 := by
        simp only [localOptFixedPointGap_def, div_one, mul_one]; linarith
      linarith [strictAntiOn_localOptFixedPointGap B S ha hD heta ⟨zero_lt_one, le_rfl⟩
        (lt_of_le_of_ne heta.2 hne)]
    exact ((optimalLocalAccessProb_eq_one_iff B S ha hD).mpr h1).trans this.symm
  · obtain ⟨hmem, hzero⟩ :=
      localOptFixedPointGap_optimalLocalAccessProb_eq_zero B S ha hD (lt_of_not_ge h1)
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := strictAntiOn_localOptFixedPointGap B S ha hD ⟨hmem.1, hmem.2.le⟩ heta hlt; linarith
    · have := strictAntiOn_localOptFixedPointGap B S ha hD heta ⟨hmem.1, hmem.2.le⟩ hgt; linarith

/-- **Repaired Theorem 4 (Unique Global Minimizer of `surrogateAvgAoIObj` on `(0, 1]`)**:
`eta* = optimalLocalAccessProb B S a D` is the strict unique global minimizer of
`surrogateAvgAoIObj theta r alpha rho B S a D` over `eta ∈ Set.Ioc (0 : ℝ) 1`. -/
theorem surrogateAvgAoIObj_strict_min_on_Ioc {ι : Type*} (theta r alpha rho B : ℝ)
    (S : Finset ι) {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ j ∈ S, 0 < D j) {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1)
    (hne : eta ≠ optimalLocalAccessProb B S a D) :
    surrogateAvgAoIObj theta r alpha rho B S a D (optimalLocalAccessProb B S a D) <
      surrogateAvgAoIObj theta r alpha rho B S a D eta := by
  let g := surrogateAvgAoIObj theta r alpha rho B S a D
  have hg_cont : ContinuousOn g (Set.Ioc (0 : ℝ) 1) := fun x hx ↦
    (hasDerivAt_surrogateAvgAoIObj theta r alpha rho B S ha hD hx).continuousAt.continuousWithinAt
  have hneg {x y : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1)
      (hxy : x < y) (hy0 : 0 ≤ localOptFixedPointGap B S a D y) : deriv g x < 0 := by
    rw [(hasDerivAt_surrogateAvgAoIObj theta r alpha rho B S ha hD hx).deriv]
    nlinarith [strictAntiOn_localOptFixedPointGap B S ha hD hx hy hxy,
      surrogateAvgAoIObj_pos theta r alpha rho B S ha hD hx]
  by_cases h1 : ∑ j ∈ S, a j / (1 + D j - a j) + B ≤ 1
  · have hanti := strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hg_cont fun x hx ↦ by
      rw [interior_Ioc] at hx; exact hneg ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
        (by simp only [localOptFixedPointGap_def, div_one, mul_one]; linarith)
    rw [(optimalLocalAccessProb_eq_one_iff B S ha hD).mpr h1] at hne ⊢
    exact hanti heta ⟨zero_lt_one, le_rfl⟩ (lt_of_le_of_ne heta.2 hne)
  · obtain ⟨hopt_mem, hopt_zero⟩ :=
      localOptFixedPointGap_optimalLocalAccessProb_eq_zero B S ha hD (lt_of_not_ge h1)
    let eta_star := optimalLocalAccessProb B S a D
    have hanti := strictAntiOn_of_deriv_neg (convex_Ioc 0 eta_star)
      (hg_cont.mono (Set.Ioc_subset_Ioc_right hopt_mem.2.le)) fun x hx ↦ by
      rw [interior_Ioc] at hx; exact hneg ⟨hx.1, hx.2.le.trans hopt_mem.2.le⟩
        ⟨hopt_mem.1, hopt_mem.2.le⟩ hx.2 hopt_zero.symm.le
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc eta_star 1)
      (hg_cont.mono fun x hx ↦ ⟨hopt_mem.1.trans_le hx.1, hx.2⟩) fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx1 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hopt_mem.1.trans hx.1, hx.2.le⟩
      rw [(hasDerivAt_surrogateAvgAoIObj theta r alpha rho B S ha hD hx1).deriv]
      nlinarith [surrogateAvgAoIObj_pos theta r alpha rho B S ha hD hx1,
        strictAntiOn_localOptFixedPointGap B S ha hD ⟨hopt_mem.1, hopt_mem.2.le⟩ hx1 hx.1]
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hanti ⟨heta.1, h.le⟩ ⟨hopt_mem.1, le_rfl⟩ h)
      fun h ↦ hmono ⟨le_rfl, hopt_mem.2.le⟩ ⟨h.le, heta.2⟩ h

/-- Equivalent on `condAvgAoIFormula xi 1 (surrogateEffectiveSuccessProb ...)` (eq. (35a)):
`optimalLocalAccessProb` strictly and uniquely minimizes the Geo/Geo/1/2 LCFS-R average AoI
surrogate over `eta ∈ Set.Ioc 0 1`. -/
theorem condAvgAoIFormula_surrogate_strict_min_on_Ioc {ι : Type*}
    (xi theta r alpha rho B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1)
    (hne : eta ≠ optimalLocalAccessProb B S a D) :
    condAvgAoIFormula xi 1 (surrogateEffectiveSuccessProb theta r alpha rho B S a D
      (optimalLocalAccessProb B S a D)) <
      condAvgAoIFormula xi 1 (surrogateEffectiveSuccessProb theta r alpha rho B S a D eta) := by
  simp only [condAvgAoIFormula_def, one_mul, one_div, ← surrogateAvgAoIObj_eq_inv]
  linarith [surrogateAvgAoIObj_strict_min_on_Ioc theta r alpha rho B S ha hD heta hne]

/-- **Theorem 4 Erratum 1 counterexample (dropped `a_j` numerator in (38)–(39))**:
with 3 active neighbors (`a _ = 1 / 2 = bufferActiveProb (1 / 3) (1 / 2) 1`, `D _ = 2`, `B = 0`,
`alpha = 4 > 2`), the true unique optimum is `η* = 1`, whereas source (39) evaluates `6 / 5 > 1`
and source (38) selects `η = 6 / 7`, yielding a strictly larger average AoI objective. -/
theorem theorem4_erratum_dropped_aj_counterexample :
    let S : Finset (Fin 3) := Finset.univ
    let a : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let D : Fin 3 → ℝ := fun _ ↦ 2
    bufferActiveProb (1 / 3) (1 / 2) 1 = 1 / 2 ∧
      optimalLocalAccessProb 0 S a D = 1 ∧
      (1 : ℝ) < (∑ j ∈ S, 1 / (1 + D j - a j) + 0) ∧
      sourceEq38FixedPointGap 0 S a D (6 / 7) = 0 ∧
      surrogateAvgAoIObj 1 1 4 1 0 S a D 1 <
        surrogateAvgAoIObj 1 1 4 1 0 S a D (6 / 7) := by
  intro S a D
  refine ⟨by rw [bufferActiveProb_def]; norm_num,
    (optimalLocalAccessProb_eq_one_iff 0 S (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num)).mpr (by simp [S, a, D]; norm_num),
    by simp [S, a, D]; norm_num, by simp [sourceEq38FixedPointGap, S, a, D]; norm_num, ?_⟩
  simp only [surrogateAvgAoIObj_def, S, a, D, Fin.prod_univ_three]
  have he1 : Real.exp (1 * (1 : ℝ) ^ (4 : ℝ) / 1 + 0 * 1) /
      (1 * ((1 - 1 * (1 / 2) / (1 + 2)) * (1 - 1 * (1 / 2) / (1 + 2)) *
        (1 - 1 * (1 / 2) / (1 + 2)))) = (216 / 125 : ℝ) * Real.exp 1 := by
    rw [Real.one_rpow]; norm_num; ring
  have he2 : Real.exp (1 * (1 : ℝ) ^ (4 : ℝ) / 1 + 0 * (6 / 7)) /
      (6 / 7 * ((1 - 6 / 7 * (1 / 2) / (1 + 2)) * (1 - 6 / 7 * (1 / 2) / (1 + 2)) *
        (1 - 6 / 7 * (1 / 2) / (1 + 2)))) = (2401 / 1296 : ℝ) * Real.exp 1 := by
    rw [Real.one_rpow]; norm_num; ring
  rw [he1, he2]; linarith [Real.exp_pos 1]

/-- **Theorem 4 Erratum 2 counterexample (non-exact mass-transport equality in Appendix F,
`equ:MasTrn`; eq. (60), line 1003)**: on a symmetric 2-point space `P = (1/2) δ_0 + (1/2) δ_1`
with `(γ_0, γ_1)` equal to `(1/4, 3/4)` and `(3/4, 1/4)` (at `α = 4 > 2`),
`E[1 / (γ_0 μ_0)] = (416 / 105) e` differs from both the self-substituted RHS `(352 / 105) e` and
the mean-constant RHS `(8 / 3) e`. -/
theorem theorem4_erratum_nonexact_mass_transport_counterexample :
    let P : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let gam0 : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let gam1 : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let S : Finset (Fin 1) := {0}
    let trueTerm : Fin 2 → ℝ := fun ω ↦
      1 / (gam0 ω * (Real.exp (-1) * (1 - gam1 ω * 1 / (1 + 1))))
    let selfSubstTerm : Fin 2 → ℝ := fun ω ↦
      surrogateAvgAoIObj 1 1 4 1 0 S (fun _ ↦ 1) (fun _ ↦ 1) (gam0 ω)
    ∫ ω, trueTerm ω ∂P ≠ ∫ ω, selfSubstTerm ω ∂P ∧
      ∫ ω, trueTerm ω ∂P ≠
        surrogateAvgAoIObj 1 1 4 1 0 S (fun _ ↦ 1) (fun _ ↦ 1) (∫ ω, gam0 ω ∂P) := by
  intro P gam0 gam1 S trueTerm selfSubstTerm
  have hP_fin : IsFiniteMeasure P := ⟨by simp [P]⟩
  have hint (f : Fin 2 → ℝ) : ∫ ω, f ω ∂P = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul]
    simp [P, Measure.real_def]
  rw [show ∫ ω, trueTerm ω ∂P = (416 / 105 : ℝ) * Real.exp 1 by
      rw [hint]; simp only [trueTerm, gam0, gam1, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.exp_neg]; ring_nf; simp [inv_inv],
    show ∫ ω, selfSubstTerm ω ∂P = (352 / 105 : ℝ) * Real.exp 1 by
      rw [hint]; simp [selfSubstTerm, surrogateAvgAoIObj_def, S, gam0]; ring,
    show surrogateAvgAoIObj 1 1 4 1 0 S (fun _ ↦ 1) (fun _ ↦ 1) (∫ ω, gam0 ω ∂P) =
        (8 / 3 : ℝ) * Real.exp 1 by
      rw [show ∫ ω, gam0 ω ∂P = 1 / 2 by rw [hint]; simp [gam0]; norm_num,
        surrogateAvgAoIObj_def]; simp [S]; ring]
  exact ⟨fun h ↦ by have := mul_right_cancel₀ (Real.exp_ne_zero 1) h; norm_num at this,
    fun h ↦ by have := mul_right_cancel₀ (Real.exp_ne_zero 1) h; norm_num at this⟩

/-! ### Algorithm 1, Remarks 4–5, log-throughput maximization, and `a_j = 1` specialization -/

/-- Synchronous frame-based update step for Algorithm 1 (`agl:Sptmp_Schdul`, lines 661–676):
recalculates `optimalLocalAccessProb` over `j ∈ (S i).erase i` (`j ≠ i`) at frame boundaries
`t % T_m = 0`, keeping `gam` unchanged otherwise. -/
def locallyAdaptiveFrameStep {ι : Type*} [DecidableEq ι] (T_m : ℕ) (B : ι → ℝ)
    (S : ι → Finset ι) (a : ι → ℝ) (D : ι → ι → ℝ) (t : ℕ) (gam : ι → ℝ) : ι → ℝ :=
  if t % T_m = 0 then fun i ↦ optimalLocalAccessProb (B i) ((S i).erase i) a (D i) else gam

/-- Defining equation for `locallyAdaptiveFrameStep`. -/
theorem locallyAdaptiveFrameStep_def {ι : Type*} [DecidableEq ι] (T_m : ℕ) (B : ι → ℝ)
    (S : ι → Finset ι) (a : ι → ℝ) (D : ι → ι → ℝ) (t : ℕ) (gam : ι → ℝ) :
    locallyAdaptiveFrameStep T_m B S a D t gam =
      if t % T_m = 0 then fun i ↦ optimalLocalAccessProb (B i) ((S i).erase i) a (D i)
      else gam := (rfl)

/-- Full discrete-time schedule `(γ_{·, t})_{t ≥ 0}` of Algorithm 1 initialized at `γ_{j, 0} = 1`
given buffer active probabilities `a_of t`. -/
def locallyAdaptiveSchedule {ι : Type*} [DecidableEq ι] (T_m : ℕ) (B : ι → ℝ)
    (S : ι → Finset ι) (a_of : ℕ → ι → ℝ) (D : ι → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ ↦ 1
  | t + 1 => locallyAdaptiveFrameStep T_m B S (a_of t) D (t + 1)
      (locallyAdaptiveSchedule T_m B S a_of D t)

/-- Base case of `locallyAdaptiveSchedule`: `γ_{i, 0} = 1`. -/
@[simp]
theorem locallyAdaptiveSchedule_zero {ι : Type*} [DecidableEq ι] (T_m : ℕ) (B : ι → ℝ)
    (S : ι → Finset ι) (a_of : ℕ → ι → ℝ) (D : ι → ι → ℝ) (i : ι) :
    locallyAdaptiveSchedule T_m B S a_of D 0 i = 1 := (rfl)

/-- Update formula at frame boundaries `(t + 1) % T_m = 0`. -/
theorem locallyAdaptiveSchedule_frame_update {ι : Type*} [DecidableEq ι] {T_m : ℕ}
    (B : ι → ℝ) (S : ι → Finset ι) (a_of : ℕ → ι → ℝ) (D : ι → ι → ℝ) {t : ℕ}
    (ht : (t + 1) % T_m = 0) (i : ι) :
    locallyAdaptiveSchedule T_m B S a_of D (t + 1) i =
      optimalLocalAccessProb (B i) ((S i).erase i) (a_of t) (D i) := by
  rw [locallyAdaptiveSchedule, locallyAdaptiveFrameStep_def]; split_ifs; rfl

/-- Feasibility of Algorithm 1: `locallyAdaptiveSchedule ... t i` always lies in `[0, 1]`. -/
theorem locallyAdaptiveSchedule_mem_Icc {ι : Type*} [DecidableEq ι] (T_m : ℕ) (B : ι → ℝ)
    (S : ι → Finset ι) (a_of : ℕ → ι → ℝ) (D : ι → ι → ℝ) (t : ℕ) (i : ι) :
    locallyAdaptiveSchedule T_m B S a_of D t i ∈ Set.Icc (0 : ℝ) 1 := by
  induction t with | zero => exact ⟨zero_le_one, le_rfl⟩ | succ t ih =>
    rw [locallyAdaptiveSchedule, locallyAdaptiveFrameStep_def]
    split_ifs <;> [exact optimalLocalAccessProb_mem_Icc _ _ _ _; exact ih]

/-- Monotone comparative statics (`Remark 4`): decreasing interference distance ratios `D' ≤ D`
never increases the optimal channel access probability (`η*' ≤ η*`). -/
theorem optimalLocalAccessProb_mono_D {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D D' : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD' : ∀ j ∈ S, 0 < D' j) (hle : ∀ j ∈ S, D' j ≤ D j) :
    optimalLocalAccessProb B S a D' ≤ optimalLocalAccessProb B S a D := by
  obtain ⟨eta₀, heta₀, hpos⟩ := exists_pos_localOptFixedPointGap B S ha hD'
  refine csSup_le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨eta₀, ⟨heta₀.1, heta₀.2.le⟩, hpos.le⟩ ?_
  rintro eta ⟨heta, hgap'⟩; refine ⟨heta, hgap'.trans ?_⟩
  have hsum : ∑ j ∈ S, a j / (1 + D j - a j * eta) ≤ ∑ j ∈ S, a j / (1 + D' j - a j * eta) :=
    Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (ha j hj).1
      (one_add_D_sub_mul_pos (ha j hj).2 (hD' j hj) heta.1.le heta.2) (by linarith [hle j hj])
  simp only [localOptFixedPointGap_def]; linarith

/-- **Remark 4 (`L686–687`)**: at an interior optimum `η* < 1`, strictly decreasing `D_{j₀}` for
any active neighbor `j₀ ∈ S` (`a_{j₀} > 0`) strictly decreases the optimal access probability
(`η*' < η*`). -/
theorem optimalLocalAccessProb_strict_lt_of_D_lt {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D D' : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD' : ∀ j ∈ S, 0 < D' j) (hle : ∀ j ∈ S, D' j ≤ D j)
    {j₀ : ι} (hj₀ : j₀ ∈ S) (ha₀ : 0 < a j₀) (hD_lt : D' j₀ < D j₀)
    (hlt1 : optimalLocalAccessProb B S a D < 1) :
    optimalLocalAccessProb B S a D' < optimalLocalAccessProb B S a D := by
  have hD : ∀ j ∈ S, 0 < D j := fun j hj ↦ (hD' j hj).trans_le (hle j hj)
  have hcond : 1 < ∑ j ∈ S, a j / (1 + D j - a j) + B := by_contra fun hnot ↦ by
    linarith [(optimalLocalAccessProb_eq_one_iff B S ha hD).mpr (le_of_not_gt hnot)]
  obtain ⟨hmem, hzero⟩ := localOptFixedPointGap_optimalLocalAccessProb_eq_zero B S ha hD hcond
  have hgap_lt : localOptFixedPointGap B S a D' (optimalLocalAccessProb B S a D) < 0 := by
    rw [← hzero]; simp only [localOptFixedPointGap_def]
    have hsum_lt : ∑ j ∈ S, a j / (1 + D j - a j * optimalLocalAccessProb B S a D) <
        ∑ j ∈ S, a j / (1 + D' j - a j * optimalLocalAccessProb B S a D) :=
      Finset.sum_lt_sum (fun j hj ↦ div_le_div_of_nonneg_left (ha j hj).1
        (one_add_D_sub_mul_pos (ha j hj).2 (hD' j hj) hmem.1.le hmem.2.le)
        (by linarith [hle j hj])) ⟨j₀, hj₀, div_lt_div_of_pos_left ha₀
          (one_add_D_sub_mul_pos (ha j₀ hj₀).2 (hD' j₀ hj₀) hmem.1.le hmem.2.le) (by linarith)⟩
    linarith
  have hsum' : ∑ j ∈ S, a j / (1 + D j - a j) ≤ ∑ j ∈ S, a j / (1 + D' j - a j) :=
    Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (ha j hj).1
      (by simpa [mul_one] using one_add_D_sub_mul_pos (ha j hj).2 (hD' j hj) zero_le_one le_rfl)
      (by linarith [hle j hj])
  obtain ⟨hmem', hzero'⟩ :=
    localOptFixedPointGap_optimalLocalAccessProb_eq_zero B S ha hD' (by linarith)
  by_contra hnot; rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hgt
  · rw [heq, hzero'] at hgap_lt; exact lt_irrefl 0 hgap_lt
  · have := strictAntiOn_localOptFixedPointGap B S ha hD' ⟨hmem.1, hmem.2.le⟩
      ⟨hmem'.1, hmem'.2.le⟩ hgt; linarith [hzero']

private lemma surrogateEffectiveSuccessProb_lt_opt {ι : Type*} (theta r alpha rho B : ℝ)
    (S : Finset ι) {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1)
    (hD : ∀ j ∈ S, 0 < D j) {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1)
    (hne : eta ≠ optimalLocalAccessProb B S a D) :
    surrogateEffectiveSuccessProb theta r alpha rho B S a D eta <
      surrogateEffectiveSuccessProb theta r alpha rho B S a D
        (optimalLocalAccessProb B S a D) := by
  have hinv := surrogateAvgAoIObj_strict_min_on_Ioc theta r alpha rho B S ha hD heta hne
  rw [surrogateAvgAoIObj_eq_inv, surrogateAvgAoIObj_eq_inv] at hinv
  exact (inv_lt_inv₀ (surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD
    (optimalLocalAccessProb_mem_Ioc B S ha hD))
    (surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta)).mp hinv

/-- **Remark 5 (`L689–691`)**: for `0 < xi ≤ 1`, the Geo/Geo/1/2 LCFS-R peak AoI surrogate
`eta ↦ condPeakAoIFormula xi 1 (surrogateEffectiveSuccessProb theta r alpha rho B S a D eta)` is
strictly and uniquely minimized on `(0, 1]` at the exact same `optimalLocalAccessProb B S a D`. -/
theorem condPeakAoIFormula_surrogate_strict_min_on_Ioc {ι : Type*}
    {xi : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (theta r alpha rho B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1)
    (hne : eta ≠ optimalLocalAccessProb B S a D) :
    condPeakAoIFormula xi 1 (surrogateEffectiveSuccessProb theta r alpha rho B S a D
      (optimalLocalAccessProb B S a D)) <
      condPeakAoIFormula xi 1 (surrogateEffectiveSuccessProb theta r alpha rho B S a D eta) := by
  let p_opt := surrogateEffectiveSuccessProb theta r alpha rho B S a D
    (optimalLocalAccessProb B S a D)
  let p_eta := surrogateEffectiveSuccessProb theta r alpha rho B S a D eta
  have hp_pos := surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta
  have hp_lt := surrogateEffectiveSuccessProb_lt_opt theta r alpha rho B S ha hD heta hne
  have h1 := one_div_lt_one_div_of_lt hp_pos hp_lt
  have hden : 0 < 1 - (1 - xi) * (1 - p_eta) := by
    rw [show 1 - (1 - xi) * (1 - p_eta) = xi + (1 - xi) * p_eta by ring]
    exact add_pos_of_pos_of_nonneg hxi0 (mul_nonneg (sub_nonneg.mpr hxi1) hp_pos.le)
  have h2 := one_div_le_one_div_of_le hden (by nlinarith [sub_nonneg.mpr hxi1, hp_lt] :
    1 - (1 - xi) * (1 - p_eta) ≤ 1 - (1 - xi) * (1 - p_opt))
  simp only [condPeakAoIFormula_def, one_mul]; linarith

/-- Log-throughput maximization (`L693`): `optimalLocalAccessProb B S a D` strictly and uniquely
maximizes `η ↦ Real.log (surrogateEffectiveSuccessProb ... η)` over `η ∈ (0, 1]`. -/
theorem log_surrogateEffectiveSuccessProb_strict_max_on_Ioc {ι : Type*}
    (theta r alpha rho B : ℝ) (S : Finset ι) {a D : ι → ℝ}
    (ha : ∀ j ∈ S, a j ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ j ∈ S, 0 < D j)
    {eta : ℝ} (heta : eta ∈ Set.Ioc (0 : ℝ) 1)
    (hne : eta ≠ optimalLocalAccessProb B S a D) :
    Real.log (surrogateEffectiveSuccessProb theta r alpha rho B S a D eta) <
      Real.log (surrogateEffectiveSuccessProb theta r alpha rho B S a D
        (optimalLocalAccessProb B S a D)) :=
  Real.log_lt_log (surrogateEffectiveSuccessProb_pos theta r alpha rho B S ha hD heta)
    (surrogateEffectiveSuccessProb_lt_opt theta r alpha rho B S ha hD heta hne)

/-- Specialization `a_j = 1` (`L694–695`): when `∀ j ∈ S, a j = 1`, `localOptFixedPointGap`
reduces to the full-queue FCFS fixed-point rule `1 / η - ∑ 1 / (1 + D - η) - B`. -/
theorem localOptFixedPointGap_all_one {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha1 : ∀ j ∈ S, a j = 1) (eta : ℝ) :
    localOptFixedPointGap B S a D eta = 1 / eta - ∑ j ∈ S, 1 / (1 + D j - eta) - B := by
  simp only [localOptFixedPointGap_def]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by rw [ha1 j hj, one_mul]

/-- When `∀ j ∈ S, a j = 1`, `optimalLocalAccessProb B S a D = 1 ↔ ∑ j ∈ S, 1 / D j + B ≤ 1`. -/
theorem optimalLocalAccessProb_eq_one_iff_all_one {ι : Type*} (B : ℝ) (S : Finset ι)
    {a D : ι → ℝ} (ha1 : ∀ j ∈ S, a j = 1) (hD : ∀ j ∈ S, 0 < D j) :
    optimalLocalAccessProb B S a D = 1 ↔ ∑ j ∈ S, 1 / D j + B ≤ 1 := by
  rw [optimalLocalAccessProb_eq_one_iff B S
    (fun j hj ↦ by rw [ha1 j hj]; exact ⟨zero_le_one, le_rfl⟩) hD,
    Finset.sum_congr rfl fun j hj ↦ by rw [ha1 j hj, add_sub_cancel_left]]

end Papers.arxiv_2109_08825
