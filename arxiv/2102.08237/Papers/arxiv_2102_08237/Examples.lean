module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.TumorMax
public import Papers.arxiv_2102_08237.OARMin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Concrete Radiotherapy Benchmarks, Sharpness Witnesses, and Counterexamples

This module formalizes concrete analytical examples, clinical parameter benchmarks across
hyperfractionated and hypofractionated regimes, zero-lower-bound non-existence witnesses, and
counterexamples documenting boundary conditions and tie-breaking phenomena in the linear-quadratic
radiotherapy fractionation problems `(P_1)`, `(P_1^{N,\pm})`, `(P_2)`, and `(P_3)`.

## Main declarations

- `Papers.«arxiv-2102.08237».exampleP10Params`, `Papers.«arxiv-2102.08237».exampleP10Dose`,
  `Papers.«arxiv-2102.08237».effectT_lt_ten_of_isFeasibleP1_exampleP10`,
  `Papers.«arxiv-2102.08237».not_exists_isSolP1_exampleP10`,
  `Papers.«arxiv-2102.08237».exampleP20Params`, `Papers.«arxiv-2102.08237».exampleP20Dose`,
  `Papers.«arxiv-2102.08237».five_lt_effectOAR_of_isFeasibleP2_exampleP20`,
  `Papers.«arxiv-2102.08237».not_exists_isSolP2_exampleP20`:
  sharpness of `d_{\min} > 0` for `(P_1)` and `(P_2)` when `d_{\min} = 0` (`(P_{10})`, `(P_{20})`).
- `Papers.«arxiv-2102.08237».example2DParams`,
  `Papers.«arxiv-2102.08237».isSolP1NPlus_example2D_iff`,
  `Papers.«arxiv-2102.08237».isSolP1NMinus_example2D_first`,
  `Papers.«arxiv-2102.08237».isSolP1NMinus_example2D_second`,
  `Papers.«arxiv-2102.08237».isSolP1NMinus_example2D_iff`:
  two-fraction geometric solutions for `(P_1^{2,+})` and `(P_1^{2,-})`.
- `Papers.«arxiv-2102.08237».clinical_hyper_P1_unique`,
  `Papers.«arxiv-2102.08237».clinicalHypoParams`, `Papers.«arxiv-2102.08237».clinical_hypo_P1_sol`,
  `Papers.«arxiv-2102.08237».clinical_hypo_P2_threeLevel`,
  `Papers.«arxiv-2102.08237».clinical_hypo_P3_threeLevel`,
  `Papers.«arxiv-2102.08237».clinical_hypo_P2_twoLevel`,
  `Papers.«arxiv-2102.08237».clinicalHyperP2Params`,
  `Papers.«arxiv-2102.08237».clinical_hyper_P2_nat`,
  `Papers.«arxiv-2102.08237».clinical_hyper_P2_floor`,
  `Papers.«arxiv-2102.08237».clinical_hyper_P2_ceil`,
  `Papers.«arxiv-2102.08237».exampleP12Params`, `Papers.«arxiv-2102.08237».exampleP12_floor_sol`,
  `Papers.«arxiv-2102.08237».exampleP12_twoLevel_sol`:
  clinical and analytical benchmarks instantiating every branch of `(P_1)`, `(P_2)`, and `(P_3)`.
- `Papers.«arxiv-2102.08237».erratum_prop1_iii_counterexample`,
  `Papers.«arxiv-2102.08237».erratum_prop2_iii_counterexample`,
  `Papers.«arxiv-2102.08237».erratum_table1_candidate2_infeasible`,
  `Papers.«arxiv-2102.08237».erratum_remark5d_table2_counterexample`,
  `Papers.«arxiv-2102.08237».erratum_thm12b_nonunique_counterexample`,
  `Papers.«arxiv-2102.08237».erratum_cor1_αT_dependence`,
  `Papers.«arxiv-2102.08237».erratum_cor1_dMin_dependence`,
  `Papers.«arxiv-2102.08237».erratum_cor2_α0_dependence`:
  explicit rational counterexamples under well-posedness and `d_{\min} > 0`.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  Remark `R-1`(d) (`(P_{10})`), Section `SP1N` (`(P_1^{2,+})` and `(P_1^{2,-})`), Example
  `ejemplo1` (`(P_{11})`), problem `(P_{12})`, Remark `R100`(b) (`(P_{20})`), and Example `EX6`
  (`(P_{21})` and `(P_{22})`).

## Formalization notes

- Proposition `PROP1`(iii) and Proposition `PROP2`(iii) (`\omega_\delta = 0`): feasible vectors
  with strictly inactive cumulative-effect constraints are strictly suboptimal
  (`erratum_prop1_iii_counterexample`, `erratum_prop2_iii_counterexample`).
- Table `solP1` (`\omega_\delta < 0`): when `\gamma_{\mathrm{OAR}} < \varphi_0(d_{\max})`,
  `\lambda_0 = 1` and the unguarded candidate `(1, (d_{\max}))` violates the OAR constraint while
  exceeding the feasible optimal tumor effect (`erratum_table1_candidate2_infeasible`).
- Remark `R100`(d) and Table `solP2`: when `\rho_T > 1`, `\rho_T \notin \mathbb{N}`, and
  `\lceil \lambda_T \rceil = \lfloor \rho_T \rfloor`, `N = \lfloor \rho_T \rfloor` is feasible and
  can strictly beat `(\lceil \rho_T \rceil, (d_{\min}, \dots, d_{\min}))`
  (`erratum_remark5d_table2_counterexample`).
- Theorem `TPROP21a`(b): when `\rho_T \notin \mathbb{N}` and `\omega_\delta > 0`, the two
  candidates at `\lceil \rho_T \rceil` and `\lfloor \rho_T \rfloor` can tie in OAR effect, so
  uniqueness fails (`erratum_thm12b_nonunique_counterexample`).
- Corollaries `CO16` and `CO18`: within a fixed sign of `\omega_\delta`, tie-breaking in `(P_1)`
  depends on `\alpha_T` and `d_{\min}`, and tie-breaking in `(P_2)` depends on `\alpha_0`
  (`erratum_cor1_αT_dependence`, `erratum_cor1_dMin_dependence`, `erratum_cor2_α0_dependence`).
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators

/-! ### Private arithmetic and regime-specialization helpers -/

section PrivateHelpers

private lemma floor_eq_of_bounds {x : ℝ} {n : ℕ} (hlo : (n : ℝ) ≤ x) (hhi : x < (n : ℝ) + 1) :
    ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hlo)).mpr ⟨hlo, hhi⟩

private lemma ceil_eq_of_bounds {x : ℝ} {n m : ℕ} (hm : m = n + 1) (hlo : (n : ℝ) < x)
    (hhi : x ≤ (n : ℝ) + 1) : ⌈x⌉₊ = m := by
  have hle : ⌈x⌉₊ ≤ n + 1 := Nat.ceil_le.mpr (by push_cast; exact hhi)
  have hgt : n < ⌈x⌉₊ := Nat.lt_ceil.mpr hlo
  omega

private lemma not_exists_nat_eq_of_Ioo {x : ℝ} {n : ℕ} (hlo : (n : ℝ) < x)
    (hhi : x < (n : ℝ) + 1) : ¬ ∃ k : ℕ, (k : ℝ) = x := by
  rintro ⟨k, hk⟩
  have h1 : n < k := by exact_mod_cast hk.symm ▸ hlo
  have h2 : k < n + 1 := by exact_mod_cast hk ▸ hhi
  omega

private lemma floor_ceil_not_nat_of_Ioo {x : ℝ} {n m : ℕ} (hm : m = n + 1) (hlo : (n : ℝ) < x)
    (hhi : x < (n : ℝ) + 1) :
    ⌊x⌋₊ = n ∧ ⌈x⌉₊ = m ∧ (¬ ∃ k : ℕ, (k : ℝ) = x) ∧ ¬ ∃ k : ℕ, x = (k : ℝ) :=
  ⟨floor_eq_of_bounds hlo.le hhi, ceil_eq_of_bounds hm hlo hhi.le,
    not_exists_nat_eq_of_Ioo hlo hhi, fun ⟨k, hk⟩ ↦ not_exists_nat_eq_of_Ioo hlo hhi ⟨k, hk.symm⟩⟩

private lemma hypoDoseOAR_threeLevel_of_ratio_Ioo (p : LQParams) (γOAR : ℝ) (N K : ℕ)
    (hlo : (K : ℝ) < p.ratioK0 γOAR N) (hhi : p.ratioK0 γOAR N < (K : ℝ) + 1) :
    (¬ ∃ k : ℕ, (k : ℝ) = p.ratioK0 γOAR N) ∧ ⌊p.ratioK0 γOAR N⌋₊ = K ∧
      p.hypoDoseOAR γOAR N = threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax N K := by
  rcases floor_ceil_not_nat_of_Ioo rfl hlo hhi with ⟨hfl, _, hnot, _⟩
  refine ⟨hnot, hfl, ?_⟩
  rw [p.hypoDoseOAR_eq_threeLevelDose γOAR N hnot, hfl]

private lemma clinicalParams_fields :
    clinicalParams.αT = 0.05 ∧ clinicalParams.βT = 0.005 ∧ clinicalParams.α0 = 0.04 ∧
      clinicalParams.β0 = 0.02 ∧ clinicalParams.δ = 0.3 ∧ clinicalParams.dMin = 1 ∧
      clinicalParams.dMax = 6 := by
  rw [clinicalParams_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma effectT_threeLevel_ge_of_φ0_le {p : LQParams} (hp : p.WellPosed) {γOAR q : ℝ}
    {N K : ℕ} (hKN : K < N) (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR)
    (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) (hnot : ¬ ∃ k : ℕ, (k : ℝ) = p.ratioK0 γOAR N)
    (hfl_K : ⌊p.ratioK0 γOAR N⌋₊ = K) (hq0 : 0 ≤ q)
    (hq : p.φ0 q ≤ γOAR - K * p.φ0 p.dMin - (N - K - 1 : ℕ) * p.φ0 p.dMax) :
    K * p.φT p.dMin + p.φT q + (N - K - 1 : ℕ) * p.φT p.dMax ≤
      p.effectT (threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax N K) := by
  have hd_nn : 0 ≤ p.dStarOAR γOAR N :=
    le_trans hp.dMin_nonneg (p.dStarOAR_mem_Ioo hp hmin hmax hnot).1.le
  have hφ0_eq := p.φ0_dStarOAR hp hmin hmax hnot
  rw [hfl_K] at hφ0_eq
  rw [p.effectT_threeLevelDose _ hKN]
  linarith [(p.φT_le_φT hp hq0 hd_nn).mpr ((p.φ0_le_φ0 hp hq0 hd_nn).mp (hφ0_eq ▸ hq))]

private lemma effectT_threeLevel_lt_of_lt_φ0 {p : LQParams} (hp : p.WellPosed) {γOAR q : ℝ}
    {N K : ℕ} (hKN : K < N) (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR)
    (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) (hnot : ¬ ∃ k : ℕ, (k : ℝ) = p.ratioK0 γOAR N)
    (hfl_K : ⌊p.ratioK0 γOAR N⌋₊ = K) (hq0 : 0 ≤ q)
    (hq : γOAR - K * p.φ0 p.dMin - (N - K - 1 : ℕ) * p.φ0 p.dMax < p.φ0 q) :
    p.effectT (threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax N K) <
      K * p.φT p.dMin + p.φT q + (N - K - 1 : ℕ) * p.φT p.dMax := by
  have hd_nn : 0 ≤ p.dStarOAR γOAR N :=
    le_trans hp.dMin_nonneg (p.dStarOAR_mem_Ioo hp hmin hmax hnot).1.le
  have hφ0_eq := p.φ0_dStarOAR hp hmin hmax hnot
  rw [hfl_K] at hφ0_eq
  rw [p.effectT_threeLevelDose _ hKN]
  linarith [(p.φT_lt_φT hp hd_nn hq0).mpr ((p.φ0_lt_φ0 hp hd_nn hq0).mp (hφ0_eq ▸ hq))]

private lemma φ0_equalDoseT_lt_of_lt_φT {p : LQParams} (hp : p.WellPosed) {γT q : ℝ} {N : ℕ}
    (hγ : 0 ≤ γT) (hN : 0 < N) (hq0 : 0 ≤ q) (hq : γT < (N : ℝ) * p.φT q) :
    p.φ0 (p.equalDoseT γT N) < p.φ0 q := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd_nn : 0 ≤ p.equalDoseT γT N := by
    rw [p.equalDoseT_eq_quadRootT γT hN.ne']
    exact p.quadRootT_nonneg hp (div_nonneg hγ hNpos.le)
  have hd_lt : p.equalDoseT γT N < q := by
    rw [p.equalDoseT_eq_quadRootT γT hN.ne',
      p.quadRootT_lt_iff hp hq0 (div_nonneg hγ hNpos.le), div_lt_iff₀ hNpos]
    linarith
  exact (p.φ0_lt_φ0 hp hd_nn hq0).mpr hd_lt

private lemma lt_φ0_equalDoseT_of_φT_lt {p : LQParams} (hp : p.WellPosed) {γT q : ℝ} {N : ℕ}
    (hγ : 0 ≤ γT) (hN : 0 < N) (hq0 : 0 ≤ q) (hq : (N : ℝ) * p.φT q < γT) :
    p.φ0 q < p.φ0 (p.equalDoseT γT N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd_gt : q < p.equalDoseT γT N := by
    rw [p.equalDoseT_eq_quadRootT γT hN.ne',
      p.lt_quadRootT_iff hp hq0 (div_nonneg hγ hNpos.le), lt_div_iff₀ hNpos]
    linarith
  exact (p.φ0_lt_φ0 hp hq0 (le_trans hq0 hd_gt.le)).mpr hd_gt

private lemma «eq_floor_λ0_of_isSolP1_of_lt» {p : LQParams} (hp : p.WellPosed)
    (hdMin : 0 < p.dMin) {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR)
    (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0) (hγ : p.φ0 p.dMax ≤ γOAR)
    (hlt : p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) <
      (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax)
    {N : ℕ} {d : Fin N → ℝ} (hsol : p.IsSolP1 γOAR N d) : N = ⌊p.«λ0» γOAR⌋₊ := by
  rcases p.«mem_floor_or_ceil_λ0_of_isSolP1_of_ωδ_neg» hp hdMin hρ hω hsol with hN | hN
  · exact hN
  · exfalso; subst hN
    linarith [(p.«isSolP1_iff_ceil_λ0_of_ωδ_neg» hp hdMin hρ hfl hω hγ).mp ⟨d, hsol⟩]

private lemma «eq_ceil_λ0_of_isSolP1_of_gt» {p : LQParams} (hp : p.WellPosed)
    (hdMin : 0 < p.dMin) {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR)
    (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0) (hγ : p.φ0 p.dMax ≤ γOAR)
    (hgt : (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax <
      p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊))
    {N : ℕ} {d : Fin N → ℝ} (hsol : p.IsSolP1 γOAR N d) : N = ⌈p.«λ0» γOAR⌉₊ := by
  rcases p.«mem_floor_or_ceil_λ0_of_isSolP1_of_ωδ_neg» hp hdMin hρ hω hsol with hN | hN
  · exfalso; subst hN
    linarith [(p.«isSolP1_iff_floor_λ0_of_ωδ_neg» hp hdMin hρ hfl hω hγ).mp ⟨d, hsol⟩]
  · exact hN

private lemma «isUniqueSolP1_floor_λ0_of_lt» {p : LQParams} (hp : p.WellPosed)
    (hdMin : 0 < p.dMin) {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR)
    (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0) (hγ : p.φ0 p.dMax ≤ γOAR)
    (hmax_fl : (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φ0 p.dMax ≤ γOAR)
    (hlt : p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) <
      (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax) :
    p.IsUniqueSolP1 γOAR ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) := by
  rw [p.isUniqueSolP1_iff]
  refine ⟨p.isSolP1_const_dMax_of_ωδ_neg hp hdMin hω hγ hlt.le, fun N' d' hsol' ↦ ?_⟩
  have hEqN := «eq_floor_λ0_of_isSolP1_of_lt» hp hdMin hρ hfl hω hγ hlt hsol'
  subst hEqN
  exact congrArg (Sigma.mk _) (((p.isUniqueSolP1N_iff γOAR _).mp
    (p.isUniqueSolP1N_const_dMax hp hmax_fl)).2 d' (p.isSolP1N_of_isSolP1 hsol'))

private lemma isUniqueSolP2_floor_of_lt {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : 0 < p.ωδ)
    (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m)
    (hlt : (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊) <
      (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin) :
    p.IsUniqueSolP2 γT ⌊p.ρT γT⌋₊ (fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊) := by
  have hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ :=
    lt_of_lt_of_le hfl (Nat.cast_le.mp ((Nat.floor_le
      (le_trans zero_le_one (p.one_le_ρT γT))).trans (Nat.le_ceil _)))
  rcases p.isUniqueSolP2_candidates_of_ωδ_pos hp hdMin hfl hω hnotNat hlt.ne' with huniq | huniq
  · exfalso
    linarith [(p.isSolP2_ceil_ρT_iff_of_ωδ_pos hp hdMin hceil hω hnotNat).mp
      (((p.isUniqueSolP2_iff γT _ _).mp huniq).1)]
  · exact huniq

private lemma isUniqueSolP2_ceil_of_lt {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : 0 < p.ωδ)
    (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m)
    (hlt : (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin <
      (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊)) :
    p.IsUniqueSolP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) := by
  have hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ :=
    lt_of_lt_of_le hfl (Nat.cast_le.mp ((Nat.floor_le
      (le_trans zero_le_one (p.one_le_ρT γT))).trans (Nat.le_ceil _)))
  rcases p.isUniqueSolP2_candidates_of_ωδ_pos hp hdMin hfl hω hnotNat hlt.ne with huniq | huniq
  · exact huniq
  · exfalso
    linarith [(p.isSolP2_floor_ρT_iff_of_ωδ_pos hp hdMin hceil hω hnotNat).mp
      (((p.isUniqueSolP2_iff γT _ _).mp huniq).1)]

end PrivateHelpers

/-! ### Section 1: Zero-lower-bound sharpness counterexamples -/

section ZeroLowerBoundCounterexamples

/-- Parameter set with zero minimum dose `d_{\min} = 0` illustrating non-existence of an optimal
schedule for `(P_1)`. -/
def exampleP10Params : LQParams := ⟨1, 1, 1, 2, 1, 0, 1⟩

theorem exampleP10Params_def : exampleP10Params = ⟨1, 1, 1, 2, 1, 0, 1⟩ := rfl

/-- The parameter set `exampleP10Params` satisfies `LQParams.WellPosed`. -/
theorem exampleP10Params_wellPosed : exampleP10Params.WellPosed := by
  rw [LQParams.wellPosed_iff, exampleP10Params_def]; norm_num

/-- Every feasible schedule `(N, d)` for `exampleP10Params` with OAR bound `10` has cumulative
tumor effect strictly less than `10`. -/
theorem effectT_lt_ten_of_isFeasibleP1_exampleP10 {N : ℕ} {d : Fin N → ℝ}
    (hfeas : exampleP10Params.IsFeasibleP1 10 N d) : exampleP10Params.effectT d < 10 := by
  rcases (exampleP10Params.isFeasibleP1_iff 10 N d).mp hfeas with ⟨_, hfeasN⟩
  rcases (exampleP10Params.isFeasibleP1N_iff 10 d).mp hfeasN with ⟨hOAR, _⟩
  rw [LQParams.effectT_def, exampleP10Params_def]
  rw [LQParams.effectOAR_def, exampleP10Params_def] at hOAR
  dsimp only at hOAR ⊢
  by_cases hsq : ∑ i, (d i) ^ 2 = 0
  · have hzero : ∀ i, d i = 0 := fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (d j)).mp hsq i (Finset.mem_univ i))
    simp [hzero]
  · linarith [lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (d i)) (Ne.symm hsq)]

/-- Uniform `N`-fraction dose schedule `-1 / 4 + \sqrt{1 / 16 + 5 / N}` saturating the OAR budget
`10` for `exampleP10Params`. -/
noncomputable def exampleP10Dose (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ -1 / 4 + Real.sqrt (1 / 16 + 5 / N)

theorem exampleP10Dose_apply (N : ℕ) (i : Fin N) :
    exampleP10Dose N i = -1 / 4 + Real.sqrt (1 / 16 + 5 / N) := rfl

private lemma exampleP10Dose_eq_const (N : ℕ) :
    exampleP10Dose N = fun _ : Fin N ↦ -1 / 4 + Real.sqrt (1 / 16 + 5 / N) :=
  funext (exampleP10Dose_apply N)

private lemma exampleP10Dose_quad {N : ℕ} (hN : 1 ≤ N) :
    let r := -1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))
    0 ≤ r ∧ r ≤ 10 / (N : ℝ) ∧ r + 2 * r ^ 2 = 10 / (N : ℝ) := by
  intro r
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h5_nn : (0 : ℝ) ≤ 5 / (N : ℝ) := div_nonneg (by norm_num) hNpos.le
  have hsqrt_ge : (1 : ℝ) / 4 ≤ Real.sqrt (1 / 16 + 5 / (N : ℝ)) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  have hsq : (r + 1 / 4) ^ 2 = 1 / 16 + 5 / (N : ℝ) := by
    have h1 : r + 1 / 4 = Real.sqrt (1 / 16 + 5 / (N : ℝ)) := by dsimp [r]; ring
    rw [h1]; exact Real.sq_sqrt (by linarith)
  have hquad : r + 2 * r ^ 2 = 10 / (N : ℝ) := by linear_combination 2 * hsq
  exact ⟨hr_nn, by linarith [sq_nonneg r], hquad⟩

private lemma effectT_exampleP10Dose_eq {N : ℕ} (hN : 1 ≤ N) :
    exampleP10Params.effectT (exampleP10Dose N) =
      10 - (N : ℝ) * (-1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases exampleP10Dose_quad hN with ⟨_, _, hquad⟩
  rw [exampleP10Dose_eq_const, LQParams.effectT_const, LQParams.φT_def, exampleP10Params_def]
  dsimp only
  set r := -1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))
  have hmul : (N : ℝ) * (r + 2 * r ^ 2) = 10 := by rw [hquad, mul_div_cancel₀ _ hNpos.ne']
  linear_combination hmul

/-- For `N \ge 4`, `exampleP10Dose N` achieves exact OAR effect `10` for `exampleP10Params`. -/
theorem effectOAR_exampleP10Dose {N : ℕ} (hN : 4 ≤ N) :
    exampleP10Params.effectOAR (exampleP10Dose N) = 10 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rcases exampleP10Dose_quad hN1 with ⟨_, _, hquad⟩
  rw [exampleP10Dose_eq_const, LQParams.effectOAR_const, LQParams.φ0_def, exampleP10Params_def]
  dsimp only
  have h1 : 1 * 1 * (-1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))) +
      2 * 1 ^ 2 * (-1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))) ^ 2 = 10 / (N : ℝ) := by linarith
  rw [h1, mul_div_cancel₀ _ hNpos.ne']

/-- For `N \ge 4`, `(N, exampleP10Dose N)` is feasible for `(P_1)` under `exampleP10Params` with
OAR bound `10`. -/
theorem isFeasibleP1_exampleP10Dose {N : ℕ} (hN : 4 ≤ N) :
    exampleP10Params.IsFeasibleP1 10 N (exampleP10Dose N) := by
  rcases exampleP10Dose_quad (by omega : 1 ≤ N) with ⟨hr_nn, _, _⟩
  have h5N : 5 / (N : ℝ) ≤ 5 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hN)
  have hsqrt_le : Real.sqrt (1 / 16 + 5 / (N : ℝ)) ≤ 5 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [LQParams.isFeasibleP1_iff, LQParams.isFeasibleP1N_iff, effectOAR_exampleP10Dose hN,
    LQParams.isBoxFeasible_iff]
  refine ⟨by omega, le_rfl, fun i ↦ ?_⟩
  rw [exampleP10Dose_apply, exampleP10Params_def]; exact ⟨hr_nn, by linarith⟩

/-- As `N \to \infty`, the cumulative tumor effect of `exampleP10Dose N` under `exampleP10Params`
converges to `10`. -/
theorem tendsto_effectT_exampleP10Dose :
    Filter.Tendsto (fun N : ℕ ↦ exampleP10Params.effectT (exampleP10Dose N))
      Filter.atTop (nhds 10) := by
  have hlow_lim : Filter.Tendsto (fun N : ℕ ↦ (10 : ℝ) - 100 / (N : ℝ)) Filter.atTop (nhds 10) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rcases exampleP10Dose_quad hN with ⟨hr_nn, hr_le, _⟩
    rw [effectT_exampleP10Dose_eq hN]
    set r := -1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))
    have hNr_le : (N : ℝ) * r ^ 2 ≤ 100 / (N : ℝ) := by
      calc (N : ℝ) * r ^ 2 ≤ (N : ℝ) * (10 / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hr_le) hNpos.le
        _ = 100 / (N : ℝ) := by field_simp; ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [effectT_exampleP10Dose_eq hN]
    linarith [mul_nonneg hNpos.le (sq_nonneg (-1 / 4 + Real.sqrt (1 / 16 + 5 / (N : ℝ))))]

/-- Problem `(P_1)` for `exampleP10Params` with OAR bound `10` admits no optimal solution because
the supremum `10` is approached as `N \to \infty` without being attained. -/
theorem not_exists_isSolP1_exampleP10 :
    ¬ ∃ (N : ℕ) (d : Fin N → ℝ), exampleP10Params.IsSolP1 10 N d := by
  rintro ⟨N, d, hsol⟩
  rcases (exampleP10Params.isSolP1_iff 10 N d).mp hsol with ⟨hfeas, hmax⟩
  have hev := tendsto_effectT_exampleP10Dose.eventually
    (Ioi_mem_nhds (effectT_lt_ten_of_isFeasibleP1_exampleP10 hfeas))
  rcases (hev.and (Filter.eventually_ge_atTop 4)).exists with ⟨M, hM_gt, hM4⟩
  linarith [hmax M (exampleP10Dose M) (isFeasibleP1_exampleP10Dose hM4)]

/-- Parameter set with zero minimum dose `d_{\min} = 0` and `\omega_\delta = 1 > 0` illustrating
non-existence of an optimal schedule for `(P_2)`. -/
def exampleP20Params : LQParams := ⟨2, 1, 1, 1, 1, 0, 1⟩

theorem exampleP20Params_def : exampleP20Params = ⟨2, 1, 1, 1, 1, 0, 1⟩ := rfl

/-- The parameter set `exampleP20Params` satisfies `LQParams.WellPosed`. -/
theorem exampleP20Params_wellPosed : exampleP20Params.WellPosed := by
  rw [LQParams.wellPosed_iff, exampleP20Params_def]; norm_num

/-- The fractionation regime parameter of `exampleP20Params` equals `1`. -/
theorem ωδ_exampleP20Params : exampleP20Params.ωδ = 1 := by
  rw [LQParams.ωδ_def, exampleP20Params_def]; norm_num

/-- Every feasible schedule `(N, d)` for `exampleP20Params` with tumor target `10` has cumulative
OAR effect strictly greater than `5`. -/
theorem five_lt_effectOAR_of_isFeasibleP2_exampleP20 {N : ℕ} {d : Fin N → ℝ}
    (hfeas : exampleP20Params.IsFeasibleP2 10 N d) : 5 < exampleP20Params.effectOAR d := by
  rcases (exampleP20Params.isFeasibleP2_iff 10 N d).mp hfeas with ⟨_, hfeasN⟩
  rcases (exampleP20Params.isFeasibleP2N_iff 10 d).mp hfeasN with ⟨hT, _⟩
  rw [LQParams.effectOAR_def, exampleP20Params_def]
  rw [LQParams.effectT_def, exampleP20Params_def] at hT
  dsimp only at hT ⊢
  have hsq_ne : ∑ i, (d i) ^ 2 ≠ 0 := by
    intro hsq
    have hzero : ∀ i, d i = 0 := fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (d j)).mp hsq i (Finset.mem_univ i))
    simp [hzero] at hT; linarith
  linarith [lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (d i)) (Ne.symm hsq_ne)]

/-- Uniform `N`-fraction dose schedule `-1 + \sqrt{1 + 10 / N}` attaining exact tumor effect `10`
for `exampleP20Params`. -/
noncomputable def exampleP20Dose (N : ℕ) : Fin N → ℝ := fun _ ↦ -1 + Real.sqrt (1 + 10 / N)

theorem exampleP20Dose_apply (N : ℕ) (i : Fin N) :
    exampleP20Dose N i = -1 + Real.sqrt (1 + 10 / N) := rfl

private lemma exampleP20Dose_eq_const (N : ℕ) :
    exampleP20Dose N = fun _ : Fin N ↦ -1 + Real.sqrt (1 + 10 / N) :=
  funext (exampleP20Dose_apply N)

private lemma exampleP20Dose_quad {N : ℕ} (hN : 1 ≤ N) :
    let r := -1 + Real.sqrt (1 + 10 / (N : ℝ))
    0 ≤ r ∧ r ≤ 5 / (N : ℝ) ∧ 2 * r + r ^ 2 = 10 / (N : ℝ) := by
  intro r
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h10_nn : (0 : ℝ) ≤ 10 / (N : ℝ) := div_nonneg (by norm_num) hNpos.le
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (1 + 10 / (N : ℝ)) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  have hsq : (r + 1) ^ 2 = 1 + 10 / (N : ℝ) := by
    have h1 : r + 1 = Real.sqrt (1 + 10 / (N : ℝ)) := by dsimp [r]; ring
    rw [h1]; exact Real.sq_sqrt (by linarith)
  have hquad : 2 * r + r ^ 2 = 10 / (N : ℝ) := by linear_combination hsq
  have h10_eq : (10 : ℝ) / (N : ℝ) = 2 * (5 / (N : ℝ)) := by ring
  exact ⟨hr_nn, by linarith [sq_nonneg r], hquad⟩

private lemma effectOAR_exampleP20Dose_eq {N : ℕ} (hN : 1 ≤ N) :
    exampleP20Params.effectOAR (exampleP20Dose N) =
      5 + (N : ℝ) * (-1 + Real.sqrt (1 + 10 / (N : ℝ))) ^ 2 / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases exampleP20Dose_quad hN with ⟨_, _, hquad⟩
  rw [exampleP20Dose_eq_const, LQParams.effectOAR_const, LQParams.φ0_def, exampleP20Params_def]
  dsimp only
  set r := -1 + Real.sqrt (1 + 10 / (N : ℝ))
  have hmul : (N : ℝ) * (2 * r + r ^ 2) = 10 := by rw [hquad, mul_div_cancel₀ _ hNpos.ne']
  linear_combination hmul / 2

/-- For `N \ge 4`, `exampleP20Dose N` achieves exact tumor effect `10` under `exampleP20Params`. -/
theorem effectT_exampleP20Dose {N : ℕ} (hN : 4 ≤ N) :
    exampleP20Params.effectT (exampleP20Dose N) = 10 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rcases exampleP20Dose_quad hN1 with ⟨_, _, hquad⟩
  rw [exampleP20Dose_eq_const, LQParams.effectT_const, LQParams.φT_def, exampleP20Params_def]
  dsimp only
  have h1 : 2 * (-1 + Real.sqrt (1 + 10 / (N : ℝ))) +
      1 * (-1 + Real.sqrt (1 + 10 / (N : ℝ))) ^ 2 = 10 / (N : ℝ) := by linarith
  rw [h1, mul_div_cancel₀ _ hNpos.ne']

/-- For `N \ge 4`, `(N, exampleP20Dose N)` is feasible for `(P_2)` under `exampleP20Params` with
tumor target `10`. -/
theorem isFeasibleP2_exampleP20Dose {N : ℕ} (hN : 4 ≤ N) :
    exampleP20Params.IsFeasibleP2 10 N (exampleP20Dose N) := by
  rcases exampleP20Dose_quad (by omega : 1 ≤ N) with ⟨hr_nn, _, _⟩
  have h10N : 10 / (N : ℝ) ≤ 10 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hN)
  have hsqrt_le : Real.sqrt (1 + 10 / (N : ℝ)) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [LQParams.isFeasibleP2_iff, LQParams.isFeasibleP2N_iff, effectT_exampleP20Dose hN,
    LQParams.isBoxFeasible_iff]
  refine ⟨by omega, le_rfl, fun i ↦ ?_⟩
  rw [exampleP20Dose_apply, exampleP20Params_def]; exact ⟨hr_nn, by linarith⟩

/-- As `N \to \infty`, the cumulative OAR effect of `exampleP20Dose N` under `exampleP20Params`
converges to `5`. -/
theorem tendsto_effectOAR_exampleP20Dose :
    Filter.Tendsto (fun N : ℕ ↦ exampleP20Params.effectOAR (exampleP20Dose N))
      Filter.atTop (nhds 5) := by
  have hhigh_lim : Filter.Tendsto (fun N : ℕ ↦ (5 : ℝ) + 25 / (N : ℝ)) Filter.atTop (nhds 5) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [effectOAR_exampleP20Dose_eq hN]
    linarith [mul_nonneg hNpos.le (sq_nonneg (-1 + Real.sqrt (1 + 10 / (N : ℝ))))]
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rcases exampleP20Dose_quad hN with ⟨hr_nn, hr_le, _⟩
    rw [effectOAR_exampleP20Dose_eq hN]
    set r := -1 + Real.sqrt (1 + 10 / (N : ℝ))
    have hNr_le : (N : ℝ) * r ^ 2 ≤ 25 / (N : ℝ) := by
      calc (N : ℝ) * r ^ 2 ≤ (N : ℝ) * (5 / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hr_le) hNpos.le
        _ = 25 / (N : ℝ) := by field_simp; ring
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 25) hNpos.le]

/-- Problem `(P_2)` for `exampleP20Params` with tumor target `10` admits no optimal solution
because the infimum `5` is approached as `N \to \infty` without being attained. -/
theorem not_exists_isSolP2_exampleP20 :
    ¬ ∃ (N : ℕ) (d : Fin N → ℝ), exampleP20Params.IsSolP2 10 N d := by
  rintro ⟨N, d, hsol⟩
  rcases (exampleP20Params.isSolP2_iff 10 N d).mp hsol with ⟨hfeas, hmin⟩
  have hev := tendsto_effectOAR_exampleP20Dose.eventually
    (Iio_mem_nhds (five_lt_effectOAR_of_isFeasibleP2_exampleP20 hfeas))
  rcases (hev.and (Filter.eventually_ge_atTop 4)).exists with ⟨M, hM_lt, hM4⟩
  linarith [hmin M (exampleP20Dose M) (isFeasibleP2_exampleP20Dose hM4)]

end ZeroLowerBoundCounterexamples

/-! ### Section 2: Two-fraction geometric example -/

section TwoFractionExample

/-- Parameter set for the two-fraction geometric problem with equality constraint
`2 (d_1 + d_2) + d_1^2 + d_2^2 = 12` on `[1, 3]^2`. -/
def example2DParams : LQParams := ⟨1, 1, 2, 1, 1, 1, 3⟩

theorem example2DParams_def : example2DParams = ⟨1, 1, 2, 1, 1, 1, 3⟩ := rfl

/-- The parameter set `example2DParams` satisfies `LQParams.WellPosed`. -/
theorem example2DParams_wellPosed : example2DParams.WellPosed := by
  rw [LQParams.wellPosed_iff, example2DParams_def]; norm_num

private lemma example2D_bounds :
    ((2 : ℕ) : ℝ) * example2DParams.φ0 example2DParams.dMin ≤ 12 ∧
      12 ≤ ((2 : ℕ) : ℝ) * example2DParams.φ0 example2DParams.dMax := by
  rw [LQParams.φ0_def, LQParams.φ0_def, example2DParams_def]; norm_num

/-- A two-fraction vector `d` solves `(P_1^{2,+})` for `example2DParams` at `\gamma_{\mathrm{OAR}}
= 12` if and only if `d = (\sqrt{7} - 1, \sqrt{7} - 1)`. -/
theorem isSolP1NPlus_example2D_iff (d : Fin 2 → ℝ) :
    example2DParams.IsSolP1NPlus 12 d ↔ d = fun _ ↦ Real.sqrt 7 - 1 := by
  rcases example2D_bounds with ⟨hmin, hmax⟩
  rw [example2DParams.isSolP1NPlus_iff_eq_const_equalDoseOAR example2DParams_wellPosed
    (by decide) hmin hmax]
  have heq : example2DParams.equalDoseOAR 12 2 = Real.sqrt 7 - 1 := by
    rw [example2DParams.equalDoseOAR_eq_quadRootOAR 12 (by decide)]
    have h1 : (1 : ℝ) ≤ Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    refine (example2DParams.quadRootOAR_eq_of_φ0_eq example2DParams_wellPosed (by linarith) ?_).symm
    rw [LQParams.φ0_def, example2DParams_def]; dsimp only
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  rw [heq]

/-- The boundary three-level vector `(1, \sqrt{10} - 1)` solves `(P_1^{2,-})` for `example2DParams`
at `\gamma_{\mathrm{OAR}} = 12`. -/
theorem isSolP1NMinus_example2D_first :
    example2DParams.IsSolP1NMinus 12 (threeLevelDose 1 (Real.sqrt 10 - 1) 3 2 1) := by
  rcases example2D_bounds with ⟨hmin, hmax⟩
  have hrat : example2DParams.ratioK0 12 2 = 3 / 2 := by
    rw [LQParams.ratioK0_def, LQParams.φ0_def, LQParams.φ0_def, example2DParams_def]; norm_num
  rcases hypoDoseOAR_threeLevel_of_ratio_Ioo example2DParams 12 2 1
    (by rw [hrat]; norm_num) (by rw [hrat]; norm_num) with ⟨hnot, hfl, _⟩
  have hdStar : example2DParams.dStarOAR 12 2 = Real.sqrt 10 - 1 := by
    rw [LQParams.dStarOAR_def, hfl]
    have hrhs : 12 - (1 : ℕ) * example2DParams.φ0 example2DParams.dMin -
        (2 - 1 - 1 : ℕ) * example2DParams.φ0 example2DParams.dMax = 9 := by
      rw [LQParams.φ0_def, LQParams.φ0_def, example2DParams_def]; norm_num
    rw [hrhs]
    have h1 : (1 : ℝ) ≤ Real.sqrt 10 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    refine (example2DParams.quadRootOAR_eq_of_φ0_eq example2DParams_wellPosed (by linarith) ?_).symm
    rw [LQParams.φ0_def, example2DParams_def]; dsimp only
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  have hsol := example2DParams.isSolP1NMinus_threeLevelDose example2DParams_wellPosed hmin hmax hnot
  have hdMin : example2DParams.dMin = 1 := by rw [example2DParams_def]
  have hdMax : example2DParams.dMax = 3 := by rw [example2DParams_def]
  rwa [hdMin, hdMax, hdStar, hfl] at hsol

/-- The permuted boundary vector `(\sqrt{10} - 1, 1)` also solves `(P_1^{2,-})` for
`example2DParams` at `\gamma_{\mathrm{OAR}} = 12`. -/
theorem isSolP1NMinus_example2D_second :
    example2DParams.IsSolP1NMinus 12 (fun i : Fin 2 ↦ if i.1 = 0 then Real.sqrt 10 - 1 else 1) := by
  have hperm := isSolP1NMinus_example2D_first.comp_equiv (Equiv.swap (0 : Fin 2) (1 : Fin 2))
  have heq : threeLevelDose 1 (Real.sqrt 10 - 1) 3 2 1 ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2) =
      fun i : Fin 2 ↦ if i.1 = 0 then Real.sqrt 10 - 1 else 1 := by
    funext i; fin_cases i <;> simp [threeLevelDose_apply]
  rwa [heq] at hperm

/-- Complete classification of solutions to `(P_1^{2,-})` for `example2DParams` at
`\gamma_{\mathrm{OAR}} = 12`: the two boundary schedules `(1, \sqrt{10} - 1)` and
`(\sqrt{10} - 1, 1)` are the sole minimizers. -/
theorem isSolP1NMinus_example2D_iff (d : Fin 2 → ℝ) :
    example2DParams.IsSolP1NMinus 12 d ↔
      d = threeLevelDose 1 (Real.sqrt 10 - 1) 3 2 1 ∨
        d = fun i : Fin 2 ↦ if i.1 = 0 then Real.sqrt 10 - 1 else 1 := by
  constructor
  · intro hsol
    set d₁ : Fin 2 → ℝ := threeLevelDose 1 (Real.sqrt 10 - 1) 3 2 1
    have hsum_eq : ∑ i : Fin 2, d i = ∑ i : Fin 2, d₁ i :=
      le_antisymm (hsol.2 d₁ isSolP1NMinus_example2D_first.1)
        (isSolP1NMinus_example2D_first.2 d hsol.1)
    have hsum_d₁ : ∑ i : Fin 2, d₁ i = Real.sqrt 10 := by
      rw [Fin.sum_univ_two]
      simp only [d₁, threeLevelDose_apply]
      norm_num
    have hsum_d : d 0 + d 1 = Real.sqrt 10 := by
      rw [Fin.sum_univ_two] at hsum_eq
      linarith
    have hOAR : 2 * (d 0 + d 1) + ((d 0) ^ 2 + (d 1) ^ 2) = 12 := by
      have h := hsol.1.1
      rw [LQParams.effectOAR_def, example2DParams_def, Fin.sum_univ_two, Fin.sum_univ_two] at h
      dsimp only at h
      linarith
    have hd1_eq : d 1 = Real.sqrt 10 - d 0 := by linarith
    rw [hsum_d, hd1_eq] at hOAR
    have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hfac : (d 0 - 1) * (d 0 - (Real.sqrt 10 - 1)) = 0 := by
      linear_combination (hOAR - hsq) / 2
    rcases mul_eq_zero.mp hfac with h0 | h0
    · left
      have hd0 : d 0 = 1 := sub_eq_zero.mp h0
      have hd1 : d 1 = Real.sqrt 10 - 1 := by linarith
      funext i
      dsimp only [d₁]
      fin_cases i <;> simp [threeLevelDose_apply, hd0, hd1]
    · right
      have hd0 : d 0 = Real.sqrt 10 - 1 := sub_eq_zero.mp h0
      have hd1 : d 1 = 1 := by linarith
      funext i
      fin_cases i <;> simp [hd0, hd1]
  · rintro (rfl | rfl)
    · exact isSolP1NMinus_example2D_first
    · exact isSolP1NMinus_example2D_second

end TwoFractionExample

/-! ### Section 3: Clinical intended-domain benchmarks -/

section ClinicalBenchmarks

/-- Under the hyperfractionated clinical parameter set `clinicalParams` with OAR budget `0.78`,
the `56`-fraction uniform schedule `equalDoseOAR 0.78 56` is the unique global solution of
`(P_1)`. -/
theorem clinical_hyper_P1_unique :
    clinicalParams.IsUniqueSolP1 0.78 56 (fun _ ↦ clinicalParams.equalDoseOAR 0.78 56) := by
  rcases clinicalParams_fields with ⟨hαT, hβT, hα0, hβ0, hδ, hdMin, hdMax⟩
  have hρ_val : clinicalParams.ρ0 0.78 = 1300 / 23 := by
    rw [LQParams.ρ0_def, LQParams.φ0_def, hα0, hβ0, hδ, hdMin]; norm_num
  have hlam_val : clinicalParams.«λ0» 0.78 = 325 / 57 := by
    rw [LQParams.«λ0_def», LQParams.φ0_def, hα0, hβ0, hδ, hdMax]; norm_num
  have hfl_ρ : ⌊clinicalParams.ρ0 0.78⌋₊ = 56 :=
    floor_eq_of_bounds (by rw [hρ_val]; norm_num) (by rw [hρ_val]; norm_num)
  have hfl_lam : ⌊clinicalParams.«λ0» 0.78⌋₊ = 5 :=
    floor_eq_of_bounds (by rw [hlam_val]; norm_num) (by rw [hlam_val]; norm_num)
  have hω : 0 < clinicalParams.ωδ := by rw [LQParams.ωδ_def, hαT, hβT, hα0, hβ0, hδ]; norm_num
  have huniq := clinicalParams.isUniqueSolP1_of_ωδ_pos clinicalParams_wellPosed
    clinicalParams_dMin_pos (by rw [hρ_val]; norm_num) (by omega) hω
  rwa [hfl_ρ] at huniq

/-- Under `clinicalParams` with smaller OAR budget `0.1`, the `7`-fraction uniform schedule
`equalDoseOAR 0.1 7` is the unique global solution of `(P_1)` (illustrating that a
hyperfractionated optimal schedule can still have fewer fractions than a hypofractionated schedule
under a different budget). -/
theorem clinical_hyper_P1_small_budget :
    clinicalParams.IsUniqueSolP1 0.1 7 (fun _ ↦ clinicalParams.equalDoseOAR 0.1 7) := by
  rcases clinicalParams_fields with ⟨hαT, hβT, hα0, hβ0, hδ, hdMin, hdMax⟩
  have hρ_val : clinicalParams.ρ0 0.1 = 500 / 69 := by
    rw [LQParams.ρ0_def, LQParams.φ0_def, hα0, hβ0, hδ, hdMin]; norm_num
  have hlam_val : clinicalParams.«λ0» 0.1 = 1 := by
    rw [LQParams.«λ0_def», LQParams.φ0_def, hα0, hβ0, hδ, hdMax]
    exact max_eq_left (by norm_num)
  have hfl_ρ : ⌊clinicalParams.ρ0 0.1⌋₊ = 7 :=
    floor_eq_of_bounds (by rw [hρ_val]; norm_num) (by rw [hρ_val]; norm_num)
  have hfl_lam : ⌊clinicalParams.«λ0» 0.1⌋₊ = 1 := by rw [hlam_val, Nat.floor_one]
  have hω : 0 < clinicalParams.ωδ := by rw [LQParams.ωδ_def, hαT, hβT, hα0, hβ0, hδ]; norm_num
  have huniq := clinicalParams.isUniqueSolP1_of_ωδ_pos clinicalParams_wellPosed
    clinicalParams_dMin_pos (by rw [hρ_val]; norm_num) (by omega) hω
  rwa [hfl_ρ] at huniq

/-- Clinical parameter set in the high-sparing hypofractionated regime (`\delta = 0.1`,
`\omega_\delta = -10 < 0`). -/
def clinicalHypoParams : LQParams := ⟨0.05, 0.005, 0.04, 0.02, 0.1, 1, 6⟩

theorem clinicalHypoParams_def : clinicalHypoParams = ⟨0.05, 0.005, 0.04, 0.02, 0.1, 1, 6⟩ := rfl

/-- The clinical hypofractionated parameter set satisfies `LQParams.WellPosed`. -/
theorem clinicalHypoParams_wellPosed : clinicalHypoParams.WellPosed := by
  rw [LQParams.wellPosed_iff, clinicalHypoParams_def]; norm_num

private lemma clinicalHypoParams_dMin_pos : 0 < clinicalHypoParams.dMin := by
  rw [clinicalHypoParams_def]; norm_num

private lemma clinicalHypoParams_ωδ_neg : clinicalHypoParams.ωδ < 0 := by
  rw [LQParams.ωδ_def, clinicalHypoParams_def]; norm_num

/-- Under `clinicalHypoParams` with OAR budget `0.22`, the `8`-fraction three-level schedule with
one minimum fraction, intermediate fraction `dStarOAR 0.22 8`, and six maximum fractions solves
`(P_1)`. -/
theorem clinical_hypo_P1_sol :
    clinicalHypoParams.IsSolP1 0.22 8
      (threeLevelDose 1 (clinicalHypoParams.dStarOAR 0.22 8) 6 8 1) := by
  have hp := clinicalHypoParams_wellPosed
  have hρ_val : clinicalHypoParams.ρ0 0.22 = 1100 / 21 := by
    rw [LQParams.ρ0_def, LQParams.φ0_def, clinicalHypoParams_def]; norm_num
  have hlam_val : clinicalHypoParams.«λ0» 0.22 = 275 / 39 := by
    rw [LQParams.«λ0_def», LQParams.φ0_def, clinicalHypoParams_def]; norm_num
  have hfl_ρ : ⌊clinicalHypoParams.ρ0 0.22⌋₊ = 52 :=
    floor_eq_of_bounds (by rw [hρ_val]; norm_num) (by rw [hρ_val]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 8) rfl (x := clinicalHypoParams.«λ0» 0.22) (n := 7)
    (by rw [hlam_val]; norm_num) (by rw [hlam_val]; norm_num) with ⟨hfl_lam, hcl_lam, _, _⟩
  have hrat : clinicalHypoParams.ratioK0 0.22 8 = 148 / 135 := by
    rw [LQParams.ratioK0_def, LQParams.φ0_def, LQParams.φ0_def, clinicalHypoParams_def]; norm_num
  rcases hypoDoseOAR_threeLevel_of_ratio_Ioo clinicalHypoParams 0.22 8 1
    (by rw [hrat]; norm_num) (by rw [hrat]; norm_num) with ⟨hnot, hfl_K, hhypo⟩
  have hge := effectT_threeLevel_ge_of_φ0_le hp (q := 11 / 2) (by decide)
    (by rw [LQParams.φ0_def, clinicalHypoParams_def]; norm_num)
    (by rw [LQParams.φ0_def, clinicalHypoParams_def]; norm_num) hnot hfl_K (by norm_num)
    (by rw [LQParams.φ0_def, LQParams.φ0_def, LQParams.φ0_def, clinicalHypoParams_def]; norm_num)
  have hcmp : (⌊clinicalHypoParams.«λ0» 0.22⌋₊ : ℝ) *
      clinicalHypoParams.φT clinicalHypoParams.dMax ≤
      clinicalHypoParams.effectT
        (clinicalHypoParams.hypoDoseOAR 0.22 ⌈clinicalHypoParams.«λ0» 0.22⌉₊) := by
    rw [hfl_lam, hcl_lam, hhypo]; refine le_trans ?_ hge
    rw [LQParams.φT_def, LQParams.φT_def, LQParams.φT_def, clinicalHypoParams_def]; norm_num
  have hsol := clinicalHypoParams.isSolP1_hypoDoseOAR_ceil_of_ωδ_neg hp clinicalHypoParams_dMin_pos
    (by rw [hρ_val]; norm_num) (by omega) clinicalHypoParams_ωδ_neg hcmp
  have hdMin : clinicalHypoParams.dMin = 1 := by rw [clinicalHypoParams_def]
  have hdMax : clinicalHypoParams.dMax = 6 := by rw [clinicalHypoParams_def]
  rwa [hcl_lam, hhypo, hdMin, hdMax] at hsol

private lemma clinicalHypo_435_setup :
    1 < clinicalHypoParams.ρT 4.35 ∧ clinicalHypoParams.φT clinicalHypoParams.dMin ≤ 4.35 ∧
      ⌈clinicalHypoParams.«λT» 4.35⌉₊ = 10 ∧ ⌊clinicalHypoParams.ρT 4.35⌋₊ = 79 ∧
      (¬ ∃ K : ℕ, (K : ℝ) = clinicalHypoParams.ratioKT 4.35 10) ∧
      ⌊clinicalHypoParams.ratioKT 4.35 10⌋₊ = 1 := by
  have hρ : clinicalHypoParams.ρT 4.35 = 870 / 11 := by
    rw [LQParams.ρT_def, LQParams.φT_def, clinicalHypoParams_def]; norm_num
  have hlam : clinicalHypoParams.«λT» 4.35 = 145 / 16 := by
    rw [LQParams.«λT_def», LQParams.φT_def, clinicalHypoParams_def]; norm_num
  have hrat : clinicalHypoParams.ratioKT 4.35 10 = 18 / 17 := by
    rw [LQParams.ratioKT_def, LQParams.φT_def, LQParams.φT_def, clinicalHypoParams_def]; norm_num
  refine ⟨by rw [hρ]; norm_num, by rw [LQParams.φT_def, clinicalHypoParams_def]; norm_num,
    ceil_eq_of_bounds rfl (n := 9) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num),
    floor_eq_of_bounds (by rw [hρ]; norm_num) (by rw [hρ]; norm_num),
    not_exists_nat_eq_of_Ioo (n := 1) (by rw [hrat]; norm_num) (by rw [hrat]; norm_num),
    floor_eq_of_bounds (by rw [hrat]; norm_num) (by rw [hrat]; norm_num)⟩

/-- Under `clinicalHypoParams` with tumor target `4.35`, the `10`-fraction three-level schedule
`(1, dStarT 4.35 10, 6, \dots, 6)` solves `(P_2)`. -/
theorem clinical_hypo_P2_threeLevel :
    clinicalHypoParams.IsSolP2 4.35 10
      (threeLevelDose 1 (clinicalHypoParams.dStarT 4.35 10) 6 10 1) := by
  rcases clinicalHypo_435_setup with ⟨hρ, _, hcl_lam, hfl_ρ, hnot, hfl_K⟩
  have hsol := clinicalHypoParams.isSolP2_threeLevelDose_of_ωδ_neg clinicalHypoParams_wellPosed
    clinicalHypoParams_dMin_pos hρ (by omega) clinicalHypoParams_ωδ_neg (by rwa [hcl_lam])
  have hdMin : clinicalHypoParams.dMin = 1 := by rw [clinicalHypoParams_def]
  have hdMax : clinicalHypoParams.dMax = 6 := by rw [clinicalHypoParams_def]
  rwa [hcl_lam, hfl_K, hdMin, hdMax] at hsol

/-- Under `clinicalHypoParams` with tumor target `4.35`, the same `10`-fraction three-level
schedule solves the minimum-total-dose equivalent treatment problem `(P_3)`. -/
theorem clinical_hypo_P3_threeLevel :
    clinicalHypoParams.IsSolP3 4.35 10
      (threeLevelDose 1 (clinicalHypoParams.dStarT 4.35 10) 6 10 1) := by
  rcases clinicalHypo_435_setup with ⟨_, hmin, hcl_lam, hfl_ρ, hnot, hfl_K⟩
  have hsol := clinicalHypoParams.isSolP3_threeLevelDose clinicalHypoParams_wellPosed
    clinicalHypoParams_dMin_pos hmin (by omega) (by rwa [hcl_lam])
  have hdMin : clinicalHypoParams.dMin = 1 := by rw [clinicalHypoParams_def]
  have hdMax : clinicalHypoParams.dMax = 6 := by rw [clinicalHypoParams_def]
  rwa [hcl_lam, hfl_K, hdMin, hdMax] at hsol

/-- Under `clinicalHypoParams` with tumor target `4.375`, the `10`-fraction two-level boundary
schedule `(1, 6, \dots, 6)` solves `(P_2)`. -/
theorem clinical_hypo_P2_twoLevel :
    clinicalHypoParams.IsSolP2 4.375 10 (twoLevelDose 1 6 10 1) := by
  have hρ : clinicalHypoParams.ρT 4.375 = 875 / 11 := by
    rw [LQParams.ρT_def, LQParams.φT_def, clinicalHypoParams_def]; norm_num
  have hlam : clinicalHypoParams.«λT» 4.375 = 875 / 96 := by
    rw [LQParams.«λT_def», LQParams.φT_def, clinicalHypoParams_def]; norm_num
  have hcl_lam : ⌈clinicalHypoParams.«λT» 4.375⌉₊ = 10 :=
    ceil_eq_of_bounds rfl (n := 9) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num)
  have hfl_ρ : ⌊clinicalHypoParams.ρT 4.375⌋₊ = 79 :=
    floor_eq_of_bounds (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
  have hK : ((1 : ℕ) : ℝ) =
      clinicalHypoParams.ratioKT 4.375 ⌈clinicalHypoParams.«λT» 4.375⌉₊ := by
    rw [hcl_lam, LQParams.ratioKT_def, LQParams.φT_def, LQParams.φT_def, clinicalHypoParams_def]
    norm_num
  have hsol := clinicalHypoParams.isSolP2_twoLevelDose_of_ωδ_neg clinicalHypoParams_wellPosed
    clinicalHypoParams_dMin_pos (by rw [hρ]; norm_num) (by omega) clinicalHypoParams_ωδ_neg hK
  have hdMin : clinicalHypoParams.dMin = 1 := by rw [clinicalHypoParams_def]
  have hdMax : clinicalHypoParams.dMax = 6 := by rw [clinicalHypoParams_def]
  rwa [hcl_lam, hdMin, hdMax] at hsol

/-- Clinical parameter set in the full-exposure hyperfractionated regime for `(P_2)` (`\delta = 1`,
`\omega_\delta = 8 > 0`). -/
def clinicalHyperP2Params : LQParams := ⟨0.05, 0.005, 0.04, 0.02, 1, 1, 6⟩

theorem clinicalHyperP2Params_def : clinicalHyperP2Params = ⟨0.05, 0.005, 0.04, 0.02, 1, 1, 6⟩ :=
  rfl

/-- The parameter set `clinicalHyperP2Params` satisfies `LQParams.WellPosed`. -/
theorem clinicalHyperP2Params_wellPosed : clinicalHyperP2Params.WellPosed := by
  rw [LQParams.wellPosed_iff, clinicalHyperP2Params_def]; norm_num

private lemma clinicalHyperP2Params_dMin_pos : 0 < clinicalHyperP2Params.dMin := by
  rw [clinicalHyperP2Params_def]; norm_num

private lemma clinicalHyperP2Params_ωδ_pos : 0 < clinicalHyperP2Params.ωδ := by
  rw [LQParams.ωδ_def, clinicalHyperP2Params_def]; norm_num

/-- Under `clinicalHyperP2Params` at tumor target `4.4` (`\rho_T = 80 \in \mathbb{N}`), the
`80`-fraction constant minimum-dose schedule `(1, \dots, 1)` is the unique solution of `(P_2)`. -/
theorem clinical_hyper_P2_nat : clinicalHyperP2Params.IsUniqueSolP2 4.4 80 (fun _ ↦ 1) := by
  have hρ : clinicalHyperP2Params.ρT 4.4 = ((80 : ℕ) : ℝ) := by
    rw [LQParams.ρT_def, LQParams.φT_def, clinicalHyperP2Params_def]; norm_num
  have hlam : clinicalHyperP2Params.«λT» 4.4 = 55 / 6 := by
    rw [LQParams.«λT_def», LQParams.φT_def, clinicalHyperP2Params_def]; norm_num
  have hcl_lam : ⌈clinicalHyperP2Params.«λT» 4.4⌉₊ = 10 :=
    ceil_eq_of_bounds rfl (n := 9) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num)
  have hfl_ρ : ⌊clinicalHyperP2Params.ρT 4.4⌋₊ = 80 := by rw [hρ, Nat.floor_natCast]
  have huniq := clinicalHyperP2Params.isUniqueSolP2_of_ωδ_pos_of_ρT_nat
    clinicalHyperP2Params_wellPosed clinicalHyperP2Params_dMin_pos (by omega)
    clinicalHyperP2Params_ωδ_pos (by decide) hρ
  have hdMin : clinicalHyperP2Params.dMin = 1 := by rw [clinicalHyperP2Params_def]
  rwa [hdMin] at huniq

/-- Under `clinicalHyperP2Params` at tumor target `4` (`\rho_T = 800 / 11 \notin \mathbb{N}`), the
`72`-fraction uniform schedule `equalDoseT 4 72` at `\lfloor \rho_T \rfloor` is the unique solution
of `(P_2)`. -/
theorem clinical_hyper_P2_floor :
    clinicalHyperP2Params.IsUniqueSolP2 4 72 (fun _ ↦ clinicalHyperP2Params.equalDoseT 4 72) := by
  have hρ : clinicalHyperP2Params.ρT 4 = 800 / 11 := by
    rw [LQParams.ρT_def, LQParams.φT_def, clinicalHyperP2Params_def]; norm_num
  have hlam : clinicalHyperP2Params.«λT» 4 = 25 / 3 := by
    rw [LQParams.«λT_def», LQParams.φT_def, clinicalHyperP2Params_def]; norm_num
  have hcl_lam : ⌈clinicalHyperP2Params.«λT» 4⌉₊ = 9 :=
    ceil_eq_of_bounds rfl (n := 8) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 73) rfl (x := clinicalHyperP2Params.ρT 4) (n := 72)
    (by rw [hρ]; norm_num) (by rw [hρ]; norm_num) with ⟨hfl_ρ, hcl_ρ, _, hnotNat⟩
  have hφ0_lt := φ0_equalDoseT_lt_of_lt_φT clinicalHyperP2Params_wellPosed (q := 101 / 100)
    (γT := 4) (N := 72) (by norm_num) (by decide) (by norm_num)
    (by rw [LQParams.φT_def, clinicalHyperP2Params_def]; norm_num)
  have hcmp : (⌊clinicalHyperP2Params.ρT 4⌋₊ : ℝ) *
      clinicalHyperP2Params.φ0 (clinicalHyperP2Params.equalDoseT 4
        ⌊clinicalHyperP2Params.ρT 4⌋₊) <
      (⌈clinicalHyperP2Params.ρT 4⌉₊ : ℝ) *
        clinicalHyperP2Params.φ0 clinicalHyperP2Params.dMin := by
    rw [hfl_ρ, hcl_ρ]; refine lt_trans (mul_lt_mul_of_pos_left hφ0_lt (by norm_num)) ?_
    rw [LQParams.φ0_def, LQParams.φ0_def, clinicalHyperP2Params_def]; norm_num
  have huniq := isUniqueSolP2_floor_of_lt clinicalHyperP2Params_wellPosed
    clinicalHyperP2Params_dMin_pos (by omega) clinicalHyperP2Params_ωδ_pos hnotNat hcmp
  rwa [hfl_ρ] at huniq

/-- Under `clinicalHyperP2Params` at tumor target `4.014` (`\rho_T = 4014 / 55 \notin \mathbb{N}`),
the `73`-fraction minimum-dose schedule `(1, \dots, 1)` at `\lceil \rho_T \rceil` is the unique
solution of `(P_2)`. -/
theorem clinical_hyper_P2_ceil : clinicalHyperP2Params.IsUniqueSolP2 4.014 73 (fun _ ↦ 1) := by
  have hρ : clinicalHyperP2Params.ρT 4.014 = 4014 / 55 := by
    rw [LQParams.ρT_def, LQParams.φT_def, clinicalHyperP2Params_def]; norm_num
  have hlam : clinicalHyperP2Params.«λT» 4.014 = 669 / 80 := by
    rw [LQParams.«λT_def», LQParams.φT_def, clinicalHyperP2Params_def]; norm_num
  have hcl_lam : ⌈clinicalHyperP2Params.«λT» 4.014⌉₊ = 9 :=
    ceil_eq_of_bounds rfl (n := 8) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 73) rfl (x := clinicalHyperP2Params.ρT 4.014) (n := 72)
    (by rw [hρ]; norm_num) (by rw [hρ]; norm_num) with ⟨hfl_ρ, hcl_ρ, _, hnotNat⟩
  have hφ0_gt := lt_φ0_equalDoseT_of_φT_lt clinicalHyperP2Params_wellPosed (q := 1011 / 1000)
    (γT := 4.014) (N := 72) (by norm_num) (by decide) (by norm_num)
    (by rw [LQParams.φT_def, clinicalHyperP2Params_def]; norm_num)
  have hcmp : (⌈clinicalHyperP2Params.ρT 4.014⌉₊ : ℝ) *
      clinicalHyperP2Params.φ0 clinicalHyperP2Params.dMin <
      (⌊clinicalHyperP2Params.ρT 4.014⌋₊ : ℝ) *
        clinicalHyperP2Params.φ0 (clinicalHyperP2Params.equalDoseT 4.014
          ⌊clinicalHyperP2Params.ρT 4.014⌋₊) := by
    rw [hfl_ρ, hcl_ρ]; refine lt_trans ?_ (mul_lt_mul_of_pos_left hφ0_gt (by norm_num))
    rw [LQParams.φ0_def, LQParams.φ0_def, clinicalHyperP2Params_def]; norm_num
  have huniq := isUniqueSolP2_ceil_of_lt clinicalHyperP2Params_wellPosed
    clinicalHyperP2Params_dMin_pos (by omega) clinicalHyperP2Params_ωδ_pos hnotNat hcmp
  have hdMin : clinicalHyperP2Params.dMin = 1 := by rw [clinicalHyperP2Params_def]
  rwa [hcl_ρ, hdMin] at huniq

/-- Hypofractionated parameter set (`\omega_\delta = -6 < 0`) exhibiting both the uniform
maximum-dose `\lfloor \lambda_0 \rfloor` branch and the two-level `\lceil \lambda_0 \rceil`
branch of `(P_1)`. -/
def exampleP12Params : LQParams := ⟨0.08, 0.02, 0.01, 0.001, 1, 1, 6⟩

theorem exampleP12Params_def : exampleP12Params = ⟨0.08, 0.02, 0.01, 0.001, 1, 1, 6⟩ := rfl

/-- The parameter set `exampleP12Params` satisfies `LQParams.WellPosed`. -/
theorem exampleP12Params_wellPosed : exampleP12Params.WellPosed := by
  rw [LQParams.wellPosed_iff, exampleP12Params_def]; norm_num

/-- Under `exampleP12Params` with OAR budget `0.961`, the `10`-fraction maximum-dose schedule
`(6, \dots, 6)` at `\lfloor \lambda_0 \rfloor = 10` is the unique solution of `(P_1)`. -/
theorem exampleP12_floor_sol : exampleP12Params.IsUniqueSolP1 0.961 10 (fun _ ↦ 6) := by
  have hp := exampleP12Params_wellPosed
  have hdMin_pos : 0 < exampleP12Params.dMin := by rw [exampleP12Params_def]; norm_num
  have hω : exampleP12Params.ωδ < 0 := by rw [LQParams.ωδ_def, exampleP12Params_def]; norm_num
  have hρ : exampleP12Params.ρ0 0.961 = 961 / 11 := by
    rw [LQParams.ρ0_def, LQParams.φ0_def, exampleP12Params_def]; norm_num
  have hlam : exampleP12Params.«λ0» 0.961 = 961 / 96 := by
    rw [LQParams.«λ0_def», LQParams.φ0_def, exampleP12Params_def]; norm_num
  have hfl_ρ : ⌊exampleP12Params.ρ0 0.961⌋₊ = 87 :=
    floor_eq_of_bounds (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 11) rfl (x := exampleP12Params.«λ0» 0.961) (n := 10)
    (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) with ⟨hfl_lam, hcl_lam, _, _⟩
  have hrat : exampleP12Params.ratioK0 0.961 11 = 19 / 17 := by
    rw [LQParams.ratioK0_def, LQParams.φ0_def, LQParams.φ0_def, exampleP12Params_def]; norm_num
  rcases hypoDoseOAR_threeLevel_of_ratio_Ioo exampleP12Params 0.961 11 1
    (by rw [hrat]; norm_num) (by rw [hrat]; norm_num) with ⟨hnot, hfl_K, hhypo⟩
  have heff_lt := effectT_threeLevel_lt_of_lt_φ0 hp (q := 28 / 5) (by decide)
    (by rw [LQParams.φ0_def, exampleP12Params_def]; norm_num)
    (by rw [LQParams.φ0_def, exampleP12Params_def]; norm_num) hnot hfl_K (by norm_num)
    (by rw [LQParams.φ0_def, LQParams.φ0_def, LQParams.φ0_def, exampleP12Params_def]; norm_num)
  have hlt : exampleP12Params.effectT
      (exampleP12Params.hypoDoseOAR 0.961 ⌈exampleP12Params.«λ0» 0.961⌉₊) <
      (⌊exampleP12Params.«λ0» 0.961⌋₊ : ℝ) * exampleP12Params.φT exampleP12Params.dMax := by
    rw [hfl_lam, hcl_lam, hhypo]; refine lt_trans heff_lt ?_
    rw [LQParams.φT_def, LQParams.φT_def, LQParams.φT_def, exampleP12Params_def]; norm_num
  have huniq := «isUniqueSolP1_floor_λ0_of_lt» hp hdMin_pos (by rw [hρ]; norm_num) (by omega) hω
    (by rw [LQParams.φ0_def, exampleP12Params_def]; norm_num)
    (by rw [hfl_lam, LQParams.φ0_def, exampleP12Params_def]; norm_num) hlt
  have hdMax : exampleP12Params.dMax = 6 := by rw [exampleP12Params_def]
  rwa [hfl_lam, hdMax] at huniq

/-- Under `exampleP12Params` with OAR budget `0.971`, the `11`-fraction two-level boundary schedule
`(1, 6, \dots, 6)` at `\lceil \lambda_0 \rceil = 11` solves `(P_1)`. -/
theorem exampleP12_twoLevel_sol : exampleP12Params.IsSolP1 0.971 11 (twoLevelDose 1 6 11 1) := by
  have hp := exampleP12Params_wellPosed
  have hdMin_pos : 0 < exampleP12Params.dMin := by rw [exampleP12Params_def]; norm_num
  have hω : exampleP12Params.ωδ < 0 := by rw [LQParams.ωδ_def, exampleP12Params_def]; norm_num
  have hρ : exampleP12Params.ρ0 0.971 = 971 / 11 := by
    rw [LQParams.ρ0_def, LQParams.φ0_def, exampleP12Params_def]; norm_num
  have hlam : exampleP12Params.«λ0» 0.971 = 971 / 96 := by
    rw [LQParams.«λ0_def», LQParams.φ0_def, exampleP12Params_def]; norm_num
  have hfl_ρ : ⌊exampleP12Params.ρ0 0.971⌋₊ = 88 :=
    floor_eq_of_bounds (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 11) rfl (x := exampleP12Params.«λ0» 0.971) (n := 10)
    (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) with ⟨hfl_lam, hcl_lam, _, _⟩
  have hK : ((1 : ℕ) : ℝ) = exampleP12Params.ratioK0 0.971 11 := by
    rw [LQParams.ratioK0_def, LQParams.φ0_def, LQParams.φ0_def, exampleP12Params_def]; norm_num
  have hhypo := exampleP12Params.hypoDoseOAR_eq_twoLevelDose 0.971 11 hK
  have hcmp : (⌊exampleP12Params.«λ0» 0.971⌋₊ : ℝ) *
      exampleP12Params.φT exampleP12Params.dMax ≤
      exampleP12Params.effectT
        (exampleP12Params.hypoDoseOAR 0.971 ⌈exampleP12Params.«λ0» 0.971⌉₊) := by
    rw [hfl_lam, hcl_lam, hhypo, exampleP12Params.effectT_twoLevelDose (by decide),
      LQParams.φT_def, LQParams.φT_def, exampleP12Params_def]; norm_num
  have hsol := exampleP12Params.isSolP1_hypoDoseOAR_ceil_of_ωδ_neg hp hdMin_pos
    (by rw [hρ]; norm_num) (by omega) hω hcmp
  have hdMin : exampleP12Params.dMin = 1 := by rw [exampleP12Params_def]
  have hdMax : exampleP12Params.dMax = 6 := by rw [exampleP12Params_def]
  rwa [hcl_lam, hhypo, hdMin, hdMax] at hsol

end ClinicalBenchmarks

/-! ### Section 4: Counterexamples for statement discrepancies -/

section ErrataCounterexamples

/-- In the balanced regime `\omega_\delta = 0` with `d_{\min} > 0`, `\rho_0 \ge 2`, and
`\lambda_0 < N \le \rho_0`, there exist feasible schedules for `(P_1^N)` with strictly inactive OAR
constraint that fail to solve `(P_1^N)`. -/
theorem erratum_prop1_iii_counterexample :
    ∃ (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ),
      p.WellPosed ∧ 0 < p.dMin ∧ 0 < γOAR ∧ 2 ≤ p.ρ0 γOAR ∧ p.«λ0» γOAR < N ∧
        (N : ℝ) ≤ p.ρ0 γOAR ∧ p.ωδ = 0 ∧ p.IsFeasibleP1N γOAR d ∧ ¬ p.IsSolP1N γOAR d := by
  let p : LQParams := ⟨1, 1, 1, 1, 1, 1, 3⟩
  have hp : p.WellPosed := by rw [LQParams.wellPosed_iff]; dsimp [p]; norm_num
  refine ⟨p, 6, 2, fun _ ↦ 1, hp, by dsimp [p]; norm_num, by norm_num,
    by rw [LQParams.ρ0_def, LQParams.φ0_def]; dsimp [p]; norm_num,
    by rw [LQParams.«λ0_def», LQParams.φ0_def]; dsimp [p]; norm_num,
    by rw [LQParams.ρ0_def, LQParams.φ0_def]; dsimp [p]; norm_num,
    by rw [LQParams.ωδ_def]; dsimp [p]; norm_num, ?_, ?_⟩
  · rw [LQParams.isFeasibleP1N_iff, LQParams.effectOAR_const, LQParams.φ0_def,
      LQParams.isBoxFeasible_iff]; dsimp [p]; norm_num
  · intro hsol
    have hEq := p.effectOAR_eq_of_isSolP1N hp (by rw [LQParams.φ0_def]; dsimp [p]; norm_num) hsol
    rw [LQParams.effectOAR_const, LQParams.φ0_def] at hEq; dsimp [p] at hEq; norm_num at hEq

/-- In the balanced regime `\omega_\delta = 0` with `d_{\min} > 0` and `\lambda_T \le N < \rho_T`,
there exist feasible schedules for `(P_2^N)` with strictly inactive tumor constraint that fail to
solve `(P_2^N)`. -/
theorem erratum_prop2_iii_counterexample :
    ∃ (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ),
      p.WellPosed ∧ 0 < p.dMin ∧ 0 < γT ∧ p.«λT» γT ≤ N ∧ (N : ℝ) < p.ρT γT ∧ p.ωδ = 0 ∧
        p.IsFeasibleP2N γT d ∧ ¬ p.IsSolP2N γT d := by
  let p : LQParams := ⟨1, 1, 1, 1, 1, 1, 3⟩
  have hp : p.WellPosed := by rw [LQParams.wellPosed_iff]; dsimp [p]; norm_num
  refine ⟨p, 6, 2, fun _ ↦ 3, hp, by dsimp [p]; norm_num, by norm_num,
    by rw [LQParams.«λT_def», LQParams.φT_def]; dsimp [p]; norm_num,
    by rw [LQParams.ρT_def, LQParams.φT_def]; dsimp [p]; norm_num,
    by rw [LQParams.ωδ_def]; dsimp [p]; norm_num, ?_, ?_⟩
  · rw [LQParams.isFeasibleP2N_iff, LQParams.effectT_const, LQParams.φT_def,
      LQParams.isBoxFeasible_iff]; dsimp [p]; norm_num
  · intro hsol
    have hEq := p.effectT_eq_of_isSolP2N hp (by rw [LQParams.φT_def]; dsimp [p]; norm_num) hsol
    rw [LQParams.effectT_const, LQParams.φT_def] at hEq; dsimp [p] at hEq; norm_num at hEq

/-- When `\omega_\delta < 0`, `\rho_0 \ge 2`, `\lfloor \lambda_0 \rfloor < \lfloor \rho_0 \rfloor`,
and `\gamma_{\mathrm{OAR}} < \varphi_0(d_{\max})`, the unguarded candidate
`(\lfloor \lambda_0 \rfloor, (d_{\max}, \dots, d_{\max}))` can achieve strictly greater tumor
effect than `hypoDoseOAR` at `\lceil \lambda_0 \rceil` while being infeasible for `(P_1)`. -/
theorem erratum_table1_candidate2_infeasible :
    ∃ (p : LQParams) (γOAR : ℝ),
      p.WellPosed ∧ 0 < p.dMin ∧ 0 < γOAR ∧ 2 ≤ p.ρ0 γOAR ∧
        ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊ ∧ p.ωδ < 0 ∧
        p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) <
          p.effectT (fun _ : Fin ⌊p.«λ0» γOAR⌋₊ ↦ p.dMax) ∧
        ¬ p.IsFeasibleP1 γOAR ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) := by
  let p : LQParams := ⟨1, 1, 2, 1, 1, 1, 4⟩
  have hp : p.WellPosed := by rw [LQParams.wellPosed_iff]; dsimp [p]; norm_num
  have hρ : p.ρ0 6 = ((2 : ℕ) : ℝ) := by rw [LQParams.ρ0_def, LQParams.φ0_def]; dsimp [p]; norm_num
  have hlam : p.«λ0» 6 = 1 := by rw [LQParams.«λ0_def», LQParams.φ0_def]; dsimp [p]; norm_num
  have hfl_lam : ⌊p.«λ0» 6⌋₊ = 1 := by rw [hlam, Nat.floor_one]
  have hcl_lam : ⌈p.«λ0» 6⌉₊ = 1 := by rw [hlam, Nat.ceil_one]
  have hfl_ρ : ⌊p.ρ0 6⌋₊ = 2 := by rw [hρ, Nat.floor_natCast]
  refine ⟨p, 6, hp, by dsimp [p]; norm_num, by norm_num, by rw [hρ]; norm_num, by omega,
    by rw [LQParams.ωδ_def]; dsimp [p]; norm_num, ?_, ?_⟩
  · rw [hfl_lam, hcl_lam, LQParams.effectT_const, LQParams.effectT_eq_sum_φT, Fin.sum_univ_one]
    have hmin1 : ((1 : ℕ) : ℝ) * p.φ0 p.dMin ≤ 6 := by rw [LQParams.φ0_def]; dsimp [p]; norm_num
    have hmax1 : 6 ≤ ((1 : ℕ) : ℝ) * p.φ0 p.dMax := by rw [LQParams.φ0_def]; dsimp [p]; norm_num
    have heff := p.effectOAR_hypoDoseOAR hp hmin1 hmax1
    rw [LQParams.effectOAR_eq_sum_φ0, Fin.sum_univ_one] at heff
    have hbox := (p.isBoxFeasible_iff _).mp (p.isBoxFeasible_hypoDoseOAR hp hmin1 hmax1) 0
    have hr_nn : 0 ≤ p.hypoDoseOAR 6 1 0 := le_trans hp.dMin_nonneg hbox.1
    have hφ0_lt : p.φ0 (p.hypoDoseOAR 6 1 0) < p.φ0 p.dMax := by
      rw [heff, LQParams.φ0_def]; dsimp [p]; norm_num
    simpa using (p.φT_lt_φT hp hr_nn hp.dMax_pos.le).mpr
      ((p.φ0_lt_φ0 hp hr_nn hp.dMax_pos.le).mp hφ0_lt)
  · rw [hfl_lam, LQParams.isFeasibleP1_iff, LQParams.isFeasibleP1N_iff, LQParams.effectOAR_const,
      LQParams.φ0_def]; dsimp [p]; norm_num

/-- When `\rho_T > 1`, `\rho_T \notin \mathbb{N}`, and
`\lceil \lambda_T \rceil = \lfloor \rho_T \rfloor`, the schedule
`(\lceil \rho_T \rceil, (d_{\min}, \dots, d_{\min}))` need not solve `(P_2)`. -/
theorem erratum_remark5d_table2_counterexample :
    ∃ (p : LQParams) (γT : ℝ),
      p.WellPosed ∧ 0 < p.dMin ∧ 0 < γT ∧ 1 < p.ρT γT ∧
        ⌈p.«λT» γT⌉₊ = ⌊p.ρT γT⌋₊ ∧ ¬ p.IsSolP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) := by
  let p : LQParams := ⟨1, 1, 2, 1, 1, 1, 3 / 2⟩
  have hp : p.WellPosed := by rw [LQParams.wellPosed_iff]; dsimp [p]; norm_num
  have hρ : p.ρT (45 / 8) = 45 / 16 := by
    rw [LQParams.ρT_def, LQParams.φT_def]; dsimp [p]; norm_num
  have hlam : p.«λT» (45 / 8) = 3 / 2 := by
    rw [LQParams.«λT_def», LQParams.φT_def]; dsimp [p]; norm_num
  rcases floor_ceil_not_nat_of_Ioo (m := 3) rfl (x := p.ρT (45 / 8)) (n := 2)
    (by rw [hρ]; norm_num) (by rw [hρ]; norm_num) with ⟨hfl_ρ, hcl_ρ, _, _⟩
  have hcl_lam : ⌈p.«λT» (45 / 8)⌉₊ = 2 :=
    ceil_eq_of_bounds rfl (n := 1) (by rw [hlam]; norm_num) (by rw [hlam]; norm_num)
  refine ⟨p, 45 / 8, hp, by dsimp [p]; norm_num, by norm_num, by rw [hρ]; norm_num, by omega, ?_⟩
  rw [hcl_ρ]; intro hsol
  have hfeas2 : p.IsFeasibleP2 (45 / 8) 2 (fun _ ↦ 5 / 4) := by
    rw [LQParams.isFeasibleP2_iff, LQParams.isFeasibleP2N_iff, LQParams.effectT_const,
      LQParams.φT_def, LQParams.isBoxFeasible_iff]; dsimp [p]; norm_num
  have hle := ((p.isSolP2_iff (45 / 8) 3 _).mp hsol).2 2 (fun _ ↦ 5 / 4) hfeas2
  rw [LQParams.effectOAR_const, LQParams.effectOAR_const, LQParams.φ0_def, LQParams.φ0_def] at hle
  dsimp [p] at hle; norm_num at hle

/-- Shared tumor-threshold evaluation for `⟨4, 1, α0, 4, 1, 1, 6⟩` at `\gamma_T = 315 / 16`. -/
private lemma hyper_tie_tumor_setup {p : LQParams} {α0 : ℝ}
    (hp_def : p = ⟨4, 1, α0, 4, 1, 1, 6⟩) (hα0 : 0 < α0) :
    p.WellPosed ∧ 0 < p.dMin ∧ ⌈p.«λT» (315 / 16)⌉₊ = 1 ∧ ⌊p.ρT (315 / 16)⌋₊ = 3 ∧
      ⌈p.ρT (315 / 16)⌉₊ = 4 ∧ (¬ ∃ m : ℕ, p.ρT (315 / 16) = m) ∧
      p.equalDoseT (315 / 16) 3 = 5 / 4 := by
  have hp : p.WellPosed := by
    rw [LQParams.wellPosed_iff, hp_def]
    exact ⟨by norm_num, by norm_num, hα0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  have hρ : p.ρT (315 / 16) = 63 / 16 := by rw [LQParams.ρT_def, LQParams.φT_def, hp_def]; norm_num
  have hlam : p.«λT» (315 / 16) = 1 := by rw [LQParams.«λT_def», LQParams.φT_def, hp_def]; norm_num
  rcases floor_ceil_not_nat_of_Ioo (m := 4) rfl (x := p.ρT (315 / 16)) (n := 3)
    (by rw [hρ]; norm_num) (by rw [hρ]; norm_num) with ⟨hfl_ρ, hcl_ρ, _, hnotNat⟩
  have heq_dose : p.equalDoseT (315 / 16) 3 = 5 / 4 := by
    rw [p.equalDoseT_eq_quadRootT (315 / 16) (by decide)]
    exact (p.quadRootT_eq_of_φT_eq hp (by norm_num)
      (by rw [LQParams.φT_def, hp_def]; norm_num)).symm
  exact ⟨hp, by rw [hp_def]; norm_num, by rw [hlam, Nat.ceil_one], hfl_ρ, hcl_ρ, hnotNat, heq_dose⟩

/-- In the hyperfractionated regime `\omega_\delta > 0` with `\rho_T \notin \mathbb{N}` and
`\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`, the two candidates at `\lceil \rho_T \rceil`
and `\lfloor \rho_T \rfloor` can tie in OAR effect, so both solve `(P_2)` and no unique solution
exists. -/
theorem erratum_thm12b_nonunique_counterexample :
    ∃ (p : LQParams) (γT : ℝ),
      p.WellPosed ∧ 0 < p.dMin ∧ 0 < γT ∧ ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊ ∧ 0 < p.ωδ ∧
        (¬ ∃ m : ℕ, p.ρT γT = m) ∧ p.IsSolP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) ∧
        p.IsSolP2 γT ⌊p.ρT γT⌋₊ (fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊) ∧
        ¬ ∃ (N : ℕ) (d : Fin N → ℝ), p.IsUniqueSolP2 γT N d := by
  let p : LQParams := ⟨4, 1, 11, 4, 1, 1, 6⟩
  rcases hyper_tie_tumor_setup (p := p) rfl (by norm_num) with
    ⟨hp, hdMin_pos, hcl_lam, hfl_ρ, hcl_ρ, hnotNat, heq_dose⟩
  have hω : 0 < p.ωδ := by rw [LQParams.ωδ_def]; dsimp [p]; norm_num
  have htie : (⌈p.ρT (315 / 16)⌉₊ : ℝ) * p.φ0 p.dMin =
      (⌊p.ρT (315 / 16)⌋₊ : ℝ) * p.φ0 (p.equalDoseT (315 / 16) ⌊p.ρT (315 / 16)⌋₊) := by
    rw [hcl_ρ, hfl_ρ, heq_dose, LQParams.φ0_def, LQParams.φ0_def]; dsimp [p]; norm_num
  have hsol_cl := (p.isSolP2_ceil_ρT_iff_of_ωδ_pos hp hdMin_pos (by omega) hω hnotNat).mpr htie.le
  have hsol_fl := (p.isSolP2_floor_ρT_iff_of_ωδ_pos hp hdMin_pos (by omega) hω hnotNat).mpr htie.ge
  refine ⟨p, 315 / 16, hp, hdMin_pos, by norm_num, by omega, hω, hnotNat, hsol_cl, hsol_fl, ?_⟩
  rintro ⟨N, d, huniq⟩
  have h1 := (Sigma.mk.inj (((p.isUniqueSolP2_iff (315 / 16) N d).mp huniq).2 _ _ hsol_cl)).1
  have h2 := (Sigma.mk.inj (((p.isUniqueSolP2_iff (315 / 16) N d).mp huniq).2 _ _ hsol_fl)).1
  omega

/-- Shared OAR-schedule setup for `⟨αT, 1, 10, 1, 1, 2, 4⟩` at `\gamma_{\mathrm{OAR}} = 119`. -/
private lemma hypo_tie_oar_setup {p : LQParams} {αT : ℝ}
    (hp_def : p = ⟨αT, 1, 10, 1, 1, 2, 4⟩) (hαT : 0 < αT) (hαT10 : αT < 10) :
    p.WellPosed ∧ 0 < p.dMin ∧ 2 ≤ p.ρ0 119 ∧ ⌊p.ρ0 119⌋₊ = 4 ∧ ⌊p.«λ0» 119⌋₊ = 2 ∧
      ⌈p.«λ0» 119⌉₊ = 3 ∧ p.ωδ < 0 ∧ p.φ0 p.dMax ≤ 119 ∧
      p.hypoDoseOAR 119 3 = threeLevelDose 2 3 4 3 1 := by
  have hp : p.WellPosed := by
    rw [LQParams.wellPosed_iff, hp_def]
    exact ⟨hαT, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  have hρ : p.ρ0 119 = 119 / 24 := by rw [LQParams.ρ0_def, LQParams.φ0_def, hp_def]; norm_num
  have hlam : p.«λ0» 119 = 119 / 56 := by rw [LQParams.«λ0_def», LQParams.φ0_def, hp_def]; norm_num
  have hfl_ρ : ⌊p.ρ0 119⌋₊ = 4 :=
    floor_eq_of_bounds (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 3) rfl (x := p.«λ0» 119) (n := 2)
    (by rw [hlam]; norm_num) (by rw [hlam]; norm_num) with ⟨hfl_lam, hcl_lam, _, _⟩
  have hrat : p.ratioK0 119 3 = 49 / 32 := by
    rw [LQParams.ratioK0_def, LQParams.φ0_def, LQParams.φ0_def, hp_def]; norm_num
  rcases hypoDoseOAR_threeLevel_of_ratio_Ioo p 119 3 1
    (by rw [hrat]; norm_num) (by rw [hrat]; norm_num) with ⟨_, hfl_K, hhypo⟩
  have hdStar : p.dStarOAR 119 3 = 3 := by
    rw [LQParams.dStarOAR_def, hfl_K]
    have hrhs : 119 - (1 : ℕ) * p.φ0 p.dMin - (3 - 1 - 1 : ℕ) * p.φ0 p.dMax = 39 := by
      rw [LQParams.φ0_def, LQParams.φ0_def, hp_def]; norm_num
    rw [hrhs]
    exact (p.quadRootOAR_eq_of_φ0_eq hp (by norm_num)
      (by rw [LQParams.φ0_def, hp_def]; norm_num)).symm
  refine ⟨hp, by rw [hp_def]; norm_num, by rw [hρ]; norm_num, hfl_ρ, hfl_lam, hcl_lam,
    by rw [LQParams.ωδ_def, hp_def]; dsimp only; linarith,
    by rw [LQParams.φ0_def, hp_def]; norm_num, ?_⟩
  have hdMin : p.dMin = 2 := by rw [hp_def]
  have hdMax : p.dMax = 4 := by rw [hp_def]
  rw [hhypo, hdStar, hdMin, hdMax]

/-- Within the hypofractionated regime `\omega_\delta < 0`, varying `\alpha_T` while holding all
other parameters and `\gamma_{\mathrm{OAR}}` fixed can shift the optimal fraction count of `(P_1)`
from `\lfloor \lambda_0 \rfloor` to `\lceil \lambda_0 \rceil`. -/
theorem erratum_cor1_αT_dependence :
    ∃ (p₁ p₂ : LQParams) (γOAR : ℝ),
      p₁.WellPosed ∧ p₂.WellPosed ∧ 0 < p₁.dMin ∧ 0 < γOAR ∧
        p₁.βT = p₂.βT ∧ p₁.α0 = p₂.α0 ∧ p₁.β0 = p₂.β0 ∧ p₁.δ = p₂.δ ∧
        p₁.dMin = p₂.dMin ∧ p₁.dMax = p₂.dMax ∧
        2 ≤ p₁.ρ0 γOAR ∧ 2 ≤ p₂.ρ0 γOAR ∧ p₁.ωδ < 0 ∧ p₂.ωδ < 0 ∧
        (∀ N d, p₁.IsSolP1 γOAR N d → N = 2) ∧ (∀ N d, p₂.IsSolP1 γOAR N d → N = 3) := by
  let p₁ : LQParams := ⟨2, 1, 10, 1, 1, 2, 4⟩
  let p₂ : LQParams := ⟨4, 1, 10, 1, 1, 2, 4⟩
  rcases hypo_tie_oar_setup (p := p₁) rfl (by norm_num) (by norm_num) with
    ⟨hp₁, hd₁, hρ₁, hfl_ρ₁, hfl_lam₁, hcl_lam₁, hω₁, hγ₁, hhypo₁⟩
  rcases hypo_tie_oar_setup (p := p₂) rfl (by norm_num) (by norm_num) with
    ⟨hp₂, hd₂, hρ₂, hfl_ρ₂, hfl_lam₂, hcl_lam₂, hω₂, hγ₂, hhypo₂⟩
  refine ⟨p₁, p₂, 119, hp₁, hp₂, hd₁, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl, hρ₁, hρ₂, hω₁,
    hω₂, ?_, ?_⟩
  · intro N d hsol
    refine («eq_floor_λ0_of_isSolP1_of_lt» hp₁ hd₁ hρ₁ (by omega) hω₁ hγ₁ ?_ hsol).trans hfl_lam₁
    rw [hfl_lam₁, hcl_lam₁, hhypo₁]
    change p₁.effectT (threeLevelDose p₁.dMin 3 p₁.dMax 3 1) < (2 : ℝ) * p₁.φT p₁.dMax
    rw [p₁.effectT_threeLevelDose 3 (by decide), LQParams.φT_def, LQParams.φT_def,
      LQParams.φT_def]; dsimp [p₁]; norm_num
  · intro N d hsol
    refine («eq_ceil_λ0_of_isSolP1_of_gt» hp₂ hd₂ hρ₂ (by omega) hω₂ hγ₂ ?_ hsol).trans hcl_lam₂
    rw [hfl_lam₂, hcl_lam₂, hhypo₂]
    change (2 : ℝ) * p₂.φT p₂.dMax < p₂.effectT (threeLevelDose p₂.dMin 3 p₂.dMax 3 1)
    rw [p₂.effectT_threeLevelDose 3 (by decide), LQParams.φT_def, LQParams.φT_def,
      LQParams.φT_def]; dsimp [p₂]; norm_num

/-- Within the hypofractionated regime `\omega_\delta < 0`, varying `d_{\min}` while holding all
other parameters and `\gamma_{\mathrm{OAR}}` fixed can shift the optimal fraction count of `(P_1)`
from `\lceil \lambda_0 \rceil` to `\lfloor \lambda_0 \rfloor`. -/
theorem erratum_cor1_dMin_dependence :
    ∃ (p₁ p₂ : LQParams) (γOAR : ℝ),
      p₁.WellPosed ∧ p₂.WellPosed ∧ 0 < p₁.dMin ∧ 0 < p₂.dMin ∧ 0 < γOAR ∧
        p₁.αT = p₂.αT ∧ p₁.βT = p₂.βT ∧ p₁.α0 = p₂.α0 ∧ p₁.β0 = p₂.β0 ∧
        p₁.δ = p₂.δ ∧ p₁.dMax = p₂.dMax ∧
        2 ≤ p₁.ρ0 γOAR ∧ 2 ≤ p₂.ρ0 γOAR ∧ p₁.ωδ < 0 ∧ p₂.ωδ < 0 ∧
        (∀ N d, p₁.IsSolP1 γOAR N d → N = 3) ∧ (∀ N d, p₂.IsSolP1 γOAR N d → N = 2) := by
  let p₁ : LQParams := ⟨7 / 2, 1, 10, 1, 1, 2, 4⟩
  let p₂ : LQParams := ⟨7 / 2, 1, 10, 1, 1, 3, 4⟩
  rcases hypo_tie_oar_setup (p := p₁) rfl (by norm_num) (by norm_num) with
    ⟨hp₁, hd₁, hρ₁, hfl_ρ₁, hfl_lam₁, hcl_lam₁, hω₁, hγ₁, hhypo₁⟩
  have hp₂ : p₂.WellPosed := by rw [LQParams.wellPosed_iff]; dsimp [p₂]; norm_num
  have hρ₂ : p₂.ρ0 119 = 119 / 39 := by rw [LQParams.ρ0_def, LQParams.φ0_def]; dsimp [p₂]; norm_num
  have hlam₂ : p₂.«λ0» 119 = 119 / 56 := by
    rw [LQParams.«λ0_def», LQParams.φ0_def]; dsimp [p₂]; norm_num
  have hfl_ρ₂ : ⌊p₂.ρ0 119⌋₊ = 3 :=
    floor_eq_of_bounds (by rw [hρ₂]; norm_num) (by rw [hρ₂]; norm_num)
  rcases floor_ceil_not_nat_of_Ioo (m := 3) rfl (x := p₂.«λ0» 119) (n := 2)
    (by rw [hlam₂]; norm_num) (by rw [hlam₂]; norm_num) with ⟨hfl_lam₂, hcl_lam₂, _, _⟩
  have hω₂ : p₂.ωδ < 0 := by rw [LQParams.ωδ_def]; dsimp [p₂]; norm_num
  refine ⟨p₁, p₂, 119, hp₁, hp₂, hd₁, by dsimp [p₂]; norm_num, by norm_num, rfl, rfl, rfl, rfl,
    rfl, rfl, hρ₁, by rw [hρ₂]; norm_num, hω₁, hω₂, ?_, ?_⟩
  · intro N d hsol
    refine («eq_ceil_λ0_of_isSolP1_of_gt» hp₁ hd₁ hρ₁ (by omega) hω₁ hγ₁ ?_ hsol).trans hcl_lam₁
    rw [hfl_lam₁, hcl_lam₁, hhypo₁]
    change (2 : ℝ) * p₁.φT p₁.dMax < p₁.effectT (threeLevelDose p₁.dMin 3 p₁.dMax 3 1)
    rw [p₁.effectT_threeLevelDose 3 (by decide), LQParams.φT_def, LQParams.φT_def,
      LQParams.φT_def]; dsimp [p₁]; norm_num
  · intro N d hsol
    have hrat : p₂.ratioK0 119 3 = 49 / 17 := by
      rw [LQParams.ratioK0_def, LQParams.φ0_def, LQParams.φ0_def]; dsimp [p₂]; norm_num
    rcases hypoDoseOAR_threeLevel_of_ratio_Ioo p₂ 119 3 2
      (by rw [hrat]; norm_num) (by rw [hrat]; norm_num) with ⟨hnot, hfl_K, hhypo₂⟩
    have heff_lt := effectT_threeLevel_lt_of_lt_φ0 hp₂ (q := 25 / 8) (by decide)
      (by rw [LQParams.φ0_def]; dsimp [p₂]; norm_num)
      (by rw [LQParams.φ0_def]; dsimp [p₂]; norm_num) hnot hfl_K (by norm_num)
      (by rw [LQParams.φ0_def, LQParams.φ0_def, LQParams.φ0_def]; dsimp [p₂]; norm_num)
    refine («eq_floor_λ0_of_isSolP1_of_lt» hp₂ (by dsimp [p₂]; norm_num)
      (by rw [hρ₂]; norm_num) (by omega) hω₂
      (by rw [LQParams.φ0_def]; dsimp [p₂]; norm_num) ?_ hsol).trans hfl_lam₂
    rw [hfl_lam₂, hcl_lam₂, hhypo₂]; refine lt_trans heff_lt ?_
    rw [LQParams.φT_def, LQParams.φT_def, LQParams.φT_def]; dsimp [p₂]; norm_num

/-- Within the hyperfractionated regime `\omega_\delta > 0`, varying `\alpha_0` while holding all
other parameters and `\gamma_T` fixed can shift the optimal fraction count of `(P_2)` from
`\lceil \rho_T \rceil` to `\lfloor \rho_T \rfloor`. -/
theorem erratum_cor2_α0_dependence :
    ∃ (p₁ p₂ : LQParams) (γT : ℝ),
      p₁.WellPosed ∧ p₂.WellPosed ∧ 0 < p₁.dMin ∧ 0 < γT ∧
        p₁.αT = p₂.αT ∧ p₁.βT = p₂.βT ∧ p₁.β0 = p₂.β0 ∧ p₁.δ = p₂.δ ∧
        p₁.dMin = p₂.dMin ∧ p₁.dMax = p₂.dMax ∧ 0 < p₁.ωδ ∧ 0 < p₂.ωδ ∧
        (∀ N d, p₁.IsSolP2 γT N d → N = 4) ∧ (∀ N d, p₂.IsSolP2 γT N d → N = 3) := by
  let p₁ : LQParams := ⟨4, 1, 10, 4, 1, 1, 6⟩
  let p₂ : LQParams := ⟨4, 1, 12, 4, 1, 1, 6⟩
  rcases hyper_tie_tumor_setup (p := p₁) rfl (by norm_num) with
    ⟨hp₁, hd₁, hcl_lam₁, hfl_ρ₁, hcl_ρ₁, hnot₁, heq₁⟩
  rcases hyper_tie_tumor_setup (p := p₂) rfl (by norm_num) with
    ⟨hp₂, hd₂, hcl_lam₂, hfl_ρ₂, hcl_ρ₂, hnot₂, heq₂⟩
  have hω₁ : 0 < p₁.ωδ := by rw [LQParams.ωδ_def]; dsimp [p₁]; norm_num
  have hω₂ : 0 < p₂.ωδ := by rw [LQParams.ωδ_def]; dsimp [p₂]; norm_num
  have huniq₁ := isUniqueSolP2_ceil_of_lt hp₁ hd₁ (by omega) hω₁ hnot₁
    (by rw [hcl_ρ₁, hfl_ρ₁, heq₁, LQParams.φ0_def, LQParams.φ0_def]; dsimp [p₁]; norm_num)
  have huniq₂ := isUniqueSolP2_floor_of_lt hp₂ hd₂ (by omega) hω₂ hnot₂
    (by rw [hcl_ρ₂, hfl_ρ₂, heq₂, LQParams.φ0_def, LQParams.φ0_def]; dsimp [p₂]; norm_num)
  refine ⟨p₁, p₂, 315 / 16, hp₁, hp₂, hd₁, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl, hω₁, hω₂,
    ?_, ?_⟩
  · intro N d hsol
    exact (Sigma.mk.inj (((p₁.isUniqueSolP2_iff (315 / 16) _ _).mp huniq₁).2 N d hsol)).1.trans
      hcl_ρ₁
  · intro N d hsol
    exact (Sigma.mk.inj (((p₂.isUniqueSolP2_iff (315 / 16) _ _).mp huniq₂).2 N d hsol)).1.trans
      hfl_ρ₂

end ErrataCounterexamples

end Papers.arxiv_2102_08237
