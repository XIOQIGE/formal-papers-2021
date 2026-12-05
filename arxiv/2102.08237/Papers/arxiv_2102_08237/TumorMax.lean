module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.DoseMono
import Mathlib.Tactic.Positivity

/-!
# Variable-Fraction-Count Tumor Effect Maximization `(P_1)`

This module establishes the existence theory, regime classification, and closed-form analytical
solutions for the variable-fraction-count radiotherapy tumor maximization problem `(P_1)` subject to
organ-at-risk (OAR) sparing `E_{\mathrm{OAR}}(N, d) \le \gamma_{\mathrm{OAR}}` and per-fraction dose
bounds `d_{\min} \le d_i \le d_{\max}` with `d_{\min} > 0`.

## Main declarations

- `Papers.«arxiv-2102.08237».LQParams.le_ρ0_of_isFeasibleP1`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1N_of_isSolP1`,
  `Papers.«arxiv-2102.08237».LQParams.not_isFeasibleP1_of_ρ0_lt_one`,
  `Papers.«arxiv-2102.08237».LQParams.not_exists_isSolP1_of_ρ0_lt_one`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1_of_ρ0_lt_two`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1_of_ρ0_eq_one`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1_of_ρ0_mem_Ioo`,
  `Papers.«arxiv-2102.08237».LQParams.exists_isSolP1`:
  fraction-count upper bound `N \le \rho_0`, infeasibility when `\rho_0 < 1`, unique single-fraction
  solutions when `1 \le \rho_0 < 2`, and general solution existence when `\rho_0 \ge 1`.
- `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1_of_floor_λ0_eq_floor_ρ0`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_iff_of_ωδ_eq_zero`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_const_equalDoseOAR_of_ωδ_eq_zero`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP1_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.eq_floor_ρ0_of_isSolP1_of_ωδ_pos`:
  analytical solutions of `(P_1)` for `\rho_0 \ge 2` in the boundary-coincidence
  (`\lfloor \lambda_0 \rfloor = \lfloor \rho_0 \rfloor`), neutral (`\omega_\delta = 0`), and
  hyperfractionated (`\omega_\delta > 0`) regimes.
- `Papers.«arxiv-2102.08237».LQParams.isSolP1_hypoDoseOAR_one_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.eq_one_of_isSolP1_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_const_dMax_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_hypoDoseOAR_ceil_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_cases_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.mem_floor_or_ceil_λ0_of_isSolP1_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_iff_floor_λ0_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_iff_ceil_λ0_of_ωδ_neg`:
  analytical solutions and optimal fraction-count characterizations in the hypofractionated regime
  (`\omega_\delta < 0`).
- `Papers.«arxiv-2102.08237».LQParams.solveP1`,
  `Papers.«arxiv-2102.08237».LQParams.solveP1_def`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP1_solveP1`:
  closed-form algorithmic solver for `(P_1)` across all `\rho_0 \ge 1` and its correctness theorem.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`, Section `Smax`:
  Theorem `teo1`, Remark `R-1`(c), Theorem `TPROP2-`, Proposition `PPROP2`, Theorem `TPROP2`
  (equations `E500`, `E530`, `E550`), Theorem `TPROP3` (Appendix 1), Corollary `CO16` (fraction
  count formulas), and Table `solP1`.

## Formalization notes

- In Table `solP1` (`\omega_\delta < 0` row), the candidate schedule
  `(\lfloor \lambda_0 \rfloor, (d_{\max}, \dots, d_{\max}))` requires
  `\varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}` to be feasible for `(P_1)`: when
  `\gamma_{\mathrm{OAR}} < \varphi_0(d_{\max})`, `\lambda_0 = 1` and `(1, (d_{\max}))` violates the
  OAR constraint while achieving a larger tumor effect than the feasible optimum at
  `\lceil \lambda_0 \rceil = 1`. `solveP1` guards this candidate with
  `\varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}`.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators

namespace LQParams

/-! ### Private arithmetic and feasibility helpers -/

section PrivateHelpers

variable {p : LQParams}

private lemma mul_φ0_dMin_le_of_isFeasibleP1N (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    {d : Fin N → ℝ} (hfeas : p.IsFeasibleP1N γOAR d) :
    (N : ℝ) * p.φ0 p.dMin ≤ γOAR := by
  rcases (p.isFeasibleP1N_iff γOAR d).mp hfeas with ⟨hOAR, hBox⟩
  have hBox' := (p.isBoxFeasible_iff d).mp hBox
  have hle : (N : ℝ) * p.φ0 p.dMin ≤ p.effectOAR d := by
    rw [← p.effectOAR_const N p.dMin, p.effectOAR_eq_sum_φ0, p.effectOAR_eq_sum_φ0]
    exact Finset.sum_le_sum fun i _ ↦
      (φ0_le_φ0 hp hp.dMin_nonneg (le_trans hp.dMin_nonneg (hBox' i).1)).mpr (hBox' i).1
  exact le_trans hle hOAR

private lemma mul_φ0_dMin_le_iff_le_ρ0 (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    {N : ℕ} :
    (N : ℝ) * p.φ0 p.dMin ≤ γOAR ↔ (N : ℝ) ≤ p.ρ0 γOAR := by
  rw [ρ0_def, le_div_iff₀ (φ0_dMin_pos hp hdMin)]

private lemma γOAR_pos_of_one_le_ρ0 (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 1 ≤ p.ρ0 γOAR) :
    0 < γOAR := by
  have hmin : 0 < p.φ0 p.dMin := φ0_dMin_pos hp hdMin
  rw [ρ0_def, le_div_iff₀ hmin] at hρ
  linarith

private lemma effectT_le_mul_φT_dMax_of_isFeasibleP1N (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    {d : Fin N → ℝ} (hfeas : p.IsFeasibleP1N γOAR d) :
    p.effectT d ≤ (N : ℝ) * p.φT p.dMax := by
  have hBox := (p.isBoxFeasible_iff d).mp ((p.isFeasibleP1N_iff γOAR d).mp hfeas).2
  rw [← p.effectT_const N p.dMax, p.effectT_eq_sum_φT, p.effectT_eq_sum_φT]
  exact Finset.sum_le_sum fun i _ ↦
    (φT_le_φT hp (le_trans hp.dMin_nonneg (hBox i).1) hp.dMax_pos.le).mpr (hBox i).2

private lemma isFeasibleP1_const_dMax (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ} (hN : 0 < N)
    (hmax : (N : ℝ) * p.φ0 p.dMax ≤ γOAR) :
    p.IsFeasibleP1 γOAR N (fun _ ↦ p.dMax) := by
  rw [p.isFeasibleP1_iff, p.isFeasibleP1N_iff, p.effectOAR_const, p.isBoxFeasible_iff]
  exact ⟨hN, hmax, fun _ ↦ ⟨hp.dMin_le_dMax, le_rfl⟩⟩

/-- Promotes a unique fixed-`N` solution to the unique variable-`N` solution whenever all other
feasible fraction counts achieve strictly smaller tumor effect. -/
private lemma isUniqueSolP1_of_isUniqueSolP1N {γOAR : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (hN : 0 < N) (huniqN : p.IsUniqueSolP1N γOAR d)
    (hstrict : ∀ (N' : ℕ) (d' : Fin N' → ℝ),
      p.IsFeasibleP1 γOAR N' d' → N' ≠ N → p.effectT d' < p.effectT d) :
    p.IsUniqueSolP1 γOAR N d := by
  rcases (p.isUniqueSolP1N_iff γOAR d).mp huniqN with ⟨hsolN, huniq_d⟩
  rcases (p.isSolP1N_iff γOAR d).mp hsolN with ⟨hfeasN, hmaxN⟩
  have hfeas : p.IsFeasibleP1 γOAR N d := (p.isFeasibleP1_iff γOAR N d).mpr ⟨hN, hfeasN⟩
  have hsol : p.IsSolP1 γOAR N d := by
    rw [p.isSolP1_iff]
    refine ⟨hfeas, fun N' d' hd' ↦ ?_⟩
    by_cases hEq : N' = N
    · subst hEq
      exact hmaxN d' ((p.isFeasibleP1_iff γOAR N' d').mp hd').2
    · exact (hstrict N' d' hd' hEq).le
  rw [p.isUniqueSolP1_iff]
  refine ⟨hsol, fun N' d' hsol' ↦ ?_⟩
  rcases (p.isSolP1_iff γOAR N' d').mp hsol' with ⟨hfeas', hmax'⟩
  have hEqN : N' = N := by
    by_contra hne
    have hlt := hstrict N' d' hfeas' hne
    have hge := hmax' N d hfeas
    linarith
  subst hEqN
  have hsolN' : p.IsSolP1N γOAR d' := by
    rw [p.isSolP1N_iff]
    exact ⟨((p.isFeasibleP1_iff γOAR N' d').mp hfeas').2, fun x hx ↦
      hmax' N' x ((p.isFeasibleP1_iff γOAR N' x).mpr ⟨hN, hx⟩)⟩
  exact congrArg (Sigma.mk N') (huniq_d d' hsolN')

private lemma «λ0_lt_floor_ρ0» {γOAR : ℝ} (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) :
    p.«λ0» γOAR < (⌊p.ρ0 γOAR⌋₊ : ℝ) := by
  have h1 : p.«λ0» γOAR < ((⌊p.«λ0» γOAR⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h2 : ((⌊p.«λ0» γOAR⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊p.ρ0 γOAR⌋₊ : ℝ) := Nat.cast_le.mpr hfl
  exact lt_of_lt_of_le h1 h2

private lemma «ceil_λ0_le_floor_ρ0» {γOAR : ℝ} (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) :
    ⌈p.«λ0» γOAR⌉₊ ≤ ⌊p.ρ0 γOAR⌋₊ :=
  Nat.ceil_le.mpr («λ0_lt_floor_ρ0» hfl).le

private lemma «λ0_eq_one_of_lt_φ0_dMax» (hp : p.WellPosed) {γOAR : ℝ}
    (hγ : γOAR < p.φ0 p.dMax) :
    p.«λ0» γOAR = 1 := by
  rw [«λ0_def»]
  exact max_eq_left ((div_lt_one (φ0_dMax_pos hp)).mpr hγ).le

private lemma «λ0_eq_div_of_φ0_dMax_le» (hp : p.WellPosed) {γOAR : ℝ}
    (hγ : p.φ0 p.dMax ≤ γOAR) :
    p.«λ0» γOAR = γOAR / p.φ0 p.dMax := by
  rw [«λ0_def»]
  exact max_eq_right ((one_le_div (φ0_dMax_pos hp)).mpr hγ)

private lemma «γOAR_le_ceil_λ0_mul_φ0_dMax» (hp : p.WellPosed) (γOAR : ℝ) :
    γOAR ≤ (⌈p.«λ0» γOAR⌉₊ : ℝ) * p.φ0 p.dMax := by
  have hle : γOAR / p.φ0 p.dMax ≤ (⌈p.«λ0» γOAR⌉₊ : ℝ) :=
    le_trans (p.«div_le_λ0» γOAR) (Nat.le_ceil _)
  exact (div_le_iff₀ (φ0_dMax_pos hp)).mp hle

private lemma isSolP1N_hypoDoseOAR_of_ωδ_neg (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (hω : p.ωδ < 0) :
    p.IsSolP1N γOAR (p.hypoDoseOAR γOAR N) := by
  rcases eq_or_lt_of_le hmax with heq | hlt
  · have hK0 : ((0 : ℕ) : ℝ) = p.ratioK0 γOAR N := by
      rw [ratioK0_def, heq, sub_self, Nat.cast_zero, zero_div]
    have hconst : p.hypoDoseOAR γOAR N = fun _ ↦ p.dMax := by
      rw [p.hypoDoseOAR_eq_twoLevelDose γOAR N hK0]
      funext i
      rw [twoLevelDose_apply]
      simp
    rw [hconst]
    exact ((p.isUniqueSolP1N_iff γOAR _).mp (isUniqueSolP1N_const_dMax hp heq.ge)).1
  · exact (isSolP1N_iff_isSolP1NMinus hp hlt hω _).mpr (isSolP1NMinus_hypoDoseOAR hp hmin hmax)

private lemma effectT_hypoDoseOAR_lt_of_lt_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂)
    (hmin : (N₂ : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N₁ : ℝ) * p.φ0 p.dMax)
    (hω : p.ωδ < 0) :
    p.effectT (p.hypoDoseOAR γOAR N₂) < p.effectT (p.hypoDoseOAR γOAR N₁) := by
  have hmin₁ : (N₁ : ℝ) * p.φ0 p.dMin ≤ γOAR :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (φ0_nonneg hp hp.dMin_nonneg))
      hmin
  have hmax₂ : γOAR ≤ (N₂ : ℝ) * p.φ0 p.dMax :=
    le_trans hmax (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (φ0_dMax_pos hp).le)
  have heff₁ := effectOAR_hypoDoseOAR hp hmin₁ hmax
  have heff₂ := effectOAR_hypoDoseOAR hp hmin hmax₂
  have hsum_lt := sum_hypoDoseOAR_lt_of_lt hp hdMin hN₁ hlt hmin hmax
  have hc : p.βT * p.ωδ < 0 := mul_neg_of_pos_of_neg hp.βT_pos hω
  rw [effectT_eq_of_effectOAR_eq hp heff₁, effectT_eq_of_effectOAR_eq hp heff₂]
  nlinarith

end PrivateHelpers

/-! ### Feasibility bounds, existence, and small-`\rho_0` regimes -/

section ExistenceAndSmallRho0

variable {p : LQParams}

/-- Any feasible pair `(N, d)` for `(P_1)` satisfies `N \le \rho_0` whenever `d_{\min} > 0`. -/
theorem le_ρ0_of_isFeasibleP1 (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ} {N : ℕ}
    {d : Fin N → ℝ} (hfeas : p.IsFeasibleP1 γOAR N d) :
    (N : ℝ) ≤ p.ρ0 γOAR :=
  (mul_φ0_dMin_le_iff_le_ρ0 hp hdMin).mp
    (mul_φ0_dMin_le_of_isFeasibleP1N hp ((p.isFeasibleP1_iff γOAR N d).mp hfeas).2)

/-- Every variable-`N` optimal schedule `(N, d)` for `(P_1)` also solves the fixed-`N` subproblem
`(P_1^N)`. -/
theorem isSolP1N_of_isSolP1 {γOAR : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (hsol : p.IsSolP1 γOAR N d) :
    p.IsSolP1N γOAR d := by
  rcases (p.isSolP1_iff γOAR N d).mp hsol with ⟨hfeas, hmax⟩
  rcases (p.isFeasibleP1_iff γOAR N d).mp hfeas with ⟨hN, hfeasN⟩
  rw [p.isSolP1N_iff]
  exact ⟨hfeasN, fun d' hd' ↦ hmax N d' ((p.isFeasibleP1_iff γOAR N d').mpr ⟨hN, hd'⟩)⟩

/-- When `d_{\min} > 0` and `\rho_0 < 1`, no schedule `(N, d)` is feasible for `(P_1)`. -/
theorem not_isFeasibleP1_of_ρ0_lt_one (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : p.ρ0 γOAR < 1) (N : ℕ) (d : Fin N → ℝ) :
    ¬ p.IsFeasibleP1 γOAR N d := by
  intro hfeas
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((p.isFeasibleP1_iff γOAR N d).mp hfeas).1
  have hle := le_ρ0_of_isFeasibleP1 hp hdMin hfeas
  linarith

/-- When `d_{\min} > 0` and `\rho_0 < 1`, problem `(P_1)` admits no solution. -/
theorem not_exists_isSolP1_of_ρ0_lt_one (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : p.ρ0 γOAR < 1) :
    ¬ ∃ (N : ℕ) (d : Fin N → ℝ), p.IsSolP1 γOAR N d := by
  rintro ⟨N, d, hsol⟩
  exact not_isFeasibleP1_of_ρ0_lt_one hp hdMin hρ N d ((p.isSolP1_iff γOAR N d).mp hsol).1

/-- When `d_{\min} > 0` and `1 \le \rho_0 < 2`, the single-fraction schedule
`(1, \min(d_{\max}, \mathrm{quadRootOAR}(\gamma_{\mathrm{OAR}})))` is the unique solution of
`(P_1)`. -/
theorem isUniqueSolP1_of_ρ0_lt_two (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ1 : 1 ≤ p.ρ0 γOAR) (hρ2 : p.ρ0 γOAR < 2) :
    p.IsUniqueSolP1 γOAR 1 (fun _ ↦ min p.dMax (p.quadRootOAR γOAR)) := by
  refine isUniqueSolP1_of_isUniqueSolP1N Nat.zero_lt_one (isUniqueSolP1N_one hp hdMin hρ1) ?_
  intro N' d' hd' hne
  have hN'0 : 0 < N' := ((p.isFeasibleP1_iff γOAR N' d').mp hd').1
  have hN'2 : (N' : ℝ) < ((2 : ℕ) : ℝ) := by
    have hle := le_ρ0_of_isFeasibleP1 hp hdMin hd'
    push_cast
    linarith
  have hlt2 : N' < 2 := Nat.cast_lt.mp hN'2
  omega

/-- At the threshold `\rho_0 = 1` with `d_{\min} > 0`, the single minimum-dose fraction
`(1, d_{\min})` is the unique solution of `(P_1)`. -/
theorem isUniqueSolP1_of_ρ0_eq_one (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : p.ρ0 γOAR = 1) :
    p.IsUniqueSolP1 γOAR 1 (fun _ ↦ p.dMin) := by
  have hγ : γOAR = p.φ0 p.dMin := by
    have hmin := φ0_dMin_pos hp hdMin
    rw [ρ0_def, div_eq_iff hmin.ne'] at hρ
    linarith
  have hroot : p.quadRootOAR γOAR = p.dMin := by
    rw [hγ]
    exact (quadRootOAR_eq_of_φ0_eq hp hdMin.le rfl).symm
  have hmin_eq : min p.dMax (p.quadRootOAR γOAR) = p.dMin := by
    rw [hroot]
    exact min_eq_right hp.dMin_le_dMax
  simpa [hmin_eq] using isUniqueSolP1_of_ρ0_lt_two hp hdMin hρ.ge (by linarith)

/-- When `d_{\min} > 0` and `\rho_0 \in (1, 2)`, the single-fraction schedule
`(1, \min(d_{\max}, \mathrm{quadRootOAR}(\gamma_{\mathrm{OAR}})))` is the unique solution of
`(P_1)`. -/
theorem isUniqueSolP1_of_ρ0_mem_Ioo (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ1 : 1 < p.ρ0 γOAR) (hρ2 : p.ρ0 γOAR < 2) :
    p.IsUniqueSolP1 γOAR 1 (fun _ ↦ min p.dMax (p.quadRootOAR γOAR)) :=
  isUniqueSolP1_of_ρ0_lt_two hp hdMin hρ1.le hρ2

/-- Whenever `d_{\min} > 0` and `\rho_0 \ge 1`, problem `(P_1)` admits at least one optimal
schedule `(N, d)`. -/
theorem exists_isSolP1 (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 1 ≤ p.ρ0 γOAR) :
    ∃ (N : ℕ) (d : Fin N → ℝ), p.IsSolP1 γOAR N d := by
  classical
  let dCand : ∀ n : ℕ, Fin n → ℝ := fun n ↦
    if h : (n : ℝ) ≤ p.ρ0 γOAR then Classical.choose (exists_isSolP1N hp hdMin h)
    else fun _ ↦ p.dMin
  have hdCand : ∀ {n : ℕ} (h : (n : ℝ) ≤ p.ρ0 γOAR), p.IsSolP1N γOAR (dCand n) := by
    intro n h
    simp only [dCand, h, ↓reduceDIte]
    exact Classical.choose_spec (exists_isSolP1N hp hdMin h)
  have h1_fl : 1 ≤ ⌊p.ρ0 γOAR⌋₊ := Nat.le_floor (by exact_mod_cast hρ)
  set S : Finset ℕ := Finset.Icc 1 ⌊p.ρ0 γOAR⌋₊
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h1_fl⟩⟩
  rcases S.exists_max_image (fun n ↦ p.effectT (dCand n)) hS_ne with ⟨N, hN_mem, hN_max⟩
  rcases Finset.mem_Icc.mp hN_mem with ⟨hN1, hNfl⟩
  have hNρ : (N : ℝ) ≤ p.ρ0 γOAR :=
    le_trans (Nat.cast_le.mpr hNfl) (Nat.floor_le (le_trans zero_le_one hρ))
  have hsolN := hdCand hNρ
  refine ⟨N, dCand N, ?_⟩
  rw [p.isSolP1_iff]
  refine ⟨(p.isFeasibleP1_iff γOAR N (dCand N)).mpr ⟨by omega,
    ((p.isSolP1N_iff γOAR (dCand N)).mp hsolN).1⟩, fun N' d' hd' ↦ ?_⟩
  have hN'0 : 0 < N' := ((p.isFeasibleP1_iff γOAR N' d').mp hd').1
  have hN'ρ : (N' : ℝ) ≤ p.ρ0 γOAR := le_ρ0_of_isFeasibleP1 hp hdMin hd'
  have hN'_mem : N' ∈ S := Finset.mem_Icc.mpr ⟨hN'0, Nat.le_floor hN'ρ⟩
  have hle1 : p.effectT d' ≤ p.effectT (dCand N') :=
    ((p.isSolP1N_iff γOAR (dCand N')).mp (hdCand hN'ρ)).2 d'
      ((p.isFeasibleP1_iff γOAR N' d').mp hd').2
  exact le_trans hle1 (hN_max N' hN'_mem)

end ExistenceAndSmallRho0

/-! ### Analytical solutions of `(P_1)` for `\rho_0 \ge 2` -/

section LargeRho0

variable {p : LQParams}

/-- When `d_{\min} > 0`, `\rho_0 \ge 2`, and `\lfloor \lambda_0 \rfloor = \lfloor \rho_0 \rfloor`,
the constant maximum-dose schedule `(\lfloor \lambda_0 \rfloor, (d_{\max}, \dots, d_{\max}))` is
the unique solution of `(P_1)`. -/
theorem «isUniqueSolP1_of_floor_λ0_eq_floor_ρ0» (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ = ⌊p.ρ0 γOAR⌋₊) :
    p.IsUniqueSolP1 γOAR ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) := by
  set N₁ : ℕ := ⌊p.«λ0» γOAR⌋₊
  have h2_ρ : 2 ≤ ⌊p.ρ0 γOAR⌋₊ := Nat.le_floor (by exact_mod_cast hρ)
  have h2_N₁ : 2 ≤ N₁ := hfl ▸ h2_ρ
  have hlam_ge2 : (2 : ℝ) ≤ p.«λ0» γOAR :=
    le_trans (by exact_mod_cast h2_N₁) (Nat.floor_le (le_trans zero_le_one (p.«one_le_λ0» γOAR)))
  have hlam_eq : p.«λ0» γOAR = γOAR / p.φ0 p.dMax := by
    rw [«λ0_def»] at hlam_ge2 ⊢
    rcases le_total 1 (γOAR / p.φ0 p.dMax) with hle | hle
    · exact max_eq_right hle
    · rw [max_eq_left hle] at hlam_ge2
      linarith
  have hN₁_max : (N₁ : ℝ) * p.φ0 p.dMax ≤ γOAR := by
    have hle : (N₁ : ℝ) ≤ γOAR / p.φ0 p.dMax :=
      hlam_eq ▸ Nat.floor_le (le_trans zero_le_two hlam_ge2)
    exact (le_div_iff₀ (φ0_dMax_pos hp)).mp hle
  refine isUniqueSolP1_of_isUniqueSolP1N (by omega) (isUniqueSolP1N_const_dMax hp hN₁_max) ?_
  intro N' d' hd' hne
  have hN'_le_ρ : N' ≤ ⌊p.ρ0 γOAR⌋₊ := Nat.le_floor (le_ρ0_of_isFeasibleP1 hp hdMin hd')
  have hN'_lt : N' < N₁ := lt_of_le_of_ne (hfl.symm ▸ hN'_le_ρ) hne
  have hle_T := effectT_le_mul_φT_dMax_of_isFeasibleP1N hp
    ((p.isFeasibleP1_iff γOAR N' d').mp hd').2
  rw [p.effectT_const]
  exact lt_of_le_of_lt hle_T (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hN'_lt) (φT_dMax_pos hp))

private lemma isFeasibleP1_and_effectOAR_const_equalDoseOAR (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR) {N : ℕ} (hNlo : ⌈p.«λ0» γOAR⌉₊ ≤ N)
    (hNhi : N ≤ ⌊p.ρ0 γOAR⌋₊) :
    p.IsFeasibleP1 γOAR N (fun _ ↦ p.equalDoseOAR γOAR N) ∧
      p.effectOAR (fun _ : Fin N ↦ p.equalDoseOAR γOAR N) = γOAR := by
  have hγ : 0 < γOAR := γOAR_pos_of_one_le_ρ0 hp hdMin (by linarith)
  have hceil_pos : 1 ≤ ⌈p.«λ0» γOAR⌉₊ :=
    Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p.«one_le_λ0» γOAR))
  have hN0 : 0 < N := by omega
  have hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR :=
    (mul_φ0_dMin_le_iff_le_ρ0 hp hdMin).mpr
      (le_trans (Nat.cast_le.mpr hNhi) (Nat.floor_le (by linarith)))
  have hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax :=
    le_trans («γOAR_le_ceil_λ0_mul_φ0_dMax» hp γOAR)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNlo) (φ0_dMax_pos hp).le)
  have hmem := equalDoseOAR_mem_Icc hp hN0 hmin hmax
  have hEq := effectOAR_const_equalDoseOAR hp hγ.le hN0.ne'
  refine ⟨?_, hEq⟩
  rw [p.isFeasibleP1_iff, p.isFeasibleP1N_iff, p.isBoxFeasible_iff]
  exact ⟨hN0, hEq.le, fun _ ↦ hmem⟩

/-- In the neutral regime `\omega_\delta = 0` with `d_{\min} > 0`, `\rho_0 \ge 2`, and
`\lfloor \lambda_0 \rfloor < \lfloor \rho_0 \rfloor`, a schedule `(N, d)` solves `(P_1)` if and
only if it is feasible and attains active OAR equality
`E_{\mathrm{OAR}}(N, d) = \gamma_{\mathrm{OAR}}`. -/
theorem isSolP1_iff_of_ωδ_eq_zero (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ = 0)
    (N : ℕ) (d : Fin N → ℝ) :
    p.IsSolP1 γOAR N d ↔ p.IsFeasibleP1 γOAR N d ∧ p.effectOAR d = γOAR := by
  have hc : 0 < p.βT / (p.β0 * p.δ ^ 2) := by
    have := hp.βT_pos; have := hp.β0_pos; have := hp.δ_pos; positivity
  have hT_eq : ∀ {M : ℕ} (x : Fin M → ℝ),
      p.effectT x = (p.βT / (p.β0 * p.δ ^ 2)) * p.effectOAR x := by
    intro M x
    have h := effectT_eq_of_effectOAR_eq hp (γOAR := p.effectOAR x) rfl
    rw [hω] at h
    linarith [h, show p.βT * p.effectOAR x / (p.β0 * p.δ ^ 2) =
      (p.βT / (p.β0 * p.δ ^ 2)) * p.effectOAR x by ring]
  constructor
  · intro hsol
    rcases (p.isSolP1_iff γOAR N d).mp hsol with ⟨hfeas, hmax⟩
    have hOAR_le : p.effectOAR d ≤ γOAR :=
      ((p.isFeasibleP1N_iff γOAR d).mp ((p.isFeasibleP1_iff γOAR N d).mp hfeas).2).1
    rcases isFeasibleP1_and_effectOAR_const_equalDoseOAR hp hdMin hρ
      («ceil_λ0_le_floor_ρ0» hfl) le_rfl with ⟨hfeas₂, hEq₂⟩
    have hge := hmax ⌊p.ρ0 γOAR⌋₊ _ hfeas₂
    rw [hT_eq d, hT_eq _, hEq₂] at hge
    have hOAR_ge : γOAR ≤ p.effectOAR d := le_of_mul_le_mul_left hge hc
    exact ⟨hfeas, le_antisymm hOAR_le hOAR_ge⟩
  · rintro ⟨hfeas, hEq⟩
    rw [p.isSolP1_iff]
    refine ⟨hfeas, fun N' d' hd' ↦ ?_⟩
    have hOAR_le : p.effectOAR d' ≤ γOAR :=
      ((p.isFeasibleP1N_iff γOAR d').mp ((p.isFeasibleP1_iff γOAR N' d').mp hd').2).1
    rw [hT_eq d', hT_eq d, hEq]
    exact mul_le_mul_of_nonneg_left hOAR_le hc.le

/-- In the neutral regime `\omega_\delta = 0` with `d_{\min} > 0`, `\rho_0 \ge 2`, and
`\lfloor \lambda_0 \rfloor < \lfloor \rho_0 \rfloor`, every uniform OAR-saturating schedule with
fraction count `N \in \{\lceil \lambda_0 \rceil, \dots, \lfloor \rho_0 \rfloor\}` solves `(P_1)`. -/
theorem isSolP1_const_equalDoseOAR_of_ωδ_eq_zero (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ = 0)
    {N : ℕ} (hNlo : ⌈p.«λ0» γOAR⌉₊ ≤ N) (hNhi : N ≤ ⌊p.ρ0 γOAR⌋₊) :
    p.IsSolP1 γOAR N (fun _ ↦ p.equalDoseOAR γOAR N) :=
  (isSolP1_iff_of_ωδ_eq_zero hp hdMin hρ hfl hω N _).mpr
    (isFeasibleP1_and_effectOAR_const_equalDoseOAR hp hdMin hρ hNlo hNhi)

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, `\rho_0 \ge 2`, and
`\lfloor \lambda_0 \rfloor < \lfloor \rho_0 \rfloor`, the uniform schedule at the maximum feasible
fraction count `N = \lfloor \rho_0 \rfloor` is the unique solution of `(P_1)`. -/
theorem isUniqueSolP1_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : 0 < p.ωδ) :
    p.IsUniqueSolP1 γOAR ⌊p.ρ0 γOAR⌋₊ (fun _ ↦ p.equalDoseOAR γOAR ⌊p.ρ0 γOAR⌋₊) := by
  set N₂ : ℕ := ⌊p.ρ0 γOAR⌋₊
  have hγ : 0 < γOAR := γOAR_pos_of_one_le_ρ0 hp hdMin (by linarith)
  have h2_N₂ : 2 ≤ N₂ := Nat.le_floor (by exact_mod_cast hρ)
  have hN₂_pos : 0 < N₂ := by omega
  have hN₂_min : (N₂ : ℝ) * p.φ0 p.dMin ≤ γOAR :=
    (mul_φ0_dMin_le_iff_le_ρ0 hp hdMin).mpr (Nat.floor_le (by linarith))
  have hN₂_max : γOAR < (N₂ : ℝ) * p.φ0 p.dMax :=
    (div_lt_iff₀ (φ0_dMax_pos hp)).mp
      (lt_of_le_of_lt (p.«div_le_λ0» γOAR) («λ0_lt_floor_ρ0» hfl))
  have hchar : ∀ x : Fin N₂ → ℝ, p.IsSolP1N γOAR x ↔ x = fun _ ↦ p.equalDoseOAR γOAR N₂ :=
    fun x ↦ (isSolP1N_iff_isSolP1NPlus hp hN₂_max hω x).trans
      (isSolP1NPlus_iff_eq_const_equalDoseOAR hp hN₂_pos hN₂_min hN₂_max.le x)
  have huniqN₂ : p.IsUniqueSolP1N γOAR (fun _ : Fin N₂ ↦ p.equalDoseOAR γOAR N₂) :=
    (p.isUniqueSolP1N_iff γOAR _).mpr ⟨(hchar _).mpr rfl, fun x hx ↦ (hchar x).mp hx⟩
  have hEq₂ : p.effectOAR (fun _ : Fin N₂ ↦ p.equalDoseOAR γOAR N₂) = γOAR :=
    effectOAR_const_equalDoseOAR hp hγ.le hN₂_pos.ne'
  have hsum₂ : ∑ _ : Fin N₂, p.equalDoseOAR γOAR N₂ = (N₂ : ℝ) * p.equalDoseOAR γOAR N₂ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : 0 < p.βT * p.ωδ := mul_pos hp.βT_pos hω
  refine isUniqueSolP1_of_isUniqueSolP1N hN₂_pos huniqN₂ ?_
  intro N' d' hd' hne
  rcases (p.isFeasibleP1_iff γOAR N' d').mp hd' with ⟨hN'0, hd'N⟩
  have hN'_le : N' ≤ N₂ := Nat.le_floor (le_ρ0_of_isFeasibleP1 hp hdMin hd')
  have hN'_lt : N' < N₂ := lt_of_le_of_ne hN'_le hne
  rcases le_or_gt ((N' : ℝ) * p.φ0 p.dMax) γOAR with hN'_max | hN'_gt
  · have hle_d' : p.effectT d' ≤ p.effectT (fun _ : Fin N' ↦ p.dMax) :=
      ((p.isSolP1N_iff γOAR _).mp
        (((p.isUniqueSolP1N_iff γOAR _).mp (isUniqueSolP1N_const_dMax hp hN'_max)).1)).2 d' hd'N
    have hT₁ := effectT_eq_of_effectOAR_eq hp
      (γOAR := p.effectOAR (fun _ : Fin N' ↦ p.dMax)) rfl
    have hsum₁ : ∑ _ : Fin N', p.dMax = (N' : ℝ) * p.dMax := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum₁, p.effectOAR_const] at hT₁
    have hT₂ := effectT_eq_of_effectOAR_eq hp hEq₂
    rw [hsum₂] at hT₂
    have hmul_lt := mul_dMax_lt_mul_equalDoseOAR hp hN'0 hN'_lt hN'_max
    have hquot_pos : 0 < p.βT / (p.β0 * p.δ ^ 2) := by
      have := hp.βT_pos; have := hp.β0_pos; have := hp.δ_pos; positivity
    have hrem_le : p.βT * ((N' : ℝ) * p.φ0 p.dMax) / (p.β0 * p.δ ^ 2) ≤
        p.βT * γOAR / (p.β0 * p.δ ^ 2) := by
      rw [mul_div_right_comm, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hN'_max hquot_pos.le
    linarith [mul_lt_mul_of_pos_left hmul_lt hc]
  · have hN'_min : (N' : ℝ) * p.φ0 p.dMin ≤ γOAR := mul_φ0_dMin_le_of_isFeasibleP1N hp hd'N
    have hsolN' : p.IsSolP1N γOAR (fun _ : Fin N' ↦ p.equalDoseOAR γOAR N') :=
      (isSolP1N_iff_isSolP1NPlus hp hN'_gt hω _).mpr
        ((isSolP1NPlus_iff_eq_const_equalDoseOAR hp hN'0 hN'_min hN'_gt.le _).mpr rfl)
    have hle_d' : p.effectT d' ≤ p.effectT (fun _ : Fin N' ↦ p.equalDoseOAR γOAR N') :=
      ((p.isSolP1N_iff γOAR _).mp hsolN').2 d' hd'N
    have hEq₁ : p.effectOAR (fun _ : Fin N' ↦ p.equalDoseOAR γOAR N') = γOAR :=
      effectOAR_const_equalDoseOAR hp hγ.le hN'0.ne'
    have hsum₁ : ∑ _ : Fin N', p.equalDoseOAR γOAR N' = (N' : ℝ) * p.equalDoseOAR γOAR N' := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT₁ := effectT_eq_of_effectOAR_eq hp hEq₁
    have hT₂ := effectT_eq_of_effectOAR_eq hp hEq₂
    rw [hsum₁] at hT₁
    rw [hsum₂] at hT₂
    have hmul_lt := mul_equalDoseOAR_lt_of_lt hp hγ hN'0 hN'_lt
    linarith [mul_lt_mul_of_pos_left hmul_lt hc]

/-- Whenever `d_{\min} > 0`, `\rho_0 \ge 2`, and `\omega_\delta > 0`, every solution `(N, d)` of
`(P_1)` has optimal fraction count `N = \lfloor \rho_0 \rfloor`. -/
theorem eq_floor_ρ0_of_isSolP1_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hω : 0 < p.ωδ) {N : ℕ} {d : Fin N → ℝ}
    (hsol : p.IsSolP1 γOAR N d) :
    N = ⌊p.ρ0 γOAR⌋₊ := by
  have hle : ⌊p.«λ0» γOAR⌋₊ ≤ ⌊p.ρ0 γOAR⌋₊ :=
    Nat.floor_mono («λ0_le_ρ0» hp hdMin (by linarith))
  rcases eq_or_lt_of_le hle with hfl_eq | hfl_lt
  · have huniq := «isUniqueSolP1_of_floor_λ0_eq_floor_ρ0» hp hdMin hρ hfl_eq
    have hsig := ((p.isUniqueSolP1_iff γOAR _ _).mp huniq).2 N d hsol
    exact (congrArg Sigma.fst hsig).trans hfl_eq
  · have huniq := isUniqueSolP1_of_ωδ_pos hp hdMin hρ hfl_lt hω
    have hsig := ((p.isUniqueSolP1_iff γOAR _ _).mp huniq).2 N d hsol
    exact congrArg Sigma.fst hsig

/-! ### Hypofractionated regime (`\omega_\delta < 0`) -/

/-- When `d_{\min} > 0`, `\rho_0 \ge 2`, `\gamma_{\mathrm{OAR}} < \varphi_0(d_{\max})`, and
`\omega_\delta < 0`, the single-fraction schedule
`(1, \mathrm{hypoDoseOAR}(\gamma_{\mathrm{OAR}}, 1))` solves `(P_1)`. -/
theorem isSolP1_hypoDoseOAR_one_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hγ : γOAR < p.φ0 p.dMax) (hω : p.ωδ < 0) :
    p.IsSolP1 γOAR 1 (p.hypoDoseOAR γOAR 1) := by
  have hmin₁ : ((1 : ℕ) : ℝ) * p.φ0 p.dMin ≤ γOAR :=
    (mul_φ0_dMin_le_iff_le_ρ0 hp hdMin).mpr (by push_cast; linarith)
  have hmax₁ : γOAR ≤ ((1 : ℕ) : ℝ) * p.φ0 p.dMax := by push_cast; linarith
  have hsol₁ := isSolP1N_hypoDoseOAR_of_ωδ_neg hp hmin₁ hmax₁ hω
  rw [p.isSolP1_iff]
  refine ⟨(p.isFeasibleP1_iff γOAR 1 _).mpr ⟨Nat.zero_lt_one,
    ((p.isSolP1N_iff γOAR _).mp hsol₁).1⟩, fun N' d' hd' ↦ ?_⟩
  rcases (p.isFeasibleP1_iff γOAR N' d').mp hd' with ⟨hN'0, hd'N⟩
  have hminN' : (N' : ℝ) * p.φ0 p.dMin ≤ γOAR := mul_φ0_dMin_le_of_isFeasibleP1N hp hd'N
  have hmaxN' : γOAR ≤ (N' : ℝ) * p.φ0 p.dMax := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr hN'0
    exact le_trans hmax₁ (mul_le_mul_of_nonneg_right h1 (φ0_dMax_pos hp).le)
  have hle_d' : p.effectT d' ≤ p.effectT (p.hypoDoseOAR γOAR N') :=
    ((p.isSolP1N_iff γOAR _).mp (isSolP1N_hypoDoseOAR_of_ωδ_neg hp hminN' hmaxN' hω)).2 d' hd'N
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN'0) with rfl | hlt
  · exact hle_d'
  · exact le_of_lt (lt_of_le_of_lt hle_d'
      (effectT_hypoDoseOAR_lt_of_lt_of_ωδ_neg hp hdMin Nat.zero_lt_one hlt hminN' hmax₁ hω))

/-- When `d_{\min} > 0`, `\rho_0 \ge 2`, `\gamma_{\mathrm{OAR}} < \varphi_0(d_{\max})`, and
`\omega_\delta < 0`, every optimal schedule `(N, d)` of `(P_1)` has `N = 1`. -/
theorem eq_one_of_isSolP1_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hγ : γOAR < p.φ0 p.dMax) (hω : p.ωδ < 0) {N : ℕ} {d : Fin N → ℝ}
    (hsol : p.IsSolP1 γOAR N d) :
    N = 1 := by
  rcases (p.isSolP1_iff γOAR N d).mp hsol with ⟨hfeas, hmax⟩
  rcases (p.isFeasibleP1_iff γOAR N d).mp hfeas with ⟨hN0, hdN⟩
  by_contra hne
  have hlt : 1 < N := lt_of_le_of_ne (Nat.succ_le_of_lt hN0) (Ne.symm hne)
  have hminN : (N : ℝ) * p.φ0 p.dMin ≤ γOAR := mul_φ0_dMin_le_of_isFeasibleP1N hp hdN
  have hmax₁ : γOAR ≤ ((1 : ℕ) : ℝ) * p.φ0 p.dMax := by push_cast; linarith
  have hmaxN : γOAR ≤ (N : ℝ) * p.φ0 p.dMax := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN0
    exact le_trans hmax₁ (mul_le_mul_of_nonneg_right h1 (φ0_dMax_pos hp).le)
  have hle_d : p.effectT d ≤ p.effectT (p.hypoDoseOAR γOAR N) :=
    ((p.isSolP1N_iff γOAR _).mp (isSolP1N_hypoDoseOAR_of_ωδ_neg hp hminN hmaxN hω)).2 d hdN
  have hstrict := effectT_hypoDoseOAR_lt_of_lt_of_ωδ_neg hp hdMin Nat.zero_lt_one hlt hminN
    hmax₁ hω
  have hsol₁ := isSolP1_hypoDoseOAR_one_of_ωδ_neg hp hdMin hρ hγ hω
  have hge := hmax 1 (p.hypoDoseOAR γOAR 1) ((p.isSolP1_iff γOAR 1 _).mp hsol₁).1
  linarith

private lemma effectT_le_max_floor_or_ceil_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hω : p.ωδ < 0) {N' : ℕ} {d' : Fin N' → ℝ} (hd' : p.IsFeasibleP1 γOAR N' d') :
    (N' ≤ ⌊p.«λ0» γOAR⌋₊ ∧ p.effectT d' ≤ (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax ∧
        (N' < ⌊p.«λ0» γOAR⌋₊ → p.effectT d' < (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax)) ∨
      (⌈p.«λ0» γOAR⌉₊ ≤ N' ∧ p.effectT d' ≤ p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) ∧
        (⌈p.«λ0» γOAR⌉₊ < N' →
          p.effectT d' < p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊))) := by
  rcases (p.isFeasibleP1_iff γOAR N' d').mp hd' with ⟨_, hd'N⟩
  by_cases hle : N' ≤ ⌊p.«λ0» γOAR⌋₊
  · refine Or.inl ⟨hle, ?_, ?_⟩
    · exact le_trans (effectT_le_mul_φT_dMax_of_isFeasibleP1N hp hd'N)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (φT_dMax_pos hp).le)
    · intro hlt
      exact lt_of_le_of_lt (effectT_le_mul_φT_dMax_of_isFeasibleP1N hp hd'N)
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (φT_dMax_pos hp))
  · push Not at hle
    have hlam_lt : p.«λ0» γOAR < (N' : ℝ) := by
      have h1 : p.«λ0» γOAR < ((⌊p.«λ0» γOAR⌋₊ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hle)
    have hceil_le : ⌈p.«λ0» γOAR⌉₊ ≤ N' := Nat.ceil_le.mpr hlam_lt.le
    have hceil_pos : 0 < ⌈p.«λ0» γOAR⌉₊ :=
      Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p.«one_le_λ0» γOAR))
    have hminN' : (N' : ℝ) * p.φ0 p.dMin ≤ γOAR := mul_φ0_dMin_le_of_isFeasibleP1N hp hd'N
    have hmax_cl : γOAR ≤ (⌈p.«λ0» γOAR⌉₊ : ℝ) * p.φ0 p.dMax :=
      «γOAR_le_ceil_λ0_mul_φ0_dMax» hp γOAR
    have hmaxN' : γOAR ≤ (N' : ℝ) * p.φ0 p.dMax :=
      le_trans hmax_cl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hceil_le) (φ0_dMax_pos hp).le)
    have hle_d' : p.effectT d' ≤ p.effectT (p.hypoDoseOAR γOAR N') :=
      ((p.isSolP1N_iff γOAR _).mp (isSolP1N_hypoDoseOAR_of_ωδ_neg hp hminN' hmaxN' hω)).2 d' hd'N
    refine Or.inr ⟨hceil_le, ?_, ?_⟩
    · rcases eq_or_lt_of_le hceil_le with heq | hlt
      · rwa [heq]
      · exact le_of_lt (lt_of_le_of_lt hle_d'
          (effectT_hypoDoseOAR_lt_of_lt_of_ωδ_neg hp hdMin hceil_pos hlt hminN' hmax_cl hω))
    · intro hlt
      exact lt_of_le_of_lt hle_d'
        (effectT_hypoDoseOAR_lt_of_lt_of_ωδ_neg hp hdMin hceil_pos hlt hminN' hmax_cl hω)

private lemma «isFeasibleP1_floor_λ0_const_dMax» (hp : p.WellPosed) {γOAR : ℝ}
    (hγ : p.φ0 p.dMax ≤ γOAR) :
    p.IsFeasibleP1 γOAR ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) := by
  have hfl_pos : 0 < ⌊p.«λ0» γOAR⌋₊ :=
    Nat.pos_of_ne_zero (by
      have h1 : 1 ≤ ⌊p.«λ0» γOAR⌋₊ := Nat.le_floor (by exact_mod_cast p.«one_le_λ0» γOAR)
      omega)
  have hlam_eq := «λ0_eq_div_of_φ0_dMax_le» hp hγ
  have hmax : (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φ0 p.dMax ≤ γOAR := by
    have hle : (⌊p.«λ0» γOAR⌋₊ : ℝ) ≤ γOAR / p.φ0 p.dMax :=
      hlam_eq ▸ Nat.floor_le (le_trans zero_le_one (p.«one_le_λ0» γOAR))
    exact (le_div_iff₀ (φ0_dMax_pos hp)).mp hle
  exact isFeasibleP1_const_dMax hp hfl_pos hmax

private lemma «isFeasibleP1_ceil_λ0_hypoDoseOAR» (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) :
    p.IsFeasibleP1 γOAR ⌈p.«λ0» γOAR⌉₊ (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) := by
  have hceil_pos : 0 < ⌈p.«λ0» γOAR⌉₊ :=
    Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p.«one_le_λ0» γOAR))
  have hceil_le : ⌈p.«λ0» γOAR⌉₊ ≤ ⌊p.ρ0 γOAR⌋₊ := «ceil_λ0_le_floor_ρ0» hfl
  have hmin : (⌈p.«λ0» γOAR⌉₊ : ℝ) * p.φ0 p.dMin ≤ γOAR :=
    (mul_φ0_dMin_le_iff_le_ρ0 hp hdMin).mpr
      (le_trans (Nat.cast_le.mpr hceil_le) (Nat.floor_le (by linarith)))
  have hmax : γOAR ≤ (⌈p.«λ0» γOAR⌉₊ : ℝ) * p.φ0 p.dMax := «γOAR_le_ceil_λ0_mul_φ0_dMax» hp γOAR
  rw [p.isFeasibleP1_iff, p.isFeasibleP1N_iff]
  exact ⟨hceil_pos, (effectOAR_hypoDoseOAR hp hmin hmax).le, isBoxFeasible_hypoDoseOAR hp hmin hmax⟩

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and
`\varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}`, the constant maximum-dose schedule at
`\lfloor \lambda_0 \rfloor` solves `(P_1)` whenever its tumor effect is at least that of
`\mathrm{hypoDoseOAR}(\gamma_{\mathrm{OAR}}, \lceil \lambda_0 \rceil)`. -/
theorem isSolP1_const_dMax_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hω : p.ωδ < 0) (hγ : p.φ0 p.dMax ≤ γOAR)
    (hcmp : p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) ≤
      (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax) :
    p.IsSolP1 γOAR ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) := by
  rw [p.isSolP1_iff]
  refine ⟨«isFeasibleP1_floor_λ0_const_dMax» hp hγ, fun N' d' hd' ↦ ?_⟩
  rw [p.effectT_const]
  rcases effectT_le_max_floor_or_ceil_of_ωδ_neg hp hdMin hω hd' with
    ⟨_, hle, _⟩ | ⟨_, hle, _⟩
  · exact hle
  · exact le_trans hle hcmp

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0`, `\rho_0 \ge 2`, and
`\lfloor \lambda_0 \rfloor < \lfloor \rho_0 \rfloor`, the canonical hypofractionated schedule at
`\lceil \lambda_0 \rceil` solves `(P_1)` whenever its tumor effect is at least
`\lfloor \lambda_0 \rfloor \varphi_T(d_{\max})`. -/
theorem isSolP1_hypoDoseOAR_ceil_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0)
    (hcmp : (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax ≤
      p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊)) :
    p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊ (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) := by
  rw [p.isSolP1_iff]
  refine ⟨«isFeasibleP1_ceil_λ0_hypoDoseOAR» hp hdMin hρ hfl, fun N' d' hd' ↦ ?_⟩
  rcases effectT_le_max_floor_or_ceil_of_ωδ_neg hp hdMin hω hd' with
    ⟨_, hle, _⟩ | ⟨_, hle, _⟩
  · exact le_trans hle hcmp
  · exact hle

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0`, `\rho_0 \ge 2`, and
`\lfloor \lambda_0 \rfloor < \lfloor \rho_0 \rfloor`, problem `(P_1)` is solved either by the
constant maximum-dose schedule at `\lfloor \lambda_0 \rfloor`, by the two-level boundary schedule
at `\lceil \lambda_0 \rceil` when the boundary-count ratio `K` is a natural number, or by the
three-level schedule at `\lceil \lambda_0 \rceil` with a single intermediate fraction `d^*`. -/
theorem isSolP1_cases_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0) :
    p.IsSolP1 γOAR ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) ∨
      (∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊ ∧
        p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊ (twoLevelDose p.dMin p.dMax ⌈p.«λ0» γOAR⌉₊ K)) ∨
      ((¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊) ∧
        p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊
          (threeLevelDose p.dMin (p.dStarOAR γOAR ⌈p.«λ0» γOAR⌉₊) p.dMax
            ⌈p.«λ0» γOAR⌉₊ ⌊p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊⌋₊)) := by
  have hsplit_ceil :
      p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊ (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) →
        (∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊ ∧
          p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊ (twoLevelDose p.dMin p.dMax ⌈p.«λ0» γOAR⌉₊ K)) ∨
        ((¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊) ∧
          p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊
            (threeLevelDose p.dMin (p.dStarOAR γOAR ⌈p.«λ0» γOAR⌉₊) p.dMax
              ⌈p.«λ0» γOAR⌉₊ ⌊p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊⌋₊)) := by
    intro hsol
    by_cases hint : ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR ⌈p.«λ0» γOAR⌉₊
    · rcases hint with ⟨K, hK⟩
      rw [p.hypoDoseOAR_eq_twoLevelDose γOAR ⌈p.«λ0» γOAR⌉₊ hK] at hsol
      exact Or.inl ⟨K, hK, hsol⟩
    · rw [p.hypoDoseOAR_eq_threeLevelDose γOAR ⌈p.«λ0» γOAR⌉₊ hint] at hsol
      exact Or.inr ⟨hint, hsol⟩
  rcases lt_or_ge γOAR (p.φ0 p.dMax) with hγ | hγ
  · have hceil1 : ⌈p.«λ0» γOAR⌉₊ = 1 := by
      rw [«λ0_eq_one_of_lt_φ0_dMax» hp hγ, Nat.ceil_one]
    have hsol1 := isSolP1_hypoDoseOAR_one_of_ωδ_neg hp hdMin hρ hγ hω
    refine Or.inr (hsplit_ceil ?_)
    rwa [hceil1]
  · rcases le_total (p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊))
      ((⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax) with hcmp | hcmp
    · exact Or.inl (isSolP1_const_dMax_of_ωδ_neg hp hdMin hω hγ hcmp)
    · exact Or.inr (hsplit_ceil (isSolP1_hypoDoseOAR_ceil_of_ωδ_neg hp hdMin hρ hfl hω hcmp))

/-- Whenever `d_{\min} > 0`, `\rho_0 \ge 2`, and `\omega_\delta < 0`, every optimal schedule
`(N, d)` of `(P_1)` has fraction count equal to `\lfloor \lambda_0 \rfloor` or
`\lceil \lambda_0 \rceil`. -/
theorem «mem_floor_or_ceil_λ0_of_isSolP1_of_ωδ_neg» (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR) (hω : p.ωδ < 0) {N : ℕ} {d : Fin N → ℝ}
    (hsol : p.IsSolP1 γOAR N d) :
    N = ⌊p.«λ0» γOAR⌋₊ ∨ N = ⌈p.«λ0» γOAR⌉₊ := by
  rcases lt_or_ge γOAR (p.φ0 p.dMax) with hγ | hγ
  · have hN1 := eq_one_of_isSolP1_of_ωδ_neg hp hdMin hρ hγ hω hsol
    have hfl1 : ⌊p.«λ0» γOAR⌋₊ = 1 := by
      rw [«λ0_eq_one_of_lt_φ0_dMax» hp hγ, Nat.floor_one]
    exact Or.inl (hN1.trans hfl1.symm)
  · rcases (p.isSolP1_iff γOAR N d).mp hsol with ⟨hfeas, hmax⟩
    rcases effectT_le_max_floor_or_ceil_of_ωδ_neg hp hdMin hω hfeas with
      ⟨hle, _, hstrict_fl⟩ | ⟨hge, _, hstrict_cl⟩
    · refine Or.inl (le_antisymm hle ?_)
      by_contra hlt
      push Not at hlt
      have h1 := hstrict_fl hlt
      have h2 := hmax ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) («isFeasibleP1_floor_λ0_const_dMax» hp hγ)
      rw [p.effectT_const] at h2
      linarith
    · refine Or.inr (le_antisymm ?_ hge)
      by_contra hlt
      push Not at hlt
      have h1 := hstrict_cl hlt
      have hceil_pos : 0 < ⌈p.«λ0» γOAR⌉₊ :=
        Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p.«one_le_λ0» γOAR))
      have hminN : (N : ℝ) * p.φ0 p.dMin ≤ γOAR :=
        mul_φ0_dMin_le_of_isFeasibleP1N hp ((p.isFeasibleP1_iff γOAR N d).mp hfeas).2
      have hmin_cl : (⌈p.«λ0» γOAR⌉₊ : ℝ) * p.φ0 p.dMin ≤ γOAR :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (φ0_nonneg hp hp.dMin_nonneg))
          hminN
      have hmax_cl : γOAR ≤ (⌈p.«λ0» γOAR⌉₊ : ℝ) * p.φ0 p.dMax :=
        «γOAR_le_ceil_λ0_mul_φ0_dMax» hp γOAR
      have hfeas_cl : p.IsFeasibleP1 γOAR ⌈p.«λ0» γOAR⌉₊ (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) := by
        rw [p.isFeasibleP1_iff, p.isFeasibleP1N_iff]
        exact ⟨hceil_pos, (effectOAR_hypoDoseOAR hp hmin_cl hmax_cl).le,
          isBoxFeasible_hypoDoseOAR hp hmin_cl hmax_cl⟩
      have h2 := hmax ⌈p.«λ0» γOAR⌉₊ _ hfeas_cl
      linarith

/-- Characterization of when `\lfloor \lambda_0 \rfloor` is an optimal fraction count of `(P_1)`
in the hypofractionated regime `\omega_\delta < 0` with
`\varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}`. -/
theorem «isSolP1_iff_floor_λ0_of_ωδ_neg» (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0)
    (hγ : p.φ0 p.dMax ≤ γOAR) :
    (∃ d : Fin ⌊p.«λ0» γOAR⌋₊ → ℝ, p.IsSolP1 γOAR ⌊p.«λ0» γOAR⌋₊ d) ↔
      p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) ≤ (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax := by
  constructor
  · rintro ⟨d, hsol⟩
    rcases (p.isSolP1_iff γOAR _ d).mp hsol with ⟨hfeas, hmax⟩
    have hle_d := effectT_le_mul_φT_dMax_of_isFeasibleP1N hp
      ((p.isFeasibleP1_iff γOAR _ d).mp hfeas).2
    have hge_cl := hmax ⌈p.«λ0» γOAR⌉₊ _ («isFeasibleP1_ceil_λ0_hypoDoseOAR» hp hdMin hρ hfl)
    exact le_trans hge_cl hle_d
  · intro hcmp
    exact ⟨fun _ ↦ p.dMax, isSolP1_const_dMax_of_ωδ_neg hp hdMin hω hγ hcmp⟩

/-- Characterization of when `\lceil \lambda_0 \rceil` is an optimal fraction count of `(P_1)`
in the hypofractionated regime `\omega_\delta < 0` with
`\varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}`. -/
theorem «isSolP1_iff_ceil_λ0_of_ωδ_neg» (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 2 ≤ p.ρ0 γOAR) (hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊) (hω : p.ωδ < 0)
    (hγ : p.φ0 p.dMax ≤ γOAR) :
    (∃ d : Fin ⌈p.«λ0» γOAR⌉₊ → ℝ, p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊ d) ↔
      (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax ≤ p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) := by
  constructor
  · rintro ⟨d, hsol⟩
    rcases (p.isSolP1_iff γOAR _ d).mp hsol with ⟨hfeas, hmax⟩
    have hdN := ((p.isFeasibleP1_iff γOAR _ d).mp hfeas).2
    have hmin_cl := mul_φ0_dMin_le_of_isFeasibleP1N hp hdN
    have hmax_cl := «γOAR_le_ceil_λ0_mul_φ0_dMax» hp γOAR
    have hle_d : p.effectT d ≤ p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) :=
      ((p.isSolP1N_iff γOAR _).mp (isSolP1N_hypoDoseOAR_of_ωδ_neg hp hmin_cl hmax_cl hω)).2 d hdN
    have hge_fl := hmax ⌊p.«λ0» γOAR⌋₊ (fun _ ↦ p.dMax) («isFeasibleP1_floor_λ0_const_dMax» hp hγ)
    rw [p.effectT_const] at hge_fl
    exact le_trans hge_fl hle_d
  · intro hcmp
    exact ⟨p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊,
      isSolP1_hypoDoseOAR_ceil_of_ωδ_neg hp hdMin hρ hfl hω hcmp⟩

end LargeRho0

/-! ### Closed-form algorithmic solver for `(P_1)` -/

/-- Closed-form algorithmic solver returning an optimal schedule `(N, d)` for `(P_1)` across all
feasible OAR budgets `\rho_0 \ge 1`. -/
noncomputable def solveP1 (p : LQParams) (γOAR : ℝ) : Σ N, Fin N → ℝ := by
  classical
  exact
    if p.ρ0 γOAR = 1 then
      ⟨1, fun _ ↦ p.dMin⟩
    else if p.ρ0 γOAR < 2 then
      ⟨1, fun _ ↦ min p.dMax (p.quadRootOAR γOAR)⟩
    else if ⌊p.«λ0» γOAR⌋₊ = ⌊p.ρ0 γOAR⌋₊ then
      ⟨⌊p.«λ0» γOAR⌋₊, fun _ ↦ p.dMax⟩
    else if 0 < p.ωδ then
      ⟨⌊p.ρ0 γOAR⌋₊, fun _ ↦ p.equalDoseOAR γOAR ⌊p.ρ0 γOAR⌋₊⟩
    else if p.ωδ < 0 then
      if p.φ0 p.dMax ≤ γOAR ∧
          p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) ≤ (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax then
        ⟨⌊p.«λ0» γOAR⌋₊, fun _ ↦ p.dMax⟩
      else
        ⟨⌈p.«λ0» γOAR⌉₊, p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊⟩
    else
      ⟨⌊p.ρ0 γOAR⌋₊, fun _ ↦ p.equalDoseOAR γOAR ⌊p.ρ0 γOAR⌋₊⟩

theorem solveP1_def (p : LQParams) (γOAR : ℝ) :
    p.solveP1 γOAR =
      if p.ρ0 γOAR = 1 then
        ⟨1, fun _ ↦ p.dMin⟩
      else if p.ρ0 γOAR < 2 then
        ⟨1, fun _ ↦ min p.dMax (p.quadRootOAR γOAR)⟩
      else if ⌊p.«λ0» γOAR⌋₊ = ⌊p.ρ0 γOAR⌋₊ then
        ⟨⌊p.«λ0» γOAR⌋₊, fun _ ↦ p.dMax⟩
      else if 0 < p.ωδ then
        ⟨⌊p.ρ0 γOAR⌋₊, fun _ ↦ p.equalDoseOAR γOAR ⌊p.ρ0 γOAR⌋₊⟩
      else if p.ωδ < 0 then
        if p.φ0 p.dMax ≤ γOAR ∧
            p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) ≤
              (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax then
          ⟨⌊p.«λ0» γOAR⌋₊, fun _ ↦ p.dMax⟩
        else
          ⟨⌈p.«λ0» γOAR⌉₊, p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊⟩
      else
        ⟨⌊p.ρ0 γOAR⌋₊, fun _ ↦ p.equalDoseOAR γOAR ⌊p.ρ0 γOAR⌋₊⟩ := by
  classical
  unfold solveP1
  congr!

section SolverCorrectness

variable {p : LQParams}

/-- Whenever `d_{\min} > 0` and `\rho_0 \ge 1`, `solveP1` returns a globally optimal schedule for
`(P_1)`. -/
theorem isSolP1_solveP1 (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    (hρ : 1 ≤ p.ρ0 γOAR) :
    p.IsSolP1 γOAR (p.solveP1 γOAR).1 (p.solveP1 γOAR).2 := by
  suffices h : ∀ s : Σ N, Fin N → ℝ, s = p.solveP1 γOAR → p.IsSolP1 γOAR s.1 s.2 from h _ rfl
  intro s hs
  rw [solveP1_def] at hs
  split_ifs at hs with h1 h2 h3 h4 h5 h6 <;> subst hs
  · exact ((p.isUniqueSolP1_iff γOAR _ _).mp (isUniqueSolP1_of_ρ0_eq_one hp hdMin h1)).1
  · exact ((p.isUniqueSolP1_iff γOAR _ _).mp (isUniqueSolP1_of_ρ0_lt_two hp hdMin hρ h2)).1
  · have hρ2 : 2 ≤ p.ρ0 γOAR := le_of_not_gt h2
    exact ((p.isUniqueSolP1_iff γOAR _ _).mp
      («isUniqueSolP1_of_floor_λ0_eq_floor_ρ0» hp hdMin hρ2 h3)).1
  · have hρ2 : 2 ≤ p.ρ0 γOAR := le_of_not_gt h2
    have hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊ :=
      lt_of_le_of_ne (Nat.floor_mono («λ0_le_ρ0» hp hdMin hρ)) h3
    exact ((p.isUniqueSolP1_iff γOAR _ _).mp (isUniqueSolP1_of_ωδ_pos hp hdMin hρ2 hfl h4)).1
  · exact isSolP1_const_dMax_of_ωδ_neg hp hdMin h5 h6.1 h6.2
  · have hρ2 : 2 ≤ p.ρ0 γOAR := le_of_not_gt h2
    have hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊ :=
      lt_of_le_of_ne (Nat.floor_mono («λ0_le_ρ0» hp hdMin hρ)) h3
    rcases lt_or_ge γOAR (p.φ0 p.dMax) with hγ | hγ
    · have hceil1 : ⌈p.«λ0» γOAR⌉₊ = 1 := by
        rw [«λ0_eq_one_of_lt_φ0_dMax» hp hγ, Nat.ceil_one]
      have hsol1 := isSolP1_hypoDoseOAR_one_of_ωδ_neg hp hdMin hρ2 hγ h5
      change p.IsSolP1 γOAR ⌈p.«λ0» γOAR⌉₊ (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊)
      rwa [hceil1]
    · have hcmp : (⌊p.«λ0» γOAR⌋₊ : ℝ) * p.φT p.dMax ≤
          p.effectT (p.hypoDoseOAR γOAR ⌈p.«λ0» γOAR⌉₊) := by
        by_contra hlt
        push Not at hlt
        exact h6 ⟨hγ, hlt.le⟩
      exact isSolP1_hypoDoseOAR_ceil_of_ωδ_neg hp hdMin hρ2 hfl h5 hcmp
  · have hρ2 : 2 ≤ p.ρ0 γOAR := le_of_not_gt h2
    have hfl : ⌊p.«λ0» γOAR⌋₊ < ⌊p.ρ0 γOAR⌋₊ :=
      lt_of_le_of_ne (Nat.floor_mono («λ0_le_ρ0» hp hdMin hρ)) h3
    have hω0 : p.ωδ = 0 := le_antisymm (le_of_not_gt h4) (le_of_not_gt h5)
    exact isSolP1_const_equalDoseOAR_of_ωδ_eq_zero hp hdMin hρ2 hfl hω0
      («ceil_λ0_le_floor_ρ0» hfl) le_rfl

end SolverCorrectness

end LQParams

end Papers.arxiv_2102_08237
