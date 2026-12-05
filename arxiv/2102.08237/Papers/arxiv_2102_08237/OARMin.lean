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
# OAR-Effect Minimization and Biologically Equivalent Treatments

This module solves the variable-fraction-count organ-at-risk (OAR) effect minimization problem
`(P_2)` and the minimum-total-dose biologically equivalent treatment problem `(P_3)` under the
linear-quadratic (LQ) radiotherapy model with dose fraction bounds `d_{\min} \le d_i \le d_{\max}`
and `d_{\min} > 0`.

## Main declarations

- `Papers.«arxiv-2102.08237».LQParams.λT_le_of_isFeasibleP2`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2N_of_isSolP2`,
  `Papers.«arxiv-2102.08237».LQParams.le_ceil_ρT_of_isSolP2`,
  `Papers.«arxiv-2102.08237».LQParams.exists_isSolP2`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP2_of_ceil_λT_eq_ceil_ρT`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP2_of_ρT_eq_one`:
  fraction-count bounds, existence, and boundary-regime unique solutions for `(P_2)`.
- `Papers.«arxiv-2102.08237».LQParams.isSolP2_iff_of_ωδ_eq_zero_of_ceil_lt`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_iff_of_ωδ_eq_zero`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_const_equalDoseT_of_ωδ_eq_zero`:
  characterization and uniform solutions of `(P_2)` in the balanced regime `\omega_\delta = 0`.
- `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP2_of_ωδ_pos_of_ρT_nat`,
  `Papers.«arxiv-2102.08237».LQParams.eq_candidates_of_isSolP2_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_ceil_ρT_iff_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_floor_ρT_iff_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.isUniqueSolP2_candidates_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.mem_floor_or_ceil_ρT_of_isSolP2_of_ωδ_pos`:
  hyperfractionated solutions and candidate characterizations for `(P_2)` when `\omega_\delta > 0`.
- `Papers.«arxiv-2102.08237».LQParams.isSolP2_hypoDoseT_of_ωδ_neg_of_ceil_lt`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_hypoDoseT_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_twoLevelDose_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_threeLevelDose_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.eq_ceil_λT_of_isSolP2_of_ωδ_neg`:
  hypofractionated solutions and uniqueness of the optimal fraction count `\lceil \lambda_T \rceil`
  for `(P_2)` when `\omega_\delta < 0`.
- `Papers.«arxiv-2102.08237».LQParams.solveP2`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP2_solveP2`:
  closed-form algorithmic solver for `(P_2)` valid for every real target `\gamma_T`.
- `Papers.«arxiv-2102.08237».LQParams.bioEquiv_const_iff`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP3_hypoDoseT`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP3_twoLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.isSolP3_threeLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.eq_ceil_λT_and_isSolP2NMinus_of_isSolP3`:
  biologically equivalent uniform schedules and complete solution of `(P_3)`.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  Theorem `teo20`, Remark `R100`(d), Proposition `PPROP3` (equation `E800`), Theorem `TPROP21a`,
  Theorem `TPROP21b` (equations `E710`, `E720`, `E730`, `E740`, `E750`), Table `solP2`,
  Section `EQTR` (problem `(P_3)`), Appendix 2 (equations `E7510`, `E7530`), and Appendix 3
  (equations `E815`, `E820`).

## Formalization notes

- In Remark `R100`(d) and Table `solP2` row 2, `\lceil \lambda_T \rceil = \lfloor \rho_T \rfloor`
  excludes interior integers in `[\lambda_T, \rho_T) \cap \mathbb{N}` only when
  `\rho_T \in \mathbb{N}`; when `\rho_T \notin \mathbb{N}` and
  `\lceil \lambda_T \rceil = \lfloor \rho_T \rfloor`, the integer `N = \lfloor \rho_T \rfloor` lies
  in `[\lambda_T, \rho_T) \cap \mathbb{N}`. The exact condition for
  `[\lambda_T, \rho_T) \cap \mathbb{N} = \emptyset` is `\lceil \lambda_T \rceil =
  \lceil \rho_T \rceil` (`isUniqueSolP2_of_ceil_λT_eq_ceil_ρT`), while its complement
  `\lceil \lambda_T \rceil < \lceil \rho_T \rceil` covers the non-boundary regimes including the
  gap `\lceil \lambda_T \rceil = \lfloor \rho_T \rfloor < \lceil \rho_T \rceil`.
- In Proposition `PPROP3`, Theorem `TPROP21a`, and Theorem `TPROP21b`, the hypotheses `1 < \rho_T`
  (when `\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`) are redundant because
  `1 \le \lceil \lambda_T \rceil < \lfloor \rho_T \rfloor` already implies `2 \le \rho_T`. We prove
  both the sharp `\lceil \lambda_T \rceil < \lceil \rho_T \rceil` versions and the exact
  `\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor` specializations matching the source statements.
- In Theorem `TPROP21a`(b), the two hyperfractionated candidates at `\lceil \rho_T \rceil` and
  `\lfloor \rho_T \rfloor` can tie in `E_{\mathrm{OAR}}` for specific parameter values; every
  minimizer belongs to this two-element set (`eq_candidates_of_isSolP2_of_ωδ_pos`), each candidate
  is optimal iff its OAR effect does not exceed the other's (`isSolP2_ceil_ρT_iff_of_ωδ_pos`,
  `isSolP2_floor_ρT_iff_of_ωδ_pos`), and strict uniqueness holds when the two candidate OAR effects
  differ (`isUniqueSolP2_candidates_of_ωδ_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators

namespace LQParams

/-! ### Private threshold, box-bound, and affine-comparison helpers -/

section Helpers

variable {p : LQParams}

private lemma effectT_le_mul_φT_dMax (hp : p.WellPosed) {N : ℕ} {d : Fin N → ℝ}
    (hdBox : p.IsBoxFeasible d) :
    p.effectT d ≤ (N : ℝ) * p.φT p.dMax := by
  have hBox := (p.isBoxFeasible_iff d).mp hdBox
  have hconst : (N : ℝ) * p.φT p.dMax = ∑ _ : Fin N, p.φT p.dMax := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [effectT_eq_sum_φT, hconst]
  exact Finset.sum_le_sum fun i _ ↦
    (φT_le_φT hp (le_trans hp.dMin_nonneg (hBox i).1) hp.dMax_pos.le).mpr (hBox i).2

private lemma mul_φT_dMin_le_effectT (hp : p.WellPosed) {N : ℕ} {d : Fin N → ℝ}
    (hdBox : p.IsBoxFeasible d) :
    (N : ℝ) * p.φT p.dMin ≤ p.effectT d := by
  have hBox := (p.isBoxFeasible_iff d).mp hdBox
  have hconst : (N : ℝ) * p.φT p.dMin = ∑ _ : Fin N, p.φT p.dMin := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [effectT_eq_sum_φT, hconst]
  exact Finset.sum_le_sum fun i _ ↦
    (φT_le_φT hp hp.dMin_nonneg (le_trans hp.dMin_nonneg (hBox i).1)).mpr (hBox i).1

private lemma ρT_eq_div_of_one_lt {γT : ℝ} (hρ : 1 < p.ρT γT) :
    p.ρT γT = γT / p.φT p.dMin := by
  rw [ρT_def] at hρ ⊢
  exact max_eq_right (le_of_lt ((lt_max_iff.mp hρ).resolve_left (lt_irrefl 1)))

private lemma «ceil_λT_pos» (p : LQParams) (γT : ℝ) : 0 < ⌈p.«λT» γT⌉₊ :=
  Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p.«one_le_λT» γT))

private lemma ceil_ρT_pos (p : LQParams) (γT : ℝ) : 0 < ⌈p.ρT γT⌉₊ :=
  Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p.one_le_ρT γT))

private lemma ceil_lt_of_lt_floor {γT : ℝ} (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) :
    ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ :=
  lt_of_lt_of_le hfl
    (Nat.cast_le.mp ((Nat.floor_le (le_trans zero_le_one (p.one_le_ρT γT))).trans (Nat.le_ceil _)))

private lemma bounds_of_mem_Ico_ceil (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ} {N : ℕ}
    (hlo : ⌈p.«λT» γT⌉₊ ≤ N) (hhi : N < ⌈p.ρT γT⌉₊) :
    0 < N ∧ 1 < p.ρT γT ∧ 0 < γT ∧ (N : ℝ) * p.φT p.dMin < γT ∧
      γT ≤ (N : ℝ) * p.φT p.dMax := by
  have hNpos : 0 < N := lt_of_lt_of_le (p.«ceil_λT_pos» γT) hlo
  have hlt_ρ : (N : ℝ) < p.ρT γT := Nat.lt_ceil.mp hhi
  have h1_lt_ρ : 1 < p.ρT γT := lt_of_le_of_lt (by exact_mod_cast (hNpos : 1 ≤ N)) hlt_ρ
  have hmin_lt : (N : ℝ) * p.φT p.dMin < γT := by
    rwa [ρT_eq_div_of_one_lt h1_lt_ρ, lt_div_iff₀ (φT_dMin_pos hp hdMin)] at hlt_ρ
  have hγ_pos : 0 < γT :=
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg N) (φT_dMin_pos hp hdMin).le) hmin_lt
  have hmax_le : γT ≤ (N : ℝ) * p.φT p.dMax :=
    (div_le_iff₀ (φT_dMax_pos hp)).mp (le_trans (p.«div_le_λT» γT) (Nat.ceil_le.mp hlo))
  exact ⟨hNpos, h1_lt_ρ, hγ_pos, hmin_lt, hmax_le⟩

private lemma isFeasibleP2_const_dMin (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hρ : p.ρT γT ≤ N) :
    p.IsFeasibleP2 γT N (fun _ ↦ p.dMin) := by
  rw [isFeasibleP2_iff]
  exact ⟨hN0, (isUniqueSolP2N_iff p γT _).mp
    (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin hρ) |>.1 |>
    (isSolP2N_iff p γT _).mp |>.1⟩

private lemma isFeasibleP2_const_equalDoseT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.IsFeasibleP2 γT N (fun _ ↦ p.equalDoseT γT N) ∧
      p.effectT (fun _ : Fin N ↦ p.equalDoseT γT N) = γT := by
  have hγ_nn : 0 ≤ γT :=
    le_trans (mul_nonneg (Nat.cast_nonneg N) (φT_nonneg hp hp.dMin_nonneg)) hmin
  have heff := effectT_const_equalDoseT hp hγ_nn hN0.ne'
  refine ⟨?_, heff⟩
  rw [isFeasibleP2_iff, isFeasibleP2N_iff, isBoxFeasible_iff]
  exact ⟨hN0, heff.ge, fun _ ↦ equalDoseT_mem_Icc hp hN0 hmin hmax⟩

private lemma isFeasibleP2_hypoDoseT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hN0 : 0 < N) (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.IsFeasibleP2 γT N (p.hypoDoseT γT N) ∧ p.effectT (p.hypoDoseT γT N) = γT := by
  have heff := effectT_hypoDoseT hp hmin hmax
  refine ⟨?_, heff⟩
  rw [isFeasibleP2_iff, isFeasibleP2N_iff]
  exact ⟨hN0, heff.ge, isBoxFeasible_hypoDoseT hp hmin hmax⟩

private lemma effectOAR_sub_ge_of_effectT_ge (hp : p.WellPosed) {γT : ℝ}
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hEq₁ : p.effectT d₁ = γT) (hGe₂ : γT ≤ p.effectT d₂) :
    p.β0 * p.δ ^ 2 * p.ωδ * ((∑ i, d₁ i) - ∑ i, d₂ i) ≤ p.effectOAR d₂ - p.effectOAR d₁ := by
  have h1 := effectOAR_eq_of_effectT_eq hp hEq₁
  have h2 := effectOAR_eq_of_effectT_eq hp (d := d₂) rfl
  have hpos : 0 < p.β0 * p.δ ^ 2 / p.βT :=
    div_pos (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hp.βT_pos
  have hγ_le : p.β0 * p.δ ^ 2 * γT / p.βT ≤ p.β0 * p.δ ^ 2 * p.effectT d₂ / p.βT := by
    rw [show p.β0 * p.δ ^ 2 * γT / p.βT = (p.β0 * p.δ ^ 2 / p.βT) * γT by ring,
      show p.β0 * p.δ ^ 2 * p.effectT d₂ / p.βT = (p.β0 * p.δ ^ 2 / p.βT) * p.effectT d₂ by ring]
    exact mul_le_mul_of_nonneg_left hGe₂ hpos.le
  linarith

private lemma effectOAR_lt_of_ωδ_pos_of_sum_gt (hp : p.WellPosed) {γT : ℝ} (hω : 0 < p.ωδ)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hEq₁ : p.effectT d₁ = γT) (hGe₂ : γT ≤ p.effectT d₂) (hsum : ∑ i, d₂ i < ∑ i, d₁ i) :
    p.effectOAR d₁ < p.effectOAR d₂ := by
  have hc : 0 < p.β0 * p.δ ^ 2 * p.ωδ := mul_pos (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hω
  have hdiff := effectOAR_sub_ge_of_effectT_ge hp hEq₁ hGe₂
  nlinarith

private lemma effectOAR_lt_of_ωδ_neg_of_sum_lt (hp : p.WellPosed) {γT : ℝ} (hω : p.ωδ < 0)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hEq₁ : p.effectT d₁ = γT) (hGe₂ : γT ≤ p.effectT d₂) (hsum : ∑ i, d₁ i < ∑ i, d₂ i) :
    p.effectOAR d₁ < p.effectOAR d₂ := by
  have hc : p.β0 * p.δ ^ 2 * p.ωδ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hω
  have hdiff := effectOAR_sub_ge_of_effectT_ge hp hEq₁ hGe₂
  nlinarith

private lemma ceil_eq_floor_add_one_of_not_nat {r : ℝ} (hr : 0 ≤ r) (hnot : ¬ ∃ m : ℕ, r = m) :
    ⌈r⌉₊ = ⌊r⌋₊ + 1 := by
  have hfl_lt : (⌊r⌋₊ : ℝ) < r :=
    lt_of_le_of_ne (Nat.floor_le hr) fun heq ↦ hnot ⟨⌊r⌋₊, heq.symm⟩
  have hr_lt : r < ((⌊r⌋₊ + 1 : ℕ) : ℝ) := by rw [Nat.cast_succ]; exact Nat.lt_floor_add_one r
  have hle : ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := Nat.ceil_le.mpr hr_lt.le
  have hgt : ⌊r⌋₊ < ⌈r⌉₊ := Nat.cast_lt.mp (lt_of_lt_of_le hfl_lt (Nat.le_ceil r))
  omega

end Helpers

/-! ### Section 1: Feasibility bounds, existence, and boundary regimes for `(P_2)` -/

section ExistenceAndBoundary

variable {p : LQParams}

/-- Every feasible pair `(N, d)` for `(P_2)` satisfies `\lambda_T \le N`. -/
theorem «λT_le_of_isFeasibleP2» (hp : p.WellPosed) {γT : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (hfeas : p.IsFeasibleP2 γT N d) :
    p.«λT» γT ≤ N := by
  rcases (p.isFeasibleP2_iff γT N d).mp hfeas with ⟨hN, hfeasN⟩
  rcases (p.isFeasibleP2N_iff γT d).mp hfeasN with ⟨hT, hdBox⟩
  rw [«λT_def»]
  exact max_le (by exact_mod_cast hN)
    ((div_le_iff₀ (φT_dMax_pos hp)).mpr (le_trans hT (effectT_le_mul_φT_dMax hp hdBox)))

private lemma «ceil_λT_le_of_isFeasibleP2» (hp : p.WellPosed) {γT : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (hfeas : p.IsFeasibleP2 γT N d) :
    ⌈p.«λT» γT⌉₊ ≤ N :=
  Nat.ceil_le.mpr («λT_le_of_isFeasibleP2» hp hfeas)

/-- Every global solution `(N, d)` of `(P_2)` also solves the fixed-fraction-count subproblem
`(P_2^N)`. -/
theorem isSolP2N_of_isSolP2 {γT : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (hsol : p.IsSolP2 γT N d) :
    p.IsSolP2N γT d := by
  rcases (p.isSolP2_iff γT N d).mp hsol with ⟨hfeas, hmin⟩
  rcases (p.isFeasibleP2_iff γT N d).mp hfeas with ⟨hN, hfeasN⟩
  rw [isSolP2N_iff]
  exact ⟨hfeasN, fun d' hd' ↦ hmin N d' ((p.isFeasibleP2_iff γT N d').mpr ⟨hN, hd'⟩)⟩

/-- Helper bounding `N \varphi_0(d_{\min}) \le E_{\mathrm{OAR}}(d')` whenever `\rho_T \le N \le N'`
and `d'` is `(P_2^{N'})`-feasible. -/
private lemma mul_φ0_dMin_le_effectOAR_of_ge (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    {N N' : ℕ} (hρ : p.ρT γT ≤ N) (hle : N ≤ N') {d' : Fin N' → ℝ}
    (hd' : p.IsFeasibleP2N γT d') :
    (N : ℝ) * p.φ0 p.dMin ≤ p.effectOAR d' := by
  have hρ_N' : p.ρT γT ≤ N' := le_trans hρ (Nat.cast_le.mpr hle)
  have hmin_N' : p.effectOAR (fun _ : Fin N' ↦ p.dMin) ≤ p.effectOAR d' :=
    ((p.isSolP2N_iff γT _).mp
      (((p.isUniqueSolP2N_iff γT _).mp
        (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin hρ_N')).1)).2 d' hd'
  rw [effectOAR_const] at hmin_N'
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (φ0_dMin_pos hp hdMin).le)
    hmin_N'

/-- When `d_{\min} > 0`, any optimal fraction count `N` for `(P_2)` satisfies
`N \le \lceil \rho_T \rceil`. -/
theorem le_ceil_ρT_of_isSolP2 (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ} {N : ℕ}
    {d : Fin N → ℝ} (hsol : p.IsSolP2 γT N d) :
    N ≤ ⌈p.ρT γT⌉₊ := by
  by_contra hgt
  push Not at hgt
  set N₀ : ℕ := ⌈p.ρT γT⌉₊
  have hρ_le_N : p.ρT γT ≤ N := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hgt.le)
  have hd_eq : d = fun _ ↦ p.dMin :=
    ((p.isUniqueSolP2N_iff γT _).mp (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin hρ_le_N)).2
      d (isSolP2N_of_isSolP2 hsol)
  have hfeas₀ : p.IsFeasibleP2 γT N₀ (fun _ ↦ p.dMin) :=
    isFeasibleP2_const_dMin hp hdMin (p.ceil_ρT_pos γT) (Nat.le_ceil _)
  have hle_OAR := ((p.isSolP2_iff γT N d).mp hsol).2 N₀ (fun _ ↦ p.dMin) hfeas₀
  rw [hd_eq, effectOAR_const, effectOAR_const] at hle_OAR
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hgt) (φ0_dMin_pos hp hdMin)]

/-- Existence of an optimal solution `(N, d)` to problem `(P_2)` for every target `\gamma_T` when
`d_{\min} > 0`. -/
theorem exists_isSolP2 (hp : p.WellPosed) (hdMin : 0 < p.dMin) (γT : ℝ) :
    ∃ (N : ℕ) (d : Fin N → ℝ), p.IsSolP2 γT N d := by
  classical
  set a : ℕ := ⌈p.«λT» γT⌉₊
  set b : ℕ := ⌈p.ρT γT⌉₊
  have hab : a ≤ b := Nat.ceil_mono (p.«λT_le_ρT» hp hdMin γT)
  have hex_N : ∀ n ∈ Finset.Icc a b, ∃ d : Fin n → ℝ, p.IsSolP2N γT d :=
    fun n hn ↦ exists_isSolP2N hp (Nat.ceil_le.mp (Finset.mem_Icc.mp hn).1)
  let dChoice : (n : ℕ) → Fin n → ℝ := fun n ↦
    if hn : n ∈ Finset.Icc a b then Classical.choose (hex_N n hn) else fun _ ↦ p.dMin
  have hdChoice_sol : ∀ n (hn : n ∈ Finset.Icc a b), p.IsSolP2N γT (dChoice n) := by
    intro n hn; dsimp only [dChoice]; simp only [hn, ↓reduceDIte]
    exact Classical.choose_spec (hex_N n hn)
  rcases Finset.exists_min_image (Finset.Icc a b) (fun n ↦ p.effectOAR (dChoice n))
    (Finset.nonempty_Icc.mpr hab) with ⟨N, hN_mem, hN_min⟩
  have hN_solN : p.IsSolP2N γT (dChoice N) := hdChoice_sol N hN_mem
  have hN_pos : 0 < N := lt_of_lt_of_le (p.«ceil_λT_pos» γT) (Finset.mem_Icc.mp hN_mem).1
  refine ⟨N, dChoice N, (p.isSolP2_iff γT N (dChoice N)).mpr ⟨(p.isFeasibleP2_iff γT N _).mpr
    ⟨hN_pos, (p.isSolP2N_iff γT _).mp hN_solN |>.1⟩, fun N' d' hd' ↦ ?_⟩⟩
  have ha_le : a ≤ N' := «ceil_λT_le_of_isFeasibleP2» hp hd'
  rcases le_or_gt N' b with hN'_le | hN'_gt
  · have hN'_mem : N' ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨ha_le, hN'_le⟩
    exact le_trans (hN_min N' hN'_mem)
      (((p.isSolP2N_iff γT _).mp (hdChoice_sol N' hN'_mem)).2 d'
        ((p.isFeasibleP2_iff γT N' d').mp hd').2)
  · have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    have hb_eq : dChoice b = fun _ ↦ p.dMin :=
      ((p.isUniqueSolP2N_iff γT _).mp
        (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin (Nat.le_ceil _))).2
        (dChoice b) (hdChoice_sol b hb_mem)
    have h1 : p.effectOAR (dChoice N) ≤ (b : ℝ) * p.φ0 p.dMin := by
      have := hN_min b hb_mem; rwa [hb_eq, effectOAR_const] at this
    exact le_trans h1 (mul_φ0_dMin_le_effectOAR_of_ge hp hdMin (Nat.le_ceil _) hN'_gt.le
      ((p.isFeasibleP2_iff γT N' d').mp hd').2)

/-- When `\lceil \lambda_T \rceil = \lceil \rho_T \rceil` (equivalently
`[\lambda_T, \rho_T) \cap \mathbb{N} = \emptyset`) and `d_{\min} > 0`, the constant minimum-dose
schedule of length `\lceil \rho_T \rceil` is the unique solution of `(P_2)`. -/
theorem «isUniqueSolP2_of_ceil_λT_eq_ceil_ρT» (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ = ⌈p.ρT γT⌉₊) :
    p.IsUniqueSolP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) := by
  set N₀ : ℕ := ⌈p.ρT γT⌉₊
  have hfeas₀ : p.IsFeasibleP2 γT N₀ (fun _ ↦ p.dMin) :=
    isFeasibleP2_const_dMin hp hdMin (p.ceil_ρT_pos γT) (Nat.le_ceil _)
  have hsol₀ : p.IsSolP2 γT N₀ (fun _ ↦ p.dMin) := by
    rw [isSolP2_iff]
    refine ⟨hfeas₀, fun N' d' hd' ↦ ?_⟩
    have hN₀_le : N₀ ≤ N' := hceil ▸ «ceil_λT_le_of_isFeasibleP2» hp hd'
    rw [effectOAR_const]
    exact mul_φ0_dMin_le_effectOAR_of_ge hp hdMin (Nat.le_ceil _) hN₀_le
      ((p.isFeasibleP2_iff γT N' d').mp hd').2
  rw [isUniqueSolP2_iff]
  refine ⟨hsol₀, fun N' d' hsol' ↦ ?_⟩
  have hlo : N₀ ≤ N' :=
    hceil ▸ «ceil_λT_le_of_isFeasibleP2» hp ((p.isSolP2_iff γT N' d').mp hsol').1
  have hN_eq : N' = N₀ := le_antisymm (le_ceil_ρT_of_isSolP2 hp hdMin hsol') hlo
  subst hN_eq
  have hd'_eq : d' = fun _ ↦ p.dMin :=
    ((p.isUniqueSolP2N_iff γT _).mp
      (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin (Nat.le_ceil _))).2
      d' (isSolP2N_of_isSolP2 hsol')
  rw [hd'_eq]

/-- When `\rho_T = 1` and `d_{\min} > 0`, the single-fraction minimum-dose schedule `(1, d_{\min})`
is the unique solution of `(P_2)`. -/
theorem isUniqueSolP2_of_ρT_eq_one (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hρ : p.ρT γT = 1) :
    p.IsUniqueSolP2 γT 1 (fun _ ↦ p.dMin) := by
  have hlam_eq : p.«λT» γT = 1 :=
    le_antisymm (hρ ▸ p.«λT_le_ρT» hp hdMin γT) (p.«one_le_λT» γT)
  have h := «isUniqueSolP2_of_ceil_λT_eq_ceil_ρT» hp hdMin (by rw [hlam_eq, hρ])
  rwa [hρ, Nat.ceil_one] at h


/-- When `\omega_\delta < 0`, `0 \le \gamma_T`, and only the nonnegativity lower bound
`0 \le d_i` is imposed (with no upper dose bound), the single-fraction schedule
`(1, \mathrm{quadRootT}(\gamma_T))` minimizes `E_{\mathrm{OAR}}(N, d)` among all `N \ge 1`
and `d \in [0, \infty)^N` satisfying `\gamma_T \le E_T(N, d)`. -/
theorem isSolP2_lowerBoundZero_of_ωδ_neg (hp : p.WellPosed) (hω : p.ωδ < 0) {γT : ℝ}
    (hγ : 0 ≤ γT) :
    (0 < 1 ∧ (∀ _ : Fin 1, 0 ≤ p.quadRootT γT) ∧
      γT ≤ p.effectT (fun _ : Fin 1 ↦ p.quadRootT γT)) ∧
    ∀ (N : ℕ) (d : Fin N → ℝ), 0 < N → (∀ i, 0 ≤ d i) → γT ≤ p.effectT d →
      p.effectOAR (fun _ : Fin 1 ↦ p.quadRootT γT) ≤ p.effectOAR d := by
  set r₁ : ℝ := p.quadRootT γT
  have hr₁_nn : 0 ≤ r₁ := quadRootT_nonneg hp hγ
  have heff₁ : p.effectT (fun _ : Fin 1 ↦ r₁) = γT := by
    rw [effectT_const, Nat.cast_one, one_mul, φT_quadRootT hp hγ]
  refine ⟨⟨Nat.zero_lt_one, fun _ ↦ hr₁_nn, heff₁.ge⟩, fun N d _ hd_nn hdT ↦ ?_⟩
  set S : ℝ := ∑ i, d i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hd_nn i
  have hsum_sq : ∑ i, (d i) ^ 2 ≤ S ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hd_nn j) hi) (hd_nn i)
  have hφ_le : p.φT r₁ ≤ p.φT S := by
    rw [φT_quadRootT hp hγ]
    refine le_trans hdT ?_
    rw [effectT_def, φT_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsum_sq hp.βT_pos.le) _
  have hr₁_le_S : r₁ ≤ S := (φT_le_φT hp hr₁_nn hS_nn).mp hφ_le
  have hdiff := effectOAR_sub_ge_of_effectT_ge hp heff₁ hdT
  have hsum₁ : (∑ _ : Fin 1, r₁) = r₁ := by simp
  rw [hsum₁] at hdiff
  have hneg : p.β0 * p.δ ^ 2 * p.ωδ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hω
  nlinarith

end ExistenceAndBoundary

/-! ### Section 2: Analytical solutions of `(P_2)` for nonempty `[\lambda_T, \rho_T)` -/

section ZeroOmega

variable {p : LQParams}

/-- When `\omega_\delta = 0`, `d_{\min} > 0`, and `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
a schedule `(N, d)` solves `(P_2)` if and only if it is feasible and attains exact tumor effect
`E_T(N, d) = \gamma_T`. -/
theorem isSolP2_iff_of_ωδ_eq_zero_of_ceil_lt (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) (hω : p.ωδ = 0) (N : ℕ) (d : Fin N → ℝ) :
    p.IsSolP2 γT N d ↔ p.IsFeasibleP2 γT N d ∧ p.effectT d = γT := by
  set N₁ : ℕ := ⌈p.«λT» γT⌉₊
  rcases bounds_of_mem_Ico_ceil hp hdMin le_rfl hceil with ⟨hN₁_pos, _, _, hN₁_min_lt, hN₁_max_le⟩
  rcases isFeasibleP2_const_equalDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le with ⟨hfeas₁, heff₁⟩
  have hpos : 0 < p.β0 * p.δ ^ 2 / p.βT :=
    div_pos (mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)) hp.βT_pos
  have hOAR_val : ∀ {M : ℕ} (x : Fin M → ℝ),
      p.effectOAR x = (p.β0 * p.δ ^ 2 / p.βT) * p.effectT x := by
    intro M x
    have h := effectOAR_eq_of_effectT_eq hp (d := x) rfl
    rw [hω] at h; linarith [show p.β0 * p.δ ^ 2 * p.effectT x / p.βT =
      (p.β0 * p.δ ^ 2 / p.βT) * p.effectT x by ring]
  constructor
  · intro hsol
    rcases (p.isSolP2_iff γT N d).mp hsol with ⟨hfeas, hmin⟩
    have hT_ge : γT ≤ p.effectT d :=
      ((p.isFeasibleP2N_iff γT d).mp ((p.isFeasibleP2_iff γT N d).mp hfeas).2).1
    have hle := hmin N₁ _ hfeas₁
    rw [hOAR_val d, hOAR_val _, heff₁] at hle
    exact ⟨hfeas, le_antisymm (le_of_mul_le_mul_left hle hpos) hT_ge⟩
  · rintro ⟨hfeas, hEq⟩
    rw [isSolP2_iff]
    refine ⟨hfeas, fun N' d' hd' ↦ ?_⟩
    rw [hOAR_val d, hOAR_val d', hEq]
    exact mul_le_mul_of_nonneg_left
      (((p.isFeasibleP2N_iff γT d').mp ((p.isFeasibleP2_iff γT N' d').mp hd').2).1) hpos.le

/-- When `\omega_\delta = 0`, `d_{\min} > 0`, `1 < \rho_T`, and
`\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`, a schedule `(N, d)` solves `(P_2)` if and only
if it is feasible and attains exact tumor effect `E_T(N, d) = \gamma_T`. -/
theorem isSolP2_iff_of_ωδ_eq_zero (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hρ : 1 < p.ρT γT) (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : p.ωδ = 0)
    (N : ℕ) (d : Fin N → ℝ) :
    p.IsSolP2 γT N d ↔ p.IsFeasibleP2 γT N d ∧ p.effectT d = γT := by
  have hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ :=
    lt_of_lt_of_le hfl
      (Nat.cast_le.mp ((Nat.floor_le (le_trans zero_le_one hρ.le)).trans (Nat.le_ceil _)))
  exact isSolP2_iff_of_ωδ_eq_zero_of_ceil_lt hp hdMin hceil hω N d

/-- When `\omega_\delta = 0`, `d_{\min} > 0`, `1 < \rho_T`, and
`\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`, the uniform schedule `equalDoseT` solves
`(P_2)` for every integer `N \in [\lceil \lambda_T \rceil, \lfloor \rho_T \rfloor]`. -/
theorem isSolP2_const_equalDoseT_of_ωδ_eq_zero (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hρ : 1 < p.ρT γT) (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : p.ωδ = 0) {N : ℕ}
    (hNlo : ⌈p.«λT» γT⌉₊ ≤ N) (hNhi : N ≤ ⌊p.ρT γT⌋₊) :
    p.IsSolP2 γT N (fun _ ↦ p.equalDoseT γT N) := by
  have hNpos : 0 < N := lt_of_lt_of_le (p.«ceil_λT_pos» γT) hNlo
  have hN_le_ρ : (N : ℝ) ≤ p.ρT γT :=
    le_trans (Nat.cast_le.mpr hNhi) (Nat.floor_le (le_trans zero_le_one (p.one_le_ρT γT)))
  have hmin : (N : ℝ) * p.φT p.dMin ≤ γT := by
    rwa [ρT_eq_div_of_one_lt hρ, le_div_iff₀ (φT_dMin_pos hp hdMin)] at hN_le_ρ
  have hmax : γT ≤ (N : ℝ) * p.φT p.dMax :=
    (div_le_iff₀ (φT_dMax_pos hp)).mp (le_trans (p.«div_le_λT» γT) (Nat.ceil_le.mp hNlo))
  rw [isSolP2_iff_of_ωδ_eq_zero hp hdMin hρ hfl hω]
  exact isFeasibleP2_const_equalDoseT hp hNpos hmin hmax

end ZeroOmega

/-! #### Positive-`\omega_\delta` regime -/

section PosOmega

variable {p : LQParams}

private lemma effectOAR_const_equalDoseT_lt_of_lt (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (hω : 0 < p.ωδ) {N N₁ : ℕ} (hNlo : ⌈p.«λT» γT⌉₊ ≤ N) (hlt : N < N₁)
    (hN₁_hi : N₁ < ⌈p.ρT γT⌉₊) {d : Fin N → ℝ} (hd : p.IsSolP2N γT d) :
    p.effectOAR (fun _ : Fin N₁ ↦ p.equalDoseT γT N₁) < p.effectOAR d := by
  rcases bounds_of_mem_Ico_ceil hp hdMin hNlo (lt_trans hlt hN₁_hi) with
    ⟨hN_pos, _, hγ_pos, hN_min_lt, hN_max_le⟩
  rcases bounds_of_mem_Ico_ceil hp hdMin (le_trans hNlo hlt.le) hN₁_hi with
    ⟨hN₁_pos, _, _, hN₁_min_lt, hN₁_max_le⟩
  have hd_eq : d = fun _ ↦ p.equalDoseT γT N :=
    (isSolP2NPlus_iff_eq_const_equalDoseT hp hN_pos hN_min_lt.le hN_max_le d).mp
      ((isSolP2N_iff_isSolP2NPlus hp hN_min_lt hω d).mp hd)
  rcases isFeasibleP2_const_equalDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le with ⟨_, heff₁⟩
  rcases isFeasibleP2_const_equalDoseT hp hN_pos hN_min_lt.le hN_max_le with ⟨_, heffN⟩
  rw [hd_eq]
  refine effectOAR_lt_of_ωδ_pos_of_sum_gt hp hω heff₁ heffN.ge ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_equalDoseT_lt_of_lt hp hγ_pos hN_pos hlt

private lemma nonNat_ρT_candidates_setup (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m) :
    ⌈p.ρT γT⌉₊ = ⌊p.ρT γT⌋₊ + 1 ∧
      0 < ⌊p.ρT γT⌋₊ ∧
      (⌊p.ρT γT⌋₊ : ℝ) * p.φT p.dMin < γT ∧
      γT ≤ (⌊p.ρT γT⌋₊ : ℝ) * p.φT p.dMax ∧
      p.IsFeasibleP2 γT ⌊p.ρT γT⌋₊ (fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊) ∧
      p.IsFeasibleP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) := by
  have hceil_eq : ⌈p.ρT γT⌉₊ = ⌊p.ρT γT⌋₊ + 1 :=
    ceil_eq_floor_add_one_of_not_nat (le_trans zero_le_one (p.one_le_ρT γT)) hnotNat
  have hN₁_lt_N₂ : ⌊p.ρT γT⌋₊ < ⌈p.ρT γT⌉₊ := by omega
  have hlam_le_N₁ : ⌈p.«λT» γT⌉₊ ≤ ⌊p.ρT γT⌋₊ := by omega
  rcases bounds_of_mem_Ico_ceil hp hdMin hlam_le_N₁ hN₁_lt_N₂ with
    ⟨hN₁_pos, _, _, hN₁_min_lt, hN₁_max_le⟩
  rcases isFeasibleP2_const_equalDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le with ⟨hfeas₁, _⟩
  exact ⟨hceil_eq, hN₁_pos, hN₁_min_lt, hN₁_max_le, hfeas₁,
    isFeasibleP2_const_dMin hp hdMin (p.ceil_ρT_pos γT) (Nat.le_ceil _)⟩

/-- Core integer-`\rho_T` uniqueness lemma requiring only `m \ge 2` and `\rho_T = m`. -/
private lemma isUniqueSolP2_of_ωδ_pos_of_ρT_nat_aux (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (hω : 0 < p.ωδ) {m : ℕ} (hm : 2 ≤ m) (hρ : p.ρT γT = m) :
    p.IsUniqueSolP2 γT m (fun _ ↦ p.dMin) := by
  have hm_pos : 0 < m := by omega
  have h1_lt_ρ : 1 < p.ρT γT := by rw [hρ]; exact_mod_cast hm
  have hceil_ρ : ⌈p.ρT γT⌉₊ = m := by rw [hρ, Nat.ceil_natCast]
  have hm_eff : (m : ℝ) * p.φT p.dMin = γT := by
    have h := ρT_eq_div_of_one_lt h1_lt_ρ; rw [hρ] at h
    exact (eq_div_iff (φT_dMin_pos hp hdMin).ne').mp h
  have hfeas_m : p.IsFeasibleP2 γT m (fun _ ↦ p.dMin) :=
    isFeasibleP2_const_dMin hp hdMin hm_pos hρ.le
  have heq_of_sol : ∀ {N' : ℕ} {d' : Fin N' → ℝ}, p.IsSolP2 γT N' d' →
      (⟨N', d'⟩ : Σ n, Fin n → ℝ) = ⟨m, fun _ ↦ p.dMin⟩ := by
    intro N' d' hsol'
    have hlo : ⌈p.«λT» γT⌉₊ ≤ N' :=
      «ceil_λT_le_of_isFeasibleP2» hp ((p.isSolP2_iff γT N' d').mp hsol').1
    have hhi : N' ≤ m := hceil_ρ ▸ le_ceil_ρT_of_isSolP2 hp hdMin hsol'
    have hsolN' : p.IsSolP2N γT d' := isSolP2N_of_isSolP2 hsol'
    rcases lt_or_eq_of_le hhi with hlt | hEq
    · exfalso
      rcases bounds_of_mem_Ico_ceil hp hdMin hlo (by omega : N' < ⌈p.ρT γT⌉₊) with
        ⟨hN'_pos, _, _, hN'_min_lt, hN'_max_le⟩
      have hd'_eq : d' = fun _ ↦ p.equalDoseT γT N' :=
        (isSolP2NPlus_iff_eq_const_equalDoseT hp hN'_pos hN'_min_lt.le hN'_max_le d').mp
          ((isSolP2N_iff_isSolP2NPlus hp hN'_min_lt hω d').mp hsolN')
      rcases isFeasibleP2_const_equalDoseT hp hN'_pos hN'_min_lt.le hN'_max_le with ⟨_, heffN'⟩
      have heff_m : p.effectT (fun _ : Fin m ↦ p.dMin) = γT := by rw [effectT_const, hm_eff]
      have hlt_OAR : p.effectOAR (fun _ : Fin m ↦ p.dMin) <
          p.effectOAR (fun _ : Fin N' ↦ p.equalDoseT γT N') := by
        refine effectOAR_lt_of_ωδ_pos_of_sum_gt hp hω heff_m heffN'.ge ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_equalDoseT_lt_mul_dMin hp hdMin hN'_pos hlt hm_eff
      rw [← hd'_eq] at hlt_OAR
      linarith [((p.isSolP2_iff γT N' d').mp hsol').2 m (fun _ ↦ p.dMin) hfeas_m]
    · subst hEq
      have hd'_eq : d' = fun _ ↦ p.dMin :=
        ((p.isUniqueSolP2N_iff γT _).mp
          (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin hρ.le)).2 d' hsolN'
      rw [hd'_eq]
  rcases exists_isSolP2 hp hdMin γT with ⟨N₀, d₀, hsol₀⟩
  obtain ⟨rfl, hd₀⟩ := Sigma.mk.inj (heq_of_sol hsol₀)
  rw [eq_of_heq hd₀] at hsol₀
  exact (p.isUniqueSolP2_iff γT _ _).mpr ⟨hsol₀, fun _ _ hsol' ↦ heq_of_sol hsol'⟩

/-- When `\omega_\delta > 0`, `d_{\min} > 0`, `\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`,
and `\rho_T = m \in \mathbb{N}` with `m \ge 2`, the constant minimum-dose schedule of length `m`
is the unique solution of `(P_2)`. -/
theorem isUniqueSolP2_of_ωδ_pos_of_ρT_nat (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : 0 < p.ωδ) {m : ℕ} (hm : 2 ≤ m)
    (hρ : p.ρT γT = m) :
    p.IsUniqueSolP2 γT m (fun _ ↦ p.dMin) := by
  have hlt_m : ⌈p.«λT» γT⌉₊ < m := by rwa [hρ, Nat.floor_natCast] at hfl
  have hm_add : 2 + 2 ≤ m + m :=
    Nat.add_le_add hm (Nat.succ_le_of_lt (lt_of_le_of_lt (p.«ceil_λT_pos» γT) hlt_m))
  exact isUniqueSolP2_of_ωδ_pos_of_ρT_nat_aux hp hdMin hω (by omega) hρ

/-- When `\omega_\delta > 0`, `d_{\min} > 0`, `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
and `\rho_T \notin \mathbb{N}`, every solution of `(P_2)` equals either
`(\lceil \rho_T \rceil, (d_{\min}, \dots, d_{\min}))` or
`(\lfloor \rho_T \rfloor, (\bar d_1, \dots, \bar d_1))`. -/
theorem eq_candidates_of_isSolP2_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) (hω : 0 < p.ωδ) (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m)
    {N : ℕ} {d : Fin N → ℝ} (hsol : p.IsSolP2 γT N d) :
    (⟨N, d⟩ : Σ n, Fin n → ℝ) = ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩ ∨
      (⟨N, d⟩ : Σ n, Fin n → ℝ) = ⟨⌊p.ρT γT⌋₊, fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊⟩ := by
  rcases nonNat_ρT_candidates_setup hp hdMin hceil hnotNat with
    ⟨hceil_eq, hN₁_pos, hN₁_min_lt, hN₁_max_le, hfeas₁, _⟩
  set N₁ : ℕ := ⌊p.ρT γT⌋₊
  set N₂ : ℕ := ⌈p.ρT γT⌉₊
  have hlo : ⌈p.«λT» γT⌉₊ ≤ N :=
    «ceil_λT_le_of_isFeasibleP2» hp ((p.isSolP2_iff γT N d).mp hsol).1
  have hhi : N ≤ N₂ := le_ceil_ρT_of_isSolP2 hp hdMin hsol
  have hsolN : p.IsSolP2N γT d := isSolP2N_of_isSolP2 hsol
  rcases eq_or_lt_of_le hhi with rfl | hlt_N₂
  · left
    have hd_eq : d = fun _ ↦ p.dMin :=
      ((p.isUniqueSolP2N_iff γT _).mp
        (isUniqueSolP2N_const_dMin_of_ρT_le hp hdMin (Nat.le_ceil _))).2 d hsolN
    rw [hd_eq]
  · right
    rcases eq_or_lt_of_le (by omega : N ≤ N₁) with rfl | hlt_N₁
    · have hd_eq : d = fun _ ↦ p.equalDoseT γT N₁ :=
        (isSolP2NPlus_iff_eq_const_equalDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le d).mp
          ((isSolP2N_iff_isSolP2NPlus hp hN₁_min_lt hω d).mp hsolN)
      rw [hd_eq]
    · exfalso
      have hlt_OAR :=
        effectOAR_const_equalDoseT_lt_of_lt hp hdMin hω hlo hlt_N₁ (by omega) hsolN
      linarith [((p.isSolP2_iff γT N d).mp hsol).2 N₁ _ hfeas₁]

/-- When `\omega_\delta > 0`, `d_{\min} > 0`, `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
and `\rho_T \notin \mathbb{N}`, the upper candidate
`(\lceil \rho_T \rceil, (d_{\min}, \dots, d_{\min}))` solves `(P_2)` if and only if its OAR effect
is at most that of the lower candidate `(\lfloor \rho_T \rfloor, (\bar d_1, \dots, \bar d_1))`. -/
theorem isSolP2_ceil_ρT_iff_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) (hω : 0 < p.ωδ) (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m) :
    p.IsSolP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) ↔
      (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin ≤
        (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊) := by
  rcases nonNat_ρT_candidates_setup hp hdMin hceil hnotNat with ⟨_, _, _, _, hfeas₁, hfeas₂⟩
  set N₁ : ℕ := ⌊p.ρT γT⌋₊
  set N₂ : ℕ := ⌈p.ρT γT⌉₊
  constructor
  · intro hsol₂
    have hle := ((p.isSolP2_iff γT N₂ _).mp hsol₂).2 N₁ _ hfeas₁
    rwa [effectOAR_const, effectOAR_const] at hle
  · intro hle
    rcases exists_isSolP2 hp hdMin γT with ⟨N₀, d₀, hsol₀⟩
    rcases eq_candidates_of_isSolP2_of_ωδ_pos hp hdMin hceil hω hnotNat hsol₀ with hcand | hcand
    · obtain ⟨rfl, hd⟩ := Sigma.mk.inj hcand; rwa [← eq_of_heq hd]
    · obtain ⟨rfl, hd⟩ := Sigma.mk.inj hcand
      rw [eq_of_heq hd] at hsol₀
      refine (p.isSolP2_iff γT N₂ _).mpr ⟨hfeas₂, fun N' d' hd' ↦ ?_⟩
      have hmin₁ := ((p.isSolP2_iff γT N₁ _).mp hsol₀).2 N' d' hd'
      rw [effectOAR_const] at hmin₁ ⊢
      exact le_trans hle hmin₁

/-- When `\omega_\delta > 0`, `d_{\min} > 0`, `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
and `\rho_T \notin \mathbb{N}`, the lower candidate
`(\lfloor \rho_T \rfloor, (\bar d_1, \dots, \bar d_1))` solves `(P_2)` if and only if its OAR
effect is at most that of `(\lceil \rho_T \rceil, (d_{\min}, \dots, d_{\min}))`. -/
theorem isSolP2_floor_ρT_iff_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) (hω : 0 < p.ωδ) (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m) :
    p.IsSolP2 γT ⌊p.ρT γT⌋₊ (fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊) ↔
      (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊) ≤
        (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin := by
  rcases nonNat_ρT_candidates_setup hp hdMin hceil hnotNat with ⟨_, _, _, _, hfeas₁, hfeas₂⟩
  set N₁ : ℕ := ⌊p.ρT γT⌋₊
  set N₂ : ℕ := ⌈p.ρT γT⌉₊
  constructor
  · intro hsol₁
    have hle := ((p.isSolP2_iff γT N₁ _).mp hsol₁).2 N₂ _ hfeas₂
    rwa [effectOAR_const, effectOAR_const] at hle
  · intro hle
    rcases exists_isSolP2 hp hdMin γT with ⟨N₀, d₀, hsol₀⟩
    rcases eq_candidates_of_isSolP2_of_ωδ_pos hp hdMin hceil hω hnotNat hsol₀ with hcand | hcand
    · obtain ⟨rfl, hd⟩ := Sigma.mk.inj hcand
      rw [eq_of_heq hd] at hsol₀
      refine (p.isSolP2_iff γT N₁ _).mpr ⟨hfeas₁, fun N' d' hd' ↦ ?_⟩
      have hmin₂ := ((p.isSolP2_iff γT N₂ _).mp hsol₀).2 N' d' hd'
      rw [effectOAR_const] at hmin₂ ⊢
      exact le_trans hle hmin₂
    · obtain ⟨rfl, hd⟩ := Sigma.mk.inj hcand; rwa [← eq_of_heq hd]

/-- When `\omega_\delta > 0`, `d_{\min} > 0`, `\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`,
`\rho_T \notin \mathbb{N}`, and the two hyperfractionated candidates have distinct OAR effects,
one of the two candidates is the unique solution of `(P_2)`. -/
theorem isUniqueSolP2_candidates_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : 0 < p.ωδ) (hnotNat : ¬ ∃ m : ℕ, p.ρT γT = m)
    (hne : (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin ≠
      (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊)) :
    p.IsUniqueSolP2 γT ⌈p.ρT γT⌉₊ (fun _ ↦ p.dMin) ∨
      p.IsUniqueSolP2 γT ⌊p.ρT γT⌋₊ (fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊) := by
  have hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ := ceil_lt_of_lt_floor hfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine (p.isUniqueSolP2_iff γT _ _).mpr
      ⟨(isSolP2_ceil_ρT_iff_of_ωδ_pos hp hdMin hceil hω hnotNat).mpr hlt.le, fun N' d' hsol' ↦ ?_⟩
    rcases eq_candidates_of_isSolP2_of_ωδ_pos hp hdMin hceil hω hnotNat hsol' with h | h
    · exact h
    · exfalso
      obtain ⟨rfl, hd'⟩ := Sigma.mk.inj h; rw [eq_of_heq hd'] at hsol'
      linarith [(isSolP2_floor_ρT_iff_of_ωδ_pos hp hdMin hceil hω hnotNat).mp hsol']
  · right
    refine (p.isUniqueSolP2_iff γT _ _).mpr
      ⟨(isSolP2_floor_ρT_iff_of_ωδ_pos hp hdMin hceil hω hnotNat).mpr hgt.le, fun N' d' hsol' ↦ ?_⟩
    rcases eq_candidates_of_isSolP2_of_ωδ_pos hp hdMin hceil hω hnotNat hsol' with h | h
    · exfalso
      obtain ⟨rfl, hd'⟩ := Sigma.mk.inj h; rw [eq_of_heq hd'] at hsol'
      linarith [(isSolP2_ceil_ρT_iff_of_ωδ_pos hp hdMin hceil hω hnotNat).mp hsol']
    · exact h

/-- When `\omega_\delta > 0` and `d_{\min} > 0`, every optimal fraction count `N` for `(P_2)`
satisfies `N = \lfloor \rho_T \rfloor` or `N = \lceil \rho_T \rceil`. -/
theorem mem_floor_or_ceil_ρT_of_isSolP2_of_ωδ_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (hω : 0 < p.ωδ) {N : ℕ} {d : Fin N → ℝ} (hsol : p.IsSolP2 γT N d) :
    N = ⌊p.ρT γT⌋₊ ∨ N = ⌈p.ρT γT⌉₊ := by
  rcases eq_or_lt_of_le (Nat.ceil_mono (p.«λT_le_ρT» hp hdMin γT)) with hceil_eq | hceil_lt
  · exact Or.inr (Sigma.mk.inj (((p.isUniqueSolP2_iff γT _ _).mp
      («isUniqueSolP2_of_ceil_λT_eq_ceil_ρT» hp hdMin hceil_eq)).2 N d hsol)).1
  · by_cases hnat : ∃ m : ℕ, p.ρT γT = m
    · rcases hnat with ⟨m, hm⟩
      have hceil_m : ⌈p.ρT γT⌉₊ = m := by rw [hm, Nat.ceil_natCast]
      have hm_ge2 : 2 ≤ m := by have := p.«ceil_λT_pos» γT; omega
      have huniq := isUniqueSolP2_of_ωδ_pos_of_ρT_nat_aux hp hdMin hω hm_ge2 hm
      exact Or.inr ((Sigma.mk.inj (((p.isUniqueSolP2_iff γT _ _).mp huniq).2 N d hsol)).1.trans
        hceil_m.symm)
    · rcases eq_candidates_of_isSolP2_of_ωδ_pos hp hdMin hceil_lt hω hnat hsol with h | h
      · exact Or.inr (Sigma.mk.inj h).1
      · exact Or.inl (Sigma.mk.inj h).1

end PosOmega

/-! #### Negative-`\omega_\delta` regime -/

section NegOmega

variable {p : LQParams}

private lemma sum_hypoDoseT_lt_of_isFeasibleP2_of_gt (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) {N' : ℕ} (hgt : ⌈p.«λT» γT⌉₊ < N')
    {d' : Fin N' → ℝ} (hd' : p.IsFeasibleP2 γT N' d') :
    ∑ i, p.hypoDoseT γT ⌈p.«λT» γT⌉₊ i < ∑ i, d' i := by
  set N₁ : ℕ := ⌈p.«λT» γT⌉₊
  set N₂ : ℕ := ⌈p.ρT γT⌉₊
  rcases bounds_of_mem_Ico_ceil hp hdMin le_rfl hceil with
    ⟨hN₁_pos, h1_lt_ρ, _, hN₁_min_lt, hN₁_max_le⟩
  rcases (p.isFeasibleP2N_iff γT d').mp ((p.isFeasibleP2_iff γT N' d').mp hd').2 with
    ⟨hT_ge, hd'Box⟩
  rcases lt_or_ge N' N₂ with hlt_N₂ | hge_N₂
  · rcases bounds_of_mem_Ico_ceil hp hdMin hgt.le hlt_N₂ with ⟨_, _, _, hN'_min_lt, hN'_max_le⟩
    exact lt_of_lt_of_le (sum_hypoDoseT_lt_of_lt hp hdMin hN₁_pos hgt hN'_min_lt.le hN₁_max_le)
      (sum_hypoDoseT_le_of_effectT_ge hp hN'_min_lt.le hN'_max_le hT_ge hd'Box)
  · have hsum_d'_ge : (N₂ : ℝ) * p.dMin ≤ ∑ i, d' i := by
      have hBox := (p.isBoxFeasible_iff d').mp hd'Box
      have hconst : (N' : ℝ) * p.dMin = ∑ _ : Fin N', p.dMin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge_N₂) hdMin.le)
        (hconst ▸ Finset.sum_le_sum fun i _ ↦ (hBox i).1)
    suffices hlt_min : ∑ i, p.hypoDoseT γT N₁ i < (N₂ : ℝ) * p.dMin from
      lt_of_lt_of_le hlt_min hsum_d'_ge
    have hN₂_eff_ge : γT ≤ (N₂ : ℝ) * p.φT p.dMin := by
      have hle : p.ρT γT ≤ N₂ := Nat.le_ceil _
      rwa [ρT_eq_div_of_one_lt h1_lt_ρ, div_le_iff₀ (φT_dMin_pos hp hdMin)] at hle
    rcases lt_or_ge ((N₁ : ℝ) * p.dMax) ((N₂ : ℝ) * p.dMin) with hcase1 | hcase2
    · have hBox₁ :=
        (p.isBoxFeasible_iff _).mp (isBoxFeasible_hypoDoseT hp hN₁_min_lt.le hN₁_max_le)
      have hconst : (N₁ : ℝ) * p.dMax = ∑ _ : Fin N₁, p.dMax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact lt_of_le_of_lt (hconst ▸ Finset.sum_le_sum fun i _ ↦ (hBox₁ i).2) hcase1
    · have hN₁_real : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_pos
      have hN₁_lt_N₂_real : (N₁ : ℝ) < N₂ := Nat.cast_lt.mpr hceil
      set v : ℝ := ((N₂ : ℝ) / N₁) * p.dMin
      have hv_box : p.IsBoxFeasible (fun _ : Fin N₁ ↦ v) :=
        (p.isBoxFeasible_iff _).mpr fun _ ↦
          ⟨le_mul_of_one_le_left hdMin.le ((one_le_div hN₁_real).mpr hN₁_lt_N₂_real.le), by
            rw [show v = ((N₂ : ℝ) * p.dMin) / N₁ by ring, div_le_iff₀ hN₁_real]; linarith⟩
      have hv_eff_gt : γT < p.effectT (fun _ : Fin N₁ ↦ v) := by
        rw [effectT_const, φT_def]
        have hdiff : (N₁ : ℝ) * (p.αT * v + p.βT * v ^ 2) - (N₂ : ℝ) * p.φT p.dMin =
            p.βT * (N₂ : ℝ) * (((N₂ : ℝ) - N₁) / N₁) * p.dMin ^ 2 := by
          dsimp only [v]; rw [φT_def]; field_simp; ring
        have hpos_diff : 0 < p.βT * (N₂ : ℝ) * (((N₂ : ℝ) - N₁) / N₁) * p.dMin ^ 2 := by
          have := hp.βT_pos; have : (0 : ℝ) < N₂ := lt_trans hN₁_real hN₁_lt_N₂_real
          have : 0 < (N₂ : ℝ) - N₁ := sub_pos.mpr hN₁_lt_N₂_real; positivity
        linarith
      have hlt_v := sum_hypoDoseT_lt_of_effectT_gt hp hN₁_min_lt.le hN₁_max_le hv_eff_gt hv_box
      have hsum_v : (∑ _ : Fin N₁, v) = (N₂ : ℝ) * p.dMin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [v]; field_simp
      rwa [hsum_v] at hlt_v

/-- When `\omega_\delta < 0`, `d_{\min} > 0`, and `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
the canonical hypofractionated schedule `hypoDoseT` of length `\lceil \lambda_T \rceil` solves
`(P_2)`. -/
theorem isSolP2_hypoDoseT_of_ωδ_neg_of_ceil_lt (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊) (hω : p.ωδ < 0) :
    p.IsSolP2 γT ⌈p.«λT» γT⌉₊ (p.hypoDoseT γT ⌈p.«λT» γT⌉₊) := by
  set N₁ : ℕ := ⌈p.«λT» γT⌉₊
  rcases bounds_of_mem_Ico_ceil hp hdMin le_rfl hceil with ⟨hN₁_pos, _, _, hN₁_min_lt, hN₁_max_le⟩
  rcases isFeasibleP2_hypoDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le with ⟨hfeas₁, heff₁⟩
  have hsolN₁ : p.IsSolP2N γT (p.hypoDoseT γT N₁) :=
    (isSolP2N_iff_isSolP2NMinus hp hN₁_min_lt hω _).mpr
      (isSolP2NMinus_hypoDoseT hp hN₁_min_lt.le hN₁_max_le)
  rw [isSolP2_iff]
  refine ⟨hfeas₁, fun N' d' hd' ↦ ?_⟩
  rcases eq_or_lt_of_le («ceil_λT_le_of_isFeasibleP2» hp hd') with rfl | hgt
  · exact ((p.isSolP2N_iff γT _).mp hsolN₁).2 d' ((p.isFeasibleP2_iff γT N₁ d').mp hd').2
  · exact (effectOAR_lt_of_ωδ_neg_of_sum_lt hp hω heff₁
      (((p.isFeasibleP2N_iff γT d').mp ((p.isFeasibleP2_iff γT N' d').mp hd').2).1)
      (sum_hypoDoseT_lt_of_isFeasibleP2_of_gt hp hdMin hceil hgt hd')).le

/-- When `\omega_\delta < 0`, `d_{\min} > 0`, `1 < \rho_T`, and
`\lceil \lambda_T \rceil < \lfloor \rho_T \rfloor`, the canonical hypofractionated schedule
`hypoDoseT` of length `\lceil \lambda_T \rceil` solves `(P_2)`. -/
theorem isSolP2_hypoDoseT_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hρ : 1 < p.ρT γT) (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : p.ωδ < 0) :
    p.IsSolP2 γT ⌈p.«λT» γT⌉₊ (p.hypoDoseT γT ⌈p.«λT» γT⌉₊) := by
  have hceil : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ :=
    lt_of_lt_of_le hfl
      (Nat.cast_le.mp ((Nat.floor_le (le_trans zero_le_one hρ.le)).trans (Nat.le_ceil _)))
  exact isSolP2_hypoDoseT_of_ωδ_neg_of_ceil_lt hp hdMin hceil hω

/-- Explicit two-level boundary solution of `(P_2)` in the `\omega_\delta < 0` regime when the
boundary-count ratio `ratioKT` at `N = \lceil \lambda_T \rceil` is a natural number `K`. -/
theorem isSolP2_twoLevelDose_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hρ : 1 < p.ρT γT) (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : p.ωδ < 0) {K : ℕ}
    (hK : (K : ℝ) = p.ratioKT γT ⌈p.«λT» γT⌉₊) :
    p.IsSolP2 γT ⌈p.«λT» γT⌉₊ (twoLevelDose p.dMin p.dMax ⌈p.«λT» γT⌉₊ K) := by
  rw [← p.hypoDoseT_eq_twoLevelDose γT ⌈p.«λT» γT⌉₊ hK]
  exact isSolP2_hypoDoseT_of_ωδ_neg hp hdMin hρ hfl hω

/-- Explicit three-level solution of `(P_2)` in the `\omega_\delta < 0` regime when the
boundary-count ratio `ratioKT` at `N = \lceil \lambda_T \rceil` is not a natural number. -/
theorem isSolP2_threeLevelDose_of_ωδ_neg (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hρ : 1 < p.ρT γT) (hfl : ⌈p.«λT» γT⌉₊ < ⌊p.ρT γT⌋₊) (hω : p.ωδ < 0)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT ⌈p.«λT» γT⌉₊) :
    p.IsSolP2 γT ⌈p.«λT» γT⌉₊
      (threeLevelDose p.dMin (p.dStarT γT ⌈p.«λT» γT⌉₊) p.dMax ⌈p.«λT» γT⌉₊
        ⌊p.ratioKT γT ⌈p.«λT» γT⌉₊⌋₊) := by
  rw [← p.hypoDoseT_eq_threeLevelDose γT ⌈p.«λT» γT⌉₊ hnot]
  exact isSolP2_hypoDoseT_of_ωδ_neg hp hdMin hρ hfl hω

/-- Unconditional uniqueness of the optimal fraction count in the hypofractionated regime:
whenever `\omega_\delta < 0` and `d_{\min} > 0`, every solution `(N, d)` of `(P_2)` has
`N = \lceil \lambda_T \rceil`. -/
theorem «eq_ceil_λT_of_isSolP2_of_ωδ_neg» (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hω : p.ωδ < 0) {N : ℕ} {d : Fin N → ℝ} (hsol : p.IsSolP2 γT N d) :
    N = ⌈p.«λT» γT⌉₊ := by
  rcases eq_or_lt_of_le (Nat.ceil_mono (p.«λT_le_ρT» hp hdMin γT)) with hceil_eq | hceil_lt
  · have huniq := «isUniqueSolP2_of_ceil_λT_eq_ceil_ρT» hp hdMin hceil_eq
    exact (Sigma.mk.inj (((p.isUniqueSolP2_iff γT _ _).mp huniq).2 N d hsol)).1.trans hceil_eq.symm
  · rcases (p.isSolP2_iff γT N d).mp hsol with ⟨hfeas, hmin⟩
    rcases eq_or_lt_of_le («ceil_λT_le_of_isFeasibleP2» hp hfeas) with hEq | hgt
    · exact hEq.symm
    · exfalso
      rcases bounds_of_mem_Ico_ceil hp hdMin le_rfl hceil_lt with
        ⟨hN₁_pos, _, _, hN₁_min_lt, hN₁_max_le⟩
      rcases isFeasibleP2_hypoDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le with ⟨hfeas₁, heff₁⟩
      have hOAR_lt := effectOAR_lt_of_ωδ_neg_of_sum_lt hp hω heff₁
        (((p.isFeasibleP2N_iff γT d).mp ((p.isFeasibleP2_iff γT N d).mp hfeas).2).1)
        (sum_hypoDoseT_lt_of_isFeasibleP2_of_gt hp hdMin hceil_lt hgt hfeas)
      linarith [hmin ⌈p.«λT» γT⌉₊ _ hfeas₁]

end NegOmega

/-! ### Section 3: Closed-form algorithmic solver for `(P_2)` -/

section AlgorithmicSolver

/-- Closed-form algorithmic solver returning an optimal pair `(N, d)` for `(P_2)` across all
parameter regimes and real target values `\gamma_T`. -/
noncomputable def solveP2 (p : LQParams) (γT : ℝ) : Σ N, Fin N → ℝ := by
  classical
  exact if ⌈p.«λT» γT⌉₊ = ⌈p.ρT γT⌉₊ then
    ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩
  else if 0 < p.ωδ then
    if ∃ m : ℕ, p.ρT γT = m then
      ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩
    else if (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin ≤
        (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊) then
      ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩
    else
      ⟨⌊p.ρT γT⌋₊, fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊⟩
  else if p.ωδ < 0 then
    ⟨⌈p.«λT» γT⌉₊, p.hypoDoseT γT ⌈p.«λT» γT⌉₊⟩
  else
    ⟨⌈p.«λT» γT⌉₊, fun _ ↦ p.equalDoseT γT ⌈p.«λT» γT⌉₊⟩

theorem solveP2_def (p : LQParams) (γT : ℝ) :
    p.solveP2 γT =
      by
        classical
        exact if ⌈p.«λT» γT⌉₊ = ⌈p.ρT γT⌉₊ then
          ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩
        else if 0 < p.ωδ then
          if ∃ m : ℕ, p.ρT γT = m then
            ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩
          else if (⌈p.ρT γT⌉₊ : ℝ) * p.φ0 p.dMin ≤
              (⌊p.ρT γT⌋₊ : ℝ) * p.φ0 (p.equalDoseT γT ⌊p.ρT γT⌋₊) then
            ⟨⌈p.ρT γT⌉₊, fun _ ↦ p.dMin⟩
          else
            ⟨⌊p.ρT γT⌋₊, fun _ ↦ p.equalDoseT γT ⌊p.ρT γT⌋₊⟩
        else if p.ωδ < 0 then
          ⟨⌈p.«λT» γT⌉₊, p.hypoDoseT γT ⌈p.«λT» γT⌉₊⟩
        else
          ⟨⌈p.«λT» γT⌉₊, fun _ ↦ p.equalDoseT γT ⌈p.«λT» γT⌉₊⟩ := rfl

variable {p : LQParams}

/-- The algorithmic solver `solveP2` produces a global solution of `(P_2)` for every real target
`\gamma_T` whenever the parameters are well-posed and `d_{\min} > 0`. -/
theorem isSolP2_solveP2 (hp : p.WellPosed) (hdMin : 0 < p.dMin) (γT : ℝ) :
    p.IsSolP2 γT (p.solveP2 γT).1 (p.solveP2 γT).2 := by
  classical
  change (fun s : Σ N, Fin N → ℝ ↦ p.IsSolP2 γT s.1 s.2) (p.solveP2 γT)
  rw [solveP2_def]
  have hceil_le : ⌈p.«λT» γT⌉₊ ≤ ⌈p.ρT γT⌉₊ := Nat.ceil_mono (p.«λT_le_ρT» hp hdMin γT)
  split_ifs with hEq hω_pos hnat hcmp hω_neg
  · exact ((p.isUniqueSolP2_iff γT _ _).mp
      («isUniqueSolP2_of_ceil_λT_eq_ceil_ρT» hp hdMin hEq)).1
  · have hceil_lt : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ := lt_of_le_of_ne hceil_le hEq
    rcases hnat with ⟨m, hm⟩
    have hceil_m : ⌈p.ρT γT⌉₊ = m := by rw [hm, Nat.ceil_natCast]
    have hm_ge2 : 2 ≤ m := by have := p.«ceil_λT_pos» γT; omega
    dsimp only; rw [hceil_m]
    exact ((p.isUniqueSolP2_iff γT _ _).mp
      (isUniqueSolP2_of_ωδ_pos_of_ρT_nat_aux hp hdMin hω_pos hm_ge2 hm)).1
  · exact (isSolP2_ceil_ρT_iff_of_ωδ_pos hp hdMin (lt_of_le_of_ne hceil_le hEq) hω_pos hnat).mpr
      hcmp
  · push Not at hcmp
    exact (isSolP2_floor_ρT_iff_of_ωδ_pos hp hdMin (lt_of_le_of_ne hceil_le hEq) hω_pos hnat).mpr
      hcmp.le
  · exact isSolP2_hypoDoseT_of_ωδ_neg_of_ceil_lt hp hdMin (lt_of_le_of_ne hceil_le hEq) hω_neg
  · have hceil_lt : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ := lt_of_le_of_ne hceil_le hEq
    have hω_zero : p.ωδ = 0 := le_antisymm (not_lt.mp hω_pos) (not_lt.mp hω_neg)
    rcases bounds_of_mem_Ico_ceil hp hdMin le_rfl hceil_lt with
      ⟨hN₁_pos, _, _, hN₁_min_lt, hN₁_max_le⟩
    dsimp only
    rw [isSolP2_iff_of_ωδ_eq_zero_of_ceil_lt hp hdMin hceil_lt hω_zero]
    exact isFeasibleP2_const_equalDoseT hp hN₁_pos hN₁_min_lt.le hN₁_max_le

end AlgorithmicSolver

/-! ### Section 4: Biologically equivalent treatments and Problem `(P_3)` -/

section EquivalentTreatments

variable {p : LQParams}

/-- Two constant-dose schedules `(r_1, \dots, r_1)` of length `N_1` and `(r_2, \dots, r_2)` of
length `N_2` are biologically equivalent for the tumor if and only if
`N_1 \varphi_T(r_1) = N_2 \varphi_T(r_2)`. -/
theorem bioEquiv_const_iff (N₁ N₂ : ℕ) (r₁ r₂ : ℝ) :
    p.BioEquiv (fun _ : Fin N₁ ↦ r₁) (fun _ : Fin N₂ ↦ r₂) ↔
      (N₁ : ℝ) * p.φT r₁ = (N₂ : ℝ) * p.φT r₂ := by
  rw [bioEquiv_iff, effectT_const, effectT_const]

private lemma isFeasibleP2_of_isFeasibleP3 {γT : ℝ} {N : ℕ} {d : Fin N → ℝ}
    (hfeas : p.IsFeasibleP3 γT N d) :
    p.IsFeasibleP2 γT N d := by
  rcases (p.isFeasibleP3_iff γT N d).mp hfeas with ⟨hN, hdEq⟩
  rcases (p.mem_feasibleEqP2N_iff γT d).mp hdEq with ⟨hEq, hBox⟩
  exact (p.isFeasibleP2_iff γT N d).mpr ⟨hN, (p.isFeasibleP2N_iff γT d).mpr ⟨hEq.ge, hBox⟩⟩

private lemma sum_hypoDoseT_lt_of_isFeasibleP3_of_gt (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} {N' : ℕ} (hgt : ⌈p.«λT» γT⌉₊ < N') {d' : Fin N' → ℝ}
    (hd' : p.IsFeasibleP3 γT N' d') :
    ∑ i, p.hypoDoseT γT ⌈p.«λT» γT⌉₊ i < ∑ i, d' i := by
  rcases (p.mem_feasibleEqP2N_iff γT d').mp ((p.isFeasibleP3_iff γT N' d').mp hd').2 with
    ⟨hEq, hd'Box⟩
  have hN'_min_le : (N' : ℝ) * p.φT p.dMin ≤ γT := hEq ▸ mul_φT_dMin_le_effectT hp hd'Box
  have hN'_le_ρ : (N' : ℝ) ≤ p.ρT γT := by
    rw [ρT_def]; exact le_max_of_le_right ((le_div_iff₀ (φT_dMin_pos hp hdMin)).mpr hN'_min_le)
  have hceil_lt : ⌈p.«λT» γT⌉₊ < ⌈p.ρT γT⌉₊ :=
    lt_of_lt_of_le hgt (Nat.cast_le.mp (le_trans hN'_le_ρ (Nat.le_ceil _)))
  exact sum_hypoDoseT_lt_of_isFeasibleP2_of_gt hp hdMin hceil_lt hgt
    (isFeasibleP2_of_isFeasibleP3 hd')

/-- When `d_{\min} > 0`, `\varphi_T(d_{\min}) \le \gamma_T`, and
`\lceil \lambda_T \rceil \le \lfloor \rho_T \rfloor`, the canonical hypofractionated schedule
`hypoDoseT` of length `\lceil \lambda_T \rceil` solves the minimum-total-dose equivalent treatment
problem `(P_3)`. -/
theorem isSolP3_hypoDoseT (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hmin : p.φT p.dMin ≤ γT) (hle : ⌈p.«λT» γT⌉₊ ≤ ⌊p.ρT γT⌋₊) :
    p.IsSolP3 γT ⌈p.«λT» γT⌉₊ (p.hypoDoseT γT ⌈p.«λT» γT⌉₊) := by
  set N₁ : ℕ := ⌈p.«λT» γT⌉₊
  have hρ_eq : p.ρT γT = γT / p.φT p.dMin := by
    rw [ρT_def]; exact max_eq_right ((one_le_div (φT_dMin_pos hp hdMin)).mpr hmin)
  have hN₁_le_ρ : (N₁ : ℝ) ≤ p.ρT γT :=
    le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (le_trans zero_le_one (p.one_le_ρT γT)))
  have hmin_N₁ : (N₁ : ℝ) * p.φT p.dMin ≤ γT := by
    rwa [hρ_eq, le_div_iff₀ (φT_dMin_pos hp hdMin)] at hN₁_le_ρ
  have hmax_N₁ : γT ≤ (N₁ : ℝ) * p.φT p.dMax :=
    (div_le_iff₀ (φT_dMax_pos hp)).mp (le_trans (p.«div_le_λT» γT) (Nat.le_ceil _))
  rcases (p.isSolP2NMinus_iff γT _).mp (isSolP2NMinus_hypoDoseT hp hmin_N₁ hmax_N₁) with
    ⟨hmem₁, hmin_fixed⟩
  rw [isSolP3_iff]
  refine ⟨(p.isFeasibleP3_iff γT N₁ _).mpr ⟨p.«ceil_λT_pos» γT, hmem₁⟩, fun N' d' hd' ↦ ?_⟩
  rcases eq_or_lt_of_le («ceil_λT_le_of_isFeasibleP2» hp (isFeasibleP2_of_isFeasibleP3 hd')) with
    rfl | hgt
  · exact hmin_fixed d' ((p.isFeasibleP3_iff γT N₁ d').mp hd').2
  · exact (sum_hypoDoseT_lt_of_isFeasibleP3_of_gt hp hdMin hgt hd').le

/-- Explicit two-level boundary solution of `(P_3)` when `d_{\min} > 0`,
`\varphi_T(d_{\min}) \le \gamma_T`, `\lceil \lambda_T \rceil \le \lfloor \rho_T \rfloor`, and the
boundary-count ratio `ratioKT` at `N = \lceil \lambda_T \rceil` is a natural number `K`. -/
theorem isSolP3_twoLevelDose (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hmin : p.φT p.dMin ≤ γT) (hle : ⌈p.«λT» γT⌉₊ ≤ ⌊p.ρT γT⌋₊) {K : ℕ}
    (hK : (K : ℝ) = p.ratioKT γT ⌈p.«λT» γT⌉₊) :
    p.IsSolP3 γT ⌈p.«λT» γT⌉₊ (twoLevelDose p.dMin p.dMax ⌈p.«λT» γT⌉₊ K) := by
  rw [← p.hypoDoseT_eq_twoLevelDose γT ⌈p.«λT» γT⌉₊ hK]
  exact isSolP3_hypoDoseT hp hdMin hmin hle

/-- Explicit three-level solution of `(P_3)` when `d_{\min} > 0`,
`\varphi_T(d_{\min}) \le \gamma_T`, `\lceil \lambda_T \rceil \le \lfloor \rho_T \rfloor`, and the
boundary-count ratio `ratioKT` at `N = \lceil \lambda_T \rceil` is not a natural number. -/
theorem isSolP3_threeLevelDose (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    (hmin : p.φT p.dMin ≤ γT) (hle : ⌈p.«λT» γT⌉₊ ≤ ⌊p.ρT γT⌋₊)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT ⌈p.«λT» γT⌉₊) :
    p.IsSolP3 γT ⌈p.«λT» γT⌉₊
      (threeLevelDose p.dMin (p.dStarT γT ⌈p.«λT» γT⌉₊) p.dMax ⌈p.«λT» γT⌉₊
        ⌊p.ratioKT γT ⌈p.«λT» γT⌉₊⌋₊) := by
  rw [← p.hypoDoseT_eq_threeLevelDose γT ⌈p.«λT» γT⌉₊ hnot]
  exact isSolP3_hypoDoseT hp hdMin hmin hle

/-- Every solution `(N, d)` of `(P_3)` when `d_{\min} > 0` has fraction count
`N = \lceil \lambda_T \rceil` and solves the fixed-fraction-count total-dose minimization problem
`(P_2^{N,-})`. -/
theorem «eq_ceil_λT_and_isSolP2NMinus_of_isSolP3» (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} {N : ℕ} {d : Fin N → ℝ} (hsol : p.IsSolP3 γT N d) :
    N = ⌈p.«λT» γT⌉₊ ∧ p.IsSolP2NMinus γT d := by
  rcases (p.isSolP3_iff γT N d).mp hsol with ⟨hfeas, hmin_all⟩
  rcases (p.isFeasibleP3_iff γT N d).mp hfeas with ⟨hN_pos, hd_mem⟩
  refine ⟨?_, (p.isSolP2NMinus_iff γT d).mpr
    ⟨hd_mem, fun d' hd' ↦ hmin_all N d' ((p.isFeasibleP3_iff γT N d').mpr ⟨hN_pos, hd'⟩)⟩⟩
  rcases eq_or_lt_of_le («ceil_λT_le_of_isFeasibleP2» hp (isFeasibleP2_of_isFeasibleP3 hfeas)) with
    hEq | hgt
  · exact hEq.symm
  · exfalso
    set N₁ : ℕ := ⌈p.«λT» γT⌉₊
    rcases (p.mem_feasibleEqP2N_iff γT d).mp hd_mem with ⟨hEq_d, hd_box⟩
    have hN_min_le : (N : ℝ) * p.φT p.dMin ≤ γT := hEq_d ▸ mul_φT_dMin_le_effectT hp hd_box
    have hN₁_min_le : (N₁ : ℝ) * p.φT p.dMin ≤ γT :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt.le) (φT_dMin_pos hp hdMin).le)
        hN_min_le
    have hN₁_max_le : γT ≤ (N₁ : ℝ) * p.φT p.dMax :=
      (div_le_iff₀ (φT_dMax_pos hp)).mp (le_trans (p.«div_le_λT» γT) (Nat.le_ceil _))
    have hfeas₁ : p.IsFeasibleP3 γT N₁ (p.hypoDoseT γT N₁) :=
      (p.isFeasibleP3_iff γT N₁ _).mpr ⟨p.«ceil_λT_pos» γT, (p.mem_feasibleEqP2N_iff γT _).mpr
        ⟨effectT_hypoDoseT hp hN₁_min_le hN₁_max_le,
          isBoxFeasible_hypoDoseT hp hN₁_min_le hN₁_max_le⟩⟩
    linarith [sum_hypoDoseT_lt_of_isFeasibleP3_of_gt hp hdMin hgt hfeas,
      hmin_all N₁ (p.hypoDoseT γT N₁) hfeas₁]

end EquivalentTreatments

end LQParams

end Papers.arxiv_2102_08237
