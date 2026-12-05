module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.Defs
import Mathlib.Tactic.Positivity

/-!
# Canonical Dose Schedules, Optimization Problems, and Invariance

This module defines two-level and three-level hypofractionated dose schedules, the radiotherapy
optimization problems `(P_1)`, `(P_1^N)`, `(P_1^{N,\pm})`, `(P_2)`, `(P_2^N)`,
`(P_2^{N,\pm})`, and `(P_3)`, permutation invariance and non-uniqueness results, and the
baseline clinical parameter witness.

## Main declarations

- `Papers.«arxiv-2102.08237».twoLevelDose`, `Papers.«arxiv-2102.08237».threeLevelDose`,
  `Papers.«arxiv-2102.08237».LQParams.hypoDoseOAR`, `Papers.«arxiv-2102.08237».LQParams.hypoDoseT`:
  boundary-structured hypofractionated dose schedules.
- `Papers.«arxiv-2102.08237».LQParams.IsSolP1N`, `Papers.«arxiv-2102.08237».LQParams.IsSolP1`,
  `Papers.«arxiv-2102.08237».LQParams.IsSolP1NPlus`,
  `Papers.«arxiv-2102.08237».LQParams.IsSolP1NMinus`,
  `Papers.«arxiv-2102.08237».LQParams.IsSolP2N`, `Papers.«arxiv-2102.08237».LQParams.IsSolP2`,
  `Papers.«arxiv-2102.08237».LQParams.IsSolP2NPlus`,
  `Papers.«arxiv-2102.08237».LQParams.IsSolP2NMinus`,
  `Papers.«arxiv-2102.08237».LQParams.BioEquiv`, `Papers.«arxiv-2102.08237».LQParams.IsSolP3`:
  problem formulations, permutation invariance, and non-uniqueness results.
- `Papers.«arxiv-2102.08237».clinicalParams`: concrete clinical parameter witness.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  equations `E1`, `E690`, `E2`, `E200`, `E210`, `E400`, `K`, `K2`, `E500`, `E695`, `E710`, `E720`,
  `E730`, `E740`, `E750`, `E800`; Remark `R-1`(b), Remark `R100`(a), Example `ejemplo1`, Section
  `EQTR`.

## Formalization notes

None in the definitions.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators
/-! ### Canonical two-level and three-level dose schedules -/

/-- Two-level boundary schedule with `K` doses equal to `d_{\min}` and `N - K` doses equal to
`d_{\max}`. -/
def twoLevelDose (dMin dMax : ℝ) (N K : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 < K then dMin else dMax

/-- Three-level schedule with `K` doses equal to `d_{\min}`, one intermediate dose `d^*`, and
`N - K - 1` doses equal to `d_{\max}`. -/
def threeLevelDose (dMin dStar dMax : ℝ) (N K : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 < K then dMin else if i.1 = K then dStar else dMax

theorem twoLevelDose_apply (dMin dMax : ℝ) (N K : ℕ) (i : Fin N) :
    twoLevelDose dMin dMax N K i = if i.1 < K then dMin else dMax := rfl

theorem threeLevelDose_apply (dMin dStar dMax : ℝ) (N K : ℕ) (i : Fin N) :
    threeLevelDose dMin dStar dMax N K i =
      if i.1 < K then dMin else if i.1 = K then dStar else dMax := rfl

private lemma card_fin_lt (N K : ℕ) (hK : K ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.1 < K)).card = K := by
  let e : Fin K ≃ {i : Fin N // i.1 < K} :=
    { toFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hK⟩, j.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

private lemma card_fin_not_lt (N K : ℕ) (hK : K ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < K)).card = N - K := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun i : Fin N ↦ i.1 < K)
  rw [card_fin_lt N K hK, Finset.card_univ, Fintype.card_fin] at hadd
  omega

private lemma card_fin_eq (N K : ℕ) (hK : K < N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.1 = K)).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin N ↦ i.1 = K) = {⟨K, hK⟩} := by
    ext i
    simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

private lemma card_fin_gt (N K : ℕ) (hK : K < N) :
    (Finset.univ.filter (fun i : Fin N ↦ K < i.1)).card = N - K - 1 := by
  have hsub : Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < K) =
      (Finset.univ.filter (fun i : Fin N ↦ i.1 = K)) ∪
        (Finset.univ.filter (fun i : Fin N ↦ K < i.1)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N ↦ i.1 = K))
      (Finset.univ.filter (fun i : Fin N ↦ K < i.1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hcard := congrArg Finset.card hsub
  rw [card_fin_not_lt N K hK.le, Finset.card_union_of_disjoint hdisj, card_fin_eq N K hK] at hcard
  omega

/-- Summing any real function over a two-level dose schedule. -/
theorem sum_comp_twoLevelDose (f : ℝ → ℝ) (dMin dMax : ℝ) {N K : ℕ} (hK : K ≤ N) :
    ∑ i : Fin N, f (twoLevelDose dMin dMax N K i) = K * f dMin + (N - K : ℕ) * f dMax := by
  have hfun : (fun i : Fin N ↦ f (twoLevelDose dMin dMax N K i)) =
      fun i ↦ if i.1 < K then f dMin else f dMax := by
    ext i
    simp only [twoLevelDose_apply]
    split_ifs <;> rfl
  rw [hfun, Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_fin_lt N K hK,
    card_fin_not_lt N K hK, nsmul_eq_mul, nsmul_eq_mul]

/-- Summing any real function over a three-level dose schedule. -/
theorem sum_comp_threeLevelDose (f : ℝ → ℝ) (dMin dStar dMax : ℝ) {N K : ℕ} (hK : K < N) :
    ∑ i : Fin N, f (threeLevelDose dMin dStar dMax N K i) =
      K * f dMin + f dStar + (N - K - 1 : ℕ) * f dMax := by
  have hfun : (fun i : Fin N ↦ f (threeLevelDose dMin dStar dMax N K i)) =
      fun i ↦ if i.1 < K then f dMin else if i.1 = K then f dStar else f dMax := by
    ext i
    simp only [threeLevelDose_apply]
    split_ifs <;> rfl
  rw [hfun, Finset.sum_ite, Finset.sum_const, card_fin_lt N K hK.le, nsmul_eq_mul]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hf1 : (Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < K)).filter (fun i : Fin N ↦ i.1 = K) =
      Finset.univ.filter (fun i : Fin N ↦ i.1 = K) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hf2 : (Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < K)).filter (fun i : Fin N ↦ ¬ i.1 = K) =
      Finset.univ.filter (fun i : Fin N ↦ K < i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hf1, hf2, card_fin_eq N K hK, card_fin_gt N K hK, one_nsmul, nsmul_eq_mul]
  ring

/-- Total dose of a two-level dose schedule. -/
theorem sum_twoLevelDose (dMin dMax : ℝ) {N K : ℕ} (hK : K ≤ N) :
    ∑ i : Fin N, twoLevelDose dMin dMax N K i = K * dMin + (N - K : ℕ) * dMax :=
  sum_comp_twoLevelDose id dMin dMax hK

/-- Sum of squared doses of a two-level dose schedule. -/
theorem sum_sq_twoLevelDose (dMin dMax : ℝ) {N K : ℕ} (hK : K ≤ N) :
    ∑ i : Fin N, (twoLevelDose dMin dMax N K i) ^ 2 = K * dMin ^ 2 + (N - K : ℕ) * dMax ^ 2 :=
  sum_comp_twoLevelDose (fun x ↦ x ^ 2) dMin dMax hK

/-- Total dose of a three-level dose schedule. -/
theorem sum_threeLevelDose (dMin dStar dMax : ℝ) {N K : ℕ} (hK : K < N) :
    ∑ i : Fin N, threeLevelDose dMin dStar dMax N K i =
      K * dMin + dStar + (N - K - 1 : ℕ) * dMax :=
  sum_comp_threeLevelDose id dMin dStar dMax hK

/-- Sum of squared doses of a three-level dose schedule. -/
theorem sum_sq_threeLevelDose (dMin dStar dMax : ℝ) {N K : ℕ} (hK : K < N) :
    ∑ i : Fin N, (threeLevelDose dMin dStar dMax N K i) ^ 2 =
      K * dMin ^ 2 + dStar ^ 2 + (N - K - 1 : ℕ) * dMax ^ 2 :=
  sum_comp_threeLevelDose (fun x ↦ x ^ 2) dMin dStar dMax hK

/-! ### Problem definitions, hypofractionated schedules, and invariance -/

namespace LQParams

/-- Box feasibility predicate `d_{\min} \le d_i \le d_{\max}` for all `i`. -/
def IsBoxFeasible (p : LQParams) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  ∀ i, p.dMin ≤ d i ∧ d i ≤ p.dMax

theorem isBoxFeasible_iff (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    p.IsBoxFeasible d ↔ ∀ i, p.dMin ≤ d i ∧ d i ≤ p.dMax := Iff.rfl

/-- Tumor effect of a two-level boundary schedule. -/
theorem effectT_twoLevelDose (p : LQParams) {N K : ℕ} (hK : K ≤ N) :
    p.effectT (twoLevelDose p.dMin p.dMax N K) = K * p.φT p.dMin + (N - K : ℕ) * p.φT p.dMax := by
  rw [effectT_eq_sum_φT]
  exact sum_comp_twoLevelDose p.φT p.dMin p.dMax hK

/-- OAR effect of a two-level boundary schedule. -/
theorem effectOAR_twoLevelDose (p : LQParams) {N K : ℕ} (hK : K ≤ N) :
    p.effectOAR (twoLevelDose p.dMin p.dMax N K) =
      K * p.φ0 p.dMin + (N - K : ℕ) * p.φ0 p.dMax := by
  rw [effectOAR_eq_sum_φ0]
  exact sum_comp_twoLevelDose p.φ0 p.dMin p.dMax hK

/-- Every two-level schedule between `d_{\min}` and `d_{\max}` is box-feasible. -/
theorem isBoxFeasible_twoLevelDose {p : LQParams} (hp : p.WellPosed) (N K : ℕ) :
    p.IsBoxFeasible (twoLevelDose p.dMin p.dMax N K) := by
  intro i
  rw [twoLevelDose_apply]
  split_ifs
  · exact ⟨le_rfl, hp.dMin_le_dMax⟩
  · exact ⟨hp.dMin_le_dMax, le_rfl⟩

/-- Tumor effect of a three-level schedule. -/
theorem effectT_threeLevelDose (p : LQParams) (dStar : ℝ) {N K : ℕ} (hK : K < N) :
    p.effectT (threeLevelDose p.dMin dStar p.dMax N K) =
      K * p.φT p.dMin + p.φT dStar + (N - K - 1 : ℕ) * p.φT p.dMax := by
  rw [effectT_eq_sum_φT]
  exact sum_comp_threeLevelDose p.φT p.dMin dStar p.dMax hK

/-- OAR effect of a three-level schedule. -/
theorem effectOAR_threeLevelDose (p : LQParams) (dStar : ℝ) {N K : ℕ} (hK : K < N) :
    p.effectOAR (threeLevelDose p.dMin dStar p.dMax N K) =
      K * p.φ0 p.dMin + p.φ0 dStar + (N - K - 1 : ℕ) * p.φ0 p.dMax := by
  rw [effectOAR_eq_sum_φ0]
  exact sum_comp_threeLevelDose p.φ0 p.dMin dStar p.dMax hK

/-- A three-level schedule is box-feasible whenever `d^* \in [d_{\min}, d_{\max}]`. -/
theorem isBoxFeasible_threeLevelDose {p : LQParams} (hp : p.WellPosed) {dStar : ℝ}
    (hStar : dStar ∈ Set.Icc p.dMin p.dMax) (N K : ℕ) :
    p.IsBoxFeasible (threeLevelDose p.dMin dStar p.dMax N K) := by
  intro i
  rw [threeLevelDose_apply]
  split_ifs
  · exact ⟨le_rfl, hp.dMin_le_dMax⟩
  · exact hStar
  · exact ⟨hp.dMin_le_dMax, le_rfl⟩

/-- Real boundary-count ratio for `(P_1^{N,-})`,
`(N \varphi_0(d_{\max}) - \gamma_{\mathrm{OAR}}) / (\varphi_0(d_{\max}) - \varphi_0(d_{\min}))`. -/
noncomputable def ratioK0 (p : LQParams) (γOAR : ℝ) (N : ℕ) : ℝ :=
  (N * p.φ0 p.dMax - γOAR) / (p.φ0 p.dMax - p.φ0 p.dMin)

/-- Real boundary-count ratio for `(P_2^{N,-})`,
`(N \varphi_T(d_{\max}) - \gamma_T) / (\varphi_T(d_{\max}) - \varphi_T(d_{\min}))`. -/
noncomputable def ratioKT (p : LQParams) (γT : ℝ) (N : ℕ) : ℝ :=
  (N * p.φT p.dMax - γT) / (p.φT p.dMax - p.φT p.dMin)

/-- Intermediate dose `d^*` for the non-integer branch of `(P_1^{N,-})`. -/
noncomputable def dStarOAR (p : LQParams) (γOAR : ℝ) (N : ℕ) : ℝ :=
  let K := ⌊p.ratioK0 γOAR N⌋₊
  p.quadRootOAR (γOAR - K * p.φ0 p.dMin - (N - K - 1 : ℕ) * p.φ0 p.dMax)

/-- Intermediate dose `d^*` for the non-integer branch of `(P_2^{N,-})`. -/
noncomputable def dStarT (p : LQParams) (γT : ℝ) (N : ℕ) : ℝ :=
  let K := ⌊p.ratioKT γT N⌋₊
  p.quadRootT (γT - K * p.φT p.dMin - (N - K - 1 : ℕ) * p.φT p.dMax)

/-- Canonical hypofractionated schedule solving `(P_1^{N,-})`. -/
noncomputable def hypoDoseOAR (p : LQParams) (γOAR : ℝ) (N : ℕ) : Fin N → ℝ := by
  classical
  exact if ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N then
    twoLevelDose p.dMin p.dMax N ⌊p.ratioK0 γOAR N⌋₊
  else
    threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax N ⌊p.ratioK0 γOAR N⌋₊

/-- Canonical hypofractionated schedule solving `(P_2^{N,-})`. -/
noncomputable def hypoDoseT (p : LQParams) (γT : ℝ) (N : ℕ) : Fin N → ℝ := by
  classical
  exact if ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N then
    twoLevelDose p.dMin p.dMax N ⌊p.ratioKT γT N⌋₊
  else
    threeLevelDose p.dMin (p.dStarT γT N) p.dMax N ⌊p.ratioKT γT N⌋₊

theorem ratioK0_def (p : LQParams) (γOAR : ℝ) (N : ℕ) :
    p.ratioK0 γOAR N = (N * p.φ0 p.dMax - γOAR) / (p.φ0 p.dMax - p.φ0 p.dMin) := rfl

theorem ratioKT_def (p : LQParams) (γT : ℝ) (N : ℕ) :
    p.ratioKT γT N = (N * p.φT p.dMax - γT) / (p.φT p.dMax - p.φT p.dMin) := rfl

theorem dStarOAR_def (p : LQParams) (γOAR : ℝ) (N : ℕ) :
    p.dStarOAR γOAR N =
      p.quadRootOAR (γOAR - ⌊p.ratioK0 γOAR N⌋₊ * p.φ0 p.dMin -
        (N - ⌊p.ratioK0 γOAR N⌋₊ - 1 : ℕ) * p.φ0 p.dMax) := rfl

theorem dStarT_def (p : LQParams) (γT : ℝ) (N : ℕ) :
    p.dStarT γT N =
      p.quadRootT (γT - ⌊p.ratioKT γT N⌋₊ * p.φT p.dMin -
        (N - ⌊p.ratioKT γT N⌋₊ - 1 : ℕ) * p.φT p.dMax) := rfl

/-- Evaluation of `hypoDoseOAR` in the integer-`K` branch. -/
theorem hypoDoseOAR_eq_twoLevelDose (p : LQParams) (γOAR : ℝ) (N : ℕ) {K : ℕ}
    (hK : (K : ℝ) = p.ratioK0 γOAR N) :
    p.hypoDoseOAR γOAR N = twoLevelDose p.dMin p.dMax N K := by
  classical
  have hex : ∃ k : ℕ, (k : ℝ) = p.ratioK0 γOAR N := ⟨K, hK⟩
  have hfl : ⌊p.ratioK0 γOAR N⌋₊ = K := by rw [← hK, Nat.floor_natCast]
  unfold hypoDoseOAR
  simp only [hex, ↓reduceIte, hfl]

/-- Evaluation of `hypoDoseOAR` in the non-integer branch. -/
theorem hypoDoseOAR_eq_threeLevelDose (p : LQParams) (γOAR : ℝ) (N : ℕ)
    (hK : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N) :
    p.hypoDoseOAR γOAR N =
      threeLevelDose p.dMin (p.dStarOAR γOAR N) p.dMax N ⌊p.ratioK0 γOAR N⌋₊ := by
  classical
  unfold hypoDoseOAR
  simp only [hK, ↓reduceIte]

/-- Evaluation of `hypoDoseT` in the integer-`K` branch. -/
theorem hypoDoseT_eq_twoLevelDose (p : LQParams) (γT : ℝ) (N : ℕ) {K : ℕ}
    (hK : (K : ℝ) = p.ratioKT γT N) :
    p.hypoDoseT γT N = twoLevelDose p.dMin p.dMax N K := by
  classical
  have hex : ∃ k : ℕ, (k : ℝ) = p.ratioKT γT N := ⟨K, hK⟩
  have hfl : ⌊p.ratioKT γT N⌋₊ = K := by rw [← hK, Nat.floor_natCast]
  unfold hypoDoseT
  simp only [hex, ↓reduceIte, hfl]

/-- Evaluation of `hypoDoseT` in the non-integer branch. -/
theorem hypoDoseT_eq_threeLevelDose (p : LQParams) (γT : ℝ) (N : ℕ)
    (hK : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N) :
    p.hypoDoseT γT N =
      threeLevelDose p.dMin (p.dStarT γT N) p.dMax N ⌊p.ratioKT γT N⌋₊ := by
  classical
  unfold hypoDoseT
  simp only [hK, ↓reduceIte]

section HypoDoseProperties

variable {p : LQParams}

/-- Bounds `0 \le \mathrm{ratioK0}(\gamma_{\mathrm{OAR}}, N) \le N` on the feasible range. -/
theorem ratioK0_mem_Icc (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) :
    p.ratioK0 γOAR N ∈ Set.Icc (0 : ℝ) N := by
  have hΔ : 0 < p.φ0 p.dMax - p.φ0 p.dMin := sub_pos.mpr (φ0_dMin_lt_φ0_dMax hp)
  rw [ratioK0_def, Set.mem_Icc]
  refine ⟨div_nonneg (sub_nonneg.mpr hmax) hΔ.le, ?_⟩
  rw [div_le_iff₀ hΔ]
  linarith

/-- Bounds `0 \le \mathrm{ratioKT}(\gamma_T, N) \le N` on the feasible range. -/
theorem ratioKT_mem_Icc (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.ratioKT γT N ∈ Set.Icc (0 : ℝ) N := by
  have hΔ : 0 < p.φT p.dMax - p.φT p.dMin := sub_pos.mpr (φT_dMin_lt_φT_dMax hp)
  rw [ratioKT_def, Set.mem_Icc]
  refine ⟨div_nonneg (sub_nonneg.mpr hmax) hΔ.le, ?_⟩
  rw [div_le_iff₀ hΔ]
  linarith

/-- In the non-integer branch for `(P_1^{N,-})`, `\lfloor \mathrm{ratioK0} \rfloor < N`. -/
theorem floor_ratioK0_lt (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N) :
    ⌊p.ratioK0 γOAR N⌋₊ < N := by
  have hmem := ratioK0_mem_Icc hp hmin hmax
  have hlt : p.ratioK0 γOAR N < N := lt_of_le_of_ne hmem.2 fun heq ↦ hnot ⟨N, heq.symm⟩
  exact_mod_cast lt_of_le_of_lt (Nat.floor_le hmem.1) hlt

/-- In the non-integer branch for `(P_2^{N,-})`, `\lfloor \mathrm{ratioKT} \rfloor < N`. -/
theorem floor_ratioKT_lt (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N) :
    ⌊p.ratioKT γT N⌋₊ < N := by
  have hmem := ratioKT_mem_Icc hp hmin hmax
  have hlt : p.ratioKT γT N < N := lt_of_le_of_ne hmem.2 fun heq ↦ hnot ⟨N, heq.symm⟩
  exact_mod_cast lt_of_le_of_lt (Nat.floor_le hmem.1) hlt

/-- In the non-integer branch for `(P_1^{N,-})`, the intermediate dose satisfies
`d^* \in (d_{\min}, d_{\max})` and the defining OAR quadratic equation. -/
theorem dStarOAR_mem_Ioo (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N) :
    p.dStarOAR γOAR N ∈ Set.Ioo p.dMin p.dMax := by
  have hΔ : 0 < p.φ0 p.dMax - p.φ0 p.dMin := sub_pos.mpr (φ0_dMin_lt_φ0_dMax hp)
  have hmem := ratioK0_mem_Icc hp hmin hmax
  set K : ℕ := ⌊p.ratioK0 γOAR N⌋₊
  have hKN : K < N := floor_ratioK0_lt hp hmin hmax hnot
  have hKlt : (K : ℝ) < p.ratioK0 γOAR N :=
    lt_of_le_of_ne (Nat.floor_le hmem.1) fun heq ↦ hnot ⟨K, heq⟩
  have hltK1 : p.ratioK0 γOAR N < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hγ : γOAR = N * p.φ0 p.dMax - p.ratioK0 γOAR N * (p.φ0 p.dMax - p.φ0 p.dMin) := by
    rw [ratioK0_def, div_mul_cancel₀ _ hΔ.ne']
    ring
  have hsub : ((N - K - 1 : ℕ) : ℝ) = (N : ℝ) - K - 1 := by
    rw [Nat.cast_sub (Nat.le_sub_of_add_le' (by omega)), Nat.cast_sub hKN.le, Nat.cast_one]
  set rhs : ℝ := γOAR - K * p.φ0 p.dMin - (N - K - 1 : ℕ) * p.φ0 p.dMax
  have hrhs_lo : p.φ0 p.dMin < rhs := by
    have : rhs = p.φ0 p.dMin + ((K : ℝ) + 1 - p.ratioK0 γOAR N) * (p.φ0 p.dMax - p.φ0 p.dMin) := by
      dsimp only [rhs]; rw [hsub]; nth_rw 1 [hγ]; ring
    rw [this]
    have h1 : 0 < (K : ℝ) + 1 - p.ratioK0 γOAR N := by linarith
    nlinarith
  have hrhs_hi : rhs < p.φ0 p.dMax := by
    have : rhs = p.φ0 p.dMax - (p.ratioK0 γOAR N - K) * (p.φ0 p.dMax - p.φ0 p.dMin) := by
      dsimp only [rhs]; rw [hsub]; nth_rw 1 [hγ]; ring
    rw [this]
    have h1 : 0 < p.ratioK0 γOAR N - K := by linarith
    nlinarith
  have hrhs_nonneg : 0 ≤ rhs := le_trans (φ0_nonneg hp hp.dMin_nonneg) hrhs_lo.le
  rw [dStarOAR_def, Set.mem_Ioo, lt_quadRootOAR_iff hp hp.dMin_nonneg hrhs_nonneg,
    quadRootOAR_lt_iff hp hp.dMax_pos.le hrhs_nonneg]
  exact ⟨hrhs_lo, hrhs_hi⟩

/-- In the non-integer branch for `(P_2^{N,-})`, the intermediate dose satisfies
`d^* \in (d_{\min}, d_{\max})`. -/
theorem dStarT_mem_Ioo (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N) :
    p.dStarT γT N ∈ Set.Ioo p.dMin p.dMax := by
  have hΔ : 0 < p.φT p.dMax - p.φT p.dMin := sub_pos.mpr (φT_dMin_lt_φT_dMax hp)
  have hmem := ratioKT_mem_Icc hp hmin hmax
  set K : ℕ := ⌊p.ratioKT γT N⌋₊
  have hKN : K < N := floor_ratioKT_lt hp hmin hmax hnot
  have hKlt : (K : ℝ) < p.ratioKT γT N :=
    lt_of_le_of_ne (Nat.floor_le hmem.1) fun heq ↦ hnot ⟨K, heq⟩
  have hltK1 : p.ratioKT γT N < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hγ : γT = N * p.φT p.dMax - p.ratioKT γT N * (p.φT p.dMax - p.φT p.dMin) := by
    rw [ratioKT_def, div_mul_cancel₀ _ hΔ.ne']
    ring
  have hsub : ((N - K - 1 : ℕ) : ℝ) = (N : ℝ) - K - 1 := by
    rw [Nat.cast_sub (Nat.le_sub_of_add_le' (by omega)), Nat.cast_sub hKN.le, Nat.cast_one]
  set rhs : ℝ := γT - K * p.φT p.dMin - (N - K - 1 : ℕ) * p.φT p.dMax
  have hrhs_lo : p.φT p.dMin < rhs := by
    have : rhs = p.φT p.dMin + ((K : ℝ) + 1 - p.ratioKT γT N) * (p.φT p.dMax - p.φT p.dMin) := by
      dsimp only [rhs]; rw [hsub]; nth_rw 1 [hγ]; ring
    rw [this]
    have h1 : 0 < (K : ℝ) + 1 - p.ratioKT γT N := by linarith
    nlinarith
  have hrhs_hi : rhs < p.φT p.dMax := by
    have : rhs = p.φT p.dMax - (p.ratioKT γT N - K) * (p.φT p.dMax - p.φT p.dMin) := by
      dsimp only [rhs]; rw [hsub]; nth_rw 1 [hγ]; ring
    rw [this]
    have h1 : 0 < p.ratioKT γT N - K := by linarith
    nlinarith
  have hrhs_nonneg : 0 ≤ rhs := le_trans (φT_nonneg hp hp.dMin_nonneg) hrhs_lo.le
  rw [dStarT_def, Set.mem_Ioo, lt_quadRootT_iff hp hp.dMin_nonneg hrhs_nonneg,
    quadRootT_lt_iff hp hp.dMax_pos.le hrhs_nonneg]
  exact ⟨hrhs_lo, hrhs_hi⟩

/-- In the non-integer branch, `dStarOAR` satisfies the OAR quadratic equation. -/
theorem φ0_dStarOAR (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N) :
    p.φ0 (p.dStarOAR γOAR N) =
      γOAR - ⌊p.ratioK0 γOAR N⌋₊ * p.φ0 p.dMin -
        (N - ⌊p.ratioK0 γOAR N⌋₊ - 1 : ℕ) * p.φ0 p.dMax := by
  have hmem := dStarOAR_mem_Ioo hp hmin hmax hnot
  have hrhs_pos : 0 ≤ γOAR - ⌊p.ratioK0 γOAR N⌋₊ * p.φ0 p.dMin -
      (N - ⌊p.ratioK0 γOAR N⌋₊ - 1 : ℕ) * p.φ0 p.dMax := by
    by_contra hneg
    push Not at hneg
    have hle : p.dStarOAR γOAR N ≤ 0 := by
      rw [dStarOAR_def, quadRootOAR_def]
      have hden : 0 < 2 * p.β0 * p.δ := by
        have := hp.β0_pos; have := hp.δ_pos; positivity
      refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
      have hlt : p.α0 ^ 2 + 4 * p.β0 *
          (γOAR - ⌊p.ratioK0 γOAR N⌋₊ * p.φ0 p.dMin -
            (N - ⌊p.ratioK0 γOAR N⌋₊ - 1 : ℕ) * p.φ0 p.dMax) ≤ p.α0 ^ 2 := by
        nlinarith [hp.β0_pos]
      have hsq : Real.sqrt (p.α0 ^ 2 + 4 * p.β0 *
          (γOAR - ⌊p.ratioK0 γOAR N⌋₊ * p.φ0 p.dMin -
            (N - ⌊p.ratioK0 γOAR N⌋₊ - 1 : ℕ) * p.φ0 p.dMax)) ≤ p.α0 :=
        Real.sqrt_le_iff.mpr ⟨hp.α0_pos.le, hlt⟩
      linarith
    linarith [hmem.1, hp.dMin_nonneg]
  rw [dStarOAR_def]
  exact φ0_quadRootOAR hp hrhs_pos

/-- In the non-integer branch, `dStarT` satisfies the tumor quadratic equation. -/
theorem φT_dStarT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    (hnot : ¬ ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N) :
    p.φT (p.dStarT γT N) =
      γT - ⌊p.ratioKT γT N⌋₊ * p.φT p.dMin -
        (N - ⌊p.ratioKT γT N⌋₊ - 1 : ℕ) * p.φT p.dMax := by
  have hmem := dStarT_mem_Ioo hp hmin hmax hnot
  have hrhs_pos : 0 ≤ γT - ⌊p.ratioKT γT N⌋₊ * p.φT p.dMin -
      (N - ⌊p.ratioKT γT N⌋₊ - 1 : ℕ) * p.φT p.dMax := by
    by_contra hneg
    push Not at hneg
    have hle : p.dStarT γT N ≤ 0 := by
      rw [dStarT_def, quadRootT_def]
      have hden : 0 < 2 * p.βT := by linarith [hp.βT_pos]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
      have hlt : p.αT ^ 2 + 4 * p.βT *
          (γT - ⌊p.ratioKT γT N⌋₊ * p.φT p.dMin -
            (N - ⌊p.ratioKT γT N⌋₊ - 1 : ℕ) * p.φT p.dMax) ≤ p.αT ^ 2 := by
        nlinarith [hp.βT_pos]
      have hsq : Real.sqrt (p.αT ^ 2 + 4 * p.βT *
          (γT - ⌊p.ratioKT γT N⌋₊ * p.φT p.dMin -
            (N - ⌊p.ratioKT γT N⌋₊ - 1 : ℕ) * p.φT p.dMax)) ≤ p.αT :=
        Real.sqrt_le_iff.mpr ⟨hp.αT_pos.le, hlt⟩
      linarith
    linarith [hmem.1, hp.dMin_nonneg]
  rw [dStarT_def]
  exact φT_quadRootT hp hrhs_pos

/-- The canonical hypofractionated OAR schedule attains exact OAR effect `\gamma_{\mathrm{OAR}}`. -/
theorem effectOAR_hypoDoseOAR (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) :
    p.effectOAR (p.hypoDoseOAR γOAR N) = γOAR := by
  by_cases h : ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N
  · rcases h with ⟨K, hK⟩
    have hmem := ratioK0_mem_Icc hp hmin hmax
    have hKN : K ≤ N := by exact_mod_cast hK.symm ▸ hmem.2
    rw [p.hypoDoseOAR_eq_twoLevelDose γOAR N hK, p.effectOAR_twoLevelDose hKN, Nat.cast_sub hKN]
    have hΔ : p.φ0 p.dMax - p.φ0 p.dMin ≠ 0 := (sub_pos.mpr (φ0_dMin_lt_φ0_dMax hp)).ne'
    have heq := hK
    rw [ratioK0_def, eq_div_iff hΔ] at heq
    linarith
  · have hKN : ⌊p.ratioK0 γOAR N⌋₊ < N := floor_ratioK0_lt hp hmin hmax h
    rw [p.hypoDoseOAR_eq_threeLevelDose γOAR N h, p.effectOAR_threeLevelDose _ hKN,
      φ0_dStarOAR hp hmin hmax h]
    ring

/-- The canonical hypofractionated tumor schedule attains exact tumor effect `\gamma_T`. -/
theorem effectT_hypoDoseT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.effectT (p.hypoDoseT γT N) = γT := by
  by_cases h : ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N
  · rcases h with ⟨K, hK⟩
    have hmem := ratioKT_mem_Icc hp hmin hmax
    have hKN : K ≤ N := by exact_mod_cast hK.symm ▸ hmem.2
    rw [p.hypoDoseT_eq_twoLevelDose γT N hK, p.effectT_twoLevelDose hKN, Nat.cast_sub hKN]
    have hΔ : p.φT p.dMax - p.φT p.dMin ≠ 0 := (sub_pos.mpr (φT_dMin_lt_φT_dMax hp)).ne'
    have heq := hK
    rw [ratioKT_def, eq_div_iff hΔ] at heq
    linarith
  · have hKN : ⌊p.ratioKT γT N⌋₊ < N := floor_ratioKT_lt hp hmin hmax h
    rw [p.hypoDoseT_eq_threeLevelDose γT N h, p.effectT_threeLevelDose _ hKN,
      φT_dStarT hp hmin hmax h]
    ring

/-- The canonical hypofractionated OAR schedule is box-feasible. -/
theorem isBoxFeasible_hypoDoseOAR (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) :
    p.IsBoxFeasible (p.hypoDoseOAR γOAR N) := by
  by_cases h : ∃ K : ℕ, (K : ℝ) = p.ratioK0 γOAR N
  · rcases h with ⟨K, hK⟩
    rw [p.hypoDoseOAR_eq_twoLevelDose γOAR N hK]
    exact isBoxFeasible_twoLevelDose hp N K
  · rw [p.hypoDoseOAR_eq_threeLevelDose γOAR N h]
    have hmem := dStarOAR_mem_Ioo hp hmin hmax h
    exact isBoxFeasible_threeLevelDose hp ⟨hmem.1.le, hmem.2.le⟩ N _

/-- The canonical hypofractionated tumor schedule is box-feasible. -/
theorem isBoxFeasible_hypoDoseT (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.IsBoxFeasible (p.hypoDoseT γT N) := by
  by_cases h : ∃ K : ℕ, (K : ℝ) = p.ratioKT γT N
  · rcases h with ⟨K, hK⟩
    rw [p.hypoDoseT_eq_twoLevelDose γT N hK]
    exact isBoxFeasible_twoLevelDose hp N K
  · rw [p.hypoDoseT_eq_threeLevelDose γT N h]
    have hmem := dStarT_mem_Ioo hp hmin hmax h
    exact isBoxFeasible_threeLevelDose hp ⟨hmem.1.le, hmem.2.le⟩ N _

end HypoDoseProperties

/-! ### Optimization problem predicates for `(P_1)`, `(P_2)`, and `(P_3)` -/

/-- Feasibility of a dose vector `d` for the fixed-`N` tumor maximization problem `(P_1^N)`. -/
def IsFeasibleP1N (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  p.effectOAR d ≤ γOAR ∧ p.IsBoxFeasible d

/-- Optimality of a dose vector `d` for the fixed-`N` problem `(P_1^N)`. -/
def IsSolP1N (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  p.IsFeasibleP1N γOAR d ∧ ∀ d' : Fin N → ℝ, p.IsFeasibleP1N γOAR d' → p.effectT d' ≤ p.effectT d

/-- Unique optimality of a dose vector `d` for `(P_1^N)`. -/
def IsUniqueSolP1N (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  p.IsSolP1N γOAR d ∧ ∀ d' : Fin N → ℝ, p.IsSolP1N γOAR d' → d' = d

/-- Feasibility of `(N, d)` for the variable-`N` tumor maximization problem `(P_1)`. -/
def IsFeasibleP1 (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  0 < N ∧ p.IsFeasibleP1N γOAR d

/-- Optimality of `(N, d)` for the variable-`N` problem `(P_1)`. -/
def IsSolP1 (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  p.IsFeasibleP1 γOAR N d ∧
    ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsFeasibleP1 γOAR N' d' → p.effectT d' ≤ p.effectT d

/-- Unique optimality of `(N, d)` for `(P_1)`. -/
def IsUniqueSolP1 (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  p.IsSolP1 γOAR N d ∧
    ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsSolP1 γOAR N' d' →
      (⟨N', d'⟩ : Σ n, Fin n → ℝ) = ⟨N, d⟩

/-- Equality-constrained feasible set `\mathbb{K}_1^N` for `(P_1^{N,\pm})`. -/
def FeasibleEqP1N (p : LQParams) (γOAR : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {d | p.effectOAR d = γOAR ∧ p.IsBoxFeasible d}

/-- Optimality of `d` for the total-dose maximization problem `(P_1^{N,+})`. -/
def IsSolP1NPlus (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  d ∈ p.FeasibleEqP1N γOAR N ∧ ∀ d' ∈ p.FeasibleEqP1N γOAR N, ∑ i, d' i ≤ ∑ i, d i

/-- Optimality of `d` for the total-dose minimization problem `(P_1^{N,-})`. -/
def IsSolP1NMinus (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  d ∈ p.FeasibleEqP1N γOAR N ∧ ∀ d' ∈ p.FeasibleEqP1N γOAR N, ∑ i, d i ≤ ∑ i, d' i

/-- Feasibility of a dose vector `d` for the fixed-`N` OAR minimization problem `(P_2^N)`. -/
def IsFeasibleP2N (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  γT ≤ p.effectT d ∧ p.IsBoxFeasible d

/-- Optimality of a dose vector `d` for the fixed-`N` problem `(P_2^N)`. -/
def IsSolP2N (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  p.IsFeasibleP2N γT d ∧ ∀ d' : Fin N → ℝ, p.IsFeasibleP2N γT d' → p.effectOAR d ≤ p.effectOAR d'

/-- Unique optimality of a dose vector `d` for `(P_2^N)`. -/
def IsUniqueSolP2N (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  p.IsSolP2N γT d ∧ ∀ d' : Fin N → ℝ, p.IsSolP2N γT d' → d' = d

/-- Feasibility of `(N, d)` for the variable-`N` OAR minimization problem `(P_2)`. -/
def IsFeasibleP2 (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  0 < N ∧ p.IsFeasibleP2N γT d

/-- Optimality of `(N, d)` for the variable-`N` problem `(P_2)`. -/
def IsSolP2 (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  p.IsFeasibleP2 γT N d ∧
    ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsFeasibleP2 γT N' d' → p.effectOAR d ≤ p.effectOAR d'

/-- Unique optimality of `(N, d)` for `(P_2)`. -/
def IsUniqueSolP2 (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  p.IsSolP2 γT N d ∧
    ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsSolP2 γT N' d' →
      (⟨N', d'⟩ : Σ n, Fin n → ℝ) = ⟨N, d⟩

/-- Equality-constrained feasible set `\mathbb{K}_2^N` for `(P_2^{N,\pm})`. -/
def FeasibleEqP2N (p : LQParams) (γT : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {d | p.effectT d = γT ∧ p.IsBoxFeasible d}

/-- Optimality of `d` for the total-dose maximization problem `(P_2^{N,+})`. -/
def IsSolP2NPlus (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  d ∈ p.FeasibleEqP2N γT N ∧ ∀ d' ∈ p.FeasibleEqP2N γT N, ∑ i, d' i ≤ ∑ i, d i

/-- Optimality of `d` for the total-dose minimization problem `(P_2^{N,-})`. -/
def IsSolP2NMinus (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) : Prop :=
  d ∈ p.FeasibleEqP2N γT N ∧ ∀ d' ∈ p.FeasibleEqP2N γT N, ∑ i, d i ≤ ∑ i, d' i

/-- Biological equivalence of two treatments with respect to tumor effect. -/
def BioEquiv (p : LQParams) {N₁ N₂ : ℕ} (d₁ : Fin N₁ → ℝ) (d₂ : Fin N₂ → ℝ) : Prop :=
  p.effectT d₁ = p.effectT d₂

/-- Feasibility of `(N, d)` for the minimum-total-dose equivalent treatment problem `(P_3)`. -/
def IsFeasibleP3 (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  0 < N ∧ d ∈ p.FeasibleEqP2N γT N

/-- Optimality of `(N, d)` for `(P_3)`. -/
def IsSolP3 (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) : Prop :=
  p.IsFeasibleP3 γT N d ∧
    ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsFeasibleP3 γT N' d' → ∑ i, d i ≤ ∑ i, d' i

theorem isFeasibleP1N_iff (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsFeasibleP1N γOAR d ↔ p.effectOAR d ≤ γOAR ∧ p.IsBoxFeasible d := Iff.rfl

theorem isSolP1N_iff (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsSolP1N γOAR d ↔
      p.IsFeasibleP1N γOAR d ∧
        ∀ d' : Fin N → ℝ, p.IsFeasibleP1N γOAR d' → p.effectT d' ≤ p.effectT d := Iff.rfl

theorem isUniqueSolP1N_iff (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsUniqueSolP1N γOAR d ↔
      p.IsSolP1N γOAR d ∧ ∀ d' : Fin N → ℝ, p.IsSolP1N γOAR d' → d' = d := Iff.rfl

theorem isFeasibleP1_iff (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsFeasibleP1 γOAR N d ↔ 0 < N ∧ p.IsFeasibleP1N γOAR d := Iff.rfl

theorem isSolP1_iff (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsSolP1 γOAR N d ↔
      p.IsFeasibleP1 γOAR N d ∧
        ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsFeasibleP1 γOAR N' d' →
          p.effectT d' ≤ p.effectT d := Iff.rfl

theorem isUniqueSolP1_iff (p : LQParams) (γOAR : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsUniqueSolP1 γOAR N d ↔
      p.IsSolP1 γOAR N d ∧
        ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsSolP1 γOAR N' d' →
          (⟨N', d'⟩ : Σ n, Fin n → ℝ) = ⟨N, d⟩ := Iff.rfl

theorem mem_feasibleEqP1N_iff (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    d ∈ p.FeasibleEqP1N γOAR N ↔ p.effectOAR d = γOAR ∧ p.IsBoxFeasible d := Iff.rfl

theorem isSolP1NPlus_iff (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsSolP1NPlus γOAR d ↔
      d ∈ p.FeasibleEqP1N γOAR N ∧ ∀ d' ∈ p.FeasibleEqP1N γOAR N, ∑ i, d' i ≤ ∑ i, d i := Iff.rfl

theorem isSolP1NMinus_iff (p : LQParams) (γOAR : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsSolP1NMinus γOAR d ↔
      d ∈ p.FeasibleEqP1N γOAR N ∧ ∀ d' ∈ p.FeasibleEqP1N γOAR N, ∑ i, d i ≤ ∑ i, d' i := Iff.rfl

theorem isFeasibleP2N_iff (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsFeasibleP2N γT d ↔ γT ≤ p.effectT d ∧ p.IsBoxFeasible d := Iff.rfl

theorem isSolP2N_iff (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsSolP2N γT d ↔
      p.IsFeasibleP2N γT d ∧
        ∀ d' : Fin N → ℝ, p.IsFeasibleP2N γT d' → p.effectOAR d ≤ p.effectOAR d' := Iff.rfl

theorem isUniqueSolP2N_iff (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsUniqueSolP2N γT d ↔
      p.IsSolP2N γT d ∧ ∀ d' : Fin N → ℝ, p.IsSolP2N γT d' → d' = d := Iff.rfl

theorem isFeasibleP2_iff (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsFeasibleP2 γT N d ↔ 0 < N ∧ p.IsFeasibleP2N γT d := Iff.rfl

theorem isSolP2_iff (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsSolP2 γT N d ↔
      p.IsFeasibleP2 γT N d ∧
        ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsFeasibleP2 γT N' d' →
          p.effectOAR d ≤ p.effectOAR d' := Iff.rfl

theorem isUniqueSolP2_iff (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsUniqueSolP2 γT N d ↔
      p.IsSolP2 γT N d ∧
        ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsSolP2 γT N' d' →
          (⟨N', d'⟩ : Σ n, Fin n → ℝ) = ⟨N, d⟩ := Iff.rfl

theorem mem_feasibleEqP2N_iff (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    d ∈ p.FeasibleEqP2N γT N ↔ p.effectT d = γT ∧ p.IsBoxFeasible d := Iff.rfl

theorem isSolP2NPlus_iff (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsSolP2NPlus γT d ↔
      d ∈ p.FeasibleEqP2N γT N ∧ ∀ d' ∈ p.FeasibleEqP2N γT N, ∑ i, d' i ≤ ∑ i, d i := Iff.rfl

theorem isSolP2NMinus_iff (p : LQParams) (γT : ℝ) {N : ℕ} (d : Fin N → ℝ) :
    p.IsSolP2NMinus γT d ↔
      d ∈ p.FeasibleEqP2N γT N ∧ ∀ d' ∈ p.FeasibleEqP2N γT N, ∑ i, d i ≤ ∑ i, d' i := Iff.rfl

theorem bioEquiv_iff (p : LQParams) {N₁ N₂ : ℕ} (d₁ : Fin N₁ → ℝ) (d₂ : Fin N₂ → ℝ) :
    p.BioEquiv d₁ d₂ ↔ p.effectT d₁ = p.effectT d₂ := Iff.rfl

theorem isFeasibleP3_iff (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsFeasibleP3 γT N d ↔ 0 < N ∧ d ∈ p.FeasibleEqP2N γT N := Iff.rfl

theorem isSolP3_iff (p : LQParams) (γT : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    p.IsSolP3 γT N d ↔
      p.IsFeasibleP3 γT N d ∧
        ∀ (N' : ℕ) (d' : Fin N' → ℝ), p.IsFeasibleP3 γT N' d' → ∑ i, d i ≤ ∑ i, d' i := Iff.rfl

section PermutationInvariance

variable {p : LQParams} {N : ℕ} {d : Fin N → ℝ}

/-- Box feasibility is invariant under permutation of dose fractions. -/
theorem IsBoxFeasible.comp_equiv (hd : p.IsBoxFeasible d) (e : Fin N ≃ Fin N) :
    p.IsBoxFeasible (d ∘ e) := fun i ↦ hd (e i)

/-- Feasibility for `(P_1^N)` is invariant under permutation of dose fractions. -/
theorem IsFeasibleP1N.comp_equiv {γOAR : ℝ} (hd : p.IsFeasibleP1N γOAR d) (e : Fin N ≃ Fin N) :
    p.IsFeasibleP1N γOAR (d ∘ e) := by
  refine ⟨?_, hd.2.comp_equiv e⟩
  rw [p.effectOAR_comp_equiv e d]
  exact hd.1

/-- Optimality for `(P_1^N)` is invariant under permutation of dose fractions. -/
theorem IsSolP1N.comp_equiv {γOAR : ℝ} (hd : p.IsSolP1N γOAR d) (e : Fin N ≃ Fin N) :
    p.IsSolP1N γOAR (d ∘ e) := by
  refine ⟨hd.1.comp_equiv e, fun d' hd' ↦ ?_⟩
  rw [p.effectT_comp_equiv e d]
  exact hd.2 d' hd'

/-- Optimality for `(P_1)` is invariant under permutation of dose fractions. -/
theorem IsSolP1.comp_equiv {γOAR : ℝ} (hd : p.IsSolP1 γOAR N d) (e : Fin N ≃ Fin N) :
    p.IsSolP1 γOAR N (d ∘ e) := by
  refine ⟨⟨hd.1.1, hd.1.2.comp_equiv e⟩, fun N' d' hd' ↦ ?_⟩
  rw [p.effectT_comp_equiv e d]
  exact hd.2 N' d' hd'

/-- Optimality for `(P_1^{N,-})` is invariant under permutation of dose fractions. -/
theorem IsSolP1NMinus.comp_equiv {γOAR : ℝ} (hd : p.IsSolP1NMinus γOAR d) (e : Fin N ≃ Fin N) :
    p.IsSolP1NMinus γOAR (d ∘ e) := by
  refine ⟨⟨?_, hd.1.2.comp_equiv e⟩, fun d' hd' ↦ ?_⟩
  · rw [p.effectOAR_comp_equiv e d]; exact hd.1.1
  · have hsum : ∑ i, (d ∘ e) i = ∑ i, d i := Equiv.sum_comp e d
    rw [hsum]
    exact hd.2 d' hd'

/-- Feasibility for `(P_2^N)` is invariant under permutation of dose fractions. -/
theorem IsFeasibleP2N.comp_equiv {γT : ℝ} (hd : p.IsFeasibleP2N γT d) (e : Fin N ≃ Fin N) :
    p.IsFeasibleP2N γT (d ∘ e) := by
  refine ⟨?_, hd.2.comp_equiv e⟩
  rw [p.effectT_comp_equiv e d]
  exact hd.1

/-- Optimality for `(P_2^N)` is invariant under permutation of dose fractions. -/
theorem IsSolP2N.comp_equiv {γT : ℝ} (hd : p.IsSolP2N γT d) (e : Fin N ≃ Fin N) :
    p.IsSolP2N γT (d ∘ e) := by
  refine ⟨hd.1.comp_equiv e, fun d' hd' ↦ ?_⟩
  rw [p.effectOAR_comp_equiv e d]
  exact hd.2 d' hd'

/-- Optimality for `(P_2)` is invariant under permutation of dose fractions. -/
theorem IsSolP2.comp_equiv {γT : ℝ} (hd : p.IsSolP2 γT N d) (e : Fin N ≃ Fin N) :
    p.IsSolP2 γT N (d ∘ e) := by
  refine ⟨⟨hd.1.1, hd.1.2.comp_equiv e⟩, fun N' d' hd' ↦ ?_⟩
  rw [p.effectOAR_comp_equiv e d]
  exact hd.2 N' d' hd'

/-- Optimality for `(P_2^{N,-})` is invariant under permutation of dose fractions. -/
theorem IsSolP2NMinus.comp_equiv {γT : ℝ} (hd : p.IsSolP2NMinus γT d) (e : Fin N ≃ Fin N) :
    p.IsSolP2NMinus γT (d ∘ e) := by
  refine ⟨⟨?_, hd.1.2.comp_equiv e⟩, fun d' hd' ↦ ?_⟩
  · rw [p.effectT_comp_equiv e d]; exact hd.1.1
  · have hsum : ∑ i, (d ∘ e) i = ∑ i, d i := Equiv.sum_comp e d
    rw [hsum]
    exact hd.2 d' hd'

/-- Non-uniqueness for `(P_1^N)` whenever a solution has two distinct dose coordinates. -/
theorem not_isUniqueSolP1N_of_ne {γOAR : ℝ} (hd : p.IsSolP1N γOAR d)
    (hne : ∃ i j : Fin N, d i ≠ d j) : ¬ p.IsUniqueSolP1N γOAR d := by
  classical
  rcases hne with ⟨i, j, hij⟩
  intro huniq
  have hperm := hd.comp_equiv (Equiv.swap i j)
  have heq := huniq.2 (d ∘ Equiv.swap i j) hperm
  have hval := congrFun heq i
  simp only [Function.comp_apply, Equiv.swap_apply_left] at hval
  exact hij hval.symm

/-- Non-uniqueness for `(P_1)` whenever a solution has two distinct dose coordinates. -/
theorem not_isUniqueSolP1_of_ne {γOAR : ℝ} (hd : p.IsSolP1 γOAR N d)
    (hne : ∃ i j : Fin N, d i ≠ d j) : ¬ p.IsUniqueSolP1 γOAR N d := by
  classical
  rcases hne with ⟨i, j, hij⟩
  intro huniq
  have hperm := hd.comp_equiv (Equiv.swap i j)
  have hsig := huniq.2 N (d ∘ Equiv.swap i j) hperm
  have heq : d ∘ Equiv.swap i j = d := eq_of_heq (Sigma.mk.inj hsig).2
  have hval := congrFun heq i
  simp only [Function.comp_apply, Equiv.swap_apply_left] at hval
  exact hij hval.symm

/-- Non-uniqueness for `(P_2^N)` whenever a solution has two distinct dose coordinates. -/
theorem not_isUniqueSolP2N_of_ne {γT : ℝ} (hd : p.IsSolP2N γT d)
    (hne : ∃ i j : Fin N, d i ≠ d j) : ¬ p.IsUniqueSolP2N γT d := by
  classical
  rcases hne with ⟨i, j, hij⟩
  intro huniq
  have hperm := hd.comp_equiv (Equiv.swap i j)
  have heq := huniq.2 (d ∘ Equiv.swap i j) hperm
  have hval := congrFun heq i
  simp only [Function.comp_apply, Equiv.swap_apply_left] at hval
  exact hij hval.symm

/-- Non-uniqueness for `(P_2)` whenever a solution has two distinct dose coordinates. -/
theorem not_isUniqueSolP2_of_ne {γT : ℝ} (hd : p.IsSolP2 γT N d)
    (hne : ∃ i j : Fin N, d i ≠ d j) : ¬ p.IsUniqueSolP2 γT N d := by
  classical
  rcases hne with ⟨i, j, hij⟩
  intro huniq
  have hperm := hd.comp_equiv (Equiv.swap i j)
  have hsig := huniq.2 N (d ∘ Equiv.swap i j) hperm
  have heq : d ∘ Equiv.swap i j = d := eq_of_heq (Sigma.mk.inj hsig).2
  have hval := congrFun heq i
  simp only [Function.comp_apply, Equiv.swap_apply_left] at hval
  exact hij hval.symm

end PermutationInvariance

end LQParams

/-! ### Concrete clinical parameter witness -/

/-- Typical clinical LQ parameters with `\alpha_T = 0.05`, `\beta_T = 0.005`, `\alpha_0 = 0.04`,
`\beta_0 = 0.02`, `\delta = 0.3`, `d_{\min} = 1`, and `d_{\max} = 6`. -/
def clinicalParams : LQParams where
  αT := 0.05
  βT := 0.005
  α0 := 0.04
  β0 := 0.02
  δ := 0.3
  dMin := 1
  dMax := 6

theorem clinicalParams_def : clinicalParams = ⟨0.05, 0.005, 0.04, 0.02, 0.3, 1, 6⟩ := rfl

/-- The concrete clinical parameter witness satisfies `LQParams.WellPosed`. -/
theorem clinicalParams_wellPosed : clinicalParams.WellPosed := by
  rw [LQParams.wellPosed_iff]
  dsimp [clinicalParams]
  norm_num

/-- The concrete clinical parameter witness has strictly positive minimum dose. -/
theorem clinicalParams_dMin_pos : 0 < clinicalParams.dMin := by
  dsimp [clinicalParams]
  norm_num

end Papers.arxiv_2102_08237
