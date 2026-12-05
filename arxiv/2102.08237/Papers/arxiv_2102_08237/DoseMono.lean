module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.FixedN
import Mathlib.Tactic.Positivity

/-!
# Fraction-Count Total-Dose Monotonicity

This module establishes the strict monotonicity with respect to the number of fractions `N` of the
total doses associated with both canonical fractionation regimes:
1. the uniform hyperfractionated schedules `equalDoseOAR` and `equalDoseT`, whose total doses
   `N \bar d_0` and `N \bar d_1` strictly increase with `N`; and
2. the boundary-structured hypofractionated schedules `hypoDoseOAR` and `hypoDoseT`, whose total
   doses strictly increase with `N` over the feasible fraction-count range when `d_{\min} > 0`.

It also provides strict-inequality refinements of inequality-relaxed total-dose minimization and
secant lower bounds at multiples of `\varphi(d_{\max})`.

## Main declarations

- `Papers.«arxiv-2102.08237».LQParams.mul_equalDoseOAR_lt_of_lt`,
  `Papers.«arxiv-2102.08237».LQParams.mul_equalDoseT_lt_of_lt`,
  `Papers.«arxiv-2102.08237».LQParams.mul_dMax_lt_mul_equalDoseOAR`,
  `Papers.«arxiv-2102.08237».LQParams.mul_equalDoseT_lt_mul_dMin`:
  strict monotonicity of uniform-schedule total doses `N \bar d_0` and `N \bar d_1` and boundary
  comparisons with `N_1 d_{\max}` and `N_2 d_{\min}`.
- `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseOAR_lt_of_effectOAR_gt`,
  `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseT_lt_of_effectT_gt`:
  strict total-dose optimality of `hypoDoseOAR` and `hypoDoseT` whenever the cumulative effect
  constraint holds strictly.
- `Papers.«arxiv-2102.08237».LQParams.mul_dMax_lt_sum_of_effectOAR_ge`,
  `Papers.«arxiv-2102.08237».LQParams.mul_dMax_lt_sum_of_effectT_ge`:
  strict lower bound `m d_{\max} < \sum_{i=1}^N d_i` for any box-feasible `N`-fraction schedule
  with `m < N`, `d_{\min} > 0`, and cumulative effect at least `m \varphi(d_{\max})`.
- `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseOAR_lt_succ`,
  `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseOAR_lt_of_lt`,
  `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseT_lt_succ`,
  `Papers.«arxiv-2102.08237».LQParams.sum_hypoDoseT_lt_of_lt`:
  strict monotonicity in `N` of the hypofractionated total doses `\sum_i \mathrm{hypoDoseOAR}` and
  `\sum_i \mathrm{hypoDoseT}`.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  proof of Theorem `TPROP2` (`\psi(N) = N \bar d_0`, equations `E530`, `E550`), Remark `R2`,
  Appendix 1 (proof of Theorem `TPROP3`, equations `E600`, `E610`, `E620`, `E625`, `E630`), and
  Appendix 2 (proof of Theorem `TPROP21a`, `\psi_1(N) = N \bar d_1`, equations `E7510`, `E7530`).

## Formalization notes

- Appendix 1 states non-strict inequalities in equations `E600`, `E610`, and `E630`; the proof in
  fact establishes strict total-dose monotonicity (`<`) whenever `d_{\min} > 0`, which is needed
  for uniqueness of the optimal hypofractionated fraction count when `\lambda_0 \notin \mathbb{N}`.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators

namespace LQParams

/-! ### Tumor-as-OAR parameter duality -/

section Duality

/-- Auxiliary parameter reindexing identifying tumor biological effects `(αT, βT, 1)` with OAR
biological effects `(α0, β0, δ)`. -/
private def tumorAsOAR (p : LQParams) : LQParams where
  αT := p.αT
  βT := p.βT
  α0 := p.αT
  β0 := p.βT
  δ := 1
  dMin := p.dMin
  dMax := p.dMax

private lemma tumorAsOAR_wellPosed {p : LQParams} (hp : p.WellPosed) :
    (tumorAsOAR p).WellPosed := by
  rw [wellPosed_iff]
  exact ⟨hp.αT_pos, hp.βT_pos, hp.αT_pos, hp.βT_pos, zero_lt_one, le_rfl, hp.dMin_nonneg,
    hp.dMin_lt_dMax⟩

private lemma tumorAsOAR_φ0 (p : LQParams) (r : ℝ) : (tumorAsOAR p).φ0 r = p.φT r := by
  rw [φ0_def, φT_def]; dsimp only [tumorAsOAR]; ring

private lemma tumorAsOAR_effectOAR (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    (tumorAsOAR p).effectOAR d = p.effectT d := by
  rw [effectOAR_def, effectT_def]; dsimp only [tumorAsOAR]; ring

private lemma tumorAsOAR_isBoxFeasible (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    (tumorAsOAR p).IsBoxFeasible d ↔ p.IsBoxFeasible d := by
  rw [isBoxFeasible_iff, isBoxFeasible_iff]; rfl

private lemma tumorAsOAR_quadRootOAR (p : LQParams) (c : ℝ) :
    (tumorAsOAR p).quadRootOAR c = p.quadRootT c := by
  rw [quadRootOAR_def, quadRootT_def]; dsimp only [tumorAsOAR]; ring

private lemma tumorAsOAR_equalDoseOAR (p : LQParams) (γ : ℝ) (N : ℕ) :
    (tumorAsOAR p).equalDoseOAR γ N = p.equalDoseT γ N := by
  rw [equalDoseOAR_def, equalDoseT_def]; dsimp only [tumorAsOAR]; ring

private lemma tumorAsOAR_ratioK0 (p : LQParams) (γ : ℝ) (N : ℕ) :
    (tumorAsOAR p).ratioK0 γ N = p.ratioKT γ N := by
  rw [ratioK0_def, ratioKT_def, tumorAsOAR_φ0, tumorAsOAR_φ0]; rfl

private lemma tumorAsOAR_dStarOAR (p : LQParams) (γ : ℝ) (N : ℕ) :
    (tumorAsOAR p).dStarOAR γ N = p.dStarT γ N := by
  rw [dStarOAR_def, dStarT_def, tumorAsOAR_quadRootOAR, tumorAsOAR_ratioK0, tumorAsOAR_φ0,
    tumorAsOAR_φ0]
  rfl

private lemma tumorAsOAR_hypoDoseOAR (p : LQParams) (γ : ℝ) (N : ℕ) :
    (tumorAsOAR p).hypoDoseOAR γ N = p.hypoDoseT γ N := by
  by_cases h : ∃ K : ℕ, (K : ℝ) = p.ratioKT γ N
  · rcases h with ⟨K, hK⟩
    have hK0 : (K : ℝ) = (tumorAsOAR p).ratioK0 γ N := by rwa [tumorAsOAR_ratioK0]
    rw [(tumorAsOAR p).hypoDoseOAR_eq_twoLevelDose γ N hK0, p.hypoDoseT_eq_twoLevelDose γ N hK]
    rfl
  · have h0 : ¬ ∃ K : ℕ, (K : ℝ) = (tumorAsOAR p).ratioK0 γ N := by rwa [tumorAsOAR_ratioK0]
    rw [(tumorAsOAR p).hypoDoseOAR_eq_threeLevelDose γ N h0, p.hypoDoseT_eq_threeLevelDose γ N h,
      tumorAsOAR_dStarOAR, tumorAsOAR_ratioK0]
    rfl

end Duality

/-! ### Uniform-schedule total-dose monotonicity -/

section UniformDoseMono

variable {p : LQParams}

/-- The total dose `N \bar d_0` of the uniform OAR-constrained schedule is strictly increasing in
the fraction count `N` for any positive OAR effect budget `\gamma_{\mathrm{OAR}} > 0`. -/
theorem mul_equalDoseOAR_lt_of_lt (hp : p.WellPosed) {γOAR : ℝ} (hγ : 0 < γOAR)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂) :
    (N₁ : ℝ) * p.equalDoseOAR γOAR N₁ < (N₂ : ℝ) * p.equalDoseOAR γOAR N₂ := by
  have hN₂ : 0 < N₂ := lt_trans hN₁ hlt
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN₂_pos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂
  have hlt_real : (N₁ : ℝ) < N₂ := Nat.cast_lt.mpr hlt
  set S₁ : ℝ := (N₁ : ℝ) * p.equalDoseOAR γOAR N₁
  set S₂ : ℝ := (N₂ : ℝ) * p.equalDoseOAR γOAR N₂
  have hS_pos : ∀ {k : ℕ}, 0 < k → 0 < (k : ℝ) * p.equalDoseOAR γOAR k := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [equalDoseOAR_eq_quadRootOAR γOAR hk.ne']
    exact mul_pos hk_pos (quadRootOAR_pos hp (div_pos hγ hk_pos))
  have heq : ∀ {k : ℕ}, 0 < k →
      p.α0 * p.δ * ((k : ℝ) * p.equalDoseOAR γOAR k) +
        p.β0 * p.δ ^ 2 * (((k : ℝ) * p.equalDoseOAR γOAR k) ^ 2 / k) = γOAR := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h := effectOAR_const_equalDoseOAR hp hγ.le hk.ne'
    rw [effectOAR_const, φ0_def] at h
    have halg : (k : ℝ) *
        (p.α0 * p.δ * p.equalDoseOAR γOAR k + p.β0 * p.δ ^ 2 * p.equalDoseOAR γOAR k ^ 2) =
        p.α0 * p.δ * ((k : ℝ) * p.equalDoseOAR γOAR k) +
          p.β0 * p.δ ^ 2 * (((k : ℝ) * p.equalDoseOAR γOAR k) ^ 2 / k) := by
      field_simp
    rwa [halg] at h
  have hS₁_pos : 0 < S₁ := hS_pos hN₁
  have hS₂_pos : 0 < S₂ := hS_pos hN₂
  have heq₁ : p.α0 * p.δ * S₁ + p.β0 * p.δ ^ 2 * (S₁ ^ 2 / N₁) = γOAR := heq hN₁
  have heq₂ : p.α0 * p.δ * S₂ + p.β0 * p.δ ^ 2 * (S₂ ^ 2 / N₂) = γOAR := heq hN₂
  have hdiv_lt : S₁ ^ 2 / N₂ < S₁ ^ 2 / N₁ :=
    div_lt_div_of_pos_left (sq_pos_of_pos hS₁_pos) hN₁_pos hlt_real
  have hαδ : 0 < p.α0 * p.δ := mul_pos hp.α0_pos hp.δ_pos
  have hβδ : 0 < p.β0 * p.δ ^ 2 := mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)
  have hstrict :
      p.α0 * p.δ * S₁ + p.β0 * p.δ ^ 2 * (S₁ ^ 2 / N₂) <
        p.α0 * p.δ * S₂ + p.β0 * p.δ ^ 2 * (S₂ ^ 2 / N₂) := by
    nlinarith [heq₁, heq₂]
  by_contra hge
  push Not at hge
  have hsq_le : S₂ ^ 2 ≤ S₁ ^ 2 := by nlinarith
  have hdiv_le : S₂ ^ 2 / N₂ ≤ S₁ ^ 2 / N₂ := div_le_div_of_nonneg_right hsq_le hN₂_pos.le
  nlinarith

/-- The total dose `N \bar d_1` of the uniform tumor-constrained schedule is strictly increasing in
the fraction count `N` for any positive tumor effect target `\gamma_T > 0`. -/
theorem mul_equalDoseT_lt_of_lt (hp : p.WellPosed) {γT : ℝ} (hγ : 0 < γT)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂) :
    (N₁ : ℝ) * p.equalDoseT γT N₁ < (N₂ : ℝ) * p.equalDoseT γT N₂ := by
  rw [← tumorAsOAR_equalDoseOAR, ← tumorAsOAR_equalDoseOAR]
  exact mul_equalDoseOAR_lt_of_lt (tumorAsOAR_wellPosed hp) hγ hN₁ hlt

/-- Whenever `N_1 \varphi_0(d_{\max}) \le \gamma_{\mathrm{OAR}}` and `0 < N_1 < N_2`, the maximum
total dose `N_1 d_{\max}` over `N_1` fractions is strictly smaller than the uniform OAR-constrained
total dose `N_2 \bar d_0` over `N_2` fractions. -/
theorem mul_dMax_lt_mul_equalDoseOAR (hp : p.WellPosed) {γOAR : ℝ} {N₁ N₂ : ℕ}
    (hN₁ : 0 < N₁) (hlt : N₁ < N₂) (h1 : (N₁ : ℝ) * p.φ0 p.dMax ≤ γOAR) :
    (N₁ : ℝ) * p.dMax < (N₂ : ℝ) * p.equalDoseOAR γOAR N₂ := by
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hγ_pos : 0 < γOAR := lt_of_lt_of_le (mul_pos hN₁_pos (φ0_dMax_pos hp)) h1
  have hdMax_le : p.dMax ≤ p.equalDoseOAR γOAR N₁ := by
    rw [equalDoseOAR_eq_quadRootOAR γOAR hN₁.ne',
      le_quadRootOAR_iff hp hp.dMax_pos.le (div_nonneg hγ_pos.le hN₁_pos.le),
      le_div_iff₀ hN₁_pos]
    linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdMax_le hN₁_pos.le)
    (mul_equalDoseOAR_lt_of_lt hp hγ_pos hN₁ hlt)

/-- Whenever `d_{\min} > 0`, `0 < N_1 < N_2`, and `N_2 \varphi_T(d_{\min}) = \gamma_T`, the uniform
tumor-constrained total dose `N_1 \bar d_1` over `N_1` fractions is strictly smaller than
`N_2 d_{\min}`. -/
theorem mul_equalDoseT_lt_mul_dMin (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂) (h2 : (N₂ : ℝ) * p.φT p.dMin = γT) :
    (N₁ : ℝ) * p.equalDoseT γT N₁ < (N₂ : ℝ) * p.dMin := by
  have hN₂ : 0 < N₂ := lt_trans hN₁ hlt
  have hN₂_pos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂
  have hγ_pos : 0 < γT := h2 ▸ mul_pos hN₂_pos (φT_dMin_pos hp hdMin)
  have heq : p.equalDoseT γT N₂ = p.dMin := by
    rw [equalDoseT_eq_quadRootT γT hN₂.ne']
    have hdiv : γT / N₂ = p.φT p.dMin := by
      rw [← h2, mul_div_cancel_left₀ _ hN₂_pos.ne']
    rw [hdiv]
    exact (quadRootT_eq_of_φT_eq hp hdMin.le rfl).symm
  rw [← heq]
  exact mul_equalDoseT_lt_of_lt hp hγ_pos hN₁ hlt

end UniformDoseMono

/-! ### Strict inequality refinement and secant lower bounds -/

section StrictRelaxationAndSecant

variable {p : LQParams}

/-- Any box-feasible `N`-fraction schedule whose cumulative OAR effect strictly exceeds
`\gamma_{\mathrm{OAR}}` has total dose strictly greater than that of `hypoDoseOAR`. -/
theorem sum_hypoDoseOAR_lt_of_effectOAR_gt (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax)
    {d' : Fin N → ℝ} (hd'Gt : γOAR < p.effectOAR d') (hd'Box : p.IsBoxFeasible d') :
    ∑ i, p.hypoDoseOAR γOAR N i < ∑ i, d' i := by
  have hBox := (p.isBoxFeasible_iff d').mp hd'Box
  have hex : ∃ j : Fin N, p.dMin < d' j := by
    by_contra hall; push Not at hall
    have hconst : d' = fun _ ↦ p.dMin := funext fun j ↦ le_antisymm (hall j) (hBox j).1
    have heff : p.effectOAR d' = (N : ℝ) * p.φ0 p.dMin := by rw [hconst, effectOAR_const]
    linarith
  rcases hex with ⟨j, hj⟩
  set gap : ℝ := p.effectOAR d' - γOAR
  have hgap : 0 < gap := sub_pos.mpr hd'Gt
  set M : ℝ := p.α0 * p.δ + 2 * p.β0 * p.δ ^ 2 * p.dMax
  have hM : 0 < M := by
    have := hp.α0_pos; have := hp.β0_pos; have := hp.δ_pos; have := hp.dMax_pos; positivity
  set ε : ℝ := min ((d' j - p.dMin) / 2) (gap / (2 * M))
  have hε : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith))
  have hε_le1 : ε ≤ d' j - p.dMin := by
    have := min_le_left ((d' j - p.dMin) / 2) (gap / (2 * M)); linarith
  have hε_le2 : ε * M ≤ gap / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right ((d' j - p.dMin) / 2) (gap / (2 * M))) hM.le
    have h2 : gap / (2 * M) * M = gap / 2 := by field_simp
    linarith
  set d'' : Fin N → ℝ := Function.update d' j (d' j - ε)
  have hd''Box : p.IsBoxFeasible d'' := by
    rw [isBoxFeasible_iff]; intro k
    by_cases hk : k = j
    · subst hk; simp only [d'', Function.update_self]
      exact ⟨by linarith, by linarith [(hBox k).2]⟩
    · simp only [d'', Function.update_of_ne hk]; exact hBox k
  have hφ0_diff : p.φ0 (d' j) - p.φ0 (d' j - ε) ≤ ε * M := by
    have hid : p.φ0 (d' j) - p.φ0 (d' j - ε) =
        ε * (p.α0 * p.δ + p.β0 * p.δ ^ 2 * (2 * d' j - ε)) := by rw [φ0_def, φ0_def]; ring
    rw [hid]
    have hle : p.α0 * p.δ + p.β0 * p.δ ^ 2 * (2 * d' j - ε) ≤ M := by
      have hβδ : 0 < p.β0 * p.δ ^ 2 := mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)
      dsimp only [M]; nlinarith [(hBox j).2]
    exact mul_le_mul_of_nonneg_left hle hε.le
  have hd''Ge : γOAR ≤ p.effectOAR d'' := by
    have hupd : (fun k ↦ p.φ0 (d'' k)) =
        Function.update (fun k ↦ p.φ0 (d' k)) j (p.φ0 (d' j - ε)) := by
      ext k; by_cases hk : k = j <;> simp [d'', hk]
    have hsum_OAR : p.effectOAR d'' = p.effectOAR d' - p.φ0 (d' j) + p.φ0 (d' j - ε) := by
      rw [effectOAR_eq_sum_φ0, hupd, Finset.sum_update_of_mem (Finset.mem_univ j),
        effectOAR_eq_sum_φ0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sdiff_singleton_eq_erase]
      ring
    linarith
  have hsum_lt : ∑ i, d'' i < ∑ i, d' i := by
    have hsum_d : ∑ i, d'' i = (∑ i, d' i) - d' j + (d' j - ε) := by
      rw [show d'' = Function.update d' j (d' j - ε) from rfl,
        Finset.sum_update_of_mem (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      ring
    linarith
  exact lt_of_le_of_lt (sum_hypoDoseOAR_le_of_effectOAR_ge hp hmin hmax hd''Ge hd''Box) hsum_lt

/-- Any box-feasible `N`-fraction schedule whose cumulative tumor effect strictly exceeds `\gamma_T`
has total dose strictly greater than that of `hypoDoseT`. -/
theorem sum_hypoDoseT_lt_of_effectT_gt (hp : p.WellPosed) {γT : ℝ} {N : ℕ}
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax)
    {d' : Fin N → ℝ} (hd'Gt : γT < p.effectT d') (hd'Box : p.IsBoxFeasible d') :
    ∑ i, p.hypoDoseT γT N i < ∑ i, d' i := by
  rw [← tumorAsOAR_hypoDoseOAR]
  exact sum_hypoDoseOAR_lt_of_effectOAR_gt (tumorAsOAR_wellPosed hp)
    (by rwa [tumorAsOAR_φ0]) (by rwa [tumorAsOAR_φ0]) (by rwa [tumorAsOAR_effectOAR])
    ((p.tumorAsOAR_isBoxFeasible d').mpr hd'Box)

/-- When `d_{\min} > 0` and `m < N`, any box-feasible `N`-fraction schedule with cumulative OAR
effect at least `m \varphi_0(d_{\max})` has total dose strictly greater than `m d_{\max}`. -/
theorem mul_dMax_lt_sum_of_effectOAR_ge (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {m N : ℕ} (hmN : m < N) {d : Fin N → ℝ} (hdBox : p.IsBoxFeasible d)
    (hdGe : (m : ℝ) * p.φ0 p.dMax ≤ p.effectOAR d) :
    (m : ℝ) * p.dMax < ∑ i, d i := by
  have hBox := (p.isBoxFeasible_iff d).mp hdBox
  have hdMax_pos : 0 < p.dMax := hp.dMax_pos
  by_cases hall : ∀ i : Fin N, d i = p.dMax
  · rw [funext hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmN) hdMax_pos
  · push Not at hall; rcases hall with ⟨j, hj_ne⟩
    have hβδ : 0 < p.β0 * p.δ ^ 2 := mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)
    have hsec_eq : ∀ r : ℝ,
        p.φ0 p.dMax * r - p.φ0 r * p.dMax = p.β0 * p.δ ^ 2 * r * p.dMax * (p.dMax - r) :=
      fun r ↦ by rw [φ0_def, φ0_def]; ring
    have hsec_le : ∀ i : Fin N, p.φ0 (d i) * p.dMax ≤ p.φ0 p.dMax * d i := fun i ↦ by
      have hdi_pos : 0 < d i := lt_of_lt_of_le hdMin (hBox i).1
      have hsub_nn : 0 ≤ p.dMax - d i := sub_nonneg.mpr (hBox i).2
      have hnn : 0 ≤ p.β0 * p.δ ^ 2 * d i * p.dMax * (p.dMax - d i) := by positivity
      linarith [hsec_eq (d i)]
    have hsec_lt : p.φ0 (d j) * p.dMax < p.φ0 p.dMax * d j := by
      have hdj_pos : 0 < d j := lt_of_lt_of_le hdMin (hBox j).1
      have hsub_pos : 0 < p.dMax - d j := sub_pos.mpr (lt_of_le_of_ne (hBox j).2 hj_ne)
      have hpos : 0 < p.β0 * p.δ ^ 2 * d j * p.dMax * (p.dMax - d j) := by positivity
      linarith [hsec_eq (d j)]
    have hsum_lt : ∑ i, p.φ0 (d i) * p.dMax < ∑ i, p.φ0 p.dMax * d i :=
      Finset.sum_lt_sum (fun i _ ↦ hsec_le i) ⟨j, Finset.mem_univ j, hsec_lt⟩
    rw [← Finset.sum_mul, ← effectOAR_eq_sum_φ0, ← Finset.mul_sum] at hsum_lt
    have hge_mul := mul_le_mul_of_nonneg_right hdGe hdMax_pos.le
    have hφMax_pos : 0 < p.φ0 p.dMax := φ0_dMax_pos hp
    nlinarith

/-- When `d_{\min} > 0` and `m < N`, any box-feasible `N`-fraction schedule with cumulative tumor
effect at least `m \varphi_T(d_{\max})` has total dose strictly greater than `m d_{\max}`. -/
theorem mul_dMax_lt_sum_of_effectT_ge (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {m N : ℕ} (hmN : m < N) {d : Fin N → ℝ} (hdBox : p.IsBoxFeasible d)
    (hdGe : (m : ℝ) * p.φT p.dMax ≤ p.effectT d) :
    (m : ℝ) * p.dMax < ∑ i, d i :=
  mul_dMax_lt_sum_of_effectOAR_ge (tumorAsOAR_wellPosed hp) hdMin hmN
    ((p.tumorAsOAR_isBoxFeasible d).mpr hdBox)
    (by rwa [tumorAsOAR_φ0, tumorAsOAR_effectOAR])

end StrictRelaxationAndSecant

/-! ### Hypofractionated total-dose monotonicity in `N` -/

section HypoDoseMono

private def appendConst (N : ℕ) {m : ℕ} (g : Fin m → ℝ) (v : ℝ) : Fin N → ℝ :=
  fun i ↦ if h : i.1 < m then g ⟨i.1, h⟩ else v

private lemma isBoxFeasible_appendConst {p : LQParams} (N : ℕ) {m : ℕ}
    {g : Fin m → ℝ} (hg : p.IsBoxFeasible g) {v : ℝ} (hv : v ∈ Set.Icc p.dMin p.dMax) :
    p.IsBoxFeasible (appendConst N g v) := by
  rw [isBoxFeasible_iff] at hg ⊢
  intro i
  dsimp only [appendConst]
  split_ifs with h
  · exact hg ⟨i.1, h⟩
  · exact hv

private lemma sum_comp_appendConst (f : ℝ → ℝ) {m k N : ℕ} (hm : m + k = N)
    (g : Fin m → ℝ) (v : ℝ) :
    ∑ i : Fin N, f (appendConst N g v i) = (∑ j : Fin m, f (g j)) + (k : ℝ) * f v := by
  subst hm
  induction k with
  | zero =>
    simp [appendConst]
  | succ k ih =>
    change ∑ i : Fin ((m + k) + 1), f (appendConst ((m + k) + 1) g v i) = _
    rw [Fin.sum_univ_castSucc]
    have hinit : (fun i : Fin (m + k) ↦ f (appendConst ((m + k) + 1) g v i.castSucc)) =
        fun i ↦ f (appendConst (m + k) g v i) := by
      ext i; simp [appendConst]
    have hlast : f (appendConst ((m + k) + 1) g v (Fin.last (m + k))) = f v := by
      simp [appendConst]
    rw [hinit, ih, hlast, Nat.cast_add, Nat.cast_one]
    ring

/-- Unified decomposition of `hypoDoseOAR γOAR M` whenever `M φ₀(dMin) ≤ γOAR < M φ₀(dMax)`:
setting `K = ⌈ratioK0 γOAR M⌉₊ - 1`, both the integer and non-integer branches express total dose
and OAR effect through a single intermediate dose `dStar ∈ [dMin, dMax)`. -/
private lemma hypoDoseOAR_decomp {p : LQParams} (hp : p.WellPosed) {γOAR : ℝ} {M : ℕ}
    (hmin : (M : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR < (M : ℝ) * p.φ0 p.dMax) :
    0 < p.ratioK0 γOAR M ∧
      1 ≤ ⌈p.ratioK0 γOAR M⌉₊ ∧
      ⌈p.ratioK0 γOAR M⌉₊ - 1 < M ∧
      ∃ dStar : ℝ,
        (p.dMin ≤ dStar ∧ dStar < p.dMax) ∧
        ∑ i, p.hypoDoseOAR γOAR M i =
          ((⌈p.ratioK0 γOAR M⌉₊ - 1 : ℕ) : ℝ) * p.dMin + dStar +
            ((M - (⌈p.ratioK0 γOAR M⌉₊ - 1) - 1 : ℕ) : ℝ) * p.dMax ∧
        ((⌈p.ratioK0 γOAR M⌉₊ - 1 : ℕ) : ℝ) * p.φ0 p.dMin + p.φ0 dStar +
            ((M - (⌈p.ratioK0 γOAR M⌉₊ - 1) - 1 : ℕ) : ℝ) * p.φ0 p.dMax = γOAR := by
  set r : ℝ := p.ratioK0 γOAR M
  have hΔ : 0 < p.φ0 p.dMax - p.φ0 p.dMin := sub_pos.mpr (φ0_dMin_lt_φ0_dMax hp)
  have hr_pos : 0 < r := by
    rw [show r = p.ratioK0 γOAR M from rfl, ratioK0_def]
    exact div_pos (sub_pos.mpr hmax) hΔ
  have hr_le : r ≤ M := (ratioK0_mem_Icc hp hmin hmax.le).2
  have hceil_pos : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.mpr hr_pos
  have hceil_le : ⌈r⌉₊ ≤ M := Nat.ceil_le.mpr hr_le
  have hKM : ⌈r⌉₊ - 1 < M := by omega
  refine ⟨hr_pos, hceil_pos, hKM, ?_⟩
  by_cases hint : ∃ k : ℕ, (k : ℝ) = r
  · rcases hint with ⟨k, hk⟩
    have hceil_eq : ⌈r⌉₊ = k := by rw [← hk, Nat.ceil_natCast]
    have hk1 : 1 ≤ k := hceil_eq ▸ hceil_pos
    have hkM : k ≤ M := hceil_eq ▸ hceil_le
    have hsub_eq : M - (k - 1) - 1 = M - k := by omega
    have hcast_k : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
    refine ⟨p.dMin, ⟨le_rfl, hp.dMin_lt_dMax⟩, ?_, ?_⟩
    · rw [p.hypoDoseOAR_eq_twoLevelDose γOAR M hk, sum_twoLevelDose p.dMin p.dMax hkM, hceil_eq,
        hsub_eq]
      linear_combination -p.dMin * hcast_k
    · have heff := effectOAR_hypoDoseOAR hp hmin hmax.le
      rw [p.hypoDoseOAR_eq_twoLevelDose γOAR M hk, p.effectOAR_twoLevelDose hkM] at heff
      rw [hceil_eq, hsub_eq, ← heff]
      linear_combination p.φ0 p.dMin * hcast_k
  · have hfl_lt : (⌊r⌋₊ : ℝ) < r :=
      lt_of_le_of_ne (Nat.floor_le hr_pos.le) fun heq ↦ hint ⟨⌊r⌋₊, heq⟩
    have hr_lt : r < ((⌊r⌋₊ + 1 : ℕ) : ℝ) := by rw [Nat.cast_succ]; exact Nat.lt_floor_add_one r
    have hceil_le_fl : ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := Nat.ceil_le.mpr hr_lt.le
    have hfl_lt_ceil : ⌊r⌋₊ < ⌈r⌉₊ := Nat.cast_lt.mp (lt_of_lt_of_le hfl_lt (Nat.le_ceil r))
    have hK_eq_fl : ⌈r⌉₊ - 1 = ⌊r⌋₊ := by omega
    have hmem := dStarOAR_mem_Ioo hp hmin hmax.le hint
    have hflM : ⌊r⌋₊ < M := floor_ratioK0_lt hp hmin hmax.le hint
    refine ⟨p.dStarOAR γOAR M, ⟨hmem.1.le, hmem.2⟩, ?_, ?_⟩
    · rw [p.hypoDoseOAR_eq_threeLevelDose γOAR M hint, hK_eq_fl]
      exact sum_threeLevelDose p.dMin (p.dStarOAR γOAR M) p.dMax hflM
    · rw [hK_eq_fl, φ0_dStarOAR hp hmin hmax.le hint]; ring

private lemma hypoDoseOAR_lt_of_nonpos_step {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR dStar' : ℝ} {N0 K K' K0 : ℕ}
    (hminN : (N0 : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax_le : γOAR ≤ (N0 : ℝ) * p.φ0 p.dMax)
    (hdStar' : p.dMin ≤ dStar' ∧ dStar' < p.dMax)
    (hK'N : K' ≤ N0) (hK0_pos : 1 ≤ K0) (hKK0 : K + K0 = K')
    (hA : (K0 : ℝ) * p.dMin + (1 - (K0 : ℝ)) * p.dMax ≤ 0)
    (hsum₂ : ∑ i, p.hypoDoseOAR γOAR (N0 + 1) i =
      (K' : ℝ) * p.dMin + dStar' + ((N0 - K' : ℕ) : ℝ) * p.dMax)
    (heff₂ : (K' : ℝ) * p.φ0 p.dMin + p.φ0 dStar' + ((N0 - K' : ℕ) : ℝ) * p.φ0 p.dMax = γOAR) :
    ∑ i, p.hypoDoseOAR γOAR N0 i < ∑ i, p.hypoDoseOAR γOAR (N0 + 1) i := by
  have hK0_ge2 : 2 ≤ K0 := by
    by_contra hlt2
    have hK0_eq1 : K0 = 1 := by omega
    rw [hK0_eq1, Nat.cast_one] at hA
    linarith
  have hK0_sub_pos : (0 : ℝ) < (K0 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hK0_sub_cast : ((K0 - 1 : ℕ) : ℝ) = (K0 : ℝ) - 1 := by
    rw [Nat.cast_sub hK0_pos, Nat.cast_one]
  set v : ℝ := (K0 : ℝ) / (K0 - 1 : ℕ) * p.dMin
  have hv_mem : v ∈ Set.Icc p.dMin p.dMax := by
    refine ⟨?_, ?_⟩
    · have hge1 : 1 ≤ (K0 : ℝ) / (K0 - 1 : ℕ) := by
        rw [le_div_iff₀ hK0_sub_pos, hK0_sub_cast]
        linarith
      exact le_mul_of_one_le_left hdMin.le hge1
    · rw [show v = (K0 : ℝ) * p.dMin / (K0 - 1 : ℕ) by ring, div_le_iff₀ hK0_sub_pos,
        hK0_sub_cast]
      linarith
  have hm_eq : N0 - (K0 - 1) + (K0 - 1) = N0 := by omega
  have hKm : K < N0 - (K0 - 1) := by omega
  have hm_sub : N0 - (K0 - 1) - K - 1 = N0 - K' := by omega
  have hcast_K' : (K' : ℝ) = (K : ℝ) + (K0 : ℝ) := by exact_mod_cast hKK0.symm
  set g : Fin (N0 - (K0 - 1)) → ℝ := threeLevelDose p.dMin dStar' p.dMax (N0 - (K0 - 1)) K
  have hw_box : p.IsBoxFeasible (appendConst N0 g v) :=
    isBoxFeasible_appendConst N0
      (isBoxFeasible_threeLevelDose hp ⟨hdStar'.1, hdStar'.2.le⟩ _ K) hv_mem
  have hw_sum : ∑ i, appendConst N0 g v i = ∑ i, p.hypoDoseOAR γOAR (N0 + 1) i := by
    have h1 := sum_comp_appendConst id hm_eq g v
    dsimp only [id] at h1
    rw [h1, sum_threeLevelDose p.dMin dStar' p.dMax hKm, hm_sub, hsum₂]
    have hv_mul : ((K0 - 1 : ℕ) : ℝ) * v = (K0 : ℝ) * p.dMin := by
      dsimp only [v]
      field_simp
    rw [hv_mul, hcast_K']
    ring
  have hw_gt : γOAR < p.effectOAR (appendConst N0 g v) := by
    rw [effectOAR_eq_sum_φ0, sum_comp_appendConst p.φ0 hm_eq g v,
      sum_comp_threeLevelDose p.φ0 p.dMin dStar' p.dMax hKm, hm_sub]
    rw [hcast_K'] at heff₂
    have hdiff_v : ((K0 - 1 : ℕ) : ℝ) * p.φ0 v - (K0 : ℝ) * p.φ0 p.dMin =
        p.β0 * p.δ ^ 2 * ((K0 : ℝ) / (K0 - 1 : ℕ)) * p.dMin ^ 2 := by
      dsimp only [v]
      rw [φ0_def, φ0_def, hK0_sub_cast]
      have hne : (K0 : ℝ) - 1 ≠ 0 := by linarith [hK0_sub_pos, hK0_sub_cast]
      field_simp
      ring
    have hpos_v : 0 < p.β0 * p.δ ^ 2 * ((K0 : ℝ) / (K0 - 1 : ℕ)) * p.dMin ^ 2 := by
      have := hp.β0_pos; have := hp.δ_pos
      have hK0_real : (0 : ℝ) < K0 := Nat.cast_pos.mpr (by omega)
      positivity
    linarith
  rw [← hw_sum]
  exact sum_hypoDoseOAR_lt_of_effectOAR_gt hp hminN hmax_le hw_gt hw_box

section PublicHypoMono

variable {p : LQParams}

/-- Stepping from `N` to `N + 1` fractions strictly increases the total dose of the canonical
hypofractionated OAR schedule `hypoDoseOAR` whenever `d_{\min} > 0` and both fraction counts lie in
the feasible range
`(N + 1) \varphi_0(d_{\min}) \le \gamma_{\mathrm{OAR}} \le N \varphi_0(d_{\max})`. -/
theorem sum_hypoDoseOAR_lt_succ (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ} {N : ℕ}
    (hN : 0 < N) (hmin : ((N + 1 : ℕ) : ℝ) * p.φ0 p.dMin ≤ γOAR)
    (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) :
    ∑ i, p.hypoDoseOAR γOAR N i < ∑ i, p.hypoDoseOAR γOAR (N + 1) i := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  set N0 : ℕ := n + 1
  have hφmin_pos : 0 < p.φ0 p.dMin := φ0_dMin_pos hp hdMin
  have hφmax_pos : 0 < p.φ0 p.dMax := φ0_dMax_pos hp
  have hminN : (N0 : ℝ) * p.φ0 p.dMin ≤ γOAR := by
    have hle : (N0 : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N0
    exact le_trans (mul_le_mul_of_nonneg_right hle hφmin_pos.le) hmin
  have hmaxN1 : γOAR < ((N0 + 1 : ℕ) : ℝ) * p.φ0 p.dMax := by
    have hlt : (N0 : ℝ) * p.φ0 p.dMax < ((N0 + 1 : ℕ) : ℝ) * p.φ0 p.dMax := by
      rw [Nat.cast_add N0 1, Nat.cast_one]
      linarith
    exact lt_of_le_of_lt hmax hlt
  rcases eq_or_lt_of_le hmax with heq_max | hmax_lt
  · have hK0 : ((0 : ℕ) : ℝ) = p.ratioK0 γOAR N0 := by
      rw [ratioK0_def, heq_max, sub_self, Nat.cast_zero, zero_div]
    have hsumN : ∑ i, p.hypoDoseOAR γOAR N0 i = (N0 : ℝ) * p.dMax := by
      rw [p.hypoDoseOAR_eq_twoLevelDose γOAR N0 hK0,
        sum_twoLevelDose p.dMin p.dMax (Nat.zero_le _)]
      simp
    rw [hsumN]
    refine mul_dMax_lt_sum_of_effectOAR_ge hp hdMin (Nat.lt_succ_self N0)
      (isBoxFeasible_hypoDoseOAR hp hmin hmaxN1.le) ?_
    rw [effectOAR_hypoDoseOAR hp hmin hmaxN1.le, heq_max]
  · rcases hypoDoseOAR_decomp hp hminN hmax_lt with
      ⟨hr₁_pos, hceil₁_pos, hKN, dStar, hdStar, hsum₁, heff₁⟩
    rcases hypoDoseOAR_decomp hp hmin hmaxN1 with
      ⟨_, hceil₂_pos, hK'N1, dStar', hdStar', hsum₂, heff₂⟩
    set r₁ : ℝ := p.ratioK0 γOAR N0
    set r₂ : ℝ := p.ratioK0 γOAR (N0 + 1)
    set K : ℕ := ⌈r₁⌉₊ - 1
    set K' : ℕ := ⌈r₂⌉₊ - 1
    have hΔ : 0 < p.φ0 p.dMax - p.φ0 p.dMin := sub_pos.mpr (φ0_dMin_lt_φ0_dMax hp)
    have hr_diff : r₂ - r₁ = p.φ0 p.dMax / (p.φ0 p.dMax - p.φ0 p.dMin) := by
      dsimp only [r₁, r₂]
      rw [ratioK0_def, ratioK0_def, Nat.cast_add, Nat.cast_one, ← sub_div]
      congr 1
      ring
    have hr_step : r₁ + 1 < r₂ := by
      have hgt1 : 1 < p.φ0 p.dMax / (p.φ0 p.dMax - p.φ0 p.dMin) :=
        (one_lt_div hΔ).mpr (by linarith)
      linarith
    have hceil₁_lt : (⌈r₁⌉₊ : ℝ) < r₁ + 1 := by
      have hpred : ((⌈r₁⌉₊ - 1 : ℕ) : ℝ) < r₁ := Nat.lt_ceil.mp (by omega)
      have hcast : ((⌈r₁⌉₊ - 1 : ℕ) : ℝ) = (⌈r₁⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hceil₁_pos, Nat.cast_one]
      linarith
    have hceil_lt_ceil : ⌈r₁⌉₊ < ⌈r₂⌉₊ :=
      Nat.cast_lt.mp (lt_of_lt_of_le (lt_trans hceil₁_lt hr_step) (Nat.le_ceil r₂))
    have hKK' : K + 1 ≤ K' := by omega
    have hK'N : K' ≤ N0 := by omega
    set K0 : ℕ := K' - K
    have hK0_pos : 1 ≤ K0 := by omega
    have hKK0 : K + K0 = K' := by omega
    have hsub₂_nat : N0 + 1 - K' - 1 = N0 - K' := by omega
    set A : ℝ := (K0 : ℝ) * p.dMin + (1 - (K0 : ℝ)) * p.dMax
    by_cases hA : 0 < A
    · have hsub₁ : ((N0 - K - 1 : ℕ) : ℝ) = (N0 : ℝ) - (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hKN.le, Nat.cast_one]
      have hsub₂ : ((N0 + 1 - K' - 1 : ℕ) : ℝ) = (N0 : ℝ) - (K' : ℝ) := by
        rw [hsub₂_nat, Nat.cast_sub hK'N]
      have hcast_K' : (K' : ℝ) = (K : ℝ) + (K0 : ℝ) := by exact_mod_cast hKK0.symm
      set B : ℝ := (K0 : ℝ) * p.φ0 p.dMin + (1 - (K0 : ℝ)) * p.φ0 p.dMax
      have hφ_eq : p.φ0 dStar = p.φ0 dStar' + B := by
        rw [hsub₁] at heff₁
        rw [hsub₂, hcast_K'] at heff₂
        dsimp only [B]
        linarith
      have hφ_ident : p.φ0 (dStar' + A) - (p.φ0 dStar' + B) =
          p.β0 * p.δ ^ 2 *
            ((2 * dStar' - p.dMin) * A + A ^ 2 + ((K0 : ℝ) - 1) * p.dMax * (p.dMax - p.dMin)) := by
        dsimp only [A, B]
        rw [φ0_def, φ0_def, φ0_def, φ0_def]
        ring
      have hφ_pos : 0 < p.φ0 (dStar' + A) - (p.φ0 dStar' + B) := by
        rw [hφ_ident]
        have hβδ : 0 < p.β0 * p.δ ^ 2 := mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)
        have h2d : 0 < 2 * dStar' - p.dMin := by linarith [hdStar'.1]
        have hk0_nn : 0 ≤ (K0 : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hK0_pos)
        have hdMax_pos : 0 < p.dMax := hp.dMax_pos
        have hdDiff_pos : 0 < p.dMax - p.dMin := sub_pos.mpr hp.dMin_lt_dMax
        have hterm1 : 0 < (2 * dStar' - p.dMin) * A := mul_pos h2d hA
        have hterm2 : 0 < A ^ 2 := sq_pos_of_pos hA
        have hterm3 : 0 ≤ ((K0 : ℝ) - 1) * p.dMax * (p.dMax - p.dMin) := by positivity
        exact mul_pos hβδ (by linarith)
      have hdStar_nn : 0 ≤ dStar := le_trans hp.dMin_nonneg hdStar.1
      have hdStar'A_nn : 0 ≤ dStar' + A := by linarith [hp.dMin_nonneg, hdStar'.1]
      have hd_lt : dStar < dStar' + A :=
        (φ0_lt_φ0 hp hdStar_nn hdStar'A_nn).mp (by linarith)
      rw [hsum₁, hsum₂, hsub₁, hsub₂, hcast_K']
      dsimp only [A] at hd_lt
      linarith
    · push Not at hA
      rw [hsub₂_nat] at hsum₂ heff₂
      exact hypoDoseOAR_lt_of_nonpos_step hp hdMin hminN hmax_lt.le hdStar' hK'N hK0_pos hKK0 hA
        hsum₂ heff₂

/-- The total dose of the canonical hypofractionated OAR schedule `hypoDoseOAR` is strictly
increasing in the fraction count across any pair `0 < N_1 < N_2` satisfying
`N_2 \varphi_0(d_{\min}) \le \gamma_{\mathrm{OAR}} \le N_1 \varphi_0(d_{\max})` when
`d_{\min} > 0`. -/
theorem sum_hypoDoseOAR_lt_of_lt (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ}
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂)
    (hmin : (N₂ : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N₁ : ℝ) * p.φ0 p.dMax) :
    ∑ i, p.hypoDoseOAR γOAR N₁ i < ∑ i, p.hypoDoseOAR γOAR N₂ i := by
  induction hlt with
  | refl =>
    exact sum_hypoDoseOAR_lt_succ hp hdMin hN₁ hmin hmax
  | @step m hlt_m ih =>
    have hm_pos : 0 < m := lt_trans hN₁ hlt_m
    have hmin_m : (m : ℝ) * p.φ0 p.dMin ≤ γOAR := by
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact le_trans (mul_le_mul_of_nonneg_right hle (φ0_nonneg hp hp.dMin_nonneg)) hmin
    have hmax_m : γOAR ≤ (m : ℝ) * p.φ0 p.dMax := by
      have hle : (N₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hlt_m)
      exact le_trans hmax (mul_le_mul_of_nonneg_right hle (φ0_dMax_pos hp).le)
    exact lt_trans (ih hmin_m) (sum_hypoDoseOAR_lt_succ hp hdMin hm_pos hmin hmax_m)

/-- Stepping from `N` to `N + 1` fractions strictly increases the total dose of the canonical
hypofractionated tumor schedule `hypoDoseT` whenever `d_{\min} > 0` and both fraction counts lie in
the feasible range `(N + 1) \varphi_T(d_{\min}) \le \gamma_T \le N \varphi_T(d_{\max})`. -/
theorem sum_hypoDoseT_lt_succ (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ} {N : ℕ}
    (hN : 0 < N) (hmin : ((N + 1 : ℕ) : ℝ) * p.φT p.dMin ≤ γT)
    (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    ∑ i, p.hypoDoseT γT N i < ∑ i, p.hypoDoseT γT (N + 1) i := by
  rw [← tumorAsOAR_hypoDoseOAR, ← tumorAsOAR_hypoDoseOAR]
  exact sum_hypoDoseOAR_lt_succ (tumorAsOAR_wellPosed hp) hdMin hN
    (by rwa [tumorAsOAR_φ0]) (by rwa [tumorAsOAR_φ0])

/-- The total dose of the canonical hypofractionated tumor schedule `hypoDoseT` is strictly
increasing in the fraction count across any pair `0 < N_1 < N_2` satisfying
`N_2 \varphi_T(d_{\min}) \le \gamma_T \le N_1 \varphi_T(d_{\max})` when `d_{\min} > 0`. -/
theorem sum_hypoDoseT_lt_of_lt (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γT : ℝ}
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂)
    (hmin : (N₂ : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N₁ : ℝ) * p.φT p.dMax) :
    ∑ i, p.hypoDoseT γT N₁ i < ∑ i, p.hypoDoseT γT N₂ i := by
  rw [← tumorAsOAR_hypoDoseOAR, ← tumorAsOAR_hypoDoseOAR]
  exact sum_hypoDoseOAR_lt_of_lt (tumorAsOAR_wellPosed hp) hdMin hN₁ hlt
    (by rwa [tumorAsOAR_φ0]) (by rwa [tumorAsOAR_φ0])

end PublicHypoMono

end HypoDoseMono

end LQParams

end Papers.arxiv_2102_08237
