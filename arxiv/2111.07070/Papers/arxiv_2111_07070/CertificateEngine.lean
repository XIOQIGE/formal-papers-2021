module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing-Yu Ma, Quan-Lin Li, "Sensitivity-Based
   Optimization for Blockchain Selfish Mining", arXiv:2111.07070 (v1),
   https://arxiv.org/abs/2111.07070. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07070.SensitivityAndOptimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Rational and Polynomial Sensitivity Certifiers

Computable rational and Bernstein-polynomial verification engines for finite-state blockchain
selfish-mining models:

1. **Exact rational stationary and potential certifiers**:
   - `Papers.arxiv_2111_07070.qRateRat`, `Papers.arxiv_2111_07070.unitRewardRat`,
     `Papers.arxiv_2111_07070.unitSensitivityRat`,
     `Papers.arxiv_2111_07070.checkStationaryRat`, and
     `Papers.arxiv_2111_07070.checkUnitPotentialRat`, together with soundness theorems
     identifying `stationaryDist`, `unitAvgProfit`, `unitPerfPotential`, and `correctedABar`
     at rational policies `p ∈ [0, 1]`.
2. **Degree-6 Bernstein polynomial certifier on `[0, 1]`**:
   - `Papers.arxiv_2111_07070.evalPoly`, `Papers.arxiv_2111_07070.bernsteinCoeff`,
     `Papers.arxiv_2111_07070.polyDeriv`, `Papers.arxiv_2111_07070.polyMul`, and
     `Papers.arxiv_2111_07070.checkPolyStationarySign`, proving strict positivity or
     negativity of `correctedABar P p` across all interior policies `p ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2111_07070.qRateRat`, `Papers.arxiv_2111_07070.unitRewardRat`,
  `Papers.arxiv_2111_07070.unitSensitivityRat`, `Papers.arxiv_2111_07070.totalWeightRat`,
  `Papers.arxiv_2111_07070.unitAvgProfitRat`, `Papers.arxiv_2111_07070.correctedABarRat`.
* `Papers.arxiv_2111_07070.checkStationaryRat`,
  `Papers.arxiv_2111_07070.stationaryDist_eq_of_checkStationaryRat`,
  `Papers.arxiv_2111_07070.unitAvgProfit_eq_of_checkStationaryRat`,
  `Papers.arxiv_2111_07070.checkUnitPotentialRat`,
  `Papers.arxiv_2111_07070.unitPerfPotential_eq_of_checkUnitPotentialRat`,
  `Papers.arxiv_2111_07070.correctedABar_eq_of_checkUnitPotentialRat`.
* `Papers.arxiv_2111_07070.evalPoly`, `Papers.arxiv_2111_07070.bernsteinCoeff`,
  `Papers.arxiv_2111_07070.polyDeriv`, `Papers.arxiv_2111_07070.polyMul`,
  `Papers.arxiv_2111_07070.checkPolyStationarySign`,
  `Papers.arxiv_2111_07070.correctedABar_pos_of_checkPolyStationarySign`,
  `Papers.arxiv_2111_07070.correctedABar_neg_of_checkPolyStationarySign`.

## Source correspondence

* Computational certification infrastructure supporting exact verification of counterexamples and
  monotonicity regimes for Jing-Yu Ma and Quan-Lin Li,
  *Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2111_07070

/-! ### 1. Exact rational stationary and potential certifiers -/

/-- Exact rational off-diagonal transition rate matching `offDiagRate`. -/
def qOffDiagRat (m : ℕ) (lam1 lam2 mu p : ℚ) (s t : OmegaState m) : ℚ :=
  if t.n1 = s.n1 + 1 ∧ t.n2 = s.n2 then
    lam1
  else if t.n1 = s.n1 ∧ t.n2 = s.n2 + 1 then
    if inPartA1 m s then (1 - p) * lam2 else lam2
  else if s ≠ rootState m ∧ t = rootState m then
    if inPartA1 m s then mu * p
    else if inPartA2 m s || inPartB s then mu
    else 0
  else 0

/-- Exact rational diagonal generator entry matching `generator_diag_eq`. -/
def qDiagRat (m : ℕ) (lam1 lam2 mu p : ℚ) (s : OmegaState m) : ℚ :=
  -((if inPartB s = false then lam1 else 0) +
    (if s.n2 < m then
      if inPartA1 m s then (1 - p) * lam2 else lam2
    else 0) +
    (if s ≠ rootState m then
      if inPartA1 m s then mu * p
      else if inPartA2 m s || inPartB s then mu
      else 0
    else 0))

/-- Exact rational generator entry matching `generator P (p : ℝ) s t`. -/
def qRateRat (m : ℕ) (lam1 lam2 mu p : ℚ) (s t : OmegaState m) : ℚ :=
  if s = t then qDiagRat m lam1 lam2 mu p s else qOffDiagRat m lam1 lam2 mu p s t

/-- Cast of `qRateRat` to `ℝ` coincides with `generator P (p : ℝ)`. -/
theorem qRateRat_eq (P : SelfishMiningParams) (lam1 lam2 mu p : ℚ)
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (s t : OmegaState P.m) :
    ((qRateRat P.m lam1 lam2 mu p s t : ℚ) : ℝ) = generator P (p : ℝ) s t := by
  by_cases hst : s = t
  · subst hst
    simp only [qRateRat, ↓reduceIte, qDiagRat, generator_diag_eq]
    split_ifs <;> · push_cast [h1, h2, h3]; ring
  · simp only [qRateRat, hst, ↓reduceIte, qOffDiagRat, generator_apply_of_ne P (p : ℝ) hst,
      offDiagRate_def]
    split_ifs <;> · push_cast [h1, h2, h3]; ring

/-- Exact rational unit-reward rate matching `unitRewardVec P (p : ℝ) s`. -/
def unitRewardRat (m : ℕ) (mu p : ℚ) (s : OmegaState m) : ℚ :=
  if inPartA1 m s then (s.n2 : ℚ) * mu * p
  else if inPartA2 m s then (m : ℚ) * mu
  else 0

/-- Cast of `unitRewardRat` to `ℝ` coincides with `unitRewardVec P (p : ℝ)`. -/
theorem unitRewardRat_eq (P : SelfishMiningParams) (mu p : ℚ) (h3 : P.mu = (mu : ℝ))
    (s : OmegaState P.m) :
    ((unitRewardRat P.m mu p s : ℚ) : ℝ) = unitRewardVec P (p : ℝ) s := by
  by_cases hA1 : inPartA1 P.m s = true
  · simp only [unitRewardRat, hA1, ↓reduceIte, unitRewardVec_of_inPartA1 P (p : ℝ) hA1]
    push_cast [h3]
    rfl
  · have hA1f : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hA1
    by_cases hA2 : inPartA2 P.m s = true
    · simp only [unitRewardRat, hA1f, Bool.false_eq_true, ↓reduceIte, hA2,
        unitRewardVec_of_inPartA2 P (p : ℝ) hA2]
      push_cast [h3]
      rfl
    · have hA2f : inPartA2 P.m s = false := Bool.eq_false_iff.mpr hA2
      simp [unitRewardRat, hA1f, hA2f]

/-- Exact rational unit-reward sensitivity kernel matching `sensitivityKernel P 1 g s`. -/
def unitSensitivityRat (m : ℕ) (lam2 mu : ℚ) (a : ℕ → ℕ → ℚ) (s : OmegaState m) : ℚ :=
  if inPartA1 m s then
    mu * a 0 0 - (mu - lam2) * a s.n1 s.n2 - lam2 * a s.n1 (s.n2 + 1) + (s.n2 : ℚ) * mu
  else 0

/-- Cast of `unitSensitivityRat` to `ℝ` coincides with `sensitivityKernel P 1 g s`. -/
theorem unitSensitivityRat_eq (P : SelfishMiningParams) (lam2 mu : ℚ)
    (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (a : ℕ → ℕ → ℚ) {g : OmegaState P.m → ℝ}
    (ha : ∀ u : OmegaState P.m, g u = ((a u.n1 u.n2 : ℚ) : ℝ))
    (s : OmegaState P.m) :
    ((unitSensitivityRat P.m lam2 mu a s : ℚ) : ℝ) = sensitivityKernel P 1 g s := by
  by_cases hs : inPartA1 P.m s = true
  · simp only [unitSensitivityRat, hs, ↓reduceIte, sensitivityKernel_of_inPartA1 P 1 g hs]
    have h0 : g (rootState P.m) = ((a 0 0 : ℚ) : ℝ) := by simpa using ha (rootState P.m)
    have hr : g (rightStep s (lt_of_inPartA1 hs)) = ((a s.n1 (s.n2 + 1) : ℚ) : ℝ) := by
      simpa using ha (rightStep s (lt_of_inPartA1 hs))
    rw [h0, ha s, hr]
    push_cast [h2, h3]
    ring
  · have hfalse : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hs
    simp [unitSensitivityRat, hfalse]

/-- Total unnormalized stationary weight `∑ s, w s.n1 s.n2`. -/
def totalWeightRat (m : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
  ∑ s : OmegaState m, w s.n1 s.n2

/-- Rational normalized unit-reward average profit `unitAvgProfitRat`. -/
def unitAvgProfitRat (m : ℕ) (mu p : ℚ) (w : ℕ → ℕ → ℚ) : ℚ :=
  (∑ s : OmegaState m, w s.n1 s.n2 * unitRewardRat m mu p s) / totalWeightRat m w

/-- Rational corrected sensitivity coefficient `correctedABarRat`. -/
def correctedABarRat (m : ℕ) (lam2 mu : ℚ) (w a : ℕ → ℕ → ℚ) : ℚ :=
  (∑ s ∈ Finset.univ.filter (fun s : OmegaState m ↦ inPartA1 m s = true),
    w s.n1 s.n2 * unitSensitivityRat m lam2 mu a s) / totalWeightRat m w

/-- Boolean certifier verifying that `w` defines a nonnegative nonzero left null-vector of the
rational generator at `(m, lam1, lam2, mu, p)`. -/
def checkStationaryRat (m : ℕ) (lam1 lam2 mu p : ℚ) (w : ℕ → ℕ → ℚ) : Bool :=
  decide (0 < totalWeightRat m w) &&
    decide (∀ s : OmegaState m, 0 ≤ w s.n1 s.n2) &&
    decide (∀ t : OmegaState m,
      ∑ s : OmegaState m, w s.n1 s.n2 * qRateRat m lam1 lam2 mu p s t = 0)

/-- Soundness of `checkStationaryRat`: identifies `stationaryDist P (p : ℝ)` at every state. -/
theorem stationaryDist_eq_of_checkStationaryRat (P : SelfishMiningParams)
    (lam1 lam2 mu p : ℚ) (w : ℕ → ℕ → ℚ)
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hp0 : (0 : ℚ) ≤ p) (hp1 : p ≤ 1)
    (hcheck : checkStationaryRat P.m lam1 lam2 mu p w = true) (s : OmegaState P.m) :
    stationaryDist P (p : ℝ) s = ((w s.n1 s.n2 / totalWeightRat P.m w : ℚ) : ℝ) := by
  simp only [checkStationaryRat, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hW_pos, hw_nonneg⟩, hbal⟩ := hcheck
  set W : ℚ := totalWeightRat P.m w
  have hW_ne : (W : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hW_pos.ne'
  let π : OmegaState P.m → ℝ := fun u ↦ ((w u.n1 u.n2 / W : ℚ) : ℝ)
  have hπ_prob : IsProbDist π := by
    refine ⟨fun u ↦ ?_, ?_⟩
    · simp only [π, Rat.cast_div]
      exact div_nonneg (Rat.cast_nonneg.mpr (hw_nonneg u)) (Rat.cast_nonneg.mpr hW_pos.le)
    · simp only [π, Rat.cast_div, ← Finset.sum_div, ← Rat.cast_sum]
      change ((totalWeightRat P.m w : ℚ) : ℝ) / (W : ℝ) = 1
      exact div_self hW_ne
  have hπ_stat : π ᵥ* generator P (p : ℝ) = 0 := by
    ext t
    simp only [Matrix.vecMul, dotProduct, π, ← qRateRat_eq P lam1 lam2 mu p h1 h2 h3,
      Rat.cast_div, div_mul_eq_mul_div, ← Finset.sum_div, ← Rat.cast_mul, ← Rat.cast_sum,
      Pi.zero_apply]
    rw [hbal t, Rat.cast_zero, zero_div]
  have hpIcc : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  have heq := eq_stationaryDist_of_vecMul_eq_zero P hpIcc hπ_prob hπ_stat
  exact congr_fun heq.symm s

/-- Exact rational evaluation of `unitAvgProfit P (p : ℝ)` from `checkStationaryRat`. -/
theorem unitAvgProfit_eq_of_checkStationaryRat (P : SelfishMiningParams)
    (lam1 lam2 mu p : ℚ) (w : ℕ → ℕ → ℚ)
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hp0 : (0 : ℚ) ≤ p) (hp1 : p ≤ 1)
    (hcheck : checkStationaryRat P.m lam1 lam2 mu p w = true) :
    unitAvgProfit P (p : ℝ) = ((unitAvgProfitRat P.m mu p w : ℚ) : ℝ) := by
  rw [unitAvgProfit_def, ProbabilityTheory.ctmcAvgReward_apply]
  have hstat := stationaryDist_eq_of_checkStationaryRat P lam1 lam2 mu p w h1 h2 h3 hp0 hp1 hcheck
  simp_rw [hstat, ← unitRewardRat_eq P mu p h3]
  simp only [unitAvgProfitRat, Rat.cast_div, div_mul_eq_mul_div, ← Finset.sum_div,
    ← Rat.cast_mul, ← Rat.cast_sum]

/-- Boolean certifier verifying that `a` is the `w`-normalized rational unit-reward Poisson
potential at `(m, lam1, lam2, mu, p)`. -/
def checkUnitPotentialRat (m : ℕ) (lam1 lam2 mu p : ℚ) (w a : ℕ → ℕ → ℚ) : Bool :=
  let etaU := unitAvgProfitRat m mu p w
  checkStationaryRat m lam1 lam2 mu p w &&
    decide (∑ s : OmegaState m, w s.n1 s.n2 * a s.n1 s.n2 = 0) &&
    decide (∀ s : OmegaState m,
      -(∑ t : OmegaState m, qRateRat m lam1 lam2 mu p s t * a t.n1 t.n2) =
        unitRewardRat m mu p s - etaU)

/-- Soundness of `checkUnitPotentialRat`: identifies `unitPerfPotential P (p : ℝ)` at every state.
-/
theorem unitPerfPotential_eq_of_checkUnitPotentialRat (P : SelfishMiningParams)
    (lam1 lam2 mu p : ℚ) (w a : ℕ → ℕ → ℚ)
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hp0 : (0 : ℚ) ≤ p) (hp1 : p ≤ 1)
    (hcheck : checkUnitPotentialRat P.m lam1 lam2 mu p w a = true) (s : OmegaState P.m) :
    unitPerfPotential P (p : ℝ) s = ((a s.n1 s.n2 : ℚ) : ℝ) := by
  simp only [checkUnitPotentialRat, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hstat_check, horth⟩, hpois⟩ := hcheck
  have hstat :=
    stationaryDist_eq_of_checkStationaryRat P lam1 lam2 mu p w h1 h2 h3 hp0 hp1 hstat_check
  have heta :=
    unitAvgProfit_eq_of_checkStationaryRat P lam1 lam2 mu p w h1 h2 h3 hp0 hp1 hstat_check
  have hpIcc : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  let g : OmegaState P.m → ℝ := fun u ↦ ((a u.n1 u.n2 : ℚ) : ℝ)
  have hnorm : ProbabilityTheory.IsNormCTMCPoissonPotential (generator P (p : ℝ))
      (stationaryDist P (p : ℝ)) (unitRewardVec P (p : ℝ)) g := by
    rw [ProbabilityTheory.isNormCTMCPoissonPotential_iff,
      ProbabilityTheory.isCTMCPoissonPotential_iff]
    refine ⟨?_, ?_⟩
    · ext u
      rw [Matrix.neg_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← unitAvgProfit_def, heta, ← unitRewardRat_eq P mu p h3]
      simp_rw [← qRateRat_eq P lam1 lam2 mu p h1 h2 h3, g]
      have hu := congrArg (Rat.cast : ℚ → ℝ) (hpois u)
      simpa [Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub] using hu
    · simp only [dotProduct, g]
      simp_rw [hstat]
      simp only [Rat.cast_div, div_mul_eq_mul_div, ← Finset.sum_div, ← Rat.cast_mul,
        ← Rat.cast_sum]
      rw [horth, Rat.cast_zero, zero_div]
  have heq := ProbabilityTheory.eq_of_isNormCTMCPoissonPotential
    (isMarkovGenerator_generator P hpIcc) (isProbDist_stationaryDist P (p : ℝ))
    (stationaryDist_vecMul_generator P hpIcc) (isUnit_ctmcFundamentalShift_generator P hpIcc)
    hnorm
  exact (congr_fun heq s).symm

/-- Exact rational evaluation of `correctedABar P (p : ℝ)` from `checkUnitPotentialRat`. -/
theorem correctedABar_eq_of_checkUnitPotentialRat (P : SelfishMiningParams)
    (lam1 lam2 mu p : ℚ) (w a : ℕ → ℕ → ℚ)
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hp0 : (0 : ℚ) ≤ p) (hp1 : p ≤ 1)
    (hcheck : checkUnitPotentialRat P.m lam1 lam2 mu p w a = true) :
    correctedABar P (p : ℝ) = ((correctedABarRat P.m lam2 mu w a : ℚ) : ℝ) := by
  have hstat_check : checkStationaryRat P.m lam1 lam2 mu p w = true := by
    simp only [checkUnitPotentialRat, Bool.and_eq_true] at hcheck
    exact hcheck.1.1
  have hstat :=
    stationaryDist_eq_of_checkStationaryRat P lam1 lam2 mu p w h1 h2 h3 hp0 hp1 hstat_check
  have ha :=
    unitPerfPotential_eq_of_checkUnitPotentialRat P lam1 lam2 mu p w a h1 h2 h3 hp0 hp1 hcheck
  rw [correctedABar_def]
  simp_rw [hstat, ← unitSensitivityRat_eq P lam2 mu h2 h3 a ha]
  simp only [correctedABarRat, Rat.cast_div, div_mul_eq_mul_div, ← Finset.sum_div,
    ← Rat.cast_mul, ← Rat.cast_sum]

/-! ### 2. Degree-6 Bernstein polynomial certifier on `[0, 1]` -/

/-- Evaluation of a rational coefficient vector `c : Fin n → ℚ` as a polynomial in `p : ℝ`. -/
def evalPoly (n : ℕ) (c : Fin n → ℚ) (p : ℝ) : ℝ :=
  ∑ k : Fin n, (c k : ℝ) * p ^ k.val

/-- Degree-`d` Bernstein basis coefficient `i` of a polynomial `c : Fin (d + 1) → ℚ` on `[0, 1]`. -/
def bernsteinCoeff (d : ℕ) (c : Fin (d + 1) → ℚ) (i : Fin (d + 1)) : ℚ :=
  ∑ k : Fin (d + 1),
    if k.val ≤ i.val then
      c k * ((Nat.choose i.val k.val : ℚ) / (Nat.choose d k.val : ℚ))
    else 0

private lemma sum_comm_univ {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) :
    ∑ x : α, ∑ y : β, f x y = ∑ y : β, ∑ x : α, f x y :=
  Finset.sum_comm

/-- Exact Bernstein basis expansion of `evalPoly (d + 1) c p` for all `p : ℝ`. -/
theorem evalPoly_eq_sum_bernstein (d : ℕ) (c : Fin (d + 1) → ℚ) (p : ℝ) :
    evalPoly (d + 1) c p =
      ∑ i : Fin (d + 1), (bernsteinCoeff d c i : ℝ) *
        ((Nat.choose d i.val : ℝ) * p ^ i.val * (1 - p) ^ (d - i.val)) := by
  symm
  simp only [bernsteinCoeff, Rat.cast_sum, Finset.sum_mul]
  have hsplit : ∀ i k : Fin (d + 1),
      ((if k.val ≤ i.val then
          c k * ((Nat.choose i.val k.val : ℚ) / (Nat.choose d k.val : ℚ))
        else 0 : ℚ) : ℝ) *
          ((Nat.choose d i.val : ℝ) * p ^ i.val * (1 - p) ^ (d - i.val)) =
      if k.val ≤ i.val then
        (c k : ℝ) * p ^ k.val *
          (p ^ (i.val - k.val) * (1 - p) ^ ((d - k.val) - (i.val - k.val)) *
            (Nat.choose (d - k.val) (i.val - k.val) : ℝ))
      else 0 := by
    intro i k
    split_ifs with hki
    · have hmul_real :
          ((Nat.choose i.val k.val : ℝ) / (Nat.choose d k.val : ℝ)) *
            (Nat.choose d i.val : ℝ) =
          (Nat.choose (d - k.val) (i.val - k.val) : ℝ) := by
        have hik : i.val - k.val ≤ d - k.val := by omega
        rw [Nat.cast_choose (K := ℝ) hki, Nat.cast_choose (K := ℝ) (Nat.lt_succ_iff.mp k.isLt),
          Nat.cast_choose (K := ℝ) (Nat.lt_succ_iff.mp i.isLt), Nat.cast_choose (K := ℝ) hik,
          show (d - k.val) - (i.val - k.val) = d - i.val by omega]
        have hf1 : (Nat.factorial k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : (Nat.factorial (i.val - k.val) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : (Nat.factorial (d - k.val) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf4 : (Nat.factorial i.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf5 : (Nat.factorial (d - i.val) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
      have hpow : p ^ i.val = p ^ k.val * p ^ (i.val - k.val) := by
        rw [← pow_add, Nat.add_sub_of_le hki]
      have hexp : d - i.val = (d - k.val) - (i.val - k.val) := by omega
      push_cast
      rw [hpow, hexp]
      calc (c k : ℝ) * ((Nat.choose i.val k.val : ℝ) / (Nat.choose d k.val : ℝ)) *
            ((Nat.choose d i.val : ℝ) * (p ^ k.val * p ^ (i.val - k.val)) *
              (1 - p) ^ ((d - k.val) - (i.val - k.val)))
          = (c k : ℝ) * p ^ k.val *
              (p ^ (i.val - k.val) * (1 - p) ^ ((d - k.val) - (i.val - k.val)) *
                (((Nat.choose i.val k.val : ℝ) / (Nat.choose d k.val : ℝ)) *
                  (Nat.choose d i.val : ℝ))) := by ring
        _ = (c k : ℝ) * p ^ k.val *
              (p ^ (i.val - k.val) * (1 - p) ^ ((d - k.val) - (i.val - k.val)) *
                (Nat.choose (d - k.val) (i.val - k.val) : ℝ)) := by rw [hmul_real]
    · simp
  simp_rw [hsplit]
  rw [sum_comm_univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hbij :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ k.val ≤ i.val),
        p ^ (i.val - k.val) * (1 - p) ^ ((d - k.val) - (i.val - k.val)) *
          (Nat.choose (d - k.val) (i.val - k.val) : ℝ) =
      ∑ j ∈ Finset.range (d - k.val + 1),
        p ^ j * (1 - p) ^ ((d - k.val) - j) * (Nat.choose (d - k.val) j : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ i.val - k.val)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (by omega)
    · have h1 : k.val ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
      have h2 : k.val ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at hj
      have hkj : k.val + j < d + 1 := by omega
      exact ⟨⟨k.val + j, hkj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k.val j⟩,
        Nat.add_sub_cancel_left k.val j⟩
  rw [hbij, ← add_pow p (1 - p) (d - k.val)]
  simp

/-- Nonnegativity of `evalPoly (d + 1) c p` on `[0, 1]` from nonnegative Bernstein coefficients. -/
theorem evalPoly_nonneg_of_bernstein (d : ℕ) (c : Fin (d + 1) → ℚ)
    (hc : ∀ i : Fin (d + 1), 0 ≤ bernsteinCoeff d c i)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ evalPoly (d + 1) c p := by
  rw [evalPoly_eq_sum_bernstein]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (Rat.cast_nonneg.mpr (hc i))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.mpr hp.2) _))

/-- Strict positivity of `evalPoly (d + 1) c p` on `[0, 1]` from strictly positive Bernstein
coefficients. -/
theorem evalPoly_pos_of_bernstein (d : ℕ) (c : Fin (d + 1) → ℚ)
    (hc : ∀ i : Fin (d + 1), 0 < bernsteinCoeff d c i)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < evalPoly (d + 1) c p := by
  have hterm : ∀ i : Fin (d + 1),
      0 ≤ (bernsteinCoeff d c i : ℝ) *
        ((Nat.choose d i.val : ℝ) * p ^ i.val * (1 - p) ^ (d - i.val)) := fun i ↦
    mul_nonneg (Rat.cast_nonneg.mpr (hc i).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
        (pow_nonneg (sub_nonneg.mpr hp.2) _))
  have hpos_sum :
      0 < ∑ i : Fin (d + 1),
        (Nat.choose d i.val : ℝ) * p ^ i.val * (1 - p) ^ (d - i.val) := by
    have hconst := evalPoly_eq_sum_bernstein d (fun k : Fin (d + 1) ↦ if k.val = 0 then 1 else 0) p
    have heval_one :
        evalPoly (d + 1) (fun k : Fin (d + 1) ↦ if k.val = 0 then 1 else 0) p = 1 := by
      simp only [evalPoly]
      rw [Fin.sum_univ_succ]
      simp
    have hbern_one : ∀ i : Fin (d + 1),
        bernsteinCoeff d (fun k : Fin (d + 1) ↦ if k.val = 0 then 1 else 0) i = 1 := by
      intro i
      simp only [bernsteinCoeff]
      rw [Fin.sum_univ_succ]
      simp
    simp_rw [hbern_one, Rat.cast_one, one_mul] at hconst
    rw [← hconst, heval_one]
    exact zero_lt_one
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
  have hi₀_nonneg :
      0 ≤ (Nat.choose d i₀.val : ℝ) * p ^ i₀.val * (1 - p) ^ (d - i₀.val) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.mpr hp.2) _)
  have hi₀_pos :
      0 < (bernsteinCoeff d c i₀ : ℝ) *
        ((Nat.choose d i₀.val : ℝ) * p ^ i₀.val * (1 - p) ^ (d - i₀.val)) :=
    mul_pos (Rat.cast_pos.mpr (hc i₀)) (hi₀_nonneg.lt_of_ne' hi₀)
  rw [evalPoly_eq_sum_bernstein]
  exact lt_of_lt_of_le hi₀_pos
    (Finset.single_le_sum (fun i _ ↦ hterm i) (Finset.mem_univ i₀))

/-- Strict negativity of `evalPoly (d + 1) c p` on `[0, 1]` from strictly negative Bernstein
coefficients. -/
theorem evalPoly_neg_of_bernstein (d : ℕ) (c : Fin (d + 1) → ℚ)
    (hc : ∀ i : Fin (d + 1), bernsteinCoeff d c i < 0)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    evalPoly (d + 1) c p < 0 := by
  have hpos : 0 < evalPoly (d + 1) (-c) p := by
    refine evalPoly_pos_of_bernstein d (-c) (fun i ↦ ?_) hp
    have hite : ∀ x : Fin (d + 1),
        (if x.val ≤ i.val then
          -(c x * ((Nat.choose i.val x.val : ℚ) / (Nat.choose d x.val : ℚ)))
        else 0) =
        -(if x.val ≤ i.val then
          c x * ((Nat.choose i.val x.val : ℚ) / (Nat.choose d x.val : ℚ))
        else 0) := fun x ↦ by split_ifs <;> ring
    have heq : bernsteinCoeff d (-c) i = -bernsteinCoeff d c i := by
      simp_rw [bernsteinCoeff, Pi.neg_apply, neg_mul, hite, Finset.sum_neg_distrib]
    linarith [hc i]
  have hneg : evalPoly (d + 1) (-c) p = -evalPoly (d + 1) c p := by
    simp [evalPoly, Finset.sum_neg_distrib]
  linarith

/-- Formal polynomial derivative operator `Fin (d + 1) → ℚ` to `Fin d → ℚ`. -/
def polyDeriv (d : ℕ) (c : Fin (d + 1) → ℚ) : Fin d → ℚ :=
  fun k ↦ ((k.val + 1 : ℕ) : ℚ) * c k.succ

/-- Exact `HasDerivAt` identity for `evalPoly (d + 1) c`. -/
theorem hasDerivAt_evalPoly (d : ℕ) (c : Fin (d + 1) → ℚ) (p : ℝ) :
    HasDerivAt (fun t ↦ evalPoly (d + 1) c t) (evalPoly d (polyDeriv d c) p) p := by
  have heq : (fun t ↦ evalPoly (d + 1) c t) =
      fun t ↦ (c 0 : ℝ) + ∑ k ∈ (Finset.univ : Finset (Fin d)),
        (c k.succ : ℝ) * t ^ (k.val + 1) := by
    ext t
    simp only [evalPoly]
    rw [Fin.sum_univ_succ]
    simp
  rw [heq]
  have hsum' : HasDerivAt
      (∑ k ∈ (Finset.univ : Finset (Fin d)), fun t : ℝ ↦ (c k.succ : ℝ) * t ^ (k.val + 1))
      (∑ k ∈ (Finset.univ : Finset (Fin d)),
        (c k.succ : ℝ) * (((k.val + 1 : ℕ) : ℝ) * p ^ k.val)) p :=
    HasDerivAt.sum fun (k : Fin d) _ ↦ by
      simpa using (hasDerivAt_pow (k.val + 1) p).const_mul (c k.succ : ℝ)
  rw [Finset.sum_fn] at hsum'
  have hsum := (hasDerivAt_const p (c 0 : ℝ)).add hsum'
  convert hsum using 1
  simp only [evalPoly, polyDeriv, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Formal polynomial multiplication mapping `(Fin (m + 1) → ℚ) × (Fin (n + 1) → ℚ)` to
`Fin (m + n + 1) → ℚ`. -/
def polyMul (m n : ℕ) (a : Fin (m + 1) → ℚ) (b : Fin (n + 1) → ℚ) : Fin (m + n + 1) → ℚ :=
  fun k ↦ ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), if i.val + j.val = k.val then a i * b j else 0

/-- Evaluation of `polyMul m n a b` equals the product of evaluations. -/
theorem evalPoly_polyMul (m n : ℕ) (a : Fin (m + 1) → ℚ) (b : Fin (n + 1) → ℚ) (p : ℝ) :
    evalPoly (m + n + 1) (polyMul m n a b) p =
      evalPoly (m + 1) a p * evalPoly (n + 1) b p := by
  simp only [evalPoly, polyMul, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  have hterm : ∀ k : Fin (m + n + 1), ∀ i : Fin (m + 1), ∀ j : Fin (n + 1),
      ((if i.val + j.val = k.val then a i * b j else 0 : ℚ) : ℝ) * p ^ k.val =
      if i.val + j.val = k.val then
        (a i : ℝ) * p ^ i.val * ((b j : ℝ) * p ^ j.val)
      else 0 := by
    intro k i j
    split_ifs with h
    · push_cast
      rw [← h, pow_add]
      ring
    · simp
  simp_rw [hterm]
  trans ∑ j : Fin (n + 1), ∑ i : Fin (m + 1), ∑ k : Fin (m + n + 1),
      if i.val + j.val = k.val then (a i : ℝ) * p ^ i.val * ((b j : ℝ) * p ^ j.val) else 0
  · rw [Finset.sum_comm]
    trans ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), ∑ k : Fin (m + n + 1),
        if i.val + j.val = k.val then (a i : ℝ) * p ^ i.val * ((b j : ℝ) * p ^ j.val) else 0
    · apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    · exact Finset.sum_comm
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hmem : (⟨i.val + j.val, by omega⟩ : Fin (m + n + 1)) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (m + n + 1))))
    ⟨i.val + j.val, by omega⟩]
  · split_ifs
    · rfl
    · contradiction
  · intro k _ hk
    have hne : i.val + j.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    split_ifs
    · contradiction
    · rfl
  · intro h
    exact absurd hmem h

/-- Constant part of the affine generator `qRateRat m lam1 lam2 mu 0`. -/
def qRateConstRat (m : ℕ) (lam1 lam2 mu : ℚ) (s t : OmegaState m) : ℚ :=
  qRateRat m lam1 lam2 mu 0 s t

/-- Slope part of the affine generator `qRateRat m lam1 lam2 mu 1 - qRateRat m lam1 lam2 mu 0`. -/
def qRateSlopeRat (m : ℕ) (lam1 lam2 mu : ℚ) (s t : OmegaState m) : ℚ :=
  qRateRat m lam1 lam2 mu 1 s t - qRateRat m lam1 lam2 mu 0 s t

/-- Exact affine representation of `generator P p s t` in terms of `qRateConstRat` and
`qRateSlopeRat`. -/
theorem generator_eq_const_add_mul_slope (P : SelfishMiningParams) (lam1 lam2 mu : ℚ)
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (p : ℝ) (s t : OmegaState P.m) :
    generator P p s t =
      (qRateConstRat P.m lam1 lam2 mu s t : ℝ) +
        p * (qRateSlopeRat P.m lam1 lam2 mu s t : ℝ) := by
  have hsub := congr_fun (congr_fun (generator_sub_generator P p 0) s) t
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_zero] at hsub
  have hc : ((qRateConstRat P.m lam1 lam2 mu s t : ℚ) : ℝ) = generator P 0 s t := by
    simpa [qRateConstRat] using qRateRat_eq P lam1 lam2 mu 0 h1 h2 h3 s t
  have hs : ((qRateSlopeRat P.m lam1 lam2 mu s t : ℚ) : ℝ) =
      generator P 1 s t - generator P 0 s t := by
    simp only [qRateSlopeRat, Rat.cast_sub]
    rw [show ((qRateRat P.m lam1 lam2 mu 1 s t : ℚ) : ℝ) = generator P 1 s t by
        simpa using qRateRat_eq P lam1 lam2 mu 1 h1 h2 h3 s t,
      show ((qRateRat P.m lam1 lam2 mu 0 s t : ℚ) : ℝ) = generator P 0 s t by
        simpa using qRateRat_eq P lam1 lam2 mu 0 h1 h2 h3 s t]
  rw [hc, hs]
  linarith

/-- Degree-`d` coefficient (`d : Fin 8`) of `(∑ s, wPoly s * Q(p) s t)` for degree-6 polynomial
weights `wPoly : ℕ → ℕ → (Fin 7 → ℚ)`. -/
def polyBalanceCoeff (m : ℕ) (lam1 lam2 mu : ℚ)
    (wPoly : ℕ → ℕ → (Fin 7 → ℚ)) (t : OmegaState m) (d : Fin 8) : ℚ :=
  ∑ s : OmegaState m,
    ((if h : d.val < 7 then
      wPoly s.n1 s.n2 ⟨d.val, h⟩ * qRateConstRat m lam1 lam2 mu s t
    else 0) +
    (if h : 0 < d.val then
      wPoly s.n1 s.n2 ⟨d.val - 1, by omega⟩ * qRateSlopeRat m lam1 lam2 mu s t
    else 0))

/-- Sum of degree-6 weight polynomials across all states in `OmegaState m`. -/
def wSumPoly (m : ℕ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ)) : Fin 7 → ℚ :=
  fun k ↦ ∑ s : OmegaState m, wPoly s.n1 s.n2 k

/-- Degree-7 numerator polynomial of the unnormalized unit-reward rate `∑ s, wPoly s * f_unit(s)`.
-/
def etaNumPoly (m : ℕ) (mu : ℚ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ)) : Fin 8 → ℚ :=
  fun d ↦ ∑ s : OmegaState m,
    if inPartA1 m s then
      if h : 0 < d.val then (s.n2 : ℚ) * mu * wPoly s.n1 s.n2 ⟨d.val - 1, by omega⟩ else 0
    else if inPartA2 m s then
      if h : d.val < 7 then (m : ℚ) * mu * wPoly s.n1 s.n2 ⟨d.val, h⟩ else 0
    else 0

/-- Degree-12 quotient-rule numerator polynomial `etaNumPoly' * wSumPoly - etaNumPoly * wSumPoly'`.
-/
def derivNumPoly (m : ℕ) (mu : ℚ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ)) : Fin 13 → ℚ :=
  fun k ↦
    polyMul 6 6 (polyDeriv 7 (etaNumPoly m mu wPoly)) (wSumPoly m wPoly) k -
      polyMul 7 5 (etaNumPoly m mu wPoly) (polyDeriv 6 (wSumPoly m wPoly)) k

/-- Boolean certifier verifying that `wPoly` gives a degree-6 stationary polynomial vector on
`[0, 1]` whose derivative numerator has strictly positive (`wantPos = true`) or strictly negative
(`wantPos = false`) Bernstein coefficients across `[0, 1]`. -/
def checkPolyStationarySign (m : ℕ) (lam1 lam2 mu : ℚ)
    (wPoly : ℕ → ℕ → (Fin 7 → ℚ)) (wantPos : Bool) : Bool :=
  decide (∀ s : OmegaState m, ∀ i : Fin 7, 0 ≤ bernsteinCoeff 6 (wPoly s.n1 s.n2) i) &&
  decide (∀ i : Fin 7, 0 < bernsteinCoeff 6 (wSumPoly m wPoly) i) &&
  decide (∀ t : OmegaState m, ∀ d : Fin 8, polyBalanceCoeff m lam1 lam2 mu wPoly t d = 0) &&
  (if wantPos then
    decide (∀ i : Fin 13, 0 < bernsteinCoeff 12 (derivNumPoly m mu wPoly) i)
  else
    decide (∀ i : Fin 13, bernsteinCoeff 12 (derivNumPoly m mu wPoly) i < 0))

private lemma evalPoly_etaNumPoly (P : SelfishMiningParams) (mu : ℚ) (h3 : P.mu = (mu : ℝ))
    (wPoly : ℕ → ℕ → (Fin 7 → ℚ)) (p : ℝ) :
    evalPoly 8 (etaNumPoly P.m mu wPoly) p =
      ∑ s : OmegaState P.m, evalPoly 7 (wPoly s.n1 s.n2) p * unitRewardVec P p s := by
  simp only [evalPoly, etaNumPoly, Rat.cast_sum, Finset.sum_mul]
  rw [sum_comm_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hA1 : inPartA1 P.m s = true
  · simp only [hA1, ↓reduceIte, unitRewardVec_of_inPartA1 P p hA1]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Rat.cast_zero, zero_mul, zero_add,
      Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta, Rat.cast_mul, pow_succ']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast [h3]
    ring
  · have hA1f : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hA1
    by_cases hA2 : inPartA2 P.m s = true
    · simp only [hA1f, Bool.false_eq_true, ↓reduceIte, hA2, unitRewardVec_of_inPartA2 P p hA2]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Rat.cast_zero, zero_mul, add_zero,
        Fin.val_castSucc, Fin.is_lt, Fin.eta, Rat.cast_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast [h3]
      ring
    · have hA2f : inPartA2 P.m s = false := Bool.eq_false_iff.mpr hA2
      simp [hA1f, hA2f]

private lemma poly_stationary_ratio_eq (P : SelfishMiningParams)
    (lam1 lam2 mu : ℚ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ))
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hw_nonneg : ∀ s : OmegaState P.m, ∀ i : Fin 7, 0 ≤ bernsteinCoeff 6 (wPoly s.n1 s.n2) i)
    (hsum_pos : ∀ i : Fin 7, 0 < bernsteinCoeff 6 (wSumPoly P.m wPoly) i)
    (hbal : ∀ t : OmegaState P.m, ∀ d : Fin 8, polyBalanceCoeff P.m lam1 lam2 mu wPoly t d = 0)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < evalPoly 7 (wSumPoly P.m wPoly) p ∧
      unitAvgProfit P p =
        evalPoly 8 (etaNumPoly P.m mu wPoly) p / evalPoly 7 (wSumPoly P.m wPoly) p := by
  have hden_pos : 0 < evalPoly 7 (wSumPoly P.m wPoly) p :=
    evalPoly_pos_of_bernstein 6 (wSumPoly P.m wPoly) hsum_pos hp
  have hsum_eq :
      ∑ s : OmegaState P.m, evalPoly 7 (wPoly s.n1 s.n2) p =
        evalPoly 7 (wSumPoly P.m wPoly) p := by
    simp only [evalPoly, wSumPoly, Rat.cast_sum, Finset.sum_mul]
    exact sum_comm_univ _
  let π : OmegaState P.m → ℝ := fun s ↦
    evalPoly 7 (wPoly s.n1 s.n2) p / evalPoly 7 (wSumPoly P.m wPoly) p
  have hπ_prob : IsProbDist π := by
    refine ⟨fun s ↦ ?_, ?_⟩
    · exact div_nonneg (evalPoly_nonneg_of_bernstein 6 (wPoly s.n1 s.n2) (hw_nonneg s) hp)
        hden_pos.le
    · simp only [π, ← Finset.sum_div, hsum_eq]
      exact div_self hden_pos.ne'
  have hπ_stat : π ᵥ* generator P p = 0 := by
    ext t
    have hnum_zero :
        ∑ s : OmegaState P.m, evalPoly 7 (wPoly s.n1 s.n2) p * generator P p s t = 0 := by
      have hexp :
          ∑ s : OmegaState P.m, evalPoly 7 (wPoly s.n1 s.n2) p * generator P p s t =
            evalPoly 8 (polyBalanceCoeff P.m lam1 lam2 mu wPoly t) p := by
        simp only [evalPoly, polyBalanceCoeff, Rat.cast_sum, Rat.cast_add, Finset.sum_mul]
        rw [sum_comm_univ (α := Fin 8) (β := OmegaState P.m)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [generator_eq_const_add_mul_slope P lam1 lam2 mu h1 h2 h3 p s t]
        have hpart1 :
            ∑ d : Fin 8,
              ((if h : d.val < 7 then
                  wPoly s.n1 s.n2 ⟨d.val, h⟩ * qRateConstRat P.m lam1 lam2 mu s t
                else 0 : ℚ) : ℝ) * p ^ d.val =
              (∑ k : Fin 7, (wPoly s.n1 s.n2 k : ℝ) * p ^ k.val) *
                (qRateConstRat P.m lam1 lam2 mu s t : ℝ) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Rat.cast_zero, zero_mul,
            add_zero, Fin.val_castSucc, Fin.is_lt, Fin.eta, Rat.cast_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        have hpart2 :
            ∑ d : Fin 8,
              ((if h : 0 < d.val then
                  wPoly s.n1 s.n2 ⟨d.val - 1, by omega⟩ * qRateSlopeRat P.m lam1 lam2 mu s t
                else 0 : ℚ) : ℝ) * p ^ d.val =
              (∑ k : Fin 7, (wPoly s.n1 s.n2 k : ℝ) * p ^ k.val) *
                (p * (qRateSlopeRat P.m lam1 lam2 mu s t : ℝ)) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Rat.cast_zero, zero_mul,
            zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta, Rat.cast_mul,
            pow_succ']
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        simp_rw [add_mul, Finset.sum_add_distrib, hpart1, hpart2, ← Finset.sum_mul]
        ring
      rw [hexp]
      simp [evalPoly, hbal t]
    simp only [Matrix.vecMul, dotProduct, π, div_mul_eq_mul_div, ← Finset.sum_div, hnum_zero,
      zero_div, Pi.zero_apply]
  have heq := eq_stationaryDist_of_vecMul_eq_zero P hp hπ_prob hπ_stat
  refine ⟨hden_pos, ?_⟩
  rw [unitAvgProfit_def, ProbabilityTheory.ctmcAvgReward_apply, ← heq]
  simp only [π, div_mul_eq_mul_div, ← Finset.sum_div, evalPoly_etaNumPoly P mu h3 wPoly p]

private lemma correctedABar_eq_derivNumPoly_div (P : SelfishMiningParams)
    (lam1 lam2 mu : ℚ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ))
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hw_nonneg : ∀ s : OmegaState P.m, ∀ i : Fin 7, 0 ≤ bernsteinCoeff 6 (wPoly s.n1 s.n2) i)
    (hsum_pos : ∀ i : Fin 7, 0 < bernsteinCoeff 6 (wSumPoly P.m wPoly) i)
    (hbal : ∀ t : OmegaState P.m, ∀ d : Fin 8, polyBalanceCoeff P.m lam1 lam2 mu wPoly t d = 0)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    correctedABar P p =
      evalPoly 13 (derivNumPoly P.m mu wPoly) p / (evalPoly 7 (wSumPoly P.m wPoly) p) ^ 2 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hden_pos : 0 < evalPoly 7 (wSumPoly P.m wPoly) p :=
    (poly_stationary_ratio_eq P lam1 lam2 mu wPoly h1 h2 h3 hw_nonneg hsum_pos hbal hpIcc).1
  have hdiv_deriv : HasDerivAt
      (fun t ↦ evalPoly 8 (etaNumPoly P.m mu wPoly) t / evalPoly 7 (wSumPoly P.m wPoly) t)
      ((evalPoly 7 (polyDeriv 7 (etaNumPoly P.m mu wPoly)) p * evalPoly 7 (wSumPoly P.m wPoly) p -
        evalPoly 8 (etaNumPoly P.m mu wPoly) p * evalPoly 6 (polyDeriv 6 (wSumPoly P.m wPoly)) p) /
        (evalPoly 7 (wSumPoly P.m wPoly) p) ^ 2) p :=
    (hasDerivAt_evalPoly 7 (etaNumPoly P.m mu wPoly) p).div
      (hasDerivAt_evalPoly 6 (wSumPoly P.m wPoly) p) hden_pos.ne'
  have hcongr :
      (fun t ↦ evalPoly 8 (etaNumPoly P.m mu wPoly) t / evalPoly 7 (wSumPoly P.m wPoly) t) =ᶠ[𝓝 p]
        unitAvgProfit P := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact (poly_stationary_ratio_eq P lam1 lam2 mu wPoly h1 h2 h3 hw_nonneg hsum_pos hbal
      (Set.Ioo_subset_Icc_self ht)).2.symm
  have hd_unit := hdiv_deriv.congr_of_eventuallyEq hcongr.symm
  have heq_deriv := hd_unit.unique (hasDerivAt_unitAvgProfit P hp)
  rw [unitAvgProfitDeriv_def] at heq_deriv
  rw [← heq_deriv]
  congr 1
  simp only [evalPoly, derivNumPoly, Rat.cast_sub]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hm1 := evalPoly_polyMul 6 6 (polyDeriv 7 (etaNumPoly P.m mu wPoly)) (wSumPoly P.m wPoly) p
  have hm2 := evalPoly_polyMul 7 5 (etaNumPoly P.m mu wPoly) (polyDeriv 6 (wSumPoly P.m wPoly)) p
  simp only [evalPoly] at hm1 hm2
  rw [hm1, hm2]

/-- Soundness of `checkPolyStationarySign` (positive branch): proves `0 < correctedABar P p`
for all `p ∈ (0, 1)`. -/
theorem correctedABar_pos_of_checkPolyStationarySign (P : SelfishMiningParams)
    (lam1 lam2 mu : ℚ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ))
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hcheck : checkPolyStationarySign P.m lam1 lam2 mu wPoly true = true)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < correctedABar P p := by
  simp only [checkPolyStationarySign, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hw_nonneg, hsum_pos⟩, hbal⟩, hnum_pos⟩ := hcheck
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  rw [correctedABar_eq_derivNumPoly_div P lam1 lam2 mu wPoly h1 h2 h3 hw_nonneg hsum_pos hbal hp]
  have hden_pos : 0 < evalPoly 7 (wSumPoly P.m wPoly) p :=
    (poly_stationary_ratio_eq P lam1 lam2 mu wPoly h1 h2 h3 hw_nonneg hsum_pos hbal hpIcc).1
  exact div_pos (evalPoly_pos_of_bernstein 12 (derivNumPoly P.m mu wPoly) hnum_pos hpIcc)
    (sq_pos_of_pos hden_pos)

/-- Soundness of `checkPolyStationarySign` (negative branch): proves `correctedABar P p < 0`
for all `p ∈ (0, 1)`. -/
theorem correctedABar_neg_of_checkPolyStationarySign (P : SelfishMiningParams)
    (lam1 lam2 mu : ℚ) (wPoly : ℕ → ℕ → (Fin 7 → ℚ))
    (h1 : P.lambda1 = (lam1 : ℝ)) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hcheck : checkPolyStationarySign P.m lam1 lam2 mu wPoly false = true)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    correctedABar P p < 0 := by
  simp only [checkPolyStationarySign, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hw_nonneg, hsum_pos⟩, hbal⟩, hnum_neg⟩ := hcheck
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  rw [correctedABar_eq_derivNumPoly_div P lam1 lam2 mu wPoly h1 h2 h3 hw_nonneg hsum_pos hbal hp]
  have hden_pos : 0 < evalPoly 7 (wSumPoly P.m wPoly) p :=
    (poly_stationary_ratio_eq P lam1 lam2 mu wPoly h1 h2 h3 hw_nonneg hsum_pos hbal hpIcc).1
  exact div_neg_of_neg_of_pos
    (evalPoly_neg_of_bernstein 12 (derivNumPoly P.m mu wPoly) hnum_neg hpIcc)
    (sq_pos_of_pos hden_pos)

end Papers.arxiv_2111_07070
