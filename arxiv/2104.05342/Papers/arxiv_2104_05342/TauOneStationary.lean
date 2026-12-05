module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil Łopuszański, Jacek Miękisz, "Random
   walks with asymmetric time delays", arXiv:2104.05342 (v1), https://arxiv.org/abs/2104.05342,
   DOI: https://doi.org/10.1103/PhysRevE.105.064131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_05342.StepModel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Stationary History Distribution for `τ = 1`

This module formalizes the one-step history classification, total-probability equations (Eqs.
(5a)–(5c), lines 193–202), and exact closed-form stationary history distribution `π^h` for the
step-function model at delay `τ = 1` and `ω = 1` in Section "Analytical results" of Kamil
Łopuszański and Jacek Miękisz, *Random walks with asymmetric time delays*, `arXiv:2104.05342`
(`v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `histRight`, `histLeft`, `histSame`: canonical nearest-neighbor histories `(x - 1, x)`,
  `(x + 1, x)`, and `(x, x)` of length `2` (`τ = 1`), corresponding to `(x, -)` and `(x, +)` in
  line 193, with classification `history_tau1_cases` and reflection identities.
* `stateMarginal_tau1_eq_add`, `stateMarginal_tau1_boundary_left`,
  `stateMarginal_tau1_boundary_right`: total-probability decomposition relating physical-state
  probabilities `π(x)` to history probabilities `π^h(x, -)` and `π^h(x, +)` (Eqs. (5a)–(5c)).
* `stationaryHistoryWeight`, `stationaryHistoryMeasure`: explicit closed-form stationary
  distribution `π^h` on `History 1` for every `d : ℤ`, proved to be a probability measure
  (`stationaryHistoryMeasure_isProbability`) and invariant under `stepHistoryKernel d 1`
  (`stationaryHistoryMeasure_invariant`).

## Source correspondence

* History states `(x, -)` and `(x, +)` at `τ = 1` (line 193) ↦ `histRight`, `histLeft`.
* Total probability equations relating `π` and `π^h` (Eqs. (5a)–(5c), lines 196–202) ↦
  `stateMarginal_tau1_eq_add`, `stateMarginal_tau1_boundary_left`,
  `stateMarginal_tau1_boundary_right`.
* Stationary probability distribution `π^h` on `History 1` (lines 193–216) ↦
  `stationaryHistoryWeight`, `stationaryHistoryMeasure`, `stationaryHistoryMeasure_invariant`.

## Formalization Notes

None (see `AnalyticalResults.lean` for the exact rational values at `d = -1` and `d = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_05342

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

/-! ### History Classification at `τ = 1` -/

/-- History `(x - 1, x)` arriving at `x` from the left, written `(x, -)` in line 193. -/
def histRight (x : ℤ) : History 1 :=
  ⟨![x - 1, x], fun i => by fin_cases i; norm_num⟩

/-- History `(x + 1, x)` arriving at `x` from the right, written `(x, +)` in line 193. -/
def histLeft (x : ℤ) : History 1 :=
  ⟨![x + 1, x], fun i => by fin_cases i; norm_num⟩

/-- Stationary lazy history `(x, x)` at `τ = 1`. -/
def histSame (x : ℤ) : History 1 :=
  ⟨![x, x], fun i => by fin_cases i; norm_num⟩

@[simp]
theorem histRight_apply_zero (x : ℤ) : (histRight x).1 0 = x - 1 := by
  simp [histRight]

@[simp]
theorem histRight_apply_one (x : ℤ) : (histRight x).1 1 = x := by
  simp [histRight]

@[simp]
theorem histRight_apply_last (x : ℤ) : (histRight x).1 (Fin.last 1) = x := by
  simp [histRight]

@[simp]
theorem histLeft_apply_zero (x : ℤ) : (histLeft x).1 0 = x + 1 := by
  simp [histLeft]

@[simp]
theorem histLeft_apply_one (x : ℤ) : (histLeft x).1 1 = x := by
  simp [histLeft]

@[simp]
theorem histLeft_apply_last (x : ℤ) : (histLeft x).1 (Fin.last 1) = x := by
  simp [histLeft]

@[simp]
theorem histSame_apply_zero (x : ℤ) : (histSame x).1 0 = x := by
  simp [histSame]

@[simp]
theorem histSame_apply_one (x : ℤ) : (histSame x).1 1 = x := by
  simp [histSame]

@[simp]
theorem histSame_apply_last (x : ℤ) : (histSame x).1 (Fin.last 1) = x := by
  simp [histSame]

theorem histRight_injective : Function.Injective histRight := by
  intro x y h
  have hlast := congr_arg (fun k : History 1 => k.1 (Fin.last 1)) h
  simpa using hlast

theorem histLeft_injective : Function.Injective histLeft := by
  intro x y h
  have hlast := congr_arg (fun k : History 1 => k.1 (Fin.last 1)) h
  simpa using hlast

theorem histSame_injective : Function.Injective histSame := by
  intro x y h
  have hlast := congr_arg (fun k : History 1 => k.1 (Fin.last 1)) h
  simpa using hlast

theorem histRight_ne_histLeft (x y : ℤ) : histRight x ≠ histLeft y := by
  intro h
  have h0 := congr_arg (fun k : History 1 => k.1 0) h
  have h1 := congr_arg (fun k : History 1 => k.1 (Fin.last 1)) h
  simp only [histRight_apply_zero, histLeft_apply_zero, histRight_apply_last,
    histLeft_apply_last] at h0 h1
  omega

theorem histRight_ne_histSame (x y : ℤ) : histRight x ≠ histSame y := by
  intro h
  have h0 := congr_arg (fun k : History 1 => k.1 0) h
  have h1 := congr_arg (fun k : History 1 => k.1 (Fin.last 1)) h
  simp only [histRight_apply_zero, histSame_apply_zero, histRight_apply_last,
    histSame_apply_last] at h0 h1
  omega

theorem histLeft_ne_histSame (x y : ℤ) : histLeft x ≠ histSame y := by
  intro h
  have h0 := congr_arg (fun k : History 1 => k.1 0) h
  have h1 := congr_arg (fun k : History 1 => k.1 (Fin.last 1)) h
  simp only [histLeft_apply_zero, histSame_apply_zero, histLeft_apply_last,
    histSame_apply_last] at h0 h1
  omega

/-- Every `h : History 1` with current position `x = h.1 (Fin.last 1)` is `histRight x`,
`histLeft x`, or `histSame x`. -/
theorem history_tau1_cases (h : History 1) :
    h = histRight (h.1 (Fin.last 1)) ∨
      h = histLeft (h.1 (Fin.last 1)) ∨
      h = histSame (h.1 (Fin.last 1)) := by
  have hadj := h.2 0
  rw [abs_le] at hadj
  have h0_eq : h.1 0 = h.1 (Fin.last 1) - 1 ∨
      h.1 0 = h.1 (Fin.last 1) + 1 ∨
      h.1 0 = h.1 (Fin.last 1) := by
    change -1 ≤ h.1 (Fin.last 1) - h.1 0 ∧ h.1 (Fin.last 1) - h.1 0 ≤ 1 at hadj
    omega
  rcases h0_eq with hR | hL | hS
  · left
    ext i
    fin_cases i <;> simp [hR, Fin.last]
  · right; left
    ext i
    fin_cases i <;> simp [hL, Fin.last]
  · right; right
    ext i
    fin_cases i <;> simp [hS, Fin.last]

@[simp]
theorem stepRight_tau1_eq_histRight (h : History 1) :
    stepRight h = histRight (h.1 (Fin.last 1) + 1) := by
  ext i
  fin_cases i
  · simpa using stepRight_apply_castSucc h 0
  · simpa using stepRight_apply_last h

@[simp]
theorem stepLeft_tau1_eq_histLeft (h : History 1) :
    stepLeft h = histLeft (h.1 (Fin.last 1) - 1) := by
  ext i
  fin_cases i
  · simpa using stepLeft_apply_castSucc h 0
  · simpa using stepLeft_apply_last h

@[simp]
theorem negHistory_histRight (x : ℤ) : negHistory (histRight x) = histLeft (-x) := by
  ext i
  fin_cases i <;> simp
  ring

@[simp]
theorem negHistory_histLeft (x : ℤ) : negHistory (histLeft x) = histRight (-x) := by
  ext i
  fin_cases i <;> simp
  ring

@[simp]
theorem negHistory_histSame (x : ℤ) : negHistory (histSame x) = histSame (-x) := by
  ext i
  fin_cases i <;> simp

/-! ### Invariant Measure Recurrences and Total Probability Equations (Eqs. 5a–5c) -/

/-- Any measure `πh` on `History 1` invariant under `stepHistoryKernel d 1` assigns zero mass to
every lazy history `histSame x`. -/
theorem invariant_tau1_apply_histSame_eq_zero {d : ℤ} {πh : Measure (History 1)}
    (hinv : (stepHistoryKernel d 1).Invariant πh) (x : ℤ) :
    πh {histSame x} = 0 := by
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton] at hinv
  rw [← hinv (histSame x)]
  have hzero :
      (fun h : History 1 => πh {h} * stepHistoryKernel d 1 h {histSame x}) = 0 := by
    funext h
    have hneR : histSame x ≠ stepRight h := by
      rw [stepRight_tau1_eq_histRight]
      exact (histRight_ne_histSame _ _).symm
    have hneL : histSame x ≠ stepLeft h := by
      rw [stepLeft_tau1_eq_histLeft]
      exact (histLeft_ne_histSame _ _).symm
    simp [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL]
  simp [hzero]

/-- Balance equation at `histRight x` for any `stepHistoryKernel d 1`-invariant measure `πh`. -/
theorem invariant_tau1_apply_histRight {d : ℤ} {πh : Measure (History 1)}
    (hinv : (stepHistoryKernel d 1).Invariant πh) (x : ℤ) :
    πh {histRight x} =
      πh {histRight (x - 1)} * ENNReal.ofReal (stepRightProb d (histRight (x - 1))) +
        πh {histLeft (x - 1)} * ENNReal.ofReal (stepRightProb d (histLeft (x - 1))) := by
  classical
  have hinv_copy := hinv
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton] at hinv
  rw [← hinv (histRight x)]
  have hsupport :
      ∀ h : History 1,
        h ∉ ({histRight (x - 1), histLeft (x - 1), histSame (x - 1)} : Finset (History 1)) →
        πh {h} * stepHistoryKernel d 1 h {histRight x} = 0 := by
    intro h hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have hneR : histRight x ≠ stepRight h := by
      rw [stepRight_tau1_eq_histRight]
      intro heq
      have hlast : h.1 (Fin.last 1) = x - 1 := by
        have := histRight_injective heq
        omega
      rcases history_tau1_cases h with h1 | h2 | h3
      · rw [hlast] at h1; exact hmem.1 h1
      · rw [hlast] at h2; exact hmem.2.1 h2
      · rw [hlast] at h3; exact hmem.2.2 h3
    have hneL : histRight x ≠ stepLeft h := by
      rw [stepLeft_tau1_eq_histLeft]
      exact histRight_ne_histLeft _ _
    rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]
  rw [tsum_eq_sum hsupport]
  have hne1 : histRight (x - 1) ≠ histLeft (x - 1) := histRight_ne_histLeft _ _
  have hne2 : histRight (x - 1) ≠ histSame (x - 1) := histRight_ne_histSame _ _
  have hne3 : histLeft (x - 1) ≠ histSame (x - 1) := histLeft_ne_histSame _ _
  rw [Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton,
    invariant_tau1_apply_histSame_eq_zero hinv_copy (x - 1), zero_mul, add_zero]
  have hR1 : histRight x = stepRight (histRight (x - 1)) := by simp
  have hR2 : histRight x = stepRight (histLeft (x - 1)) := by simp
  conv_lhs =>
    arg 1; arg 2; rw [hR1, stepHistoryKernel_apply_stepRight]
  conv_lhs =>
    arg 2; arg 2; rw [hR2, stepHistoryKernel_apply_stepRight]

/-- Balance equation at `histLeft x` for any `stepHistoryKernel d 1`-invariant measure `πh`. -/
theorem invariant_tau1_apply_histLeft {d : ℤ} {πh : Measure (History 1)}
    (hinv : (stepHistoryKernel d 1).Invariant πh) (x : ℤ) :
    πh {histLeft x} =
      πh {histRight (x + 1)} * ENNReal.ofReal (stepLeftProb d (histRight (x + 1))) +
        πh {histLeft (x + 1)} * ENNReal.ofReal (stepLeftProb d (histLeft (x + 1))) := by
  classical
  have hinv_copy := hinv
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton] at hinv
  rw [← hinv (histLeft x)]
  have hsupport :
      ∀ h : History 1,
        h ∉ ({histRight (x + 1), histLeft (x + 1), histSame (x + 1)} : Finset (History 1)) →
        πh {h} * stepHistoryKernel d 1 h {histLeft x} = 0 := by
    intro h hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have hneR : histLeft x ≠ stepRight h := by
      rw [stepRight_tau1_eq_histRight]
      exact (histRight_ne_histLeft _ _).symm
    have hneL : histLeft x ≠ stepLeft h := by
      rw [stepLeft_tau1_eq_histLeft]
      intro heq
      have hlast : h.1 (Fin.last 1) = x + 1 := by
        have := histLeft_injective heq
        omega
      rcases history_tau1_cases h with h1 | h2 | h3
      · rw [hlast] at h1; exact hmem.1 h1
      · rw [hlast] at h2; exact hmem.2.1 h2
      · rw [hlast] at h3; exact hmem.2.2 h3
    rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]
  rw [tsum_eq_sum hsupport]
  have hne1 : histRight (x + 1) ≠ histLeft (x + 1) := histRight_ne_histLeft _ _
  have hne2 : histRight (x + 1) ≠ histSame (x + 1) := histRight_ne_histSame _ _
  have hne3 : histLeft (x + 1) ≠ histSame (x + 1) := histLeft_ne_histSame _ _
  rw [Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton,
    invariant_tau1_apply_histSame_eq_zero hinv_copy (x + 1), zero_mul, add_zero]
  have hL1 : histLeft x = stepLeft (histRight (x + 1)) := by simp
  have hL2 : histLeft x = stepLeft (histLeft (x + 1)) := by simp
  conv_lhs =>
    arg 1; arg 2; rw [hL1, stepHistoryKernel_apply_stepLeft]
  conv_lhs =>
    arg 2; arg 2; rw [hL2, stepHistoryKernel_apply_stepLeft]

/-- Total probability formula at `τ = 1` (Eq. (5a), line 198): for any invariant history
distribution `πh`, `π({x}) = πh({histRight x}) + πh({histLeft x})`. -/
theorem stateMarginal_tau1_eq_add {d : ℤ} {πh : Measure (History 1)}
    (hinv : (stepHistoryKernel d 1).Invariant πh) (x : ℤ) :
    stateMarginal πh {x} = πh {histRight x} + πh {histLeft x} := by
  classical
  rw [stateMarginal_singleton_eq_tsum]
  have hsupport :
      ∀ h : History 1,
        h ∉ ({histRight x, histLeft x, histSame x} : Finset (History 1)) →
        (if h.1 (Fin.last 1) = x then πh {h} else 0) = 0 := by
    intro h hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    split_ifs with hlast
    · rcases history_tau1_cases h with h1 | h2 | h3
      · rw [hlast] at h1; exact absurd h1 hmem.1
      · rw [hlast] at h2; exact absurd h2 hmem.2.1
      · rw [hlast] at h3; exact absurd h3 hmem.2.2
    · rfl
  rw [tsum_eq_sum hsupport]
  have hne1 : histRight x ≠ histLeft x := histRight_ne_histLeft _ _
  have hne2 : histRight x ≠ histSame x := histRight_ne_histSame _ _
  have hne3 : histLeft x ≠ histSame x := histLeft_ne_histSame _ _
  rw [Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton]
  simp [invariant_tau1_apply_histSame_eq_zero hinv x]

/-- Left-boundary total-probability identity `π(-(d + 1)) = π^h(-(d + 1), +)` when `πh` is
supported on `reducedHistorySet d 1` (Eq. (5b), line 199). -/
theorem stateMarginal_tau1_boundary_left {d : ℤ} {πh : Measure (History 1)}
    (hinv : (stepHistoryKernel d 1).Invariant πh)
    (hsupp : ∀ h ∉ reducedHistorySet d 1, πh {h} = 0) :
    stateMarginal πh {-(d + 1)} = πh {histLeft (-(d + 1))} := by
  have hout : histRight (-(d + 1)) ∉ reducedHistorySet d 1 := by
    intro hmem
    rw [mem_reducedHistorySet_iff] at hmem
    have h0 := hmem 0
    simp only [histRight_apply_zero, mem_reducedStateSet_iff] at h0
    omega
  rw [stateMarginal_tau1_eq_add hinv, hsupp _ hout, zero_add]

/-- Right-boundary total-probability identity `π(d + 2) = π^h(d + 2, -)` when `πh` is supported
on `reducedHistorySet d 1` (Eq. (5c), line 200). -/
theorem stateMarginal_tau1_boundary_right {d : ℤ} {πh : Measure (History 1)}
    (hinv : (stepHistoryKernel d 1).Invariant πh)
    (hsupp : ∀ h ∉ reducedHistorySet d 1, πh {h} = 0) :
    stateMarginal πh {d + 2} = πh {histRight (d + 2)} := by
  have hout : histLeft (d + 2) ∉ reducedHistorySet d 1 := by
    intro hmem
    rw [mem_reducedHistorySet_iff] at hmem
    have h0 := hmem 0
    simp only [histLeft_apply_zero, mem_reducedStateSet_iff] at h0
    omega
  rw [stateMarginal_tau1_eq_add hinv, hsupp _ hout, add_zero]

/-! ### Closed-Form Stationary History Measure for `τ = 1` -/

private def weightRightPos (d x : ℤ) : ℝ :=
  if -d ≤ x ∧ x ≤ d then 4 / (16 * (d : ℝ) + 14)
  else if x = d + 1 then 2 / (16 * (d : ℝ) + 14)
  else if x = d + 2 then 1 / (16 * (d : ℝ) + 14)
  else 0

private def weightLeftPos (d x : ℤ) : ℝ :=
  if -(d + 1) ≤ x ∧ x ≤ d - 1 then 4 / (16 * (d : ℝ) + 14)
  else if x = d then 2 / (16 * (d : ℝ) + 14)
  else if x = d + 1 then 1 / (16 * (d : ℝ) + 14)
  else 0

private def weightRightZero (x : ℤ) : ℝ :=
  if x = 0 then 4 / 14
  else if x = 1 then 2 / 14
  else if x = 2 then 1 / 14
  else 0

private def weightLeftZero (x : ℤ) : ℝ :=
  if x = -1 then 4 / 14
  else if x = 0 then 2 / 14
  else if x = 1 then 1 / 14
  else 0

private def rawWeightNonneg (d : ℤ) (h : History 1) : ℝ := by
  classical
  exact if 0 < d then
    if h = histRight (h.1 (Fin.last 1)) then weightRightPos d (h.1 (Fin.last 1))
    else if h = histLeft (h.1 (Fin.last 1)) then weightLeftPos d (h.1 (Fin.last 1))
    else 0
  else
    if h = histRight (h.1 (Fin.last 1)) then weightRightZero (h.1 (Fin.last 1))
    else if h = histLeft (h.1 (Fin.last 1)) then weightLeftZero (h.1 (Fin.last 1))
    else 0

private def rawWeight (d : ℤ) (h : History 1) : ℝ :=
  if 0 ≤ d then rawWeightNonneg d h else rawWeightNonneg (-d - 1) (negHistory h)

private theorem weightRightPos_nonneg {d : ℤ} (hd : 0 < d) (x : ℤ) :
    0 ≤ weightRightPos d x := by
  have hdR : (0 : ℝ) < 16 * (d : ℝ) + 14 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold weightRightPos
  split_ifs <;> positivity

private theorem weightLeftPos_nonneg {d : ℤ} (hd : 0 < d) (x : ℤ) :
    0 ≤ weightLeftPos d x := by
  have hdR : (0 : ℝ) < 16 * (d : ℝ) + 14 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold weightLeftPos
  split_ifs <;> positivity

private theorem rawWeightNonneg_nonneg (d : ℤ) (h : History 1) :
    0 ≤ rawWeightNonneg d h := by
  by_cases hdpos : 0 < d
  · unfold rawWeightNonneg
    simp only [hdpos, ↓reduceIte]
    split_ifs
    · exact weightRightPos_nonneg hdpos _
    · exact weightLeftPos_nonneg hdpos _
    · exact le_refl 0
  · unfold rawWeightNonneg weightRightZero weightLeftZero
    simp only [hdpos, ↓reduceIte]
    split_ifs <;> norm_num

private theorem rawWeight_nonneg (d : ℤ) (h : History 1) : 0 ≤ rawWeight d h := by
  by_cases hd : 0 ≤ d
  · unfold rawWeight
    simp only [hd, ↓reduceIte]
    exact rawWeightNonneg_nonneg d h
  · unfold rawWeight
    simp only [hd, ↓reduceIte]
    exact rawWeightNonneg_nonneg (-d - 1) (negHistory h)

/-- Stationary probability weight of a history `h : History 1` at parameter `d : ℤ`. -/
def stationaryHistoryWeight (d : ℤ) (h : History 1) : ℝ≥0 :=
  ⟨rawWeight d h, rawWeight_nonneg d h⟩

/-- Closed-form stationary probability measure `π^h` on `History 1` at parameter `d : ℤ`. -/
def stationaryHistoryMeasure (d : ℤ) : Measure (History 1) :=
  Measure.sum fun h => (stationaryHistoryWeight d h : ℝ≥0∞) • Measure.dirac h

theorem stationaryHistoryMeasure_apply_singleton (d : ℤ) (h : History 1) :
    stationaryHistoryMeasure d {h} = (stationaryHistoryWeight d h : ℝ≥0∞) := by
  unfold stationaryHistoryMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton h)]
  rw [tsum_eq_single h]
  · simp
  · intro h' hne
    simp [hne]

theorem stationaryHistoryWeight_histRight_of_pos {d : ℤ} (hd : 0 < d) (x : ℤ) :
    (stationaryHistoryWeight d (histRight x) : ℝ) =
      if -d ≤ x ∧ x ≤ d then 4 / (16 * (d : ℝ) + 14)
      else if x = d + 1 then 2 / (16 * (d : ℝ) + 14)
      else if x = d + 2 then 1 / (16 * (d : ℝ) + 14)
      else 0 := by
  change rawWeight d (histRight x) = _
  unfold rawWeight rawWeightNonneg
  simp [le_of_lt hd, hd, weightRightPos]

theorem stationaryHistoryWeight_histLeft_of_pos {d : ℤ} (hd : 0 < d) (x : ℤ) :
    (stationaryHistoryWeight d (histLeft x) : ℝ) =
      if -(d + 1) ≤ x ∧ x ≤ d - 1 then 4 / (16 * (d : ℝ) + 14)
      else if x = d then 2 / (16 * (d : ℝ) + 14)
      else if x = d + 1 then 1 / (16 * (d : ℝ) + 14)
      else 0 := by
  change rawWeight d (histLeft x) = _
  simp only [rawWeight, rawWeightNonneg, le_of_lt hd, hd, ↓reduceIte, histLeft_apply_last,
    eq_false (histRight_ne_histLeft x x).symm, weightLeftPos]

theorem stationaryHistoryWeight_histSame (d x : ℤ) :
    (stationaryHistoryWeight d (histSame x) : ℝ) = 0 := by
  change rawWeight d (histSame x) = 0
  simp only [rawWeight, rawWeightNonneg, histSame_apply_last,
    eq_false (histRight_ne_histSame x x).symm, eq_false (histLeft_ne_histSame x x).symm,
    negHistory_histSame, eq_false (histRight_ne_histSame (-x) (-x)).symm,
    eq_false (histLeft_ne_histSame (-x) (-x)).symm, ↓reduceIte]
  split_ifs <;> rfl

theorem stationaryHistoryWeight_histRight_zero (x : ℤ) :
    (stationaryHistoryWeight 0 (histRight x) : ℝ) =
      if x = 0 then 4 / 14 else if x = 1 then 2 / 14 else if x = 2 then 1 / 14 else 0 := by
  change rawWeight 0 (histRight x) = _
  simp only [rawWeight, rawWeightNonneg, show (0 : ℤ) ≤ 0 by omega,
    show ¬((0 : ℤ) < 0) by omega, ↓reduceIte, histRight_apply_last, weightRightZero]

theorem stationaryHistoryWeight_histLeft_zero (x : ℤ) :
    (stationaryHistoryWeight 0 (histLeft x) : ℝ) =
      if x = -1 then 4 / 14 else if x = 0 then 2 / 14 else if x = 1 then 1 / 14 else 0 := by
  change rawWeight 0 (histLeft x) = _
  simp only [rawWeight, rawWeightNonneg, show (0 : ℤ) ≤ 0 by omega,
    show ¬((0 : ℤ) < 0) by omega, ↓reduceIte, histLeft_apply_last,
    eq_false (histRight_ne_histLeft x x).symm, weightLeftZero]

theorem stationaryHistoryWeight_neg_sub_one {d : ℤ} (hd : d < 0) (h : History 1) :
    stationaryHistoryWeight (-d - 1) (negHistory h) = stationaryHistoryWeight d h := by
  ext
  change rawWeight (-d - 1) (negHistory h) = rawWeight d h
  have hnn : 0 ≤ -d - 1 := by omega
  have hnotnn : ¬ (0 ≤ d) := not_le.mpr hd
  simp only [rawWeight, hnn, hnotnn, ↓reduceIte]

theorem stationaryHistoryMeasure_map_negHistory_of_pos {d : ℤ} (hd : 0 ≤ d) :
    (stationaryHistoryMeasure d).map negHistory = stationaryHistoryMeasure (-d - 1) := by
  ext s _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hmeas : ∀ (μ : Measure (History 1)) (t : Set (History 1)),
      μ t = ∑' h : History 1, μ {h} * Measure.dirac h t := by
    intro μ t
    conv_lhs => rw [← Measure.sum_smul_dirac μ]
    exact Measure.sum_apply _ MeasurableSet.of_discrete
  rw [hmeas (stationaryHistoryMeasure d) (negHistory ⁻¹' s),
    hmeas (stationaryHistoryMeasure (-d - 1)) s]
  rw [← (negHistoryEquiv 1).tsum_eq]
  refine tsum_congr fun h => ?_
  simp only [negHistoryEquiv_apply]
  have hdneg : -d - 1 < 0 := by omega
  have hrel : -(-d - 1) - 1 = d := by ring
  rw [stationaryHistoryMeasure_apply_singleton, stationaryHistoryMeasure_apply_singleton,
    ← stationaryHistoryWeight_neg_sub_one hdneg h, hrel]
  congr 1
  rw [Measure.dirac_apply, Measure.dirac_apply]
  by_cases hh : h ∈ s <;> simp [Set.indicator, hh]

private def tau1Support (d : ℤ) : Finset (History 1) := by
  classical
  exact (Finset.Icc (-(d + 1)) (d + 2)).image histRight ∪
    (Finset.Icc (-(d + 1)) (d + 2)).image histLeft

private theorem histRight_mem_tau1Support {d x : ℤ} (hlo : -(d + 1) ≤ x) (hhi : x ≤ d + 2) :
    histRight x ∈ tau1Support d := by
  classical
  unfold tau1Support
  exact Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))

private theorem histLeft_mem_tau1Support {d x : ℤ} (hlo : -(d + 1) ≤ x) (hhi : x ≤ d + 2) :
    histLeft x ∈ tau1Support d := by
  classical
  unfold tau1Support
  exact Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))

private theorem stationaryHistoryWeight_eq_zero_of_notMem_tau1Support {d : ℤ} (hd : 0 ≤ d)
    {h : History 1} (hmem : h ∉ tau1Support d) :
    (stationaryHistoryWeight d h : ℝ) = 0 := by
  rcases history_tau1_cases h with hR | hL | hS
  · rw [hR] at hmem ⊢
    set x := h.1 (Fin.last 1)
    by_cases hd0 : d = 0
    · subst hd0
      rw [stationaryHistoryWeight_histRight_zero]
      split_ifs with h0 h1 h2
      · exact absurd (histRight_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histRight_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histRight_mem_tau1Support (by omega) (by omega)) hmem
      · rfl
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      rw [stationaryHistoryWeight_histRight_of_pos hdpos]
      split_ifs with h1 h2 h3
      · exact absurd (histRight_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histRight_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histRight_mem_tau1Support (by omega) (by omega)) hmem
      · rfl
  · rw [hL] at hmem ⊢
    set x := h.1 (Fin.last 1)
    by_cases hd0 : d = 0
    · subst hd0
      rw [stationaryHistoryWeight_histLeft_zero]
      split_ifs with h0 h1 h2
      · exact absurd (histLeft_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histLeft_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histLeft_mem_tau1Support (by omega) (by omega)) hmem
      · rfl
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      rw [stationaryHistoryWeight_histLeft_of_pos hdpos]
      split_ifs with h1 h2 h3
      · exact absurd (histLeft_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histLeft_mem_tau1Support (by omega) (by omega)) hmem
      · exact absurd (histLeft_mem_tau1Support (by omega) (by omega)) hmem
      · rfl
  · rw [hS, stationaryHistoryWeight_histSame]

private theorem stationaryHistoryMeasure_tsum_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    (∑' h : History 1, (stationaryHistoryWeight d h : ℝ)) = 1 := by
  classical
  rw [tsum_eq_sum (s := tau1Support d) (fun h hmem =>
    stationaryHistoryWeight_eq_zero_of_notMem_tau1Support hd hmem)]
  unfold tau1Support
  have hdisj : Disjoint ((Finset.Icc (-(d + 1)) (d + 2)).image histRight)
      ((Finset.Icc (-(d + 1)) (d + 2)).image histLeft) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, heq⟩
    exact histRight_ne_histLeft x y heq.symm
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => histRight_injective h),
    Finset.sum_image (fun _ _ _ _ h => histLeft_injective h)]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [stationaryHistoryWeight_histRight_zero, stationaryHistoryWeight_histLeft_zero]
    have hIcc : Finset.Icc (-(0 + 1 : ℤ)) (0 + 2) = {-1, 0, 1, 2} := by decide
    rw [hIcc]
    norm_num
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hdR : (16 * (d : ℝ) + 14) ≠ 0 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      linarith
    have hsumR : ∑ x ∈ Finset.Icc (-(d + 1)) (d + 2),
        (stationaryHistoryWeight d (histRight x) : ℝ) =
        (4 * (2 * (d : ℝ) + 1) + 3) / (16 * (d : ℝ) + 14) := by
      have hsplit1 : Finset.Icc (-(d + 1)) (d + 2) =
          insert (-(d + 1)) (Finset.Icc (-d) (d + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc (-d) (d + 2) =
          insert (d + 2) (insert (d + 1) (Finset.Icc (-d) d)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp),
        hsplit2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : (stationaryHistoryWeight d (histRight (-(d + 1))) : ℝ) = 0 := by
        rw [stationaryHistoryWeight_histRight_of_pos hdpos]; split_ifs <;> first | omega | rfl
      have hp2 : (stationaryHistoryWeight d (histRight (d + 2)) : ℝ) =
          1 / (16 * (d : ℝ) + 14) := by
        rw [stationaryHistoryWeight_histRight_of_pos hdpos]; split_ifs <;> first | omega | rfl
      have hp1 : (stationaryHistoryWeight d (histRight (d + 1)) : ℝ) =
          2 / (16 * (d : ℝ) + 14) := by
        rw [stationaryHistoryWeight_histRight_of_pos hdpos]; split_ifs <;> first | omega | rfl
      have hmid : ∑ x ∈ Finset.Icc (-d) d, (stationaryHistoryWeight d (histRight x) : ℝ) =
          (2 * (d : ℝ) + 1) * (4 / (16 * (d : ℝ) + 14)) := by
        have hconst : ∀ x ∈ Finset.Icc (-d) d,
            (stationaryHistoryWeight d (histRight x) : ℝ) = 4 / (16 * (d : ℝ) + 14) := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          simp [stationaryHistoryWeight_histRight_of_pos hdpos, hx.1, hx.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Icc]
        have hcard : ((d + 1 - -d).toNat : ℝ) = 2 * (d : ℝ) + 1 := by
          exact_mod_cast (by omega : ((d + 1 - -d).toNat : ℤ) = 2 * d + 1)
        rw [nsmul_eq_mul, hcard]
      rw [h0, hp2, hp1, hmid]
      ring
    have hsumL : ∑ x ∈ Finset.Icc (-(d + 1)) (d + 2),
        (stationaryHistoryWeight d (histLeft x) : ℝ) =
        (4 * (2 * (d : ℝ) + 1) + 3) / (16 * (d : ℝ) + 14) := by
      have hsplit : Finset.Icc (-(d + 1)) (d + 2) =
          insert (d + 2) (insert (d + 1) (insert d (Finset.Icc (-(d + 1)) (d - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      have hp2 : (stationaryHistoryWeight d (histLeft (d + 2)) : ℝ) = 0 := by
        rw [stationaryHistoryWeight_histLeft_of_pos hdpos]; split_ifs <;> first | omega | rfl
      have hp1 : (stationaryHistoryWeight d (histLeft (d + 1)) : ℝ) =
          1 / (16 * (d : ℝ) + 14) := by
        rw [stationaryHistoryWeight_histLeft_of_pos hdpos]; split_ifs <;> first | omega | rfl
      have hp0 : (stationaryHistoryWeight d (histLeft d) : ℝ) =
          2 / (16 * (d : ℝ) + 14) := by
        rw [stationaryHistoryWeight_histLeft_of_pos hdpos]; split_ifs <;> first | omega | rfl
      have hmid : ∑ x ∈ Finset.Icc (-(d + 1)) (d - 1),
          (stationaryHistoryWeight d (histLeft x) : ℝ) =
          (2 * (d : ℝ) + 1) * (4 / (16 * (d : ℝ) + 14)) := by
        have hconst : ∀ x ∈ Finset.Icc (-(d + 1)) (d - 1),
            (stationaryHistoryWeight d (histLeft x) : ℝ) = 4 / (16 * (d : ℝ) + 14) := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          simp only [stationaryHistoryWeight_histLeft_of_pos hdpos, hx, and_self, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Icc]
        have hcard : ((d - 1 + 1 - -(d + 1)).toNat : ℝ) = 2 * (d : ℝ) + 1 := by
          exact_mod_cast (by omega : ((d - 1 + 1 - -(d + 1)).toNat : ℤ) = 2 * d + 1)
        rw [nsmul_eq_mul, hcard]
      rw [hp2, hp1, hp0, hmid]
      ring
    rw [hsumR, hsumL]
    field_simp [hdR]
    ring

private theorem stationaryHistoryMeasure_univ_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    stationaryHistoryMeasure d Set.univ = 1 := by
  unfold stationaryHistoryMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  have hreal := stationaryHistoryMeasure_tsum_of_nonneg hd
  have hsumm : Summable fun h : History 1 => stationaryHistoryWeight d h :=
    summable_of_ne_finset_zero (s := tau1Support d) fun h hmem =>
      NNReal.coe_eq_zero.mp (stationaryHistoryWeight_eq_zero_of_notMem_tau1Support hd hmem)
  rw [← ENNReal.coe_tsum hsumm, ← ENNReal.coe_one, ENNReal.coe_inj]
  ext
  rw [NNReal.coe_tsum]
  exact hreal

/-- For every `d : ℤ`, `stationaryHistoryMeasure d` is a probability measure on `History 1`. -/
instance stationaryHistoryMeasure_isProbability (d : ℤ) :
    IsProbabilityMeasure (stationaryHistoryMeasure d) := by
  refine ⟨?_⟩
  by_cases hd : 0 ≤ d
  · exact stationaryHistoryMeasure_univ_of_nonneg hd
  · have hdpos : 0 ≤ -d - 1 := by omega
    have hmap := stationaryHistoryMeasure_map_negHistory_of_pos hdpos
    have hrel : -(-d - 1) - 1 = d := by ring
    rw [hrel] at hmap
    rw [← hmap, Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ]
    exact stationaryHistoryMeasure_univ_of_nonneg hdpos

private theorem stationaryHistoryMeasure_invariant_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    (stepHistoryKernel d 1).Invariant (stationaryHistoryMeasure d) := by
  classical
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton]
  intro y
  rcases history_tau1_cases y with hR | hL | hS
  · rw [hR]
    set x := y.1 (Fin.last 1)
    have hsupport :
        ∀ h : History 1,
          h ∉ ({histRight (x - 1), histLeft (x - 1)} : Finset (History 1)) →
          stationaryHistoryMeasure d {h} * stepHistoryKernel d 1 h {histRight x} = 0 := by
      intro h hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rcases history_tau1_cases h with h1 | h2 | h3
      · have hneR : histRight x ≠ stepRight h := by
          rw [stepRight_tau1_eq_histRight]
          intro heq
          have hlast : h.1 (Fin.last 1) = x - 1 := by
            have := histRight_injective heq
            omega
          rw [hlast] at h1
          exact hmem.1 h1
        have hneL : histRight x ≠ stepLeft h := by
          rw [stepLeft_tau1_eq_histLeft]
          exact histRight_ne_histLeft _ _
        rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]
      · have hneR : histRight x ≠ stepRight h := by
          rw [stepRight_tau1_eq_histRight]
          intro heq
          have hlast : h.1 (Fin.last 1) = x - 1 := by
            have := histRight_injective heq
            omega
          rw [hlast] at h2
          exact hmem.2 h2
        have hneL : histRight x ≠ stepLeft h := by
          rw [stepLeft_tau1_eq_histLeft]
          exact histRight_ne_histLeft _ _
        rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]
      · rw [h3, stationaryHistoryMeasure_apply_singleton,
          ENNReal.coe_eq_zero.mpr (NNReal.coe_eq_zero.mp (stationaryHistoryWeight_histSame d _)),
          zero_mul]
    rw [tsum_eq_sum hsupport, Finset.sum_pair (histRight_ne_histLeft _ _)]
    have hR1 : histRight x = stepRight (histRight (x - 1)) := by simp
    have hR2 : histRight x = stepRight (histLeft (x - 1)) := by simp
    conv_lhs => arg 1; arg 2; rw [hR1, stepHistoryKernel_apply_stepRight]
    conv_lhs => arg 2; arg 2; rw [hR2, stepHistoryKernel_apply_stepRight]
    simp only [stationaryHistoryMeasure_apply_singleton]
    have hnonneg1 : 0 ≤ stepRightProb d (histRight (x - 1)) := by
      have h := rightProb_nonneg (stepFitnessA_nonneg_le_one d) (stepFitnessB_nonneg_le_one d)
        ⟨zero_le_one, le_refl 1⟩ (histRight (x - 1))
      rw [rightProb_def] at h
      rw [stepRightProb_def]
      linarith
    have hnonneg2 : 0 ≤ stepRightProb d (histLeft (x - 1)) := by
      have h := rightProb_nonneg (stepFitnessA_nonneg_le_one d) (stepFitnessB_nonneg_le_one d)
        ⟨zero_le_one, le_refl 1⟩ (histLeft (x - 1))
      rw [rightProb_def] at h
      rw [stepRightProb_def]
      linarith
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) hnonneg1)
        (mul_nonneg (NNReal.coe_nonneg _) hnonneg2),
      ENNReal.ofReal_eq_ofReal_iff
        (add_nonneg (mul_nonneg (NNReal.coe_nonneg _) hnonneg1)
          (mul_nonneg (NNReal.coe_nonneg _) hnonneg2))
        (NNReal.coe_nonneg _)]
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hx0 : x = 0
      · have hp1 : stepRightProb 0 (histRight (-1)) = 1 := by apply stepRightProb_eq_one <;> simp
        have hp2 : stepRightProb 0 (histLeft (-1)) = 1 := by apply stepRightProb_eq_one <;> simp
        rw [hx0, show (0 : ℤ) - 1 = -1 from rfl, hp1, hp2]
        simp only [stationaryHistoryWeight_histRight_zero, stationaryHistoryWeight_histLeft_zero]
        norm_num
      · by_cases hx1 : x = 1
        · have hp1 : stepRightProb 0 (histRight 0) = 1 / 2 := by
            apply stepRightProb_eq_half_of_le_ge <;> simp
          have hp2 : stepRightProb 0 (histLeft 0) = 0 := by
            apply stepRightProb_eq_zero <;> simp
          rw [hx1, show (1 : ℤ) - 1 = 0 from rfl, hp1, hp2]
          simp only [stationaryHistoryWeight_histRight_zero, stationaryHistoryWeight_histLeft_zero]
          norm_num
        · by_cases hx2 : x = 2
          · have hp1 : stepRightProb 0 (histRight 1) = 1 / 2 := by
              apply stepRightProb_eq_half_of_le_ge <;> simp
            have hp2 : stepRightProb 0 (histLeft 1) = 0 := by
              apply stepRightProb_eq_zero <;> simp
            rw [hx2, show (2 : ℤ) - 1 = 1 from rfl, hp1, hp2]
            simp only [stationaryHistoryWeight_histRight_zero,
              stationaryHistoryWeight_histLeft_zero]
            norm_num
          · by_cases hlo : x ≤ -1
            · have hp1 : stepRightProb 0 (histRight (x - 1)) = 1 := by
                apply stepRightProb_eq_one <;> simp <;> omega
              have hp2 : stepRightProb 0 (histLeft (x - 1)) = 1 := by
                apply stepRightProb_eq_one <;> simp <;> omega
              simp only [hp1, hp2, mul_one, stationaryHistoryWeight_histRight_zero,
                stationaryHistoryWeight_histLeft_zero]
              split_ifs <;> first | omega | norm_num
            · have hp1 : stepRightProb 0 (histRight (x - 1)) = 0 := by
                apply stepRightProb_eq_zero <;> simp <;> omega
              have hp2 : stepRightProb 0 (histLeft (x - 1)) = 0 := by
                apply stepRightProb_eq_zero <;> simp <;> omega
              simp only [hp1, hp2, mul_zero, add_zero, stationaryHistoryWeight_histRight_zero]
              split_ifs; first | omega | norm_num
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      by_cases hlo : x ≤ -d
      · have hp1 : stepRightProb d (histRight (x - 1)) = 1 := by
          apply stepRightProb_eq_one <;> simp <;> omega
        have hp2 : stepRightProb d (histLeft (x - 1)) = 1 := by
          apply stepRightProb_eq_one <;> simp <;> omega
        simp only [hp1, hp2, mul_one, stationaryHistoryWeight_histRight_of_pos hdpos,
          stationaryHistoryWeight_histLeft_of_pos hdpos]
        split_ifs <;> first | omega | ring
      · by_cases hmid : x ≤ d
        · have hp1 : stepRightProb d (histRight (x - 1)) = 1 / 2 := by
            apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
          have hp2 : stepRightProb d (histLeft (x - 1)) = 1 / 2 := by
            apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
          simp only [hp1, hp2, stationaryHistoryWeight_histRight_of_pos hdpos,
            stationaryHistoryWeight_histLeft_of_pos hdpos]
          split_ifs <;> first | omega | ring
        · by_cases hxd1 : x = d + 1
          · have hp1 : stepRightProb d (histRight (d + 1 - 1)) = 1 / 2 := by
              apply stepRightProb_eq_half_of_le_ge <;> simp; omega
            have hp2 : stepRightProb d (histLeft (d + 1 - 1)) = 0 := by
              apply stepRightProb_eq_zero <;> simp; omega
            rw [hxd1, hp1, hp2]
            simp only [mul_zero, add_zero, stationaryHistoryWeight_histRight_of_pos hdpos]
            split_ifs <;> first | omega | ring
          · by_cases hxd2 : x = d + 2
            · have hp1 : stepRightProb d (histRight (d + 2 - 1)) = 1 / 2 := by
                apply stepRightProb_eq_half_of_le_ge <;> simp <;> omega
              have hp2 : stepRightProb d (histLeft (d + 2 - 1)) = 0 := by
                apply stepRightProb_eq_zero <;> simp; omega
              rw [hxd2, hp1, hp2]
              simp only [mul_zero, add_zero, stationaryHistoryWeight_histRight_of_pos hdpos]
              split_ifs <;> first | omega | ring
            · have hp1 : stepRightProb d (histRight (x - 1)) = 0 := by
                apply stepRightProb_eq_zero <;> simp <;> omega
              have hp2 : stepRightProb d (histLeft (x - 1)) = 0 := by
                apply stepRightProb_eq_zero <;> simp <;> omega
              simp only [hp1, hp2, mul_zero, add_zero,
                stationaryHistoryWeight_histRight_of_pos hdpos]
              split_ifs <;> first | omega | ring
  · rw [hL]
    set x := y.1 (Fin.last 1)
    have hsupport :
        ∀ h : History 1,
          h ∉ ({histRight (x + 1), histLeft (x + 1)} : Finset (History 1)) →
          stationaryHistoryMeasure d {h} * stepHistoryKernel d 1 h {histLeft x} = 0 := by
      intro h hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rcases history_tau1_cases h with h1 | h2 | h3
      · have hneR : histLeft x ≠ stepRight h := by
          rw [stepRight_tau1_eq_histRight]
          exact (histRight_ne_histLeft _ _).symm
        have hneL : histLeft x ≠ stepLeft h := by
          rw [stepLeft_tau1_eq_histLeft]
          intro heq
          have hlast : h.1 (Fin.last 1) = x + 1 := by
            have := histLeft_injective heq
            omega
          rw [hlast] at h1
          exact hmem.1 h1
        rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]
      · have hneR : histLeft x ≠ stepRight h := by
          rw [stepRight_tau1_eq_histRight]
          exact (histRight_ne_histLeft _ _).symm
        have hneL : histLeft x ≠ stepLeft h := by
          rw [stepLeft_tau1_eq_histLeft]
          intro heq
          have hlast : h.1 (Fin.last 1) = x + 1 := by
            have := histLeft_injective heq
            omega
          rw [hlast] at h2
          exact hmem.2 h2
        rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]
      · rw [h3, stationaryHistoryMeasure_apply_singleton,
          ENNReal.coe_eq_zero.mpr (NNReal.coe_eq_zero.mp (stationaryHistoryWeight_histSame d _)),
          zero_mul]
    rw [tsum_eq_sum hsupport, Finset.sum_pair (histRight_ne_histLeft _ _)]
    have hL1 : histLeft x = stepLeft (histRight (x + 1)) := by simp
    have hL2 : histLeft x = stepLeft (histLeft (x + 1)) := by simp
    conv_lhs => arg 1; arg 2; rw [hL1, stepHistoryKernel_apply_stepLeft]
    conv_lhs => arg 2; arg 2; rw [hL2, stepHistoryKernel_apply_stepLeft]
    simp only [stationaryHistoryMeasure_apply_singleton]
    have hnonneg1 : 0 ≤ stepLeftProb d (histRight (x + 1)) := by
      have h := leftProb_nonneg (stepFitnessA_nonneg_le_one d) (stepFitnessB_nonneg_le_one d)
        ⟨zero_le_one, le_refl 1⟩ (histRight (x + 1))
      rw [leftProb_def, rightProb_def] at h
      rw [stepLeftProb_def, stepRightProb_def]
      linarith
    have hnonneg2 : 0 ≤ stepLeftProb d (histLeft (x + 1)) := by
      have h := leftProb_nonneg (stepFitnessA_nonneg_le_one d) (stepFitnessB_nonneg_le_one d)
        ⟨zero_le_one, le_refl 1⟩ (histLeft (x + 1))
      rw [leftProb_def, rightProb_def] at h
      rw [stepLeftProb_def, stepRightProb_def]
      linarith
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) hnonneg1)
        (mul_nonneg (NNReal.coe_nonneg _) hnonneg2),
      ENNReal.ofReal_eq_ofReal_iff
        (add_nonneg (mul_nonneg (NNReal.coe_nonneg _) hnonneg1)
          (mul_nonneg (NNReal.coe_nonneg _) hnonneg2))
        (NNReal.coe_nonneg _)]
    have hhalf : ∀ (d' : ℤ) (h : History 1), h.1 0 ≤ d' → -d' ≤ h.1 (Fin.last 1) →
        stepLeftProb d' h = 1 / 2 := by
      intro d' h h0 hlast
      rw [stepLeftProb_def, stepRightProb_eq_half_of_le_ge h0 hlast]
      norm_num
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hxm1 : x = -1
      · have hp1 : stepLeftProb 0 (histRight 0) = 1 / 2 := by
          apply hhalf <;> norm_num
        have hp2 : stepLeftProb 0 (histLeft 0) = 1 := by
          apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> norm_num
        rw [hxm1, show (-1 : ℤ) + 1 = 0 from rfl, hp1, hp2]
        simp only [stationaryHistoryWeight_histRight_zero, stationaryHistoryWeight_histLeft_zero]
        norm_num
      · by_cases hx0 : x = 0
        · have hp1 : stepLeftProb 0 (histRight 1) = 1 / 2 := by
            apply hhalf <;> norm_num
          have hp2 : stepLeftProb 0 (histLeft 1) = 1 := by
            apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> norm_num
          rw [hx0, show (0 : ℤ) + 1 = 1 from rfl, hp1, hp2]
          simp only [stationaryHistoryWeight_histRight_zero, stationaryHistoryWeight_histLeft_zero]
          norm_num
        · by_cases hx1 : x = 1
          · have hp1 : stepLeftProb 0 (histRight 2) = 1 := by
              apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> norm_num
            have hp2 : stepLeftProb 0 (histLeft 2) = 1 := by
              apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;> norm_num
            rw [hx1, show (1 : ℤ) + 1 = 2 from rfl, hp1, hp2]
            simp only [stationaryHistoryWeight_histRight_zero,
              stationaryHistoryWeight_histLeft_zero]
            norm_num
          · by_cases hlo : x < -1
            · have hp1 : stepLeftProb 0 (histRight (x + 1)) = 0 := by
                apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;>
                  simp only [histRight_apply_zero, histRight_apply_last] <;> omega
              have hp2 : stepLeftProb 0 (histLeft (x + 1)) = 0 := by
                apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;>
                  simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
              simp only [hp1, hp2, mul_zero, add_zero, stationaryHistoryWeight_histLeft_zero]
              split_ifs; first | omega | norm_num
            · have hp1 : stepLeftProb 0 (histRight (x + 1)) = 1 := by
                apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                  simp only [histRight_apply_zero, histRight_apply_last] <;> omega
              have hp2 : stepLeftProb 0 (histLeft (x + 1)) = 1 := by
                apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                  simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
              simp only [hp1, hp2, mul_one, stationaryHistoryWeight_histRight_zero,
                stationaryHistoryWeight_histLeft_zero]
              split_ifs <;> first | omega | norm_num
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      by_cases hlo : x < -(d + 1)
      · have hp1 : stepLeftProb d (histRight (x + 1)) = 0 := by
          apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;>
            simp only [histRight_apply_zero, histRight_apply_last] <;> omega
        have hp2 : stepLeftProb d (histLeft (x + 1)) = 0 := by
          apply stepLeftProb_eq_zero_of_stepRightProb_eq_one <;>
            simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
        simp only [hp1, hp2, mul_zero, add_zero, stationaryHistoryWeight_histLeft_of_pos hdpos]
        split_ifs <;> first | omega | ring
      · by_cases hxm : x = -(d + 1)
        · have hp1 : stepLeftProb d (histRight (-(d + 1) + 1)) = 1 / 2 := by
            apply hhalf <;> simp only [histRight_apply_zero, histRight_apply_last] <;> omega
          have hp2 : stepLeftProb d (histLeft (-(d + 1) + 1)) = 1 / 2 := by
            apply hhalf <;> simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
          rw [hxm, hp1, hp2]
          simp only [stationaryHistoryWeight_histRight_of_pos hdpos,
            stationaryHistoryWeight_histLeft_of_pos hdpos]
          split_ifs <;> first | omega | ring
        · by_cases hmid : x ≤ d - 2
          · have hp1 : stepLeftProb d (histRight (x + 1)) = 1 / 2 := by
              apply hhalf <;> simp only [histRight_apply_zero, histRight_apply_last] <;> omega
            have hp2 : stepLeftProb d (histLeft (x + 1)) = 1 / 2 := by
              apply hhalf <;> simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
            simp only [hp1, hp2, stationaryHistoryWeight_histRight_of_pos hdpos,
              stationaryHistoryWeight_histLeft_of_pos hdpos]
            split_ifs <;> first | omega | ring
          · by_cases hxdm1 : x = d - 1
            · have hp1 : stepLeftProb d (histRight (d - 1 + 1)) = 1 / 2 := by
                apply hhalf <;> simp only [histRight_apply_zero, histRight_apply_last] <;> omega
              have hp2 : stepLeftProb d (histLeft (d - 1 + 1)) = 1 := by
                apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                  simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
              rw [hxdm1, hp1, hp2]
              simp only [mul_one, stationaryHistoryWeight_histRight_of_pos hdpos,
                stationaryHistoryWeight_histLeft_of_pos hdpos]
              split_ifs <;> first | omega | ring
            · by_cases hxd : x = d
              · have hp1 : stepLeftProb d (histRight (d + 1)) = 1 / 2 := by
                  apply hhalf <;> simp only [histRight_apply_zero, histRight_apply_last] <;> omega
                have hp2 : stepLeftProb d (histLeft (d + 1)) = 1 := by
                  apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                    simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
                rw [hxd, hp1, hp2]
                simp only [mul_one, stationaryHistoryWeight_histRight_of_pos hdpos,
                  stationaryHistoryWeight_histLeft_of_pos hdpos]
                split_ifs <;> first | omega | ring
              · by_cases hxd1 : x = d + 1
                · have hp1 : stepLeftProb d (histRight (d + 1 + 1)) = 1 := by
                    apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                      simp only [histRight_apply_zero, histRight_apply_last] <;> omega
                  have hp2 : stepLeftProb d (histLeft (d + 1 + 1)) = 1 := by
                    apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                      simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
                  rw [hxd1, hp1, hp2]
                  simp only [mul_one, stationaryHistoryWeight_histRight_of_pos hdpos,
                    stationaryHistoryWeight_histLeft_of_pos hdpos]
                  split_ifs <;> first | omega | ring
                · have hp1 : stepLeftProb d (histRight (x + 1)) = 1 := by
                    apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                      simp only [histRight_apply_zero, histRight_apply_last] <;> omega
                  have hp2 : stepLeftProb d (histLeft (x + 1)) = 1 := by
                    apply stepLeftProb_eq_one_of_stepRightProb_eq_zero <;>
                      simp only [histLeft_apply_zero, histLeft_apply_last] <;> omega
                  simp only [hp1, hp2, mul_one, stationaryHistoryWeight_histRight_of_pos hdpos,
                    stationaryHistoryWeight_histLeft_of_pos hdpos]
                  split_ifs <;> first | omega | ring
  · rw [hS, stationaryHistoryMeasure_apply_singleton,
      ENNReal.coe_eq_zero.mpr (NNReal.coe_eq_zero.mp
        (stationaryHistoryWeight_histSame d (y.1 (Fin.last 1))))]
    have hzero :
        (fun h : History 1 =>
          stationaryHistoryMeasure d {h} *
            stepHistoryKernel d 1 h {histSame (y.1 (Fin.last 1))}) = 0 := by
      funext h
      have hneR : histSame (y.1 (Fin.last 1)) ≠ stepRight h := by
        rw [stepRight_tau1_eq_histRight]
        exact (histRight_ne_histSame _ _).symm
      have hneL : histSame (y.1 (Fin.last 1)) ≠ stepLeft h := by
        rw [stepLeft_tau1_eq_histLeft]
        exact (histLeft_ne_histSame _ _).symm
      rw [stepHistoryKernel_apply_eq_zero_of_ne d 1 hneR hneL, mul_zero]; rfl
    rw [hzero]
    simp

/-- For every `d : ℤ`, `stationaryHistoryMeasure d` is invariant under `stepHistoryKernel d 1`. -/
theorem stationaryHistoryMeasure_invariant (d : ℤ) :
    (stepHistoryKernel d 1).Invariant (stationaryHistoryMeasure d) := by
  by_cases hd : 0 ≤ d
  · exact stationaryHistoryMeasure_invariant_of_nonneg hd
  · have hdpos : 0 ≤ -d - 1 := by omega
    have hmap := stationaryHistoryMeasure_map_negHistory_of_pos hdpos
    have hrel : -(-d - 1) - 1 = d := by ring
    rw [hrel] at hmap
    rw [← hmap]
    have hinv := stepHistoryKernel_invariant_map_negHistory
      (stationaryHistoryMeasure_invariant_of_nonneg hdpos)
    rwa [hrel] at hinv

end Papers.arxiv_2104_05342
