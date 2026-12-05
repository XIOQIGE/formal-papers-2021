module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.FunctionSpaces

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Roots, Frequency Thresholds `δ` and `η`, and Lemma 4.1

Characteristic discriminant $D(\xi) = 1 - 4\log(1+|\xi|^2)(1+\log(1+|\xi|^2))^2$, frequency
cutoffs `freqDelta` ($\delta \in (0, 1)$) and `freqEta` ($\eta \in (0, \delta)$), characteristic
roots $\lambda_\pm(\xi)$, frequency coefficients $a(\xi)$, $b(\xi)$, $c(\xi)$, and Lemma 4.1
(``) for the dissipative logarithmic-Laplacian plate equation
(`arXiv:2104.08468`).

## Main declarations

- **Discriminant & frequency thresholds**: `charDiscReal`, `charDisc`, `freqDelta`, `freqEta`,
  `kDelta`, `kEta`, `charDisc_nonneg_iff`, `charDisc_pos_iff`, `charDisc_neg_iff`,
  `half_le_sqrt_charDisc_of_le_freqEta`, `sqrt_charDisc_le_half_of_freqEta_le`.
- **Characteristic roots & coefficients**: `charA`, `charB`, `charC`, `charLambdaPlus`,
  `charLambdaMinus`, `charA_sq_sub_charC_sq`, `charA_sq_add_charB_sq`,
  `charLambdaPlus_eq_charPoly`, `charLambdaMinus_eq_charPoly`.
- **Lemma 4.1 & remainder estimate**: `lemma_charRoot_equivalences`,
  `one_sub_charLambdaPlus_sub_minus_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Characteristic roots $\lambda_\pm$, thresholds $\delta, \eta$ (`\eqref{condicao}`,
    `\eqref{def-eta}`), and Lemma 4.1 (``, Section 4, lines 858–937):
    `freqDelta`, `freqEta`, `charLambdaPlus`, `charLambdaMinus`, `lemma_charRoot_equivalences`.
  - Estimate on $1 - (\lambda_+ - \lambda_-)$ (Section 4.1, lines 1049–1055):
    `one_sub_charLambdaPlus_sub_minus_bounds`.
  - Middle- and high-frequency coefficients $c(\xi)$, $a(\xi)$, $b(\xi)$ (Section 4.1–4.2,
    lines 1121, 1126, 1173, 1183, 1206): `charC`, `charC_le_quarter_div_of_freqEta_le`, `charA`,
    `quarter_le_charA_of_le_sqrt_exp_sub_one`, `charB`, `charB_le_sqrt_logWeight`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2104_08468

/-! ### Characteristic discriminant and frequency thresholds `δ`, `η` -/

/-- Radial discriminant $f(r) = 1 - 4\log(1+r^2)(1+\log(1+r^2))^2$ (`main.tex:868`). -/
def charDiscReal (r : ℝ) : ℝ :=
  1 - 4 * Real.log (1 + r ^ 2) * (1 + Real.log (1 + r ^ 2)) ^ 2

/-- Frequency-space discriminant $D(\xi) = 1 - 4\log(1+|\xi|^2)(1+\log(1+|\xi|^2))^2$
(`main.tex:863, 1049`). -/
def charDisc {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - 4 * logWeight ξ * shiftedLogWeight ξ ^ 2

/-- `charDisc ξ` equals `charDiscReal ‖ξ‖`. -/
theorem charDisc_eq_charDiscReal {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charDisc ξ = charDiscReal ‖ξ‖ := by
  simp [charDisc, charDiscReal, logWeight_def, shiftedLogWeight_def]

/-- Continuity of `charDiscReal`. -/
theorem continuous_charDiscReal : Continuous charDiscReal := by
  unfold charDiscReal
  have hlog : Continuous fun r : ℝ ↦ Real.log (1 + r ^ 2) :=
    Continuous.log (by fun_prop) fun r ↦ by positivity
  fun_prop

/-- Continuity of `charDisc`. -/
theorem continuous_charDisc (n : ℕ) : Continuous (charDisc (n := n)) := by
  unfold charDisc
  have h1 := continuous_logWeight n
  have h2 := continuous_shiftedLogWeight n
  fun_prop

/-- `charDiscReal 0 = 1`. -/
@[simp, grind =]
theorem charDiscReal_zero : charDiscReal 0 = 1 := by
  simp [charDiscReal]

/-- `charDiscReal 1 < 0` (`main.tex:869`). -/
theorem charDiscReal_one_lt_zero : charDiscReal 1 < 0 := by
  unfold charDiscReal
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1 : (1 : ℝ) + (1 : ℝ) ^ 2 = 2 := by norm_num
  rw [h1]
  nlinarith

/-- `charDiscReal` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_charDiscReal : StrictAntiOn charDiscReal (Ici 0) := by
  intro r hr s hs hrs
  have hr0 : 0 ≤ r := hr
  have hs0 : 0 ≤ s := hs
  unfold charDiscReal
  have hsq : r ^ 2 < s ^ 2 := by nlinarith
  have hlog : Real.log (1 + r ^ 2) < Real.log (1 + s ^ 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hr_nn : 0 ≤ Real.log (1 + r ^ 2) := Real.log_nonneg (by nlinarith)
  have hs_pos : 0 < Real.log (1 + s ^ 2) := lt_of_le_of_lt hr_nn hlog
  have hsq_lt : (1 + Real.log (1 + r ^ 2)) ^ 2 < (1 + Real.log (1 + s ^ 2)) ^ 2 := by nlinarith
  have hmul : Real.log (1 + r ^ 2) * (1 + Real.log (1 + r ^ 2)) ^ 2 <
      Real.log (1 + s ^ 2) * (1 + Real.log (1 + s ^ 2)) ^ 2 := by nlinarith
  linarith

/-- `charDiscReal r ≤ 1` for all `r : ℝ`. -/
theorem charDiscReal_le_one (r : ℝ) : charDiscReal r ≤ 1 := by
  unfold charDiscReal
  have hlog : 0 ≤ Real.log (1 + r ^ 2) := Real.log_nonneg (by nlinarith)
  nlinarith [sq_nonneg (1 + Real.log (1 + r ^ 2))]

/-- `charDisc ξ ≤ 1` for all `ξ`. -/
theorem charDisc_le_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : charDisc ξ ≤ 1 := by
  rw [charDisc_eq_charDiscReal]
  exact charDiscReal_le_one ‖ξ‖

/-- `√(charDisc ξ) ≤ 1` for all `ξ`. -/
theorem sqrt_charDisc_le_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (charDisc ξ) ≤ 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (charDisc_le_one ξ)

/-- Existence and uniqueness of the threshold $\delta \in (0, 1)$ where
`charDiscReal δ = 0` (`main.tex:861-870`). -/
theorem existsUnique_freqDelta : ∃! r : ℝ, 0 < r ∧ r < 1 ∧ charDiscReal r = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (charDiscReal 1) (charDiscReal 0) :=
    ⟨charDiscReal_one_lt_zero.le, by simp⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) continuous_charDiscReal.continuousOn h0_mem
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hpos
    · simp at hr_eq
    · exact hpos
  have hr_lt : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · linarith [charDiscReal_one_lt_zero]
    · exact hlt
  refine ⟨r, ⟨hr_pos, hr_lt, hr_eq⟩, fun s ⟨hs_pos, _, hs_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · linarith [strictAntiOn_charDiscReal hs_pos.le hr_pos.le hlt]
  · rfl
  · linarith [strictAntiOn_charDiscReal hr_pos.le hs_pos.le hgt]

/-- The unique real threshold $\delta \in (0, 1)$ separating overdamped (`|ξ| ≤ δ`) from
underdamped (`|ξ| > δ`) frequencies (`main.tex:861-870`). -/
def freqDelta : ℝ :=
  Classical.choose existsUnique_freqDelta

theorem freqDelta_spec : 0 < freqDelta ∧ freqDelta < 1 ∧ charDiscReal freqDelta = 0 :=
  (Classical.choose_spec existsUnique_freqDelta).1

theorem freqDelta_pos : 0 < freqDelta := freqDelta_spec.1
theorem freqDelta_lt_one : freqDelta < 1 := freqDelta_spec.2.1
theorem charDiscReal_freqDelta : charDiscReal freqDelta = 0 := freqDelta_spec.2.2

/-- `freqDelta < √(e - 1)`. -/
theorem freqDelta_lt_sqrt_exp_sub_one : freqDelta < Real.sqrt (Real.exp 1 - 1) := by
  have h1 : (1 : ℝ) < Real.sqrt (Real.exp 1 - 1) := by
    rw [Real.lt_sqrt zero_le_one]
    have hexp : (2 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    linarith
  exact lt_trans freqDelta_lt_one h1

/-- `charDisc ξ ≥ 0 ↔ ‖ξ‖ ≤ freqDelta` (`\eqref{condicao}`). -/
theorem charDisc_nonneg_iff {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ charDisc ξ ↔ ‖ξ‖ ≤ freqDelta := by
  rw [charDisc_eq_charDiscReal, ← charDiscReal_freqDelta]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    linarith [strictAntiOn_charDiscReal freqDelta_pos.le (norm_nonneg ξ) hlt]
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_charDiscReal (norm_nonneg ξ) freqDelta_pos.le hlt).le

/-- `charDisc ξ > 0 ↔ ‖ξ‖ < freqDelta`. -/
theorem charDisc_pos_iff {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    0 < charDisc ξ ↔ ‖ξ‖ < freqDelta := by
  rw [charDisc_eq_charDiscReal, ← charDiscReal_freqDelta]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at h; exact lt_irrefl _ h
    · linarith [strictAntiOn_charDiscReal freqDelta_pos.le (norm_nonneg ξ) hgt]
  · intro h
    exact strictAntiOn_charDiscReal (norm_nonneg ξ) freqDelta_pos.le h

/-- `charDisc ξ < 0 ↔ freqDelta < ‖ξ‖` (`\eqref{condicao}`). -/
theorem charDisc_neg_iff {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charDisc ξ < 0 ↔ freqDelta < ‖ξ‖ := by
  rw [← not_le, charDisc_nonneg_iff, not_le]

/-- `charDisc ξ = 0 ↔ ‖ξ‖ = freqDelta`. -/
theorem charDisc_eq_zero_iff {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charDisc ξ = 0 ↔ ‖ξ‖ = freqDelta := by
  constructor
  · intro h
    have hle : ‖ξ‖ ≤ freqDelta := (charDisc_nonneg_iff ξ).1 h.ge
    have hge : freqDelta ≤ ‖ξ‖ := by
      by_contra hlt
      push Not at hlt
      linarith [(charDisc_pos_iff ξ).2 hlt]
    exact le_antisymm hle hge
  · intro h
    rw [charDisc_eq_charDiscReal, h, charDiscReal_freqDelta]

/-- Existence and uniqueness of $\eta \in (0, \delta)$ satisfying `charDiscReal η = 1 / 4`,
so that $\sqrt{D(\xi)} \ge 1/2$ on $|\xi| \le \eta$ (`\eqref{def-eta}`, `main.tex:871-874`) and
$\sqrt{D(\xi)} \le 1/2$ on $\eta \le |\xi| \le \delta$ (`main.tex:1126`). -/
theorem existsUnique_freqEta : ∃! r : ℝ, 0 < r ∧ r < freqDelta ∧ charDiscReal r = 1 / 4 := by
  have hmem : (1 / 4 : ℝ) ∈ Icc (charDiscReal freqDelta) (charDiscReal 0) := by
    rw [charDiscReal_freqDelta, charDiscReal_zero]
    constructor <;> norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' freqDelta_pos.le continuous_charDiscReal.continuousOn hmem
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hpos
    · rw [charDiscReal_zero] at hr_eq; norm_num at hr_eq
    · exact hpos
  have hr_lt : r < freqDelta := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · rw [charDiscReal_freqDelta] at hr_eq; norm_num at hr_eq
    · exact hlt
  refine ⟨r, ⟨hr_pos, hr_lt, hr_eq⟩, fun s ⟨hs_pos, _, hs_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · linarith [strictAntiOn_charDiscReal hs_pos.le hr_pos.le hlt]
  · rfl
  · linarith [strictAntiOn_charDiscReal hr_pos.le hs_pos.le hgt]

/-- The unique low-frequency cutoff $\eta \in (0, \delta)$ with `charDiscReal η = 1 / 4`
(`\eqref{def-eta}`, `main.tex:870-874`). -/
def freqEta : ℝ :=
  Classical.choose existsUnique_freqEta

theorem freqEta_spec : 0 < freqEta ∧ freqEta < freqDelta ∧ charDiscReal freqEta = 1 / 4 :=
  (Classical.choose_spec existsUnique_freqEta).1

theorem freqEta_pos : 0 < freqEta := freqEta_spec.1
theorem freqEta_lt_freqDelta : freqEta < freqDelta := freqEta_spec.2.1
theorem freqEta_lt_one : freqEta < 1 := lt_trans freqEta_lt_freqDelta freqDelta_lt_one
theorem charDiscReal_freqEta : charDiscReal freqEta = 1 / 4 := freqEta_spec.2.2

/-- On `‖ξ‖ ≤ freqEta`, `1 / 4 ≤ charDisc ξ`. -/
theorem quarter_le_charDisc_of_le_freqEta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) : 1 / 4 ≤ charDisc ξ := by
  rw [charDisc_eq_charDiscReal, ← charDiscReal_freqEta]
  rcases eq_or_lt_of_le hξ with heq | hlt
  · rw [heq]
  · exact (strictAntiOn_charDiscReal (norm_nonneg ξ) freqEta_pos.le hlt).le

/-- On `‖ξ‖ ≤ freqEta`, `1 / 2 ≤ √(charDisc ξ)` (`\eqref{def-eta}`). -/
theorem half_le_sqrt_charDisc_of_le_freqEta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) : 1 / 2 ≤ Real.sqrt (charDisc ξ) := by
  have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [h14]
  exact Real.sqrt_le_sqrt (quarter_le_charDisc_of_le_freqEta hξ)

/-- On `freqEta ≤ ‖ξ‖`, `charDisc ξ ≤ 1 / 4`. -/
theorem charDisc_le_quarter_of_freqEta_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqEta ≤ ‖ξ‖) : charDisc ξ ≤ 1 / 4 := by
  rw [charDisc_eq_charDiscReal, ← charDiscReal_freqEta]
  rcases eq_or_lt_of_le hξ with heq | hlt
  · rw [← heq]
  · exact (strictAntiOn_charDiscReal freqEta_pos.le (norm_nonneg ξ) hlt).le

/-- On `freqEta ≤ ‖ξ‖`, `√(charDisc ξ) ≤ 1 / 2`. -/
theorem sqrt_charDisc_le_half_of_freqEta_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqEta ≤ ‖ξ‖) : Real.sqrt (charDisc ξ) ≤ 1 / 2 := by
  have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [h14]
  exact Real.sqrt_le_sqrt (charDisc_le_quarter_of_freqEta_le hξ)

/-- Constant $K_\delta = 1 + \log(1 + \delta^2)$ (`main.tex:913`). -/
def kDelta : ℝ := 1 + Real.log (1 + freqDelta ^ 2)

/-- Constant $k_\eta = 1 + \log(1 + \eta^2)$ (`main.tex:1006`). -/
def kEta : ℝ := 1 + Real.log (1 + freqEta ^ 2)

theorem one_le_kDelta : 1 ≤ kDelta := by
  unfold kDelta; linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 1 + freqDelta ^ 2)]

theorem kDelta_pos : 0 < kDelta := lt_of_lt_of_le zero_lt_one one_le_kDelta

theorem one_le_kEta : 1 ≤ kEta := by
  unfold kEta; linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 1 + freqEta ^ 2)]

theorem kEta_pos : 0 < kEta := lt_of_lt_of_le zero_lt_one one_le_kEta

theorem kEta_le_kDelta : kEta ≤ kDelta := by
  unfold kEta kDelta
  have hsq : freqEta ^ 2 ≤ freqDelta ^ 2 := by
    nlinarith [freqEta_pos, freqEta_lt_freqDelta]
  linarith [Real.log_le_log (by positivity) (by linarith : 1 + freqEta ^ 2 ≤ 1 + freqDelta ^ 2)]

theorem shiftedLogWeight_le_kDelta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) : shiftedLogWeight ξ ≤ kDelta := by
  rw [shiftedLogWeight_def, kDelta]
  have hsq : ‖ξ‖ ^ 2 ≤ freqDelta ^ 2 := by nlinarith [norm_nonneg ξ]
  linarith [Real.log_le_log (by positivity) (by linarith : 1 + ‖ξ‖ ^ 2 ≤ 1 + freqDelta ^ 2)]

theorem shiftedLogWeight_le_kEta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) : shiftedLogWeight ξ ≤ kEta := by
  rw [shiftedLogWeight_def, kEta]
  have hsq : ‖ξ‖ ^ 2 ≤ freqEta ^ 2 := by nlinarith [norm_nonneg ξ]
  linarith [Real.log_le_log (by positivity) (by linarith : 1 + ‖ξ‖ ^ 2 ≤ 1 + freqEta ^ 2)]

/-! ### Characteristic roots `λ_±` and frequency coefficients `a`, `b`, `c` -/

/-- Damping rate $a(\xi) = \frac{1}{2(1+\log(1+|\xi|^2))}$ (`\eqref{definition a and b}`). -/
def charA {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / (2 * shiftedLogWeight ξ)

/-- Overdamped splitting $c(\xi) = \frac{\sqrt{D(\xi)}}{2(1+\log(1+|\xi|^2))}$
(`main.tex:1121`). -/
def charC {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (charDisc ξ) / (2 * shiftedLogWeight ξ)

/-- Oscillatory frequency $b(\xi) = \frac{\sqrt{-D(\xi)}}{2(1+\log(1+|\xi|^2))}$
(`\eqref{definition a and b}`). -/
def charB {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (-charDisc ξ) / (2 * shiftedLogWeight ξ)

/-- Larger real characteristic root
$\lambda_+(\xi) = \frac{-1 + \sqrt{D(\xi)}}{2(1+\log(1+|\xi|^2))}$ (`main.tex:859`). -/
def charLambdaPlus {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-1 + Real.sqrt (charDisc ξ)) / (2 * shiftedLogWeight ξ)

/-- Smaller real characteristic root
$\lambda_-(\xi) = \frac{-1 - \sqrt{D(\xi)}}{2(1+\log(1+|\xi|^2))}$ (`main.tex:859`). -/
def charLambdaMinus {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-1 - Real.sqrt (charDisc ξ)) / (2 * shiftedLogWeight ξ)

theorem continuous_charA (n : ℕ) : Continuous (charA (n := n)) := by
  unfold charA
  exact continuous_const.div (continuous_const.mul (continuous_shiftedLogWeight n))
    fun ξ ↦ (mul_pos two_pos (shiftedLogWeight_pos ξ)).ne'

theorem continuous_charC (n : ℕ) : Continuous (charC (n := n)) := by
  unfold charC
  exact (continuous_charDisc n).sqrt.div (continuous_const.mul (continuous_shiftedLogWeight n))
    fun ξ ↦ (mul_pos two_pos (shiftedLogWeight_pos ξ)).ne'

theorem continuous_charB (n : ℕ) : Continuous (charB (n := n)) := by
  unfold charB
  exact (continuous_charDisc n).neg.sqrt.div
    (continuous_const.mul (continuous_shiftedLogWeight n))
    fun ξ ↦ (mul_pos two_pos (shiftedLogWeight_pos ξ)).ne'

theorem charA_pos {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 < charA ξ :=
  div_pos one_pos (mul_pos two_pos (shiftedLogWeight_pos ξ))

theorem charA_le_half {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : charA ξ ≤ 1 / 2 := by
  unfold charA
  have hw := one_le_shiftedLogWeight ξ
  rw [div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- On `‖ξ‖ ≤ √(e - 1)`, `1 / 4 ≤ a(ξ) ≤ 1 / 2` (`main.tex:1183`). -/
theorem quarter_le_charA_of_le_sqrt_exp_sub_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)) : 1 / 4 ≤ charA ξ := by
  unfold charA
  have hsq : ‖ξ‖ ^ 2 ≤ Real.exp 1 - 1 := by
    have h1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Real.sq_sqrt h1, norm_nonneg ξ]
  have hlog : logWeight ξ ≤ 1 := by
    calc
      logWeight ξ = Real.log (1 + ‖ξ‖ ^ 2) := logWeight_def ξ
      _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by positivity) (by linarith)
      _ = 1 := Real.log_exp 1
  have hw : shiftedLogWeight ξ ≤ 2 := by
    rw [shiftedLogWeight_def, ← logWeight_def]; linarith
  have hw_pos := shiftedLogWeight_pos ξ
  rw [div_le_div_iff₀ (by norm_num) (mul_pos two_pos hw_pos)]
  linarith

theorem charC_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ charC ξ :=
  div_nonneg (Real.sqrt_nonneg _) (mul_pos two_pos (shiftedLogWeight_pos ξ)).le

theorem charC_pos_of_lt_freqDelta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ < freqDelta) : 0 < charC ξ :=
  div_pos (Real.sqrt_pos.2 ((charDisc_pos_iff ξ).2 hξ)) (mul_pos two_pos (shiftedLogWeight_pos ξ))

theorem charC_le_charA {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : charC ξ ≤ charA ξ :=
  div_le_div_of_nonneg_right (sqrt_charDisc_le_one ξ) (mul_pos two_pos (shiftedLogWeight_pos ξ)).le

/-- On `freqEta ≤ ‖ξ‖`, `c(ξ) ≤ 1 / (4(1 + log(1 + |ξ|²)))` (`main.tex:1126`). -/
theorem charC_le_quarter_div_of_freqEta_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqEta ≤ ‖ξ‖) : charC ξ ≤ 1 / (4 * shiftedLogWeight ξ) := by
  unfold charC
  have hw := shiftedLogWeight_pos ξ
  have hle := sqrt_charDisc_le_half_of_freqEta_le hξ
  rw [div_le_div_iff₀ (mul_pos two_pos hw) (mul_pos (by norm_num) hw)]
  nlinarith

theorem charB_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ charB ξ :=
  div_nonneg (Real.sqrt_nonneg _) (mul_pos two_pos (shiftedLogWeight_pos ξ)).le

theorem charB_pos_of_freqDelta_lt {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta < ‖ξ‖) : 0 < charB ξ :=
  div_pos (Real.sqrt_pos.2 (neg_pos.2 ((charDisc_neg_iff ξ).2 hξ)))
    (mul_pos two_pos (shiftedLogWeight_pos ξ))

theorem charLambdaPlus_eq_neg_add {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charLambdaPlus ξ = -charA ξ + charC ξ := by
  unfold charLambdaPlus charA charC; ring

theorem charLambdaMinus_eq_neg_sub {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charLambdaMinus ξ = -charA ξ - charC ξ := by
  unfold charLambdaMinus charA charC; ring

theorem charLambdaPlus_add_minus {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charLambdaPlus ξ + charLambdaMinus ξ = -1 / shiftedLogWeight ξ := by
  unfold charLambdaPlus charLambdaMinus
  have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
  field_simp [hw]; ring

theorem charLambdaPlus_sub_minus {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charLambdaPlus ξ - charLambdaMinus ξ = Real.sqrt (charDisc ξ) / shiftedLogWeight ξ := by
  unfold charLambdaPlus charLambdaMinus
  have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
  field_simp [hw]; ring

theorem charLambdaMinus_sub_plus {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    charLambdaMinus ξ - charLambdaPlus ξ = -(Real.sqrt (charDisc ξ) / shiftedLogWeight ξ) := by
  rw [← neg_sub, charLambdaPlus_sub_minus]

/-- `a(ξ)² - c(ξ)² = log(1 + |ξ|²)` for `‖ξ‖ ≤ freqDelta`. -/
theorem charA_sq_sub_charC_sq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) : charA ξ ^ 2 - charC ξ ^ 2 = logWeight ξ := by
  unfold charA charC
  have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
  have hD : 0 ≤ charDisc ξ := (charDisc_nonneg_iff ξ).2 hξ
  rw [div_pow, div_pow, Real.sq_sqrt hD, charDisc]
  field_simp [hw]; ring

/-- `a(ξ)² + b(ξ)² = log(1 + |ξ|²)` for `freqDelta ≤ ‖ξ‖`. -/
theorem charA_sq_add_charB_sq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) : charA ξ ^ 2 + charB ξ ^ 2 = logWeight ξ := by
  unfold charA charB
  have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
  have hD : 0 ≤ -charDisc ξ := by
    by_contra hlt
    push Not at hlt
    linarith [(charDisc_pos_iff ξ).1 (neg_lt_zero.1 hlt)]
  rw [div_pow, div_pow, Real.sq_sqrt hD, charDisc]
  field_simp [hw]; ring

/-- At critical frequency `‖ξ‖ = freqDelta`, `a(ξ)² = log(1 + |ξ|²)`. -/
theorem charA_sq_eq_logWeight_of_eq_freqDelta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ = freqDelta) : charA ξ ^ 2 = logWeight ξ := by
  have h1 := charA_sq_sub_charC_sq hξ.le
  have hD : charDisc ξ = 0 := (charDisc_eq_zero_iff ξ).2 hξ
  have hC : charC ξ = 0 := by simp [charC, hD]
  rw [hC, zero_pow two_ne_zero, sub_zero] at h1
  exact h1

/-- For `freqDelta ≤ ‖ξ‖`, `b(ξ) ≤ √(log(1 + |ξ|²))` (`main.tex:1206`). -/
theorem charB_le_sqrt_logWeight {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) : charB ξ ≤ Real.sqrt (logWeight ξ) := by
  have hsq : charB ξ ^ 2 ≤ logWeight ξ := by
    nlinarith [charA_sq_add_charB_sq hξ, sq_nonneg (charA ξ)]
  rw [← Real.sqrt_sq (charB_nonneg ξ)]
  exact Real.sqrt_le_sqrt hsq

/-- `λ_+(ξ) · λ_-(ξ) = log(1 + |ξ|²)` for `‖ξ‖ ≤ freqDelta`. -/
theorem charLambdaPlus_mul_minus {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) : charLambdaPlus ξ * charLambdaMinus ξ = logWeight ξ := by
  rw [charLambdaPlus_eq_neg_add, charLambdaMinus_eq_neg_sub]
  nlinarith [charA_sq_sub_charC_sq hξ]

/-- Characteristic quadratic identity for `λ_+`:
`λ_+ = -log(1+|ξ|²)(1+log(1+|ξ|²)) - (1+log(1+|ξ|²)) λ_+²` (`main.tex:959`). -/
theorem charLambdaPlus_eq_charPoly {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) :
    charLambdaPlus ξ = -logWeight ξ * shiftedLogWeight ξ -
      shiftedLogWeight ξ * charLambdaPlus ξ ^ 2 := by
  have hsum := charLambdaPlus_add_minus ξ
  have hprod := charLambdaPlus_mul_minus hξ
  have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
  have hq : shiftedLogWeight ξ * (charLambdaPlus ξ ^ 2 +
      (-charLambdaPlus ξ - charLambdaMinus ξ) * charLambdaPlus ξ +
      charLambdaPlus ξ * charLambdaMinus ξ) = 0 := by ring
  rw [show -charLambdaPlus ξ - charLambdaMinus ξ = -(charLambdaPlus ξ + charLambdaMinus ξ) by ring,
    hsum, hprod] at hq
  have hq' : shiftedLogWeight ξ * charLambdaPlus ξ ^ 2 + charLambdaPlus ξ +
      logWeight ξ * shiftedLogWeight ξ = 0 := by
    have : shiftedLogWeight ξ * (1 / shiftedLogWeight ξ) = 1 := mul_one_div_cancel hw
    linear_combination hq - charLambdaPlus ξ * this
  linarith

/-- Characteristic quadratic identity for `λ_-`:
`λ_- = -log(1+|ξ|²)(1+log(1+|ξ|²)) - (1+log(1+|ξ|²)) λ_-²` (`main.tex:958`). -/
theorem charLambdaMinus_eq_charPoly {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) :
    charLambdaMinus ξ = -logWeight ξ * shiftedLogWeight ξ -
      shiftedLogWeight ξ * charLambdaMinus ξ ^ 2 := by
  have hsum := charLambdaPlus_add_minus ξ
  have hprod := charLambdaPlus_mul_minus hξ
  have hw : shiftedLogWeight ξ ≠ 0 := (shiftedLogWeight_pos ξ).ne'
  have hq : shiftedLogWeight ξ * (charLambdaMinus ξ ^ 2 +
      (-charLambdaPlus ξ - charLambdaMinus ξ) * charLambdaMinus ξ +
      charLambdaPlus ξ * charLambdaMinus ξ) = 0 := by ring
  rw [show -charLambdaPlus ξ - charLambdaMinus ξ = -(charLambdaPlus ξ + charLambdaMinus ξ) by ring,
    hsum, hprod] at hq
  have hq' : shiftedLogWeight ξ * charLambdaMinus ξ ^ 2 + charLambdaMinus ξ +
      logWeight ξ * shiftedLogWeight ξ = 0 := by
    have : shiftedLogWeight ξ * (1 / shiftedLogWeight ξ) = 1 := mul_one_div_cancel hw
    linear_combination hq - charLambdaMinus ξ * this
  linarith

/-! ### Lemma 4.1 (``) -/

/-- Upper bound `λ_+(ξ) ≤ -log(1+|ξ|²)(1+log(1+|ξ|²))` for `‖ξ‖ ≤ freqDelta` (`main.tex:901`). -/
theorem charLambdaPlus_le_neg_logWeight_mul_shifted {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) :
    charLambdaPlus ξ ≤ -logWeight ξ * shiftedLogWeight ξ := by
  have hpoly := charLambdaPlus_eq_charPoly hξ
  nlinarith [shiftedLogWeight_pos ξ, sq_nonneg (charLambdaPlus ξ)]

/-- Upper bound `λ_+(ξ) ≤ -log(1+|ξ|²)` for `‖ξ‖ ≤ freqDelta` (`main.tex:903`). -/
theorem charLambdaPlus_le_neg_logWeight {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) :
    charLambdaPlus ξ ≤ -logWeight ξ := by
  have h1 := charLambdaPlus_le_neg_logWeight_mul_shifted hξ
  have h2 : logWeight ξ ≤ logWeight ξ * shiftedLogWeight ξ :=
    le_mul_of_one_le_right (logWeight_nonneg ξ) (one_le_shiftedLogWeight ξ)
  linarith

/-- Lower bound `-2 log(1+|ξ|²)(1+log(1+|ξ|²)) ≤ λ_+(ξ)` for `‖ξ‖ ≤ freqDelta`
(`main.tex:910`). -/
theorem neg_two_mul_logWeight_mul_shifted_le_charLambdaPlus {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ freqDelta) :
    -2 * logWeight ξ * shiftedLogWeight ξ ≤ charLambdaPlus ξ := by
  have hD_nn : 0 ≤ charDisc ξ := (charDisc_nonneg_iff ξ).2 hξ
  have hD_le : charDisc ξ ≤ Real.sqrt (charDisc ξ) := by
    have h1 : charDisc ξ ^ 2 ≤ charDisc ξ := by
      nlinarith [charDisc_le_one ξ]
    calc
      charDisc ξ = Real.sqrt (charDisc ξ ^ 2) := (Real.sqrt_sq hD_nn).symm
      _ ≤ Real.sqrt (charDisc ξ) := Real.sqrt_le_sqrt h1
  unfold charLambdaPlus
  have hw := shiftedLogWeight_pos ξ
  rw [le_div_iff₀ (mul_pos two_pos hw)]
  have hD_def : charDisc ξ = 1 - 4 * logWeight ξ * shiftedLogWeight ξ ^ 2 := rfl
  nlinarith

/-- Lower bound `-2 K_δ log(1+|ξ|²) ≤ λ_+(ξ)` for `‖ξ‖ ≤ freqDelta` (`main.tex:912`). -/
theorem neg_two_mul_kDelta_mul_logWeight_le_charLambdaPlus {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ freqDelta) :
    -2 * kDelta * logWeight ξ ≤ charLambdaPlus ξ := by
  have h1 := neg_two_mul_logWeight_mul_shifted_le_charLambdaPlus hξ
  have h2 := shiftedLogWeight_le_kDelta hξ
  nlinarith [logWeight_nonneg ξ]

/-- Lower bound `-1 ≤ λ_-(ξ)` for all `ξ` (`main.tex:920`). -/
theorem neg_one_le_charLambdaMinus {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} :
    -1 ≤ charLambdaMinus ξ := by
  unfold charLambdaMinus
  have hw := one_le_shiftedLogWeight ξ
  have hsqrt := sqrt_charDisc_le_one ξ
  rw [le_div_iff₀ (mul_pos two_pos (shiftedLogWeight_pos ξ))]
  linarith

/-- Upper bound `λ_-(ξ) ≤ -1 / (2 K_δ)` for `‖ξ‖ ≤ freqDelta` (`main.tex:920`). -/
theorem charLambdaMinus_le_neg_inv_two_kDelta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) :
    charLambdaMinus ξ ≤ -1 / (2 * kDelta) := by
  unfold charLambdaMinus
  have hw := shiftedLogWeight_pos ξ
  have hle := shiftedLogWeight_le_kDelta hξ
  have hsq_nn := Real.sqrt_nonneg (charDisc ξ)
  rw [div_le_div_iff₀ (mul_pos two_pos hw) (mul_pos two_pos kDelta_pos)]
  nlinarith

/-- Equivalence bounds `-1 ≤ λ_+ + λ_- ≤ -1 / K_δ` for `‖ξ‖ ≤ freqDelta` (`main.tex:923`). -/
theorem charLambdaPlus_add_minus_bounds {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqDelta) :
    -1 ≤ charLambdaPlus ξ + charLambdaMinus ξ ∧
      charLambdaPlus ξ + charLambdaMinus ξ ≤ -1 / kDelta := by
  rw [charLambdaPlus_add_minus]
  have hw_ge := one_le_shiftedLogWeight ξ
  have hw_le := shiftedLogWeight_le_kDelta hξ
  have hw_pos := shiftedLogWeight_pos ξ
  constructor
  · rw [le_div_iff₀ hw_pos]; linarith
  · rw [div_le_div_iff₀ hw_pos kDelta_pos]; linarith

/-- Equivalence bounds `1 / (2 K_δ) ≤ λ_+ - λ_- ≤ 1` for `‖ξ‖ ≤ freqEta` (`main.tex:932`). -/
theorem charLambdaPlus_sub_minus_bounds {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) :
    1 / (2 * kDelta) ≤ charLambdaPlus ξ - charLambdaMinus ξ ∧
      charLambdaPlus ξ - charLambdaMinus ξ ≤ 1 := by
  rw [charLambdaPlus_sub_minus]
  have hw_ge := one_le_shiftedLogWeight ξ
  have hw_le := shiftedLogWeight_le_kDelta (le_trans hξ freqEta_lt_freqDelta.le)
  have hw_pos := shiftedLogWeight_pos ξ
  have hhalf := half_le_sqrt_charDisc_of_le_freqEta hξ
  have hone := sqrt_charDisc_le_one ξ
  constructor
  · rw [div_le_div_iff₀ (mul_pos two_pos kDelta_pos) hw_pos]; nlinarith
  · rw [div_le_one hw_pos]; linarith

/-- **Lemma 4.1** (``, `main.tex:877-887`): sharp two-sided bounds for
`λ_+`, `λ_-`, `λ_+ + λ_-` on `|ξ| ≤ δ`, and for `λ_+ - λ_-` on `|ξ| ≤ η`. -/
theorem lemma_charRoot_equivalences {n : ℕ} :
    (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ≤ freqDelta →
      -2 * kDelta * logWeight ξ ≤ charLambdaPlus ξ ∧ charLambdaPlus ξ ≤ -logWeight ξ) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ≤ freqDelta →
      -1 ≤ charLambdaMinus ξ ∧ charLambdaMinus ξ ≤ -1 / (2 * kDelta)) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ≤ freqDelta →
      -1 ≤ charLambdaPlus ξ + charLambdaMinus ξ ∧
        charLambdaPlus ξ + charLambdaMinus ξ ≤ -1 / kDelta) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ≤ freqEta →
      1 / (2 * kDelta) ≤ charLambdaPlus ξ - charLambdaMinus ξ ∧
        charLambdaPlus ξ - charLambdaMinus ξ ≤ 1) :=
  ⟨fun _ h ↦ ⟨neg_two_mul_kDelta_mul_logWeight_le_charLambdaPlus h,
      charLambdaPlus_le_neg_logWeight h⟩,
   fun _ h ↦ ⟨neg_one_le_charLambdaMinus, charLambdaMinus_le_neg_inv_two_kDelta h⟩,
   fun _ h ↦ charLambdaPlus_add_minus_bounds h,
   fun _ h ↦ charLambdaPlus_sub_minus_bounds h⟩

/-- Quantitative bound on `1 - (λ_+ - λ_-)` for `‖ξ‖ ≤ freqEta` (`main.tex:1050-1055`):
`0 ≤ 1 - (λ_+ - λ_-) ≤ (2 + 4 * kEta) * log(1 + |ξ|²)`. -/
theorem one_sub_charLambdaPlus_sub_minus_bounds {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) :
    0 ≤ 1 - (charLambdaPlus ξ - charLambdaMinus ξ) ∧
      1 - (charLambdaPlus ξ - charLambdaMinus ξ) ≤ (2 + 4 * kEta) * logWeight ξ := by
  have hsub := charLambdaPlus_sub_minus_bounds hξ
  constructor
  · linarith
  · rw [charLambdaPlus_sub_minus]
    have hw_pos := shiftedLogWeight_pos ξ
    have hD_nn : 0 ≤ charDisc ξ := (charDisc_nonneg_iff ξ).2 (le_trans hξ freqEta_lt_freqDelta.le)
    have hden_pos : 0 < shiftedLogWeight ξ + Real.sqrt (charDisc ξ) :=
      add_pos_of_pos_of_nonneg hw_pos (Real.sqrt_nonneg _)
    have hdiff : 1 - Real.sqrt (charDisc ξ) / shiftedLogWeight ξ =
        (shiftedLogWeight ξ ^ 2 - charDisc ξ) /
          (shiftedLogWeight ξ * (shiftedLogWeight ξ + Real.sqrt (charDisc ξ))) := by
      have hsq : (shiftedLogWeight ξ - Real.sqrt (charDisc ξ)) *
          (shiftedLogWeight ξ + Real.sqrt (charDisc ξ)) =
          shiftedLogWeight ξ ^ 2 - charDisc ξ := by
        nlinarith [Real.sq_sqrt hD_nn]
      field_simp [hw_pos.ne', hden_pos.ne']
      linarith
    rw [hdiff]
    have hw_eq : shiftedLogWeight ξ = 1 + logWeight ξ := by
      rw [shiftedLogWeight_def, logWeight_def]
    have hnum : shiftedLogWeight ξ ^ 2 - charDisc ξ =
        2 * logWeight ξ + logWeight ξ ^ 2 + 4 * logWeight ξ * shiftedLogWeight ξ ^ 2 := by
      rw [charDisc, hw_eq]
      ring
    have hnum_le : shiftedLogWeight ξ ^ 2 - charDisc ξ ≤
        (2 + 4 * kEta) * logWeight ξ * shiftedLogWeight ξ := by
      rw [hnum]
      have hw_le : shiftedLogWeight ξ ≤ kEta := shiftedLogWeight_le_kEta hξ
      have hl_nn : 0 ≤ logWeight ξ := logWeight_nonneg ξ
      have h1 : 2 * logWeight ξ + logWeight ξ ^ 2 ≤ 2 * logWeight ξ * shiftedLogWeight ξ := by
        rw [hw_eq]; nlinarith
      have h2 : 4 * logWeight ξ * shiftedLogWeight ξ ^ 2 ≤
          4 * kEta * logWeight ξ * shiftedLogWeight ξ := by
        have : 0 ≤ 4 * logWeight ξ * shiftedLogWeight ξ := by positivity
        nlinarith
      linarith
    have hden_ge : shiftedLogWeight ξ ≤
        shiftedLogWeight ξ * (shiftedLogWeight ξ + Real.sqrt (charDisc ξ)) := by
      have : 1 ≤ shiftedLogWeight ξ + Real.sqrt (charDisc ξ) := by
        linarith [one_le_shiftedLogWeight ξ, Real.sqrt_nonneg (charDisc ξ)]
      nlinarith
    rw [div_le_iff₀ (mul_pos hw_pos hden_pos)]
    have hprod_nn : 0 ≤ (2 + 4 * kEta) * logWeight ξ := by
      have := kEta_pos
      have := logWeight_nonneg ξ
      positivity
    nlinarith

end Papers.arxiv_2104_08468
