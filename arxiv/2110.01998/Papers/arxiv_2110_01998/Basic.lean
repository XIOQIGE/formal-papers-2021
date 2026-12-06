module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.Modulus
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Lacunar and Superlacunar Trigonometric Series and Moduli of Continuity

This file formalizes Sections 1 and 2 (general theory) of Formica, Ostrovsky, and Sirota,
"Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
stationary random processes" (`arXiv:2110.01998`).

## Main declarations

* `Papers.arxiv_2110_01998.NzInt`: nonzero integer indices `{k : ℤ // k ≠ 0}`.
* `Papers.arxiv_2110_01998.IsAdmFreqSeq`, `Papers.arxiv_2110_01998.IsStrictFreqSeq`:
  admissible and strict frequency sequences, with injectivity and nonzero-frequency lemmas.
* `Papers.arxiv_2110_01998.IsLacunarFreqSeq`,
  `Papers.arxiv_2110_01998.IsSuperlacunarFreqSeq`: lacunar and superlacunar frequency sequences
  via `EReal` `liminf` and `atTop` ratio divergence, together with quantitative `∃ q > 1` and
  `liminf = ⊤` characterizations.
* `Papers.arxiv_2110_01998.IsAbsSummableCoeff`, `Papers.arxiv_2110_01998.fourierSeries`,
  `Papers.arxiv_2110_01998.fourierSeriesCircle`,
  `Papers.arxiv_2110_01998.fourierCoeff_fourierSeriesCircle`: absolutely convergent
  trigonometric series on `ℝ` and `AddCircle (2 * π)`, continuity, `2π`-periodicity, and Fourier
  coefficient inversion.
* `Papers.arxiv_2110_01998.modCont`, `Papers.arxiv_2110_01998.modCont_eq_supModulus`,
  `Papers.arxiv_2110_01998.tendsto_modCont_nhdsWithin_zero`: uniform modulus of continuity on
  `ℝ` and its identification with `AddCircle.supModulus`.
* `Papers.arxiv_2110_01998.norm_coeff_le_half_modCont`: repaired Fourier-coefficient lower
  bound `‖c k‖ ≤ (1 / 2) * modCont (fourierSeries n c) (π / |(n k : ℝ)|)` for `k ≠ 0` and
  `n k ≠ 0` when `n` is injective on `{k | k ≠ 0}`.
* `Papers.arxiv_2110_01998.l1NormCoeff`, `Papers.arxiv_2110_01998.sigma1`,
  `Papers.arxiv_2110_01998.sigma2`, `Papers.arxiv_2110_01998.sigmaBound`,
  `Papers.arxiv_2110_01998.modCont_fourierSeries_le_sigmaBound`,
  `Papers.arxiv_2110_01998.tendsto_sigmaBound_nhdsWithin_zero`: repaired upper bound on the
  modulus of continuity and its right-sided vanishing at `0`.
* `Papers.arxiv_2110_01998.counterexample_coeff_constant`,
  `Papers.arxiv_2110_01998.counterexample_coeff_asymmetric`,
  `Papers.arxiv_2110_01998.counterexample_coeff_zero_freq`,
  `Papers.arxiv_2110_01998.counterexample_fourierInversion_noninj`,
  `Papers.arxiv_2110_01998.counterexample_sigmaBound_asymmetric`: compiling counterexamples on
  genuine trigonometric series witnessing the discrepancies in the source inequalities.

## Source correspondence

* Section 1 (`\label{set nk}`, `\label{abs converg}`, `\label{key series}`,
  `\label{lacunar ser plus}`, `\label{lacunar ser minus}`, `\label{superlacunar ser plus}`,
  `\label{superlacunar ser minus}`) — `IsAdmFreqSeq`, `IsAbsSummableCoeff`, `fourierSeries`,
  `IsLacunarFreqSeq`, `IsSuperlacunarFreqSeq`.
* Section 2 (`\label{modulus cont}`, `\label{coeff estim}`, `\label{key est}`) —
  `modCont`, `norm_coeff_le_half_modCont`, `sigmaBound`,
  `modCont_fourierSeries_le_sigmaBound`, `tendsto_sigmaBound_nhdsWithin_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2110_01998

/-- Positivity fact `0 < 2 * π` for canonical `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Frequency Sequences: Admissible, Strict, Lacunar, and Superlacunar -/

/-- Nonzero integer indices `k ∈ ℤ \ {0}` indexing trigonometric series. -/
abbrev NzInt := {k : ℤ // k ≠ 0}

/-- Admissible frequency sequence `n : ℤ → ℤ`: `n 1 ≥ 0`, `n (-1) ≤ 0`, `n (k + 1) ≥ n k + 1`
for `k ≥ 1`, and `n (k - 1) ≤ n k - 1` for `k < 0`. -/
def IsAdmFreqSeq (n : ℤ → ℤ) : Prop :=
  0 ≤ n 1 ∧ n (-1) ≤ 0 ∧
    (∀ k : ℤ, 1 ≤ k → n k + 1 ≤ n (k + 1)) ∧
    (∀ k : ℤ, k < 0 → n (k - 1) ≤ n k - 1)

/-- Definitional expansion for `IsAdmFreqSeq`. -/
theorem isAdmFreqSeq_def (n : ℤ → ℤ) :
    IsAdmFreqSeq n ↔ 0 ≤ n 1 ∧ n (-1) ≤ 0 ∧
      (∀ k : ℤ, 1 ≤ k → n k + 1 ≤ n (k + 1)) ∧
      (∀ k : ℤ, k < 0 → n (k - 1) ≤ n k - 1) :=
  Iff.rfl

/-- Strict frequency sequence `n : ℤ → ℤ`: strengthens `IsAdmFreqSeq` by requiring `1 ≤ n 1` and
`n (-1) ≤ -1`, ensuring all frequencies `n k` (`k ≠ 0`) are nonzero and pairwise distinct. -/
def IsStrictFreqSeq (n : ℤ → ℤ) : Prop :=
  1 ≤ n 1 ∧ n (-1) ≤ -1 ∧
    (∀ k : ℤ, 1 ≤ k → n k + 1 ≤ n (k + 1)) ∧
    (∀ k : ℤ, k < 0 → n (k - 1) ≤ n k - 1)

/-- Definitional expansion for `IsStrictFreqSeq`. -/
theorem isStrictFreqSeq_def (n : ℤ → ℤ) :
    IsStrictFreqSeq n ↔ 1 ≤ n 1 ∧ n (-1) ≤ -1 ∧
      (∀ k : ℤ, 1 ≤ k → n k + 1 ≤ n (k + 1)) ∧
      (∀ k : ℤ, k < 0 → n (k - 1) ≤ n k - 1) :=
  Iff.rfl

/-- Every strict frequency sequence is admissible. -/
theorem IsStrictFreqSeq.isAdmFreqSeq {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) :
    IsAdmFreqSeq n := by
  have h1 := hn.1
  have h2 := hn.2.1
  exact ⟨by omega, by omega, hn.2.2.1, hn.2.2.2⟩

private lemma adm_step_pos {n : ℤ → ℤ} (hpos : ∀ k : ℤ, 1 ≤ k → n k + 1 ≤ n (k + 1))
    {k : ℤ} (hk : 1 ≤ k) : ∀ m : ℕ, n k + (m : ℤ) ≤ n (k + m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hkm : 1 ≤ k + (m : ℤ) := by omega
    have hstep := hpos (k + m) hkm
    have heq : k + ((m + 1 : ℕ) : ℤ) = k + (m : ℤ) + 1 := by omega
    rw [heq]
    omega

private lemma adm_step_neg {n : ℤ → ℤ} (hneg : ∀ k : ℤ, k < 0 → n (k - 1) ≤ n k - 1)
    {k : ℤ} (hk : k < 0) : ∀ m : ℕ, n (k - m) ≤ n k - (m : ℤ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hkm : k - (m : ℤ) < 0 := by omega
    have hstep := hneg (k - m) hkm
    have heq : k - ((m + 1 : ℕ) : ℤ) = k - (m : ℤ) - 1 := by omega
    rw [heq]
    omega

/-- For an admissible frequency sequence `n`, `n k > 0` for all `k ≥ 2`. -/
theorem IsAdmFreqSeq.pos_of_two_le {n : ℤ → ℤ} (hn : IsAdmFreqSeq n) {k : ℤ} (hk : 2 ≤ k) :
    0 < n k := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
  have hk_eq : k = 1 + (m : ℤ) := by omega
  have h1 : n 1 + (m : ℤ) ≤ n (1 + m) := adm_step_pos hn.2.2.1 le_rfl m
  rw [← hk_eq] at h1
  have h0 := hn.1
  have hm_pos : 1 ≤ (m : ℤ) := by omega
  omega

/-- For an admissible frequency sequence `n`, `n k < 0` for all `k ≤ -2`. -/
theorem IsAdmFreqSeq.neg_of_le_neg_two {n : ℤ → ℤ} (hn : IsAdmFreqSeq n) {k : ℤ} (hk : k ≤ -2) :
    n k < 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - k by omega)
  have hk_eq : k = -1 - (m : ℤ) := by omega
  have h1 : n (-1 - m) ≤ n (-1) - (m : ℤ) := adm_step_neg hn.2.2.2 (by omega) m
  rw [← hk_eq] at h1
  have h0 := hn.2.1
  have hm_pos : 1 ≤ (m : ℤ) := by omega
  omega

/-- For an admissible frequency sequence `n`, `n` is strictly increasing on `[1, ∞)`. -/
theorem IsAdmFreqSeq.strictMono_pos {n : ℤ → ℤ} (hn : IsAdmFreqSeq n) {j k : ℤ}
    (hj : 1 ≤ j) (hjk : j < k) : n j < n k := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - j by omega)
  have hk_eq : k = j + (m : ℤ) := by omega
  have h1 : n j + (m : ℤ) ≤ n (j + m) := adm_step_pos hn.2.2.1 hj m
  rw [← hk_eq] at h1
  omega

/-- For an admissible frequency sequence `n`, `n` is strictly increasing on `(-∞, -1]`. -/
theorem IsAdmFreqSeq.strictMono_neg {n : ℤ → ℤ} (hn : IsAdmFreqSeq n) {j k : ℤ}
    (hk : k ≤ -1) (hjk : j < k) : n j < n k := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - j by omega)
  have hj_eq : j = k - (m : ℤ) := by omega
  have h1 : n (k - m) ≤ n k - (m : ℤ) := adm_step_neg hn.2.2.2 (by omega) m
  rw [← hj_eq] at h1
  omega

/-- For a strict frequency sequence `n`, `n k > 0` for all `k ≥ 1`. -/
theorem IsStrictFreqSeq.pos_of_one_le {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) {k : ℤ} (hk : 1 ≤ k) :
    0 < n k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact lt_of_lt_of_le zero_lt_one hn.1
  · exact hn.isAdmFreqSeq.pos_of_two_le (by omega)

/-- For a strict frequency sequence `n`, `n k < 0` for all `k ≤ -1`. -/
theorem IsStrictFreqSeq.neg_of_le_neg_one {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) {k : ℤ}
    (hk : k ≤ -1) : n k < 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact lt_of_le_of_lt hn.2.1 (by omega)
  · exact hn.isAdmFreqSeq.neg_of_le_neg_two (by omega)

/-- For a strict frequency sequence `n`, every nonzero index has a nonzero frequency. -/
theorem IsStrictFreqSeq.ne_zero {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) {k : ℤ} (hk : k ≠ 0) :
    n k ≠ 0 := by
  rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · exact (hn.neg_of_le_neg_one (by omega)).ne
  · exact (hn.pos_of_one_le (by omega)).ne'

/-- A strict frequency sequence is strictly monotone on `ℤ \ {0}`. -/
theorem IsStrictFreqSeq.strictMonoOn {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) :
    StrictMonoOn n {k : ℤ | k ≠ 0} := by
  intro j hj k hk hjk
  change j ≠ 0 at hj
  change k ≠ 0 at hk
  rcases lt_or_gt_of_ne hj with hj_neg | hj_pos <;> rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
  · exact hn.isAdmFreqSeq.strictMono_neg (by omega) hjk
  · exact (hn.neg_of_le_neg_one (by omega)).trans (hn.pos_of_one_le (by omega))
  · omega
  · exact hn.isAdmFreqSeq.strictMono_pos (by omega) hjk

/-- A strict frequency sequence is injective on `ℤ \ {0}`. -/
theorem IsStrictFreqSeq.injOn {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) :
    Set.InjOn n {k : ℤ | k ≠ 0} :=
  hn.strictMonoOn.injOn

/-- Lacunar frequency sequence: `n` is admissible and both positive and negative consecutive
frequency ratios have `EReal` `liminf` strictly greater than `1`. -/
def IsLacunarFreqSeq (n : ℤ → ℤ) : Prop :=
  IsAdmFreqSeq n ∧
    (1 : EReal) <
      Filter.liminf
        (fun k : ℕ ↦ (((n ((k : ℤ) + 2) : ℝ) / (n ((k : ℤ) + 1) : ℝ) : ℝ) : EReal))
        Filter.atTop ∧
    (1 : EReal) <
      Filter.liminf
        (fun k : ℕ ↦
          ((|(n (-(k + 2 : ℤ)) : ℝ)| / |(n (-(k + 1 : ℤ)) : ℝ)| : ℝ) : EReal))
        Filter.atTop

/-- Definitional expansion for `IsLacunarFreqSeq`. -/
theorem isLacunarFreqSeq_def (n : ℤ → ℤ) :
    IsLacunarFreqSeq n ↔ IsAdmFreqSeq n ∧
      (1 : EReal) <
        Filter.liminf
          (fun k : ℕ ↦ (((n ((k : ℤ) + 2) : ℝ) / (n ((k : ℤ) + 1) : ℝ) : ℝ) : EReal))
          Filter.atTop ∧
      (1 : EReal) <
        Filter.liminf
          (fun k : ℕ ↦
            ((|(n (-(k + 2 : ℤ)) : ℝ)| / |(n (-(k + 1 : ℤ)) : ℝ)| : ℝ) : EReal))
          Filter.atTop :=
  Iff.rfl

private lemma one_lt_liminf_ereal_iff (u : ℕ → ℝ) :
    (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (u k : EReal)) Filter.atTop ↔
      ∃ q : ℝ, 1 < q ∧ ∀ᶠ k in Filter.atTop, q ≤ u k := by
  constructor
  · intro h
    obtain ⟨a, ha1, hal⟩ := exists_between h
    cases a with
    | bot => exact False.elim (not_lt_bot ha1)
    | top => exact False.elim (not_top_lt hal)
    | coe q =>
      have hq1 : 1 < q := by exact_mod_cast ha1
      refine ⟨q, hq1, (Filter.eventually_lt_of_lt_liminf hal).mono fun k hk ↦ ?_⟩
      exact_mod_cast hk.le
  · rintro ⟨q, hq1, hq_ev⟩
    have hle : (q : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (u k : EReal)) Filter.atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) (hq_ev.mono fun k hk ↦ by exact_mod_cast hk)
    exact lt_of_lt_of_le (by exact_mod_cast hq1) hle

/-- Quantitative characterization of `IsLacunarFreqSeq`: `n` is admissible and there exist
`q₁ > 1`, `q₂ > 1` such that eventually `n(k+2)/n(k+1) ≥ q₁` and `|n(-(k+2))|/|n(-(k+1))| ≥ q₂`. -/
theorem isLacunarFreqSeq_iff (n : ℤ → ℤ) :
    IsLacunarFreqSeq n ↔ IsAdmFreqSeq n ∧
      (∃ q₁ : ℝ, 1 < q₁ ∧
        ∀ᶠ k : ℕ in Filter.atTop, q₁ ≤ (n ((k : ℤ) + 2) : ℝ) / (n ((k : ℤ) + 1) : ℝ)) ∧
      (∃ q₂ : ℝ, 1 < q₂ ∧
        ∀ᶠ k : ℕ in Filter.atTop,
          q₂ ≤ |(n (-(k + 2 : ℤ)) : ℝ)| / |(n (-(k + 1 : ℤ)) : ℝ)|) := by
  simp only [isLacunarFreqSeq_def, one_lt_liminf_ereal_iff]

/-- Superlacunar frequency sequence: `n` is admissible and both positive and negative consecutive
frequency ratios diverge to `+∞`. -/
def IsSuperlacunarFreqSeq (n : ℤ → ℤ) : Prop :=
  IsAdmFreqSeq n ∧
    Filter.Tendsto (fun k : ℕ ↦ (n ((k : ℤ) + 2) : ℝ) / (n ((k : ℤ) + 1) : ℝ))
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun k : ℕ ↦ |(n (-(k + 2 : ℤ)) : ℝ)| / |(n (-(k + 1 : ℤ)) : ℝ)|)
      Filter.atTop Filter.atTop

/-- Definitional expansion for `IsSuperlacunarFreqSeq`. -/
theorem isSuperlacunarFreqSeq_def (n : ℤ → ℤ) :
    IsSuperlacunarFreqSeq n ↔ IsAdmFreqSeq n ∧
      Filter.Tendsto (fun k : ℕ ↦ (n ((k : ℤ) + 2) : ℝ) / (n ((k : ℤ) + 1) : ℝ))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k : ℕ ↦ |(n (-(k + 2 : ℤ)) : ℝ)| / |(n (-(k + 1 : ℤ)) : ℝ)|)
        Filter.atTop Filter.atTop :=
  Iff.rfl

private lemma tendsto_atTop_iff_liminf_eq_top (u : ℕ → ℝ) :
    Filter.Tendsto u Filter.atTop Filter.atTop ↔
      Filter.liminf (fun k : ℕ ↦ (u k : EReal)) Filter.atTop = ⊤ := by
  rw [Filter.tendsto_atTop_atTop, eq_top_iff, Filter.le_liminf_iff]
  constructor
  · intro h y hy
    cases y with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact False.elim (lt_irrefl (⊤ : EReal) hy)
    | coe r =>
      obtain ⟨N, hN⟩ := h (r + 1)
      exact Filter.eventually_atTop.2 ⟨N, fun k hk ↦ by
        exact_mod_cast lt_of_lt_of_le (lt_add_one r) (hN k hk)⟩
  · intro h b
    have hmem : ∀ᶠ k in Filter.atTop, (b : EReal) < (u k : EReal) :=
      h (b : EReal) (EReal.coe_lt_top b)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hmem
    refine ⟨N, fun k hk ↦ ?_⟩
    exact_mod_cast (hN k hk).le

/-- Equivalence between `IsSuperlacunarFreqSeq` and `EReal` `liminf = ⊤` for both ratio
sequences. -/
theorem isSuperlacunarFreqSeq_iff_liminf_eq_top (n : ℤ → ℤ) :
    IsSuperlacunarFreqSeq n ↔ IsAdmFreqSeq n ∧
      Filter.liminf
        (fun k : ℕ ↦ (((n ((k : ℤ) + 2) : ℝ) / (n ((k : ℤ) + 1) : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤ ∧
      Filter.liminf
        (fun k : ℕ ↦
          ((|(n (-(k + 2 : ℤ)) : ℝ)| / |(n (-(k + 1 : ℤ)) : ℝ)| : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  simp only [isSuperlacunarFreqSeq_def, tendsto_atTop_iff_liminf_eq_top]

/-- Every superlacunar frequency sequence is lacunar. -/
theorem IsSuperlacunarFreqSeq.isLacunarFreqSeq {n : ℤ → ℤ} (hn : IsSuperlacunarFreqSeq n) :
    IsLacunarFreqSeq n := by
  rw [isSuperlacunarFreqSeq_iff_liminf_eq_top] at hn
  rw [isLacunarFreqSeq_def]
  exact ⟨hn.1, hn.2.1.symm ▸ EReal.coe_lt_top 1, hn.2.2.symm ▸ EReal.coe_lt_top 1⟩

/-! ### 2. Absolutely Convergent Trigonometric Series and Fourier Inversion -/

/-- Absolute summability of the complex Fourier coefficients `c : ℤ → ℂ` over `k ≠ 0`. -/
def IsAbsSummableCoeff (c : ℤ → ℂ) : Prop :=
  Summable (fun k : NzInt ↦ ‖c k‖)

/-- Definitional expansion for `IsAbsSummableCoeff`. -/
theorem isAbsSummableCoeff_def (c : ℤ → ℂ) :
    IsAbsSummableCoeff c ↔ Summable (fun k : NzInt ↦ ‖c k‖) :=
  Iff.rfl

/-- Trigonometric series `f[n, c](t) = ∑'_{k ≠ 0} c(k) exp(i t n(k))` on `ℝ`. -/
def fourierSeries (n : ℤ → ℤ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : NzInt, c k * Complex.exp (Complex.I * t * n k)

/-- Definitional expansion for `fourierSeries`. -/
theorem fourierSeries_def (n : ℤ → ℤ) (c : ℤ → ℂ) :
    fourierSeries n c = fun t : ℝ ↦ ∑' k : NzInt, c k * Complex.exp (Complex.I * t * n k) :=
  rfl

/-- Pointwise evaluation formula for `fourierSeries`. -/
@[simp, grind =]
theorem fourierSeries_apply (n : ℤ → ℤ) (c : ℤ → ℂ) (t : ℝ) :
    fourierSeries n c t = ∑' k : NzInt, c k * Complex.exp (Complex.I * t * n k) :=
  rfl

/-- Circle-domain trigonometric series `f_circle[n, c](x) = ∑'_{k ≠ 0} c(k) * fourier (n k) x`
on `AddCircle (2 * π)`. -/
def fourierSeriesCircle (n : ℤ → ℤ) (c : ℤ → ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∑' k : NzInt, c k * fourier (T := 2 * Real.pi) (n k) x

/-- Definitional expansion for `fourierSeriesCircle`. -/
theorem fourierSeriesCircle_def (n : ℤ → ℤ) (c : ℤ → ℂ) :
    fourierSeriesCircle n c =
      fun x ↦ ∑' k : NzInt, c k * fourier (T := 2 * Real.pi) (n k) x :=
  rfl

/-- Pointwise evaluation formula for `fourierSeriesCircle`. -/
@[simp, grind =]
theorem fourierSeriesCircle_apply (n : ℤ → ℤ) (c : ℤ → ℂ) (x : AddCircle (2 * Real.pi)) :
    fourierSeriesCircle n c x =
      ∑' k : NzInt, c k * fourier (T := 2 * Real.pi) (n k) x :=
  rfl

private lemma fourier_two_pi_coe_apply (m : ℤ) (t : ℝ) :
    fourier (T := 2 * Real.pi) m (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * t * m) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Coercing `t : ℝ` to `AddCircle (2 * π)` recovers `fourierSeries n c t` from
`fourierSeriesCircle n c`. -/
theorem fourierSeriesCircle_coe (n : ℤ → ℤ) (c : ℤ → ℂ) (t : ℝ) :
    fourierSeriesCircle n c (t : AddCircle (2 * Real.pi)) = fourierSeries n c t := by
  simp only [fourierSeriesCircle_apply, fourierSeries_apply, fourier_two_pi_coe_apply]

/-- `fourierSeries n c` is `2 * π`-periodic for every `n` and `c`. -/
theorem periodic_fourierSeries (n : ℤ → ℤ) (c : ℤ → ℂ) :
    Function.Periodic (fourierSeries n c) (2 * Real.pi) := by
  intro t
  rw [← fourierSeriesCircle_coe, ← fourierSeriesCircle_coe, AddCircle.coe_add_period]

/-- Continuity of `fourierSeriesCircle n c` on `AddCircle (2 * π)` under `IsAbsSummableCoeff c`. -/
theorem continuous_fourierSeriesCircle {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c) (n : ℤ → ℤ) :
    Continuous (fourierSeriesCircle n c) := by
  refine continuous_tsum (fun k ↦ continuous_const.mul (fourier (n k)).continuous) hc
    (fun k x ↦ ?_)
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- Continuity of `fourierSeries n c` on `ℝ` under `IsAbsSummableCoeff c`. -/
theorem continuous_fourierSeries {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c) (n : ℤ → ℤ) :
    Continuous (fourierSeries n c) := by
  have heq : fourierSeries n c =
      fun t : ℝ ↦ fourierSeriesCircle n c (t : AddCircle (2 * Real.pi)) := by
    ext t; exact (fourierSeriesCircle_coe n c t).symm
  rw [heq]
  exact (continuous_fourierSeriesCircle hc n).comp (AddCircle.continuous_mk' (2 * Real.pi))

/-- General Fourier coefficient formula for `fourierSeriesCircle n c` at any integer frequency `m`,
expressing `fourierCoeff (fourierSeriesCircle n c) m` as the sum over `k ≠ 0` with `n k = m`. -/
theorem fourierCoeff_fourierSeriesCircle_eq {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c) (n : ℤ → ℤ)
    (m : ℤ) :
    fourierCoeff (fourierSeriesCircle n c) m =
      ∑' k : NzInt, if n k = m then c k else 0 := by
  rw [fourierCoeff]
  simp_rw [fourierSeriesCircle_apply, smul_eq_mul, ← tsum_mul_left]
  have hint (k : NzInt) :
      Integrable (fun t : AddCircle (2 * Real.pi) ↦
        fourier (-m) t * (c k * fourier (n k) t))
        AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (((fourier (-m)).continuous).mul
        (continuous_const.mul (fourier (n k)).continuous))
      (HasCompactSupport.of_compactSpace _)
  have hnorm : Summable (fun k : NzInt ↦
      ∫ t : AddCircle (2 * Real.pi),
        ‖fourier (-m) t * (c k * fourier (n k) t)‖
        ∂AddCircle.haarAddCircle) := by
    refine hc.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hconst : (fun t : AddCircle (2 * Real.pi) ↦
        ‖fourier (-m) t * (c k * fourier (n k) t)‖) = fun _ ↦ ‖c k‖ := by
      ext t
      rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul,
        fourier_apply, Circle.norm_coe, mul_one]
    rw [hconst, integral_const]
    simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm]
  refine tsum_congr fun k ↦ ?_
  have hmul : (fun t : AddCircle (2 * Real.pi) ↦
      fourier (-m) t * (c k * fourier (n k) t)) =
      fun t ↦ c k * (fourier (-m) t * fourier (n k) t) := by
    ext t; ring
  rw [hmul, integral_const_mul]
  have hfc : ∫ t : AddCircle (2 * Real.pi),
      fourier (-m) t * fourier (n k) t ∂AddCircle.haarAddCircle =
      if n k = m then 1 else 0 := by
    simpa [fourierCoeff, smul_eq_mul, Pi.single_apply, eq_comm] using
      congrFun (fourierCoeff_fourier (T := 2 * Real.pi) (n k)) m
  rw [hfc]
  split_ifs <;> simp

/-- Fourier coefficient inversion on `AddCircle (2 * π)`: when `n` is injective on `{k | k ≠ 0}`,
the `(n k)`-th Fourier coefficient of `fourierSeriesCircle n c` equals `c k` for all `k ≠ 0`. -/
theorem fourierCoeff_fourierSeriesCircle {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    {n : ℤ → ℤ} (hn_inj : Set.InjOn n {k : ℤ | k ≠ 0}) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff (fourierSeriesCircle n c) (n k) = c k := by
  rw [fourierCoeff_fourierSeriesCircle_eq hc n (n k)]
  let k₀ : NzInt := ⟨k, hk⟩
  rw [tsum_eq_single k₀]
  · simp [k₀]
  · intro j hj
    have hne : n j ≠ n k := fun heq ↦ hj (Subtype.ext (hn_inj j.2 hk heq))
    simp [hne]

/-- Interval-integral Fourier coefficient inversion on `[-π, π]`:
`(2 * π)⁻¹ * ∫ t in -π..π, exp (-i t n(k)) * fourierSeries n c t = c k`. -/
theorem inv_two_pi_mul_integral_fourierSeries {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    {n : ℤ → ℤ} (hn_inj : Set.InjOn n {k : ℤ | k ≠ 0}) {k : ℤ} (hk : k ≠ 0) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * t * n k) * fourierSeries n c t = c k := by
  have hfc := fourierCoeff_fourierSeriesCircle hc hn_inj hk
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hfc
  rw [← hfc, one_div, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, fourierSeriesCircle_coe, fourier_two_pi_coe_apply]
  congr 2
  push_cast
  ring

/-! ### 3. Modulus of Continuity and Relation to `AddCircle.supModulus` -/

/-- Uniform modulus of continuity `ω[f](δ) = sup_{t, |h| ≤ max 0 δ} ‖f(t + h) - f(t)‖`
for `f : ℝ → ℂ`. Using `max 0 δ` ensures the constraint set always contains `(0, 0)`. -/
def modCont (f : ℝ → ℂ) (δ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ ‖f (p.1 + p.2) - f p.1‖) '' {p : ℝ × ℝ | |p.2| ≤ max 0 δ})

/-- Definitional `sSup` formula for `modCont`. -/
theorem modCont_def (f : ℝ → ℂ) (δ : ℝ) :
    modCont f δ =
      sSup ((fun p : ℝ × ℝ ↦ ‖f (p.1 + p.2) - f p.1‖) '' {p : ℝ × ℝ | |p.2| ≤ max 0 δ}) :=
  rfl

/-- `modCont f δ` is always nonnegative. -/
theorem modCont_nonneg (f : ℝ → ℂ) (δ : ℝ) : 0 ≤ modCont f δ :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

/-- For `δ ≤ 0`, `modCont f δ = 0`. -/
theorem modCont_of_nonpos (f : ℝ → ℂ) {δ : ℝ} (hδ : δ ≤ 0) : modCont f δ = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (modCont_nonneg f δ)
  rintro _ ⟨⟨t, h⟩, hh, rfl⟩
  change |h| ≤ max 0 δ at hh
  rw [max_eq_left hδ, abs_nonpos_iff] at hh
  simp [hh]

/-- The modulus of continuity vanishes at `δ = 0`. -/
@[simp, grind =]
theorem modCont_zero (f : ℝ → ℂ) : modCont f 0 = 0 :=
  modCont_of_nonpos f le_rfl

/-- The modulus of continuity of the zero function vanishes identically. -/
@[simp, grind =]
theorem modCont_zero_fun (δ : ℝ) : modCont (0 : ℝ → ℂ) δ = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨_, -, rfl⟩; simp) le_rfl) (modCont_nonneg _ δ)

/-- The modulus of continuity of a constant function vanishes identically. -/
@[simp]
theorem modCont_const (c : ℂ) (δ : ℝ) : modCont (fun _ : ℝ ↦ c) δ = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨_, -, rfl⟩; simp) le_rfl) (modCont_nonneg _ δ)

private lemma bddAbove_image_modCont {f : ℝ → ℂ} (hf : Bornology.IsBounded (Set.range f))
    (r : ℝ) :
    BddAbove
      ((fun p : ℝ × ℝ ↦ ‖f (p.1 + p.2) - f p.1‖) '' {p : ℝ × ℝ | |p.2| ≤ r}) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨⟨t, h⟩, -, rfl⟩
  exact (norm_sub_le _ _).trans
    ((add_le_add (hC _ (mem_range_self (t + h))) (hC _ (mem_range_self t))).trans_eq
      (two_mul C).symm)

/-- Monotonicity of `δ ↦ modCont f δ` when `f` has bounded range. -/
theorem modCont_mono {f : ℝ → ℂ} (hf : Bornology.IsBounded (Set.range f)) :
    Monotone (modCont f) := fun _ δ₂ h₁₂ ↦
  Real.sSup_le (by
    rintro _ ⟨⟨t, h⟩, hh, rfl⟩
    exact le_csSup (bddAbove_image_modCont hf (max 0 δ₂))
      ⟨(t, h), hh.trans (max_le_max_left 0 h₁₂), rfl⟩) (modCont_nonneg f δ₂)

/-- Pointwise difference bound `‖f (t + h) - f t‖ ≤ modCont f δ` whenever `f` is bounded,
`0 ≤ δ`, and `|h| ≤ δ`. -/
theorem norm_sub_le_modCont {f : ℝ → ℂ} (hf : Bornology.IsBounded (Set.range f))
    {δ : ℝ} (hδ : 0 ≤ δ) {t h : ℝ} (hh : |h| ≤ δ) :
    ‖f (t + h) - f t‖ ≤ modCont f δ := by
  rw [modCont_def, max_eq_right hδ]
  exact le_csSup (bddAbove_image_modCont hf δ) ⟨(t, h), hh, rfl⟩

/-- Upper bound `modCont f δ ≤ M` from a uniform increment estimate on `|h| ≤ δ` (`0 ≤ δ`). -/
theorem modCont_le_of_bdd {f : ℝ → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ t h : ℝ, |h| ≤ δ → ‖f (t + h) - f t‖ ≤ M) :
    modCont f δ ≤ M := by
  have hM0 : 0 ≤ M := by
    have h0 := hM 0 0 (by simpa using hδ)
    simpa using h0
  rw [modCont_def, max_eq_right hδ]
  refine Real.sSup_le ?_ hM0
  rintro _ ⟨⟨t, h⟩, hh, rfl⟩
  exact hM t h hh

/-- Upper bound `modCont f δ ≤ M` when `0 ≤ M` and all increments with `|h| ≤ max 0 δ` satisfy
`‖f (t + h) - f t‖ ≤ M`. -/
theorem modCont_le_of_nonneg_of_bdd {f : ℝ → ℂ} {δ M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t h : ℝ, |h| ≤ max 0 δ → ‖f (t + h) - f t‖ ≤ M) :
    modCont f δ ≤ M := by
  rw [modCont_def]
  refine Real.sSup_le ?_ hM0
  rintro _ ⟨⟨t, h⟩, hh, rfl⟩
  exact hM t h hh

/-- Every continuous `2 * π`-periodic function has bounded range. -/
theorem isBounded_range_of_periodic_continuous {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) :
    Bornology.IsBounded (Set.range f) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, hfs⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  rw [hfs]
  exact hM s (Set.Ico_subset_Icc_self hs)

/-- A continuous `2 * π`-periodic function satisfies `modCont` monotonicity. -/
theorem modCont_mono_of_periodic_continuous {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) : Monotone (modCont f) :=
  modCont_mono (isBounded_range_of_periodic_continuous hper hcont)

/-- Identification of the real modulus `modCont f δ` with `AddCircle.supModulus f_circle δ`
for any `2 * π`-periodic function `f` lifted along `t ↦ (t : AddCircle (2 * π))`. -/
theorem modCont_eq_supModulus {f : ℝ → ℂ} {f_circle : AddCircle (2 * Real.pi) → ℂ}
    (hcoe : ∀ t : ℝ, f_circle (t : AddCircle (2 * Real.pi)) = f t) (δ : ℝ) :
    modCont f δ = AddCircle.supModulus f_circle δ := by
  rw [modCont_def, AddCircle.supModulus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨t, h⟩, hh, rfl⟩
    refine ⟨((t + h : ℝ), (t : ℝ)), ?_, ?_⟩
    · change dist ((t + h : ℝ) : AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) ≤
        max 0 δ
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, add_sub_cancel_left]
      exact (QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs h)).trans hh
    · dsimp only
      rw [hcoe, hcoe]
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    change dist x y ≤ max 0 δ at hxy
    induction x using QuotientAddGroup.induction_on with | H t =>
    induction y using QuotientAddGroup.induction_on with | H s =>
    obtain ⟨u, hu_coe, hu_abs, _⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm
      ((t : AddCircle (2 * Real.pi)) - (s : AddCircle (2 * Real.pi)))
    have hts : (t : AddCircle (2 * Real.pi)) =
        (s : AddCircle (2 * Real.pi)) + (u : AddCircle (2 * Real.pi)) := by
      rw [hu_coe, add_sub_cancel]
    refine ⟨(s, u), ?_, ?_⟩
    · change |u| ≤ max 0 δ
      rwa [hu_abs, ← dist_eq_norm]
    · dsimp only
      rw [← hcoe s, ← hcoe (s + u)]
      have hsu : ((s + u : ℝ) : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, ← hts]
      rw [hsu]

/-- Right-sided vanishing `Tendsto (modCont f) (𝓝[≥] 0) (𝓝 0)` for any continuous `2π`-periodic
`f : ℝ → ℂ`. -/
theorem tendsto_modCont_nhdsWithin_zero {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) :
    Filter.Tendsto (modCont f) (𝓝[≥] 0) (𝓝 0) := by
  have hcont_c : Continuous hper.lift :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (by
      simpa only [Function.comp_def, Function.Periodic.lift_coe] using hcont)
  have heq : modCont f = AddCircle.supModulus hper.lift := by
    ext δ
    exact modCont_eq_supModulus hper.lift_coe δ
  rw [heq]
  exact AddCircle.tendsto_supModulus_nhdsWithin_zero hcont_c

/-! ### 4. Repaired Fourier Coefficient Lower Bound -/

/-- **Repaired Fourier coefficient lower bound**: for an absolutely summable trigonometric series
`fourierSeries n c` whose frequency sequence `n` is injective on `{k | k ≠ 0}`, every nonzero
index `k ≠ 0` with `n k ≠ 0` satisfies
`‖c k‖ ≤ (1 / 2) * modCont (fourierSeries n c) (π / |(n k : ℝ)|)`. -/
theorem norm_coeff_le_half_modCont {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    {n : ℤ → ℤ} (hn_inj : Set.InjOn n {k : ℤ | k ≠ 0}) {k : ℤ} (hk : k ≠ 0)
    (hnk : n k ≠ 0) :
    ‖c k‖ ≤ (1 / 2 : ℝ) * modCont (fourierSeries n c) (Real.pi / |(n k : ℝ)|) := by
  have hcont_c : Continuous (fourierSeriesCircle n c) := continuous_fourierSeriesCircle hc n
  have hint_c : Integrable (fourierSeriesCircle n c) AddCircle.haarAddCircle :=
    hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbdd_c : Bornology.IsBounded (Set.range (fourierSeriesCircle n c)) :=
    (isCompact_range hcont_c).isBounded
  have hbound := AddCircle.norm_fourierCoeff_le_half_supModulus hint_c hbdd_c hnk
  rw [fourierCoeff_fourierSeriesCircle hc hn_inj hk] at hbound
  have hscale : (2 * Real.pi) / (2 * |(n k : ℝ)|) = Real.pi / |(n k : ℝ)| := by ring
  rw [hscale, ← modCont_eq_supModulus (fourierSeriesCircle_coe n c)] at hbound
  exact hbound

/-- Specialization of `norm_coeff_le_half_modCont` to any strict frequency sequence. -/
theorem norm_coeff_le_half_modCont_of_strict {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    {n : ℤ → ℤ} (hn : IsStrictFreqSeq n) {k : ℤ} (hk : k ≠ 0) :
    ‖c k‖ ≤ (1 / 2 : ℝ) * modCont (fourierSeries n c) (Real.pi / |(n k : ℝ)|) :=
  norm_coeff_le_half_modCont hc hn.injOn hk (hn.ne_zero hk)

/-! ### 5. Repaired Upper Modulus-of-Continuity Bound -/

/-- $\ell^1$ norm of the Fourier coefficients `∑'_{k ≠ 0} ‖c k‖`. -/
def l1NormCoeff (c : ℤ → ℂ) : ℝ :=
  ∑' k : NzInt, ‖c k‖

/-- Definitional formula for `l1NormCoeff`. -/
theorem l1NormCoeff_def (c : ℤ → ℂ) : l1NormCoeff c = ∑' k : NzInt, ‖c k‖ := rfl

/-- First auxiliary sum `Σ₁[c, n](N) = ‖c‖_{ℓ¹} * ∑_{0 < |k| ≤ N} |k| |n(k)|` (repaired from
the paper's `|n(|k|)|` to `|n(k)|`). -/
def sigma1 (c : ℤ → ℂ) (n : ℤ → ℤ) (N : ℕ) : ℝ :=
  l1NormCoeff c * ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, |(k : ℝ)| * |(n k : ℝ)|

/-- Definitional formula for `sigma1`. -/
theorem sigma1_def (c : ℤ → ℂ) (n : ℤ → ℤ) (N : ℕ) :
    sigma1 c n N =
      l1NormCoeff c * ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, |(k : ℝ)| * |(n k : ℝ)| :=
  rfl

/-- Second auxiliary tail sum `Σ₂[c](N) = 2 * ∑'_{N < |k|} ‖c k‖`. -/
def sigma2 (c : ℤ → ℂ) (N : ℕ) : ℝ :=
  2 * ∑' k : {k : ℤ // (N : ℤ) < |k|}, ‖c k‖

/-- Definitional formula for `sigma2`. -/
theorem sigma2_def (c : ℤ → ℂ) (N : ℕ) :
    sigma2 c N = 2 * ∑' k : {k : ℤ // (N : ℤ) < |k|}, ‖c k‖ :=
  rfl

/-- Upper modulus-of-continuity bound
`Σ[c, n](δ) = ⨅_{N ≥ 2} (max 0 δ * Σ₁[c, n](N) + Σ₂[c](N))`. -/
def sigmaBound (c : ℤ → ℂ) (n : ℤ → ℤ) (δ : ℝ) : ℝ :=
  ⨅ N : {N : ℕ // 2 ≤ N}, (max 0 δ * sigma1 c n N + sigma2 c N)

/-- Definitional formula for `sigmaBound`. -/
theorem sigmaBound_def (c : ℤ → ℂ) (n : ℤ → ℤ) (δ : ℝ) :
    sigmaBound c n δ = ⨅ N : {N : ℕ // 2 ≤ N}, (max 0 δ * sigma1 c n N + sigma2 c N) :=
  rfl

private lemma l1NormCoeff_nonneg (c : ℤ → ℂ) : 0 ≤ l1NormCoeff c :=
  tsum_nonneg fun _ ↦ norm_nonneg _

private lemma sigma1_nonneg (c : ℤ → ℂ) (n : ℤ → ℤ) (N : ℕ) : 0 ≤ sigma1 c n N :=
  mul_nonneg (l1NormCoeff_nonneg c)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma sigma2_nonneg (c : ℤ → ℂ) (N : ℕ) : 0 ≤ sigma2 c N :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)

private lemma summable_tail_of_isAbsSummable {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c) (N : ℕ) :
    Summable (fun k : {k : ℤ // (N : ℤ) < |k|} ↦ ‖c k‖) := by
  let ι : {k : ℤ // (N : ℤ) < |k|} → NzInt := fun k ↦
    ⟨k.1, fun hk0 ↦ by
      have hk_gt := k.2
      rw [hk0, abs_zero] at hk_gt
      omega⟩
  have hinj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val hab)
  exact hc.comp_injective hinj

private lemma bddBelow_sigmaBound (c : ℤ → ℂ) (n : ℤ → ℤ) (δ : ℝ) :
    BddBelow (Set.range (fun N : {N : ℕ // 2 ≤ N} ↦ max 0 δ * sigma1 c n N + sigma2 c N)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact add_nonneg (mul_nonneg (le_max_left 0 δ) (sigma1_nonneg c n N.1)) (sigma2_nonneg c N.1)

private lemma fourierSeries_sub_le_sigma_of_nat {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    (n : ℤ → ℤ) (N : ℕ) {t h : ℝ} :
    ‖fourierSeries n c (t + h) - fourierSeries n c t‖ ≤ |h| * sigma1 c n N + sigma2 c N := by
  have hs1 :
      Summable (fun k : NzInt ↦ c k * Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k)) := by
    refine Summable.of_norm_bounded hc (fun k ↦ ?_)
    rw [norm_mul, show Complex.I * ((t + h : ℝ) : ℂ) * (n k : ℂ) =
      Complex.I * (((t + h) * n k : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hs2 : Summable (fun k : NzInt ↦ c k * Complex.exp (Complex.I * (t : ℂ) * n k)) := by
    refine Summable.of_norm_bounded hc (fun k ↦ ?_)
    rw [norm_mul, show Complex.I * (t : ℂ) * (n k : ℂ) =
      Complex.I * ((t * n k : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hdiff :
      fourierSeries n c (t + h) - fourierSeries n c t =
        ∑' k : NzInt,
          c k * (Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k) -
            Complex.exp (Complex.I * (t : ℂ) * n k)) := by
    rw [fourierSeries_apply, fourierSeries_apply, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    ring
  rw [hdiff]
  let S : Finset NzInt :=
    ((Finset.Icc (-(N : ℤ)) N).erase 0).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
        fun x y hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)⟩
  have hsumm_diff : Summable (fun k : NzInt ↦
      c k * (Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k) -
        Complex.exp (Complex.I * (t : ℂ) * n k))) :=
    (hs1.sub hs2).congr (fun k ↦ by ring)
  rw [← hsumm_diff.sum_add_tsum_compl (s := S)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hsum_le :
        ‖∑ k ∈ S, c k *
            (Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k) -
              Complex.exp (Complex.I * (t : ℂ) * n k))‖ ≤
          ∑ k ∈ S, ‖c k‖ * (|h| * |(n k : ℝ)|) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hfac :
          Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k) -
            Complex.exp (Complex.I * (t : ℂ) * n k) =
          Complex.exp (Complex.I * (t : ℂ) * n k) *
            (Complex.exp (Complex.I * ((h * n k : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [hfac, norm_mul, show Complex.I * (t : ℂ) * (n k : ℂ) =
        Complex.I * ((t * n k : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
      simpa [Real.norm_eq_abs, abs_mul] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := h * n k)
    have hterm_le :
        ∑ k ∈ S, ‖c k‖ * (|h| * |(n k : ℝ)|) ≤
          ∑ k ∈ S, l1NormCoeff c * (|h| * |(k.1 : ℝ)| * |(n k : ℝ)|) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
      have hck : ‖c k‖ ≤ l1NormCoeff c := hc.le_tsum k (fun _ _ ↦ norm_nonneg _)
      calc ‖c k‖ * (|h| * |(n k : ℝ)|)
          ≤ l1NormCoeff c * (|h| * |(n k : ℝ)|) := by gcongr
        _ = l1NormCoeff c * (|h| * (1 * |(n k : ℝ)|)) := by ring
        _ ≤ l1NormCoeff c * (|h| * (|(k.1 : ℝ)| * |(n k : ℝ)|)) := by
            gcongr; exact l1NormCoeff_nonneg c
        _ = l1NormCoeff c * (|h| * |(k.1 : ℝ)| * |(n k : ℝ)|) := by ring
    have hrewrite :
        ∑ k ∈ S, l1NormCoeff c * (|h| * |(k.1 : ℝ)| * |(n k : ℝ)|) =
          |h| * sigma1 c n N := by
      rw [sigma1_def]
      have hS_sum :
          ∑ k ∈ S, l1NormCoeff c * (|h| * |(k.1 : ℝ)| * |(n k : ℝ)|) =
            |h| * (l1NormCoeff c *
              ∑ k ∈ S, |(k.1 : ℝ)| * |(n k : ℝ)|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hS_sum]
      congr 2
      simp only [S, Finset.sum_map]
      exact Finset.sum_attach ((Finset.Icc (-(N : ℤ)) N).erase 0)
        (fun z ↦ |(z : ℝ)| * |(n z : ℝ)|)
    exact hsum_le.trans (hterm_le.trans_eq hrewrite)
  · have hsumm_compl : Summable (fun k : ((S : Set NzInt)ᶜ : Set NzInt) ↦
        c k.1 * (Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k.1) -
          Complex.exp (Complex.I * (t : ℂ) * n k.1))) :=
      hsumm_diff.subtype _
    have hnorm_compl : Summable (fun k : ((S : Set NzInt)ᶜ : Set NzInt) ↦ 2 * ‖c k.1‖) :=
      (hc.subtype _).mul_left 2
    have hle_norm :
        ‖∑' k : ((S : Set NzInt)ᶜ : Set NzInt),
            c k.1 * (Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k.1) -
              Complex.exp (Complex.I * (t : ℂ) * n k.1))‖ ≤
          ∑' k : ((S : Set NzInt)ᶜ : Set NzInt), 2 * ‖c k.1‖ := by
      refine (norm_tsum_le_tsum_norm hsumm_compl.norm).trans
        (Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_compl.norm hnorm_compl)
      rw [norm_mul]
      have h2 :
          ‖Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * n k.1) -
            Complex.exp (Complex.I * (t : ℂ) * n k.1)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [show Complex.I * ((t + h : ℝ) : ℂ) * (n k.1 : ℂ) =
          Complex.I * (((t + h) * n k.1 : ℝ) : ℂ) by push_cast; ring,
          show Complex.I * (t : ℂ) * (n k.1 : ℂ) =
          Complex.I * ((t * n k.1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]
        norm_num
      exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (mul_comm _ 2)
    have hbij :
        (∑' k : ((S : Set NzInt)ᶜ : Set NzInt), 2 * ‖c k.1‖) = sigma2 c N := by
      rw [sigma2_def, tsum_mul_left]
      congr 1
      let e : ((S : Set NzInt)ᶜ : Set NzInt) ≃ {k : ℤ // (N : ℤ) < |k|} :=
        { toFun := fun k ↦ ⟨k.1.1, by
            have hk_mem : k.1 ∉ S := k.2
            simp only [S, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_erase, Finset.mem_Icc, not_exists] at hk_mem
            by_contra hle
            push Not at hle
            exact hk_mem k.1.1 ⟨k.1.2, abs_le.mp hle⟩ (Subtype.ext rfl)⟩
          invFun := fun k ↦ ⟨⟨k.1, fun hk0 ↦ by
            have hk := k.2
            rw [hk0, abs_zero] at hk
            omega⟩, by
            simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_map, Finset.mem_attach,
              true_and, Subtype.exists, Finset.mem_erase, Finset.mem_Icc, not_exists]
            intro z hz hzk
            have hk := k.2
            have hz_eq : z = k.1 := congrArg Subtype.val hzk
            rw [hz_eq] at hz
            have hle : |k.1| ≤ (N : ℤ) := abs_le.mpr hz.2
            omega⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      exact e.tsum_eq (fun k ↦ ‖c k.1‖)
    exact hle_norm.trans_eq hbij

/-- **Repaired upper modulus-of-continuity bound**: for any `c` with `IsAbsSummableCoeff c`, any
frequency sequence `n : ℤ → ℤ`, and any `δ ≥ 0`,
`modCont (fourierSeries n c) δ ≤ sigmaBound c n δ`. -/
theorem modCont_fourierSeries_le_sigmaBound {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    (n : ℤ → ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    modCont (fourierSeries n c) δ ≤ sigmaBound c n δ := by
  rw [sigmaBound_def]
  refine le_ciInf fun N ↦ ?_
  rw [max_eq_right hδ]
  refine modCont_le_of_bdd hδ fun t h hh ↦ ?_
  exact (fourierSeries_sub_le_sigma_of_nat hc n N.1).trans <|
    add_le_add (mul_le_mul_of_nonneg_right hh (sigma1_nonneg c n N.1)) le_rfl

private lemma sigmaBound_nonneg (c : ℤ → ℂ) (n : ℤ → ℤ) (δ : ℝ) : 0 ≤ sigmaBound c n δ := by
  rw [sigmaBound_def]
  exact le_ciInf fun N ↦
    add_nonneg (mul_nonneg (le_max_left 0 δ) (sigma1_nonneg c n N.1)) (sigma2_nonneg c N.1)

/-- Right-sided vanishing of the upper bound: `sigmaBound c n δ → 0` as `δ → 0⁺` whenever
`IsAbsSummableCoeff c`. -/
theorem tendsto_sigmaBound_nhdsWithin_zero {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c) (n : ℤ → ℤ) :
    Filter.Tendsto (sigmaBound c n) (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcompl := tendsto_tsum_compl_atTop_zero (fun k : NzInt ↦ ‖c k‖)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1
    ((_root_.tendsto_order.1 hcompl).2 (ε / 4) (by positivity))
  let N₀ : ℕ := max 2 ((S.image (fun k : NzInt ↦ k.1.natAbs)).sup id)
  have hN₀ : 2 ≤ N₀ := le_max_left _ _
  have hS_sub : ∀ k : NzInt, (N₀ : ℤ) < |k.1| → k ∉ S := by
    intro k hk hkS
    have hle : k.1.natAbs ≤ (S.image (fun j : NzInt ↦ j.1.natAbs)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hkS)
    have hle' : (k.1.natAbs : ℤ) ≤ (N₀ : ℤ) := by exact_mod_cast hle.trans (le_max_right _ _)
    rw [← Int.abs_eq_natAbs] at hle'
    omega
  have hsig2 : sigma2 c N₀ ≤ ε / 2 := by
    rw [sigma2_def]
    let f : {k : ℤ // (N₀ : ℤ) < |k|} → {x : NzInt // x ∉ S} := fun k ↦
      ⟨⟨k.1, fun hk0 ↦ by have := k.2; rw [hk0, abs_zero] at this; omega⟩, hS_sub _ k.2⟩
    have hfinj : Function.Injective f := fun a b hab ↦
      Subtype.ext (congrArg (fun x ↦ x.1.1) hab)
    have htail :
        ∑' k : {k : ℤ // (N₀ : ℤ) < |k|}, ‖c k.1‖ ≤
          ∑' x : {x : NzInt // x ∉ S}, ‖c x.1.1‖ :=
      _root_.tsum_comp_le_tsum_of_inj (hc.subtype _) (fun _ ↦ norm_nonneg _) hfinj
    have hlt : ∑' x : {x : NzInt // x ∉ S}, ‖c x.1.1‖ < ε / 4 := hS S subset_rfl
    linarith
  let M : ℝ := max 1 (sigma1 c n N₀)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ε / (4 * M), by positivity, fun δ hδ0 hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sigmaBound_nonneg c n δ)]
  have hδ_lt : δ < ε / (4 * M) := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hδ0] at hδ_dist
  have hle_N₀ : sigmaBound c n δ ≤ max 0 δ * sigma1 c n N₀ + sigma2 c N₀ := by
    rw [sigmaBound_def]
    exact ciInf_le (bddBelow_sigmaBound c n δ) ⟨N₀, hN₀⟩
  rw [max_eq_right hδ0] at hle_N₀
  have hmul : δ * sigma1 c n N₀ ≤ δ * M :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0
  have hmul2 : δ * M < ε / 4 := by
    rw [← lt_div_iff₀ hM, div_div]
    exact hδ_lt
  linarith

/-! ### 6. Counterexamples for Source Discrepancies -/

/-- Counterexample showing that `‖c k‖ ≤ (4 * π)⁻¹ * modCont (fourierSeries n c) (π / n |k|)`
fails even for a single-mode trigonometric series with `n k = k` and `c 1 = 1` (the sharp constant
is `1 / 2`, not `(4 * π)⁻¹`). -/
theorem counterexample_coeff_constant :
    ∃ (n : ℤ → ℤ) (c : ℤ → ℂ),
      IsStrictFreqSeq n ∧ IsAbsSummableCoeff c ∧
      (4 * Real.pi)⁻¹ * modCont (fourierSeries n c) (Real.pi / (n |(1 : ℤ)| : ℝ)) < ‖c 1‖ := by
  let n : ℤ → ℤ := fun k ↦ k
  let c : ℤ → ℂ := fun k ↦ if k = 1 then 1 else 0
  refine ⟨n, c, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun k _ ↦ by dsimp [n]; omega, fun k _ ↦ by dsimp [n]; omega⟩
  · rw [isAbsSummableCoeff_def]
    refine summable_of_ne_finset_zero (s := {⟨1, by decide⟩}) fun k hk ↦ ?_
    have hk1 : k.1 ≠ 1 := fun h ↦ hk (Finset.mem_singleton.mpr (Subtype.ext h))
    simp [c, hk1]
  · have hf (t : ℝ) : fourierSeries n c t = Complex.exp (Complex.I * t) := by
      rw [fourierSeries_apply, tsum_eq_single (⟨1, by decide⟩ : NzInt)]
      · simp [n, c]
      · intro j hj
        have hj1 : j.1 ≠ 1 := fun h ↦ hj (Subtype.ext h)
        simp [c, hj1]
    have hmod_le : modCont (fourierSeries n c) (Real.pi / (n |(1 : ℤ)| : ℝ)) ≤ 2 := by
      refine modCont_le_of_bdd (by norm_num [n]; positivity) fun t h _ ↦ ?_
      rw [hf, hf]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]
      norm_num
    have hc1 : ‖c 1‖ = 1 := by simp [c]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h4pi : 2 * (4 * Real.pi)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    calc (4 * Real.pi)⁻¹ * modCont (fourierSeries n c) (Real.pi / (n |(1 : ℤ)| : ℝ))
        ≤ (4 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hmod_le (by positivity)
      _ = 2 * (4 * Real.pi)⁻¹ := by ring
      _ < 1 := h4pi
      _ = ‖c 1‖ := hc1.symm

/-- Counterexample showing that writing `n(|k|)` instead of `|n(k)|` in the coefficient lower
bound fails for asymmetric strict frequency sequences even with the repaired constant `1 / 2`:
take `n(k) = k + 99` for `k ≥ 1`, `n(k) = k` for `k ≤ -1`, and `c(-1) = 1` (else `0`). Then
`modCont f (π / n |-1|) = modCont f (π / 100) ≤ π / 100`, so `(1 / 2) * modCont < 1 = ‖c (-1)‖`. -/
theorem counterexample_coeff_asymmetric :
    ∃ (n : ℤ → ℤ) (c : ℤ → ℂ),
      IsStrictFreqSeq n ∧ IsAbsSummableCoeff c ∧
      (1 / 2 : ℝ) * modCont (fourierSeries n c) (Real.pi / (n |(-1 : ℤ)| : ℝ)) < ‖c (-1)‖ ∧
      (4 * Real.pi)⁻¹ * modCont (fourierSeries n c) (Real.pi / (n |(-1 : ℤ)| : ℝ)) < ‖c (-1)‖ := by
  let n : ℤ → ℤ := fun k ↦ if 1 ≤ k then k + 99 else k
  let c : ℤ → ℂ := fun k ↦ if k = -1 then 1 else 0
  refine ⟨n, c, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [n, hk, ↓reduceIte, show (1 : ℤ) ≤ k + 1 by omega]; omega
    · simp only [n, show ¬(1 : ℤ) ≤ k - 1 by omega, show ¬(1 : ℤ) ≤ k by omega, ↓reduceIte]; omega
  · rw [isAbsSummableCoeff_def]
    refine summable_of_ne_finset_zero (s := {⟨-1, by decide⟩}) fun k hk ↦ ?_
    have hk1 : k.1 ≠ -1 := fun h ↦ hk (Finset.mem_singleton.mpr (Subtype.ext h))
    simp [c, hk1]
  · have hf (t : ℝ) : fourierSeries n c t = Complex.exp (-Complex.I * t) := by
      rw [fourierSeries_apply, tsum_eq_single (⟨-1, by decide⟩ : NzInt)]
      · simp [n, c]
      · intro j hj
        have hj1 : j.1 ≠ -1 := fun h ↦ hj (Subtype.ext h)
        simp [c, hj1]
    have hn_abs : (n |(-1 : ℤ)| : ℝ) = 100 := by norm_num [n]
    have hmod_le :
        modCont (fourierSeries n c) (Real.pi / (n |(-1 : ℤ)| : ℝ)) ≤ Real.pi / 100 := by
      rw [hn_abs]
      refine modCont_le_of_bdd (by positivity) fun t h hh ↦ ?_
      rw [hf, hf]
      have hfac : Complex.exp (-Complex.I * ↑(t + h)) - Complex.exp (-Complex.I * ↑t) =
          Complex.exp (-Complex.I * ↑t) * (Complex.exp (Complex.I * ((-h : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [hfac, norm_mul,
        show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
      exact ((Real.norm_exp_I_mul_ofReal_sub_one_le (x := -h)).trans_eq (by
        rw [Real.norm_eq_abs, abs_neg])).trans hh
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hc1 : ‖c (-1)‖ = 1 := by simp [c]
    have hmul : (4 * Real.pi)⁻¹ * (Real.pi / 100) = 1 / 400 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    have hle : (4 * Real.pi)⁻¹ * modCont (fourierSeries n c) (Real.pi / (n |(-1 : ℤ)| : ℝ)) ≤
        1 / 400 := by
      calc (4 * Real.pi)⁻¹ * modCont (fourierSeries n c) (Real.pi / (n |(-1 : ℤ)| : ℝ))
          ≤ (4 * Real.pi)⁻¹ * (Real.pi / 100) := mul_le_mul_of_nonneg_left hmod_le (by positivity)
        _ = 1 / 400 := hmul
    exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that allowing `n(1) = 0` under `IsAdmFreqSeq` (which permits
`n(1) ≥ 0`) makes `π / n(1)` undefined and makes the coefficient lower bound fail for every step
`δ : ℝ`: `fourierSeries n c` is constant `1`, so `modCont (fourierSeries n c) δ = 0 < ‖c 1‖ = 1`.
-/
theorem counterexample_coeff_zero_freq :
    ∃ (n : ℤ → ℤ) (c : ℤ → ℂ),
      IsAdmFreqSeq n ∧ IsAbsSummableCoeff c ∧ n 1 = 0 ∧
      ∀ δ : ℝ, (1 / 2 : ℝ) * modCont (fourierSeries n c) δ < ‖c 1‖ ∧
        (4 * Real.pi)⁻¹ * modCont (fourierSeries n c) δ < ‖c 1‖ := by
  let n : ℤ → ℤ := fun k ↦ if 1 ≤ k then k - 1 else k
  let c : ℤ → ℂ := fun k ↦ if k = 1 then 1 else 0
  refine ⟨n, c, ?_, ?_, by simp [n], fun δ ↦ ?_⟩
  · refine ⟨by decide, by decide, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [n, hk, ↓reduceIte, show (1 : ℤ) ≤ k + 1 by omega]; omega
    · simp only [n, show ¬(1 : ℤ) ≤ k - 1 by omega, show ¬(1 : ℤ) ≤ k by omega, ↓reduceIte]; omega
  · rw [isAbsSummableCoeff_def]
    refine summable_of_ne_finset_zero (s := {⟨1, by decide⟩}) fun k hk ↦ ?_
    have hk1 : k.1 ≠ 1 := fun h ↦ hk (Finset.mem_singleton.mpr (Subtype.ext h))
    simp [c, hk1]
  · have hf : fourierSeries n c = fun _ : ℝ ↦ (1 : ℂ) := by
      ext t
      rw [fourierSeries_apply, tsum_eq_single (⟨1, by decide⟩ : NzInt)]
      · simp [n, c]
      · intro j hj
        have hj1 : j.1 ≠ 1 := fun h ↦ hj (Subtype.ext h)
        simp [c, hj1]
    rw [hf, modCont_const, mul_zero, mul_zero]
    simp [c]

/-- Counterexample showing that Fourier coefficient inversion
`c(k) = (2π)⁻¹ ∫_{-π}^π exp(-i t n(k)) f(t) dt` fails under `IsAdmFreqSeq` without injectivity on
`{k | k ≠ 0}`: taking `n(1) = 0, n(-1) = 0`, `c(1) = 1`, `c(-1) = -1` (else `0`) yields
`fourierSeries n c ≡ 0`, so the integral is `0` while `c 1 = 1`. -/
theorem counterexample_fourierInversion_noninj :
    ∃ (n : ℤ → ℤ) (c : ℤ → ℂ),
      IsAdmFreqSeq n ∧ IsAbsSummableCoeff c ∧
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * t * n 1) * fourierSeries n c t ≠ c 1 := by
  let n : ℤ → ℤ := fun k ↦ if 1 ≤ k then k - 1 else k + 1
  let c : ℤ → ℂ := fun k ↦ if k = 1 then 1 else if k = -1 then -1 else 0
  refine ⟨n, c, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [n, hk, ↓reduceIte, show (1 : ℤ) ≤ k + 1 by omega]; omega
    · simp only [n, show ¬(1 : ℤ) ≤ k - 1 by omega, show ¬(1 : ℤ) ≤ k by omega, ↓reduceIte]; omega
  · rw [isAbsSummableCoeff_def]
    refine summable_of_ne_finset_zero (s := {⟨1, by decide⟩, ⟨-1, by decide⟩}) fun k hk ↦ ?_
    have hk1 : k.1 ≠ 1 := fun h ↦ hk (by simp [Subtype.ext_iff, h])
    have hk2 : k.1 ≠ -1 := fun h ↦ hk (by simp [Subtype.ext_iff, h])
    simp [c, hk1, hk2]
  · have hf : fourierSeries n c = fun _ : ℝ ↦ (0 : ℂ) := by
      ext t
      rw [fourierSeries_apply]
      have hsupp : ∑' k : NzInt, c k * Complex.exp (Complex.I * t * n k) =
          ∑ k ∈ ({⟨1, by decide⟩, ⟨-1, by decide⟩} : Finset NzInt),
            c k * Complex.exp (Complex.I * t * n k) := by
        refine tsum_eq_sum fun k hk ↦ ?_
        have hk1 : k.1 ≠ 1 := fun h ↦ hk (by simp [Subtype.ext_iff, h])
        have hk2 : k.1 ≠ -1 := fun h ↦ hk (by simp [Subtype.ext_iff, h])
        simp [c, hk1, hk2]
      rw [hsupp, Finset.sum_pair (by decide)]
      simp [n, c]
    rw [hf]
    simp [c]

/-- Un-repaired `Σ₁` using `|n(|k|)|` instead of `|n(k)|`. -/
def sigma1WithPaperAbs (c : ℤ → ℂ) (n : ℤ → ℤ) (N : ℕ) : ℝ :=
  l1NormCoeff c * ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, |(k : ℝ)| * |(n |k| : ℝ)|

/-- Un-repaired `Σ[c, n](δ)` using `sigma1WithPaperAbs`. -/
def sigmaBoundWithPaperAbs (c : ℤ → ℂ) (n : ℤ → ℤ) (δ : ℝ) : ℝ :=
  ⨅ N : {N : ℕ // 2 ≤ N}, (max 0 δ * sigma1WithPaperAbs c n N + sigma2 c N)

/-- Counterexample showing that using `|n(|k|)|` in `sigma1` fails for asymmetric strict frequency
sequences: take `n(k) = k` for `k ≥ 1`, `n(-1) = -100`, `n(k) = k - 99` for `k ≤ -2`, and
`c(-1) = 1` (else `0`). At `δ = π / 100`, `modCont (fourierSeries n c) (π / 100) = 2`, whereas
`Σ₁` with `|n(|k|)|` at `N = 2` is `10` and `Σ₂(2) = 0`, giving
`sigmaBoundWithPaperAbs c n (π / 100) ≤ (π / 100) * 10 < 2`. -/
theorem counterexample_sigmaBound_asymmetric :
    ∃ (n : ℤ → ℤ) (c : ℤ → ℂ),
      IsStrictFreqSeq n ∧ IsAbsSummableCoeff c ∧
      sigmaBoundWithPaperAbs c n (Real.pi / 100) < modCont (fourierSeries n c) (Real.pi / 100) := by
  let n : ℤ → ℤ := fun k ↦ if 1 ≤ k then k else k - 99
  let c : ℤ → ℂ := fun k ↦ if k = -1 then 1 else 0
  refine ⟨n, c, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [n, hk, ↓reduceIte, show (1 : ℤ) ≤ k + 1 by omega]; omega
    · simp only [n, show ¬(1 : ℤ) ≤ k - 1 by omega, show ¬(1 : ℤ) ≤ k by omega, ↓reduceIte]; omega
  · rw [isAbsSummableCoeff_def]
    refine summable_of_ne_finset_zero (s := {⟨-1, by decide⟩}) fun k hk ↦ ?_
    have hk1 : k.1 ≠ -1 := fun h ↦ hk (Finset.mem_singleton.mpr (Subtype.ext h))
    simp [c, hk1]
  · have hf (t : ℝ) : fourierSeries n c t = Complex.exp (-100 * Complex.I * t) := by
      rw [fourierSeries_apply, tsum_eq_single (⟨-1, by decide⟩ : NzInt)]
      · simp [n, c]
        congr 1
        ring
      · intro j hj
        have hj1 : j.1 ≠ -1 := fun h ↦ hj (Subtype.ext h)
        simp [c, hj1]
    have hmod_ge : 2 ≤ modCont (fourierSeries n c) (Real.pi / 100) := by
      have hbound := norm_sub_le_modCont (f := fourierSeries n c)
        (isBounded_range_of_periodic_continuous (periodic_fourierSeries n c)
          (continuous_fourierSeries (by
            rw [isAbsSummableCoeff_def]
            refine summable_of_ne_finset_zero (s := {⟨-1, by decide⟩}) fun k hk ↦ ?_
            have hk1 : k.1 ≠ -1 := fun h ↦ hk (Finset.mem_singleton.mpr (Subtype.ext h))
            simp [c, hk1]) n))
        (by positivity : 0 ≤ Real.pi / 100) (t := 0) (h := Real.pi / 100)
        (by rw [abs_of_pos (by positivity)])
      have hval : ‖fourierSeries n c (0 + Real.pi / 100) - fourierSeries n c 0‖ = 2 := by
        rw [hf, hf, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have hexp : Complex.exp (-100 * Complex.I * ↑(Real.pi / 100)) = -1 := by
          rw [show -100 * Complex.I * ((Real.pi / 100 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hexp]
        norm_num
      linarith
    have hb : BddBelow (Set.range (fun N : {N : ℕ // 2 ≤ N} ↦
        max 0 (Real.pi / 100) * sigma1WithPaperAbs c n N.1 + sigma2 c N.1)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨N, rfl⟩
      refine add_nonneg (mul_nonneg (le_max_left _ _) ?_) (sigma2_nonneg c N.1)
      exact mul_nonneg (l1NormCoeff_nonneg c)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hle_N2 : sigmaBoundWithPaperAbs c n (Real.pi / 100) ≤
        max 0 (Real.pi / 100) * sigma1WithPaperAbs c n 2 + sigma2 c 2 :=
      ciInf_le hb ⟨2, le_rfl⟩
    have hl1 : l1NormCoeff c = 1 := by
      rw [l1NormCoeff_def, tsum_eq_single (⟨-1, by decide⟩ : NzInt)]
      · simp [c]
      · intro j hj
        have hj1 : j.1 ≠ -1 := fun h ↦ hj (Subtype.ext h)
        simp [c, hj1]
    have hsig1 : sigma1WithPaperAbs c n 2 = 10 := by
      rw [sigma1WithPaperAbs, hl1, one_mul]
      rw [show (Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).erase 0 = {-2, -1, 1, 2} by decide]
      norm_num [n]
    have hsig2 : sigma2 c 2 = 0 := by
      rw [sigma2_def, mul_eq_zero]
      right
      have hzero : ∀ k : {k : ℤ // ((2 : ℕ) : ℤ) < |k|}, c k = 0 := by
        intro k
        have hk2 := k.2
        have hk1 : k.1 ≠ -1 := by
          intro h
          rw [h] at hk2
          norm_num at hk2
        simp [c, hk1]
      simp only [hzero, norm_zero, tsum_zero]
    rw [max_eq_right (by positivity : 0 ≤ Real.pi / 100), hsig1, hsig2, add_zero] at hle_N2
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith

end Papers.arxiv_2110_01998
