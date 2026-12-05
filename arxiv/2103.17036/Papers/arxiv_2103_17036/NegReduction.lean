module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.Equivalence

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction

/-!
# Gauss Reduction for Negative Determinants (`arXiv:2103.17036v1`, Section 1.2)

This module formalizes Section 1.2 of Celis and Almeida on reduction of binary quadratic forms of
negative determinant `-D < 0`: the bridge between `IsNegReduced` and
`TauCeti.BinaryQuadraticForm.IsLagrangeReduced`, coefficient bounds (`3 a² ≤ 4 D`, `3 b² ≤ D`),
Gauss's contiguous reduction step `negReduceStep` and existence of reduced forms, the worked
reduction of `(304, 217, 155)`, the two enumeration methods and finite reduced-form set
`negReducedForms D`, the 12 reduced forms of determinant `-85`, and their reduction to 8 proper
equivalence class representatives via `TauCeti.BinaryQuadraticForm.orbit_mk_injOn_isReducedForm`.

## Main declarations

* `Papers.arxiv_2103_17036.isNegReduced_iff_isLagrangeReduced`: equivalence with
  `TauCeti.BinaryQuadraticForm.IsLagrangeReduced` on negative-determinant Gauss forms.
* `Papers.arxiv_2103_17036.negReduced_sq_a_le`, `Papers.arxiv_2103_17036.negReduced_sq_b_le`,
  `Papers.arxiv_2103_17036.negReduced_abs_a_le_sqrt`: bounds `3 a² ≤ 4 D` and `3 b² ≤ D`.
* `Papers.arxiv_2103_17036.negReduceStep` and
  `Papers.arxiv_2103_17036.exists_isNegReduced_isProperlyEquiv`: Gauss's contiguous step and
  Theorem 1.6 (`main.tex:273-291`).
* `Papers.arxiv_2103_17036.ex12_isProperlyEquiv`: Example 1.2 reduction chain from
  `(304, 217, 155)` to `(5, -2, 7)` (`main.tex:294-333`).
* `Papers.arxiv_2103_17036.isNegReduced_method1_iff`,
  `Papers.arxiv_2103_17036.isNegReduced_method2_iff`, and
  `Papers.arxiv_2103_17036.negReducedForms`: Methods 1 and 2 (`main.tex:335-345`).
* `Papers.arxiv_2103_17036.ex13Forms`,
  `Papers.arxiv_2103_17036.existsUnique_of_negReduced_transversal`,
  `Papers.arxiv_2103_17036.exists_negReduced_transversal`,
  `Papers.arxiv_2103_17036.ex13ClassReps`, and
  `Papers.arxiv_2103_17036.existsUnique_rep_neg85`: Example 1.3 and Observation 6
  (`main.tex:346-433`).

## Source correspondence

* `main.tex` (`arXiv:2103.17036v1`), lines 269–433.

## Source notes

* Def. 1.7 (`main.tex:270`) and the proof of Thm. 1.6 (`main.tex:291`) state strict inequalities
  and omit absolute values; `gaussForm 2 1 2` (determinant `-3`) and `gaussForm 10 5 11`
  (determinant `-85`) achieve equality `2 * |b| = |a|` and `3 * a² = 4 * D`, and
  `gaussForm (-1) 0 (-85)` is negative-definite with `a < 0`.
* Thm. 1.6 (`main.tex:279-291`) writes `a₂ < a₁` without absolute values, which must be read as
  `|a₂| < |a₁|` for negative-definite forms.
* Ex. 1.3 (`main.tex:355`) refers to numbers modulo `-85` that are quadratic residues rather than
  integers `a` for which `-85` is a quadratic residue modulo `a`, and (`main.tex:360, 362`)
  misprints `a = 1` instead of `a = 2`.
* Ex. 1.3 and Obs. 6 (`main.tex:372, 378, 414, 426, 430`) omit commas in `(-2,-1-43)` and
  `(-2,1-43)`.
-/

public section

namespace Papers.arxiv_2103_17036

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Def. 1.7, TauCeti bridge, and coefficient bounds -/

/-- A negative-determinant Gauss form is Gauss-reduced for negative determinants iff it has
negative determinant and is Lagrange reduced (`|f.b| ≤ |f.a| ≤ |f.c|`). -/
theorem isNegReduced_iff_isLagrangeReduced {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    IsNegReduced f ↔ gaussDet f < 0 ∧ f.IsLagrangeReduced := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  rw [isNegReduced_iff, isLagrangeReduced_iff, hb, hgb, abs_mul, abs_two]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf, h⟩⟩

/-- For a reduced form of negative determinant, `f.a` and `f.c` have the same nonzero sign. -/
theorem negReduced_a_mul_c_pos {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    0 < f.a * f.c := by
  have hdet := (isNegReduced_iff.mp hred).2.1
  rw [gaussDet_def] at hdet
  nlinarith [sq_nonneg (gaussB f)]

/-- A reduced form of negative determinant has nonzero leading coefficient. -/
theorem negReduced_a_ne_zero {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    f.a ≠ 0 :=
  left_ne_zero_of_mul (negReduced_a_mul_c_pos hred).ne'

/-- A reduced form of negative determinant has nonzero trailing coefficient. -/
theorem negReduced_c_ne_zero {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    f.c ≠ 0 :=
  right_ne_zero_of_mul (negReduced_a_mul_c_pos hred).ne'

/-- Every negative-determinant reduced form satisfies `3 * f.a ^ 2 ≤ 4 * (-gaussDet f)`. -/
theorem negReduced_sq_a_le {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    3 * f.a ^ 2 ≤ 4 * (-gaussDet f) := by
  obtain ⟨_, _, hb, hac⟩ := isNegReduced_iff.mp hred
  have hpos := negReduced_a_mul_c_pos hred
  have ha2_le : f.a ^ 2 ≤ f.a * f.c := by
    have hmul : |f.a| * |f.a| ≤ |f.a| * |f.c| := mul_le_mul_of_nonneg_left hac (abs_nonneg f.a)
    rw [abs_mul_abs_self, ← abs_mul, abs_of_pos hpos, ← sq] at hmul
    exact hmul
  have hb2_le : 4 * (gaussB f) ^ 2 ≤ f.a ^ 2 := by
    have hsq : (2 * |gaussB f|) ^ 2 ≤ |f.a| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    linarith
  rw [gaussDet_def]
  linarith

/-- Every negative-determinant reduced form satisfies `|f.a| ≤ √(4 * (-gaussDet f) / 3)`. -/
theorem negReduced_abs_a_le_sqrt {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    (|f.a| : ℝ) ≤ Real.sqrt (4 * (-gaussDet f : ℝ) / 3) := by
  have hsq : (|f.a| : ℝ) ^ 2 ≤ 4 * (-gaussDet f : ℝ) / 3 := by
    have hle : (3 : ℝ) * (f.a : ℝ) ^ 2 ≤ 4 * (-gaussDet f : ℝ) := by
      exact_mod_cast negReduced_sq_a_le hred
    rw [sq_abs]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Every negative-determinant reduced form satisfies `3 * (gaussB f) ^ 2 ≤ -gaussDet f`. -/
theorem negReduced_sq_b_le {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    3 * (gaussB f) ^ 2 ≤ -gaussDet f := by
  have hb := (isNegReduced_iff.mp hred).2.2.1
  have hsq_b : 4 * (gaussB f) ^ 2 ≤ f.a ^ 2 := by
    have hsq : (2 * |gaussB f|) ^ 2 ≤ |f.a| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    linarith
  have ha := negReduced_sq_a_le hred
  linarith

/-- Every negative-determinant reduced form satisfies `|gaussB f| ≤ √((-gaussDet f) / 3)`. -/
theorem negReduced_abs_b_le_sqrt {f : BinaryQuadraticForm ℤ} (hred : IsNegReduced f) :
    (|gaussB f| : ℝ) ≤ Real.sqrt ((-gaussDet f : ℝ) / 3) := by
  have hsq : (|gaussB f| : ℝ) ^ 2 ≤ (-gaussDet f : ℝ) / 3 := by
    have hle : (3 : ℝ) * (gaussB f : ℝ) ^ 2 ≤ (-gaussDet f : ℝ) := by
      exact_mod_cast negReduced_sq_b_le hred
    rw [sq_abs]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Statement-refinement witness: `gaussForm 2 1 2` of determinant `-3` is reduced and
attains equality `3 * a² = 4 * (-gaussDet)` and `2 * |b| = |a| = |c|`. -/
theorem isNegReduced_mk_two_one_two :
    IsNegReduced (gaussForm 2 1 2) ∧ gaussDet (gaussForm 2 1 2) = -3 ∧
      3 * (gaussForm 2 1 2).a ^ 2 = 4 * (-gaussDet (gaussForm 2 1 2)) ∧
      2 * |gaussB (gaussForm 2 1 2)| = |(gaussForm 2 1 2).a| := by
  simp [isNegReduced_iff]

/-- Statement-refinement witness: `gaussForm 10 5 11` of determinant `-85` is reduced and
attains equality `2 * |b| = |a|`. -/
theorem isNegReduced_mk_ten_five_eleven :
    IsNegReduced (gaussForm 10 5 11) ∧ gaussDet (gaussForm 10 5 11) = -85 ∧
      2 * |gaussB (gaussForm 10 5 11)| = |(gaussForm 10 5 11).a| := by
  simp [isNegReduced_iff]

/-- Statement-refinement witness: `gaussForm (-1) 0 (-85)` of determinant `-85` is
negative-definite (`a < 0`) and satisfies `IsNegReduced`. -/
theorem isNegReduced_mk_neg_one_zero_neg_eightyfive :
    IsNegReduced (gaussForm (-1) 0 (-85)) ∧ (gaussForm (-1) 0 (-85)).a < 0 := by
  simp [isNegReduced_iff]

/-! ### Gauss reduction step and existence of reduced forms -/

/-- One step of Gauss's contiguous reduction for negative-determinant forms: `(a, b, c)` maps to
`(c, b', (b'² - det) / c)`, where `b'` is the absolutely least residue of `-b` modulo `|c|`. -/
def negReduceStep (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  gaussForm f.c ((-gaussB f).bmod f.c.natAbs)
    ((((-gaussB f).bmod f.c.natAbs) ^ 2 - gaussDet f) / f.c)

/-- Definitional formula for `negReduceStep`. -/
theorem negReduceStep_def (f : BinaryQuadraticForm ℤ) :
    negReduceStep f =
      gaussForm f.c ((-gaussB f).bmod f.c.natAbs)
        ((((-gaussB f).bmod f.c.natAbs) ^ 2 - gaussDet f) / f.c) := by
  rfl

/-- Leading coefficient of `negReduceStep f`. -/
@[simp]
theorem negReduceStep_a (f : BinaryQuadraticForm ℤ) : (negReduceStep f).a = f.c := by
  simp [negReduceStep_def]

/-- Halved middle coefficient of `negReduceStep f`. -/
@[simp]
theorem negReduceStep_b (f : BinaryQuadraticForm ℤ) :
    gaussB (negReduceStep f) = (-gaussB f).bmod f.c.natAbs := by
  simp [negReduceStep_def]

/-- Trailing coefficient of `negReduceStep f`. -/
@[simp]
theorem negReduceStep_c (f : BinaryQuadraticForm ℤ) :
    (negReduceStep f).c = (((-gaussB f).bmod f.c.natAbs) ^ 2 - gaussDet f) / f.c := by
  simp [negReduceStep_def]

/-- `negReduceStep f` is always a Gauss form. -/
@[simp]
theorem isGaussForm_negReduceStep (f : BinaryQuadraticForm ℤ) :
    IsGaussForm (negReduceStep f) := by
  rw [negReduceStep_def]
  exact isGaussForm_gaussForm _ _ _

/-- The halved middle coefficient of `negReduceStep f` satisfies `2 * |b'| ≤ |f.c|` whenever
`f.c ≠ 0`. -/
theorem two_mul_abs_gaussB_negReduceStep_le {f : BinaryQuadraticForm ℤ} (hc : f.c ≠ 0) :
    2 * |gaussB (negReduceStep f)| ≤ |f.c| := by
  have hm : 0 < f.c.natAbs := Int.natAbs_pos.mpr hc
  have h1 := Int.le_bmod (x := -gaussB f) hm
  have h2 := Int.bmod_lt (x := -gaussB f) hm
  rw [negReduceStep_b, Int.abs_eq_natAbs f.c]
  rcases abs_choice ((-gaussB f).bmod f.c.natAbs) with h | h <;> rw [h] <;> omega

/-- For `f.c ≠ 0`, `negReduceStep f` arises from `f` via `(ModularGroup.T ^ k * ModularGroup.S)`
for `k = (-gaussB f - (-gaussB f).bmod f.c.natAbs) / f.c`. -/
theorem negReduceStep_eq_smul {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hc : f.c ≠ 0) :
    negReduceStep f =
      (ModularGroup.T ^ ((-gaussB f - (-gaussB f).bmod f.c.natAbs) / f.c) *
        ModularGroup.S) • f := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  set b' := (-b).bmod f.c.natAbs
  set k := (-b - b') / f.c
  have hdvd_nat : (f.c.natAbs : ℤ) ∣ -b - b' := Int.dvd_self_sub_bmod
  have hdvd : f.c ∣ -b - b' := dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) hdvd_nat
  have hck : f.c * k = -b - b' := Int.mul_ediv_cancel' hdvd
  have hdiv : (b' ^ 2 - gaussDet f) / f.c = f.a + 2 * b * k + f.c * k ^ 2 := by
    have hmul : f.c * (f.a + 2 * b * k + f.c * k ^ 2) = b' ^ 2 - gaussDet f := by
      have hb' : b' = -b - f.c * k := by linarith
      rw [gaussDet_def, hgb, hb']
      ring
    rw [← hmul, Int.mul_ediv_cancel_left _ hc]
  rw [negReduceStep_def, hgb, hdiv, mul_smul, S_smul, T_zpow_smul, gaussForm_def]
  ext
  · rfl
  · simp only [hb]
    linarith [hck]
  · simp only [hb]
    ring

/-- When `f.c ≠ 0`, `negReduceStep f` preserves the Gauss determinant. -/
theorem gaussDet_negReduceStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hc : f.c ≠ 0) :
    gaussDet (negReduceStep f) = gaussDet f := by
  have hsmul := negReduceStep_eq_smul hf hc
  have h4 : 4 * gaussDet (negReduceStep f) = 4 * gaussDet f := by
    rw [four_mul_gaussDet_eq_discrim (isGaussForm_negReduceStep f), hsmul, discrim_smul,
      four_mul_gaussDet_eq_discrim hf]
  omega

/-- When `f.c ≠ 0`, `negReduceStep f` is contiguous on the right to `f`. -/
theorem isContiguous_negReduceStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hc : f.c ≠ 0) : IsContiguous f (negReduceStep f) := by
  rw [isContiguous_iff]
  refine ⟨hf, isGaussForm_negReduceStep f, (gaussDet_negReduceStep hf hc).symm,
    (negReduceStep_a f).symm, ?_⟩
  rw [negReduceStep_b, Int.modEq_iff_dvd]
  have hdvd_nat : (f.c.natAbs : ℤ) ∣ -gaussB f - (-gaussB f).bmod f.c.natAbs :=
    Int.dvd_self_sub_bmod
  have hdvd : f.c ∣ -gaussB f - (-gaussB f).bmod f.c.natAbs :=
    dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) hdvd_nat
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, by linarith⟩

/-- When `f.c ≠ 0`, `negReduceStep f` is properly equivalent to `f`. -/
theorem isProperlyEquiv_negReduceStep {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hc : f.c ≠ 0) : IsProperlyEquiv f (negReduceStep f) :=
  (isContiguous_negReduceStep hf hc).isProperlyEquiv hf (isGaussForm_negReduceStep f) hc

private theorem exists_isNegReduced_aux :
    ∀ n : ℕ, ∀ f : BinaryQuadraticForm ℤ,
      f.c.natAbs = n → IsGaussForm f → gaussDet f < 0 →
      ∃ g, IsGaussForm g ∧ IsNegReduced g ∧ IsProperlyEquiv f g := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hn hf hdet
    have hc : f.c ≠ 0 := by
      intro hc0
      rw [gaussDet_def, hc0, mul_zero, sub_zero] at hdet
      linarith [sq_nonneg (gaussB f)]
    let f₁ := negReduceStep f
    have hf₁ : IsGaussForm f₁ := isGaussForm_negReduceStep f
    have hdet₁ : gaussDet f₁ = gaussDet f := gaussDet_negReduceStep hf hc
    have heq₁ : IsProperlyEquiv f f₁ := isProperlyEquiv_negReduceStep hf hc
    have hb₁ : 2 * |gaussB f₁| ≤ |f₁.a| := by
      simpa [f₁] using two_mul_abs_gaussB_negReduceStep_le hc
    by_cases hstop : |f₁.a| ≤ |f₁.c|
    · exact ⟨f₁, hf₁, isNegReduced_iff.mpr ⟨hf₁, hdet₁.symm ▸ hdet, hb₁, hstop⟩, heq₁⟩
    · have hlt : f₁.c.natAbs < n := by
        rw [← hn, ← negReduceStep_a f, ← Int.ofNat_lt, ← Int.abs_eq_natAbs,
          ← Int.abs_eq_natAbs]
        exact not_le.mp hstop
      obtain ⟨g, hg, hred, heq₂⟩ := ih f₁.c.natAbs hlt f₁ rfl hf₁ (hdet₁.symm ▸ hdet)
      exact ⟨g, hg, hred, heq₁.trans heq₂⟩

/-- Every Gauss form of negative determinant is properly equivalent to a reduced Gauss form,
proved via iterated `negReduceStep` descent. -/
theorem exists_isNegReduced_isProperlyEquiv {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f < 0) :
    ∃ g, IsGaussForm g ∧ IsNegReduced g ∧ IsProperlyEquiv f g :=
  exists_isNegReduced_aux f.c.natAbs f rfl hf hdet

/-- Bridge proof of existence of a reduced representative via
`TauCeti.BinaryQuadraticForm.exists_smul_isLagrangeReduced`. -/
theorem exists_isNegReduced_via_lagrange {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f < 0) :
    ∃ g, IsGaussForm g ∧ IsNegReduced g ∧ IsProperlyEquiv f g := by
  have hdisc : f.discrim < 0 := by
    rw [← four_mul_gaussDet_eq_discrim hf]
    omega
  have hnsq : ¬ IsSquare f.discrim := by
    rintro ⟨k, hk⟩
    have : 0 ≤ k * k := mul_self_nonneg k
    linarith
  obtain ⟨γ, hγ⟩ := exists_smul_isLagrangeReduced f hnsq
  have heq : IsProperlyEquiv f (γ • f) :=
    (isProperlyEquiv_iff_exists_specialLinearGroup hf hdet.ne).mpr ⟨γ, rfl⟩
  have hg : IsGaussForm (γ • f) := by
    have hsub : γ • f = substForm (γ⁻¹ : SL(2, ℤ)) f := by
      rw [substForm_coe_specialLinearGroup, inv_inv]
    rw [hsub]
    exact isGaussForm_substForm _ hf
  have hdet_g : gaussDet (γ • f) = gaussDet f := by
    have h4 : 4 * gaussDet (γ • f) = 4 * gaussDet f := by
      rw [four_mul_gaussDet_eq_discrim hg, discrim_smul, four_mul_gaussDet_eq_discrim hf]
    omega
  exact ⟨γ • f, hg, (isNegReduced_iff_isLagrangeReduced hg).mpr ⟨hdet_g.symm ▸ hdet, hγ⟩, heq⟩

/-! ### Worked reduction example -/

private theorem ex12_step1 :
    negReduceStep (gaussForm 304 217 155) = gaussForm 155 (-62) 25 := by
  rw [negReduceStep_def, gaussForm_c, gaussB_gaussForm, gaussDet_gaussForm, gaussForm_inj]
  exact ⟨rfl, by decide, by decide⟩

private theorem ex12_step2 :
    negReduceStep (gaussForm 155 (-62) 25) = gaussForm 25 12 7 := by
  rw [negReduceStep_def, gaussForm_c, gaussB_gaussForm, gaussDet_gaussForm, gaussForm_inj]
  exact ⟨rfl, by decide, by decide⟩

private theorem ex12_step3 :
    negReduceStep (gaussForm 25 12 7) = gaussForm 7 2 5 := by
  rw [negReduceStep_def, gaussForm_c, gaussB_gaussForm, gaussDet_gaussForm, gaussForm_inj]
  exact ⟨rfl, by decide, by decide⟩

private theorem ex12_step4 :
    negReduceStep (gaussForm 7 2 5) = gaussForm 5 (-2) 7 := by
  rw [negReduceStep_def, gaussForm_c, gaussB_gaussForm, gaussDet_gaussForm, gaussForm_inj]
  exact ⟨rfl, by decide, by decide⟩

/-- Explicit step-by-step reduction chain for `(304, 217, 155)` of determinant `-31`, showing each
adjacent pair is contiguous and properly equivalent and the terminal form `(5, -2, 7)` is reduced.
-/
theorem ex12_chain :
    IsContiguous (gaussForm 304 217 155) (gaussForm 155 (-62) 25) ∧
      IsContiguous (gaussForm 155 (-62) 25) (gaussForm 25 12 7) ∧
      IsContiguous (gaussForm 25 12 7) (gaussForm 7 2 5) ∧
      IsContiguous (gaussForm 7 2 5) (gaussForm 5 (-2) 7) ∧
      IsProperlyEquiv (gaussForm 304 217 155) (gaussForm 155 (-62) 25) ∧
      IsProperlyEquiv (gaussForm 155 (-62) 25) (gaussForm 25 12 7) ∧
      IsProperlyEquiv (gaussForm 25 12 7) (gaussForm 7 2 5) ∧
      IsProperlyEquiv (gaussForm 7 2 5) (gaussForm 5 (-2) 7) ∧
      IsNegReduced (gaussForm 5 (-2) 7) := by
  have hc1 := ex12_step1 ▸
    isContiguous_negReduceStep (isGaussForm_gaussForm 304 217 155) (by simp)
  have hc2 := ex12_step2 ▸
    isContiguous_negReduceStep (isGaussForm_gaussForm 155 (-62) 25) (by simp)
  have hc3 := ex12_step3 ▸
    isContiguous_negReduceStep (isGaussForm_gaussForm 25 12 7) (by simp)
  have hc4 := ex12_step4 ▸
    isContiguous_negReduceStep (isGaussForm_gaussForm 7 2 5) (by simp)
  have he1 := ex12_step1 ▸
    isProperlyEquiv_negReduceStep (isGaussForm_gaussForm 304 217 155) (by simp)
  have he2 := ex12_step2 ▸
    isProperlyEquiv_negReduceStep (isGaussForm_gaussForm 155 (-62) 25) (by simp)
  have he3 := ex12_step3 ▸
    isProperlyEquiv_negReduceStep (isGaussForm_gaussForm 25 12 7) (by simp)
  have he4 := ex12_step4 ▸
    isProperlyEquiv_negReduceStep (isGaussForm_gaussForm 7 2 5) (by simp)
  exact ⟨hc1, hc2, hc3, hc4, he1, he2, he3, he4, by simp [isNegReduced_iff]⟩

/-- `(304, 217, 155)` is properly equivalent to the reduced form `(5, -2, 7)`. -/
theorem ex12_isProperlyEquiv :
    IsProperlyEquiv (gaussForm 304 217 155) (gaussForm 5 (-2) 7) := by
  have h := ex12_chain
  exact h.2.2.2.2.1.trans (h.2.2.2.2.2.1.trans (h.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.1))

/-! ### Methods 1 and 2 and finite reduced-form set -/

/-- First enumeration method characterization: a form of determinant `-D < 0` is reduced iff
`f` is a Gauss form, `0 < D`, `3 a² ≤ 4 D`, `-D` is a quadratic residue modulo `a`, `2 |b| ≤ |a|`,
`a ∣ b² + D`, `c = (b² + D) / a`, and `|a| ≤ |c|`. -/
theorem isNegReduced_method1_iff {f : BinaryQuadraticForm ℤ} (D : ℤ) :
    gaussDet f = -D ∧ IsNegReduced f ↔
      IsGaussForm f ∧ 0 < D ∧ 3 * f.a ^ 2 ≤ 4 * D ∧ IsQuadRes f.a (-D) ∧
        2 * |gaussB f| ≤ |f.a| ∧ f.a ∣ gaussB f ^ 2 + D ∧
        f.c = (gaussB f ^ 2 + D) / f.a ∧ |f.a| ≤ |f.c| := by
  constructor
  · rintro ⟨hdet, hred⟩
    obtain ⟨hf, hdet_neg, hb, hac⟩ := isNegReduced_iff.mp hred
    have hD : 0 < D := by linarith
    have ha_ne : f.a ≠ 0 := negReduced_a_ne_zero hred
    have hmul : f.a * f.c = gaussB f ^ 2 + D := by
      rw [gaussDet_def] at hdet
      linarith
    refine ⟨hf, hD, ?_, ?_, hb, ⟨f.c, hmul.symm⟩, ?_, hac⟩
    · simpa [hdet] using negReduced_sq_a_le hred
    · rw [isQuadRes_iff]
      refine ⟨gaussB f, ?_⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨-f.c, by linarith⟩
    · rw [← hmul, Int.mul_ediv_cancel_left _ ha_ne]
  · rintro ⟨hf, hD, _, _, hb, hdvd, hc, hac⟩
    have hmul : f.a * f.c = gaussB f ^ 2 + D := by
      rw [hc, Int.mul_ediv_cancel' hdvd]
    have hdet : gaussDet f = -D := by
      rw [gaussDet_def, hmul]
      ring
    exact ⟨hdet, isNegReduced_iff.mpr ⟨hf, by rw [hdet]; linarith, hb, hac⟩⟩

/-- Second enumeration method characterization: a form of determinant `-D < 0` is reduced iff
`f` is a Gauss form, `0 < D`, `3 b² ≤ D`, `a c = b² + D`, and `2 |b| ≤ |a| ≤ |c|`. -/
theorem isNegReduced_method2_iff {f : BinaryQuadraticForm ℤ} (D : ℤ) :
    gaussDet f = -D ∧ IsNegReduced f ↔
      IsGaussForm f ∧ 0 < D ∧ 3 * gaussB f ^ 2 ≤ D ∧ f.a * f.c = gaussB f ^ 2 + D ∧
        2 * |gaussB f| ≤ |f.a| ∧ |f.a| ≤ |f.c| := by
  constructor
  · rintro ⟨hdet, hred⟩
    obtain ⟨hf, hdet_neg, hb, hac⟩ := isNegReduced_iff.mp hred
    have hD : 0 < D := by linarith
    have hmul : f.a * f.c = gaussB f ^ 2 + D := by
      rw [gaussDet_def] at hdet
      linarith
    exact ⟨hf, hD, by simpa [hdet] using negReduced_sq_b_le hred, hmul, hb, hac⟩
  · rintro ⟨hf, hD, _, hmul, hb, hac⟩
    have hdet : gaussDet f = -D := by
      rw [gaussDet_def, hmul]
      ring
    exact ⟨hdet, isNegReduced_iff.mpr ⟨hf, by rw [hdet]; linarith, hb, hac⟩⟩

private def gaussTripleEmb : (ℤ × ℤ × ℤ) ↪ BinaryQuadraticForm ℤ where
  toFun t := gaussForm t.1 t.2.1 t.2.2
  inj' t₁ t₂ h := by
    obtain ⟨h1, h2, h3⟩ := gaussForm_inj.mp h
    exact Prod.ext h1 (Prod.ext h2 h3)

@[simp]
private theorem gaussTripleEmb_apply (a b c : ℤ) :
    gaussTripleEmb (a, b, c) = gaussForm a b c :=
  rfl

/-- The finite set of reduced Gauss forms of determinant `-D` (`D > 0`), constructed over the
Method 2 bounding box `|b| ≤ √(D / 3)`, `|a| ≤ √(4 D / 3)`, `|c| ≤ D / 3 + D`. -/
def negReducedForms (D : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  ((Finset.Icc (-(4 * D / 3).sqrt : ℤ) (4 * D / 3).sqrt ×ˢ
      Finset.Icc (-(D / 3).sqrt : ℤ) (D / 3).sqrt ×ˢ
      Finset.Icc (-(D / 3 + D : ℕ) : ℤ) (D / 3 + D : ℕ)).map
    ⟨fun t ↦ gaussForm t.1 t.2.1 t.2.2, by
      intro t₁ t₂ h
      obtain ⟨h1, h2, h3⟩ := gaussForm_inj.mp h
      exact Prod.ext h1 (Prod.ext h2 h3)⟩).filter
    (fun f ↦ gaussDet f = -(D : ℤ) ∧ 2 * |gaussB f| ≤ |f.a| ∧ |f.a| ≤ |f.c|)

/-- For `0 < D`, `negReducedForms D` consists precisely of the reduced Gauss forms of determinant
`-D`. -/
theorem mem_negReducedForms {D : ℕ} (hD : 0 < D) {f : BinaryQuadraticForm ℤ} :
    f ∈ negReducedForms D ↔ IsGaussForm f ∧ gaussDet f = -(D : ℤ) ∧ IsNegReduced f := by
  have hdef : negReducedForms D =
      ((Finset.Icc (-(4 * D / 3).sqrt : ℤ) (4 * D / 3).sqrt ×ˢ
          Finset.Icc (-(D / 3).sqrt : ℤ) (D / 3).sqrt ×ˢ
          Finset.Icc (-(D / 3 + D : ℕ) : ℤ) (D / 3 + D : ℕ)).map gaussTripleEmb).filter
        (fun f ↦ gaussDet f = -(D : ℤ) ∧ 2 * |gaussB f| ≤ |f.a| ∧ |f.a| ≤ |f.c|) := rfl
  rw [hdef, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, _, rfl⟩, hdet, hb, hac⟩
    exact ⟨isGaussForm_gaussForm a b c, hdet,
      isNegReduced_iff.mpr ⟨isGaussForm_gaussForm a b c, by linarith [hD], hb, hac⟩⟩
  · rintro ⟨hf, hdet, hred⟩
    have hD_pos : (0 : ℤ) < D := Int.natCast_pos.mpr hD
    obtain ⟨_, _, hb_sq, hmul, hb_le, hac_le⟩ := (isNegReduced_method2_iff D).mp ⟨hdet, hred⟩
    have ha_sq : 3 * f.a ^ 2 ≤ 4 * (D : ℤ) := by
      simpa [hdet] using negReduced_sq_a_le hred
    have ha_nat : f.a.natAbs ≤ (4 * D / 3).sqrt :=
      Nat.le_sqrt.2 (by zify; rw [← sq, sq_abs]; omega)
    have hb_nat : (gaussB f).natAbs ≤ (D / 3).sqrt :=
      Nat.le_sqrt.2 (by zify; rw [← sq, sq_abs]; omega)
    have ha_pos : 1 ≤ f.a.natAbs := Int.natAbs_pos.mpr (negReduced_a_ne_zero hred)
    have hbc_nat : f.a.natAbs * f.c.natAbs = (gaussB f).natAbs ^ 2 + D := by
      have hpos : 0 < f.a * f.c := negReduced_a_mul_c_pos hred
      zify
      rw [← abs_mul, abs_of_pos hpos, hmul, sq_abs]
    have hc_nat : f.c.natAbs ≤ D / 3 + D := by
      have h1 : f.c.natAbs ≤ f.a.natAbs * f.c.natAbs := Nat.le_mul_of_pos_left _ ha_pos
      have h2 : (gaussB f).natAbs ^ 2 ≤ D / 3 := by
        zify; rw [sq_abs]; omega
      omega
    refine ⟨⟨(f.a, gaussB f, f.c), ?_, ?_⟩, hdet, hb_le, hac_le⟩
    · simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
      exact ⟨Int.ofNat_le.mpr ha_nat, Int.ofNat_le.mpr hb_nat, Int.ofNat_le.mpr hc_nat⟩
    · exact gaussForm_reconstruct hf

/-- Bridge between `negReducedForms D` and `TauCeti.BinaryQuadraticForm.lagrangeReducedForms`. -/
theorem mem_negReducedForms_iff_mem_lagrangeReducedForms {D : ℕ} (hD : 0 < D)
    {f : BinaryQuadraticForm ℤ} :
    f ∈ negReducedForms D ↔ f ∈ lagrangeReducedForms (-4 * (D : ℤ)) ∧ IsGaussForm f := by
  have h4D : (-4 * (D : ℤ)) ≠ 0 := by omega
  rw [mem_negReducedForms hD, mem_lagrangeReducedForms h4D]
  constructor
  · rintro ⟨hf, hdet, hred⟩
    have hlag := (isNegReduced_iff_isLagrangeReduced hf).mp hred
    exact ⟨⟨by rw [← four_mul_gaussDet_eq_discrim hf, hdet]; ring, hlag.2⟩, hf⟩
  · rintro ⟨⟨hdisc, hlag⟩, hf⟩
    have hdet : gaussDet f = -(D : ℤ) := by
      have h4 := four_mul_gaussDet_eq_discrim hf
      omega
    exact ⟨hf, hdet, (isNegReduced_iff_isLagrangeReduced hf).mpr ⟨by omega, hlag⟩⟩

/-! ### Example 1.3: all reduced forms of determinant -85 -/

private def ex13Triples : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 85), (2, 1, 43), (2, -1, 43), (5, 0, 17), (10, 5, 11), (10, -5, 11),
   (-1, 0, -85), (-2, 1, -43), (-2, -1, -43), (-5, 0, -17), (-10, 5, -11), (-10, -5, -11)}

/-- The 12 reduced Gauss forms of determinant `-85`. -/
def ex13Forms : Finset (BinaryQuadraticForm ℤ) :=
  {gaussForm 1 0 85, gaussForm 2 1 43, gaussForm 2 (-1) 43,
   gaussForm 5 0 17, gaussForm 10 5 11, gaussForm 10 (-5) 11,
   gaussForm (-1) 0 (-85), gaussForm (-2) 1 (-43), gaussForm (-2) (-1) (-43),
   gaussForm (-5) 0 (-17), gaussForm (-10) 5 (-11), gaussForm (-10) (-5) (-11)}

/-- Definitional formula for `ex13Forms`. -/
theorem ex13Forms_def :
    ex13Forms =
      {gaussForm 1 0 85, gaussForm 2 1 43, gaussForm 2 (-1) 43,
       gaussForm 5 0 17, gaussForm 10 5 11, gaussForm 10 (-5) 11,
       gaussForm (-1) 0 (-85), gaussForm (-2) 1 (-43), gaussForm (-2) (-1) (-43),
       gaussForm (-5) 0 (-17), gaussForm (-10) 5 (-11), gaussForm (-10) (-5) (-11)} := by
  rfl

private theorem ex13Forms_eq_map : ex13Forms = ex13Triples.map gaussTripleEmb := by
  rw [ex13Forms_def]
  ext f
  simp [ex13Triples]

/-- There are exactly 12 reduced forms of determinant `-85`. -/
theorem ex13Forms_card : ex13Forms.card = 12 := by
  rw [ex13Forms_eq_map, Finset.card_map]
  decide

private theorem mem_ex13Triples_pos_of_cond {a b c : ℤ}
    (ha : 0 < a) (hb3 : 3 * b ^ 2 ≤ 85) (hmul : a * c = b ^ 2 + 85)
    (hb2 : 2 * |b| ≤ a) (hac : a ≤ c) :
    (a, b, c) ∈ ex13Triples := by
  have ha_le : a ≤ 10 := by nlinarith
  have hb_abs : |b| ≤ 5 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcheck : ∀ b' ∈ Finset.Icc (-5 : ℤ) 5, ∀ a' ∈ Finset.Icc (1 : ℤ) 10,
      let c' := (b' ^ 2 + 85) / a'
      3 * b' ^ 2 ≤ 85 → a' * c' = b' ^ 2 + 85 → 2 * |b'| ≤ a' → a' ≤ c' →
      (a', b', c') ∈ ex13Triples := by
    decide
  have hc_eq : c = (b ^ 2 + 85) / a := by
    rw [← hmul, Int.mul_ediv_cancel_left _ ha.ne']
  have hb_mem : b ∈ Finset.Icc (-5 : ℤ) 5 := Finset.mem_Icc.mpr (abs_le.mp hb_abs)
  have ha_mem : a ∈ Finset.Icc (1 : ℤ) 10 := Finset.mem_Icc.mpr ⟨ha, ha_le⟩
  have hac' : a ≤ (b ^ 2 + 85) / a := by rwa [← hc_eq]
  simpa [hc_eq] using hcheck b hb_mem a ha_mem hb3 (by rw [← hc_eq, hmul]) hb2 hac'

/-- Characterization of all reduced Gauss forms of determinant `-85`. -/
theorem mem_ex13Forms_iff {f : BinaryQuadraticForm ℤ} :
    IsGaussForm f ∧ gaussDet f = -85 ∧ IsNegReduced f ↔ f ∈ ex13Forms := by
  rw [ex13Forms_eq_map, Finset.mem_map]
  constructor
  · rintro ⟨hf, hdet, hred⟩
    obtain ⟨_, _, hb3, hmul, hb2, hac⟩ := (isNegReduced_method2_iff 85).mp ⟨hdet, hred⟩
    have hpos : 0 < f.a * f.c := negReduced_a_mul_c_pos hred
    have htri : (f.a, gaussB f, f.c) ∈ ex13Triples := by
      rcases lt_or_gt_of_ne (negReduced_a_ne_zero hred) with ha_neg | ha_pos
      · have hc_neg : f.c < 0 := by nlinarith
        have hb2' : 2 * |gaussB f| ≤ -f.a := by rwa [abs_of_neg ha_neg] at hb2
        have hac' : -f.a ≤ -f.c := by
          rw [abs_of_neg ha_neg, abs_of_neg hc_neg] at hac
          exact hac
        have hmem := mem_ex13Triples_pos_of_cond (a := -f.a) (b := gaussB f) (c := -f.c)
          (by omega) hb3 (by linear_combination hmul) hb2' hac'
        have hneg_mem : ∀ t ∈ ex13Triples, (-t.1, t.2.1, -t.2.2) ∈ ex13Triples := by decide
        simpa using hneg_mem (-f.a, gaussB f, -f.c) hmem
      · have hc_pos : 0 < f.c := by nlinarith
        exact mem_ex13Triples_pos_of_cond ha_pos hb3 hmul
          (by rwa [abs_of_pos ha_pos] at hb2)
          (by rwa [abs_of_pos ha_pos, abs_of_pos hc_pos] at hac)
    exact ⟨(f.a, gaussB f, f.c), htri, gaussForm_reconstruct hf⟩
  · rintro ⟨⟨a, b, c⟩, hmem, rfl⟩
    have hcheck : ∀ t ∈ ex13Triples,
        t.2.1 ^ 2 - t.1 * t.2.2 = -85 ∧ 2 * |t.2.1| ≤ |t.1| ∧ |t.1| ≤ |t.2.2| := by
      decide
    obtain ⟨hdet, hb2, hac⟩ := hcheck (a, b, c) hmem
    rw [gaussTripleEmb_apply]
    refine ⟨isGaussForm_gaussForm a b c, ?_, ?_⟩
    · simpa using hdet
    · refine isNegReduced_iff.mpr ⟨isGaussForm_gaussForm a b c, ?_, by simpa using hb2,
        by simpa using hac⟩
      rw [gaussDet_gaussForm]
      linarith

/-- `ex13Forms` coincides with `negReducedForms 85`. -/
theorem ex13Forms_eq_negReducedForms : ex13Forms = negReducedForms 85 := by
  ext f
  rw [← mem_ex13Forms_iff, mem_negReducedForms (by norm_num)]
  norm_num

/-! ### Observation 6: proper equivalence classes of negative determinants -/

/-- General transversal principle (`main.tex:419-421`): if `R ⊆ negReducedForms D` (`0 < D`)
covers every reduced form of determinant `-D` up to proper equivalence and contains no two
distinct properly equivalent forms, then every Gauss form of determinant `-D` is properly
equivalent to a unique `r ∈ R`. -/
theorem existsUnique_of_negReduced_transversal {D : ℕ} (hD : 0 < D)
    {R : Finset (BinaryQuadraticForm ℤ)}
    (hcov : ∀ g ∈ negReducedForms D, ∃ r ∈ R, IsProperlyEquiv g r)
    (hinj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, IsProperlyEquiv r₁ r₂ → r₁ = r₂)
    {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hdet : gaussDet f = -(D : ℤ)) :
    ∃! r, r ∈ R ∧ IsProperlyEquiv f r := by
  obtain ⟨g, _, hred_g, heq_fg⟩ := exists_isNegReduced_isProperlyEquiv hf (by omega)
  have hg_gauss : IsGaussForm g := by
    obtain ⟨M, _, rfl⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heq_fg).1
    exact isGaussForm_substForm M hf
  have heqv : IsEquiv f g := by
    obtain ⟨M₁, _, hM₁⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heq_fg).1
    obtain ⟨M₂, _, hM₂⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heq_fg).2
    exact isEquiv_iff.mpr ⟨isContainedIn_iff.mpr ⟨M₁, hM₁⟩, isContainedIn_iff.mpr ⟨M₂, hM₂⟩⟩
  have hg_det : gaussDet g = -(D : ℤ) := by
    rw [← gaussDet_eq_of_isEquiv hf heqv, hdet]
  have hg_mem : g ∈ negReducedForms D := (mem_negReducedForms hD).mpr ⟨hg_gauss, hg_det, hred_g⟩
  obtain ⟨r₀, hr₀_mem, heq_gr₀⟩ := hcov g hg_mem
  refine ⟨r₀, ⟨hr₀_mem, heq_fg.trans heq_gr₀⟩, ?_⟩
  rintro r ⟨hr_mem, heq_fr⟩
  exact hinj r hr_mem r₀ hr₀_mem (heq_fr.symm.trans (heq_fg.trans heq_gr₀))

/-- Existence of a reduced transversal (`main.tex:419-421`): for every `D > 0`, there exists
`R ⊆ negReducedForms D` containing one representative per proper-equivalence class such that
every Gauss form of determinant `-D` is properly equivalent to a unique `r ∈ R`. -/
theorem exists_negReduced_transversal {D : ℕ} (hD : 0 < D) :
    ∃ R : Finset (BinaryQuadraticForm ℤ),
      R ⊆ negReducedForms D ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, IsProperlyEquiv r₁ r₂ → r₁ = r₂) ∧
      ∀ f : BinaryQuadraticForm ℤ, IsGaussForm f → gaussDet f = -(D : ℤ) →
        ∃! r, r ∈ R ∧ IsProperlyEquiv f r := by
  classical
  let s : Setoid (BinaryQuadraticForm ℤ) :=
    ⟨IsProperlyEquiv, ⟨IsProperlyEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let Q : Finset (Quotient s) := (negReducedForms D).image (Quotient.mk s)
  let rep (q : {x : Quotient s // x ∈ Q}) : BinaryQuadraticForm ℤ :=
    Classical.choose (Finset.mem_image.mp q.2)
  have hrep_spec (q : {x : Quotient s // x ∈ Q}) :
      rep q ∈ negReducedForms D ∧ Quotient.mk s (rep q) = q.1 :=
    Classical.choose_spec (Finset.mem_image.mp q.2)
  let R : Finset (BinaryQuadraticForm ℤ) := Q.attach.image rep
  have hsub : R ⊆ negReducedForms D := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
    exact (hrep_spec q).1
  have hcov : ∀ g ∈ negReducedForms D, ∃ r ∈ R, IsProperlyEquiv g r := by
    intro g hg
    let q : {x : Quotient s // x ∈ Q} := ⟨Quotient.mk s g, Finset.mem_image_of_mem _ hg⟩
    refine ⟨rep q, Finset.mem_image_of_mem _ (Finset.mem_attach Q q), ?_⟩
    exact (Quotient.exact (hrep_spec q).2).symm
  have hinj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, IsProperlyEquiv r₁ r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heqv
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hr₂
    have hqeq : q₁.1 = q₂.1 := by
      rw [← (hrep_spec q₁).2, ← (hrep_spec q₂).2]
      exact Quotient.sound heqv
    exact congrArg rep (Subtype.ext hqeq)
  exact ⟨R, hsub, hinj,
    fun f hf hdet ↦ existsUnique_of_negReduced_transversal hD hcov hinj hf hdet⟩

/-- `(2, -1, 43)` is properly equivalent to `(2, 1, 43)`. -/
theorem ex13_pair1_isProperlyEquiv :
    IsProperlyEquiv (gaussForm 2 (-1) 43) (gaussForm 2 1 43) := by
  refine (isProperlyEquiv_iff_exists_specialLinearGroup
    (isGaussForm_gaussForm 2 (-1) 43) (by simp)).mpr ⟨ModularGroup.T⁻¹, ?_⟩
  have h : ModularGroup.T ^ (-1 : ℤ) • gaussForm 2 (-1) 43 = gaussForm 2 1 43 := by
    rw [T_zpow_smul]
    ext <;> simp
  simpa using h

/-- `(10, -5, 11)` is properly equivalent to `(10, 5, 11)`. -/
theorem ex13_pair2_isProperlyEquiv :
    IsProperlyEquiv (gaussForm 10 (-5) 11) (gaussForm 10 5 11) := by
  refine (isProperlyEquiv_iff_exists_specialLinearGroup
    (isGaussForm_gaussForm 10 (-5) 11) (by simp)).mpr ⟨ModularGroup.T⁻¹, ?_⟩
  have h : ModularGroup.T ^ (-1 : ℤ) • gaussForm 10 (-5) 11 = gaussForm 10 5 11 := by
    rw [T_zpow_smul]
    ext <;> simp
  simpa using h

/-- `(-2, -1, -43)` is properly equivalent to `(-2, 1, -43)`. -/
theorem ex13_pair3_isProperlyEquiv :
    IsProperlyEquiv (gaussForm (-2) (-1) (-43)) (gaussForm (-2) 1 (-43)) := by
  refine (isProperlyEquiv_iff_exists_specialLinearGroup
    (isGaussForm_gaussForm (-2) (-1) (-43)) (by simp)).mpr ⟨ModularGroup.T, ?_⟩
  rw [T_smul]
  ext <;> simp

/-- `(-10, -5, -11)` is properly equivalent to `(-10, 5, -11)`. -/
theorem ex13_pair4_isProperlyEquiv :
    IsProperlyEquiv (gaussForm (-10) (-5) (-11)) (gaussForm (-10) 5 (-11)) := by
  refine (isProperlyEquiv_iff_exists_specialLinearGroup
    (isGaussForm_gaussForm (-10) (-5) (-11)) (by simp)).mpr ⟨ModularGroup.T, ?_⟩
  rw [T_smul]
  ext <;> simp

private def ex13ClassTriples : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 85), (2, 1, 43), (5, 0, 17), (10, 5, 11),
   (-1, 0, -85), (-2, 1, -43), (-5, 0, -17), (-10, 5, -11)}

/-- The 8 canonical class representatives of Gauss forms of determinant `-85`. -/
def ex13ClassReps : Finset (BinaryQuadraticForm ℤ) :=
  {gaussForm 1 0 85, gaussForm 2 1 43, gaussForm 5 0 17, gaussForm 10 5 11,
   gaussForm (-1) 0 (-85), gaussForm (-2) 1 (-43), gaussForm (-5) 0 (-17),
   gaussForm (-10) 5 (-11)}

/-- Definitional formula for `ex13ClassReps`. -/
theorem ex13ClassReps_def :
    ex13ClassReps =
      {gaussForm 1 0 85, gaussForm 2 1 43, gaussForm 5 0 17, gaussForm 10 5 11,
       gaussForm (-1) 0 (-85), gaussForm (-2) 1 (-43), gaussForm (-5) 0 (-17),
       gaussForm (-10) 5 (-11)} := by
  rfl

private theorem ex13ClassReps_eq_map : ex13ClassReps = ex13ClassTriples.map gaussTripleEmb := by
  rw [ex13ClassReps_def]
  ext f
  simp [ex13ClassTriples]

/-- There are 8 class representatives in `ex13ClassReps`. -/
theorem ex13ClassReps_card : ex13ClassReps.card = 8 := by
  rw [ex13ClassReps_eq_map, Finset.card_map]
  decide

/-- Every form in `ex13ClassReps` is one of the 12 reduced forms in `ex13Forms`. -/
theorem ex13ClassReps_subset_ex13Forms : ex13ClassReps ⊆ ex13Forms := by
  rw [ex13ClassReps_eq_map, ex13Forms_eq_map]
  exact Finset.map_subset_map.mpr (by decide)

private def negRepToPos (r : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  if r = gaussForm (-1) 0 (-85) then gaussForm 1 0 85
  else if r = gaussForm (-2) 1 (-43) then gaussForm 2 1 43
  else if r = gaussForm (-5) 0 (-17) then gaussForm 5 0 17
  else gaussForm 10 5 11

private theorem negRepToPos_spec {r : BinaryQuadraticForm ℤ} (hr : r ∈ ex13ClassReps)
    (ha : r.a < 0) :
    negRepToPos r ∈ posDef 340 ∧ IsReducedForm (negRepToPos r) ∧
      ∃ δ : SL(2, ℤ), δ • (-r) = negRepToPos r := by
  rw [ex13ClassReps_def] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at ha
  · simp at ha
  · simp at ha
  · simp at ha
  · refine ⟨by rw [mem_posDef]; simp [negRepToPos], by simp [negRepToPos, isReducedForm_iff],
      1, by rw [negRepToPos]; simp only [↓reduceIte, one_smul]; ext <;> simp⟩
  · have hne : gaussForm (-2) 1 (-43) ≠ gaussForm (-1) 0 (-85) := by simp
    refine ⟨by rw [mem_posDef]; simp [negRepToPos, hne],
      by simp [negRepToPos, hne, isReducedForm_iff], ModularGroup.T⁻¹, ?_⟩
    have h : ModularGroup.T ^ (-1 : ℤ) • (-gaussForm (-2) 1 (-43)) = gaussForm 2 1 43 := by
      rw [T_zpow_smul]; ext <;> simp
    simpa [negRepToPos, hne] using h
  · have hne1 : gaussForm (-5) 0 (-17) ≠ gaussForm (-1) 0 (-85) := by simp
    have hne2 : gaussForm (-5) 0 (-17) ≠ gaussForm (-2) 1 (-43) := by simp
    refine ⟨by rw [mem_posDef]; simp [negRepToPos, hne1, hne2],
      by simp [negRepToPos, hne1, hne2, isReducedForm_iff], 1, by
        rw [negRepToPos]; simp only [hne1, hne2, ↓reduceIte, one_smul]; ext <;> simp⟩
  · have hne1 : gaussForm (-10) 5 (-11) ≠ gaussForm (-1) 0 (-85) := by simp
    have hne2 : gaussForm (-10) 5 (-11) ≠ gaussForm (-2) 1 (-43) := by simp
    have hne3 : gaussForm (-10) 5 (-11) ≠ gaussForm (-5) 0 (-17) := by simp
    refine ⟨by rw [mem_posDef]; simp [negRepToPos, hne1, hne2, hne3],
      by simp [negRepToPos, hne1, hne2, hne3, isReducedForm_iff], ModularGroup.T⁻¹, ?_⟩
    have h : ModularGroup.T ^ (-1 : ℤ) • (-gaussForm (-10) 5 (-11)) = gaussForm 10 5 11 := by
      rw [T_zpow_smul]; ext <;> simp
    simpa [negRepToPos, hne1, hne2, hne3] using h

private theorem ex13ClassReps_orbit_data {r : BinaryQuadraticForm ℤ} (hr : r ∈ ex13ClassReps) :
    IsGaussForm r ∧ gaussDet r = -85 ∧
      ((0 < r.a ∧ r ∈ posDef 340 ∧ IsReducedForm r) ∨ r.a < 0) := by
  rw [ex13ClassReps_def] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inl ⟨by simp, by rw [mem_posDef]; simp,
      by simp [isReducedForm_iff]⟩⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inl ⟨by simp, by rw [mem_posDef]; simp,
      by simp [isReducedForm_iff]⟩⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inl ⟨by simp, by rw [mem_posDef]; simp,
      by simp [isReducedForm_iff]⟩⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inl ⟨by simp, by rw [mem_posDef]; simp,
      by simp [isReducedForm_iff]⟩⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inr (by simp)⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inr (by simp)⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inr (by simp)⟩
  · exact ⟨isGaussForm_gaussForm _ _ _, by simp, Or.inr (by simp)⟩

private theorem ex13_neg_inj_by_pos {r r₀ : BinaryQuadraticForm ℤ}
    (hr : r ∈ ex13ClassReps) (hr₀ : r₀ ∈ ex13ClassReps) (ha : r.a < 0) (ha₀ : r₀.a < 0)
    (hγ : ∃ γ : SL(2, ℤ), γ • r = r₀) : r = r₀ := by
  obtain ⟨γ, hγ⟩ := hγ
  obtain ⟨hp_pos, hp_red, δ, hδ⟩ := negRepToPos_spec hr ha
  obtain ⟨hp₀_pos, hp₀_red, δ₀, hδ₀⟩ := negRepToPos_spec hr₀ ha₀
  have hsmul : (δ₀ * γ * δ⁻¹) • negRepToPos r = negRepToPos r₀ := by
    rw [mul_smul, mul_smul, ← hδ, inv_smul_smul, smul_neg, hγ, hδ₀]
  have hq : (Quotient.mk'' ⟨negRepToPos r, hp_pos⟩ :
        MulAction.orbitRel.Quotient SL(2, ℤ) (posDef 340)) =
      Quotient.mk'' ⟨negRepToPos r₀, hp₀_pos⟩ :=
    Quotient.sound' ⟨(δ₀ * γ * δ⁻¹)⁻¹, Subtype.ext (by
      change ((δ₀ * γ * δ⁻¹)⁻¹ : SL(2, ℤ)) • negRepToPos r₀ = negRepToPos r
      rw [inv_smul_eq_iff, hsmul])⟩
  have hp_eq : negRepToPos r = negRepToPos r₀ :=
    congrArg Subtype.val (orbit_mk_injOn_isReducedForm (D := 340) hp_red hp₀_red hq)
  rw [ex13ClassReps_def] at hr hr₀
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr₀
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [negRepToPos, gaussForm_inj]

private theorem ex13Triples_cases : ∀ t ∈ ex13Triples,
    t ∈ ex13ClassTriples ∨ t = (2, -1, 43) ∨ t = (10, -5, 11) ∨
      t = (-2, -1, -43) ∨ t = (-10, -5, -11) := by
  decide

/-- Every Gauss form of determinant `-85` is properly equivalent to a unique representative in
`ex13ClassReps`. -/
theorem existsUnique_rep_neg85 {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f = -85) :
    ∃! r, r ∈ ex13ClassReps ∧ IsProperlyEquiv f r := by
  obtain ⟨g, _, hred_g, heq_fg⟩ := exists_isNegReduced_isProperlyEquiv hf (by omega)
  have hg_det : gaussDet g = -85 := by
    obtain ⟨M₁, _, hM₁⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heq_fg).1
    obtain ⟨M₂, _, hM₂⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heq_fg).2
    have heq : IsEquiv f g :=
      isEquiv_iff.mpr ⟨isContainedIn_iff.mpr ⟨M₁, hM₁⟩, isContainedIn_iff.mpr ⟨M₂, hM₂⟩⟩
    rw [← gaussDet_eq_of_isEquiv hf heq, hdet]
  have hg_gauss : IsGaussForm g := by
    obtain ⟨M, _, rfl⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp heq_fg).1
    exact isGaussForm_substForm M hf
  have hg_mem : g ∈ ex13Forms := mem_ex13Forms_iff.mp ⟨hg_gauss, hg_det, hred_g⟩
  have hex : ∃ r ∈ ex13ClassReps, IsProperlyEquiv f r := by
    rw [ex13Forms_eq_map, Finset.mem_map] at hg_mem
    obtain ⟨t, ht, htg⟩ := hg_mem
    have hg_eq : g = gaussForm t.1 t.2.1 t.2.2 := htg.symm
    rcases ex13Triples_cases t ht with ht' | rfl | rfl | rfl | rfl
    · exact ⟨g, ex13ClassReps_eq_map ▸ Finset.mem_map.mpr ⟨t, ht', htg⟩, heq_fg⟩
    · exact ⟨gaussForm 2 1 43,
        ex13ClassReps_eq_map ▸ Finset.mem_map.mpr ⟨(2, 1, 43), by decide, rfl⟩,
        heq_fg.trans (hg_eq ▸ ex13_pair1_isProperlyEquiv)⟩
    · exact ⟨gaussForm 10 5 11,
        ex13ClassReps_eq_map ▸ Finset.mem_map.mpr ⟨(10, 5, 11), by decide, rfl⟩,
        heq_fg.trans (hg_eq ▸ ex13_pair2_isProperlyEquiv)⟩
    · exact ⟨gaussForm (-2) 1 (-43),
        ex13ClassReps_eq_map ▸ Finset.mem_map.mpr ⟨(-2, 1, -43), by decide, rfl⟩,
        heq_fg.trans (hg_eq ▸ ex13_pair3_isProperlyEquiv)⟩
    · exact ⟨gaussForm (-10) 5 (-11),
        ex13ClassReps_eq_map ▸ Finset.mem_map.mpr ⟨(-10, 5, -11), by decide, rfl⟩,
        heq_fg.trans (hg_eq ▸ ex13_pair4_isProperlyEquiv)⟩
  obtain ⟨r₀, hr₀_mem, heq_r₀⟩ := hex
  refine ⟨r₀, ⟨hr₀_mem, heq_r₀⟩, ?_⟩
  rintro r ⟨hr_mem, heq_r⟩
  have heq_rr₀ : IsProperlyEquiv r r₀ := heq_r.symm.trans heq_r₀
  obtain ⟨hr_g, hr_det, hr_cases⟩ := ex13ClassReps_orbit_data hr_mem
  obtain ⟨hr₀_g, hr₀_det, hr₀_cases⟩ := ex13ClassReps_orbit_data hr₀_mem
  obtain ⟨γ, hγ⟩ := (isProperlyEquiv_iff_exists_specialLinearGroup hr_g (by omega)).mp heq_rr₀
  rcases hr_cases with ⟨hr_a, hr_pos, hr_red⟩ | hr_a <;>
    rcases hr₀_cases with ⟨hr₀_a, hr₀_pos, hr₀_red⟩ | hr₀_a
  · have hq : (Quotient.mk'' ⟨r, hr_pos⟩ : MulAction.orbitRel.Quotient SL(2, ℤ) (posDef 340)) =
        Quotient.mk'' ⟨r₀, hr₀_pos⟩ :=
      Quotient.sound' ⟨γ⁻¹, Subtype.ext (by
        change (γ⁻¹ : SL(2, ℤ)) • r₀ = r
        rw [inv_smul_eq_iff, hγ])⟩
    exact congrArg Subtype.val (orbit_mk_injOn_isReducedForm (D := 340) hr_red hr₀_red hq)
  · have hpos_r₀ : r₀ ∈ posDef 340 := hγ ▸ (posDef 340).smul_mem γ hr_pos
    have hgt : 0 < r₀.a := (mem_posDef.mp hpos_r₀).2
    omega
  · have hpos_r : r ∈ posDef 340 := by
      have hinv : γ⁻¹ • r₀ = r := inv_smul_eq_iff.mpr hγ.symm
      exact hinv ▸ (posDef 340).smul_mem γ⁻¹ hr₀_pos
    have hgt : 0 < r.a := (mem_posDef.mp hpos_r).2
    omega
  · exact ex13_neg_inj_by_pos hr_mem hr₀_mem hr_a hr₀_a ⟨γ, hγ⟩

end Papers.arxiv_2103_17036
