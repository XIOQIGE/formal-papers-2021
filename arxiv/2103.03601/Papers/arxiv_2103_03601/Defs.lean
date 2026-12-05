module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2103_03601.TrigSpaces

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Orthogonal Trigonometric Polynomials: Gram--Schmidt OTPs, Analytic Weights, and Witnesses

Formalization of the Gram--Schmidt construction, first- and second-kind orthonormal and monic
orthogonal trigonometric polynomials (`(1.4)`--`(1.6)`, `(1.9)`--`(1.11)`), converse uniqueness
(`lines 251-255`), strip domains (`(1.13)`, `(3.7)`, `(3.18)`), analytic periodic weights
(`(1.12)`), and non-degenerate witnesses from *The Strong Asymptotic Analysis of the first kind
Orthogonal Trigonometric Polynomial* (`main.tex`,
`arXiv:2103.03601`).

## Main declarations

* `Papers.«arxiv-2103.03601».trigGramSchmidt`, `Papers.«arxiv-2103.03601».otpOrthProj`,
  `Papers.«arxiv-2103.03601».span_trigGramSchmidt_eq`,
  `Papers.«arxiv-2103.03601».otpOrthProj_mem`.
* `Papers.«arxiv-2103.03601».firstKindLeadingCoeff`, `Papers.«arxiv-2103.03601».firstKindOTP`,
  `Papers.«arxiv-2103.03601».firstKindMonicOTP`,
  `Papers.«arxiv-2103.03601».secondKindLeadingCoeff`,
  `Papers.«arxiv-2103.03601».secondKindOTP`, `Papers.«arxiv-2103.03601».secondKindMonicOTP`.
* `Papers.«arxiv-2103.03601».otpNormSq_firstKindOTP`,
  `Papers.«arxiv-2103.03601».otpNormSq_secondKindOTP`,
  `Papers.«arxiv-2103.03601».otpInner_firstKindOTP_mem`,
  `Papers.«arxiv-2103.03601».otpInner_firstKindOTP_cos`,
  `Papers.«arxiv-2103.03601».otpInner_firstKindOTP_sin`,
  `Papers.«arxiv-2103.03601».eq_firstKindOTP_of_ortho`,
  `Papers.«arxiv-2103.03601».eq_firstKindOTP_of_ortho_cos_sin`,
  `Papers.«arxiv-2103.03601».eq_secondKindOTP_of_ortho`,
  `Papers.«arxiv-2103.03601».eq_firstKindMonicOTP_of_ortho`,
  `Papers.«arxiv-2103.03601».eq_secondKindMonicOTP_of_ortho`.
* `Papers.«arxiv-2103.03601».rectStrip`, `Papers.«arxiv-2103.03601».upperHalfStrip`,
  `Papers.«arxiv-2103.03601».lowerHalfStrip`, `Papers.«arxiv-2103.03601».fullStrip`,
  `Papers.«arxiv-2103.03601».IsAnalyticPeriodicWeight`,
  `Papers.«arxiv-2103.03601».IsAnalyticPeriodicWeight.isPeriodicWeight`,
  `Papers.«arxiv-2103.03601».exists_isAnalyticPeriodicWeight_of_strip`,
  `Papers.«arxiv-2103.03601».exists_isAnalyticPeriodicWeight_of_open`.
* `Papers.«arxiv-2103.03601».isAnalyticPeriodicWeight_one`,
  `Papers.«arxiv-2103.03601».firstKindMonicOTP_one`,
  `Papers.«arxiv-2103.03601».firstKindLeadingCoeff_one`,
  `Papers.«arxiv-2103.03601».secondKindMonicOTP_one`,
  `Papers.«arxiv-2103.03601».secondKindLeadingCoeff_one`,
  `Papers.«arxiv-2103.03601».firstKindLeadingCoeff_one_sq_ne_one`,
  `Papers.«arxiv-2103.03601».isAnalyticPeriodicWeight_two_add_cos`.

## Source correspondence

* Eq. `(1.4)`--`(1.6)` (`lines 219-232`): `Papers.«arxiv-2103.03601».trigGramSchmidt`,
  `Papers.«arxiv-2103.03601».firstKindOTP`, `Papers.«arxiv-2103.03601».firstKindLeadingCoeff`,
  `Papers.«arxiv-2103.03601».secondKindOTP`, `Papers.«arxiv-2103.03601».secondKindLeadingCoeff`.
* Eq. `(1.9)`--`(1.10)` & converse uniqueness (`lines 242-256`):
  `Papers.«arxiv-2103.03601».otpNormSq_firstKindOTP`,
  `Papers.«arxiv-2103.03601».otpInner_firstKindOTP_cos`,
  `Papers.«arxiv-2103.03601».otpInner_firstKindOTP_sin`,
  `Papers.«arxiv-2103.03601».otpInner_firstKindOTP_mem`,
  `Papers.«arxiv-2103.03601».eq_firstKindOTP_of_ortho`,
  `Papers.«arxiv-2103.03601».eq_firstKindMonicOTP_of_ortho`.
* Eq. `(1.11)` (`lines 258-262`): `Papers.«arxiv-2103.03601».firstKindMonicOTP`,
  `Papers.«arxiv-2103.03601».secondKindMonicOTP`.
* Eq. `(1.12)`--`(1.13)` (`lines 264-275`), `(3.7)`, `(3.18)`:
  `Papers.«arxiv-2103.03601».rectStrip`, `Papers.«arxiv-2103.03601».upperHalfStrip`,
  `Papers.«arxiv-2103.03601».lowerHalfStrip`, `Papers.«arxiv-2103.03601».fullStrip`,
  `Papers.«arxiv-2103.03601».IsAnalyticPeriodicWeight`,
  `Papers.«arxiv-2103.03601».exists_isAnalyticPeriodicWeight_of_strip`,
  `Papers.«arxiv-2103.03601».exists_isAnalyticPeriodicWeight_of_open`.

## Formalization notes

* Eq. `(1.9)` (`line 248`) prints `\alpha_n^2 = \langle \omega_{2n}, \omega_{2n} \rangle = 1`;
  actually `\langle \omega_{2n}, \omega_{2n} \rangle = 1` while
  `\alpha_n^2 \langle \varpi_{2n}, \varpi_{2n} \rangle = 1` (`firstKindLeadingCoeff_one_sq_ne_one`
  witnesses `\alpha_n^2 = \pi^{-1} \ne 1` for `w = 1`).
* Eq. `(1.5)`--`(1.6)` omit `n \ge 1` for `\beta_n \sin nx`; Eq. `(1.13)` prints `(0.2\pi)` for
  `(0, 2\pi)`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Gram--Schmidt Construction and Orthogonal Projection -/

/-- Recursive Gram--Schmidt orthogonalization of `trigBasisFun` with respect to `otpInner w`. -/
noncomputable def trigGramSchmidt (w : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    fun x ↦ trigBasisFun k x - ∑ j ∈ (Finset.range k).attach,
      (otpInner w (trigBasisFun k) (rec j.1 (Finset.mem_range.mp j.2)) /
        otpNormSq w (rec j.1 (Finset.mem_range.mp j.2))) *
      rec j.1 (Finset.mem_range.mp j.2) x

/-- Orthogonal projection of `f` onto `trigPolySpaceReal k` with respect to `otpInner w`. -/
noncomputable def otpOrthProj (w : ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ ∑ j ∈ Finset.range k,
    (otpInner w f (trigGramSchmidt w j) / otpNormSq w (trigGramSchmidt w j)) *
      trigGramSchmidt w j x

/-- Unfolding recurrence for `trigGramSchmidt`. -/
theorem trigGramSchmidt_eq (w : ℝ → ℝ) (k : ℕ) :
    trigGramSchmidt w k = fun x ↦ trigBasisFun k x - ∑ j ∈ Finset.range k,
      (otpInner w (trigBasisFun k) (trigGramSchmidt w j) /
        otpNormSq w (trigGramSchmidt w j)) * trigGramSchmidt w j x := by
  conv_lhs => rw [trigGramSchmidt, WellFounded.fix_eq]
  ext x; congr 1; rw [← Finset.sum_attach (Finset.range k)]; rfl

theorem otpOrthProj_def (w : ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    otpOrthProj w k f x = ∑ j ∈ Finset.range k,
      (otpInner w f (trigGramSchmidt w j) / otpNormSq w (trigGramSchmidt w j)) *
        trigGramSchmidt w j x := rfl
/-- Expression of `trigGramSchmidt w k` via `otpOrthProj`. -/
theorem trigGramSchmidt_eq_sub_otpOrthProj (w : ℝ → ℝ) (k : ℕ) :
    trigGramSchmidt w k = trigBasisFun k - otpOrthProj w k (trigBasisFun k) := by
  ext x; rw [trigGramSchmidt_eq, Pi.sub_apply, otpOrthProj_def]
@[simp, grind =] theorem trigGramSchmidt_zero (w : ℝ → ℝ) :
    trigGramSchmidt w 0 = trigBasisFun 0 := by ext x; rw [trigGramSchmidt_eq]; simp
private theorem trigGramSchmidt_mem_aux (w : ℝ → ℝ) (k : ℕ) :
    trigGramSchmidt w k ∈ trigPolySpaceReal (k + 1) ∧
      (trigBasisFun k - trigGramSchmidt w k) ∈ trigPolySpaceReal k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hproj : otpOrthProj w k (trigBasisFun k) ∈ trigPolySpaceReal k := by
      have heq : otpOrthProj w k (trigBasisFun k) = ∑ j ∈ Finset.range k,
          (otpInner w (trigBasisFun k) (trigGramSchmidt w j) /
            otpNormSq w (trigGramSchmidt w j)) • trigGramSchmidt w j := by
        ext x; simp [otpOrthProj_def, Finset.sum_apply]
      rw [heq]; refine Submodule.sum_mem _ fun j hj ↦ ?_
      exact Submodule.smul_mem _ _
        (trigPolySpaceReal_mono (Finset.mem_range.mp hj) (ih j (Finset.mem_range.mp hj)).1)
    have hdiff : trigBasisFun k - trigGramSchmidt w k = otpOrthProj w k (trigBasisFun k) := by
      rw [trigGramSchmidt_eq_sub_otpOrthProj]; ring
    refine ⟨?_, hdiff ▸ hproj⟩; rw [trigGramSchmidt_eq_sub_otpOrthProj]
    exact Submodule.sub_mem _ (trigBasisFun_mem_trigPolySpaceReal (by omega))
      (trigPolySpaceReal_mono (by omega) hproj)
/-- Membership of `trigGramSchmidt w k` in `trigPolySpaceReal (k + 1)`. -/
theorem trigGramSchmidt_mem (w : ℝ → ℝ) (k : ℕ) :
    trigGramSchmidt w k ∈ trigPolySpaceReal (k + 1) := (trigGramSchmidt_mem_aux w k).1
/-- Lower-order residual `trigBasisFun k - trigGramSchmidt w k ∈ trigPolySpaceReal k`. -/
theorem trigBasisFun_sub_trigGramSchmidt_mem (w : ℝ → ℝ) (k : ℕ) :
    trigBasisFun k - trigGramSchmidt w k ∈ trigPolySpaceReal k := (trigGramSchmidt_mem_aux w k).2
/-- Continuity of `trigGramSchmidt w k`. -/
@[fun_prop] theorem continuous_trigGramSchmidt (w : ℝ → ℝ) (k : ℕ) :
    Continuous (trigGramSchmidt w k) :=
  continuous_of_mem_trigPolySpaceReal (trigGramSchmidt_mem w k)
/-- Nonvanishing of `trigGramSchmidt w k`. -/
theorem trigGramSchmidt_ne_zero (w : ℝ → ℝ) (k : ℕ) : trigGramSchmidt w k ≠ 0 := fun h0 ↦ by
  have hmem : trigBasisFun k ∈ trigPolySpaceReal k := by
    simpa [h0] using trigBasisFun_sub_trigGramSchmidt_mem w k
  rw [trigPolySpaceReal_eq_span_Iio] at hmem
  exact trigBasisFun_linearIndependent.notMem_span_image Set.self_notMem_Iio hmem
/-- Strict positivity of `otpNormSq w (trigGramSchmidt w k)`. -/
theorem IsPeriodicWeight.trigGramSchmidt_otpNormSq_pos {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    (k : ℕ) : 0 < otpNormSq w (trigGramSchmidt w k) :=
  hw.otpNormSq_pos (trigGramSchmidt_mem w k) (trigGramSchmidt_ne_zero w k)

private lemma otpInner_trigGramSchmidt_of_lt {w : ℝ → ℝ} (hw : IsPeriodicWeight w) :
    ∀ {k m : ℕ}, m < k → otpInner w (trigGramSchmidt w k) (trigGramSchmidt w m) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hmk
    have hsymm : ∀ j < k, j ≠ m →
        otpInner w (trigGramSchmidt w j) (trigGramSchmidt w m) = 0 := fun j hjk hjne ↦ by
      rcases lt_or_gt_of_ne hjne with hjm | hmj
      · rw [otpInner_comm]; exact ih m hmk hjm
      · exact ih j hjk hmj
    let term : ℕ → ℝ → ℝ := fun j ↦
      (otpInner w (trigBasisFun k) (trigGramSchmidt w j) /
        otpNormSq w (trigGramSchmidt w j)) • trigGramSchmidt w j
    have heq : trigGramSchmidt w k = trigBasisFun k - ∑ j ∈ Finset.range k, term j := by
      ext x; rw [trigGramSchmidt_eq]; simp [term, Finset.sum_apply, smul_eq_mul]
    have hterm_cont : ∀ j ∈ Finset.range k, Continuous (term j) := fun j _ ↦
      continuous_const.mul (continuous_trigGramSchmidt w j)
    have hsum_cont : Continuous (∑ j ∈ Finset.range k, term j) :=
      continuous_of_mem_trigPolySpaceReal <| Submodule.sum_mem (trigPolySpaceReal k) fun j hj ↦
        Submodule.smul_mem _ _
          (trigPolySpaceReal_mono (Finset.mem_range.mp hj) (trigGramSchmidt_mem w j))
    rw [heq, hw.otpInner_sub_left (continuous_trigBasisFun k) hsum_cont
        (continuous_trigGramSchmidt w m),
      hw.otpInner_sum_left (Finset.range k) hterm_cont (continuous_trigGramSchmidt w m)]
    have hsum : ∑ j ∈ Finset.range k, otpInner w (term j) (trigGramSchmidt w m) =
        otpInner w (trigBasisFun k) (trigGramSchmidt w m) := by
      rw [Finset.sum_eq_single m]
      · dsimp only [term]; rw [otpInner_smul_left, ← otpNormSq_eq_otpInner]
        exact div_mul_cancel₀ _ (hw.trigGramSchmidt_otpNormSq_pos m).ne'
      · intro j hj hne
        dsimp only [term]; rw [otpInner_smul_left, hsymm j (Finset.mem_range.mp hj) hne, mul_zero]
      · intro hni; exact absurd (Finset.mem_range.mpr hmk) hni
    rw [hsum, sub_self]

/-- Mutual orthogonality of `trigGramSchmidt w j` and `trigGramSchmidt w k` for `j ≠ k`. -/
theorem IsPeriodicWeight.otpInner_trigGramSchmidt_of_ne {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {j k : ℕ} (hjk : j ≠ k) : otpInner w (trigGramSchmidt w j) (trigGramSchmidt w k) = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [otpInner_comm]; exact otpInner_trigGramSchmidt_of_lt hw hlt
  · exact otpInner_trigGramSchmidt_of_lt hw hgt

/-- Equality of the Gram--Schmidt span and `trigPolySpaceReal k`. -/
theorem span_trigGramSchmidt_eq (w : ℝ → ℝ) (k : ℕ) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ trigGramSchmidt w j) = trigPolySpaceReal k := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact trigPolySpaceReal_mono (by omega) (trigGramSchmidt_mem w j)
  · rw [trigPolySpaceReal_eq_span_Iio, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    have hmem : trigBasisFun j ∈ Submodule.span ℝ (trigGramSchmidt w '' Set.Iic j) := by
      rw [show trigBasisFun j = trigGramSchmidt w j + ∑ i ∈ Finset.range j,
          (otpInner w (trigBasisFun j) (trigGramSchmidt w i) /
            otpNormSq w (trigGramSchmidt w i)) • trigGramSchmidt w i by
        ext x; rw [trigGramSchmidt_eq]; simp [Finset.sum_apply, smul_eq_mul]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩)
        (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, Set.mem_Iic.mpr (Finset.mem_range.mp hi).le, rfl⟩))
    refine (Submodule.span_mono ?_) hmem; rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, lt_of_le_of_lt (Set.mem_Iic.mp hi) (Set.mem_Iio.mp hj)⟩, rfl⟩

/-- Orthogonality of `trigGramSchmidt w k` to every element of `trigPolySpaceReal k`. -/
theorem IsPeriodicWeight.otpInner_trigGramSchmidt_mem {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {k : ℕ} {g : ℝ → ℝ} (hg : g ∈ trigPolySpaceReal k) :
    otpInner w (trigGramSchmidt w k) g = 0 := by
  rw [← span_trigGramSchmidt_eq w k, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, rfl⟩ := hg
  rw [show (∑ j : Fin k, c j • trigGramSchmidt w j) =
      ∑ j ∈ Finset.univ, c j • trigGramSchmidt w j from rfl,
    hw.otpInner_sum_right Finset.univ (g := fun j : Fin k ↦ c j • trigGramSchmidt w j)
      (continuous_trigGramSchmidt w k)
      fun j _ ↦ continuous_const.mul (continuous_trigGramSchmidt w j)]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [otpInner_smul_right, otpInner_trigGramSchmidt_of_lt hw j.2, mul_zero]

/-- Membership of `otpOrthProj w k f` in `trigPolySpaceReal k`. -/
theorem otpOrthProj_mem (w : ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ) :
    otpOrthProj w k f ∈ trigPolySpaceReal k := by
  rw [show otpOrthProj w k f = ∑ j ∈ Finset.range k,
      (otpInner w f (trigGramSchmidt w j) / otpNormSq w (trigGramSchmidt w j)) •
        trigGramSchmidt w j by ext x; simp [otpOrthProj_def, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (trigPolySpaceReal_mono (Finset.mem_range.mp hj) (trigGramSchmidt_mem w j))

/-- Orthogonality of the projection residual `f - otpOrthProj w k f` to `trigPolySpaceReal k`. -/
theorem IsPeriodicWeight.otpInner_sub_otpOrthProj_eq_zero {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {k : ℕ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : g ∈ trigPolySpaceReal k) :
    otpInner w (f - otpOrthProj w k f) g = 0 := by
  rw [← span_trigGramSchmidt_eq w k, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, rfl⟩ := hg
  have hproj_cont := continuous_of_mem_trigPolySpaceReal (otpOrthProj_mem w k f)
  rw [show (∑ j : Fin k, c j • trigGramSchmidt w j) =
      ∑ j ∈ Finset.univ, c j • trigGramSchmidt w j from rfl,
    hw.otpInner_sum_right Finset.univ (g := fun j : Fin k ↦ c j • trigGramSchmidt w j)
      (hf.sub hproj_cont) fun j _ ↦ continuous_const.mul (continuous_trigGramSchmidt w j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [otpInner_smul_right, hw.otpInner_sub_left hf hproj_cont (continuous_trigGramSchmidt w i)]
  have hsum : otpInner w (otpOrthProj w k f) (trigGramSchmidt w i) =
      otpInner w f (trigGramSchmidt w i) := by
    rw [show otpOrthProj w k f = ∑ j ∈ Finset.range k,
        (otpInner w f (trigGramSchmidt w j) / otpNormSq w (trigGramSchmidt w j)) •
          trigGramSchmidt w j by ext x; simp [otpOrthProj_def, Finset.sum_apply],
      hw.otpInner_sum_left (Finset.range k)
        (f := fun j ↦ (otpInner w f (trigGramSchmidt w j) /
          otpNormSq w (trigGramSchmidt w j)) • trigGramSchmidt w j)
        (fun j _ ↦ continuous_const.mul (continuous_trigGramSchmidt w j))
        (continuous_trigGramSchmidt w i), Finset.sum_eq_single (i : ℕ)]
    · rw [otpInner_smul_left, ← otpNormSq_eq_otpInner]
      exact div_mul_cancel₀ _ (hw.trigGramSchmidt_otpNormSq_pos i).ne'
    · intro j _ hne; rw [otpInner_smul_left, hw.otpInner_trigGramSchmidt_of_ne hne, mul_zero]
    · intro hni; exact absurd (Finset.mem_range.mpr i.2) hni
  rw [hsum, sub_self, mul_zero]

/-! ### 2. First and Second Kind Orthonormal and Monic OTPs -/

/-- Leading `cos(nx)` coefficient `α_n` of the `n`-th first-kind orthonormal OTP `ω_{2n}`. -/
noncomputable def firstKindLeadingCoeff (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (otpNormSq w (trigGramSchmidt w (2 * n - 1))))⁻¹

/-- The `n`-th first-kind orthonormal trigonometric polynomial `ω_{2n}` (`n ≥ 1`). -/
noncomputable def firstKindOTP (w : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  fun x ↦ firstKindLeadingCoeff w n * trigGramSchmidt w (2 * n - 1) x

/-- The `n`-th first-kind monic OTP `ϖ_{2n}` on `ℂ` (`n ≥ 1`), agreeing with `ω_{2n} / α_n` on
`ℝ`. -/
noncomputable def firstKindMonicOTP (w : ℝ → ℝ) (n : ℕ) : ℂ → ℂ :=
  complexifyTrigPoly (max 1 (2 * n)) (trigGramSchmidt w (2 * n - 1))

/-- Leading `sin(nx)` coefficient `β_n` of the `n`-th second-kind orthonormal OTP `ω_{2n+1}`. -/
noncomputable def secondKindLeadingCoeff (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (otpNormSq w (trigGramSchmidt w (2 * n))))⁻¹

/-- The `n`-th second-kind orthonormal trigonometric polynomial `ω_{2n+1}` (`n ≥ 1`). -/
noncomputable def secondKindOTP (w : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  fun x ↦ secondKindLeadingCoeff w n * trigGramSchmidt w (2 * n) x

/-- The `n`-th second-kind monic OTP `ϖ_{2n+1}` on `ℂ` (`n ≥ 1`), agreeing with `ω_{2n+1} / β_n` on
`ℝ`. -/
noncomputable def secondKindMonicOTP (w : ℝ → ℝ) (n : ℕ) : ℂ → ℂ :=
  complexifyTrigPoly (2 * n + 1) (trigGramSchmidt w (2 * n))

theorem firstKindLeadingCoeff_def (w : ℝ → ℝ) (n : ℕ) :
    firstKindLeadingCoeff w n = (Real.sqrt (otpNormSq w (trigGramSchmidt w (2 * n - 1))))⁻¹ := rfl
theorem firstKindOTP_def (w : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    firstKindOTP w n x = firstKindLeadingCoeff w n * trigGramSchmidt w (2 * n - 1) x := rfl
theorem firstKindMonicOTP_def (w : ℝ → ℝ) (n : ℕ) :
    firstKindMonicOTP w n =
      complexifyTrigPoly (max 1 (2 * n)) (trigGramSchmidt w (2 * n - 1)) := rfl
theorem secondKindLeadingCoeff_def (w : ℝ → ℝ) (n : ℕ) :
    secondKindLeadingCoeff w n = (Real.sqrt (otpNormSq w (trigGramSchmidt w (2 * n))))⁻¹ := rfl
theorem secondKindOTP_def (w : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    secondKindOTP w n x = secondKindLeadingCoeff w n * trigGramSchmidt w (2 * n) x := rfl
theorem secondKindMonicOTP_def (w : ℝ → ℝ) (n : ℕ) :
    secondKindMonicOTP w n = complexifyTrigPoly (2 * n + 1) (trigGramSchmidt w (2 * n)) := rfl
/-- Strict positivity of `firstKindLeadingCoeff w n` (`α_n > 0`). -/
theorem firstKindLeadingCoeff_pos {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ) :
    0 < firstKindLeadingCoeff w n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (hw.trigGramSchmidt_otpNormSq_pos _))
/-- Strict positivity of `secondKindLeadingCoeff w n` (`β_n > 0`). -/
theorem secondKindLeadingCoeff_pos {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ) :
    0 < secondKindLeadingCoeff w n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (hw.trigGramSchmidt_otpNormSq_pos _))
/-- Membership of `firstKindOTP w n` in `trigPolySpaceReal (2 * n)` (`n ≥ 1`). -/
theorem firstKindOTP_mem_trigPolySpaceReal (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    firstKindOTP w n ∈ trigPolySpaceReal (2 * n) := by
  have heq : firstKindOTP w n = firstKindLeadingCoeff w n • trigGramSchmidt w (2 * n - 1) := rfl
  rw [heq, show 2 * n = (2 * n - 1) + 1 by omega]
  exact Submodule.smul_mem _ _ (trigGramSchmidt_mem w _)
/-- Membership of `firstKindMonicOTP w n` in `trigPolySpaceComplex (2 * n)` (`n ≥ 1`). -/
theorem firstKindMonicOTP_mem_trigPolySpaceComplex (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    firstKindMonicOTP w n ∈ trigPolySpaceComplex (2 * n) := by
  rw [firstKindMonicOTP_def, show max 1 (2 * n) = 2 * n by omega]; exact complexifyTrigPoly_mem _
/-- Membership of `secondKindOTP w n` in `trigPolySpaceReal (2 * n + 1)`. -/
theorem secondKindOTP_mem_trigPolySpaceReal (w : ℝ → ℝ) (n : ℕ) :
    secondKindOTP w n ∈ trigPolySpaceReal (2 * n + 1) :=
  Submodule.smul_mem _ (secondKindLeadingCoeff w n) (trigGramSchmidt_mem w (2 * n))
/-- Membership of `secondKindMonicOTP w n` in `trigPolySpaceComplex (2 * n + 1)`. -/
theorem secondKindMonicOTP_mem_trigPolySpaceComplex (w : ℝ → ℝ) (n : ℕ) :
    secondKindMonicOTP w n ∈ trigPolySpaceComplex (2 * n + 1) := complexifyTrigPoly_mem _
/-- Continuity of `firstKindOTP w n`. -/
@[fun_prop] theorem continuous_firstKindOTP (w : ℝ → ℝ) (n : ℕ) :
    Continuous (firstKindOTP w n) := continuous_const.mul (continuous_trigGramSchmidt w _)
/-- Continuity of `secondKindOTP w n`. -/
@[fun_prop] theorem continuous_secondKindOTP (w : ℝ → ℝ) (n : ℕ) :
    Continuous (secondKindOTP w n) := continuous_const.mul (continuous_trigGramSchmidt w _)
/-- Leading-term decomposition `ω_{2n}(x) - α_n cos(nx) ∈ T_{2n-1}(ℝ)` (`n ≥ 1`). -/
theorem firstKindOTP_sub_leading_mem (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (fun x ↦ firstKindOTP w n x - firstKindLeadingCoeff w n * Real.cos (n * x)) ∈
      trigPolySpaceReal (2 * n - 1) := by
  rw [show (fun x ↦ firstKindOTP w n x - firstKindLeadingCoeff w n * Real.cos (n * x)) =
      -(firstKindLeadingCoeff w n •
        (trigBasisFun (2 * n - 1) - trigGramSchmidt w (2 * n - 1))) by
    ext x; simp [firstKindOTP_def, trigBasisFun_two_mul_sub_one hn]; ring]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (trigBasisFun_sub_trigGramSchmidt_mem w _))
/-- Leading-term decomposition `ω_{2n+1}(x) - β_n sin(nx) ∈ T_{2n}(ℝ)` (`n ≥ 1`). -/
theorem secondKindOTP_sub_leading_mem (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (fun x ↦ secondKindOTP w n x - secondKindLeadingCoeff w n * Real.sin (n * x)) ∈
      trigPolySpaceReal (2 * n) := by
  rw [show (fun x ↦ secondKindOTP w n x - secondKindLeadingCoeff w n * Real.sin (n * x)) =
      -(secondKindLeadingCoeff w n • (trigBasisFun (2 * n) - trigGramSchmidt w (2 * n))) by
    ext x; simp [secondKindOTP_def, trigBasisFun_two_mul hn]; ring]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (trigBasisFun_sub_trigGramSchmidt_mem w _))

private lemma firstKindMonicOTP_ofReal_eq_trigGramSchmidt (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    firstKindMonicOTP w n (x : ℂ) = (trigGramSchmidt w (2 * n - 1) x : ℂ) := by
  rw [firstKindMonicOTP_def, show max 1 (2 * n) = 2 * n by omega]
  exact complexifyTrigPoly_ofReal
    (show trigGramSchmidt w (2 * n - 1) ∈ trigPolySpaceReal (2 * n) by
      rw [show 2 * n = (2 * n - 1) + 1 by omega]; exact trigGramSchmidt_mem w _) x

/-- Agreement on `ℝ` of `firstKindMonicOTP` with `ω_{2n} / α_n` (`(1.11)`). -/
theorem firstKindMonicOTP_ofReal {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) : firstKindMonicOTP w n (x : ℂ) =
      ((firstKindOTP w n x / firstKindLeadingCoeff w n : ℝ) : ℂ) := by
  rw [firstKindMonicOTP_ofReal_eq_trigGramSchmidt w hn x, firstKindOTP_def,
    mul_div_cancel_left₀ _ (firstKindLeadingCoeff_pos hw n).ne']

private lemma secondKindMonicOTP_ofReal_eq_trigGramSchmidt (w : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    secondKindMonicOTP w n (x : ℂ) = (trigGramSchmidt w (2 * n) x : ℂ) :=
  complexifyTrigPoly_ofReal (trigGramSchmidt_mem w (2 * n)) x

/-- Agreement on `ℝ` of `secondKindMonicOTP` with `ω_{2n+1} / β_n`. -/
theorem secondKindMonicOTP_ofReal {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ) (x : ℝ) :
    secondKindMonicOTP w n (x : ℂ) =
      ((secondKindOTP w n x / secondKindLeadingCoeff w n : ℝ) : ℂ) := by
  rw [secondKindMonicOTP_ofReal_eq_trigGramSchmidt w n x, secondKindOTP_def,
    mul_div_cancel_left₀ _ (secondKindLeadingCoeff_pos hw n).ne']

private lemma complexifyTrigPoly_trigGramSchmidt_sub_mem (w : ℝ → ℝ) (k : ℕ) :
    (fun z ↦ complexifyTrigPoly (k + 1) (trigGramSchmidt w k) z - trigBasisFunComplex k z) ∈
      trigPolySpaceComplex k := by
  have hcoeff : trigCoeff k (trigGramSchmidt w k) = 1 := by
    have hc := trigCoeff_eq_zero_of_ge (trigBasisFun_sub_trigGramSchmidt_mem w k) le_rfl
    rw [trigCoeff_sub (continuous_trigBasisFun k) (continuous_trigGramSchmidt w k),
      trigCoeff_trigBasisFun, ite_eq_left rfl] at hc; linarith
  have heq : (fun z ↦ complexifyTrigPoly (k + 1) (trigGramSchmidt w k) z -
      trigBasisFunComplex k z) =
      complexifyTrigPoly k (trigGramSchmidt w k - trigBasisFun k) := by
    ext z
    rw [complexifyTrigPoly_succ, hcoeff, Complex.ofReal_one, one_mul, add_sub_cancel_right,
      complexifyTrigPoly_sub _ (continuous_trigGramSchmidt w k) (continuous_trigBasisFun k),
      complexifyTrigPoly_def, complexifyTrigPoly_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [trigCoeff_trigBasisFun, ite_eq_right (Finset.mem_range.mp hj).ne',
      Complex.ofReal_zero, zero_mul, sub_zero]
  rw [heq]; exact complexifyTrigPoly_mem _

/-- Monic leading-term decomposition `ϖ_{2n}(z) - cos(nz) ∈ T_{2n-1}(ℂ)` (`n ≥ 1`). -/
theorem firstKindMonicOTP_sub_cos_mem (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (fun z ↦ firstKindMonicOTP w n z - Complex.cos (n * z)) ∈
      trigPolySpaceComplex (2 * n - 1) := by
  have h := complexifyTrigPoly_trigGramSchmidt_sub_mem w (2 * n - 1)
  rwa [show (fun z ↦ complexifyTrigPoly (2 * n - 1 + 1) (trigGramSchmidt w (2 * n - 1)) z -
      trigBasisFunComplex (2 * n - 1) z) =
      fun z ↦ firstKindMonicOTP w n z - Complex.cos (n * z) by
    ext z; rw [firstKindMonicOTP_def, show max 1 (2 * n) = 2 * n - 1 + 1 by omega,
      trigBasisFunComplex_two_mul_sub_one hn]] at h

/-- Monic leading-term decomposition `ϖ_{2n+1}(z) - sin(nz) ∈ T_{2n}(ℂ)` (`n ≥ 1`). -/
theorem secondKindMonicOTP_sub_sin_mem (w : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (fun z ↦ secondKindMonicOTP w n z - Complex.sin (n * z)) ∈ trigPolySpaceComplex (2 * n) := by
  have h := complexifyTrigPoly_trigGramSchmidt_sub_mem w (2 * n)
  rwa [show (fun z ↦ complexifyTrigPoly (2 * n + 1) (trigGramSchmidt w (2 * n)) z -
      trigBasisFunComplex (2 * n) z) =
      fun z ↦ secondKindMonicOTP w n z - Complex.sin (n * z) by
    ext z; rw [secondKindMonicOTP_def, trigBasisFunComplex_two_mul hn]] at h

/-! ### 3. Orthogonality Relations and Converse Uniqueness -/

/-- Unit `L²(w)` normalization `⟨ω_{2n}, ω_{2n}⟩_w = 1` for `ω_{2n}`. -/
theorem otpNormSq_firstKindOTP {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ) :
    otpNormSq w (firstKindOTP w n) = 1 := by
  have heq : firstKindOTP w n = firstKindLeadingCoeff w n • trigGramSchmidt w (2 * n - 1) := rfl
  rw [heq, otpNormSq_smul, firstKindLeadingCoeff_def, inv_pow,
    Real.sq_sqrt (hw.trigGramSchmidt_otpNormSq_pos _).le]
  exact inv_mul_cancel₀ (hw.trigGramSchmidt_otpNormSq_pos _).ne'

/-- Unit `L²(w)` normalization `⟨ω_{2n+1}, ω_{2n+1}⟩_w = 1` for `ω_{2n+1}`. -/
theorem otpNormSq_secondKindOTP {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ) :
    otpNormSq w (secondKindOTP w n) = 1 := by
  have heq : secondKindOTP w n = secondKindLeadingCoeff w n • trigGramSchmidt w (2 * n) := rfl
  rw [heq, otpNormSq_smul, secondKindLeadingCoeff_def, inv_pow,
    Real.sq_sqrt (hw.trigGramSchmidt_otpNormSq_pos _).le]
  exact inv_mul_cancel₀ (hw.trigGramSchmidt_otpNormSq_pos _).ne'

/-- Relation `α_n² ‖ϖ_{2n}‖_w² = 1` for the first-kind leading coefficient. -/
theorem firstKindLeadingCoeff_sq_mul_otpNormSq_monic {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {n : ℕ} (hn : 1 ≤ n) : firstKindLeadingCoeff w n ^ 2 *
      otpNormSq w (fun x : ℝ ↦ (firstKindMonicOTP w n (x : ℂ)).re) = 1 := by
  rw [show (fun x : ℝ ↦ (firstKindMonicOTP w n (x : ℂ)).re) = trigGramSchmidt w (2 * n - 1) by
      ext x; rw [firstKindMonicOTP_ofReal_eq_trigGramSchmidt w hn x]; simp,
    firstKindLeadingCoeff_def, inv_pow, Real.sq_sqrt (hw.trigGramSchmidt_otpNormSq_pos _).le]
  exact inv_mul_cancel₀ (hw.trigGramSchmidt_otpNormSq_pos _).ne'

/-- Relation `β_n² ‖ϖ_{2n+1}‖_w² = 1` for the second-kind leading coefficient. -/
theorem secondKindLeadingCoeff_sq_mul_otpNormSq_monic {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    (n : ℕ) : secondKindLeadingCoeff w n ^ 2 *
      otpNormSq w (fun x : ℝ ↦ (secondKindMonicOTP w n (x : ℂ)).re) = 1 := by
  rw [show (fun x : ℝ ↦ (secondKindMonicOTP w n (x : ℂ)).re) = trigGramSchmidt w (2 * n) by
      ext x; rw [secondKindMonicOTP_ofReal_eq_trigGramSchmidt w n x]; simp,
    secondKindLeadingCoeff_def, inv_pow, Real.sq_sqrt (hw.trigGramSchmidt_otpNormSq_pos _).le]
  exact inv_mul_cancel₀ (hw.trigGramSchmidt_otpNormSq_pos _).ne'

/-- Orthogonality of `ω_{2n}` to `T_{2n-1}(ℝ)` (`(1.10)`). -/
theorem otpInner_firstKindOTP_mem {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    {g : ℝ → ℝ} (hg : g ∈ trigPolySpaceReal (2 * n - 1)) :
    otpInner w (firstKindOTP w n) g = 0 := by
  have heq : firstKindOTP w n = firstKindLeadingCoeff w n • trigGramSchmidt w (2 * n - 1) := rfl
  rw [heq, otpInner_smul_left, hw.otpInner_trigGramSchmidt_mem hg, mul_zero]

/-- Orthogonality of `ω_{2n}` to `cos(kx)` for `0 ≤ k < n` (`(1.9)`). -/
theorem otpInner_firstKindOTP_cos {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n k : ℕ} (hk : k < n) :
    otpInner w (firstKindOTP w n) (fun x ↦ Real.cos (k * x)) = 0 := by
  refine otpInner_firstKindOTP_mem hw ?_
  rcases k with _ | j
  · rw [show (fun x : ℝ ↦ Real.cos ((0 : ℕ) * x)) = trigBasisFun 0 by ext x; simp]
    exact trigBasisFun_mem_trigPolySpaceReal (by omega)
  · rw [show (fun x : ℝ ↦ Real.cos ((j + 1 : ℕ) * x)) = trigBasisFun (2 * j + 1) by
      ext x; rw [trigBasisFun_two_mul_add_one]]
    exact trigBasisFun_mem_trigPolySpaceReal (by omega)

/-- Orthogonality of `ω_{2n}` to `sin(kx)` for `k < n` (`(1.9)`). -/
theorem otpInner_firstKindOTP_sin {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n k : ℕ} (hk : k < n) :
    otpInner w (firstKindOTP w n) (fun x ↦ Real.sin (k * x)) = 0 := by
  rcases k with _ | j
  · rw [show (fun x : ℝ ↦ Real.sin ((0 : ℕ) * x)) = 0 by ext x; simp]; exact otpInner_zero_right _ _
  · refine otpInner_firstKindOTP_mem hw ?_
    rw [show (fun x : ℝ ↦ Real.sin ((j + 1 : ℕ) * x)) = trigBasisFun (2 * j + 2) by
      ext x; rw [trigBasisFun_two_mul_add_two]]
    exact trigBasisFun_mem_trigPolySpaceReal (by omega)

/-- Orthogonality of `ω_{2n+1}` to `T_{2n}(ℝ)`. -/
theorem otpInner_secondKindOTP_mem {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ)
    {g : ℝ → ℝ} (hg : g ∈ trigPolySpaceReal (2 * n)) :
    otpInner w (secondKindOTP w n) g = 0 := by
  have heq : secondKindOTP w n = secondKindLeadingCoeff w n • trigGramSchmidt w (2 * n) := rfl
  rw [heq, otpInner_smul_left, hw.otpInner_trigGramSchmidt_mem hg, mul_zero]

/-- Orthogonality of `ω_{2n+1}` to `cos(kx)` for `0 ≤ k ≤ n`. -/
theorem otpInner_secondKindOTP_cos {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n k : ℕ}
    (hk : k ≤ n) (hn : 1 ≤ n) :
    otpInner w (secondKindOTP w n) (fun x ↦ Real.cos (k * x)) = 0 := by
  refine otpInner_secondKindOTP_mem hw n ?_
  rcases k with _ | j
  · rw [show (fun x : ℝ ↦ Real.cos ((0 : ℕ) * x)) = trigBasisFun 0 by ext x; simp]
    exact trigBasisFun_mem_trigPolySpaceReal (by omega)
  · rw [show (fun x : ℝ ↦ Real.cos ((j + 1 : ℕ) * x)) = trigBasisFun (2 * j + 1) by
      ext x; rw [trigBasisFun_two_mul_add_one]]
    exact trigBasisFun_mem_trigPolySpaceReal (by omega)

/-- Orthogonality of `ω_{2n+1}` to `sin(kx)` for `k < n`. -/
theorem otpInner_secondKindOTP_sin {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n k : ℕ} (hk : k < n) :
    otpInner w (secondKindOTP w n) (fun x ↦ Real.sin (k * x)) = 0 := by
  rcases k with _ | j
  · rw [show (fun x : ℝ ↦ Real.sin ((0 : ℕ) * x)) = 0 by ext x; simp]; exact otpInner_zero_right _ _
  · refine otpInner_secondKindOTP_mem hw n ?_
    rw [show (fun x : ℝ ↦ Real.sin ((j + 1 : ℕ) * x)) = trigBasisFun (2 * j + 2) by
      ext x; rw [trigBasisFun_two_mul_add_two]]
    exact trigBasisFun_mem_trigPolySpaceReal (by omega)

/-- Mutual orthogonality of `ω_{2n}` and `ω_{2m}` for `n ≠ m` (`n, m ≥ 1`). -/
theorem otpInner_firstKindOTP_firstKindOTP_of_ne {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) :
    otpInner w (firstKindOTP w n) (firstKindOTP w m) = 0 := by
  change otpInner w (firstKindLeadingCoeff w n • trigGramSchmidt w (2 * n - 1))
    (firstKindLeadingCoeff w m • trigGramSchmidt w (2 * m - 1)) = 0
  rw [otpInner_smul_left, otpInner_smul_right, hw.otpInner_trigGramSchmidt_of_ne (by omega)]
  ring

/-- Mutual orthogonality of `ω_{2n+1}` and `ω_{2m+1}` for `n ≠ m`. -/
theorem otpInner_secondKindOTP_secondKindOTP_of_ne {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {n m : ℕ} (hnm : n ≠ m) : otpInner w (secondKindOTP w n) (secondKindOTP w m) = 0 := by
  change otpInner w (secondKindLeadingCoeff w n • trigGramSchmidt w (2 * n))
    (secondKindLeadingCoeff w m • trigGramSchmidt w (2 * m)) = 0
  rw [otpInner_smul_left, otpInner_smul_right, hw.otpInner_trigGramSchmidt_of_ne (by omega)]
  ring

/-- Orthogonality between `ω_{2n}` (`n ≥ 1`) and `ω_{2m+1}`. -/
theorem otpInner_firstKindOTP_secondKindOTP {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {n m : ℕ} (hn : 1 ≤ n) : otpInner w (firstKindOTP w n) (secondKindOTP w m) = 0 := by
  change otpInner w (firstKindLeadingCoeff w n • trigGramSchmidt w (2 * n - 1))
    (secondKindLeadingCoeff w m • trigGramSchmidt w (2 * m)) = 0
  rw [otpInner_smul_left, otpInner_smul_right, hw.otpInner_trigGramSchmidt_of_ne (by omega)]
  ring

private lemma trigGramSchmidt_eq_of_ortho_aux {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {k : ℕ} {f : ℝ → ℝ} (hf_sub : (f - trigBasisFun k) ∈ trigPolySpaceReal k)
    (hortho : ∀ g ∈ trigPolySpaceReal k, otpInner w f g = 0) : f = trigGramSchmidt w k := by
  have hd_mem : (f - trigGramSchmidt w k) ∈ trigPolySpaceReal k := by
    rw [show f - trigGramSchmidt w k =
        (f - trigBasisFun k) + (trigBasisFun k - trigGramSchmidt w k) by ring]
    exact Submodule.add_mem _ hf_sub (trigBasisFun_sub_trigGramSchmidt_mem w k)
  have hf_mem : f ∈ trigPolySpaceReal (k + 1) := by
    rw [show f = (f - trigBasisFun k) + trigBasisFun k by ring]
    exact Submodule.add_mem _ (trigPolySpaceReal_mono (by omega) hf_sub)
      (trigBasisFun_mem_trigPolySpaceReal (by omega))
  have hf_cont := continuous_of_mem_trigPolySpaceReal hf_mem
  have hd_norm : otpNormSq w (f - trigGramSchmidt w k) = 0 := by
    rw [otpNormSq_eq_otpInner, hw.otpInner_sub_left hf_cont (continuous_trigGramSchmidt w k)
      (hf_cont.sub (continuous_trigGramSchmidt w k)), hortho _ hd_mem,
      hw.otpInner_trigGramSchmidt_mem hd_mem, sub_zero]
  exact sub_eq_zero.mp (hw.eq_zero_of_mem_trigPolySpaceReal_of_otpNormSq_eq_zero hd_mem hd_norm)

private lemma normalized_trigGramSchmidt_eq_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {k : ℕ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_sub : (f - c • trigBasisFun k) ∈ trigPolySpaceReal k)
    (hortho : ∀ g ∈ trigPolySpaceReal k, otpInner w f g = 0) (hnorm : otpNormSq w f = 1) :
    f = (Real.sqrt (otpNormSq w (trigGramSchmidt w k)))⁻¹ • trigGramSchmidt w k ∧
      c = (Real.sqrt (otpNormSq w (trigGramSchmidt w k)))⁻¹ := by
  have hsc_sub : (c⁻¹ • f - trigBasisFun k) ∈ trigPolySpaceReal k := by
    rw [show c⁻¹ • f - trigBasisFun k = c⁻¹ • (f - c • trigBasisFun k) by
      ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']]
    exact Submodule.smul_mem _ _ hf_sub
  have hmonic : c⁻¹ • f = trigGramSchmidt w k :=
    trigGramSchmidt_eq_of_ortho_aux hw hsc_sub fun g hg ↦ by
      rw [otpInner_smul_left, hortho g hg, mul_zero]
  have hf_eq : f = c • trigGramSchmidt w k := by
    ext x; have hx := congrFun hmonic x
    simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; field_simp [hc.ne'] at hx ⊢; linarith
  have hc_sq : c ^ 2 * otpNormSq w (trigGramSchmidt w k) = 1 := by
    rw [← otpNormSq_smul, ← hf_eq, hnorm]
  let lc := (Real.sqrt (otpNormSq w (trigGramSchmidt w k)))⁻¹
  have hlc_pos : 0 < lc := inv_pos.mpr (Real.sqrt_pos.mpr (hw.trigGramSchmidt_otpNormSq_pos k))
  have hlc_sq : lc ^ 2 * otpNormSq w (trigGramSchmidt w k) = 1 := by
    rw [inv_pow, Real.sq_sqrt (hw.trigGramSchmidt_otpNormSq_pos k).le]
    exact inv_mul_cancel₀ (hw.trigGramSchmidt_otpNormSq_pos k).ne'
  have hc_eq : c = lc := (sq_eq_sq₀ hc.le hlc_pos.le).mp (by
    have hpos := (hw.trigGramSchmidt_otpNormSq_pos k).ne'; nlinarith)
  refine ⟨?_, hc_eq⟩; rw [hf_eq, hc_eq]

/-- Converse uniqueness of `ω_{2n}` from `T_{2n-1}(ℝ)` orthogonality and unit `L²(w)` norm. -/
theorem eq_firstKindOTP_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf_sub : (fun x ↦ f x - α * Real.cos (n * x)) ∈ trigPolySpaceReal (2 * n - 1))
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * n - 1), otpInner w f g = 0)
    (hnorm : otpNormSq w f = 1) :
    f = firstKindOTP w n ∧ α = firstKindLeadingCoeff w n := by
  have heq : f - α • trigBasisFun (2 * n - 1) = fun x ↦ f x - α * Real.cos (n * x) := by
    ext x; simp [trigBasisFun_two_mul_sub_one hn]
  exact normalized_trigGramSchmidt_eq_of_ortho hw hα (heq.symm ▸ hf_sub) hortho hnorm

/-- Converse uniqueness of `ω_{2n}` from the `cos(kx)` and `sin(kx)` orthogonality conditions. -/
theorem eq_firstKindOTP_of_ortho_cos_sin {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 1 ≤ n) {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf_sub : (fun x ↦ f x - α * Real.cos (n * x)) ∈ trigPolySpaceReal (2 * n - 1))
    (hcos : ∀ k < n, otpInner w f (fun x ↦ Real.cos (k * x)) = 0)
    (hsin : ∀ k < n, otpInner w f (fun x ↦ Real.sin (k * x)) = 0)
    (hnorm : otpNormSq w f = 1) :
    f = firstKindOTP w n ∧ α = firstKindLeadingCoeff w n := by
  have hf_mem : f ∈ trigPolySpaceReal (2 * n) := by
    rw [show f = (fun x ↦ f x - α * Real.cos (n * x)) + α • trigBasisFun (2 * n - 1) by
      ext x; simp [trigBasisFun_two_mul_sub_one hn]]
    exact Submodule.add_mem _ (trigPolySpaceReal_mono (by omega) hf_sub)
      (Submodule.smul_mem _ _ (trigBasisFun_mem_trigPolySpaceReal (by omega)))
  have hf_cont := continuous_of_mem_trigPolySpaceReal hf_mem
  refine eq_firstKindOTP_of_ortho hw hn hα hf_sub (fun g hg ↦ ?_) hnorm
  obtain ⟨m, hm⟩ : ∃ m, 2 * n - 1 = 2 * m + 1 ∧ n = m + 1 := ⟨n - 1, by omega, by omega⟩
  rw [hm.1, mem_trigPolySpaceReal_two_mul_add_one_iff] at hg; obtain ⟨a, b, hg_eq⟩ := hg
  rw [show g = ∑ k ∈ Finset.range (m + 1),
      (a k • (fun x ↦ Real.cos (k * x)) + b k • (fun x ↦ Real.sin (k * x))) by
      ext x; simp [hg_eq x, Finset.sum_apply],
    hw.otpInner_sum_right (Finset.range (m + 1))
      (g := fun k ↦ a k • (fun x ↦ Real.cos (k * x)) + b k • (fun x ↦ Real.sin (k * x)))
      hf_cont fun k _ ↦ by fun_prop]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < n := hm.2 ▸ Finset.mem_range.mp hk
  rw [hw.otpInner_add_right hf_cont (by fun_prop) (by fun_prop), otpInner_smul_right,
    otpInner_smul_right, hcos k hkn, hsin k hkn, mul_zero, mul_zero, add_zero]

/-- Converse uniqueness of `ω_{2n+1}` from `T_{2n}(ℝ)` orthogonality and unit `L²(w)` norm. -/
theorem eq_secondKindOTP_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf_sub : (fun x ↦ f x - β * Real.sin (n * x)) ∈ trigPolySpaceReal (2 * n))
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * n), otpInner w f g = 0)
    (hnorm : otpNormSq w f = 1) :
    f = secondKindOTP w n ∧ β = secondKindLeadingCoeff w n := by
  have heq : f - β • trigBasisFun (2 * n) = fun x ↦ f x - β * Real.sin (n * x) := by
    ext x; simp [trigBasisFun_two_mul hn]
  exact normalized_trigGramSchmidt_eq_of_ortho hw hβ (heq.symm ▸ hf_sub) hortho hnorm

/-- Converse uniqueness of `ϖ_{2n}` over `ℝ`. -/
theorem eq_firstKindMonicOTP_real_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_sub : (fun x ↦ f x - Real.cos (n * x)) ∈ trigPolySpaceReal (2 * n - 1))
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * n - 1), otpInner w f g = 0) :
    ∀ x : ℝ, (f x : ℂ) = firstKindMonicOTP w n x := by
  have heq_sub : f - trigBasisFun (2 * n - 1) = fun x ↦ f x - Real.cos (n * x) := by
    ext x; simp [trigBasisFun_two_mul_sub_one hn]
  have heq := trigGramSchmidt_eq_of_ortho_aux hw (heq_sub.symm ▸ hf_sub) hortho
  intro x; rw [firstKindMonicOTP_ofReal_eq_trigGramSchmidt w hn x, heq]

/-- Converse uniqueness of `ϖ_{2n+1}` over `ℝ`. -/
theorem eq_secondKindMonicOTP_real_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_sub : (fun x ↦ f x - Real.sin (n * x)) ∈ trigPolySpaceReal (2 * n))
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * n), otpInner w f g = 0) :
    ∀ x : ℝ, (f x : ℂ) = secondKindMonicOTP w n x := by
  have heq_sub : f - trigBasisFun (2 * n) = fun x ↦ f x - Real.sin (n * x) := by
    ext x; simp [trigBasisFun_two_mul hn]
  have heq := trigGramSchmidt_eq_of_ortho_aux hw (heq_sub.symm ▸ hf_sub) hortho
  intro x; rw [secondKindMonicOTP_ofReal_eq_trigGramSchmidt w n x, heq]

private lemma complex_monic_eq_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {k : ℕ}
    {F : ℂ → ℂ} (hF_sub : (F - trigBasisFunComplex k) ∈ trigPolySpaceComplex k)
    (hortho : ∀ g ∈ trigPolySpaceReal k,
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ) = 0) :
    F = complexifyTrigPoly (k + 1) (trigGramSchmidt w k) := by
  have hF_mem : F ∈ trigPolySpaceComplex (k + 1) := by
    rw [show F = (F - trigBasisFunComplex k) + trigBasisFunComplex k by ext z; simp]
    exact Submodule.add_mem _ (trigPolySpaceComplex_mono (by omega) hF_sub)
      (trigBasisFunComplex_mem_trigPolySpaceComplex (by omega))
  have hF_cont : Continuous fun x : ℝ ↦ F x :=
    (differentiable_of_mem_trigPolySpaceComplex hF_mem).continuous.comp Complex.continuous_ofReal
  have hre_im : ∀ g ∈ trigPolySpaceReal k,
      otpInner w (fun x ↦ (F x).re) g = 0 ∧ otpInner w (fun x ↦ (F x).im) g = 0 := fun g hg ↦ by
    have hmulC : MeasureTheory.IntegrableOn (fun x ↦ ((g x * w x : ℝ) : ℂ))
        (Set.Icc 0 (2 * Real.pi)) MeasureTheory.volume :=
      ContinuousLinearMap.integrable_comp Complex.ofRealCLM
        (hw.integrableOn_Icc_mul (continuous_of_mem_trigPolySpaceReal hg) 0 (2 * Real.pi))
    have hint_prod : IntervalIntegrable (fun x : ℝ ↦ F x * ((g x * w x : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
        ((hmulC.continuousOn_mul hF_cont.continuousOn isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self)
    have hre_map := Complex.reCLM.intervalIntegral_comp_comm hint_prod
    have him_map := Complex.imCLM.intervalIntegral_comp_comm hint_prod
    rw [hortho g hg, map_zero] at hre_map him_map
    exact ⟨(intervalIntegral.integral_congr fun x _ ↦ by
        simp [Complex.reCLM_apply, mul_assoc]).trans hre_map,
      (intervalIntegral.integral_congr fun x _ ↦ by
        simp [Complex.imCLM_apply, mul_assoc]).trans him_map⟩
  obtain ⟨hre_sub, him_sub⟩ := re_im_mem_trigPolySpaceReal_of_mem hF_sub
  have him_zero : (fun x : ℝ ↦ (F x).im) = 0 := by
    have him_eq : (fun x : ℝ ↦ (F x).im) = fun x : ℝ ↦ ((F - trigBasisFunComplex k) x).im := by
      ext x; simp [Complex.sub_im]
    have him_sub' : (fun x : ℝ ↦ (F x).im) ∈ trigPolySpaceReal k := him_eq.symm ▸ him_sub
    apply hw.eq_zero_of_mem_trigPolySpaceReal_of_otpNormSq_eq_zero him_sub'
    rw [otpNormSq_eq_otpInner]; exact (hre_im _ him_sub').2
  have hre_sub' : ((fun x : ℝ ↦ (F x).re) - trigBasisFun k) ∈ trigPolySpaceReal k := by
    have heq : (fun x : ℝ ↦ (F x).re) - trigBasisFun k =
        fun x : ℝ ↦ ((F - trigBasisFunComplex k) x).re := by ext x; simp [Complex.sub_re]
    exact heq.symm ▸ hre_sub
  have hre_eq := trigGramSchmidt_eq_of_ortho_aux hw hre_sub' fun g hg ↦ (hre_im g hg).1
  refine sub_eq_zero.mp (eq_zero_of_mem_trigPolySpaceComplex_of_ofReal
    (Submodule.sub_mem _ hF_mem (complexifyTrigPoly_mem _)) fun x ↦ ?_)
  rw [Pi.sub_apply, complexifyTrigPoly_ofReal (trigGramSchmidt_mem w k) x, ← hre_eq, sub_eq_zero]
  exact Complex.ext rfl (congrFun him_zero x)

/-- Converse uniqueness of the complex first-kind monic OTP `ϖ_{2n}` over `ℂ`. -/
theorem eq_firstKindMonicOTP_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 1 ≤ n) {F : ℂ → ℂ}
    (hF_sub : (fun z ↦ F z - Complex.cos (n * z)) ∈ trigPolySpaceComplex (2 * n - 1))
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * n - 1),
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ) = 0) :
    F = firstKindMonicOTP w n := by
  have heq : F - trigBasisFunComplex (2 * n - 1) = fun z ↦ F z - Complex.cos (n * z) := by
    ext z; simp [trigBasisFunComplex_two_mul_sub_one hn]
  have hres := complex_monic_eq_of_ortho hw (heq.symm ▸ hF_sub) hortho
  rwa [firstKindMonicOTP_def, show max 1 (2 * n) = 2 * n - 1 + 1 by omega]

/-- Converse uniqueness of the complex second-kind monic OTP `ϖ_{2n+1}` over `ℂ`. -/
theorem eq_secondKindMonicOTP_of_ortho {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {n : ℕ}
    (hn : 1 ≤ n) {F : ℂ → ℂ}
    (hF_sub : (fun z ↦ F z - Complex.sin (n * z)) ∈ trigPolySpaceComplex (2 * n))
    (hortho : ∀ g ∈ trigPolySpaceReal (2 * n),
      ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * w x : ℝ) : ℂ) = 0) :
    F = secondKindMonicOTP w n := by
  have heq : F - trigBasisFunComplex (2 * n) = fun z ↦ F z - Complex.sin (n * z) := by
    ext z; simp [trigBasisFunComplex_two_mul hn]
  exact complex_monic_eq_of_ortho hw (heq.symm ▸ hF_sub) hortho

/-! ### 4. Strip Domains and Analytic Periodic Weights -/

/-- The open rectangle strip `□_{a, b} = {z ∈ ℂ | Re z ∈ (0, 2π), Im z ∈ (a, b)}`. -/
def rectStrip (a b : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo 0 (2 * Real.pi) ∧ z.im ∈ Set.Ioo a b}
/-- The upper half-strip `□_{a, +∞} = {z ∈ ℂ | Re z ∈ (0, 2π), a < Im z}`. -/
def upperHalfStrip (a : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo 0 (2 * Real.pi) ∧ a < z.im}
/-- The lower half-strip `□_{-∞, b} = {z ∈ ℂ | Re z ∈ (0, 2π), Im z < b}`. -/
def lowerHalfStrip (b : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo 0 (2 * Real.pi) ∧ z.im < b}
/-- The full basic strip `□_{-∞, +∞} = {z ∈ ℂ | Re z ∈ (0, 2π)}`. -/
def fullStrip : Set ℂ := {z : ℂ | z.re ∈ Set.Ioo 0 (2 * Real.pi)}

@[simp, grind =] theorem mem_rectStrip {a b : ℝ} {z : ℂ} :
    z ∈ rectStrip a b ↔ z.re ∈ Set.Ioo 0 (2 * Real.pi) ∧ z.im ∈ Set.Ioo a b := Iff.rfl
@[simp, grind =] theorem mem_upperHalfStrip {a : ℝ} {z : ℂ} :
    z ∈ upperHalfStrip a ↔ z.re ∈ Set.Ioo 0 (2 * Real.pi) ∧ a < z.im := Iff.rfl
@[simp, grind =] theorem mem_lowerHalfStrip {b : ℝ} {z : ℂ} :
    z ∈ lowerHalfStrip b ↔ z.re ∈ Set.Ioo 0 (2 * Real.pi) ∧ z.im < b := Iff.rfl
@[simp, grind =] theorem mem_fullStrip {z : ℂ} :
    z ∈ fullStrip ↔ z.re ∈ Set.Ioo 0 (2 * Real.pi) := Iff.rfl

/-- Openness of `rectStrip a b`. -/
theorem isOpen_rectStrip (a b : ℝ) : IsOpen (rectStrip a b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
/-- Openness of `upperHalfStrip a`. -/
theorem isOpen_upperHalfStrip (a : ℝ) : IsOpen (upperHalfStrip a) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioi.preimage Complex.continuous_im)
/-- Openness of `lowerHalfStrip b`. -/
theorem isOpen_lowerHalfStrip (b : ℝ) : IsOpen (lowerHalfStrip b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Iio.preimage Complex.continuous_im)
/-- Openness of `fullStrip`. -/
theorem isOpen_fullStrip : IsOpen fullStrip := isOpen_Ioo.preimage Complex.continuous_re

/-- A strictly-positive `2π`-periodic analytic weight on `{z | |Im z| < ρ}` (`ρ > 0`). -/
def IsAnalyticPeriodicWeight (w : ℂ → ℂ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ Function.Periodic w (2 * Real.pi) ∧ DifferentiableOn ℂ w {z : ℂ | |z.im| < ρ} ∧
    (∀ z, |z.im| < ρ → w z ≠ 0) ∧ (∀ x : ℝ, 0 < (w x).re ∧ (w x).im = 0)

theorem isAnalyticPeriodicWeight_def (w : ℂ → ℂ) (ρ : ℝ) :
    IsAnalyticPeriodicWeight w ρ = (0 < ρ ∧ Function.Periodic w (2 * Real.pi) ∧
      DifferentiableOn ℂ w {z : ℂ | |z.im| < ρ} ∧
      (∀ z, |z.im| < ρ → w z ≠ 0) ∧ (∀ x : ℝ, 0 < (w x).re ∧ (w x).im = 0)) := rfl

@[simp, grind =] theorem isAnalyticPeriodicWeight_iff {w : ℂ → ℂ} {ρ : ℝ} :
    IsAnalyticPeriodicWeight w ρ ↔ 0 < ρ ∧ Function.Periodic w (2 * Real.pi) ∧
      DifferentiableOn ℂ w {z : ℂ | |z.im| < ρ} ∧
      (∀ z, |z.im| < ρ → w z ≠ 0) ∧ (∀ x : ℝ, 0 < (w x).re ∧ (w x).im = 0) := Iff.rfl

namespace IsAnalyticPeriodicWeight
/-- Positivity of the strip half-width `ρ`. -/
theorem rho_pos {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) : 0 < ρ := hw.1
/-- `2π`-periodicity of an analytic periodic weight. -/
theorem periodic {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    Function.Periodic w (2 * Real.pi) := hw.2.1
/-- Complex differentiability of `w` on `{z | |Im z| < ρ}`. -/
theorem differentiableOn {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ w {z : ℂ | |z.im| < ρ} := hw.2.2.1
/-- Nonvanishing of `w` on `{z | |Im z| < ρ}`. -/
theorem ne_zero {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) {z : ℂ}
    (hz : |z.im| < ρ) : w z ≠ 0 := hw.2.2.2.1 z hz
/-- Strict positivity of `(w x).re` on `ℝ`. -/
theorem re_pos {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) (x : ℝ) :
    0 < (w x).re := (hw.2.2.2.2 x).1
/-- Reality `(w x).im = 0` on `ℝ`. -/
theorem im_eq_zero {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) (x : ℝ) :
    (w x).im = 0 := (hw.2.2.2.2 x).2
/-- Complex differentiability of `w` on `rectStrip (-ρ) ρ` (`(1.12)`). -/
theorem differentiableOn_rectStrip {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ w (rectStrip (-ρ) ρ) :=
  hw.differentiableOn.mono fun _ hz ↦ abs_lt.mpr (mem_rectStrip.mp hz).2
/-- Continuity of `x ↦ (w x).re` on `ℝ`. -/
theorem continuous_ofReal {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    Continuous (fun x : ℝ ↦ (w x).re) :=
  Complex.continuous_re.comp <| hw.differentiableOn.continuousOn.comp_continuous
    Complex.continuous_ofReal fun x ↦ by simp [hw.rho_pos]
/-- Every strictly-positive analytic periodic weight restricts on `ℝ` to a `2π`-periodic weight. -/
theorem isPeriodicWeight {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    IsPeriodicWeight (fun x : ℝ ↦ (w x).re) := by
  refine ⟨fun x ↦ (hw.re_pos x).le, ?_, hw.continuous_ofReal.locallyIntegrable, ?_⟩
  · intro x; dsimp only
    rw [show ((x + 2 * Real.pi : ℝ) : ℂ) = (x : ℂ) + (2 * Real.pi : ℂ) by push_cast; rfl,
      hw.periodic (x : ℂ)]
  · exact intervalIntegral.integral_pos (by positivity) hw.continuous_ofReal.continuousOn
      (fun x _ ↦ (hw.re_pos x).le) ⟨0, Set.left_mem_Icc.mpr (by positivity), hw.re_pos 0⟩
end IsAnalyticPeriodicWeight

private lemma period_reduce_mem_thickening {ρ : ℝ} (z : ℂ) (hz : |z.im| < ρ) :
    ∃ k : ℤ, z - (k : ℂ) * (2 * Real.pi) ∈
      Metric.thickening ρ (Complex.ofReal '' Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  let k : ℤ := ⌊z.re / (2 * Real.pi)⌋; let x₀ : ℝ := z.re - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hx₀_ge : 0 ≤ x₀ := by
    have hmul := (mul_le_mul_iff_left₀ h2pi).mpr (Int.floor_le (z.re / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp only [x₀]; linarith
  have hx₀_lt : x₀ < 2 * Real.pi := by
    have hmul := (mul_lt_mul_iff_left₀ h2pi).mpr (Int.lt_floor_add_one (z.re / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ h2pi.ne', add_mul, one_mul] at hmul; dsimp only [x₀]; linarith
  have hz₀_dist : dist (z - (k : ℂ) * (2 * Real.pi)) (x₀ : ℂ) < ρ := by
    have hsub : (z - (k : ℂ) * (2 * Real.pi)) - (x₀ : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [x₀]
    rw [dist_eq_norm, hsub, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]; exact hz
  exact ⟨k, Metric.mem_thickening_iff.mpr ⟨(x₀ : ℂ), ⟨x₀, ⟨hx₀_ge, hx₀_lt.le⟩, rfl⟩, hz₀_dist⟩⟩

private lemma exists_strip_diff_ne_zero {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hRU : ∀ x : ℝ, (x : ℂ) ∈ U) (hper : Function.Periodic w (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ w U) (hpos : ∀ x : ℝ, 0 < (w x).re ∧ (w x).im = 0) :
    ∃ ρ > 0, DifferentiableOn ℂ w {z : ℂ | |z.im| < ρ} ∧ ∀ z : ℂ, |z.im| < ρ → w z ≠ 0 := by
  have hU_ne : IsOpen (U ∩ {z : ℂ | w z ≠ 0}) := by
    rw [isOpen_iff_mem_nhds]; rintro z ⟨hzU, hzw⟩
    exact Filter.inter_mem (hU.mem_nhds hzU)
      ((hdiff.continuousOn.continuousAt (hU.mem_nhds hzU)).eventually_ne hzw)
  have hKU : Complex.ofReal '' Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ U ∩ {z : ℂ | w z ≠ 0} := by
    rintro z ⟨x, _, rfl⟩; refine ⟨hRU x, fun hzx ↦ ?_⟩
    have hre : (w x).re = 0 := by rw [hzx, Complex.zero_re]
    linarith [(hpos x).1]
  obtain ⟨ρ, hρ_pos, hthick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hU_ne hKU
  refine ⟨ρ, hρ_pos, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨k, hz₀_mem⟩ := period_reduce_mem_thickening z hz
    have hdiff_at : DifferentiableAt ℂ (fun u : ℂ ↦ w (u - (k : ℂ) * (2 * Real.pi))) z :=
      (hdiff.differentiableAt (hU.mem_nhds (hthick hz₀_mem).1)).comp z
        ((differentiableAt_id).sub_const ((k : ℂ) * (2 * Real.pi)))
    have hfun : (fun u : ℂ ↦ w (u - (k : ℂ) * (2 * Real.pi))) = w := by
      ext u; simpa [sub_add_cancel] using (hper.int_mul k (u - (k : ℂ) * (2 * Real.pi))).symm
    rw [hfun] at hdiff_at; exact hdiff_at.differentiableWithinAt
  · obtain ⟨k, hz₀_mem⟩ := period_reduce_mem_thickening z hz
    have heq : w (z - (k : ℂ) * (2 * Real.pi)) = w z := by
      simpa [sub_add_cancel] using (hper.int_mul k (z - (k : ℂ) * (2 * Real.pi))).symm
    rw [← heq]; exact (hthick hz₀_mem).2

/-- Existence of a nonvanishing analyticity half-width `ρ > 0` for a `2π`-periodic function
analytic on an open neighborhood of `ℝ` and strictly positive on `ℝ`. -/
theorem exists_isAnalyticPeriodicWeight_of_open {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hRU : ∀ x : ℝ, (x : ℂ) ∈ U) (hper : Function.Periodic w (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ w U) (hpos : ∀ x : ℝ, 0 < (w x).re ∧ (w x).im = 0) :
    ∃ ρ > 0, IsAnalyticPeriodicWeight w ρ := by
  obtain ⟨ρ, hρ_pos, hdiff', hne⟩ := exists_strip_diff_ne_zero hU hRU hper hdiff hpos
  exact ⟨ρ, hρ_pos, hρ_pos, hper, hdiff', hne, hpos⟩

/-- Existence of a nonvanishing analyticity half-width `ρ > 0` (`ρ ≤ ρ₀`) for a `2π`-periodic
function analytic on `{z | |Im z| < ρ₀}` and strictly positive on `ℝ`. -/
theorem exists_isAnalyticPeriodicWeight_of_strip {w : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hper : Function.Periodic w (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ w {z : ℂ | |z.im| < ρ₀})
    (hpos : ∀ x : ℝ, 0 < (w x).re ∧ (w x).im = 0) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ IsAnalyticPeriodicWeight w ρ := by
  obtain ⟨ρ₁, hρ₁_pos, hdiff₁, hne₁⟩ := exists_strip_diff_ne_zero
    (isOpen_lt Complex.continuous_im.abs continuous_const) (fun x ↦ by simp [hρ₀]) hper hdiff hpos
  exact ⟨min ρ₁ ρ₀, lt_min hρ₁_pos hρ₀, min_le_right _ _, lt_min hρ₁_pos hρ₀, hper,
    hdiff₁.mono fun z (hz : |z.im| < min ρ₁ ρ₀) ↦ lt_of_lt_of_le hz (min_le_left _ _),
    fun z hz ↦ hne₁ z (lt_of_lt_of_le hz (min_le_left _ _)), hpos⟩

/-! ### 5. Non-Degenerate Analytic Periodic Weight Witnesses -/

/-- The constant weight `w(z) = 1` is an analytic periodic weight of strip width `ρ = 1`. -/
theorem isAnalyticPeriodicWeight_one : IsAnalyticPeriodicWeight (fun _ : ℂ ↦ (1 : ℂ)) 1 :=
  ⟨one_pos, fun _ ↦ rfl, (differentiable_const (1 : ℂ)).differentiableOn,
    fun _ _ ↦ one_ne_zero, fun _ ↦ ⟨one_pos, rfl⟩⟩

/-- The real constant weight `w(x) = 1` is a `2π`-periodic weight. -/
theorem isPeriodicWeight_one : IsPeriodicWeight (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa using IsAnalyticPeriodicWeight.isPeriodicWeight isAnalyticPeriodicWeight_one

private lemma trigGramSchmidt_one (k : ℕ) :
    trigGramSchmidt (fun _ : ℝ ↦ (1 : ℝ)) k = trigBasisFun k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    ext x; rw [trigGramSchmidt_eq]; dsimp only
    rw [Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j < k := Finset.mem_range.mp hj
      rw [ih j hjk, show otpInner (fun _ ↦ 1) (trigBasisFun k) (trigBasisFun j) = 0 by
        simp only [otpInner_def, mul_one]; rw [integral_trigBasisFun_mul]; simp [hjk.ne']]
      simp, sub_zero]

/-- For `w = 1`, the leading coefficient `α_n` of `ω_{2n}` is `π^{-1/2}` (`n ≥ 1`). -/
theorem firstKindLeadingCoeff_one {n : ℕ} (hn : 1 ≤ n) :
    firstKindLeadingCoeff (fun _ : ℝ ↦ (1 : ℝ)) n = (Real.pi)⁻¹.sqrt := by
  rw [firstKindLeadingCoeff_def, trigGramSchmidt_one, otpNormSq_eq_otpInner, otpInner_def]
  simp only [mul_one]; rw [integral_trigBasisFun_mul]
  simp [show 2 * n - 1 ≠ 0 by omega, Real.sqrt_inv]

private lemma integral_ofReal_trig_mul_one {k : ℕ} (f : ℂ → ℂ) {g : ℝ → ℝ}
    (hf : ∀ x : ℝ, f (x : ℂ) = (trigBasisFun k x : ℂ))
    (h0 : otpInner (fun _ : ℝ ↦ (1 : ℝ)) (trigBasisFun k) g = 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), f (x : ℂ) * ((g x * (1 : ℝ) : ℝ) : ℂ) = 0 := by
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), f (x : ℂ) * ((g x * (1 : ℝ) : ℝ) : ℂ)) =
      ((otpInner (fun _ : ℝ ↦ (1 : ℝ)) (trigBasisFun k) g : ℝ) : ℂ) by
    rw [otpInner_def, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hf x]; push_cast; ring, h0, Complex.ofReal_zero]

/-- For `w = 1`, the monic first-kind OTP `ϖ_{2n}(z)` is `cos(nz)` (`n ≥ 1`). -/
theorem firstKindMonicOTP_one {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    firstKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) n z = Complex.cos (n * z) := by
  have hsub : (fun z : ℂ ↦ Complex.cos (n * z) - Complex.cos (n * z)) ∈
      trigPolySpaceComplex (2 * n - 1) := by
    rw [show (fun z : ℂ ↦ Complex.cos (n * z) - Complex.cos (n * z)) = 0 by ext w; simp]
    exact (trigPolySpaceComplex (2 * n - 1)).zero_mem
  refine congrFun (eq_firstKindMonicOTP_of_ortho isPeriodicWeight_one hn hsub fun g hg ↦ ?_).symm z
  have h0 := isPeriodicWeight_one.otpInner_trigGramSchmidt_mem hg; rw [trigGramSchmidt_one] at h0
  exact integral_ofReal_trig_mul_one (fun w ↦ Complex.cos (n * w))
    (fun x ↦ by rw [trigBasisFun_two_mul_sub_one hn]; push_cast; rfl) h0

/-- For `w = 1`, the leading coefficient `β_n` of `ω_{2n+1}` is `π^{-1/2}` (`n ≥ 1`). -/
theorem secondKindLeadingCoeff_one {n : ℕ} (hn : 1 ≤ n) :
    secondKindLeadingCoeff (fun _ : ℝ ↦ (1 : ℝ)) n = (Real.pi)⁻¹.sqrt := by
  rw [secondKindLeadingCoeff_def, trigGramSchmidt_one, otpNormSq_eq_otpInner, otpInner_def]
  simp only [mul_one]; rw [integral_trigBasisFun_mul]; simp [show 2 * n ≠ 0 by omega, Real.sqrt_inv]

/-- For `w = 1`, the monic second-kind OTP `ϖ_{2n+1}(z)` is `sin(nz)` (`n ≥ 1`). -/
theorem secondKindMonicOTP_one {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    secondKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) n z = Complex.sin (n * z) := by
  have hsub : (fun z : ℂ ↦ Complex.sin (n * z) - Complex.sin (n * z)) ∈
      trigPolySpaceComplex (2 * n) := by
    rw [show (fun z : ℂ ↦ Complex.sin (n * z) - Complex.sin (n * z)) = 0 by ext w; simp]
    exact (trigPolySpaceComplex (2 * n)).zero_mem
  refine congrFun (eq_secondKindMonicOTP_of_ortho isPeriodicWeight_one hn hsub fun g hg ↦ ?_).symm z
  have h0 := isPeriodicWeight_one.otpInner_trigGramSchmidt_mem hg; rw [trigGramSchmidt_one] at h0
  exact integral_ofReal_trig_mul_one (fun w ↦ Complex.sin (n * w))
    (fun x ↦ by rw [trigBasisFun_two_mul hn]; push_cast; rfl) h0

/-- Explicit witness refuting `α_n² = 1`: for `w = 1`, `α_n² = π⁻¹ ≠ 1` (`n ≥ 1`). -/
theorem firstKindLeadingCoeff_one_sq_ne_one {n : ℕ} (hn : 1 ≤ n) :
    firstKindLeadingCoeff (fun _ : ℝ ↦ (1 : ℝ)) n ^ 2 ≠ 1 := by
  rw [firstKindLeadingCoeff_one hn, Real.sq_sqrt (by positivity)]
  exact ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three]))

/-- Non-constant analytic periodic weight witness: `w(z) = 2 + cos z` on `{z | |Im z| < 1 / 2}`.
-/
theorem isAnalyticPeriodicWeight_two_add_cos :
    IsAnalyticPeriodicWeight (fun z : ℂ ↦ 2 + Complex.cos z) (1 / 2) := by
  refine ⟨by norm_num, fun z ↦ by simp [Complex.cos_add_two_pi],
    ((differentiable_const (2 : ℂ)).add Complex.differentiable_cos).differentiableOn, ?_, ?_⟩
  · intro z hz
    have hre_exp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 : ‖Complex.exp (z * Complex.I)‖ < 2 := by
      rw [Complex.norm_exp, show (z * Complex.I).re = -z.im by simp]
      exact (Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hz).1])).trans_lt hre_exp
    have h2 : ‖Complex.exp (-z * Complex.I)‖ < 2 := by
      rw [Complex.norm_exp, show (-z * Complex.I).re = z.im by simp]
      exact (Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hz).2])).trans_lt hre_exp
    have hcos_lt : ‖Complex.cos z‖ < 2 := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]
    intro h0
    have hnorm : ‖Complex.cos z‖ = 2 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg]; norm_num
    linarith
  · intro x; dsimp only
    rw [show (2 : ℂ) + Complex.cos (x : ℂ) = ((2 + Real.cos x : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [Real.neg_one_le_cos x], rfl⟩

/-- The real non-constant function `w(x) = 2 + cos x` is a `2π`-periodic weight. -/
theorem isPeriodicWeight_two_add_cos : IsPeriodicWeight (fun x : ℝ ↦ 2 + Real.cos x) := by
  have h := IsAnalyticPeriodicWeight.isPeriodicWeight isAnalyticPeriodicWeight_two_add_cos
  rwa [show (fun x : ℝ ↦ ((2 : ℂ) + Complex.cos (x : ℂ)).re) = fun x : ℝ ↦ 2 + Real.cos x by
    ext x; rw [show (2 : ℂ) + Complex.cos (x : ℂ) = ((2 + Real.cos x : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]] at h

end Papers.arxiv_2103_03601

end
