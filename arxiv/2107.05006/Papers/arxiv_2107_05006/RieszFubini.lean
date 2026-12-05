module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Green's function related to a n order linear differential equation coupled
   to arbitrary linear non local boundary conditions", arXiv:2107.05006v1,
   https://arxiv.org/abs/2107.05006. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.TwoPointBVP.Green
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Riesz–Markov Extension and Fubini Commutation for Two-Point Green's Functions

This module provides the functional-analytic bridge needed to apply continuous linear functionals
`φ : StrongDual ℝ C(Set.Icc a b, ℝ)` under interval integrals against `ODE.twoPointGreen L M B`
for all differential orders `n ≥ 1` (including `n = 1`, where `twoPointGreen` has a unit jump
discontinuity along the diagonal `t = s`).

Using `MeasureTheory.signedRieszMarkovEquiv`, every `φ : StrongDual ℝ C(Set.Icc a b, ℝ)` is
extended canonically via its Jordan decomposition measures `(μ⁺, μ⁻)` to bounded Borel measurable
functions on `[a, b]`, coinciding with `φ` on `C(Set.Icc a b, ℝ)` (and in particular on
`ODE.twoPointGreen L M B · s` whenever `2 ≤ n`), commuting with integration against `σ ∈ C([a, b])`
via Fubini's theorem, and preserving sign for positive functionals. We also construct the
concrete integral and multi-point functional families from the introduction and examples of
`arXiv:2107.05006v1`.

## Main declarations

- `restrictCont`: canonical embedding of `ContinuousOn u (Set.Icc a b)` into `C(Set.Icc a b, ℝ)`.
- `twoPointGreenCont`: continuous section `t ↦ ODE.twoPointGreen L M B t s` when `2 ≤ n`.
- `twoPointGreenIntegralCont`: continuous function `t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ s`
  in `C(Set.Icc a b, ℝ)` for arbitrary order `n ≥ 1`.
- `rieszEval`: canonical Riesz–Markov extension of `StrongDual ℝ C(Set.Icc a b, ℝ)` to functions
  `Set.Icc a b → ℝ`.
- `rieszEval_continuousMap`, `rieszEval_twoPointGreen_eq_of_two_le`: exact agreement with `φ` on
  continuous functions and on `twoPointGreen` when `2 ≤ n`.
- `rieszEval_add`, `rieszEval_smul`, `rieszEval_nonneg`, `rieszEval_nonpos`: linearity and sign
  preservation for bounded measurable functions and positive functionals.
- `intervalIntegrable_rieszEval_twoPointGreen_mul`, `rieszEval_integral_twoPointGreen`:
  measurability, interval integrability, and Fubini commutation for `φ` applied to the Green
  integral `twoPointGreenIntegralCont L M B σ`.
- `integralNonlocalFunctional`, `rieszEval_integralNonlocalFunctional`: continuous linear
  integral operators $u \mapsto \int_c^d u(s) v(s)\, ds$ ($[c, d] \subseteq [a, b]$).
- `multipointNonlocalFunctional`, `diracNonlocalFunctional`, `rieszEval_diracNonlocalFunctional`,
  `rieszEval_multipointNonlocalFunctional`: multi-point and Dirac evaluation operators
  $u \mapsto \sum_k \varepsilon_k u(\nu_k)$.

## Source correspondence

Supports the Fubini step in Section 2 (`\label{th_Ci}`, equations `\eqref{e-G-delta}`,
`\eqref{e-G-delta2}`), the integral and multi-point functional examples in Sections 1–2, and the
$n = 1$ integral operator in Section 3 of `arXiv:2107.05006v1` under standard Lean axioms.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 sign-interval notes.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace Papers.arxiv_2107_05006

/-! ### Continuous Restriction and Riesz–Markov Extension -/

section RieszExtension

/-- View a function `u : ℝ → ℝ` that is continuous on `[a, b]` as an element of
`C(Set.Icc a b, ℝ)`. -/
def restrictCont {a b : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b)) :
    C(Set.Icc a b, ℝ) :=
  ⟨(Set.Icc a b).domRestrict u, hu.domRestrict⟩

/-- Definitional formula for `restrictCont`. -/
theorem restrictCont_def {a b : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b)) :
    restrictCont hu = ⟨(Set.Icc a b).domRestrict u, hu.domRestrict⟩ := by
  rfl

/-- Pointwise evaluation of `restrictCont`. -/
@[simp]
theorem restrictCont_apply {a b : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (x : Set.Icc a b) :
    restrictCont hu x = u x.1 := by
  rfl

/-- View `t ↦ ODE.twoPointGreen L M B t s` as an element of `C(Set.Icc a b, ℝ)` when `2 ≤ n`. -/
noncomputable def twoPointGreenCont {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (hn : 2 ≤ n) (s : Set.Icc a b) : C(Set.Icc a b, ℝ) :=
  restrictCont
    ((ODE.continuousOn_twoPointGreen_of_two_le L M B hn).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, s.2⟩)

/-- Pointwise evaluation of `twoPointGreenCont`. -/
@[simp]
theorem twoPointGreenCont_apply {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (hn : 2 ≤ n) (s t : Set.Icc a b) :
    twoPointGreenCont L M B hn s t = ODE.twoPointGreen L M B t.1 s.1 := by
  rfl

/-- Canonical Riesz–Markov extension of `φ : StrongDual ℝ C(Set.Icc a b, ℝ)` to arbitrary
functions `Set.Icc a b → ℝ`, via the Jordan decomposition of
`MeasureTheory.signedRieszMarkovEquiv φ`. -/
noncomputable def rieszEval {a b : ℝ} (φ : StrongDual ℝ C(Set.Icc a b, ℝ))
    (f : Set.Icc a b → ℝ) : ℝ :=
  let jd := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition
  (∫ x, f x ∂jd.posPart) - (∫ x, f x ∂jd.negPart)

/-- Definitional formula for `rieszEval`. -/
theorem rieszEval_def {a b : ℝ} (φ : StrongDual ℝ C(Set.Icc a b, ℝ)) (f : Set.Icc a b → ℝ) :
    rieszEval φ f =
      (∫ x, f x ∂ (MeasureTheory.signedRieszMarkovEquiv
        φ).toSignedMeasure.toJordanDecomposition.posPart) -
      (∫ x, f x ∂ (MeasureTheory.signedRieszMarkovEquiv
        φ).toSignedMeasure.toJordanDecomposition.negPart) := by
  rfl

/-- On continuous functions `f : C(Set.Icc a b, ℝ)`, `rieszEval φ f` agrees with `φ f`. -/
@[simp]
theorem rieszEval_continuousMap {a b : ℝ} (φ : StrongDual ℝ C(Set.Icc a b, ℝ))
    (f : C(Set.Icc a b, ℝ)) :
    rieszEval φ f = φ f := by
  rw [rieszEval_def, ← MeasureTheory.signedRieszMarkovEquiv_apply_integral φ f]

/-- For `u` continuous on `[a, b]`, `rieszEval φ` on `(Icc a b).domRestrict u` equals
`φ (restrictCont hu)`. -/
theorem rieszEval_restrictCont {a b : ℝ} (φ : StrongDual ℝ C(Set.Icc a b, ℝ))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b)) :
    rieszEval φ ((Set.Icc a b).domRestrict u) = φ (restrictCont hu) :=
  rieszEval_continuousMap φ (restrictCont hu)

/-- When `2 ≤ n`, `rieszEval φ` on `t ↦ ODE.twoPointGreen L M B t.1 s.1` coincides with direct
evaluation of `φ` on `twoPointGreenCont L M B hn s`. -/
theorem rieszEval_twoPointGreen_eq_of_two_le {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (hn : 2 ≤ n)
    (φ : StrongDual ℝ C(Set.Icc a b, ℝ)) (s : Set.Icc a b) :
    rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s.1) =
      φ (twoPointGreenCont L M B hn s) :=
  rieszEval_continuousMap φ (twoPointGreenCont L M B hn s)

/-- A positive continuous functional `φ` preserves nonnegativity under `rieszEval` for arbitrary
functions `g : Set.Icc a b → ℝ`. -/
theorem rieszEval_nonneg {a b : ℝ} {φ : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hpos : ∀ f : C(Set.Icc a b, ℝ), 0 ≤ f → 0 ≤ φ f)
    {g : Set.Icc a b → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ rieszEval φ g := by
  have hμ : 0 ≤ MeasureTheory.signedRieszMarkovEquiv φ :=
    (MeasureTheory.signedRieszMarkovEquiv_nonneg_iff φ).mpr hpos
  rw [rieszEval_def, MeasureTheory.RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ,
    integral_zero_measure, sub_zero]
  exact integral_nonneg hg

/-- A positive continuous functional `φ` preserves nonpositivity under `rieszEval` for arbitrary
functions `g : Set.Icc a b → ℝ`. -/
theorem rieszEval_nonpos {a b : ℝ} {φ : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hpos : ∀ f : C(Set.Icc a b, ℝ), 0 ≤ f → 0 ≤ φ f)
    {g : Set.Icc a b → ℝ} (hg : ∀ x, g x ≤ 0) :
    rieszEval φ g ≤ 0 := by
  have hμ : 0 ≤ MeasureTheory.signedRieszMarkovEquiv φ :=
    (MeasureTheory.signedRieszMarkovEquiv_nonneg_iff φ).mpr hpos
  rw [rieszEval_def, MeasureTheory.RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ,
    integral_zero_measure, sub_zero]
  exact integral_nonpos hg

private lemma integrable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hbdd
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma rieszEval_eq_of_signedMeasure_eq {a b : ℝ}
    {φ : StrongDual ℝ C(Set.Icc a b, ℝ)} {ρ₁ ρ₂ : Measure (Set.Icc a b)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hμ : MeasureTheory.signedRieszMarkovEquiv φ =
      MeasureTheory.RadonSignedMeasure.ofMeasure ρ₁ -
        MeasureTheory.RadonSignedMeasure.ofMeasure ρ₂)
    {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval φ f = (∫ x, f x ∂ρ₁) - (∫ x, f x ∂ρ₂) := by
  let μ := MeasureTheory.signedRieszMarkovEquiv φ
  let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hsum_meas : μp + ρ₂ = μn + ρ₁ := by
    refine Measure.ext fun s hs ↦ ?_
    have h1 : μ.toSignedMeasure s = μp.real s - μn.real s := by
      have hjd := congrArg (fun ν : SignedMeasure (Set.Icc a b) ↦ ν s)
        μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition
      simpa [μp, μn, JordanDecomposition.toSignedMeasure, sub_apply,
        Measure.toSignedMeasure_apply_measurable hs] using hjd.symm
    have h2 : μ.toSignedMeasure s = ρ₁.real s - ρ₂.real s := by
      have h' := congrArg (fun m : MeasureTheory.RadonSignedMeasure (Set.Icc a b) ↦ m s) hμ
      rw [← MeasureTheory.RadonSignedMeasure.coe_toSignedMeasure,
        MeasureTheory.RadonSignedMeasure.sub_apply,
        MeasureTheory.RadonSignedMeasure.ofMeasure_apply hs,
        MeasureTheory.RadonSignedMeasure.ofMeasure_apply hs] at h'
      exact h'
    have hreal : μp.real s + ρ₂.real s = μn.real s + ρ₁.real s := by linarith
    have hfin₁ : μp s + ρ₂ s ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top μp s, measure_ne_top ρ₂ s⟩
    have hfin₂ : μn s + ρ₁ s ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top μn s, measure_ne_top ρ₁ s⟩
    have heq_real : (μp s + ρ₂ s).toReal = (μn s + ρ₁ s).toReal := by
      rw [ENNReal.toReal_add (measure_ne_top μp s) (measure_ne_top ρ₂ s),
        ENNReal.toReal_add (measure_ne_top μn s) (measure_ne_top ρ₁ s)]
      exact hreal
    simpa [add_apply] using (ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂).mp heq_real
  have hi_p := integrable_of_bounded_measurable μp hf hbdd
  have hi_n := integrable_of_bounded_measurable μn hf hbdd
  have hi_1 := integrable_of_bounded_measurable ρ₁ hf hbdd
  have hi_2 := integrable_of_bounded_measurable ρ₂ hf hbdd
  have h_int : (∫ x, f x ∂μp) + (∫ x, f x ∂ρ₂) = (∫ x, f x ∂μn) + (∫ x, f x ∂ρ₁) := by
    rw [← integral_add_measure hi_p hi_2, hsum_meas, integral_add_measure hi_n hi_1]
  rw [rieszEval_def]
  change (∫ x, f x ∂μp) - (∫ x, f x ∂μn) = (∫ x, f x ∂ρ₁) - (∫ x, f x ∂ρ₂)
  linarith

/-- Zero linearity for `rieszEval`. -/
@[simp]
theorem rieszEval_zero {a b : ℝ} (f : Set.Icc a b → ℝ) :
    rieszEval (0 : StrongDual ℝ C(Set.Icc a b, ℝ)) f = 0 := by
  rw [rieszEval_def, map_zero, MeasureTheory.RadonSignedMeasure.toSignedMeasure_zero,
    SignedMeasure.toJordanDecomposition_zero]
  simp

/-- Negation linearity for `rieszEval`. -/
@[simp]
theorem rieszEval_neg {a b : ℝ} (φ : StrongDual ℝ C(Set.Icc a b, ℝ)) (f : Set.Icc a b → ℝ) :
    rieszEval (-φ) f = -rieszEval φ f := by
  let jd := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition
  rw [rieszEval_def, rieszEval_def, map_neg,
    MeasureTheory.RadonSignedMeasure.toSignedMeasure_neg,
    SignedMeasure.toJordanDecomposition_neg]
  change (∫ x, f x ∂jd.negPart) - (∫ x, f x ∂jd.posPart) =
    -((∫ x, f x ∂jd.posPart) - (∫ x, f x ∂jd.negPart))
  ring

/-- Additivity of `rieszEval` on bounded measurable functions on `[a, b]`. -/
theorem rieszEval_add {a b : ℝ} (φ₁ φ₂ : StrongDual ℝ C(Set.Icc a b, ℝ))
    {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval (φ₁ + φ₂) f = rieszEval φ₁ f + rieszEval φ₂ f := by
  let μ₁ := MeasureTheory.signedRieszMarkovEquiv φ₁
  let μ₂ := MeasureTheory.signedRieszMarkovEquiv φ₂
  let μ₁p := μ₁.toSignedMeasure.toJordanDecomposition.posPart
  let μ₁n := μ₁.toSignedMeasure.toJordanDecomposition.negPart
  let μ₂p := μ₂.toSignedMeasure.toJordanDecomposition.posPart
  let μ₂n := μ₂.toSignedMeasure.toJordanDecomposition.negPart
  let ρ₁ : Measure (Set.Icc a b) := μ₁p + μ₂p
  let ρ₂ : Measure (Set.Icc a b) := μ₁n + μ₂n
  have : IsFiniteMeasure ρ₁ := ⟨by
    simp only [ρ₁, FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩
  have : IsFiniteMeasure ρ₂ := ⟨by
    simp only [ρ₂, FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩
  have hμ : MeasureTheory.signedRieszMarkovEquiv (φ₁ + φ₂) =
      MeasureTheory.RadonSignedMeasure.ofMeasure ρ₁ -
        MeasureTheory.RadonSignedMeasure.ofMeasure ρ₂ := by
    rw [map_add]
    ext s hs
    simp only [MeasureTheory.RadonSignedMeasure.coe_toSignedMeasure,
      MeasureTheory.RadonSignedMeasure.sub_apply, MeasureTheory.RadonSignedMeasure.add_apply,
      MeasureTheory.RadonSignedMeasure.ofMeasure_apply hs]
    have hjd₁ := congrArg (fun ν : SignedMeasure (Set.Icc a b) ↦ ν s)
      μ₁.toSignedMeasure.toSignedMeasure_toJordanDecomposition
    have hjd₂ := congrArg (fun ν : SignedMeasure (Set.Icc a b) ↦ ν s)
      μ₂.toSignedMeasure.toSignedMeasure_toJordanDecomposition
    simp only [JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hs] at hjd₁ hjd₂
    change μ₁.toSignedMeasure s + μ₂.toSignedMeasure s = ρ₁.real s - ρ₂.real s
    have hρ₁ : ρ₁.real s = μ₁p.real s + μ₂p.real s := by
      simp only [ρ₁, measureReal_def, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s)
    have hρ₂ : ρ₂.real s = μ₁n.real s + μ₂n.real s := by
      simp only [ρ₂, measureReal_def, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.toReal_add (measure_ne_top _ s) (measure_ne_top _ s)
    rw [hρ₁, hρ₂, ← hjd₁, ← hjd₂]
    change (μ₁p.real s - μ₁n.real s) + (μ₂p.real s - μ₂n.real s) = _
    ring
  rw [rieszEval_eq_of_signedMeasure_eq hμ hf hbdd]
  have hi1p := integrable_of_bounded_measurable μ₁p hf hbdd
  have hi2p := integrable_of_bounded_measurable μ₂p hf hbdd
  have hi1n := integrable_of_bounded_measurable μ₁n hf hbdd
  have hi2n := integrable_of_bounded_measurable μ₂n hf hbdd
  change (∫ x, f x ∂(μ₁p + μ₂p)) - (∫ x, f x ∂(μ₁n + μ₂n)) = _
  rw [integral_add_measure hi1p hi2p, integral_add_measure hi1n hi2n, rieszEval_def, rieszEval_def]
  change ((∫ x, f x ∂μ₁p) + (∫ x, f x ∂μ₂p)) - ((∫ x, f x ∂μ₁n) + (∫ x, f x ∂μ₂n)) =
    ((∫ x, f x ∂μ₁p) - (∫ x, f x ∂μ₁n)) + ((∫ x, f x ∂μ₂p) - (∫ x, f x ∂μ₂n))
  ring

/-- Subtraction linearity for `rieszEval` on bounded measurable functions. -/
theorem rieszEval_sub {a b : ℝ} (φ₁ φ₂ : StrongDual ℝ C(Set.Icc a b, ℝ))
    {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval (φ₁ - φ₂) f = rieszEval φ₁ f - rieszEval φ₂ f := by
  rw [sub_eq_add_neg, rieszEval_add φ₁ (-φ₂) hf hbdd, rieszEval_neg, sub_eq_add_neg]

/-- Finite-sum linearity for `rieszEval` on bounded measurable functions. -/
theorem rieszEval_sum {a b : ℝ} {ι : Type*} (s : Finset ι)
    (φ : ι → StrongDual ℝ C(Set.Icc a b, ℝ))
    {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval (∑ k ∈ s, φ k) f = ∑ k ∈ s, rieszEval (φ k) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, rieszEval_add _ _ hf hbdd, ih]

/-- Scalar homogeneity of `rieszEval` on bounded measurable functions on `[a, b]`. -/
theorem rieszEval_smul {a b : ℝ} (c : ℝ) (φ : StrongDual ℝ C(Set.Icc a b, ℝ))
    {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval (c • φ) f = c * rieszEval φ f := by
  let μ := MeasureTheory.signedRieszMarkovEquiv φ
  let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
  by_cases hc : 0 ≤ c
  · let ρ₁ := ENNReal.ofReal c • μp
    let ρ₂ := ENNReal.ofReal c • μn
    have : IsFiniteMeasure ρ₁ := ⟨by
      simp only [ρ₁, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have : IsFiniteMeasure ρ₂ := ⟨by
      simp only [ρ₂, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hμ : MeasureTheory.signedRieszMarkovEquiv (c • φ) =
        MeasureTheory.RadonSignedMeasure.ofMeasure ρ₁ -
          MeasureTheory.RadonSignedMeasure.ofMeasure ρ₂ := by
      rw [map_smul]
      ext s hs
      simp only [MeasureTheory.RadonSignedMeasure.coe_toSignedMeasure,
        MeasureTheory.RadonSignedMeasure.sub_apply, MeasureTheory.RadonSignedMeasure.smul_apply,
        MeasureTheory.RadonSignedMeasure.ofMeasure_apply hs]
      have hjd := congrArg (fun ν : SignedMeasure (Set.Icc a b) ↦ ν s)
        μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition
      simp only [JordanDecomposition.toSignedMeasure, sub_apply,
        Measure.toSignedMeasure_apply_measurable hs] at hjd
      have hρ₁ : ρ₁.real s = c * μp.real s := by
        simp only [ρ₁, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc]
      have hρ₂ : ρ₂.real s = c * μn.real s := by
        simp only [ρ₂, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc]
      rw [hρ₁, hρ₂]
      change c * μ.toSignedMeasure s = _
      rw [← hjd]
      ring
    rw [rieszEval_eq_of_signedMeasure_eq hμ hf hbdd]
    change (∫ x, f x ∂(ENNReal.ofReal c • μp)) - (∫ x, f x ∂(ENNReal.ofReal c • μn)) = _
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hc, rieszEval_def]
    change c • (∫ x, f x ∂μp) - c • (∫ x, f x ∂μn) =
      c * ((∫ x, f x ∂μp) - (∫ x, f x ∂μn))
    simp only [smul_eq_mul]
    ring
  · have hc' : 0 ≤ -c := by linarith
    let ρ₁ := ENNReal.ofReal (-c) • μn
    let ρ₂ := ENNReal.ofReal (-c) • μp
    have : IsFiniteMeasure ρ₁ := ⟨by
      simp only [ρ₁, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have : IsFiniteMeasure ρ₂ := ⟨by
      simp only [ρ₂, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hμ : MeasureTheory.signedRieszMarkovEquiv (c • φ) =
        MeasureTheory.RadonSignedMeasure.ofMeasure ρ₁ -
          MeasureTheory.RadonSignedMeasure.ofMeasure ρ₂ := by
      rw [map_smul]
      ext s hs
      simp only [MeasureTheory.RadonSignedMeasure.coe_toSignedMeasure,
        MeasureTheory.RadonSignedMeasure.sub_apply, MeasureTheory.RadonSignedMeasure.smul_apply,
        MeasureTheory.RadonSignedMeasure.ofMeasure_apply hs]
      have hjd := congrArg (fun ν : SignedMeasure (Set.Icc a b) ↦ ν s)
        μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition
      simp only [JordanDecomposition.toSignedMeasure, sub_apply,
        Measure.toSignedMeasure_apply_measurable hs] at hjd
      have hρ₁ : ρ₁.real s = (-c) * μn.real s := by
        simp only [ρ₁, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc']
      have hρ₂ : ρ₂.real s = (-c) * μp.real s := by
        simp only [ρ₂, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc']
      rw [hρ₁, hρ₂]
      change c * μ.toSignedMeasure s = _
      rw [← hjd]
      ring
    rw [rieszEval_eq_of_signedMeasure_eq hμ hf hbdd]
    change (∫ x, f x ∂(ENNReal.ofReal (-c) • μn)) - (∫ x, f x ∂(ENNReal.ofReal (-c) • μp)) = _
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hc', rieszEval_def]
    change (-c) • (∫ x, f x ∂μn) - (-c) • (∫ x, f x ∂μp) =
      c * ((∫ x, f x ∂μp) - (∫ x, f x ∂μn))
    simp only [smul_eq_mul]
    ring

end RieszExtension

/-! ### Measurability, Boundedness, and Fubini Commutation for `ODE.twoPointGreen` -/

section GreenFubini

private noncomputable def twoPointGreenTail {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (t s : ℝ) : ℝ :=
  ∑ k : Fin n,
    (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ ODE.cauchyGreenKernel L M τ s) b) *
      ODE.omegaBasis L M B k t

private lemma continuous_fintype_sum {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Fintype ι] (f : ι → α → E)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : ι, f i t) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j).add ih

private lemma continuous_twoPointGreenTail {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) :
    Continuous (fun p : ℝ × ℝ ↦ twoPointGreenTail L M B p.1 p.2) := by
  refine continuous_fintype_sum _ fun k ↦ Continuous.mul ?_ ?_
  · refine continuous_fintype_sum _ fun j ↦ continuous_const.mul ?_
    exact (ODE.continuous_iteratedDeriv_cauchyGreenKernel L M j.isLt.le).comp
      (continuous_const.prodMk continuous_snd)
  · exact (ODE.contDiff_omegaBasis L M B k).continuous.comp continuous_fst

private lemma twoPointGreen_eq_sub_tail {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (t s : ℝ) :
    ODE.twoPointGreen L M B t s =
      (if s ≤ t then ODE.cauchyGreenKernel L M t s else 0) - twoPointGreenTail L M B t s :=
  ODE.twoPointGreen_def L M B t s

private lemma measurable_twoPointGreen_Icc {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) :
    Measurable (fun p : Set.Icc a b × Set.Icc a b ↦ ODE.twoPointGreen L M B p.1.1 p.2.1) := by
  have hfun : (fun p : Set.Icc a b × Set.Icc a b ↦ ODE.twoPointGreen L M B p.1.1 p.2.1) =
      fun p ↦ (if p.2.1 ≤ p.1.1 then ODE.cauchyGreenKernel L M p.1.1 p.2.1 else 0) -
        twoPointGreenTail L M B p.1.1 p.2.1 :=
    funext fun p ↦ twoPointGreen_eq_sub_tail L M B p.1.1 p.2.1
  rw [hfun]
  have hset : MeasurableSet {p : Set.Icc a b × Set.Icc a b | p.2.1 ≤ p.1.1} :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)).measurableSet
  have hker : Measurable (fun p : Set.Icc a b × Set.Icc a b ↦
      ODE.cauchyGreenKernel L M p.1.1 p.2.1) :=
    ((ODE.continuous_cauchyGreenKernel L M).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).measurable
  have htail : Measurable (fun p : Set.Icc a b × Set.Icc a b ↦
      twoPointGreenTail L M B p.1.1 p.2.1) :=
    ((continuous_twoPointGreenTail L M B).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).measurable
  exact (Measurable.ite hset hker measurable_const).sub htail

/-- Measurability of the section `t ↦ ODE.twoPointGreen L M B t.1 s` on `[a, b]`. -/
theorem measurable_twoPointGreen_left {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (s : ℝ) :
    Measurable (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) := by
  have hfun : (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) =
      fun t ↦ (if s ≤ t.1 then ODE.cauchyGreenKernel L M t.1 s else 0) -
        twoPointGreenTail L M B t.1 s :=
    funext fun t ↦ twoPointGreen_eq_sub_tail L M B t.1 s
  rw [hfun]
  have hset : MeasurableSet {t : Set.Icc a b | s ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
  have hker : Measurable (fun t : Set.Icc a b ↦ ODE.cauchyGreenKernel L M t.1 s) :=
    ((ODE.continuous_cauchyGreenKernel L M).comp
      (continuous_subtype_val.prodMk continuous_const)).measurable
  have htail : Measurable (fun t : Set.Icc a b ↦ twoPointGreenTail L M B t.1 s) :=
    ((continuous_twoPointGreenTail L M B).comp
      (continuous_subtype_val.prodMk continuous_const)).measurable
  exact (Measurable.ite hset hker measurable_const).sub htail

/-- Uniform bound on `|ODE.twoPointGreen L M B t.1 s.1|` over `[a, b] × [a, b]`. -/
theorem exists_bound_twoPointGreen_Icc {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) :
    ∃ C : ℝ, ∀ t s : Set.Icc a b, |ODE.twoPointGreen L M B t.1 s.1| ≤ C := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(a, a), ⟨le_rfl, L.hab.le⟩, ⟨le_rfl, L.hab.le⟩⟩
  obtain ⟨p₁, _, hp₁⟩ := hK.exists_isMaxOn hK_ne
    (ODE.continuous_cauchyGreenKernel L M).norm.continuousOn
  obtain ⟨p₂, _, hp₂⟩ := hK.exists_isMaxOn hK_ne
    (continuous_twoPointGreenTail L M B).norm.continuousOn
  refine ⟨‖ODE.cauchyGreenKernel L M p₁.1 p₁.2‖ + ‖twoPointGreenTail L M B p₂.1 p₂.2‖,
    fun t s ↦ ?_⟩
  rw [twoPointGreen_eq_sub_tail]
  have h1 : |if s.1 ≤ t.1 then ODE.cauchyGreenKernel L M t.1 s.1 else 0| ≤
      ‖ODE.cauchyGreenKernel L M p₁.1 p₁.2‖ := by
    split_ifs
    · simpa [Real.norm_eq_abs] using hp₁ (⟨t.2, s.2⟩ : (t.1, s.1) ∈ K)
    · simp
  have h2 : |twoPointGreenTail L M B t.1 s.1| ≤ ‖twoPointGreenTail L M B p₂.1 p₂.2‖ := by
    simpa [Real.norm_eq_abs] using hp₂ (⟨t.2, s.2⟩ : (t.1, s.1) ∈ K)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private noncomputable def iccVolume (a b : ℝ) : Measure (Set.Icc a b) :=
  Measure.comap Subtype.val volume

private instance instIsFiniteMeasureIccVolume (a b : ℝ) : IsFiniteMeasure (iccVolume a b) where
  measure_univ_lt_top := by
    rw [iccVolume,
      MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
      Set.image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top

private lemma intervalIntegral_eq_integral_iccVolume {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ s in a..b, f s) = ∫ s : Set.Icc a b, f s.1 ∂(iccVolume a b) := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hme := MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Set.Icc a b))
  have h := hme.integral_map (g := f) (μ := iccVolume a b)
  have hmap : Measure.map Subtype.val (iccVolume a b) = volume.restrict (Set.Icc a b) := by
    rw [iccVolume, hme.map_comap, Subtype.range_coe]
  rw [hmap] at h
  exact h

private lemma continuous_rieszEval_pos_neg_integrand {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun t s : Set.Icc a b ↦
      ODE.twoPointGreen L M B t.1 s.1 * σ s) (μ.prod (iccVolume a b)) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun t s : Set.Icc a b ↦
      ODE.twoPointGreen L M B t.1 s.1 * σ s) (μ.prod (iccVolume a b)) :=
    ((measurable_twoPointGreen_Icc L M B).mul
      ((σ.continuous.comp continuous_snd).measurable)).aestronglyMeasurable
  obtain ⟨C₁, hC₁⟩ := exists_bound_twoPointGreen_Icc L M B
  have hK : IsCompact (Set.univ : Set (Set.Icc a b)) := isCompact_univ
  have hne : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨a, left_mem_Icc.mpr L.hab.le⟩, trivial⟩
  obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hne σ.continuous.norm.continuousOn
  refine Integrable.of_bound hmeas (C₁ * ‖σ s₀‖) (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC₁ p.1 p.2)
    (by simpa [Real.norm_eq_abs] using hs₀ (Set.mem_univ p.2)) (abs_nonneg _)
    ((abs_nonneg _).trans (hC₁ p.1 p.2))

/-- For any `φ : StrongDual ℝ C(Set.Icc a b, ℝ)` and forcing `σ : C(Set.Icc a b, ℝ)`, the map
`s ↦ rieszEval φ (fun t ↦ ODE.twoPointGreen L M B t.1 s) * σ (Set.projIcc a b L.hab.le s)` is
interval integrable on `[a, b]`. -/
theorem intervalIntegrable_rieszEval_twoPointGreen_mul {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (φ : StrongDual ℝ C(Set.Icc a b, ℝ)) (σ : C(Set.Icc a b, ℝ)) :
    IntervalIntegrable
      (fun s ↦ rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
        σ (Set.projIcc a b L.hab.le s))
      volume a b := by
  let μp := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.posPart
  let μn := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.negPart
  let gIcc : Set.Icc a b → ℝ → ℝ := fun t s ↦ ODE.twoPointGreen L M B t.1 s
  have hg_meas :
      StronglyMeasurable (Function.uncurry fun t : Set.Icc a b ↦ fun s : ℝ ↦ gIcc t s) := by
    have hfun : (Function.uncurry fun t : Set.Icc a b ↦ fun s : ℝ ↦ gIcc t s) =
        fun p : Set.Icc a b × ℝ ↦
          (if p.2 ≤ p.1.1 then ODE.cauchyGreenKernel L M p.1.1 p.2 else 0) -
            twoPointGreenTail L M B p.1.1 p.2 :=
      funext fun p ↦ twoPointGreen_eq_sub_tail L M B p.1.1 p.2
    rw [hfun]
    have hset : MeasurableSet {p : Set.Icc a b × ℝ | p.2 ≤ p.1.1} :=
      (isClosed_le continuous_snd (continuous_subtype_val.comp continuous_fst)).measurableSet
    have hker : Measurable (fun p : Set.Icc a b × ℝ ↦ ODE.cauchyGreenKernel L M p.1.1 p.2) :=
      ((ODE.continuous_cauchyGreenKernel L M).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
    have htail : Measurable (fun p : Set.Icc a b × ℝ ↦ twoPointGreenTail L M B p.1.1 p.2) :=
      ((continuous_twoPointGreenTail L M B).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
    exact ((Measurable.ite hset hker measurable_const).sub htail).stronglyMeasurable
  have hsm_pos : StronglyMeasurable (fun s : ℝ ↦ ∫ t : Set.Icc a b, gIcc t s ∂μp) :=
    hg_meas.integral_prod_left
  have hsm_neg : StronglyMeasurable (fun s : ℝ ↦ ∫ t : Set.Icc a b, gIcc t s ∂μn) :=
    hg_meas.integral_prod_left
  have hsm : StronglyMeasurable
      (fun s ↦ rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
        σ (Set.projIcc a b L.hab.le s)) := by
    have heq : (fun s ↦ rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
        σ (Set.projIcc a b L.hab.le s)) =
        fun s ↦ ((∫ t : Set.Icc a b, gIcc t s ∂μp) - (∫ t : Set.Icc a b, gIcc t s ∂μn)) *
          σ (Set.projIcc a b L.hab.le s) := by
      funext s
      rw [rieszEval_def]
    rw [heq]
    exact (hsm_pos.sub hsm_neg).mul (σ.continuous.comp continuous_projIcc).stronglyMeasurable
  obtain ⟨C₁, hC₁⟩ := exists_bound_twoPointGreen_Icc L M B
  have hC₁_nonneg : 0 ≤ C₁ :=
    (abs_nonneg _).trans (hC₁ ⟨a, left_mem_Icc.mpr L.hab.le⟩ ⟨a, left_mem_Icc.mpr L.hab.le⟩)
  have hK : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr L.hab.le⟩
  obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hne
    (σ.continuous.comp continuous_projIcc).norm.continuousOn
  have hbound : ∀ s ∈ Set.Icc a b,
      ‖rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
        σ (Set.projIcc a b L.hab.le s)‖ ≤
      ((μp.real Set.univ + μn.real Set.univ) * C₁) * ‖σ (Set.projIcc a b L.hab.le s₀)‖ := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hriesz : |rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s)| ≤
        (μp.real Set.univ + μn.real Set.univ) * C₁ := by
      rw [rieszEval_def]
      have h1 : ‖∫ t : Set.Icc a b, gIcc t s ∂μp‖ ≤ C₁ * μp.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t ↦ by
          simpa [Real.norm_eq_abs, gIcc] using hC₁ t ⟨s, hs⟩)
      have h2 : ‖∫ t : Set.Icc a b, gIcc t s ∂μn‖ ≤ C₁ * μn.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t ↦ by
          simpa [Real.norm_eq_abs, gIcc] using hC₁ t ⟨s, hs⟩)
      rw [Real.norm_eq_abs] at h1 h2
      calc |∫ t : Set.Icc a b, gIcc t s ∂μp - ∫ t : Set.Icc a b, gIcc t s ∂μn|
          ≤ |∫ t : Set.Icc a b, gIcc t s ∂μp| + |∫ t : Set.Icc a b, gIcc t s ∂μn| := abs_sub _ _
        _ ≤ C₁ * μp.real Set.univ + C₁ * μn.real Set.univ := add_le_add h1 h2
        _ = (μp.real Set.univ + μn.real Set.univ) * C₁ := by ring
    exact mul_le_mul hriesz (by simpa [Real.norm_eq_abs] using hs₀ hs) (abs_nonneg _)
      (mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) hC₁_nonneg)
  refine ⟨?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (((μp.real Set.univ + μn.real Set.univ) * C₁) * ‖σ (Set.projIcc a b L.hab.le s₀)‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hbound s (Set.Ioc_subset_Icc_self hs)
  · rw [Set.Ioc_eq_empty L.hab.not_gt]
    exact integrableOn_empty

/-- View the Green integral
`t ↦ ∫ s in a..b, ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)` as an element of
`C(Set.Icc a b, ℝ)` for any differential order `n ≥ 1`. -/
noncomputable def twoPointGreenIntegralCont {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (σ : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) :=
  restrictCont (ODE.contDiffOn_integral_twoPointGreen L M B σ).continuousOn

/-- Definitional formula for `twoPointGreenIntegralCont`. -/
theorem twoPointGreenIntegralCont_def {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (σ : C(Set.Icc a b, ℝ)) :
    twoPointGreenIntegralCont L M B σ =
      restrictCont (ODE.contDiffOn_integral_twoPointGreen L M B σ).continuousOn := by
  rfl

/-- Pointwise evaluation of `twoPointGreenIntegralCont`. -/
@[simp]
theorem twoPointGreenIntegralCont_apply {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n)
    (M : ℝ) (B : ODE.TwoPointBC a b n) (σ : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    twoPointGreenIntegralCont L M B σ t =
      ∫ s in a..b, ODE.twoPointGreen L M B t.1 s * σ (Set.projIcc a b L.hab.le s) := by
  rfl

/-- **Fubini commutation for `ODE.twoPointGreen`.** Applying any continuous linear functional
`φ : StrongDual ℝ C(Set.Icc a b, ℝ)` to the Green integral `twoPointGreenIntegralCont L M B σ`
commutes with integration against `σ` via `rieszEval`. -/
theorem rieszEval_integral_twoPointGreen {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (φ : StrongDual ℝ C(Set.Icc a b, ℝ)) (σ : C(Set.Icc a b, ℝ)) :
    φ (twoPointGreenIntegralCont L M B σ) =
      ∫ s in a..b,
        rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
          σ (Set.projIcc a b L.hab.le s) := by
  let hv_cont := (ODE.contDiffOn_integral_twoPointGreen L M B σ).continuousOn
  let μp := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.posPart
  let μn := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.negPart
  have hp_eq : (∫ t : Set.Icc a b, restrictCont hv_cont t ∂μp) =
      ∫ t : Set.Icc a b,
        (∫ s : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂(iccVolume a b)) ∂μp := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [restrictCont_apply, intervalIntegral_eq_integral_iccVolume L.hab.le]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Set.projIcc_of_mem L.hab.le s.2]
  have hn_eq : (∫ t : Set.Icc a b, restrictCont hv_cont t ∂μn) =
      ∫ t : Set.Icc a b,
        (∫ s : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂(iccVolume a b)) ∂μn := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [restrictCont_apply, intervalIntegral_eq_integral_iccVolume L.hab.le]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Set.projIcc_of_mem L.hab.le s.2]
  have hLHS : φ (twoPointGreenIntegralCont L M B σ) =
      (∫ t : Set.Icc a b,
        (∫ s : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂(iccVolume a b)) ∂μp) -
      (∫ t : Set.Icc a b,
        (∫ s : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂(iccVolume a b)) ∂μn) := by
    rw [twoPointGreenIntegralCont_def, ← rieszEval_restrictCont φ hv_cont, rieszEval_def]
    change (∫ t : Set.Icc a b, restrictCont hv_cont t ∂μp) -
        (∫ t : Set.Icc a b, restrictCont hv_cont t ∂μn) = _
    rw [hp_eq, hn_eq]
  have hRHS : (∫ s in a..b,
        rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
          σ (Set.projIcc a b L.hab.le s)) =
      (∫ s : Set.Icc a b,
        (∫ t : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂μp) ∂(iccVolume a b)) -
      (∫ s : Set.Icc a b,
        (∫ t : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂μn) ∂(iccVolume a b)) := by
    rw [intervalIntegral_eq_integral_iccVolume L.hab.le]
    have hfun : (fun s : Set.Icc a b ↦
        rieszEval φ (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s.1) *
          σ (Set.projIcc a b L.hab.le s.1)) =
        fun s : Set.Icc a b ↦
          (∫ t : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂μp) -
          (∫ t : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂μn) := by
      ext s
      rw [Set.projIcc_of_mem L.hab.le s.2, rieszEval_def, sub_mul,
        ← integral_mul_const (σ s) (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s.1),
        ← integral_mul_const (σ s) (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s.1)]
    rw [hfun]
    have hint_p : Integrable
        (fun s : Set.Icc a b ↦ ∫ t : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂μp)
        (iccVolume a b) :=
      (continuous_rieszEval_pos_neg_integrand L M B σ μp).integral_prod_right
    have hint_n : Integrable
        (fun s : Set.Icc a b ↦ ∫ t : Set.Icc a b, ODE.twoPointGreen L M B t.1 s.1 * σ s ∂μn)
        (iccVolume a b) :=
      (continuous_rieszEval_pos_neg_integrand L M B σ μn).integral_prod_right
    exact integral_sub hint_p hint_n
  rw [hLHS, hRHS]
  have hswap_p := integral_integral_swap (continuous_rieszEval_pos_neg_integrand L M B σ μp)
  have hswap_n := integral_integral_swap (continuous_rieszEval_pos_neg_integrand L M B σ μn)
  rw [hswap_p, hswap_n]

end GreenFubini

/-! ### Concrete Nonlocal Functional Families (Integral and Multi-Point) -/

section ConcreteFunctionals

/-- Weighted integral nonlocal operator $u \mapsto \int_c^d u(s) v(s)\, ds$ on
$C([a, b], \mathbb{R})$ for a subinterval $[c, d] \subseteq [a, b]$ ($a \le c \le d \le b$) and
weight $v \in C([c, d], \mathbb{R})$. -/
noncomputable def integralNonlocalFunctional {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) (v : C(Set.Icc c d, ℝ)) : StrongDual ℝ C(Set.Icc a b, ℝ) :=
  let hab : a ≤ b := hac.trans (hcd.trans hdb)
  let Φ : C(Set.Icc a b, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        ∫ s in c..d, u (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s)
      map_add' := fun u₁ u₂ ↦ by
        have h1 : IntervalIntegrable
            (fun s ↦ u₁ (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s)) volume c d :=
          ((u₁.continuous.comp continuous_projIcc).mul
            (v.continuous.comp continuous_projIcc)).intervalIntegrable c d
        have h2 : IntervalIntegrable
            (fun s ↦ u₂ (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s)) volume c d :=
          ((u₂.continuous.comp continuous_projIcc).mul
            (v.continuous.comp continuous_projIcc)).intervalIntegrable c d
        have hsum : (fun s ↦ (u₁ + u₂) (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s)) =
            fun s ↦ u₁ (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s) +
              u₂ (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s) := by
          ext s
          simp [add_mul]
        rw [hsum]
        exact intervalIntegral.integral_add h1 h2
      map_smul' := fun r u ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact intervalIntegral.integral_const_mul r _ }
  LinearMap.mkContinuous Φ ((d - c) * ‖v‖) fun u ↦ by
    have hnorm : ∀ s ∈ Set.uIoc c d,
        ‖u (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s)‖ ≤ ‖u‖ * ‖v‖ := by
      intro s _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm u _)
        (ContinuousMap.norm_coe_le_norm v _) (abs_nonneg _) (norm_nonneg u)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at h
    calc |Φ u| ≤ ‖u‖ * ‖v‖ * (d - c) := h
      _ = ((d - c) * ‖v‖) * ‖u‖ := by ring

/-- Pointwise evaluation formula for `integralNonlocalFunctional`. -/
@[simp]
theorem integralNonlocalFunctional_apply {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (v : C(Set.Icc c d, ℝ)) (u : C(Set.Icc a b, ℝ)) :
    integralNonlocalFunctional hac hcd hdb v u =
      ∫ s in c..d, u (Set.projIcc a b (hac.trans (hcd.trans hdb)) s) *
        v (Set.projIcc c d hcd s) := by
  rfl

private lemma signedRieszMarkovEquiv_integralNonlocal_nonneg {a b c d : ℝ} (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) (v : C(Set.Icc c d, ℝ)) (hv : ∀ x, 0 ≤ v x) :
    ∃ (ρ : Measure (Set.Icc a b)) (_ : IsFiniteMeasure ρ),
      MeasureTheory.signedRieszMarkovEquiv (integralNonlocalFunctional hac hcd hdb v) =
        MeasureTheory.RadonSignedMeasure.ofMeasure ρ ∧
      ∀ (f : Set.Icc a b → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        (∫ x, f x ∂ρ) =
          ∫ s in c..d, f (Set.projIcc a b (hac.trans (hcd.trans hdb)) s) *
            v (Set.projIcc c d hcd s) := by
  let hab : a ≤ b := hac.trans (hcd.trans hdb)
  let S : Set (Set.Icc a b) := {x : Set.Icc a b | x.1 ∈ Set.Icc c d}
  let w : Set.Icc a b → ℝ≥0∞ := fun x ↦
    if hx : x.1 ∈ Set.Icc c d then ENNReal.ofReal (v ⟨x.1, hx⟩) else 0
  let ρ : Measure (Set.Icc a b) := (iccVolume a b).withDensity w
  have hS_meas : MeasurableSet S := (isClosed_Icc.preimage continuous_subtype_val).measurableSet
  have hw_meas : Measurable w := by
    have hcont : Measurable
        (fun x : Set.Icc a b ↦ ENNReal.ofReal (v (Set.projIcc c d hcd x.1))) :=
      (ENNReal.continuous_ofReal.comp
        (v.continuous.comp (continuous_projIcc.comp continuous_subtype_val))).measurable
    have hweq : w = fun x : Set.Icc a b ↦
        if x.1 ∈ Set.Icc c d then ENNReal.ofReal (v (Set.projIcc c d hcd x.1)) else 0 := by
      ext x
      dsimp only [w]
      split_ifs with hx
      · congr 2
        exact (Set.projIcc_of_mem hcd hx).symm
      · rfl
    rw [hweq]
    exact Measurable.ite hS_meas hcont measurable_const
  have hw_lt_top : ∀ᵐ x ∂(iccVolume a b), w x < ∞ :=
    Filter.Eventually.of_forall fun x ↦ by
      dsimp only [w]
      split_ifs <;> simp
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∀ x : Set.Icc a b, w x ≤ ENNReal.ofReal ‖v‖ := fun x ↦ by
      dsimp only [w]
      split_ifs with hx
      · exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm v ⟨x.1, hx⟩))
      · exact bot_le
    calc (∫⁻ x, w x ∂(iccVolume a b))
        ≤ ∫⁻ _, ENNReal.ofReal ‖v‖ ∂(iccVolume a b) := lintegral_mono hle
      _ = ENNReal.ofReal ‖v‖ * (iccVolume a b) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint_eq : ∀ (f : Set.Icc a b → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      (∫ x, f x ∂ρ) =
        ∫ s in c..d, f (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s) := by
    intro f _ _
    let F : ℝ → ℝ := fun s ↦ f (Set.projIcc a b hab s) * v (Set.projIcc c d hcd s)
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top]
    have hfun : (fun x : Set.Icc a b ↦ (w x).toReal • f x) =
        fun x : Set.Icc a b ↦ (Set.Icc c d).indicator F x.1 := by
      ext x
      dsimp only [w, F]
      by_cases hx : x.1 ∈ Set.Icc c d
      · rw [Set.indicator_of_mem hx, Set.projIcc_of_mem hab x.2, Set.projIcc_of_mem hcd hx]
        split_ifs
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hv _)]
        change v ⟨x.1, hx⟩ * f x = f x * v ⟨x.1, hx⟩
        ring
      · rw [Set.indicator_of_notMem hx]
        split_ifs
        simp
    rw [hfun, ← intervalIntegral_eq_integral_iccVolume hab,
      intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc hac hdb),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  refine ⟨ρ, hρ_fin, ?_, hint_eq⟩
  have heq_dual : MeasureTheory.signedRieszMarkovEquiv.symm
      (MeasureTheory.RadonSignedMeasure.ofMeasure ρ) =
        integralNonlocalFunctional hac hcd hdb v := by
    ext u
    rw [MeasureTheory.signedRieszMarkovEquiv_symm_ofMeasure, integralNonlocalFunctional_apply]
    exact hint_eq u u.continuous.measurable ⟨‖u‖, fun x ↦ by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u x⟩
  rw [← heq_dual]
  exact (MeasureTheory.signedRieszMarkovEquiv (K := Set.Icc a b)).apply_symm_apply _

private lemma intervalIntegrable_bounded_measurable_mul_cont {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    (w : C(Set.Icc c d, ℝ)) :
    IntervalIntegrable (fun s ↦ f (Set.projIcc a b hab s) * w (Set.projIcc c d hcd s))
      volume c d := by
  obtain ⟨C, hC⟩ := hbdd
  have hsm : StronglyMeasurable (fun s ↦ f (Set.projIcc a b hab s) * w (Set.projIcc c d hcd s)) :=
    ((hf.comp continuous_projIcc.measurable).stronglyMeasurable).mul
      (w.continuous.comp continuous_projIcc).stronglyMeasurable
  refine ⟨?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) := ⟨by simp⟩
    refine Integrable.of_bound hsm.aestronglyMeasurable (max C 0 * ‖w‖)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC _).trans (le_max_left _ _))
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm w _)
      (abs_nonneg _) (le_max_right C 0)
  · rw [Set.Ioc_eq_empty hcd.not_gt]
    exact integrableOn_empty

/-- Explicit integral formula for `rieszEval (integralNonlocalFunctional hac hcd hdb v) f`
on bounded measurable functions `f : Set.Icc a b → ℝ` (for any weight `v : C(Set.Icc c d, ℝ)`). -/
theorem rieszEval_integralNonlocalFunctional {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) (v : C(Set.Icc c d, ℝ))
    {f : Set.Icc a b → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval (integralNonlocalFunctional hac hcd hdb v) f =
      ∫ s in c..d, f (Set.projIcc a b (hac.trans (hcd.trans hdb)) s) *
        v (Set.projIcc c d hcd s) := by
  let hab : a ≤ b := hac.trans (hcd.trans hdb)
  let vPos : C(Set.Icc c d, ℝ) := v ⊔ 0
  let vNeg : C(Set.Icc c d, ℝ) := (-v) ⊔ 0
  have hvPos : ∀ x, 0 ≤ vPos x := fun x ↦ le_max_right (v x) 0
  have hvNeg : ∀ x, 0 ≤ vNeg x := fun x ↦ le_max_right (-v x) 0
  have hv_eq : v = vPos - vNeg := by
    ext x
    change v x = max (v x) 0 - max (-v x) 0
    rcases le_total 0 (v x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hfunc_sub : integralNonlocalFunctional hac hcd hdb v =
      integralNonlocalFunctional hac hcd hdb vPos -
        integralNonlocalFunctional hac hcd hdb vNeg := by
    ext u
    simp only [sub_apply, integralNonlocalFunctional_apply]
    have h1 : IntervalIntegrable
        (fun s ↦ u (Set.projIcc a b hab s) * vPos (Set.projIcc c d hcd s)) volume c d :=
      ((u.continuous.comp continuous_projIcc).mul
        (vPos.continuous.comp continuous_projIcc)).intervalIntegrable c d
    have h2 : IntervalIntegrable
        (fun s ↦ u (Set.projIcc a b hab s) * vNeg (Set.projIcc c d hcd s)) volume c d :=
      ((u.continuous.comp continuous_projIcc).mul
        (vNeg.continuous.comp continuous_projIcc)).intervalIntegrable c d
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hvx := congrArg (fun g : C(Set.Icc c d, ℝ) ↦ g (Set.projIcc c d hcd s)) hv_eq
    change v (Set.projIcc c d hcd s) =
      vPos (Set.projIcc c d hcd s) - vNeg (Set.projIcc c d hcd s) at hvx
    rw [hvx, mul_sub]
  obtain ⟨ρ₁, hfin₁, hμ₁, hint₁⟩ :=
    signedRieszMarkovEquiv_integralNonlocal_nonneg hac hcd hdb vPos hvPos
  obtain ⟨ρ₂, hfin₂, hμ₂, hint₂⟩ :=
    signedRieszMarkovEquiv_integralNonlocal_nonneg hac hcd hdb vNeg hvNeg
  have hμ : MeasureTheory.signedRieszMarkovEquiv (integralNonlocalFunctional hac hcd hdb v) =
      MeasureTheory.RadonSignedMeasure.ofMeasure ρ₁ -
        MeasureTheory.RadonSignedMeasure.ofMeasure ρ₂ := by
    rw [hfunc_sub, map_sub, hμ₁, hμ₂]
  rw [rieszEval_eq_of_signedMeasure_eq hμ hf hbdd, hint₁ f hf hbdd, hint₂ f hf hbdd]
  have hi1 := intervalIntegrable_bounded_measurable_mul_cont hab hcd hf hbdd vPos
  have hi2 := intervalIntegrable_bounded_measurable_mul_cont hab hcd hf hbdd vNeg
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hvx := congrArg (fun g : C(Set.Icc c d, ℝ) ↦ g (Set.projIcc c d hcd s)) hv_eq
  change v (Set.projIcc c d hcd s) =
    vPos (Set.projIcc c d hcd s) - vNeg (Set.projIcc c d hcd s) at hvx
  rw [← mul_sub, ← hvx]

/-- Point-evaluation functional $u \mapsto u(\nu)$ on $C([a, b], \mathbb{R})$ for
$\nu \in [a, b]$. -/
noncomputable def diracNonlocalFunctional {a b : ℝ} (ν : Set.Icc a b) :
    StrongDual ℝ C(Set.Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u ν
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun u ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm u ν

/-- Pointwise evaluation formula for `diracNonlocalFunctional`. -/
@[simp]
theorem diracNonlocalFunctional_apply {a b : ℝ} (ν : Set.Icc a b) (u : C(Set.Icc a b, ℝ)) :
    diracNonlocalFunctional ν u = u ν := by
  rfl

/-- `rieszEval` on `diracNonlocalFunctional ν` is exact point evaluation at `ν` for any function
`f : Set.Icc a b → ℝ`. -/
@[simp]
theorem rieszEval_diracNonlocalFunctional {a b : ℝ} (ν : Set.Icc a b) (f : Set.Icc a b → ℝ) :
    rieszEval (diracNonlocalFunctional ν) f = f ν := by
  have heq : MeasureTheory.signedRieszMarkovEquiv (diracNonlocalFunctional ν) =
      MeasureTheory.RadonSignedMeasure.dirac ν := by
    have h1 : MeasureTheory.signedRieszMarkovEquiv.symm
        (MeasureTheory.RadonSignedMeasure.dirac ν) = diracNonlocalFunctional ν := by
      ext u
      rw [MeasureTheory.signedRieszMarkovEquiv_symm_dirac, diracNonlocalFunctional_apply]
    rw [← h1]
    exact (MeasureTheory.signedRieszMarkovEquiv (K := Set.Icc a b)).apply_symm_apply _
  have hjd : (MeasureTheory.signedRieszMarkovEquiv (diracNonlocalFunctional ν)
      ).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac ν, 0, Measure.MutuallySingular.zero_right⟩ := by
    rw [heq, MeasureTheory.RadonSignedMeasure.dirac_def,
      MeasureTheory.RadonSignedMeasure.ofMeasure_def,
      MeasureTheory.RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
    exact SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [rieszEval_def, hjd]
  simp [integral_dirac]

/-- Multi-point nonlocal functional $u \mapsto \sum_{k=1}^r \varepsilon_k u(\nu_k)$ on
$C([a, b], \mathbb{R})$ for weights $\varepsilon_k \in \mathbb{R}$ and nodes $\nu_k \in [a, b]$. -/
noncomputable def multipointNonlocalFunctional {a b : ℝ} {r : ℕ} (ε : Fin r → ℝ)
    (ν : Fin r → Set.Icc a b) : StrongDual ℝ C(Set.Icc a b, ℝ) :=
  ∑ k : Fin r, ε k • diracNonlocalFunctional (ν k)

/-- Pointwise evaluation formula for `multipointNonlocalFunctional`. -/
@[simp]
theorem multipointNonlocalFunctional_apply {a b : ℝ} {r : ℕ} (ε : Fin r → ℝ)
    (ν : Fin r → Set.Icc a b) (u : C(Set.Icc a b, ℝ)) :
    multipointNonlocalFunctional ε ν u = ∑ k : Fin r, ε k * u (ν k) := by
  simp [multipointNonlocalFunctional, smul_eq_mul]

/-- Explicit finite-sum formula for `rieszEval (multipointNonlocalFunctional ε ν) f` on bounded
measurable functions `f : Set.Icc a b → ℝ`. -/
theorem rieszEval_multipointNonlocalFunctional {a b : ℝ} {r : ℕ} (ε : Fin r → ℝ)
    (ν : Fin r → Set.Icc a b) {f : Set.Icc a b → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval (multipointNonlocalFunctional ε ν) f = ∑ k : Fin r, ε k * f (ν k) := by
  rw [multipointNonlocalFunctional, rieszEval_sum Finset.univ _ hf hbdd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rieszEval_smul (ε k) (diracNonlocalFunctional (ν k)) hf hbdd,
    rieszEval_diracNonlocalFunctional]

end ConcreteFunctionals

end Papers.arxiv_2107_05006
