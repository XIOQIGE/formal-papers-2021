module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.SturmLiouville.Basic
public import PaperLib.Analysis.SturmLiouville.PruferCore
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Definitions and Canonical Carriers for `arXiv:2110.02546`

Foundational definitions, canonical Sobolev and Sturm–Liouville carriers, Fourier cosine
coefficients, and Yilmaz–Veliev asymptotic series terms for the Dirichlet inverse spectral theorem
on `[0, 1]` (`arXiv:2110.02546`, Alp Arslan Kıraç and Fatma Yılmaz).

## Main declarations

* `Papers.arxiv_2110_02546.W11Unit`, `Papers.arxiv_2110_02546.W21Unit`:
  canonical `W^{1,1}(0, 1)` and `W^{2,1}(0, 1)` Sobolev spaces from `TauCeti.Wkp`.
* `Papers.arxiv_2110_02546.repW11`, `Papers.arxiv_2110_02546.repW21`,
  `Papers.arxiv_2110_02546.derivRepW21`, `Papers.arxiv_2110_02546.funW11`,
  `Papers.arxiv_2110_02546.funW21`, `Papers.arxiv_2110_02546.derivFunW21`: canonical continuous
  representatives and `L²(0, 1)` embeddings.
* `Papers.arxiv_2110_02546.HasPeriodicValuesW11`,
  `Papers.arxiv_2110_02546.HasPeriodicJetW21`: endpoint periodicity conditions `q(0) = q(1)` and
  `q'(0) = q'(1)`.
* `Papers.arxiv_2110_02546.IsDirichletEigenpair`,
  `Papers.arxiv_2110_02546.IsNormalizedDirichletEigenpair`,
  `Papers.arxiv_2110_02546.dirichletSpectrumL2`,
  `Papers.arxiv_2110_02546.dirichletOdeSpectrum`: Dirichlet Sturm–Liouville eigenpairs and
  spectra.
* `Papers.arxiv_2110_02546.cosCoeff`, `Papers.arxiv_2110_02546.evenPart`,
  `Papers.arxiv_2110_02546.oddPart`, `Papers.arxiv_2110_02546.a1Sum`,
  `Papers.arxiv_2110_02546.b1Sum`, `Papers.arxiv_2110_02546.a2Sum`,
  `Papers.arxiv_2110_02546.b2Sum`, `Papers.arxiv_2110_02546.r3Sum`: Fourier cosine coefficients
  and perturbation sums from Section 2 and Section 3.

## Source correspondence

Corresponds to `makale.tex` (`arXiv:2110.02546`):
* Operator `(1)`–`(2)` (``, ``): `IsDirichletEigenpair`, `dirichletSpectrumL2`,
  `dirichletOdeSpectrum`.
* Potential spaces `W_1^1[0,1]` and `W_1^2[0,1]` with endpoint conditions: `W11Unit`, `W21Unit`,
  `HasPeriodicValuesW11`, `HasPeriodicJetW21`.
* Cosine coefficients (``), even/odd decompositions (``, ``), and
  perturbation sums (``–``): `cosCoeff`, `evenPart`, `oddPart`, `a1Sum`,
  `b1Sum`, `a2Sum`, `b2Sum`, `r3Sum`.
* See `Papers/arxiv_2110_02546/README.md` (`## Formalization Notes`) for the product-denominator
  index and normalization discrepancy in `` (`makale.tex:226, 229, 232`).
  `a2LiteralSum` captures the literal printed expression `(e7)` for the formal counterexample.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ENNReal Real

namespace Papers.arxiv_2110_02546

/-! ### 1. Canonical Sobolev Carriers `W^{1,1}(0, 1)` and `W^{2,1}(0, 1)` -/

/-- The real Sobolev space `W^{1,1}(0, 1)` represented via `TauCeti.W1p`. -/
abbrev W11Unit : Type :=
  TauCeti.W1p MeasureTheory.volume (SturmLiouville.IntervalDomain 0 1) 1

/-- The real Sobolev space `W^{2,1}(0, 1)` represented via `TauCeti.Wkp`. -/
abbrev W21Unit : Type :=
  TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 1) 1 2

/-- Unique continuous representative on `[0, 1]` of `q ∈ W^{1,1}(0, 1)`. -/
def repW11 (q : W11Unit) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one q

/-- Definitional unfolding of `repW11`. -/
theorem repW11_def (q : W11Unit) :
    repW11 q = TauCeti.W1p.intervalRepresentativeL zero_lt_one q := (rfl)

/-- Unique continuous representative on `[0, 1]` of `q ∈ W^{2,1}(0, 1)`. -/
def repW21 (q : W21Unit) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  repW11 (TauCeti.Wkp.lowerOrder 1 q)

/-- Definitional unfolding of `repW21`. -/
theorem repW21_def (q : W21Unit) :
    repW21 q = TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.lowerOrder 1 q) :=
  (rfl)

/-- Equivalence between `repW21 q` and `repW11 (TauCeti.Wkp.lowerOrder 1 q)`. -/
theorem repW21_eq_repW11 (q : W21Unit) :
    repW21 q = repW11 (TauCeti.Wkp.lowerOrder 1 q) := (rfl)

/-- Unique continuous representative on `[0, 1]` of the weak first derivative `q'` for
`q ∈ W^{2,1}(0, 1)`. -/
def derivRepW21 (q : W21Unit) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one q

/-- Definitional unfolding of `derivRepW21`. -/
theorem derivRepW21_def (q : W21Unit) :
    derivRepW21 q = TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one q := (rfl)

/-- Constant extension to `ℝ` of the continuous representative of `q ∈ W^{1,1}(0, 1)`. -/
def funW11 (q : W11Unit) (x : ℝ) : ℝ :=
  repW11 q (Set.projIcc 0 1 zero_le_one x)

/-- Evaluation lemma for `funW11`. -/
theorem funW11_apply (q : W11Unit) (x : ℝ) :
    funW11 q x = repW11 q (Set.projIcc 0 1 zero_le_one x) := (rfl)

/-- Constant extension to `ℝ` of the continuous representative of `q ∈ W^{2,1}(0, 1)`. -/
def funW21 (q : W21Unit) (x : ℝ) : ℝ :=
  repW21 q (Set.projIcc 0 1 zero_le_one x)

/-- Evaluation lemma for `funW21`. -/
theorem funW21_apply (q : W21Unit) (x : ℝ) :
    funW21 q x = repW21 q (Set.projIcc 0 1 zero_le_one x) := (rfl)

/-- `funW21 q` equals `funW11 (TauCeti.Wkp.lowerOrder 1 q)`. -/
theorem funW21_eq_funW11 (q : W21Unit) :
    funW21 q = funW11 (TauCeti.Wkp.lowerOrder 1 q) := (rfl)

/-- Constant extension to `ℝ` of the continuous representative of `q'` for `q ∈ W^{2,1}(0, 1)`. -/
def derivFunW21 (q : W21Unit) (x : ℝ) : ℝ :=
  derivRepW21 q (Set.projIcc 0 1 zero_le_one x)

/-- Evaluation lemma for `derivFunW21`. -/
theorem derivFunW21_apply (q : W21Unit) (x : ℝ) :
    derivFunW21 q x = derivRepW21 q (Set.projIcc 0 1 zero_le_one x) := (rfl)

/-- `funW11 q` expressed directly via `TauCeti.W1p.intervalRepresentativeL`. -/
theorem funW11_eq_intervalRepresentativeL (q : W11Unit) :
    funW11 q = fun t ↦
      TauCeti.W1p.intervalRepresentativeL zero_lt_one q (Set.projIcc 0 1 zero_le_one t) := by
  ext t
  rw [funW11_apply, repW11_def]

/-- `derivFunW21 q` expressed directly via `TauCeti.Wkp.derivIntervalRepresentativeL`. -/
theorem derivFunW21_eq_derivIntervalRepresentativeL (q : W21Unit) :
    derivFunW21 q = fun t ↦
      TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one q (Set.projIcc 0 1 zero_le_one t) := by
  ext t
  rw [derivFunW21_apply, derivRepW21_def]

/-- `derivFunW21 q` expressed via `TauCeti.W1p.intervalRepresentativeL` of `derivW1pL`. -/
theorem derivFunW21_eq_derivW1pL (q : W21Unit) :
    derivFunW21 q = fun t ↦
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 1 q)
        (Set.projIcc 0 1 zero_le_one t) := by
  ext t
  rw [derivFunW21_apply, derivRepW21_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]

/-- Continuity of `funW11 q` on `ℝ`. -/
@[fun_prop]
theorem continuous_funW11 (q : W11Unit) : Continuous (funW11 q) :=
  (repW11 q).continuous.comp continuous_projIcc

/-- Continuity of `funW21 q` on `ℝ`. -/
@[fun_prop]
theorem continuous_funW21 (q : W21Unit) : Continuous (funW21 q) :=
  continuous_funW11 (TauCeti.Wkp.lowerOrder 1 q)

/-- Continuity of `derivFunW21 q` on `ℝ`. -/
@[fun_prop]
theorem continuous_derivFunW21 (q : W21Unit) : Continuous (derivFunW21 q) :=
  (derivRepW21 q).continuous.comp continuous_projIcc

/-- `funW11 q` agrees almost everywhere on `(0, 1)` with `TauCeti.W1p.value q`. -/
theorem value_ae_eq_funW11 (q : W11Unit) :
    (TauCeti.W1p.value q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] funW11 q :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one q

/-- `funW21 q` agrees almost everywhere on `(0, 1)` with `TauCeti.Wkp.value 2 q`. -/
theorem value_ae_eq_funW21 (q : W21Unit) :
    (TauCeti.Wkp.value 2 q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] funW21 q := by
  rw [← TauCeti.Wkp.value_lowerOrder_one q]
  exact value_ae_eq_funW11 (TauCeti.Wkp.lowerOrder 1 q)

private lemma memLp_two_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hM x (Ioo_subset_Icc_self hx))

/-- Square-integrability of `funW11 q` on `(0, 1)`. -/
theorem memLp_two_funW11 (q : W11Unit) :
    MemLp (funW11 q) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_two_of_continuous (continuous_funW11 q)

/-- Square-integrability of `funW21 q` on `(0, 1)`. -/
theorem memLp_two_funW21 (q : W21Unit) :
    MemLp (funW21 q) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_two_of_continuous (continuous_funW21 q)

/-- Integrability of `funW11 q` on `(0, 1)`. -/
theorem integrableOn_funW11 (q : W11Unit) :
    IntegrableOn (funW11 q) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
  (continuous_funW11 q).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Integrability of `funW21 q` on `(0, 1)`. -/
theorem integrableOn_funW21 (q : W21Unit) :
    IntegrableOn (funW21 q) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
  (continuous_funW21 q).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Canonical embedding `W^{1,1}(0, 1) → L²(0, 1)` into `SturmLiouville.IntervalL2 0 1`. -/
def toIntervalL2W11 (q : W11Unit) : SturmLiouville.IntervalL2 0 1 :=
  (memLp_two_funW11 q).toLp (funW11 q)

/-- Almost-everywhere equality `(toIntervalL2W11 q : ℝ → ℝ) =ᵐ funW11 q` on `(0, 1)`. -/
theorem toIntervalL2W11_ae (q : W11Unit) :
    (toIntervalL2W11 q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      funW11 q :=
  (memLp_two_funW11 q).coeFn_toLp

/-- Canonical embedding `W^{2,1}(0, 1) → L²(0, 1)` into `SturmLiouville.IntervalL2 0 1`. -/
def toIntervalL2W21 (q : W21Unit) : SturmLiouville.IntervalL2 0 1 :=
  toIntervalL2W11 (TauCeti.Wkp.lowerOrder 1 q)

/-- Almost-everywhere equality `(toIntervalL2W21 q : ℝ → ℝ) =ᵐ funW21 q` on `(0, 1)`. -/
theorem toIntervalL2W21_ae (q : W21Unit) :
    (toIntervalL2W21 q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      funW21 q :=
  toIntervalL2W11_ae (TauCeti.Wkp.lowerOrder 1 q)

/-- Constant shift of `q ∈ W^{1,1}(0, 1)` by subtracting `c`. -/
def subConstW11 (q : W11Unit) (c : ℝ) : W11Unit :=
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  q - TauCeti.W1p.const c

private lemma subConstW11_def (q : W11Unit) (c : ℝ) :
    subConstW11 q c =
      have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        Real.isFiniteMeasure_restrict_Ioo 0 1
      q - TauCeti.W1p.const c := (rfl)

/-- `repW11` of `subConstW11 q c` shifts pointwise by `-c`. -/
@[simp]
theorem repW11_subConstW11 (q : W11Unit) (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    repW11 (subConstW11 q c) t = repW11 q t - c := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  rw [repW11_def, subConstW11_def, map_sub, TauCeti.W1p.intervalRepresentativeL_const,
    ContinuousMap.sub_apply, ContinuousMap.const_apply, ← repW11_def]

/-- `funW11` of `subConstW11 q c` shifts pointwise by `-c`. -/
theorem funW11_subConstW11 (q : W11Unit) (c x : ℝ) :
    funW11 (subConstW11 q c) x = funW11 q x - c := by
  simp only [funW11_apply, repW11_subConstW11]

private lemma constW21_spec (c : ℝ) :
    ∃ w : W21Unit,
      TauCeti.Wkp.value 2 w =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun _ ↦ c) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv (fun _ : ℝ ↦ c) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        iteratedDeriv 2 (fun _ : ℝ ↦ c) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  exact TauCeti.Wkp.exists_two_of_contDiffOn (a := (0 : ℝ)) (b := 1) (p := (1 : ℝ≥0∞))
    (contDiffOn_const (c := c)) (memLp_const c)
    (by
      have h0 : (deriv fun _ : ℝ ↦ c) = 0 := by ext x; simp
      rw [h0]; exact MemLp.zero)
    (by
      have h0 : (iteratedDeriv 2 fun _ : ℝ ↦ c) = 0 := by
        ext x; simp [iteratedDeriv_succ]
      rw [h0]; exact MemLp.zero)

/-- Canonical constant function `c` in `W^{2,1}(0, 1)`. -/
def constW21 (c : ℝ) : W21Unit :=
  (constW21_spec c).choose

private lemma constW21_def (c : ℝ) : constW21 c = (constW21_spec c).choose := (rfl)

/-- `repW21` of `constW21 c` is identically `c`. -/
@[simp]
theorem repW21_constW21 (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    repW21 (constW21 c) t = c := by
  have hspec := (constW21_spec c).choose_spec.1
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 (constW21 c)) = ContinuousMap.const (Set.Icc (0 : ℝ) 1) c := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).2
    rw [TauCeti.Wkp.value_lowerOrder_one, constW21_def]
    exact hspec.mono fun x hx ↦ by simpa only [ContinuousMap.const_apply] using hx
  rw [repW21_def]
  exact congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep

/-- `derivRepW21` of `constW21 c` is identically `0`. -/
@[simp]
theorem derivRepW21_constW21 (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    derivRepW21 (constW21 c) t = 0 := by
  have hspec := (constW21_spec c).choose_spec.2.1
  have hrep : derivRepW21 (constW21 c) = ContinuousMap.const (Set.Icc (0 : ℝ) 1) 0 := by
    rw [derivRepW21_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).2
    rw [TauCeti.Wkp.value_derivW1pL, constW21_def]
    exact hspec.mono fun x hx ↦ by simpa only [ContinuousMap.const_apply, deriv_const'] using hx
  exact congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep

/-- Constant shift of `q ∈ W^{2,1}(0, 1)` by subtracting `c`. -/
def subConstW21 (q : W21Unit) (c : ℝ) : W21Unit :=
  q - constW21 c

private lemma subConstW21_def (q : W21Unit) (c : ℝ) :
    subConstW21 q c = q - constW21 c := (rfl)

/-- `repW21` of `subConstW21 q c` shifts pointwise by `-c`. -/
@[simp]
theorem repW21_subConstW21 (q : W21Unit) (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    repW21 (subConstW21 q c) t = repW21 q t - c := by
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 (subConstW21 q c)) =
      repW21 q - ContinuousMap.const (Set.Icc (0 : ℝ) 1) c := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).2
    rw [TauCeti.Wkp.value_lowerOrder_one, subConstW21_def, ← TauCeti.Wkp.valueL_apply, map_sub,
      TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    have h1 : (TauCeti.Wkp.value 2 q : ℝ → ℝ) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ repW21 q (Set.projIcc 0 1 zero_le_one x) := by
      filter_upwards [value_ae_eq_funW21 q] with x hx
      simpa only [funW21_apply] using hx
    have h2 : (TauCeti.Wkp.value 2 (constW21 c) : ℝ → ℝ) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun _ ↦ c := by
      filter_upwards [value_ae_eq_funW21 (constW21 c)] with x hx
      simpa only [funW21_apply, repW21_constW21] using hx
    filter_upwards [MeasureTheory.Lp.coeFn_sub (TauCeti.Wkp.value 2 q)
      (TauCeti.Wkp.value 2 (constW21 c)), h1, h2] with x hsub hx1 hx2
    rw [hsub, Pi.sub_apply, hx1, hx2]
    rfl
  rw [repW21_def]
  exact congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep

/-- `derivRepW21` of `subConstW21 q c` equals `derivRepW21 q`. -/
@[simp]
theorem derivRepW21_subConstW21 (q : W21Unit) (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    derivRepW21 (subConstW21 q c) t = derivRepW21 q t := by
  rw [derivRepW21_def, subConstW21_def, map_sub, ContinuousMap.sub_apply]
  have h0 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one (constW21 c) t = 0 :=
    derivRepW21_constW21 c t
  rw [h0, sub_zero]
  rfl

/-- `funW21` of `subConstW21 q c` shifts pointwise by `-c`. -/
theorem funW21_subConstW21 (q : W21Unit) (c x : ℝ) :
    funW21 (subConstW21 q c) x = funW21 q x - c := by
  simp only [funW21_apply, repW21_subConstW21]

/-- `toIntervalL2W21 (subConstW21 q c)` equals `toIntervalL2W21 q + Lp.const ... (-c)`. -/
theorem toIntervalL2W21_subConstW21 (q : W21Unit) (c : ℝ) :
    toIntervalL2W21 (subConstW21 q c) =
      toIntervalL2W21 q + MeasureTheory.Lp.const 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))
        (-c) := by
  apply MeasureTheory.Lp.ext
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  filter_upwards [toIntervalL2W21_ae (subConstW21 q c),
    MeasureTheory.Lp.coeFn_add (toIntervalL2W21 q)
      (MeasureTheory.Lp.const 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) (-c)),
    toIntervalL2W21_ae q,
    MeasureTheory.Lp.coeFn_const 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) (-c)] with
    x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, Function.const_apply, funW21_subConstW21, sub_eq_add_neg]

/-- Endpoint value periodicity `q(0) = q(1)` for `q ∈ W^{1,1}(0, 1)`. -/
def HasPeriodicValuesW11 (q : W11Unit) : Prop :=
  repW11 q ⟨0, left_mem_Icc.mpr zero_le_one⟩ = repW11 q ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Characterization of `HasPeriodicValuesW11`. -/
theorem hasPeriodicValuesW11_iff (q : W11Unit) :
    HasPeriodicValuesW11 q ↔
      repW11 q ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
        repW11 q ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Iff.rfl

/-- Endpoint value and derivative periodicity `q(0) = q(1)` and `q'(0) = q'(1)` for
`q ∈ W^{2,1}(0, 1)`. -/
def HasPeriodicJetW21 (q : W21Unit) : Prop :=
  HasPeriodicValuesW11 (TauCeti.Wkp.lowerOrder 1 q) ∧
    derivRepW21 q ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      derivRepW21 q ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Characterization of `HasPeriodicJetW21`. -/
theorem hasPeriodicJetW21_iff (q : W21Unit) :
    HasPeriodicJetW21 q ↔
      repW21 q ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
          repW21 q ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∧
        derivRepW21 q ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
          derivRepW21 q ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Iff.rfl

/-- Endpoint derivative periodicity `derivFunW21 q 1 = derivFunW21 q 0` from
`HasPeriodicJetW21 q`. -/
theorem HasPeriodicJetW21.derivFunW21_one_eq {q : W21Unit} (hq : HasPeriodicJetW21 q) :
    derivFunW21 q 1 = derivFunW21 q 0 := by
  rw [derivFunW21_apply, derivFunW21_apply,
    Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one),
    Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one)]
  exact ((hasPeriodicJetW21_iff q).mp hq).2.symm

/-- Constant shift preserves `HasPeriodicJetW21`. -/
theorem HasPeriodicJetW21.subConst {q : W21Unit} (hq : HasPeriodicJetW21 q) (c : ℝ) :
    HasPeriodicJetW21 (subConstW21 q c) := by
  rw [hasPeriodicJetW21_iff] at hq ⊢
  simp only [repW21_subConstW21, derivRepW21_subConstW21, hq.1, hq.2, and_self]

/-! ### 2. Dirichlet Sturm–Liouville Eigenpairs and Spectra -/

/-- A nontrivial Carathéodory Dirichlet eigenpair `(u, u')` at eigenvalue `lam` for `-y'' + q y =
lam * y` on `[0, 1]` with `y(0) = y(1) = 0`. -/
def IsDirichletEigenpair (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) : Prop :=
  SturmLiouville.IsSlOdeSolOn q lam u u' 0 1 ∧ u 0 = 0 ∧ u 1 = 0 ∧ u' 0 ≠ 0

/-- Characterization of `IsDirichletEigenpair`. -/
theorem isDirichletEigenpair_iff (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) :
    IsDirichletEigenpair q lam u u' ↔
      SturmLiouville.IsSlOdeSolOn q lam u u' 0 1 ∧ u 0 = 0 ∧ u 1 = 0 ∧ u' 0 ≠ 0 := Iff.rfl

/-- An `L²(0, 1)`-normalized `m`-th Dirichlet eigenpair (`m ≥ 1`) having `m - 1` interior roots
in `(0, 1)`. -/
def IsNormalizedDirichletEigenpair (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (m : ℕ) : Prop :=
  IsDirichletEigenpair q lam u u' ∧ (∫ x in (0 : ℝ)..1, u x ^ 2 = 1) ∧ 1 ≤ m ∧
    SturmLiouville.HasExactRoots u 0 1 (m - 1)

/-- Characterization of `IsNormalizedDirichletEigenpair`. -/
theorem isNormalizedDirichletEigenpair_iff (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (m : ℕ) :
    IsNormalizedDirichletEigenpair q lam u u' m ↔
      IsDirichletEigenpair q lam u u' ∧ (∫ x in (0 : ℝ)..1, u x ^ 2 = 1) ∧ 1 ≤ m ∧
        SturmLiouville.HasExactRoots u 0 1 (m - 1) := Iff.rfl

/-- The Dirichlet Sturm–Liouville spectrum of `q ∈ L²(0, 1)` given by the variational eigenvalues
`SturmLiouville.eigval zero_lt_one 0 0 q`. -/
def dirichletSpectrumL2 (q : SturmLiouville.IntervalL2 0 1) : Set ℝ :=
  Set.range (SturmLiouville.eigval zero_lt_one 0 0 q)

/-- Characterization of membership in `dirichletSpectrumL2`. -/
theorem mem_dirichletSpectrumL2_iff (q : SturmLiouville.IntervalL2 0 1) (lam : ℝ) :
    lam ∈ dirichletSpectrumL2 q ↔ ∃ n : ℕ, SturmLiouville.eigval zero_lt_one 0 0 q n = lam :=
  Iff.rfl

/-- The ODE Dirichlet spectrum of `q : ℝ → ℝ` on `[0, 1]`. -/
def dirichletOdeSpectrum (q : ℝ → ℝ) : Set ℝ :=
  {lam : ℝ | ∃ u u' : ℝ → ℝ, IsDirichletEigenpair q lam u u'}

/-- Characterization of membership in `dirichletOdeSpectrum`. -/
theorem mem_dirichletOdeSpectrum_iff (q : ℝ → ℝ) (lam : ℝ) :
    lam ∈ dirichletOdeSpectrum q ↔ ∃ u u' : ℝ → ℝ, IsDirichletEigenpair q lam u u' := Iff.rfl

/-! ### 3. Fourier Cosine Coefficients and Perturbation Series -/

/-- The `m`-th Fourier cosine coefficient `c_m = ∫₀¹ q(x) cos(m π x) dx` (`m ∈ ℤ`). -/
def cosCoeff (q : ℝ → ℝ) (m : ℤ) : ℝ :=
  ∫ x in (0 : ℝ)..1, q x * Real.cos ((m : ℝ) * Real.pi * x)

/-- Definitional unfolding of `cosCoeff`. -/
theorem cosCoeff_def (q : ℝ → ℝ) (m : ℤ) :
    cosCoeff q m = ∫ x in (0 : ℝ)..1, q x * Real.cos ((m : ℝ) * Real.pi * x) := (rfl)

/-- Even symmetry `c_{-m} = c_m` of Fourier cosine coefficients. -/
@[simp]
theorem cosCoeff_neg (q : ℝ → ℝ) (m : ℤ) : cosCoeff q (-m) = cosCoeff q m := by
  simp only [cosCoeff_def, Int.cast_neg, neg_mul, Real.cos_neg]

/-- Zero-th cosine coefficient `c₀ = ∫₀¹ q(x) dx`. -/
theorem cosCoeff_zero (q : ℝ → ℝ) : cosCoeff q 0 = ∫ x in (0 : ℝ)..1, q x := by
  simp only [cosCoeff_def, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]

/-- Cosine coefficient of a constant shift `q - c` on `[0, 1]`. -/
theorem cosCoeff_sub_const {q : ℝ → ℝ} (hq : IntegrableOn q (Set.Ioo 0 1) MeasureTheory.volume)
    (c : ℝ) (m : ℤ) :
    cosCoeff (fun x ↦ q x - c) m = cosCoeff q m - if m = 0 then c else 0 := by
  have hint_q : IntervalIntegrable q MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hq
  have hcos : Continuous (fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * x)) := by fun_prop
  have hi1 : IntervalIntegrable (fun x ↦ q x * Real.cos ((m : ℝ) * Real.pi * x))
      MeasureTheory.volume 0 1 :=
    hint_q.mul_continuousOn hcos.continuousOn
  have hi2 : IntervalIntegrable (fun x ↦ c * Real.cos ((m : ℝ) * Real.pi * x))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hcos).intervalIntegrable 0 1
  simp only [cosCoeff_def, sub_mul]
  rw [intervalIntegral.integral_sub hi1 hi2]
  congr 1
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, intervalIntegral.integral_const_mul]
    have hsin : ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = 0 := by
      have hm_ne : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
      have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
            (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ ↦ by
        have hd := ((Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi))).div_const ((m : ℝ) * Real.pi)
        exact hd.congr_deriv (by field_simp [hm_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcos.intervalIntegrable 0 1)]
      simp [Real.sin_int_mul_pi]
    rw [hsin, mul_zero]

/-- Even part `q̃(x) = (q(x) + q(1 - x)) / 2` about `x = 1 / 2` (``). -/
def evenPart (q : ℝ → ℝ) (x : ℝ) : ℝ := (q x + q (1 - x)) / 2

/-- Evaluation lemma for `evenPart`. -/
theorem evenPart_apply (q : ℝ → ℝ) (x : ℝ) : evenPart q x = (q x + q (1 - x)) / 2 := (rfl)

/-- Odd part `q̂(x) = (q(x) - q(1 - x)) / 2` about `x = 1 / 2` (``). -/
def oddPart (q : ℝ → ℝ) (x : ℝ) : ℝ := (q x - q (1 - x)) / 2

/-- Evaluation lemma for `oddPart`. -/
theorem oddPart_apply (q : ℝ → ℝ) (x : ℝ) : oddPart q x = (q x - q (1 - x)) / 2 := (rfl)

/-- `evenPart q x + oddPart q x = q x`. -/
theorem evenPart_add_oddPart (q : ℝ → ℝ) (x : ℝ) : evenPart q x + oddPart q x = q x := by
  simp only [evenPart_apply, oddPart_apply]; ring

/-- Symmetry `evenPart q (1 - x) = evenPart q x`. -/
theorem evenPart_one_sub (q : ℝ → ℝ) (x : ℝ) : evenPart q (1 - x) = evenPart q x := by
  simp only [evenPart_apply, sub_sub_cancel]; ring

/-- Antisymmetry `oddPart q (1 - x) = -oddPart q x`. -/
theorem oddPart_one_sub (q : ℝ → ℝ) (x : ℝ) : oddPart q (1 - x) = -oddPart q x := by
  simp only [oddPart_apply, sub_sub_cancel]; ring

/-- Primitive `Q̃(x) = ∫₀ˣ evenPart q t dt`. -/
def evenPrim (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, evenPart q t

/-- Evaluation lemma for `evenPrim`. -/
theorem evenPrim_def (q : ℝ → ℝ) (x : ℝ) :
    evenPrim q x = ∫ t in (0 : ℝ)..x, evenPart q t := (rfl)

/-- Primitive `Q̂(x) = ∫₀ˣ oddPart q t dt`. -/
def oddPrim (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, oddPart q t

/-- Evaluation lemma for `oddPrim`. -/
theorem oddPrim_def (q : ℝ → ℝ) (x : ℝ) :
    oddPrim q x = ∫ t in (0 : ℝ)..x, oddPart q t := (rfl)

/-- Summand for `a₁(λ_m)` (``). -/
def a1Term (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (m₁ : ℤ) : ℝ :=
  if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
  else (cosCoeff q m₁ * cosCoeff q m₁) / (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)

/-- Evaluation lemma for `a1Term`. -/
theorem a1Term_apply (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (m₁ : ℤ) :
    a1Term q m lam m₁ = if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
      else (cosCoeff q m₁ * cosCoeff q m₁) / (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2) := (rfl)

/-- The second-order diagonal sum `a₁(λ_m)` (``). -/
def a1Sum (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∑' m₁ : ℤ, a1Term q m lam m₁

/-- Definitional unfolding of `a1Sum`. -/
theorem a1Sum_def (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    a1Sum q m lam = ∑' m₁ : ℤ, a1Term q m lam m₁ := (rfl)

/-- Summand for `b₁(λ_m)` (``). -/
def b1Term (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (m₁ : ℤ) : ℝ :=
  if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
  else (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)) /
    (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2)

/-- Evaluation lemma for `b1Term`. -/
theorem b1Term_apply (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (m₁ : ℤ) :
    b1Term q m lam m₁ = if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0
      else (cosCoeff q m₁ * cosCoeff q (2 * (m : ℤ) + m₁)) /
        (lam - (((m : ℤ) + m₁ : ℝ) * Real.pi) ^ 2) := (rfl)

/-- The second-order off-diagonal sum `b₁(λ_m)` (``). -/
def b1Sum (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∑' m₁ : ℤ, b1Term q m lam m₁

/-- Definitional unfolding of `b1Sum`. -/
theorem b1Sum_def (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    b1Sum q m lam = ∑' m₁ : ℤ, b1Term q m lam m₁ := (rfl)

/-- Summand for the repaired third-order sum `a₂(λ_m)` (`` with partial-sum
denominators `(m + m₁)` and `(m + m₁ + m₂)`). -/
def a2Term (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
  else (cosCoeff q p.1 * cosCoeff q p.2 * cosCoeff q (p.1 + p.2)) /
    ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
      (lam - (((m : ℤ) + p.1 + p.2 : ℝ) * Real.pi) ^ 2))

/-- Evaluation lemma for `a2Term`. -/
theorem a2Term_apply (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ) :
    a2Term q m lam p =
      if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
      else (cosCoeff q p.1 * cosCoeff q p.2 * cosCoeff q (p.1 + p.2)) /
        ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
          (lam - (((m : ℤ) + p.1 + p.2 : ℝ) * Real.pi) ^ 2)) := (rfl)

/-- The third-order diagonal sum `a₂(λ_m)` (``, repaired partial-sum denominator). -/
def a2Sum (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, a2Term q m lam p

/-- Definitional unfolding of `a2Sum`. -/
theorem a2Sum_def (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    a2Sum q m lam = ∑' p : ℤ × ℤ, a2Term q m lam p := (rfl)

/-- Summand for the repaired third-order sum `b₂(λ_m)` (`` with partial-sum
denominators `(m + m₁)` and `(m + m₁ + m₂)`). -/
def b2Term (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
  else (cosCoeff q p.1 * cosCoeff q p.2 * cosCoeff q (2 * (m : ℤ) + p.1 + p.2)) /
    ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
      (lam - (((m : ℤ) + p.1 + p.2 : ℝ) * Real.pi) ^ 2))

/-- Evaluation lemma for `b2Term`. -/
theorem b2Term_apply (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ) :
    b2Term q m lam p =
      if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
      else (cosCoeff q p.1 * cosCoeff q p.2 * cosCoeff q (2 * (m : ℤ) + p.1 + p.2)) /
        ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
          (lam - (((m : ℤ) + p.1 + p.2 : ℝ) * Real.pi) ^ 2)) := (rfl)

/-- The third-order off-diagonal sum `b₂(λ_m)` (``, repaired partial-sum denominator). -/
def b2Sum (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, b2Term q m lam p

/-- Definitional unfolding of `b2Sum`. -/
theorem b2Sum_def (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    b2Sum q m lam = ∑' p : ℤ × ℤ, b2Term q m lam p := (rfl)

/-- Summand for the repaired remainder `R₃` (`` with exclusions
`m₁, m₁ + m₂, m₁ + m₂ + m₃ ≠ 0, -2m` and partial-sum denominators). -/
def r3Term (q u : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2.1 = 0 ∨ p.1 + p.2.1 = -2 * (m : ℤ) ∨
      p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = -2 * (m : ℤ) then 0
  else (cosCoeff q p.1 * cosCoeff q p.2.1 * cosCoeff q p.2.2 *
      ∫ x in (0 : ℝ)..1, q x * u x * Real.sin (((m : ℤ) + p.1 + p.2.1 + p.2.2 : ℝ) *
        Real.pi * x)) /
    ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
      (lam - (((m : ℤ) + p.1 + p.2.1 : ℝ) * Real.pi) ^ 2) *
      (lam - (((m : ℤ) + p.1 + p.2.1 + p.2.2 : ℝ) * Real.pi) ^ 2))

/-- Evaluation lemma for `r3Term`. -/
theorem r3Term_apply (q u : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ × ℤ) :
    r3Term q u m lam p =
      if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2.1 = 0 ∨ p.1 + p.2.1 = -2 * (m : ℤ) ∨
          p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = -2 * (m : ℤ) then 0
      else (cosCoeff q p.1 * cosCoeff q p.2.1 * cosCoeff q p.2.2 *
          ∫ x in (0 : ℝ)..1, q x * u x * Real.sin (((m : ℤ) + p.1 + p.2.1 + p.2.2 : ℝ) *
            Real.pi * x)) /
        ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
          (lam - (((m : ℤ) + p.1 + p.2.1 : ℝ) * Real.pi) ^ 2) *
          (lam - (((m : ℤ) + p.1 + p.2.1 + p.2.2 : ℝ) * Real.pi) ^ 2)) := (rfl)

/-- The third-order remainder sum `R₃` (``, repaired partial-sum denominators and
excluded indices; enters `Lemma 1` divided by `∫₀¹ u(x) sin(m π x) dx`). -/
def r3Sum (q u : ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ × ℤ, r3Term q u m lam p

/-- Definitional unfolding of `r3Sum`. -/
theorem r3Sum_def (q u : ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    r3Sum q u m lam = ∑' p : ℤ × ℤ × ℤ, r3Term q u m lam p := (rfl)

/-- Literal printed summand of `(e7)` (`makale.tex:226`) using `(m + m₁)` and `(m + m₂)` in place
of `(m + m₁)` and `(m + m₁ + m₂)`. Used in the formal counterexample in `SeriesExpansion.lean`
(see `README.md`, `## Formalization Notes`). -/
def a2LiteralTerm (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
  else (cosCoeff q p.1 * cosCoeff q p.2 * cosCoeff q (p.1 + p.2)) /
    ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
      (lam - (((m : ℤ) + p.2 : ℝ) * Real.pi) ^ 2))

/-- Evaluation lemma for `a2LiteralTerm`. -/
theorem a2LiteralTerm_apply (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) (p : ℤ × ℤ) :
    a2LiteralTerm q m lam p =
      if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
      else (cosCoeff q p.1 * cosCoeff q p.2 * cosCoeff q (p.1 + p.2)) /
        ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
          (lam - (((m : ℤ) + p.2 : ℝ) * Real.pi) ^ 2)) := (rfl)

/-- Literal printed sum `(e7)` (`makale.tex:226`) used in the `SeriesExpansion.lean`
counterexample (see `README.md`, `## Formalization Notes`). -/
def a2LiteralSum (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, a2LiteralTerm q m lam p

/-- Definitional unfolding of `a2LiteralSum`. -/
theorem a2LiteralSum_def (q : ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    a2LiteralSum q m lam = ∑' p : ℤ × ℤ, a2LiteralTerm q m lam p := (rfl)

end Papers.arxiv_2110_02546

end
