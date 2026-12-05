module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.OscillationTheory
public import Papers.arxiv_2110_15913.WeylAlternative

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.List.TFAE
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Principal and Nonprincipal Solutions and Semiboundedness of $T_{\min}$

This module formalizes principal and nonprincipal solutions of three-coefficient Sturm–Liouville
equations on `(a, b) ⊆ ℝ` (`a, b : EReal`), Sturm disconjugacy at and below a lower bound of
`T_min`, existence and uniqueness (up to scalar multiple) of principal solutions, and the
equivalence between semiboundedness of `T_min` (and its symmetric extensions), endpoint
nonoscillation, and existence of principal/nonprincipal solution pairs, proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».IsPrincipalNonprincipalPairLeft`,
  `Papers.«arxiv-2110.15913».IsPrincipalNonprincipalPairRight`,
  `Papers.«arxiv-2110.15913».IsPrincipalAtLeft`, `Papers.«arxiv-2110.15913».IsNonprincipalAtLeft`,
  `Papers.«arxiv-2110.15913».IsPrincipalAtRight`,
  `Papers.«arxiv-2110.15913».IsNonprincipalAtRight`: principal/nonprincipal predicates and pairs.
* `Papers.«arxiv-2110.15913».exists_principalNonprincipalPairLeft_of_nonvanishing`,
  `Papers.«arxiv-2110.15913».exists_principalNonprincipalPairRight_of_nonvanishing`: construction of
  normalized principal/nonprincipal pairs from nonvanishing endpoint solutions.
* `Papers.«arxiv-2110.15913».IsPrincipalAtLeft.exists_const_mul_eq`,
  `Papers.«arxiv-2110.15913».IsPrincipalAtRight.exists_const_mul_eq`: uniqueness of principal
  solutions up to nonzero real scalar multiples.
* `Papers.«arxiv-2110.15913».hasLowerBound_slMinOp_mono`: subinterval monotonicity of lower
  bounds for `T_min`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 657–699):
  - Principal/nonprincipal conditions and uniqueness (`\label{t2.11}` `(2.18)`–`(2.21)`,
    `\label{d2.12}`): asymptotics, integral divergence/convergence, and Sturm separation.
  - Principal and nonprincipal solutions (`\label{d2.12}`): `IsPrincipalNonprincipalPairLeft`,
    `IsPrincipalNonprincipalPairRight`, `IsPrincipalAtLeft`, `IsNonprincipalAtLeft`,
    `IsPrincipalAtRight`, `IsNonprincipalAtRight`, `IsPrincipalAtLeft.exists_const_mul_eq`,
    `IsPrincipalAtRight.exists_const_mul_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Principal and Nonprincipal Solution Predicates, Uniqueness, and Asymptotics -/

/-- Normalized principal and nonprincipal real solution pair of `(τ - lam) u = 0` on `(a, c]`. -/
@[expose] def IsPrincipalNonprincipalPairLeft (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ)
    (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) : Prop :=
  IsRealSLHomSol a b p q r lam u₀ u₁ ∧ IsRealSLHomSol a b p q r lam uHat₀ uHat₁ ∧
    (∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0 ∧ uHat₀ x ≠ 0) ∧
    (∀ x ∈ openInterval a b, uHat₀ x * u₁ x - uHat₁ x * u₀ x = 1) ∧ u₀ =o[rightFilter a] uHat₀ ∧
    ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume ∧
    IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval a c) volume
theorem isPrincipalNonprincipalPairLeft_def (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ)
    (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) :
    IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁ =
      (IsRealSLHomSol a b p q r lam u₀ u₁ ∧ IsRealSLHomSol a b p q r lam uHat₀ uHat₁ ∧
        (∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0 ∧ uHat₀ x ≠ 0) ∧
        (∀ x ∈ openInterval a b, uHat₀ x * u₁ x - uHat₁ x * u₀ x = 1) ∧
        u₀ =o[rightFilter a] uHat₀ ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume ∧
        IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval a c) volume) := rfl
@[simp, grind =] theorem isPrincipalNonprincipalPairLeft_iff (a b : EReal) (p q r : ℝ → ℝ)
    (c lam : ℝ) (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) :
    IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁ ↔
      IsRealSLHomSol a b p q r lam u₀ u₁ ∧ IsRealSLHomSol a b p q r lam uHat₀ uHat₁ ∧
        (∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0 ∧ uHat₀ x ≠ 0) ∧
        (∀ x ∈ openInterval a b, uHat₀ x * u₁ x - uHat₁ x * u₀ x = 1) ∧
        u₀ =o[rightFilter a] uHat₀ ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume ∧
        IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval a c) volume := Iff.rfl

/-- Normalized principal and nonprincipal real solution pair of `(τ - lam) u = 0` on `[d, b)`. -/
@[expose] def IsPrincipalNonprincipalPairRight (a b : EReal) (p q r : ℝ → ℝ) (d lam : ℝ)
    (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) : Prop :=
  IsRealSLHomSol a b p q r lam u₀ u₁ ∧ IsRealSLHomSol a b p q r lam uHat₀ uHat₁ ∧
    (∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0 ∧ uHat₀ x ≠ 0) ∧
    (∀ x ∈ openInterval a b, uHat₀ x * u₁ x - uHat₁ x * u₀ x = 1) ∧ u₀ =o[leftFilter b] uHat₀ ∧
    ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval d b) volume ∧
    IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval d b) volume
theorem isPrincipalNonprincipalPairRight_def (a b : EReal) (p q r : ℝ → ℝ) (d lam : ℝ)
    (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) :
    IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁ =
      (IsRealSLHomSol a b p q r lam u₀ u₁ ∧ IsRealSLHomSol a b p q r lam uHat₀ uHat₁ ∧
        (∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0 ∧ uHat₀ x ≠ 0) ∧
        (∀ x ∈ openInterval a b, uHat₀ x * u₁ x - uHat₁ x * u₀ x = 1) ∧
        u₀ =o[leftFilter b] uHat₀ ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval d b) volume ∧
        IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval d b) volume) := rfl
@[simp, grind =] theorem isPrincipalNonprincipalPairRight_iff (a b : EReal) (p q r : ℝ → ℝ)
    (d lam : ℝ) (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) :
    IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁ ↔
      IsRealSLHomSol a b p q r lam u₀ u₁ ∧ IsRealSLHomSol a b p q r lam uHat₀ uHat₁ ∧
        (∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0 ∧ uHat₀ x ≠ 0) ∧
        (∀ x ∈ openInterval a b, uHat₀ x * u₁ x - uHat₁ x * u₀ x = 1) ∧
        u₀ =o[leftFilter b] uHat₀ ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval d b) volume ∧
        IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval d b) volume := Iff.rfl

/-- Principal (minimal) real solution `(u₀, u₁)` of `(τ - lam) u = 0` at `a`. -/
@[expose] def IsPrincipalAtLeft (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop :=
  IsRealSLHomSol a b p q r lam u₀ u₁ ∧ ∃ c ∈ openInterval a b,
    (∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0) ∧
    ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume
theorem isPrincipalAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) :
    IsPrincipalAtLeft a b p q r lam u₀ u₁ = (IsRealSLHomSol a b p q r lam u₀ u₁ ∧
      ∃ c ∈ openInterval a b, (∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0) ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume) := rfl
@[simp, grind =] theorem isPrincipalAtLeft_iff (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ)
    (u₀ u₁ : ℝ → ℝ) : IsPrincipalAtLeft a b p q r lam u₀ u₁ ↔
      IsRealSLHomSol a b p q r lam u₀ u₁ ∧ ∃ c ∈ openInterval a b,
        (∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0) ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume := Iff.rfl

/-- Nonprincipal real solution `(v₀, v₁)` of `(τ - lam) v = 0` at `a`. -/
@[expose] def IsNonprincipalAtLeft (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (v₀ v₁ : ℝ → ℝ) :
    Prop :=
  IsRealSLHomSol a b p q r lam v₀ v₁ ∧ ∃ u₀ u₁ : ℝ → ℝ,
    IsPrincipalAtLeft a b p q r lam u₀ u₁ ∧ ∃ x ∈ openInterval a b, v₀ x * u₁ x - v₁ x * u₀ x ≠ 0
theorem isNonprincipalAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (v₀ v₁ : ℝ → ℝ) :
    IsNonprincipalAtLeft a b p q r lam v₀ v₁ = (IsRealSLHomSol a b p q r lam v₀ v₁ ∧
      ∃ u₀ u₁ : ℝ → ℝ, IsPrincipalAtLeft a b p q r lam u₀ u₁ ∧
        ∃ x ∈ openInterval a b, v₀ x * u₁ x - v₁ x * u₀ x ≠ 0) := rfl
@[simp, grind =] theorem isNonprincipalAtLeft_iff (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ)
    (v₀ v₁ : ℝ → ℝ) : IsNonprincipalAtLeft a b p q r lam v₀ v₁ ↔
      IsRealSLHomSol a b p q r lam v₀ v₁ ∧ ∃ u₀ u₁ : ℝ → ℝ,
        IsPrincipalAtLeft a b p q r lam u₀ u₁ ∧
          ∃ x ∈ openInterval a b, v₀ x * u₁ x - v₁ x * u₀ x ≠ 0 := Iff.rfl

/-- Principal (minimal) real solution `(u₀, u₁)` of `(τ - lam) u = 0` at `b`. -/
@[expose] def IsPrincipalAtRight (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop :=
  IsRealSLHomSol a b p q r lam u₀ u₁ ∧ ∃ d ∈ openInterval a b,
    (∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0) ∧
    ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval d b) volume
theorem isPrincipalAtRight_def (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) :
    IsPrincipalAtRight a b p q r lam u₀ u₁ = (IsRealSLHomSol a b p q r lam u₀ u₁ ∧
      ∃ d ∈ openInterval a b, (∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0) ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval d b) volume) := rfl
@[simp, grind =] theorem isPrincipalAtRight_iff (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ)
    (u₀ u₁ : ℝ → ℝ) : IsPrincipalAtRight a b p q r lam u₀ u₁ ↔
      IsRealSLHomSol a b p q r lam u₀ u₁ ∧ ∃ d ∈ openInterval a b,
        (∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0) ∧
        ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval d b) volume := Iff.rfl

/-- Nonprincipal real solution `(v₀, v₁)` of `(τ - lam) v = 0` at `b`. -/
@[expose] def IsNonprincipalAtRight (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (v₀ v₁ : ℝ → ℝ) :
    Prop :=
  IsRealSLHomSol a b p q r lam v₀ v₁ ∧ ∃ u₀ u₁ : ℝ → ℝ,
    IsPrincipalAtRight a b p q r lam u₀ u₁ ∧ ∃ x ∈ openInterval a b, v₀ x * u₁ x - v₁ x * u₀ x ≠ 0
theorem isNonprincipalAtRight_def (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (v₀ v₁ : ℝ → ℝ) :
    IsNonprincipalAtRight a b p q r lam v₀ v₁ = (IsRealSLHomSol a b p q r lam v₀ v₁ ∧
      ∃ u₀ u₁ : ℝ → ℝ, IsPrincipalAtRight a b p q r lam u₀ u₁ ∧
        ∃ x ∈ openInterval a b, v₀ x * u₁ x - v₁ x * u₀ x ≠ 0) := rfl
@[simp, grind =] theorem isNonprincipalAtRight_iff (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ)
    (v₀ v₁ : ℝ → ℝ) : IsNonprincipalAtRight a b p q r lam v₀ v₁ ↔
      IsRealSLHomSol a b p q r lam v₀ v₁ ∧ ∃ u₀ u₁ : ℝ → ℝ,
        IsPrincipalAtRight a b p q r lam u₀ u₁ ∧
          ∃ x ∈ openInterval a b, v₀ x * u₁ x - v₁ x * u₀ x ≠ 0 := Iff.rfl

section CoreTheory

variable {a b : EReal} {p q r : ℝ → ℝ}

/-- Reflection sends `openInterval (-b) (-a)` to `openInterval a b`. -/
lemma neg_mem_openInterval {x : ℝ} (hx : x ∈ openInterval (-b) (-a)) :
    -x ∈ openInterval a b :=
  ⟨by rw [EReal.coe_neg]; exact EReal.lt_neg_comm.mp hx.2,
    by rw [EReal.coe_neg]; exact EReal.neg_lt_comm.mp hx.1⟩
/-- Reflection sends `openInterval a b` to `openInterval (-b) (-a)`. -/
lemma neg_mem_openInterval_symm {x : ℝ} (hx : x ∈ openInterval a b) :
    -x ∈ openInterval (-b) (-a) :=
  ⟨EReal.neg_lt_neg_iff.mpr hx.2, by rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.mpr hx.1⟩
private lemma preimage_neg_openInterval_right (b : EReal) (d : ℝ) :
    Neg.neg ⁻¹' openInterval (d : EReal) b = openInterval (-b) ((-d : ℝ) : EReal) := by
  ext x; simp only [mem_preimage, mem_openInterval_iff, EReal.coe_neg]
  rw [EReal.lt_neg_comm, EReal.neg_lt_comm, and_comm]
private lemma isCountablyGenerated_rightFilter (a : EReal) :
    (rightFilter a).IsCountablyGenerated := by
  induction a using EReal.rec with
  | bot => rw [rightFilter_bot]; infer_instance
  | coe a₀ => rw [rightFilter_coe]; infer_instance
  | top =>
    rw [rightFilter_def, show Set.Ioi (⊤ : EReal) = ∅ by ext; simp, nhdsWithin_empty,
      Filter.comap_bot]; infer_instance
private lemma map_neg_rightFilter (b : EReal) :
    Filter.map Neg.neg (rightFilter (-b)) = leftFilter b := by
  induction b using EReal.rec with
  | bot =>
    rw [EReal.neg_bot, rightFilter_def, leftFilter_def,
      show Set.Iio (⊥ : EReal) = ∅ by ext; simp, show Set.Ioi (⊤ : EReal) = ∅ by ext; simp]; simp
  | coe b₀ =>
    rw [← EReal.coe_neg, rightFilter_coe, leftFilter_coe]; ext s
    simp only [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨fun ⟨U, hU, hs⟩ ↦ ⟨Neg.neg ⁻¹' U, continuous_neg.continuousAt.preimage_mem_nhds
        (by simpa using hU), fun y ⟨hyU, hyb⟩ ↦ by simpa using hs ⟨hyU, neg_lt_neg hyb⟩⟩,
      fun ⟨U, hU, hs⟩ ↦ ⟨Neg.neg ⁻¹' U, continuous_neg.continuousAt.preimage_mem_nhds
        (by simpa using hU), fun y ⟨hyU, hyb⟩ ↦ hs ⟨hyU, neg_lt.mp (mem_Ioi.mp hyb)⟩⟩⟩
  | top => rw [EReal.neg_top, rightFilter_bot, leftFilter_top, Filter.map_neg_atBot]
private lemma isLittleO_leftFilter_iff_reflect {f g : ℝ → ℝ} :
    f =o[leftFilter b] g ↔ (fun x ↦ f (-x)) =o[rightFilter (-b)] (fun x ↦ -g (-x)) := by
  rw [← map_neg_rightFilter b, Asymptotics.isLittleO_map]
  exact Asymptotics.isLittleO_neg_right.symm
private lemma integrableOn_right_iff_reflect {d : ℝ} {F : ℝ → ℝ} :
    IntegrableOn F (openInterval d b) volume ↔
      IntegrableOn (fun x ↦ F (-x)) (openInterval (-b) ((-d : ℝ) : EReal)) volume := by
  have heq := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (f := F) (s := openInterval (d : EReal) b) (Homeomorph.neg ℝ).measurableEmbedding
  rw [preimage_neg_openInterval_right] at heq; exact heq.symm

/-- Endpoint reflection equivalence for `IsPrincipalNonprincipalPairRight` and
`IsPrincipalNonprincipalPairLeft`. -/
theorem isPrincipalNonprincipalPairRight_iff_reflect (h : Hypothesis2_1 a b p q r) (d lam : ℝ)
    (u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ) :
    IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁ ↔
      IsPrincipalNonprincipalPairLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x))
        (fun x ↦ r (-x)) (-d) lam (fun x ↦ u₀ (-x)) (fun x ↦ -u₁ (-x))
        (fun x ↦ -uHat₀ (-x)) (fun x ↦ uHat₁ (-x)) := by
  refine ⟨fun ⟨hu, huHat, hne, hW, ho, hnint, hint⟩ ↦
      ⟨hu.reflect h, by simpa only [neg_one_mul, neg_neg] using
          (huHat.reflect h).const_mul (k := -1) (by norm_num),
        fun x hx hxd ↦ let ⟨h1, h2⟩ := hne (-x) (neg_mem_openInterval hx) (by linarith)
          ⟨h1, neg_ne_zero.mpr h2⟩,
        fun x hx ↦ by linarith [hW (-x) (neg_mem_openInterval hx)],
        isLittleO_leftFilter_iff_reflect.mp ho,
        fun hc ↦ hnint (integrableOn_right_iff_reflect.mpr hc),
        (integrableOn_right_iff_reflect.mp hint).congr (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [inv_neg, neg_sq])⟩,
    fun ⟨hu_ref, huHat_ref, hne, hW, ho, hnint, hint⟩ ↦
      ⟨by simpa only [neg_neg] using hu_ref.reflect h.reflect,
        by simpa only [neg_one_mul, neg_neg] using
          (huHat_ref.reflect h.reflect).const_mul (k := -1) (by norm_num),
        fun x hx hdx ↦ let ⟨h1, h2⟩ := hne (-x) (neg_mem_openInterval_symm hx) (by linarith)
          ⟨by simpa using h1, by simpa using h2⟩,
        fun x hx ↦ by
          have hWx := hW (-x) (neg_mem_openInterval_symm hx); simp only [neg_neg] at hWx; linarith,
        isLittleO_leftFilter_iff_reflect.mpr ho,
        fun hc ↦ hnint (integrableOn_right_iff_reflect.mp hc),
        integrableOn_right_iff_reflect.mpr (hint.congr (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [inv_neg, neg_sq]))⟩⟩

/-- Reflection equivalence between `IsPrincipalAtRight` and `IsPrincipalAtLeft`. -/
theorem isPrincipalAtRight_iff_reflect (h : Hypothesis2_1 a b p q r) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) :
    IsPrincipalAtRight a b p q r lam u₀ u₁ ↔
      IsPrincipalAtLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) lam
        (fun x ↦ u₀ (-x)) (fun x ↦ -u₁ (-x)) := by
  refine ⟨fun ⟨hu, d, hd, hne, hnint⟩ ↦ ⟨hu.reflect h, -d, neg_mem_openInterval_symm hd,
      fun x hx hxd ↦ hne (-x) (neg_mem_openInterval hx) (by linarith),
      fun hc ↦ hnint (integrableOn_right_iff_reflect.mpr hc)⟩,
    fun ⟨hu_ref, c, hc, hne, hnint⟩ ↦ ⟨by simpa only [neg_neg] using hu_ref.reflect h.reflect,
      -c, neg_mem_openInterval hc, fun x hx hcx ↦ by
        simpa only [neg_neg] using hne (-x) (neg_mem_openInterval_symm hx) (by linarith),
      fun hc' ↦ hnint (by simpa only [neg_neg] using integrableOn_right_iff_reflect.mp hc')⟩⟩

/-- Reflection equivalence between `IsNonprincipalAtRight` and `IsNonprincipalAtLeft`. -/
theorem isNonprincipalAtRight_iff_reflect (h : Hypothesis2_1 a b p q r) (lam : ℝ)
    (v₀ v₁ : ℝ → ℝ) :
    IsNonprincipalAtRight a b p q r lam v₀ v₁ ↔
      IsNonprincipalAtLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) lam
        (fun x ↦ v₀ (-x)) (fun x ↦ -v₁ (-x)) := by
  refine ⟨fun ⟨hv, u₀, u₁, hu, x₀, hx₀, hW⟩ ↦
      ⟨hv.reflect h, fun x ↦ u₀ (-x), fun x ↦ -u₁ (-x),
        (isPrincipalAtRight_iff_reflect h lam u₀ u₁).mp hu, -x₀, neg_mem_openInterval_symm hx₀,
        fun h0 ↦ by simp only [neg_neg] at h0; exact hW (by linarith)⟩,
    fun ⟨hv_ref, u₀, u₁, hu_ref, x₀, hx₀, hW⟩ ↦
      ⟨by simpa only [neg_neg] using hv_ref.reflect h.reflect, fun x ↦ u₀ (-x), fun x ↦ -u₁ (-x),
        (isPrincipalAtRight_iff_reflect h lam _ _).mpr (by simpa only [neg_neg] using hu_ref),
        -x₀, neg_mem_openInterval hx₀,
        fun h0 ↦ by simp only [neg_neg] at h0; exact hW (by linarith)⟩⟩

private lemma real_sub_eq_inv_p_integral {u₀ u₁ : ℝ → ℝ}
    (hu : IsQuasiDiffPair a b p (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ)))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) :
    u₀ d - u₀ c = ∫ t in c..d, (p t)⁻¹ * u₁ t := by
  apply Complex.ofReal_injective; rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal]
  exact (hu.2.2 c d hc hd hcd).2.trans (intervalIntegral.integral_congr fun _ _ ↦ by simp)
private lemma real_quasiDeriv_sub_eq_integral {lam : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
      (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) :
    u₁ d - u₁ c = ∫ t in c..d, (q t - lam * r t) * u₀ t := by
  apply Complex.ofReal_injective; rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal]
  exact (hu.2.2 c d hc hd hcd).2.trans
    (intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring)
private lemma real_wronskian_eq_const (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ v₀ v₁ : ℝ → ℝ}
    (hu : IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
      (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)))
    (hv : IsSLQuasiSol a b p q r (fun t ↦ (v₀ t : ℂ)) (fun t ↦ (v₁ t : ℂ))
      (fun t ↦ (lam : ℂ) * (v₀ t : ℂ)))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    u₀ d * v₁ d - u₁ d * v₀ d = u₀ c * v₁ c - u₁ c * v₀ c :=
  Complex.ofReal_injective <| by
    simpa only [slWronskian_apply, Complex.ofReal_sub, Complex.ofReal_mul] using
      slWronskian_eq_const_of_hom h hu hv hc hd
/-- Existence of a nontrivial real homogeneous solution with prescribed initial data at `x₀`. -/
lemma exists_realSLHomSol_initial (h : Hypothesis2_1 a b p q r) (lam : ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) {α₀ α₁ : ℝ} (hα : α₀ ≠ 0 ∨ α₁ ≠ 0) :
    ∃ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ ∧ u₀ x₀ = α₀ ∧ u₁ x₀ = α₁ := by
  let U₀ := slHomSol h (lam : ℂ) x₀ α₀ α₁; let U₁ := slHomQuasiDeriv h (lam : ℂ) x₀ α₀ α₁
  have hsol := isSLQuasiSol_slHomSol h (lam : ℂ) hx₀ α₀ α₁
  have hre0 : ∀ x ∈ openInterval a b, ((U₀ x).re : ℂ) = U₀ x := fun x hx ↦ Complex.ext rfl
    (by simpa using (im_slHomSol_eq_zero h (Complex.ofReal_im lam) hx₀
      (Complex.ofReal_im α₀) (Complex.ofReal_im α₁) hx).1.symm)
  have hinit0 : (U₀ x₀).re = α₀ := by simp [U₀, slHomSol_initial h (lam : ℂ) hx₀]
  have hinit1 : (U₁ x₀).re = α₁ := by simp [U₁, slHomQuasiDeriv_initial h (lam : ℂ) hx₀]
  have hhalf := (hsol.add h hsol.conj).smul (2⁻¹ : ℂ)
  rw [show (fun t ↦ (2⁻¹ : ℂ) * (U₀ t + conj (U₀ t))) = fun t ↦ ((U₀ t).re : ℂ) from
      funext fun _ ↦ by rw [Complex.add_conj]; push_cast; ring,
    show (fun t ↦ (2⁻¹ : ℂ) * (U₁ t + conj (U₁ t))) = fun t ↦ ((U₁ t).re : ℂ) from
      funext fun _ ↦ by rw [Complex.add_conj]; push_cast; ring] at hhalf
  refine ⟨fun x ↦ (U₀ x).re, fun x ↦ (U₁ x).re, ⟨hhalf.congr_rhs h
    (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [Complex.add_conj, Complex.re_ofReal_mul]; push_cast
      change (2⁻¹ : ℂ) * (2 * ((lam : ℂ) * ((U₀ t).re : ℂ))) = (lam : ℂ) * ((U₀ t).re : ℂ); ring),
    ?_⟩, hinit0, hinit1⟩
  by_contra hzero; push Not at hzero
  obtain ⟨_, h1_eq⟩ := hsol.1.eqOn_of_ae_eq h (IsQuasiDiffPair.zero a b p) (by
    rw [ae_slMeasure_eq h]
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with x hx
    change U₀ x = 0; rw [← hre0 x hx, hzero x hx, Complex.ofReal_zero])
  exact hα.elim (fun hne ↦ hne (hinit0 ▸ hzero x₀ hx₀))
    (fun hne ↦ hne (hinit1 ▸ (congrArg Complex.re (h1_eq hx₀)).trans Complex.zero_re))
/-- A nontrivial real homogeneous solution has nonzero quasi-derivative at any zero. -/
lemma quasiDeriv_ne_zero_of_eq_zero (h : Hypothesis2_1 a b p q r) {lam : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : IsRealSLHomSol a b p q r lam u₀ u₁) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b)
    (hu₀ : u₀ x₀ = 0) : u₁ x₀ ≠ 0 := fun hu₁ ↦ by
  have heq1 := eqOn_slHomSol_of_isSLQuasiSol h (lam : ℂ) hx₀ hu.1 (α₀ := 0) (α₁ := 0)
    (by simp [hu₀]) (by simp [hu₁])
  have h0 : IsSLQuasiSol a b p q r (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (lam : ℂ) * 0) := by
    simpa only [mul_zero] using IsSLQuasiSol.zero a b p q r
  have heq2 := eqOn_slHomSol_of_isSLQuasiSol h (lam : ℂ) hx₀ h0 (α₀ := 0) (α₁ := 0) rfl rfl
  obtain ⟨x, hx, hux⟩ := hu.2
  exact hux (Complex.ofReal_eq_zero.mp ((heq1.1 hx).trans (heq2.1 hx).symm))
private lemma real_eq_const_mul_of_wronskian_eq_zero (h : Hypothesis2_1 a b p q r) {lam c : ℝ}
    (hc : c ∈ openInterval a b) {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁)
    (hv : IsRealSLHomSol a b p q r lam v₀ v₁) (huc : u₀ c ≠ 0)
    (hW : v₀ c * u₁ c - v₁ c * u₀ c = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ (∀ x ∈ openInterval a b, v₀ x = k * u₀ x) ∧
      ∀ x ∈ openInterval a b, v₁ x = k * u₁ x := by
  let k : ℝ := v₀ c / u₀ c
  have hvc0 : v₀ c = k * u₀ c := (div_mul_cancel₀ _ huc).symm
  have hvc1 : v₁ c = k * u₁ c := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (v₁ c - k * u₁ c) * u₀ c = 0 by rw [sub_mul, mul_right_comm, ← hvc0]; linarith [hW])
      ).resolve_right huc)
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, zero_mul] at hvc0 hvc1; exact quasiDeriv_ne_zero_of_eq_zero h hv hc hvc0 hvc1
  have heq_v := eqOn_slHomSol_of_isSLQuasiSol h (lam : ℂ) hc hv.1 (α₀ := v₀ c) (α₁ := v₁ c) rfl rfl
  have heq_ku := eqOn_slHomSol_of_isSLQuasiSol h (lam : ℂ) hc (hu.const_mul hk_ne).1
    (α₀ := v₀ c) (α₁ := v₁ c) (by push_cast [hvc0]; rfl) (by push_cast [hvc1]; rfl)
  exact ⟨k, hk_ne,
    fun x hx ↦ Complex.ofReal_injective ((heq_v.1 hx).trans (heq_ku.1 hx).symm |>.trans (by simp)),
    fun x hx ↦ Complex.ofReal_injective ((heq_v.2 hx).trans (heq_ku.2 hx).symm |>.trans (by simp))⟩
/-- Product of an integrable function and a continuous function is integrable on `[x₁, x₂]`. -/
lemma integrableOn_mul_cont_Icc {w f : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hw : IntegrableOn w (Set.Icc x₁ x₂) volume) (hf : ContinuousOn f (Set.Icc x₁ x₂)) :
    IntegrableOn (fun t ↦ w t * f t) (Set.Icc x₁ x₂) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hw.norm.mul_const (max M 0)).mono'
    (hw.aestronglyMeasurable.mul (hf.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hM t ht).trans (le_max_left M 0))
    (abs_nonneg _)
private lemma integrableOn_inv_p_inv_sq_Icc (h : Hypothesis2_1 a b p q r) {u₀ : ℝ → ℝ}
    (hu : ContinuousOn u₀ (openInterval a b)) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b)
    (hx₂ : x₂ ∈ openInterval a b) (hne : ∀ t ∈ Set.Icc x₁ x₂, u₀ t ≠ 0) :
    IntegrableOn (fun t ↦ (p t)⁻¹ * (u₀ t)⁻¹ ^ 2) (Set.Icc x₁ x₂) volume :=
  integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hx₁ hx₂)
    (((hu.mono (Icc_subset_openInterval hx₁ hx₂)).inv₀ hne).pow 2)
private lemma integral_pos_of_ae_pos_Icc {f : ℝ → ℝ} {x₁ x₂ : ℝ} (hlt : x₁ < x₂)
    (hfi : IntegrableOn f (Set.Icc x₁ x₂) volume)
    (hf_pos : ∀ᵐ t ∂volume.restrict (Set.Icc x₁ x₂), 0 < f t) :
    0 < ∫ t in x₁..x₂, f t := by
  rw [intervalIntegral.integral_of_le hlt.le]
  have hp_pos := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hp_pos.mono fun _ ht ↦ ht.le)
    (hfi.mono_set Ioc_subset_Icc_self)]
  have h1 : (volume.restrict (Set.Ioc x₁ x₂)) {t | ¬ 0 < f t} = 0 := ae_iff.mp hp_pos
  rw [Measure.restrict_apply' measurableSet_Ioc] at h1
  have hsub0 : {t ∈ Set.Ioc x₁ x₂ | f t = 0} ⊆ {t | ¬ 0 < f t} ∩ Set.Ioc x₁ x₂ :=
    fun _ ⟨ht1, ht2⟩ ↦ ⟨not_lt_of_ge (le_of_eq ht2), ht1⟩
  have hle := (measure_mono (μ := volume) (fun t ht ↦ if h0 : f t = 0 then Or.inr ⟨ht, h0⟩
    else Or.inl ⟨h0, ht⟩ : Set.Ioc x₁ x₂ ⊆ (Function.support f ∩ Set.Ioc x₁ x₂) ∪
      {t ∈ Set.Ioc x₁ x₂ | f t = 0})).trans (measure_union_le _ _)
  rw [measure_mono_null hsub0 h1, add_zero] at hle
  exact (Real.volume_Ioc ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).trans_le hle
/-- Strict positivity of `∫ p⁻¹` on a nondegenerate subinterval `[x₁, x₂]`. -/
lemma integral_inv_p_pos (h : Hypothesis2_1 a b p q r)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂) :
    0 < ∫ t in x₁..x₂, (p t)⁻¹ :=
  integral_pos_of_ae_pos_Icc hlt (h.integrableOn_inv_p_Icc hx₁ hx₂)
    ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hx₁ hx₂) h.ae_p_pos).mono
      fun _ ht ↦ inv_pos.mpr ht)
/-- Strict positivity of `∫ r` on a nondegenerate subinterval `[x₁, x₂]`. -/
lemma integral_r_pos (h : Hypothesis2_1 a b p q r)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂) :
    0 < ∫ t in x₁..x₂, r t :=
  integral_pos_of_ae_pos_Icc hlt (h.integrableOn_r_Icc hx₁ hx₂)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hx₁ hx₂) h.ae_r_pos)
private lemma integral_inv_p_inv_sq_pos (h : Hypothesis2_1 a b p q r) {u₀ : ℝ → ℝ}
    (hu : ContinuousOn u₀ (openInterval a b)) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b)
    (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂) (hne : ∀ t ∈ Set.Icc x₁ x₂, u₀ t ≠ 0) :
    0 < ∫ t in x₁..x₂, (p t)⁻¹ * (u₀ t)⁻¹ ^ 2 := by
  refine integral_pos_of_ae_pos_Icc hlt (integrableOn_inv_p_inv_sq_Icc h hu hx₁ hx₂ hne) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hx₁ hx₂)
    h.ae_p_pos, ae_restrict_mem measurableSet_Icc] with t hpt ht
  exact mul_pos (inv_pos.mpr hpt) (sq_pos_of_ne_zero (inv_ne_zero (hne t ht)))
private lemma quotient_sub_eq_wronskian_integral (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁)
    (hv : IsRealSLHomSol a b p q r lam v₀ v₁) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b)
    (hx₂ : x₂ ∈ openInterval a b) (hle : x₁ ≤ x₂) (hne : ∀ t ∈ Set.Icc x₁ x₂, u₀ t ≠ 0) :
    v₀ x₂ / u₀ x₂ - v₀ x₁ / u₀ x₁ =
      -(v₀ x₂ * u₁ x₂ - v₁ x₂ * u₀ x₂) * ∫ t in x₁..x₂, (p t)⁻¹ * (u₀ t)⁻¹ ^ 2 := by
  have hsub := Icc_subset_openInterval hx₁ hx₂
  have hpi := h.integrableOn_inv_p_Icc hx₁ hx₂
  have hdu := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := u₀) hle (integrableOn_mul_cont_Icc hpi (hu.continuousOn.2.mono hsub))).mpr fun t ht ↦ by
      rw [← real_sub_eq_inv_p_integral hu.1.1 hx₁ (hsub ht) ht.1]; abel
  have hdv := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := v₀) hle (integrableOn_mul_cont_Icc hpi (hv.continuousOn.2.mono hsub))).mpr fun t ht ↦ by
      rw [← real_sub_eq_inv_p_integral hv.1.1 hx₁ (hsub ht) ht.1]; abel
  let W : ℝ := v₀ x₂ * u₁ x₂ - v₁ x₂ * u₀ x₂
  let qfn : ℝ → ℝ := fun s ↦ v₀ s / u₀ s
  have hder : ∀ᵐ t, t ∈ Set.uIoc x₁ x₂ → HasDerivAt qfn (-(W * ((p t)⁻¹ * (u₀ t)⁻¹ ^ 2))) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdu.2,
      (ae_restrict_iff' measurableSet_Icc).mp hdv.2] with t htu htv hmem
    have ht_cc : t ∈ Set.Icc x₁ x₂ := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem)
    refine ((htv ht_cc).div (htu ht_cc) (hne t ht_cc)).congr_deriv ?_
    have hu_ne : u₀ t ≠ 0 := hne t ht_cc
    have hWt : v₀ t * u₁ t - v₁ t * u₀ t = W := real_wronskian_eq_const h hv.1 hu.1 hx₂ (hsub ht_cc)
    rw [inv_pow]; field_simp [hu_ne]; linear_combination -(p t)⁻¹ * hWt
  have heq := (hdv.1.div (K := ℝ) hdu.1 fun t ht ↦ hne t (uIcc_of_le hle ▸ ht)
    ).integral_eq_sub_of_ae_hasDerivAt (γ := qfn) hder
  dsimp only [qfn] at heq; rw [← heq]
  simp only [W, neg_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
private lemma aecover_Ioo_rightFilter {c : ℝ} :
    AECover (volume.restrict (openInterval a c)) (rightFilter a) (fun x ↦ Set.Ioo x c) :=
  aecover_restrict_of_ae_imp (MeasurableSet.openInterval a c)
    (Filter.Eventually.of_forall fun _ ht ↦ Filter.mem_of_superset
      (openInterval_mem_rightFilter ht.1) fun _ hx ↦
        ⟨EReal.coe_lt_coe_iff.mp hx.2, EReal.coe_lt_coe_iff.mp ht.2⟩)
    (fun _ ↦ measurableSet_Ioo)
private lemma aestronglyMeasurable_inv_p_inv_sq_left (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) {u₀ : ℝ → ℝ} (hu : ContinuousOn u₀ (openInterval a b)) :
    AEStronglyMeasurable (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2)
      (volume.restrict (openInterval a c)) ∧
      0 ≤ᵐ[volume.restrict (openInterval a c)] fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2 := by
  have hsub : openInterval a (c : EReal) ⊆ openInterval a b := fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hc.2⟩
  have h_ac := h.mono hc.1 le_rfl hc.2.le
  refine ⟨(h_ac.aestronglyMeasurable_p.aemeasurable.inv.mul
    ((((hu.mono hsub).aestronglyMeasurable
      (MeasurableSet.openInterval a c)).aemeasurable.inv).pow_const 2)).aestronglyMeasurable,
    h_ac.ae_p_pos.mono fun _ hpx ↦ mul_nonneg (inv_pos.mpr hpx).le (sq_nonneg _)⟩
private lemma integrableOn_left_iff_lintegral_lt_top {c : ℝ} {F : ℝ → ℝ}
    (hm : AEStronglyMeasurable F (volume.restrict (openInterval a c)))
    (hnn : 0 ≤ᵐ[volume.restrict (openInterval a c)] F) :
    IntegrableOn F (openInterval a c) volume ↔
      (∫⁻ x in openInterval a c, ENNReal.ofReal (F x)) < ⊤ :=
  ⟨fun hi ↦ (hasFiniteIntegral_iff_ofReal hnn).mp hi.2,
    fun hlt ↦ ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩⟩
private lemma setIntegral_Ioo_eq_intervalIntegral {F : ℝ → ℝ} {x c : ℝ} (hxc : x ≤ c) :
    (∫ t in Set.Ioo x c, F t) = ∫ t in x..c, F t := by
  rw [intervalIntegral.integral_of_le hxc]; exact setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
private lemma integrableOn_left_iff_exists_integral_le {c : ℝ} (hac : a < (c : EReal)) {F : ℝ → ℝ}
    (hm : AEStronglyMeasurable F (volume.restrict (openInterval a c)))
    (hnn : 0 ≤ᵐ[volume.restrict (openInterval a c)] F)
    (hloc : ∀ x ∈ openInterval a c, IntegrableOn F (Set.Icc x c) volume) :
    IntegrableOn F (openInterval a c) volume ↔
      ∃ M : ℝ, ∀ x ∈ openInterval a c, (∫ t in x..c, F t) ≤ M := by
  refine ⟨fun hi ↦ ⟨∫ t in openInterval a c, F t, fun x hx ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  · have hsub : Set.Ioo x c ⊆ openInterval a c := fun _ ht ↦
      ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
    rw [← setIntegral_Ioo_eq_intervalIntegral (EReal.coe_lt_coe_iff.mp hx.2).le]
    exact setIntegral_mono_set hi hnn (Filter.Eventually.of_forall hsub)
  · have := rightFilter_neBot hac; have := isCountablyGenerated_rightFilter a
    refine aecover_Ioo_rightFilter.integrable_of_lintegral_eNorm_bounded (max M 0) hm ?_
    filter_upwards [openInterval_mem_rightFilter hac] with x hx
    have hsub : Set.Ioo x c ⊆ openInterval a c := fun _ ht ↦
      ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
    have hnn_x := ae_restrict_of_ae_restrict_of_subset hsub hnn
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
      show (∫⁻ t in Set.Ioo x c, ‖F t‖ₑ) = ENNReal.ofReal (∫ t in Set.Ioo x c, F t) from
        (lintegral_congr_ae (hnn_x.mono fun _ ht ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht])).trans
          (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            ((hloc x hx).mono_set Ioo_subset_Icc_self) hnn_x).symm,
      setIntegral_Ioo_eq_intervalIntegral (EReal.coe_lt_coe_iff.mp hx.2).le]
    exact ENNReal.ofReal_le_ofReal ((hM x hx).trans (le_max_left M 0))
private lemma not_integrableOn_left_iff_tendsto_atTop {c : ℝ} (hac : a < (c : EReal)) {F : ℝ → ℝ}
    (hm : AEStronglyMeasurable F (volume.restrict (openInterval a c)))
    (hnn : 0 ≤ᵐ[volume.restrict (openInterval a c)] F)
    (hloc : ∀ x ∈ openInterval a c, IntegrableOn F (Set.Icc x c) volume) :
    ¬ IntegrableOn F (openInterval a c) volume ↔
      Tendsto (fun x ↦ ∫ t in x..c, F t) (rightFilter a) atTop := by
  rw [integrableOn_left_iff_exists_integral_le hac hm hnn hloc]; push Not
  refine ⟨fun hunb ↦ Filter.tendsto_atTop.mpr fun B ↦ ?_, fun htend M ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hBx₀⟩ := hunb B
    filter_upwards [openInterval_mem_rightFilter hx₀.1] with x hx
    have hxx₀ : x ≤ x₀ := (EReal.coe_lt_coe_iff.mp hx.2).le
    have hx₀c : x₀ ≤ c := (EReal.coe_lt_coe_iff.mp hx₀.2).le
    have hsub_xx₀ : Set.Ioo x x₀ ⊆ openInterval a c := fun _ ht ↦
      ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), (EReal.coe_lt_coe_iff.mpr ht.2).trans hx₀.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hxx₀).mpr
        ((hloc x ⟨hx.1, hx.2.trans hx₀.2⟩).mono_set (Icc_subset_Icc le_rfl hx₀c)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx₀c).mpr (hloc x₀ hx₀))
    have hnonneg : 0 ≤ ∫ t in x..x₀, F t := setIntegral_Ioo_eq_intervalIntegral hxx₀ ▸
      setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub_xx₀ hnn)
    linarith [hBx₀, hsplit]
  · have := rightFilter_neBot hac
    obtain ⟨x, hMx, hx⟩ := ((htend.eventually_gt_atTop M).and
      (openInterval_mem_rightFilter hac)).exists
    exact ⟨x, hx, hMx⟩
private lemma integral_left_sub_intervalIntegral {c : ℝ} {F : ℝ → ℝ}
    (hi : IntegrableOn F (openInterval a c) volume) {x : ℝ} (hx : x ∈ openInterval a c) :
    (∫ t in openInterval a c, F t) - (∫ t in x..c, F t) = ∫ t in openInterval a x, F t := by
  have hpart : openInterval a (c : EReal) = openInterval a x ∪ Set.Ico x c := by
    ext t; simp only [mem_openInterval_iff, mem_union, mem_Ico]
    exact ⟨fun ⟨hat, htc⟩ ↦ if htx : t < x then Or.inl ⟨hat, EReal.coe_lt_coe_iff.mpr htx⟩
        else Or.inr ⟨le_of_not_gt htx, EReal.coe_lt_coe_iff.mp htc⟩,
      fun h ↦ h.elim (fun ⟨hat, htx⟩ ↦ ⟨hat, htx.trans hx.2⟩) (fun ⟨hxt, htc⟩ ↦
        ⟨hx.1.trans_le (EReal.coe_le_coe_iff.mpr hxt), EReal.coe_lt_coe_iff.mpr htc⟩)⟩
  have hsub1 : openInterval a (x : EReal) ⊆ openInterval a c := fun _ ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
  have hsub2 : Set.Ico x c ⊆ openInterval a c := fun _ ht ↦
    ⟨hx.1.trans_le (EReal.coe_le_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
  have hdisj : Disjoint (openInterval a x) (Set.Ico x c) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦ (EReal.coe_lt_coe_iff.mp ht1.2).not_ge ht2.1
  rw [hpart, setIntegral_union hdisj measurableSet_Ico (hi.mono_set hsub1) (hi.mono_set hsub2),
    intervalIntegral.integral_of_le (EReal.coe_lt_coe_iff.mp hx.2).le,
    setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc]; ring
private lemma tendsto_integral_openInterval_left_zero {c : ℝ} (hac : a < (c : EReal)) {F : ℝ → ℝ}
    (hi : IntegrableOn F (openInterval a c) volume) :
    Tendsto (fun x : ℝ ↦ ∫ t in openInterval a x, F t) (rightFilter a) (𝓝 0) := by
  have := isCountablyGenerated_rightFilter a
  have ht := (tendsto_const_nhds (x := ∫ t in openInterval a c, F t)).sub
    (aecover_Ioo_rightFilter.integral_tendsto_of_countably_generated hi)
  rw [sub_self] at ht; refine ht.congr' ?_
  filter_upwards [openInterval_mem_rightFilter hac] with x hx
  have hsub : Set.Ioo x c ⊆ openInterval a c := fun _ ht ↦
    ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
  rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
    setIntegral_Ioo_eq_intervalIntegral (EReal.coe_lt_coe_iff.mp hx.2).le,
    integral_left_sub_intervalIntegral hi hx]
private lemma exists_openInterval_of_eventually_rightFilter {c : ℝ} (hac : a < (c : EReal))
    {P : ℝ → Prop} (hP : ∀ᶠ x in rightFilter a, P x) :
    ∃ c' ∈ openInterval a c, ∀ x ∈ openInterval a c', P x := by
  induction a using EReal.rec with
  | bot =>
    rw [rightFilter_bot, Filter.Eventually, Filter.mem_atBot_sets] at hP; obtain ⟨B, hB⟩ := hP
    exact ⟨min B (c - 1), by rw [openInterval_bot_coe, mem_Iio]; linarith [min_le_right B (c - 1)],
      fun x hx ↦ hB x ((EReal.coe_lt_coe_iff.mp hx.2).le.trans (min_le_left _ _))⟩
  | coe a₀ =>
    rw [rightFilter_coe, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP
    obtain ⟨δ, hδ, hball⟩ := hP
    have hpos := lt_min (half_pos hδ) (half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hac)))
    refine ⟨a₀ + min (δ / 2) ((c - a₀) / 2),
      by rw [openInterval_coe_coe, mem_Ioo]; exact ⟨by linarith,
        by linarith [min_le_right (δ / 2) ((c - a₀) / 2)]⟩, fun x hx ↦ ?_⟩
    rw [openInterval_coe_coe] at hx; refine hball (y := x) ?_ hx.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2, min_le_left (δ / 2) ((c - a₀) / 2)]
  | top => exact absurd hac (not_lt_of_ge le_top)

/-- Extended Lebesgue integral divergence for the principal component at `a`. -/
theorem IsPrincipalNonprincipalPairLeft.lintegral_principal_eq_top (h : Hypothesis2_1 a b p q r)
    {c lam : ℝ} (hc : c ∈ openInterval a b) {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) :
    (∫⁻ x in openInterval a c, ENNReal.ofReal ((p x)⁻¹ * (u₀ x)⁻¹ ^ 2)) = ⊤ := by
  obtain ⟨hm, hnn⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc hp.1.continuousOn.1
  by_contra hne
  exact hp.2.2.2.2.2.1
    ((integrableOn_left_iff_lintegral_lt_top hm hnn).mpr (lt_top_iff_ne_top.mpr hne))

/-- Extended Lebesgue integral finiteness for the nonprincipal component at `a`. -/
theorem IsPrincipalNonprincipalPairLeft.lintegral_nonprincipal_lt_top (h : Hypothesis2_1 a b p q r)
    {c lam : ℝ} (hc : c ∈ openInterval a b) {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) :
    (∫⁻ x in openInterval a c, ENNReal.ofReal ((p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2)) < ⊤ :=
  let ⟨hm, hnn⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc hp.2.1.continuousOn.1
  (integrableOn_left_iff_lintegral_lt_top hm hnn).mp hp.2.2.2.2.2.2

/-- Extended Lebesgue integral divergence for the principal component at `b`. -/
theorem IsPrincipalNonprincipalPairRight.lintegral_principal_eq_top (h : Hypothesis2_1 a b p q r)
    {d lam : ℝ} (hd : d ∈ openInterval a b) {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁) :
    (∫⁻ x in openInterval d b, ENNReal.ofReal ((p x)⁻¹ * (u₀ x)⁻¹ ^ 2)) = ⊤ := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding, preimage_neg_openInterval_right]
  exact ((isPrincipalNonprincipalPairRight_iff_reflect h d lam u₀ u₁ uHat₀ uHat₁).mp
    hp).lintegral_principal_eq_top h.reflect (neg_mem_openInterval_symm hd)

/-- Extended Lebesgue integral finiteness for the nonprincipal component at `b`. -/
theorem IsPrincipalNonprincipalPairRight.lintegral_nonprincipal_lt_top (h : Hypothesis2_1 a b p q r)
    {d lam : ℝ} (hd : d ∈ openInterval a b) {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁) :
    (∫⁻ x in openInterval d b, ENNReal.ofReal ((p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2)) < ⊤ := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding, preimage_neg_openInterval_right]
  refine (setLIntegral_congr_fun (MeasurableSet.openInterval _ _) fun _ _ ↦ by
    simp [inv_neg]).trans_lt (((isPrincipalNonprincipalPairRight_iff_reflect h d lam u₀ u₁ uHat₀
      uHat₁).mp hp).lintegral_nonprincipal_lt_top h.reflect (neg_mem_openInterval_symm hd))

/-- The first solution in `IsPrincipalNonprincipalPairLeft` satisfies `IsPrincipalAtLeft`. -/
theorem IsPrincipalNonprincipalPairLeft.isPrincipalAtLeft {c lam : ℝ} (hc : c ∈ openInterval a b)
    {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) :
    IsPrincipalAtLeft a b p q r lam u₀ u₁ :=
  ⟨hp.1, c, hc, fun x hx hxc ↦ (hp.2.2.1 x hx hxc).1, hp.2.2.2.2.2.1⟩

/-- The second solution in `IsPrincipalNonprincipalPairLeft` satisfies `IsNonprincipalAtLeft`. -/
theorem IsPrincipalNonprincipalPairLeft.isNonprincipalAtLeft {c lam : ℝ}
    (hc : c ∈ openInterval a b) {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) :
    IsNonprincipalAtLeft a b p q r lam uHat₀ uHat₁ :=
  ⟨hp.2.1, u₀, u₁, hp.isPrincipalAtLeft hc, c, hc, by rw [hp.2.2.2.1 c hc]; exact one_ne_zero⟩

/-- The first solution in `IsPrincipalNonprincipalPairRight` satisfies `IsPrincipalAtRight`. -/
theorem IsPrincipalNonprincipalPairRight.isPrincipalAtRight {d lam : ℝ} (hd : d ∈ openInterval a b)
    {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁) :
    IsPrincipalAtRight a b p q r lam u₀ u₁ :=
  ⟨hp.1, d, hd, fun x hx hdx ↦ (hp.2.2.1 x hx hdx).1, hp.2.2.2.2.2.1⟩

/-- The second solution in `IsPrincipalNonprincipalPairRight` satisfies `IsNonprincipalAtRight`. -/
theorem IsPrincipalNonprincipalPairRight.isNonprincipalAtRight {d lam : ℝ}
    (hd : d ∈ openInterval a b) {u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ}
    (hp : IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁) :
    IsNonprincipalAtRight a b p q r lam uHat₀ uHat₁ :=
  ⟨hp.2.1, u₀, u₁, hp.isPrincipalAtRight hd, d, hd, by rw [hp.2.2.2.1 d hd]; exact one_ne_zero⟩

private lemma not_integrableOn_inv_p_inv_sq_mono_left (h : Hypothesis2_1 a b p q r) {u₀ : ℝ → ℝ}
    (hu : ContinuousOn u₀ (openInterval a b)) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ openInterval a b)
    (hc₂ : c₂ ∈ openInterval a b) (hle : c₁ ≤ c₂)
    (hne : ∀ x ∈ openInterval a b, x ≤ c₂ → u₀ x ≠ 0)
    (hnint : ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c₂) volume) :
    ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c₁) volume := by
  rcases hle.eq_or_lt with rfl | _
  · exact hnint
  · exact fun hint ↦ hnint ((hint.union (integrableOn_inv_p_inv_sq_Icc h hu hc₁ hc₂ fun t ht ↦
      hne t (Icc_subset_openInterval hc₁ hc₂ ht) ht.2)).mono_set fun x hx ↦
        if hxc₁ : x < c₁ then Or.inl ⟨hx.1, EReal.coe_lt_coe_iff.mpr hxc₁⟩
        else Or.inr ⟨le_of_not_gt hxc₁, (EReal.coe_lt_coe_iff.mp hx.2).le⟩)
private lemma wronskian_ne_zero_asymptotics_left (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hu : IsPrincipalAtLeft a b p q r lam u₀ u₁)
    (hv : IsRealSLHomSol a b p q r lam v₀ v₁) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b)
    (hW : v₀ x₀ * u₁ x₀ - v₁ x₀ * u₀ x₀ ≠ 0) :
    u₀ =o[rightFilter a] v₀ ∧ ∃ c' ∈ openInterval a b,
      (∀ x ∈ openInterval a b, x ≤ c' → v₀ x ≠ 0) ∧
      IntegrableOn (fun x ↦ (p x)⁻¹ * (v₀ x)⁻¹ ^ 2) (openInterval a c') volume := by
  rcases hu with ⟨hu_sol, c, hc, hu_ne, hu_nint⟩
  let W : ℝ := v₀ c * u₁ c - v₁ c * u₀ c
  have hW_ne : W ≠ 0 := fun h0 ↦ hW ((real_wronskian_eq_const h hv.1 hu_sol.1 hc hx₀).trans h0)
  obtain ⟨hmu, hnnu⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc hu_sol.continuousOn.1
  have htw := (not_integrableOn_left_iff_tendsto_atTop hc.1 hmu hnnu fun x hx ↦
    integrableOn_inv_p_inv_sq_Icc h hu_sol.continuousOn.1 ⟨hx.1, hx.2.trans hc.2⟩ hc
      fun t ht ↦ hu_ne t (Icc_subset_openInterval ⟨hx.1, hx.2.trans hc.2⟩ hc ht) ht.2).mp hu_nint
  have ht_abs : Tendsto (fun x ↦ |v₀ x / u₀ x|) (rightFilter a) atTop := by
    rw [Filter.tendsto_atTop]; intro B
    let K : ℝ := (max B 0 + |v₀ c / u₀ c| + 1) / |W|
    filter_upwards [htw.eventually_gt_atTop (max K 0), openInterval_mem_rightFilter hc.1]
      with x hxI hx_ac
    have hx_ab : x ∈ openInterval a b := ⟨hx_ac.1, hx_ac.2.trans hc.2⟩
    have hq := quotient_sub_eq_wronskian_integral h hu_sol hv hx_ab hc
      (EReal.coe_lt_coe_iff.mp hx_ac.2).le
      fun t ht ↦ hu_ne t (Icc_subset_openInterval hx_ab hc ht) ht.2
    have hmul : |W| * K < |W * ∫ t in x..c, (p t)⁻¹ * (u₀ t)⁻¹ ^ 2| := by
      rw [abs_mul, abs_of_pos (lt_of_le_of_lt (le_max_right K 0) hxI)]
      exact mul_lt_mul_of_pos_left ((le_max_left K 0).trans_lt hxI) (abs_pos.mpr hW_ne)
    have hWK : |W| * K = max B 0 + |v₀ c / u₀ c| + 1 := mul_div_cancel₀ _ (abs_ne_zero.mpr hW_ne)
    rw [hWK] at hmul
    have htri := abs_sub_abs_le_abs_sub (W * ∫ t in x..c, (p t)⁻¹ * (u₀ t)⁻¹ ^ 2) (-(v₀ c / u₀ c))
    rw [show W * (∫ t in x..c, (p t)⁻¹ * (u₀ t)⁻¹ ^ 2) - -(v₀ c / u₀ c) = v₀ x / u₀ x by
      dsimp [W]; linarith [hq], abs_neg] at htri
    linarith [htri, hmul, le_max_left B 0]
  have ht_inv : Tendsto (fun x ↦ u₀ x / v₀ x) (rightFilter a) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| (tendsto_inv_atTop_zero.comp ht_abs).congr' <| by
      filter_upwards [openInterval_mem_rightFilter hc.1] with _ _
      simp [Real.norm_eq_abs, abs_div, inv_div]
  obtain ⟨c₁, hc₁_ac, hc₁_gt⟩ := exists_openInterval_of_eventually_rightFilter hc.1
    (ht_abs.eventually_gt_atTop 1)
  obtain ⟨c', hc'⟩ := nonempty_openInterval hc₁_ac.1
  have hc'_ab : c' ∈ openInterval a b := ⟨hc'.1, (hc'.2.trans hc₁_ac.2).trans hc.2⟩
  have hv_ne : ∀ x ∈ openInterval a b, x ≤ c' → v₀ x ≠ 0 := fun x hx hxc' hv0 ↦ by
    have hh := hc₁_gt x ⟨hx.1, (EReal.coe_le_coe_iff.mpr hxc').trans_lt hc'.2⟩
    rw [hv0, zero_div, abs_zero] at hh; linarith
  have ho : u₀ =o[rightFilter a] v₀ := (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [openInterval_mem_rightFilter hc'.1] with x hx h0
    exact absurd h0 (hv_ne x ⟨hx.1, hx.2.trans hc'_ab.2⟩ (EReal.coe_lt_coe_iff.mp hx.2).le))).mpr
      ht_inv
  refine ⟨ho, c', hc'_ab, hv_ne, ?_⟩
  obtain ⟨hmv, hnnv⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc'_ab hv.continuousOn.1
  rw [integrableOn_left_iff_exists_integral_le hc'.1 hmv hnnv fun x hx ↦
    integrableOn_inv_p_inv_sq_Icc h hv.continuousOn.1 ⟨hx.1, hx.2.trans hc'_ab.2⟩ hc'_ab
      fun t ht ↦ hv_ne t (Icc_subset_openInterval ⟨hx.1, hx.2.trans hc'_ab.2⟩ hc'_ab ht) ht.2]
  refine ⟨|W|⁻¹ * (|u₀ c' / v₀ c'| + 1), fun x hx ↦ ?_⟩
  have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc'_ab.2⟩
  have hxc' : x ≤ c' := (EReal.coe_lt_coe_iff.mp hx.2).le
  have hq := quotient_sub_eq_wronskian_integral h hv hu_sol hx_ab hc'_ab hxc'
    fun t ht ↦ hv_ne t (Icc_subset_openInterval hx_ab hc'_ab ht) ht.2
  have hWc' : -(u₀ c' * v₁ c' - u₁ c' * v₀ c') = W := by
    dsimp [W]; linarith [real_wronskian_eq_const h hv.1 hu_sol.1 hc hc'_ab]
  rw [hWc'] at hq
  have hub : |u₀ x / v₀ x| ≤ 1 := by
    rw [← inv_div, abs_inv]
    exact inv_le_one_of_one_le₀ (hc₁_gt x ⟨hx.1, hx.2.trans hc'.2⟩).le
  rw [show ∫ t in x..c', (p t)⁻¹ * (v₀ t)⁻¹ ^ 2 = W⁻¹ * (u₀ c' / v₀ c' - u₀ x / v₀ x) by
    rw [hq, inv_mul_cancel_left₀ hW_ne]]
  calc W⁻¹ * (u₀ c' / v₀ c' - u₀ x / v₀ x)
      ≤ |W⁻¹ * (u₀ c' / v₀ c' - u₀ x / v₀ x)| := le_abs_self _
    _ = |W|⁻¹ * |u₀ c' / v₀ c' - u₀ x / v₀ x| := by rw [abs_mul, abs_inv]
    _ ≤ |W|⁻¹ * (|u₀ c' / v₀ c'| + |u₀ x / v₀ x|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr (abs_nonneg W))
    _ ≤ |W|⁻¹ * (|u₀ c' / v₀ c'| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (abs_nonneg W))
private lemma exists_nonprincipal_partner_left (h : Hypothesis2_1 a b p q r) {c lam : ℝ}
    (hc : c ∈ openInterval a b) {w₀ w₁ : ℝ → ℝ} (hw : IsRealSLHomSol a b p q r lam w₀ w₁)
    (hw_ne : ∀ x ∈ openInterval a b, x ≤ c → w₀ x ≠ 0)
    (hnint : ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (w₀ x)⁻¹ ^ 2) (openInterval a c) volume) :
    ∃ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairLeft a b p q r c lam w₀ w₁ uHat₀ uHat₁ := by
  have hwc_ne : w₀ c ≠ 0 := hw_ne c hc le_rfl
  obtain ⟨_, hnnw⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc hw.continuousOn.1
  obtain ⟨uHat₀, uHat₁, huHat, hHatc0, hHatc1⟩ := exists_realSLHomSol_initial h lam hc
    (α₀ := w₀ c) (α₁ := w₁ c - (w₀ c)⁻¹) (Or.inl hwc_ne)
  have hW_const : ∀ x ∈ openInterval a b, uHat₀ x * w₁ x - uHat₁ x * w₀ x = 1 := fun x hx ↦ by
    rw [real_wronskian_eq_const h huHat.1 hw.1 hc hx, hHatc0, hHatc1]; field_simp [hwc_ne]; ring
  have huHat_ne : ∀ x ∈ openInterval a b, x ≤ c → uHat₀ x ≠ 0 := fun x hx hxc h0 ↦ by
    have hq := quotient_sub_eq_wronskian_integral h hw huHat hx hc hxc
      fun t ht ↦ hw_ne t (Icc_subset_openInterval hx hc ht) ht.2
    rw [hW_const c hc, hHatc0, div_self hwc_ne, h0, zero_div] at hq
    have hnn_xc : 0 ≤ ∫ t in x..c, (p t)⁻¹ * (w₀ t)⁻¹ ^ 2 := by
      rcases hxc.eq_or_lt with rfl | _
      · simp
      · have hsub : Set.Ioo x c ⊆ openInterval a c := fun _ ht ↦
          ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
        exact setIntegral_Ioo_eq_intervalIntegral hxc ▸
          setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hnnw)
    linarith [hq, hnn_xc]
  obtain ⟨ho, c', hc', _, hint'⟩ := wronskian_ne_zero_asymptotics_left h ⟨hw, c, hc, hw_ne, hnint⟩
    huHat hc (by rw [hW_const c hc]; exact one_ne_zero)
  have hint_Hat : IntegrableOn (fun x ↦ (p x)⁻¹ * (uHat₀ x)⁻¹ ^ 2) (openInterval a c) volume := by
    rcases le_or_gt c c' with hle | hlt
    · have hsub : openInterval a (c : EReal) ⊆ openInterval a c' :=
        fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le (EReal.coe_le_coe_iff.mpr hle)⟩
      exact hint'.mono_set hsub
    · exact (hint'.union (integrableOn_inv_p_inv_sq_Icc h huHat.continuousOn.1 hc' hc fun t ht ↦
        huHat_ne t (Icc_subset_openInterval hc' hc ht) ht.2)).mono_set fun x hx ↦
          if hxc' : x < c' then Or.inl ⟨hx.1, EReal.coe_lt_coe_iff.mpr hxc'⟩
          else Or.inr ⟨le_of_not_gt hxc', (EReal.coe_lt_coe_iff.mp hx.2).le⟩
  exact ⟨uHat₀, uHat₁, hw, huHat, fun x hx hxc ↦ ⟨hw_ne x hx hxc, huHat_ne x hx hxc⟩,
    hW_const, ho, hnint, hint_Hat⟩

/-- Construction of a normalized left-endpoint principal/nonprincipal pair on `(a, c]` from any
real solution `(w₀, w₁)` of `(τ - lam) w = 0` nonvanishing on `(a, c]`. -/
theorem exists_principalNonprincipalPairLeft_of_nonvanishing (h : Hypothesis2_1 a b p q r)
    {c lam : ℝ} (hc : c ∈ openInterval a b) {w₀ w₁ : ℝ → ℝ}
    (hw : IsRealSLHomSol a b p q r lam w₀ w₁)
    (hw_ne : ∀ x ∈ openInterval a b, x ≤ c → w₀ x ≠ 0) :
    ∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁ := by
  by_cases hint : IntegrableOn (fun x ↦ (p x)⁻¹ * (w₀ x)⁻¹ ^ 2) (openInterval a c) volume
  · have hwc_ne : w₀ c ≠ 0 := hw_ne c hc le_rfl
    obtain ⟨_, hnnw⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc hw.continuousOn.1
    let I : ℝ := ∫ t in openInterval a c, (p t)⁻¹ * (w₀ t)⁻¹ ^ 2
    have hpos_ax : ∀ x ∈ openInterval a b, x ≤ c →
        0 < ∫ t in openInterval a x, (p t)⁻¹ * (w₀ t)⁻¹ ^ 2 := fun x hx hxc ↦ by
      obtain ⟨s, hs⟩ := nonempty_openInterval hx.1
      have hs_ab : s ∈ openInterval a b := ⟨hs.1, hs.2.trans hx.2⟩
      have hsub_ax : openInterval a (x : EReal) ⊆ openInterval a c :=
        fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le (EReal.coe_le_coe_iff.mpr hxc)⟩
      have hsub_sx : Set.Ioo s x ⊆ openInterval a x :=
        fun _ ht ↦ ⟨hs.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
      refine (integral_inv_p_inv_sq_pos h hw.continuousOn.1 hs_ab hx
        (EReal.coe_lt_coe_iff.mp hs.2) fun t ht ↦
          hw_ne t (Icc_subset_openInterval hs_ab hx ht) (ht.2.trans hxc)).trans_le ?_
      rw [← setIntegral_Ioo_eq_intervalIntegral (EReal.coe_lt_coe_iff.mp hs.2).le]
      exact setIntegral_mono_set (hint.mono_set hsub_ax)
        (ae_restrict_of_ae_restrict_of_subset hsub_ax hnnw) (Filter.Eventually.of_forall hsub_sx)
    obtain ⟨u₀, u₁, hu, huc0, huc1⟩ := exists_realSLHomSol_initial h lam hc
      (α₀ := w₀ c * I) (α₁ := w₁ c * I + (w₀ c)⁻¹)
      (Or.inl (mul_ne_zero hwc_ne (hpos_ax c hc le_rfl).ne'))
    have hW_const : ∀ x ∈ openInterval a b, w₀ x * u₁ x - w₁ x * u₀ x = 1 := fun x hx ↦ by
      rw [real_wronskian_eq_const h hw.1 hu.1 hc hx, huc0, huc1]; field_simp [hwc_ne]; ring
    have hquot_ax : ∀ x ∈ openInterval a b, x ≤ c →
        u₀ x / w₀ x = ∫ t in openInterval a x, (p t)⁻¹ * (w₀ t)⁻¹ ^ 2 := fun x hx hxc ↦ by
      rcases hxc.eq_or_lt with rfl | hlt
      · rw [huc0, mul_div_cancel_left₀ _ hwc_ne]
      · have hq := quotient_sub_eq_wronskian_integral h hw hu hx hc hxc
          fun t ht ↦ hw_ne t (Icc_subset_openInterval hx hc ht) ht.2
        rw [show u₀ c * w₁ c - u₁ c * w₀ c = -1 by linarith [hW_const c hc],
          huc0, mul_div_cancel_left₀ _ hwc_ne] at hq
        rw [show u₀ x / w₀ x = I - ∫ t in x..c, (p t)⁻¹ * (w₀ t)⁻¹ ^ 2 by linarith [hq]]
        exact integral_left_sub_intervalIntegral hint ⟨hx.1, EReal.coe_lt_coe_iff.mpr hlt⟩
    have hu_ne_le : ∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0 := fun x hx hxc h0 ↦ by
      have hpos := hquot_ax x hx hxc ▸ hpos_ax x hx hxc; rw [h0, zero_div] at hpos; linarith
    have ho : u₀ =o[rightFilter a] w₀ := (Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [openInterval_mem_rightFilter hc.1] with x hx h0
      exact absurd h0 (hw_ne x ⟨hx.1, hx.2.trans hc.2⟩ (EReal.coe_lt_coe_iff.mp hx.2).le))).mpr
        ((tendsto_integral_openInterval_left_zero hc.1 hint).congr' (by
          filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
          exact (hquot_ax x ⟨hx.1, hx.2.trans hc.2⟩ (EReal.coe_lt_coe_iff.mp hx.2).le).symm))
    have hnint_u : ¬ IntegrableOn (fun x ↦ (p x)⁻¹ * (u₀ x)⁻¹ ^ 2) (openInterval a c) volume := by
      obtain ⟨hmu, hnnu⟩ := aestronglyMeasurable_inv_p_inv_sq_left h hc hu.continuousOn.1
      rw [not_integrableOn_left_iff_tendsto_atTop hc.1 hmu hnnu fun x hx ↦
        integrableOn_inv_p_inv_sq_Icc h hu.continuousOn.1 ⟨hx.1, hx.2.trans hc.2⟩ hc
          fun t ht ↦ hu_ne_le t (Icc_subset_openInterval ⟨hx.1, hx.2.trans hc.2⟩ hc ht) ht.2,
        Filter.tendsto_atTop]; intro B
      let M : ℝ := max (B + I⁻¹ + 1) 1
      filter_upwards [(tendsto_integral_openInterval_left_zero hc.1 hint).eventually
        (Iio_mem_nhds (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))),
        openInterval_mem_rightFilter hc.1] with x hx_lt hx_ac
      have hx_ab : x ∈ openInterval a b := ⟨hx_ac.1, hx_ac.2.trans hc.2⟩
      have hxc : x ≤ c := (EReal.coe_lt_coe_iff.mp hx_ac.2).le
      have hq := quotient_sub_eq_wronskian_integral h hu hw hx_ab hc hxc
        fun t ht ↦ hu_ne_le t (Icc_subset_openInterval hx_ab hc ht) ht.2
      rw [hW_const c hc, ← inv_div (a := u₀ c), hquot_ax c hc le_rfl,
        ← inv_div (a := u₀ x), hquot_ax x hx_ab hxc] at hq
      have hinv_gt : M < (∫ t in openInterval a x, (p t)⁻¹ * (w₀ t)⁻¹ ^ 2)⁻¹ := by
        simpa only [inv_inv] using inv_strictAnti₀ (hpos_ax x hx_ab hxc) hx_lt
      linarith [hq, hinv_gt, le_max_left (B + I⁻¹ + 1) 1]
    exact ⟨u₀, u₁, w₀, w₁, hu, hw, fun x hx hxc ↦ ⟨hu_ne_le x hx hxc, hw_ne x hx hxc⟩,
      hW_const, ho, hnint_u, hint⟩
  · obtain ⟨uHat₀, uHat₁, hp⟩ := exists_nonprincipal_partner_left h hc hw hw_ne hint
    exact ⟨w₀, w₁, uHat₀, uHat₁, hp⟩

/-- Construction of a normalized right-endpoint principal/nonprincipal pair on `[d, b)` from any
real solution `(w₀, w₁)` of `(τ - lam) w = 0` nonvanishing on `[d, b)`. -/
theorem exists_principalNonprincipalPairRight_of_nonvanishing (h : Hypothesis2_1 a b p q r)
    {d lam : ℝ} (hd : d ∈ openInterval a b) {w₀ w₁ : ℝ → ℝ}
    (hw : IsRealSLHomSol a b p q r lam w₀ w₁)
    (hw_ne : ∀ x ∈ openInterval a b, d ≤ x → w₀ x ≠ 0) :
    ∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁ := by
  obtain ⟨u₀, u₁, uHat₀, uHat₁, hp⟩ := exists_principalNonprincipalPairLeft_of_nonvanishing
    h.reflect (neg_mem_openInterval_symm hd) (hw.reflect h)
    fun x hx hxd ↦ hw_ne (-x) (neg_mem_openInterval hx) (by linarith)
  exact ⟨fun x ↦ u₀ (-x), fun x ↦ -u₁ (-x), fun x ↦ -uHat₀ (-x), fun x ↦ uHat₁ (-x),
    (isPrincipalNonprincipalPairRight_iff_reflect h d lam _ _ _ _).mpr
      (by simpa only [neg_neg] using hp)⟩

/-- **Uniqueness of principal solutions at `a` up to scalar multiple.** -/
theorem IsPrincipalAtLeft.exists_const_mul_eq (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hu : IsPrincipalAtLeft a b p q r lam u₀ u₁)
    (hv : IsPrincipalAtLeft a b p q r lam v₀ v₁) :
    ∃ k : ℝ, k ≠ 0 ∧ (∀ x ∈ openInterval a b, v₀ x = k * u₀ x) ∧
      ∀ x ∈ openInterval a b, v₁ x = k * u₁ x := by
  have hu_keep := hu; rcases hu with ⟨hu_sol, c₁, hc₁, hu_ne, _⟩
  by_cases hW : v₀ c₁ * u₁ c₁ - v₁ c₁ * u₀ c₁ = 0
  · exact real_eq_const_mul_of_wronskian_eq_zero h hc₁ hu_sol hv.1 (hu_ne c₁ hc₁ le_rfl) hW
  · obtain ⟨_, c', hc', _, hv_int⟩ := wronskian_ne_zero_asymptotics_left h hu_keep hv.1 hc₁ hW
    rcases hv with ⟨hv_sol, c₂, hc₂, hv_ne, hv_nint⟩
    let m : ℝ := min c' c₂
    have hm : m ∈ openInterval a b := by
      rcases min_cases c' c₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp [m] <;> rw [h1] <;> assumption
    have hsub : openInterval a (m : EReal) ⊆ openInterval a c' :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_left _ _))⟩
    exact absurd (hv_int.mono_set hsub)
      (not_integrableOn_inv_p_inv_sq_mono_left h hv_sol.continuousOn.1 hm hc₂ (min_le_right _ _)
        hv_ne hv_nint)

/-- **Uniqueness of principal solutions at `b` up to scalar multiple.** -/
theorem IsPrincipalAtRight.exists_const_mul_eq (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hu : IsPrincipalAtRight a b p q r lam u₀ u₁)
    (hv : IsPrincipalAtRight a b p q r lam v₀ v₁) :
    ∃ k : ℝ, k ≠ 0 ∧ (∀ x ∈ openInterval a b, v₀ x = k * u₀ x) ∧
      ∀ x ∈ openInterval a b, v₁ x = k * u₁ x := by
  obtain ⟨k, hk, h0, h1⟩ := ((isPrincipalAtRight_iff_reflect h lam u₀ u₁).mp hu).exists_const_mul_eq
    h.reflect ((isPrincipalAtRight_iff_reflect h lam v₀ v₁).mp hv)
  exact ⟨k, hk, fun x hx ↦ by simpa only [neg_neg] using h0 (-x) (neg_mem_openInterval_symm hx),
    fun x hx ↦ by have hx' := h1 (-x) (neg_mem_openInterval_symm hx); simp at hx'; linarith⟩

/-- Every principal solution at `a` is `o(v₀)` as `x ↓ a` relative to every nonprincipal solution
`(v₀, v₁)` at `a`. -/
theorem IsNonprincipalAtLeft.isLittleO_of_isPrincipalAtLeft (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hv : IsNonprincipalAtLeft a b p q r lam v₀ v₁)
    (hu : IsPrincipalAtLeft a b p q r lam u₀ u₁) :
    u₀ =o[rightFilter a] v₀ := by
  rcases hv with ⟨hv_sol, w₀, w₁, hw, x₀, hx₀, hW_vw⟩
  obtain ⟨k, _, hk0, hk1⟩ := hu.exists_const_mul_eq h hw
  refine (wronskian_ne_zero_asymptotics_left h hu hv_sol hx₀ fun h0 ↦ hW_vw ?_).1
  rw [hk0 x₀ hx₀, hk1 x₀ hx₀]; linear_combination k * h0

/-- Every nonprincipal solution `(v₀, v₁)` at `a` is nonvanishing on `(a, c']` with
`p⁻¹ v₀⁻²` integrable on `(a, c')` for small `c'`. -/
theorem IsNonprincipalAtLeft.exists_nonvanishing_and_integrableOn (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {v₀ v₁ : ℝ → ℝ} (hv : IsNonprincipalAtLeft a b p q r lam v₀ v₁) :
    ∃ c' ∈ openInterval a b, (∀ x ∈ openInterval a b, x ≤ c' → v₀ x ≠ 0) ∧
      IntegrableOn (fun x ↦ (p x)⁻¹ * (v₀ x)⁻¹ ^ 2) (openInterval a c') volume := by
  rcases hv with ⟨hv_sol, u₀, u₁, hu, x₀, hx₀, hW⟩
  exact (wronskian_ne_zero_asymptotics_left h hu hv_sol hx₀ hW).2

/-- Every principal solution at `b` is `o(v₀)` as `x ↑ b` relative to every nonprincipal solution
`(v₀, v₁)` at `b`. -/
theorem IsNonprincipalAtRight.isLittleO_of_isPrincipalAtRight (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hv : IsNonprincipalAtRight a b p q r lam v₀ v₁)
    (hu : IsPrincipalAtRight a b p q r lam u₀ u₁) :
    u₀ =o[leftFilter b] v₀ :=
  isLittleO_leftFilter_iff_reflect.mpr
    (((isNonprincipalAtRight_iff_reflect h lam v₀ v₁).mp hv).isLittleO_of_isPrincipalAtLeft
      h.reflect ((isPrincipalAtRight_iff_reflect h lam u₀ u₁).mp hu)).neg_right

/-- Every nonprincipal solution `(v₀, v₁)` at `b` is nonvanishing on `[d', b)` with
`p⁻¹ v₀⁻²` integrable on `(d', b)` for large `d'`. -/
theorem IsNonprincipalAtRight.exists_nonvanishing_and_integrableOn (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {v₀ v₁ : ℝ → ℝ} (hv : IsNonprincipalAtRight a b p q r lam v₀ v₁) :
    ∃ d' ∈ openInterval a b, (∀ x ∈ openInterval a b, d' ≤ x → v₀ x ≠ 0) ∧
      IntegrableOn (fun x ↦ (p x)⁻¹ * (v₀ x)⁻¹ ^ 2) (openInterval d' b) volume := by
  obtain ⟨c', hc', hne, hint⟩ :=
    ((isNonprincipalAtRight_iff_reflect h lam v₀ v₁).mp hv).exists_nonvanishing_and_integrableOn
      h.reflect
  exact ⟨-c', neg_mem_openInterval hc', fun x hx hdx ↦ by
      simpa only [neg_neg] using hne (-x) (neg_mem_openInterval_symm hx) (by linarith),
    integrableOn_right_iff_reflect.mpr (by simpa only [neg_neg] using hint)⟩

/-- Asymptotic characterization of principal solutions at `a`. -/
theorem isPrincipalAtLeft_iff_forall_isLittleO (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    IsPrincipalAtLeft a b p q r lam u₀ u₁ ↔
      (∃ v₀ v₁ : ℝ → ℝ, IsNonprincipalAtLeft a b p q r lam v₀ v₁) ∧
        ∀ v₀ v₁ : ℝ → ℝ, IsNonprincipalAtLeft a b p q r lam v₀ v₁ →
          u₀ =o[rightFilter a] v₀ := by
  constructor
  · intro hup; have hup_keep := hup; rcases hup with ⟨_, c, hc, hu_ne, hu_nint⟩
    obtain ⟨v₀, v₁, hp⟩ := exists_nonprincipal_partner_left h hc hu hu_ne hu_nint
    exact ⟨⟨v₀, v₁, hp.isNonprincipalAtLeft hc⟩,
      fun y₀ y₁ hy ↦ hy.isLittleO_of_isPrincipalAtLeft h hup_keep⟩
  · rintro ⟨⟨_, _, _, w₀, w₁, hw_p, x₀, hx₀, _⟩, hall⟩
    by_cases hW0 : u₀ x₀ * w₁ x₀ - u₁ x₀ * w₀ x₀ = 0
    · rcases hw_p with ⟨hw_sol, c, hc, hw_ne, hw_nint⟩
      obtain ⟨k, hk_ne, hk0, _⟩ := real_eq_const_mul_of_wronskian_eq_zero h hc hw_sol hu
        (hw_ne c hc le_rfl) ((real_wronskian_eq_const h hu.1 hw_sol.1 hx₀ hc).trans hW0)
      refine ⟨hu, c, hc, fun x hx hxc ↦ hk0 x hx ▸ mul_ne_zero hk_ne (hw_ne x hx hxc), fun hi ↦
        hw_nint ((hi.const_mul (k ^ 2)).congr ?_)⟩
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a c)] with x hx
      rw [hk0 x ⟨hx.1, hx.2.trans hc.2⟩, mul_inv, mul_pow]; field_simp [hk_ne]
    · have hu_np : IsNonprincipalAtLeft a b p q r lam u₀ u₁ := ⟨hu, w₀, w₁, hw_p, x₀, hx₀, hW0⟩
      obtain ⟨c', hc', hu_ne', _⟩ := hu_np.exists_nonvanishing_and_integrableOn h
      have := rightFilter_neBot hc'.1
      obtain ⟨x, hbx, hx_ac'⟩ := ((Asymptotics.isLittleO_iff.mp (hall u₀ u₁ hu_np)
        (half_pos zero_lt_one)).and (openInterval_mem_rightFilter hc'.1)).exists
      linarith [norm_pos_iff.mpr
        (hu_ne' x ⟨hx_ac'.1, hx_ac'.2.trans hc'.2⟩ (EReal.coe_lt_coe_iff.mp hx_ac'.2).le)]

/-- Asymptotic characterization of principal solutions at `b`. -/
theorem isPrincipalAtRight_iff_forall_isLittleO (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    IsPrincipalAtRight a b p q r lam u₀ u₁ ↔
      (∃ v₀ v₁ : ℝ → ℝ, IsNonprincipalAtRight a b p q r lam v₀ v₁) ∧
        ∀ v₀ v₁ : ℝ → ℝ, IsNonprincipalAtRight a b p q r lam v₀ v₁ →
          u₀ =o[leftFilter b] v₀ := by
  rw [isPrincipalAtRight_iff_reflect h lam u₀ u₁,
    isPrincipalAtLeft_iff_forall_isLittleO h.reflect (hu.reflect h)]
  refine ⟨fun ⟨⟨v₀, v₁, hv⟩, hall⟩ ↦ ⟨⟨fun x ↦ v₀ (-x), fun x ↦ -v₁ (-x),
      (isNonprincipalAtRight_iff_reflect h lam _ _).mpr (by simpa only [neg_neg] using hv)⟩,
      fun y₀ y₁ hy ↦ isLittleO_leftFilter_iff_reflect.mpr
        (hall _ _ ((isNonprincipalAtRight_iff_reflect h lam y₀ y₁).mp hy)).neg_right⟩,
    fun ⟨⟨v₀, v₁, hv⟩, hall⟩ ↦ ⟨⟨fun x ↦ v₀ (-x), fun x ↦ -v₁ (-x),
      (isNonprincipalAtRight_iff_reflect h lam v₀ v₁).mp hv⟩, fun y₀ y₁ hy ↦ ?_⟩⟩
  have h1 := hall (fun x ↦ y₀ (-x)) (fun x ↦ -y₁ (-x))
    ((isNonprincipalAtRight_iff_reflect h lam _ _).mpr (by simpa only [neg_neg] using hy))
  simpa only [neg_neg] using (isLittleO_leftFilter_iff_reflect.mp h1).neg_right

/-- Sturm separation at `a`: a real solution nonvanishing on `(a, c]` implies nonoscillation. -/
theorem isNonoscillatoryAtLeft_of_exists_nonvanishing (h : Hypothesis2_1 a b p q r) {c lam : ℝ}
    (hc : c ∈ openInterval a b) {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁)
    (hu_ne : ∀ x ∈ openInterval a b, x ≤ c → u₀ x ≠ 0) :
    IsNonoscillatoryAtLeft a b p q r c lam := by
  intro v₀ v₁ hv
  refine Set.Subsingleton.finite fun x₁ ⟨hx₁, hvx₁⟩ x₂ ⟨hx₂, hvx₂⟩ ↦ ?_
  by_contra hne
  suffices ∀ {s₁ s₂ : ℝ}, s₁ ∈ openInterval a c → s₂ ∈ openInterval a c →
      v₀ s₁ = 0 → v₀ s₂ = 0 → s₁ < s₂ → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [this hx₁ hx₂ hvx₁ hvx₂ hlt, this hx₂ hx₁ hvx₂ hvx₁ hgt]
  intro s₁ s₂ hs₁ hs₂ hvs₁ hvs₂ hlt
  have hs₁_ab : s₁ ∈ openInterval a b := ⟨hs₁.1, hs₁.2.trans hc.2⟩
  have hs₂_ab : s₂ ∈ openInterval a b := ⟨hs₂.1, hs₂.2.trans hc.2⟩
  have hs₂c : s₂ ≤ c := (EReal.coe_lt_coe_iff.mp hs₂.2).le
  have hne_cc : ∀ t ∈ Set.Icc s₁ s₂, u₀ t ≠ 0 :=
    fun t ht ↦ hu_ne t (Icc_subset_openInterval hs₁_ab hs₂_ab ht) (ht.2.trans hs₂c)
  have hq := quotient_sub_eq_wronskian_integral h hu hv hs₁_ab hs₂_ab hlt.le hne_cc
  have h0 : -(v₀ s₂ * u₁ s₂ - v₁ s₂ * u₀ s₂) * ∫ t in s₁..s₂, (p t)⁻¹ * (u₀ t)⁻¹ ^ 2 = 0 := by
    rw [← hq, hvs₁, hvs₂, zero_div, zero_div, sub_self]
  have hW0 := neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
    (integral_inv_p_inv_sq_pos h hu.continuousOn.1 hs₁_ab hs₂_ab hlt hne_cc).ne')
  rw [hvs₂, zero_mul, zero_sub, neg_eq_zero] at hW0
  exact quasiDeriv_ne_zero_of_eq_zero h hv hs₂_ab hvs₂
    ((mul_eq_zero.mp hW0).resolve_right (hu_ne s₂ hs₂_ab hs₂c))

/-- Sturm separation at `b`: a real solution nonvanishing on `[d, b)` implies nonoscillation. -/
theorem isNonoscillatoryAtRight_of_exists_nonvanishing (h : Hypothesis2_1 a b p q r) {d lam : ℝ}
    (hd : d ∈ openInterval a b) {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁)
    (hu_ne : ∀ x ∈ openInterval a b, d ≤ x → u₀ x ≠ 0) :
    IsNonoscillatoryAtRight a b p q r d lam :=
  (isNonoscillatoryAtRight_iff_reflect h d lam).mpr
    (isNonoscillatoryAtLeft_of_exists_nonvanishing h.reflect (neg_mem_openInterval_symm hd)
      (hu.reflect h) fun x hx hxd ↦ hu_ne (-x) (neg_mem_openInterval hx) (by linarith))

/-! ### 2. Disconjugacy and Existence of Principal/Nonprincipal Pairs Below `λ₀` -/

/-- Restriction of `slMeasure a b r` to `openInterval a' b'` equals `slMeasure a' b' r`. -/
lemma slMeasure_restrict_subinterval {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b) :
    (slMeasure a b r).restrict (openInterval a' b') = slMeasure a' b' r := by
  have hsub : openInterval a' b' ⊆ openInterval a b :=
    fun _ ⟨h1, h2⟩ ↦ ⟨ha.trans_lt h1, h2.trans_le hb⟩
  rw [slMeasure_def, slMeasure_def, restrict_withDensity (MeasurableSet.openInterval a' b'),
    Measure.restrict_restrict (MeasurableSet.openInterval a' b'),
    Set.inter_eq_self_of_subset_left hsub]
/-- Subinterval transfer of `slMeasure`-almost-everywhere properties. -/
lemma ae_slMeasure_subinterval {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    {P : ℝ → Prop} (hP : ∀ᵐ x ∂slMeasure a' b' r, P x) :
    ∀ᵐ x ∂slMeasure a b r, x ∈ openInterval a' b' → P x := by
  rwa [← slMeasure_restrict_subinterval ha hb,
    ae_restrict_iff' (MeasurableSet.openInterval a' b')] at hP
/-- Indicator zero-extension of `L²((a', b'); r dx)` lies in `L²((a, b); r dx)`. -/
lemma memLp_extHilbert {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (f : SLHilbert a' b' r) :
    MemLp ((openInterval a' b').indicator (f : ℝ → ℂ)) 2 (slMeasure a b r) := by
  rw [memLp_indicator_iff_restrict (MeasurableSet.openInterval a' b').nullMeasurableSet,
    slMeasure_restrict_subinterval ha hb]; exact Lp.memLp f
private noncomputable def extHilbertFun {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (f : SLHilbert a' b' r) : SLHilbert a b r :=
  (memLp_extHilbert ha hb f).toLp ((openInterval a' b').indicator (f : ℝ → ℂ))
private lemma coeFn_extHilbertFun {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (f : SLHilbert a' b' r) :
    (extHilbertFun ha hb f : ℝ → ℂ) =ᵐ[slMeasure a b r]
      (openInterval a' b').indicator (f : ℝ → ℂ) :=
  (memLp_extHilbert ha hb f).coeFn_toLp
private lemma extHilbertFun_add {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (f g : SLHilbert a' b' r) :
    extHilbertFun ha hb (f + g) = extHilbertFun ha hb f + extHilbertFun ha hb g := Lp.ext <| by
  filter_upwards [coeFn_extHilbertFun ha hb (f + g), coeFn_extHilbertFun ha hb f,
    coeFn_extHilbertFun ha hb g, Lp.coeFn_add (extHilbertFun ha hb f) (extHilbertFun ha hb g),
    ae_slMeasure_subinterval ha hb (Lp.coeFn_add f g)] with x hfg hf hg hadd hfg_sub
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  by_cases hx : x ∈ openInterval a' b'
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      hfg_sub hx, Pi.add_apply]
  · simp [hx]
private lemma extHilbertFun_smul {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (c₀ : ℂ) (f : SLHilbert a' b' r) :
    extHilbertFun ha hb (c₀ • f) = c₀ • extHilbertFun ha hb f := Lp.ext <| by
  filter_upwards [coeFn_extHilbertFun ha hb (c₀ • f), coeFn_extHilbertFun ha hb f,
    Lp.coeFn_smul c₀ (extHilbertFun ha hb f),
    ae_slMeasure_subinterval ha hb (Lp.coeFn_smul c₀ f)] with x hcf hf hsm hcf_sub
  rw [hcf, hsm, Pi.smul_apply, hf]
  by_cases hx : x ∈ openInterval a' b'
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hcf_sub hx, Pi.smul_apply]
  · simp [hx]
private lemma norm_extHilbertFun {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (f : SLHilbert a' b' r) : ‖extHilbertFun ha hb f‖ = ‖f‖ := by
  rw [extHilbertFun, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
    (MeasurableSet.openInterval a' b').nullMeasurableSet,
    slMeasure_restrict_subinterval ha hb, ← Lp.norm_def]
/-- Isometric linear zero-extension embedding from `SLHilbert a' b' r` into `SLHilbert a b r`. -/
def extHilbert {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b) :
    SLHilbert a' b' r →ₗᵢ[ℂ] SLHilbert a b r where
  toFun := extHilbertFun ha hb
  map_add' := extHilbertFun_add ha hb
  map_smul' c₀ f := by rw [RingHom.id_apply]; exact extHilbertFun_smul ha hb c₀ f
  norm_map' := norm_extHilbertFun ha hb
/-- Almost-everywhere representative of `extHilbert`. -/
lemma coeFn_extHilbert {a' b' : EReal} (ha : a ≤ a') (hb : b' ≤ b)
    (f : SLHilbert a' b' r) :
    (extHilbert ha hb f : ℝ → ℂ) =ᵐ[slMeasure a b r]
      (openInterval a' b').indicator (f : ℝ → ℂ) :=
  coeFn_extHilbertFun ha hb f
/-- Isometric zero-extension maps `dom(dotT_min(a', b'))` into `dom(dotT_min(a, b))`. -/
lemma extHilbert_mem_slPreminOp {a' b' : EReal} (h : Hypothesis2_1 a b p q r)
    (h' : Hypothesis2_1 a' b' p q r) (ha : a ≤ a') (hb : b' ≤ b)
    (g : (slPreminOp h').domain) :
    ∃ G : (slPreminOp h).domain,
      (G : SLHilbert a b r) = extHilbert ha hb (g : SLHilbert a' b' r) ∧
      slPreminOp h G = extHilbert ha hb (slPreminOp h' g) ∧
      (∀ t ∈ openInterval a' b', slMaxRep0 h ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩ t =
        slMaxRep0 h' ⟨g, slPreminDomain_le_slMaxDomain h' g.2⟩ t) ∧
      ∀ t ∈ openInterval a b, t ∉ openInterval a' b' →
        slMaxRep0 h ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩ t = 0 := by
  let ⟨hg_max', c₀, d₀, hc₀, hd₀, hc₀d₀, hsupp⟩ := g.2
  let g_max' : (slMaxOp h').domain := ⟨(g : SLHilbert a' b' r), hg_max'⟩
  obtain ⟨c₁, hc₁⟩ := nonempty_openInterval hc₀.1
  obtain ⟨d₁, hd₁⟩ := nonempty_openInterval hd₀.2
  have hc₁_a' : c₁ ∈ openInterval a' b' := ⟨hc₁.1, hc₁.2.trans hc₀.2⟩
  have hd₁_a' : d₁ ∈ openInterval a' b' := ⟨hd₀.1.trans hd₁.1, hd₁.2⟩
  have hc₁_ab : c₁ ∈ openInterval a b := ⟨ha.trans_lt hc₁_a'.1, hc₁_a'.2.trans_le hb⟩
  have hd₁_ab : d₁ ∈ openInterval a b := ⟨ha.trans_lt hd₁_a'.1, hd₁_a'.2.trans_le hb⟩
  have hc₁d₁ : c₁ < d₁ :=
    (EReal.coe_lt_coe_iff.mp hc₁.2).trans_le (hc₀d₀.trans (EReal.coe_lt_coe_iff.mp hd₁.1).le)
  have hsol' := isSLQuasiSol_slMaxRep h' g_max'
  have hL := (hsol'.mono le_rfl hc₀.2.le).eqOn_and_ae_eq_of_ae_eq (h'.mono hc₀.1 le_rfl hc₀.2.le)
    (IsSLQuasiSol.zero a' c₀ p q r) (by
      rw [ae_slMeasure_eq (h'.mono hc₀.1 le_rfl hc₀.2.le)]
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a' c₀)] with t ht
      exact hsupp t ⟨ht.1, ht.2.trans hc₀.2⟩ fun hm ↦ (EReal.coe_lt_coe_iff.mp ht.2).not_ge hm.1)
  have hR := (hsol'.mono hd₀.1.le le_rfl).eqOn_and_ae_eq_of_ae_eq (h'.mono hd₀.2 hd₀.1.le le_rfl)
    (IsSLQuasiSol.zero d₀ b' p q r) (by
      rw [ae_slMeasure_eq (h'.mono hd₀.2 hd₀.1.le le_rfl)]
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval d₀ b')] with t ht
      exact hsupp t ⟨hd₀.1.trans ht.1, ht.2⟩ fun hm ↦ (EReal.coe_lt_coe_iff.mp ht.1).not_ge hm.2)
  let F_lp := extHilbert ha hb (slPreminOp h' g)
  let Tg'_fn : ℝ → ℂ := (slPreminOp h' g : ℝ → ℂ)
  have hae_F_sub : (fun t ↦ if t ∈ Set.Icc c₁ d₁ then (F_lp : ℝ → ℂ) t else 0) =ᵐ[
      slMeasure a' b' r] (slMaxOp h' g_max' : ℝ → ℂ) := by
    have hae_ext : ∀ᵐ t ∂(slMeasure a b r).restrict (openInterval a' b'),
        (F_lp : ℝ → ℂ) t = (openInterval a' b').indicator Tg'_fn t :=
      ae_restrict_of_ae (coeFn_extHilbert ha hb (slPreminOp h' g))
    rw [slMeasure_restrict_subinterval ha hb] at hae_ext
    have hae_mem : ∀ᵐ t ∂slMeasure a' b' r, t ∈ openInterval a' b' := by
      rw [ae_slMeasure_eq h']; exact ae_restrict_mem (MeasurableSet.openInterval a' b')
    filter_upwards [hae_mem, hae_ext, ae_slMeasure_subinterval (r := r) le_rfl hc₀.2.le hL.2.2,
      ae_slMeasure_subinterval (r := r) hd₀.1.le le_rfl hR.2.2] with t ht hFt hLt hRt
    by_cases htm : t ∈ Set.Icc c₁ d₁
    · simp only [htm, ↓reduceIte]; rw [hFt, Set.indicator_of_mem ht]; rfl
    · simp only [htm, ↓reduceIte]
      rcases lt_or_ge t c₁ with hlt1 | hge1
      · exact (hLt ⟨ht.1, (EReal.coe_lt_coe_iff.mpr hlt1).trans hc₁.2⟩).symm
      · exact (hRt ⟨hd₁.1.trans (EReal.coe_lt_coe_iff.mpr
          (lt_of_not_ge fun hle ↦ htm ⟨hge1, hle⟩)), ht.2⟩).symm
  obtain ⟨G, hrep_out, _, _, _, _, hrep_eq, hTf_ae⟩ :=
    local_slInhomSol_compact_support h hc₁_ab hd₁_ab hc₁d₁.le
      (integrableOn_r_mul_of_memLp_Icc h hc₁_ab hd₁_ab (Lp.memLp F_lp))
      (memLp_indicator_Icc_of_memLp (Lp.memLp F_lp)) fun v₀ v₁ hv ↦ by
        have hW := slWronskian_sub_eq_integral h' (hv.mono ha hb) hsol' hc₁_a' hd₁_a'
        rw [slWronskian_apply, slWronskian_apply, hL.1 hc₁, hL.2.1 hc₁, hR.1 hd₁, hR.2.1 hd₁] at hW
        simp only [mul_zero, sub_self] at hW
        have hae_v := hae_F_sub; rw [ae_slMeasure_eq h'] at hae_v
        have hcongr : ∫ t in c₁..d₁, (r t : ℂ) * v₀ t * (F_lp : ℝ → ℂ) t =
            ∫ t in c₁..d₁, (r t : ℂ) * v₀ t * (slMaxOp h' g_max' : ℝ → ℂ) t := by
          refine intervalIntegral.integral_congr_ae_restrict ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (uIoc_of_le hc₁d₁.le ▸
              Ioc_subset_Icc_self.trans (Icc_subset_openInterval hc₁_a' hd₁_a'))
            hae_v, ae_restrict_mem measurableSet_uIoc] with t ht htoc
          have htm : t ∈ Set.Icc c₁ d₁ := Ioc_subset_Icc_self (uIoc_of_le hc₁d₁.le ▸ htoc)
          simp only [htm, ↓reduceIte] at ht; rw [ht]
        rw [hcongr]
        have hW' : ∫ t in c₁..d₁, (-(r t : ℂ) * v₀ t * (slMaxOp h' g_max' : ℝ → ℂ) t) = 0 :=
          (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans hW.symm
        simpa only [neg_mul, intervalIntegral.integral_neg, neg_eq_zero] using hW'
  let fext : ℝ → ℂ := fun s ↦ if s ∈ Set.Icc c₁ d₁ then (F_lp : ℝ → ℂ) s else 0
  have hfext_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * fext t) (openInterval a b) volume := by
    intro _ _; refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [IntegrableOn, Measure.restrict_univ, show (fun t ↦ (r t : ℂ) * fext t) =
      (Set.Icc c₁ d₁).indicator (fun t ↦ (r t : ℂ) * (F_lp : ℝ → ℂ) t) by
        ext t; by_cases ht : t ∈ Set.Icc c₁ d₁
        · rw [Set.indicator_of_mem ht]; simp only [fext, ht, ↓reduceIte]
        · rw [Set.indicator_of_notMem ht]; simp only [fext, ht, ↓reduceIte, mul_zero]]
    exact (integrableOn_r_mul_of_memLp_Icc h hc₁_ab hd₁_ab (Lp.memLp F_lp)).integrable_indicator
      measurableSet_Icc
  have heq_sub := (eqOn_slInhomSol_of_isSLQuasiSol_subinterval h ha hb hfext_loc hc₁_a'
    (hsol'.congr_rhs h' hae_F_sub.symm) (hL.1 hc₁) (hL.2.1 hc₁)).1
  have hrep_on : ∀ t ∈ openInterval a' b', slMaxRep0 h ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩ t =
      slMaxRep0 h' g_max' t := fun t ht ↦
    (hrep_eq t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).trans (heq_sub ht).symm
  have hrep_off : ∀ t ∈ openInterval a b, t ∉ openInterval a' b' →
      slMaxRep0 h ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩ t = 0 := fun t ht hnot ↦
    hrep_out t ht fun hm ↦ hnot (Icc_subset_openInterval hc₁_a' hd₁_a' hm)
  have hae_ab : ∀ᵐ t ∂slMeasure a b r, t ∈ openInterval a b := by
    rw [ae_slMeasure_eq h]; exact ae_restrict_mem (MeasurableSet.openInterval a b)
  refine ⟨G, Lp.ext ?_, Lp.ext ?_, hrep_on, hrep_off⟩
  · filter_upwards [hae_ab, (slMaxRep0_ae_eq h ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩).symm,
      coeFn_extHilbert ha hb (g : SLHilbert a' b' r),
      ae_slMeasure_subinterval ha hb (slMaxRep0_ae_eq h' g_max')] with t ht hGt hext hg'
    rw [hGt, hext]
    by_cases ht' : t ∈ openInterval a' b'
    · rw [Set.indicator_of_mem ht', hrep_on t ht', hg' ht']
    · rw [Set.indicator_of_notMem ht', hrep_off t ht ht']
  · filter_upwards [hTf_ae, coeFn_extHilbert ha hb (slPreminOp h' g),
      ae_slMeasure_subinterval ha hb hae_F_sub] with t hTft hFt hsub
    by_cases ht' : t ∈ openInterval a' b'
    · rw [hTft]
      by_cases htm : t ∈ Set.Icc c₁ d₁
      · simp [F_lp, htm]
      · have h0 := hsub ht'; simp only [htm, ↓reduceIte] at h0 ⊢
        rw [hFt, Set.indicator_of_mem ht']; exact h0
    · have hnot : t ∉ Set.Icc c₁ d₁ := fun hm ↦ ht' (Icc_subset_openInterval hc₁_a' hd₁_a' hm)
      rw [hTft]; simp only [hnot, ↓reduceIte]; rw [hFt, Set.indicator_of_notMem ht']

/-- Subinterval monotonicity of lower bounds for the minimal Sturm–Liouville operator. -/
theorem hasLowerBound_slMinOp_mono {a' b' : EReal} (h : Hypothesis2_1 a b p q r)
    (h' : Hypothesis2_1 a' b' p q r) (ha : a ≤ a') (hb : b' ≤ b) {lam₀ : ℝ}
    (hmin : (slMinOp h).HasLowerBound lam₀) : (slMinOp h').HasLowerBound lam₀ := by
  rw [hasLowerBound_slMinOp_iff_slPreminOp] at hmin ⊢; intro g
  obtain ⟨G, hG_val, hG_op, _, _⟩ := extHilbert_mem_slPreminOp h h' ha hb g
  have hle := hmin G
  rwa [hG_val, hG_op, (extHilbert ha hb).inner_map_map, (extHilbert ha hb).norm_map] at hle

/-- Explicit quadratic-form and `L²`-norm integrals for `g ∈ dom(dotT_min)` supported in
`(s₁, s₂)`. -/
lemma premin_re_inner_and_norm_sq (h : Hypothesis2_1 a b p q r) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ openInterval a b) (hs₂ : s₂ ∈ openInterval a b) (hle : s₁ ≤ s₂)
    (G : (slPreminOp h).domain)
    (hout : ∀ t ∈ openInterval a b, t ∉ openInterval s₁ s₂ →
      slMaxRep0 h ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩ t = 0) :
    let G_max : (slMaxOp h).domain := ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩
    (⟪(G : SLHilbert a b r), slPreminOp h G⟫_ℂ).re =
      (∫ t in s₁..s₂, ((p t)⁻¹ * ‖slMaxRep1 h G_max t‖ ^ 2 + q t * ‖slMaxRep0 h G_max t‖ ^ 2)) ∧
      ‖(G : SLHilbert a b r)‖ ^ 2 = ∫ t in s₁..s₂, r t * ‖slMaxRep0 h G_max t‖ ^ 2 := by
  intro G_max
  let g₀ := slMaxRep0 h G_max; let g₁ := slMaxRep1 h G_max
  let Tg : ℝ → ℂ := (slMaxOp h G_max : ℝ → ℂ)
  have hsol := isSLQuasiSol_slMaxRep h G_max
  have hsub := Icc_subset_openInterval hs₁ hs₂
  have hg₀_s₁ : g₀ s₁ = 0 := hout s₁ hs₁ fun hm ↦ lt_irrefl s₁ (EReal.coe_lt_coe_iff.mp hm.1)
  have hg₀_s₂ : g₀ s₂ = 0 := hout s₂ hs₂ fun hm ↦ lt_irrefl s₂ (EReal.coe_lt_coe_iff.mp hm.2)
  have hw_mem : MemLp ((Set.Icc s₁ s₂).indicator g₀) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hs₁ hs₂ (hsol.1.1.mono hsub)
  have hae_ab : ∀ᵐ t ∂slMeasure a b r, t ∈ openInterval a b := by
    rw [ae_slMeasure_eq h]; exact ae_restrict_mem (MeasurableSet.openInterval a b)
  have hG_toLp : hw_mem.toLp ((Set.Icc s₁ s₂).indicator g₀) = (G : SLHilbert a b r) := Lp.ext <| by
    filter_upwards [hw_mem.coeFn_toLp, hae_ab, slMaxRep0_ae_eq h G_max] with t hwt ht hrep
    rw [hwt, ← hrep]
    by_cases hm : t ∈ Set.Icc s₁ s₂
    · simp [g₀, hm]
    · rw [Set.indicator_of_notMem hm, hout t ht fun ho ↦ hm ⟨(EReal.coe_lt_coe_iff.mp ho.1).le,
        (EReal.coe_lt_coe_iff.mp ho.2).le⟩]
  have hae_vol := (ae_slMeasure_eq h) ▸ slMaxRep0_ae_eq h G_max
  have hnorm : ‖(G : SLHilbert a b r)‖ ^ 2 = ∫ t in s₁..s₂, r t * ‖g₀ t‖ ^ 2 := by
    have hin := inner_slHilbert_eq_integral_Icc h hs₁ hs₂ hle (G : SLHilbert a b r) hw_mem
    rw [hG_toLp] at hin
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, hin]
    have hcongr : (∫ t in s₁..s₂, (r t : ℂ) * conj ((G : ℝ → ℂ) t) * g₀ t) =
        ∫ t in s₁..s₂, ((r t * ‖g₀ t‖ ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (uIoc_of_le hle ▸ Ioc_subset_Icc_self.trans hsub) hae_vol] with t ht
      change (r t : ℂ) * conj ((G_max : ℝ → ℂ) t) * g₀ t = ((r t * ‖g₀ t‖ ^ 2 : ℝ) : ℂ)
      rw [← ht, mul_assoc, Complex.conj_mul']; push_cast; rfl
    rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  refine ⟨?_, hnorm⟩
  have hinT := inner_slHilbert_eq_integral_Icc h hs₁ hs₂ hle (slPreminOp h G) hw_mem
  rw [hG_toLp] at hinT
  have hinT' : ⟪(G : SLHilbert a b r), slPreminOp h G⟫_ℂ =
      ∫ t in s₁..s₂, (r t : ℂ) * conj (g₀ t) * Tg t := by
    rw [← inner_conj_symm, hinT, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change conj ((r t : ℂ) * conj (Tg t) * g₀ t) = (r t : ℂ) * conj (g₀ t) * Tg t
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  have hdg₀c := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ conj (g₀ t)) hle (integrableOn_inv_p_mul_cont h hsol.conj.1.2.1 hs₁ hs₂)).mpr
      fun t ht ↦ by rw [← (hsol.conj.1.2.2 s₁ t hs₁ (hsub ht) ht.1).2]; abel
  have hdg₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g₁) hle (g := fun t ↦ (q t : ℂ) * g₀ t - (r t : ℂ) * Tg t)
    ((integrableOn_q_mul_cont h hsol.1.1 hs₁ hs₂).sub
      (hsol.2.1.integrableOn_compact_subset hsub isCompact_Icc))).mpr fun t ht ↦ by
        rw [← (hsol.2.2 s₁ t hs₁ (hsub ht) ht.1).2]; abel
  let pfn : ℝ → ℂ := fun t ↦ conj (g₀ t) * g₁ t
  have hp_ac : AbsolutelyContinuousOnInterval pfn s₁ s₂ := (hdg₀c.1.smul hdg₁.1).congr fun _ _ ↦ rfl
  have hder : ∀ᵐ t, t ∈ Set.uIoc s₁ s₂ → HasDerivAt pfn
      ((((p t)⁻¹ * ‖g₁ t‖ ^ 2 + q t * ‖g₀ t‖ ^ 2 : ℝ) : ℂ) - (r t : ℂ) * conj (g₀ t) * Tg t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdg₀c.2,
      (ae_restrict_iff' measurableSet_Icc).mp hdg₁.2] with t ht0 ht1 hmem
    have ht_cc := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem)
    refine ((ht0 ht_cc).mul (ht1 ht_cc)).congr_deriv ?_
    have h1 : conj (g₁ t) * g₁ t = (‖g₁ t‖ ^ 2 : ℂ) := Complex.conj_mul' (g₁ t)
    have h2 : conj (g₀ t) * g₀ t = (‖g₀ t‖ ^ 2 : ℂ) := Complex.conj_mul' (g₀ t)
    change ((p t)⁻¹ : ℂ) * conj (g₁ t) * g₁ t +
        conj (g₀ t) * ((q t : ℂ) * g₀ t - (r t : ℂ) * Tg t) =
      (((p t)⁻¹ * ‖g₁ t‖ ^ 2 + q t * ‖g₀ t‖ ^ 2 : ℝ) : ℂ) - (r t : ℂ) * conj (g₀ t) * Tg t
    push_cast; linear_combination ((p t)⁻¹ : ℂ) * h1 + (q t : ℂ) * h2
  have hibp := hp_ac.integral_eq_sub_of_ae_hasDerivAt hder
  dsimp only [pfn] at hibp; simp only [hg₀_s₁, hg₀_s₂, map_zero, zero_mul, sub_self] at hibp
  have hi_form : IntervalIntegrable
      (fun t ↦ (((p t)⁻¹ * ‖g₁ t‖ ^ 2 + q t * ‖g₀ t‖ ^ 2 : ℝ) : ℂ)) volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr <|
      ((integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂)
        (f := fun t ↦ ‖g₁ t‖ ^ 2) ((continuous_norm.comp_continuousOn (hsol.1.2.1.mono hsub)).pow 2)
        ).add (integrableOn_mul_cont_Icc (h.integrableOn_q_Icc hs₁ hs₂) (f := fun t ↦ ‖g₀ t‖ ^ 2)
          ((continuous_norm.comp_continuousOn (hsol.1.1.mono hsub)).pow 2))).ofReal
  have hi_rhs : IntervalIntegrable (fun t ↦ (r t : ℂ) * conj (g₀ t) * Tg t) volume s₁ s₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    have hrT := integrableOn_r_mul_of_memLp_Icc h hs₁ hs₂ (Lp.memLp (slMaxOp h G_max))
    have hc_cont := (Complex.conjCLE.continuous.comp_continuousOn (hsol.1.1.mono hsub))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    refine (hrT.norm.mul_const (max M 0)).mono'
      ((hc_cont.aestronglyMeasurable measurableSet_Icc).mul hrT.aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Complex.conjCLE_apply, g₀, Tg]; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [show (r t : ℂ) * conj (g₀ t) * Tg t = conj (g₀ t) * ((r t : ℂ) * Tg t) by ring, norm_mul,
      mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
  rw [intervalIntegral.integral_sub hi_form hi_rhs, ← hinT', sub_eq_zero] at hibp
  rw [← hibp, intervalIntegral.integral_ofReal, Complex.ofReal_re]

end CoreTheory

end Papers.arxiv_2110_15913
