module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Grant Fickes, "Recurrence
   Ranks and Moment Sequences", arXiv:2101.00302, https://arxiv.org/abs/2101.00302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Complex Atomic Measures, Unitary Rank, Generating Functions, and Binary Forms

This module defines the measure-theoretic, unitary-rank, power-series, and bivariate Waring-form
objects from Sections 3–4 of Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment
Sequences* (`arXiv:2101.00302v1`), isolated inside `Papers.arxiv_2101_00302` and using canonical
`MeasureTheory.ComplexMeasure`, `PowerSeries`, and `MvPolynomial` carriers.

## Main declarations

* `Papers.arxiv_2101_00302.complexMoment`, `IsComplexMomentSeq`, `IsPosComplexMomentSeq`,
  `IsAtomicComplexMeasure`, `IsNonzeroAtomicComplexMeasure`, `IsNonzeroNatAtomicComplexMeasure`,
  `IsRealNonzeroNatAtomicComplexMeasure`: Borel complex moments and $r$-atomic measures.
* `Papers.arxiv_2101_00302.shiftSeq`, `prependConst`, `IsUnitaryRepresentationOn`,
  `IsUnitaryRepresentation`, `HasUnitaryRankOn`, `HasUnitaryRank`, `urank`: unitary
  power-sum representations and unitary rank $\mathrm{urank}(\mathcal{C})$.
* `Papers.arxiv_2101_00302.ogf`, `ogfPos`, `IsRationalSeriesWithSimplePoles`,
  `IsStrictlyProperSimplePoleSeries`, `negIntDivOgf`, `expNegIntDivOgf`: ordinary generating
  functions, simple-pole rationality, and $\exp(-\int X^{-1} \Phi(X) \, \mathrm{d}X)$.
* `Papers.arxiv_2101_00302.hankelBinaryForm`, `waringBinaryForm`: homogeneous degree-$2r$
  catalecticant binary forms and Waring linear-form power decompositions in
  `MvPolynomial (Fin 2) ℂ`.

## Source correspondence

* `arXiv:2101.00302v1`, Section 3 ( parts (4), (5), (8)) and
  Section 4 (,  parts (1), (6), (7), (8), and final
  corollary).

## Formalization Notes

None in this definitions module.
-/

public section

open MeasureTheory
open scoped PowerSeries

namespace Papers.arxiv_2101_00302

private lemma sInf_natCast_set_eq_coe_iff {P : ℕ → Prop} {r : ℕ} :
    sInf { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ } = (r : ℕ∞) ↔
      0 < r ∧ P r ∧ ∀ r' : ℕ, 0 < r' → r' < r → ¬ P r' := by
  let S : Set ℕ∞ := { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ }
  change sInf S = (r : ℕ∞) ↔ _
  rw [sInf_eq_iInf', ENat.iInf_eq_natCast_iff]
  constructor
  · rintro ⟨⟨⟨x, r₀, rfl, hr₀, hPr₀⟩, hx⟩, hle⟩
    have hrr₀ : r₀ = r := ENat.natCast_inj.mp hx
    subst hrr₀
    refine ⟨hr₀, hPr₀, fun r' hr'0 hlt hPr' ↦ ?_⟩
    have hle' : (r₀ : ℕ∞) ≤ (r' : ℕ∞) := hle ⟨(r' : ℕ∞), r', rfl, hr'0, hPr'⟩
    exact not_le_of_gt hlt (Nat.cast_le.mp hle')
  · rintro ⟨hr, hPr, hmin⟩
    refine ⟨⟨⟨(r : ℕ∞), r, rfl, hr, hPr⟩, rfl⟩, ?_⟩
    rintro ⟨_, r', rfl, hr'0, hPr'⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin r' hr'0 hlt hPr')

private lemma sInf_natCast_set_eq_top_iff {P : ℕ → Prop} :
    sInf { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ } = ⊤ ↔ ∀ r : ℕ, 0 < r → ¬ P r := by
  rw [sInf_eq_top]
  refine ⟨fun h r hr hPr ↦ (ENat.natCast_lt_top r).ne (h (r : ℕ∞) ⟨r, rfl, hr, hPr⟩), ?_⟩
  rintro h _ ⟨r, rfl, hr, hPr⟩
  exact (h r hr hPr).elim

private lemma sInf_natCast_set_ne_zero (P : ℕ → Prop) :
    sInf { x : ℕ∞ | ∃ r₀ : ℕ, x = r₀ ∧ 0 < r₀ ∧ P r₀ } ≠ 0 := by
  rw [ne_eq, ENat.sInf_eq_zero]
  rintro ⟨r₀, h0, hr₀, _⟩
  exact absurd (ENat.natCast_inj.mp h0.symm) hr₀.ne'

/-! ### 1. Complex $r$-atomic measures and moment sequences -/

section ComplexAtomicMeasures

/-- The `t`-th complex moment $\int_{\mathbb{C}} x^t \, \mathrm{d}\mu(x)$ of a Borel complex
measure `μ : ComplexMeasure ℂ`. -/
noncomputable def complexMoment (μ : ComplexMeasure ℂ) (t : ℕ) : ℂ :=
  ∫ᵛ x : ℂ, x ^ t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

theorem complexMoment_def (μ : ComplexMeasure ℂ) (t : ℕ) :
    complexMoment μ t = ∫ᵛ x : ℂ, x ^ t ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by rfl

@[simp, grind =]
theorem complexMoment_dirac (β w : ℂ) (t : ℕ) :
    complexMoment (VectorMeasure.dirac β w) t = w * β ^ t := by
  rw [complexMoment_def, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_comm]

/-- Moment formula for a finite linear combination of Dirac complex measures. -/
theorem complexMoment_sum_dirac {ι : Type*} (s : Finset ι) (β w : ι → ℂ) (t : ℕ) :
    complexMoment (∑ i ∈ s, VectorMeasure.dirac (β i) (w i)) t = ∑ i ∈ s, w i * β i ^ t := by
  rw [complexMoment_def, VectorMeasure.integral_finsetSum_vectorMeasure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← complexMoment_def, complexMoment_dirac]
  · intro i _
    refine (integrable_const (β i ^ t)).congr ?_
    rw [VectorMeasure.variation_dirac]
    exact Measure.ae_smul_measure (ae_eq_dirac fun x : ℂ ↦ x ^ t).symm _

/-- `c : ℕ → ℂ` is the moment sequence of `μ : ComplexMeasure ℂ` if `c t = complexMoment μ t` for
all `t : ℕ`. -/
def IsComplexMomentSeq (μ : ComplexMeasure ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ t : ℕ, c t = complexMoment μ t

@[grind =]
theorem isComplexMomentSeq_iff {μ : ComplexMeasure ℂ} {c : ℕ → ℂ} :
    IsComplexMomentSeq μ c ↔ ∀ t : ℕ, c t = complexMoment μ t := Iff.rfl

/-- `c : ℕ → ℂ` is the positive-index moment sequence of `μ : ComplexMeasure ℂ` if
`c n = complexMoment μ n` for all `n ≥ 1`. -/
def IsPosComplexMomentSeq (μ : ComplexMeasure ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → c n = complexMoment μ n

@[grind =]
theorem isPosComplexMomentSeq_iff {μ : ComplexMeasure ℂ} {c : ℕ → ℂ} :
    IsPosComplexMomentSeq μ c ↔ ∀ n : ℕ, 1 ≤ n → c n = complexMoment μ n := Iff.rfl

/-- A Borel complex measure `μ : ComplexMeasure ℂ` is `r`-atomic if there exists `A : Finset ℂ` of
cardinality `r` with `μ {x} ≠ 0` on `A` and `μ B = 0` on measurable `B ⊆ Aᶜ`. -/
def IsAtomicComplexMeasure (μ : ComplexMeasure ℂ) (r : ℕ) : Prop :=
  ∃ A : Finset ℂ, A.card = r ∧ (∀ x ∈ A, μ {x} ≠ 0) ∧
    ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0

@[grind =]
theorem isAtomicComplexMeasure_iff {μ : ComplexMeasure ℂ} {r : ℕ} :
    IsAtomicComplexMeasure μ r ↔
      ∃ A : Finset ℂ, A.card = r ∧ (∀ x ∈ A, μ {x} ≠ 0) ∧
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0 := Iff.rfl

/-- A Borel complex measure `μ` is `r`-atomic supported away from `0` if it is `r`-atomic with
every atom `x ∈ A` nonzero. -/
def IsNonzeroAtomicComplexMeasure (μ : ComplexMeasure ℂ) (r : ℕ) : Prop :=
  ∃ A : Finset ℂ, A.card = r ∧ (∀ x ∈ A, x ≠ 0 ∧ μ {x} ≠ 0) ∧
    ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0

@[grind =]
theorem isNonzeroAtomicComplexMeasure_iff {μ : ComplexMeasure ℂ} {r : ℕ} :
    IsNonzeroAtomicComplexMeasure μ r ↔
      ∃ A : Finset ℂ, A.card = r ∧ (∀ x ∈ A, x ≠ 0 ∧ μ {x} ≠ 0) ∧
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0 := Iff.rfl

/-- A Borel complex measure `μ` is finite-atomic with positive natural masses summing to `r` and
nonzero atoms if supported on a finite set `A ⊆ ℂ \ {0}` with `μ {x} ∈ ℤ_{> 0}` and
`∑ x ∈ A, μ {x} = r`. -/
def IsNonzeroNatAtomicComplexMeasure (μ : ComplexMeasure ℂ) (r : ℕ) : Prop :=
  ∃ (A : Finset ℂ) (k : ℂ → ℕ),
    (∀ x ∈ A, x ≠ 0 ∧ 0 < k x ∧ μ {x} = (k x : ℂ)) ∧
      (∑ x ∈ A, k x = r) ∧
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0

@[grind =]
theorem isNonzeroNatAtomicComplexMeasure_iff {μ : ComplexMeasure ℂ} {r : ℕ} :
    IsNonzeroNatAtomicComplexMeasure μ r ↔
      ∃ (A : Finset ℂ) (k : ℂ → ℕ),
        (∀ x ∈ A, x ≠ 0 ∧ 0 < k x ∧ μ {x} = (k x : ℂ)) ∧
          (∑ x ∈ A, k x = r) ∧
            ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0 := Iff.rfl

/-- A Borel complex measure `μ` is finite-atomic on nonzero real atoms with positive natural masses
summing to `r`. -/
def IsRealNonzeroNatAtomicComplexMeasure (μ : ComplexMeasure ℂ) (r : ℕ) : Prop :=
  ∃ (A : Finset ℂ) (k : ℂ → ℕ),
    (∀ x ∈ A, x ≠ 0 ∧ x.im = 0 ∧ 0 < k x ∧ μ {x} = (k x : ℂ)) ∧
      (∑ x ∈ A, k x = r) ∧
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0

@[grind =]
theorem isRealNonzeroNatAtomicComplexMeasure_iff {μ : ComplexMeasure ℂ} {r : ℕ} :
    IsRealNonzeroNatAtomicComplexMeasure μ r ↔
      ∃ (A : Finset ℂ) (k : ℂ → ℕ),
        (∀ x ∈ A, x ≠ 0 ∧ x.im = 0 ∧ 0 < k x ∧ μ {x} = (k x : ℂ)) ∧
          (∑ x ∈ A, k x = r) ∧
            ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0 := Iff.rfl

private lemma finsetSum_vectorMeasure_apply {ι : Type*} (s : Finset ι)
    (ν : ι → ComplexMeasure ℂ) (B : Set ℂ) : (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma complexMeasure_eq_sum_dirac_of_null_compl {μ : ComplexMeasure ℂ} {A : Finset ℂ}
    (hnull : ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0) :
    μ = ∑ x ∈ A, VectorMeasure.dirac x (μ {x}) := by
  classical
  ext B hB
  rw [finsetSum_vectorMeasure_apply]
  have hA_meas : MeasurableSet (A : Set ℂ) := A.measurableSet
  have hdisj : Disjoint (B ∩ (A : Set ℂ)) (B \ (A : Set ℂ)) :=
    Set.disjoint_of_subset_left Set.inter_subset_right disjoint_sdiff_self_right
  have hB_eq : μ B = μ (B ∩ (A : Set ℂ)) := by
    conv_lhs => rw [(Set.inter_union_sdiff B (A : Set ℂ)).symm]
    rw [μ.of_union hdisj (hB.inter hA_meas) (hB.diff hA_meas),
      hnull _ (hB.diff hA_meas) (fun _ hx ↦ hx.2), add_zero]
  have hbiUnion : B ∩ (A : Set ℂ) = ⋃ x ∈ A.filter (· ∈ B), ({x} : Set ℂ) := by
    ext z; simp [and_comm]
  have hpwd : Set.PairwiseDisjoint (↑(A.filter (· ∈ B)) : Set ℂ) (fun x : ℂ ↦ ({x} : Set ℂ)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [hB_eq, hbiUnion, μ.of_biUnion_finset hpwd (fun x _ ↦ measurableSet_singleton x),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxB : x ∈ B <;> simp [hxB, hB]

private lemma null_compl_of_eq_sum_dirac {μ : ComplexMeasure ℂ} {A : Finset ℂ}
    (hμ : μ = ∑ x ∈ A, VectorMeasure.dirac x (μ {x})) :
    ∀ B : Set ℂ, MeasurableSet B → B ⊆ (A : Set ℂ)ᶜ → μ B = 0 := by
  intro B _ hsub
  rw [hμ, finsetSum_vectorMeasure_apply]
  exact Finset.sum_eq_zero fun x hxA ↦
    VectorMeasure.dirac_apply_of_notMem fun hx ↦ hsub hx (Finset.mem_coe.mpr hxA)

/-- Characterization of `r`-atomic complex measures as sums of `r` nonzero Dirac vector measures. -/
theorem isAtomicComplexMeasure_iff_exists_finset_sum_dirac {μ : ComplexMeasure ℂ} {r : ℕ} :
    IsAtomicComplexMeasure μ r ↔
      ∃ A : Finset ℂ, A.card = r ∧ (∀ x ∈ A, μ {x} ≠ 0) ∧
        μ = ∑ x ∈ A, VectorMeasure.dirac x (μ {x}) := by
  rw [isAtomicComplexMeasure_iff]
  exact ⟨fun ⟨A, hc, hn, hnull⟩ ↦ ⟨A, hc, hn, complexMeasure_eq_sum_dirac_of_null_compl hnull⟩,
    fun ⟨A, hc, hn, hμ⟩ ↦ ⟨A, hc, hn, null_compl_of_eq_sum_dirac hμ⟩⟩

/-- Characterization of `IsNonzeroAtomicComplexMeasure μ r` as a sum of `r` nonzero Dirac
measures at nonzero points. -/
theorem isNonzeroAtomicComplexMeasure_iff_exists_finset_sum_dirac {μ : ComplexMeasure ℂ} {r : ℕ} :
    IsNonzeroAtomicComplexMeasure μ r ↔
      ∃ A : Finset ℂ, A.card = r ∧ (∀ x ∈ A, x ≠ 0 ∧ μ {x} ≠ 0) ∧
        μ = ∑ x ∈ A, VectorMeasure.dirac x (μ {x}) := by
  rw [isNonzeroAtomicComplexMeasure_iff]
  exact ⟨fun ⟨A, hc, hn, hnull⟩ ↦ ⟨A, hc, hn, complexMeasure_eq_sum_dirac_of_null_compl hnull⟩,
    fun ⟨A, hc, hn, hμ⟩ ↦ ⟨A, hc, hn, null_compl_of_eq_sum_dirac hμ⟩⟩

end ComplexAtomicMeasures

/-! ### 2. Unitary rank, shifting, and prepending -/

section UnitaryRank

/-- The forward-shifted sequence $T[\mathcal{C}] = (c_{n + 1})_{n \ge 0}$. -/
def shiftSeq {R : Type*} (c : ℕ → R) : ℕ → R := fun n ↦ c (n + 1)

theorem shiftSeq_def {R : Type*} (c : ℕ → R) : shiftSeq c = fun n ↦ c (n + 1) := by rfl

@[simp, grind =]
theorem shiftSeq_apply {R : Type*} (c : ℕ → R) (n : ℕ) : shiftSeq c n = c (n + 1) := by rfl

/-- Sequence modification $\mathcal{C}'$ setting index `0` to `c₀` and keeping `c n` for `n ≥ 1`. -/
def prependConst {R : Type*} (c₀ : R) (c : ℕ → R) : ℕ → R := fun n ↦ if n = 0 then c₀ else c n

theorem prependConst_def {R : Type*} (c₀ : R) (c : ℕ → R) :
    prependConst c₀ c = fun n ↦ if n = 0 then c₀ else c n := by rfl

@[simp, grind =]
theorem prependConst_zero {R : Type*} (c₀ : R) (c : ℕ → R) : prependConst c₀ c 0 = c₀ := by
  rw [prependConst_def]; rfl

@[simp, grind =]
theorem prependConst_succ {R : Type*} (c₀ : R) (c : ℕ → R) (n : ℕ) :
    prependConst c₀ c (n + 1) = c (n + 1) := by
  rw [prependConst_def]; simp

theorem prependConst_of_ne_zero {R : Type*} (c₀ : R) (c : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    prependConst c₀ c n = c n := by
  rw [prependConst_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

@[simp]
theorem shiftSeq_prependConst {R : Type*} (c₀ : R) (c : ℕ → R) :
    shiftSeq (prependConst c₀ c) = shiftSeq c := by
  ext n; simp

/-- `c : ℕ → ℂ` admits an `r`-term unitary power-sum representation `β` on horizon `N : ℕ∞` if all
`β i` are nonzero and `c n = ∑ i : Fin r, β i ^ n` holds whenever `1 ≤ n ≤ N`. -/
def IsUnitaryRepresentationOn (N : ℕ∞) (c : ℕ → ℂ) (r : ℕ) (β : Fin r → ℂ) : Prop :=
  (∀ i, β i ≠ 0) ∧ ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ N → c n = ∑ i : Fin r, β i ^ n

@[grind =]
theorem isUnitaryRepresentationOn_iff {N : ℕ∞} {c : ℕ → ℂ} {r : ℕ} {β : Fin r → ℂ} :
    IsUnitaryRepresentationOn N c r β ↔
      (∀ i, β i ≠ 0) ∧ ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) ≤ N → c n = ∑ i : Fin r, β i ^ n := Iff.rfl

/-- `c : ℕ → ℂ` admits an `r`-term unitary power-sum representation `β` if all `β i` are nonzero
and `c n = ∑ i : Fin r, β i ^ n` holds for all `n ≥ 1`. -/
def IsUnitaryRepresentation (c : ℕ → ℂ) (r : ℕ) (β : Fin r → ℂ) : Prop :=
  (∀ i, β i ≠ 0) ∧ ∀ n : ℕ, 1 ≤ n → c n = ∑ i : Fin r, β i ^ n

@[grind =]
theorem isUnitaryRepresentation_iff {c : ℕ → ℂ} {r : ℕ} {β : Fin r → ℂ} :
    IsUnitaryRepresentation c r β ↔
      (∀ i, β i ≠ 0) ∧ ∀ n : ℕ, 1 ≤ n → c n = ∑ i : Fin r, β i ^ n := Iff.rfl

@[simp, grind =]
theorem isUnitaryRepresentationOn_top_iff {c : ℕ → ℂ} {r : ℕ} {β : Fin r → ℂ} :
    IsUnitaryRepresentationOn ⊤ c r β ↔ IsUnitaryRepresentation c r β := by
  simp [isUnitaryRepresentationOn_iff, isUnitaryRepresentation_iff]

/-- Equivalence between `Fin r`-indexed unitary representations and cardinality-`r` multisets of
nonzero complex numbers. -/
theorem exists_isUnitaryRepresentation_iff_multiset {c : ℕ → ℂ} {r : ℕ} :
    (∃ β : Fin r → ℂ, IsUnitaryRepresentation c r β) ↔
      ∃ B : Multiset ℂ, Multiset.card B = r ∧ (∀ z ∈ B, z ≠ 0) ∧
        ∀ n : ℕ, 1 ≤ n → c n = (B.map (· ^ n)).sum := by
  classical
  simp_rw [isUnitaryRepresentation_iff]
  constructor
  · rintro ⟨β, hβ0, hsum⟩
    refine ⟨Finset.univ.val.map β, by simp, fun z hz ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hz
      exact hβ0 i
    · rw [Multiset.map_map, Function.comp_def, hsum n hn]; rfl
  · rintro ⟨B, hcard, hB0, hsum⟩
    obtain ⟨L, rfl⟩ : ∃ L : List ℂ, (L : Multiset ℂ) = B := ⟨B.toList, Multiset.coe_toList B⟩
    have hlen : L.length = r := by simpa using hcard
    refine ⟨fun i ↦ L[i.1]'(by omega), fun i ↦ hB0 _ ?_, fun n hn ↦ ?_⟩
    · rw [Multiset.mem_coe]; exact List.getElem_mem _
    · rw [hsum n hn]
      have hL : L = List.ofFn (fun i : Fin r ↦ L[i.1]'(by omega)) := by
        cases hlen; ext k z; simp
      conv_lhs => rw [hL]
      simp [Fin.sum_ofFn]

/-- `c : ℕ → ℂ` has unitary rank `r` on horizon `N : ℕ∞` if `r` is the smallest positive integer
admitting an `r`-term unitary representation on `N`. -/
def HasUnitaryRankOn (N : ℕ∞) (c : ℕ → ℂ) (r : ℕ) : Prop :=
  0 < r ∧ (∃ β : Fin r → ℂ, IsUnitaryRepresentationOn N c r β) ∧
    ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ β' : Fin r' → ℂ, IsUnitaryRepresentationOn N c r' β'

@[grind =]
theorem hasUnitaryRankOn_iff {N : ℕ∞} {c : ℕ → ℂ} {r : ℕ} :
    HasUnitaryRankOn N c r ↔
      0 < r ∧ (∃ β : Fin r → ℂ, IsUnitaryRepresentationOn N c r β) ∧
        ∀ r' : ℕ, 0 < r' → r' < r →
          ¬ ∃ β' : Fin r' → ℂ, IsUnitaryRepresentationOn N c r' β' := Iff.rfl

/-- Uniqueness of finite-horizon unitary rank. -/
theorem HasUnitaryRankOn.unique {N : ℕ∞} {c : ℕ → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasUnitaryRankOn N c r₁) (h₂ : HasUnitaryRankOn N c r₂) : r₁ = r₂ := by
  rw [hasUnitaryRankOn_iff] at h₁ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.2.2 r₁ h₁.1 hlt h₁.2.1).elim
  · rfl
  · exact (h₁.2.2 r₂ h₂.1 hgt h₂.2.1).elim

/-- `c : ℕ → ℂ` has unitary rank `r` if `r` is the smallest positive integer admitting an `r`-term
unitary representation for all `n ≥ 1`. -/
def HasUnitaryRank (c : ℕ → ℂ) (r : ℕ) : Prop := HasUnitaryRankOn ⊤ c r

@[simp, grind =]
theorem hasUnitaryRankOn_top_iff {c : ℕ → ℂ} {r : ℕ} :
    HasUnitaryRankOn ⊤ c r ↔ HasUnitaryRank c r := Iff.rfl

@[grind =]
theorem hasUnitaryRank_iff {c : ℕ → ℂ} {r : ℕ} :
    HasUnitaryRank c r ↔
      0 < r ∧ (∃ β : Fin r → ℂ, IsUnitaryRepresentation c r β) ∧
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ ∃ β' : Fin r' → ℂ, IsUnitaryRepresentation c r' β' := by
  simp [← hasUnitaryRankOn_top_iff, hasUnitaryRankOn_iff]

/-- Uniqueness of unitary rank for infinite 1-indexed sequences. -/
theorem HasUnitaryRank.unique {c : ℕ → ℂ} {r₁ r₂ : ℕ}
    (h₁ : HasUnitaryRank c r₁) (h₂ : HasUnitaryRank c r₂) : r₁ = r₂ :=
  HasUnitaryRankOn.unique h₁ h₂

/-- The unitary rank `urank c ∈ ℕ∞` of `c : ℕ → ℂ`, equal to the least positive integer `r`
admitting an `r`-term unitary representation, or `⊤` if none exists. -/
noncomputable def urank (c : ℕ → ℂ) : ℕ∞ :=
  sInf { r : ℕ∞ | ∃ r₀ : ℕ, r = r₀ ∧ 0 < r₀ ∧ ∃ β : Fin r₀ → ℂ, IsUnitaryRepresentation c r₀ β }

theorem urank_def (c : ℕ → ℂ) :
    urank c = sInf { r : ℕ∞ |
      ∃ r₀ : ℕ, r = r₀ ∧ 0 < r₀ ∧ ∃ β : Fin r₀ → ℂ, IsUnitaryRepresentation c r₀ β } := by rfl

@[simp, grind =]
theorem urank_eq_coe_iff {c : ℕ → ℂ} {r : ℕ} : urank c = (r : ℕ∞) ↔ HasUnitaryRank c r := by
  rw [urank_def, sInf_natCast_set_eq_coe_iff, hasUnitaryRank_iff]

@[simp, grind =]
theorem urank_eq_top_iff {c : ℕ → ℂ} :
    urank c = ⊤ ↔ ∀ r : ℕ, 0 < r → ¬ ∃ β : Fin r → ℂ, IsUnitaryRepresentation c r β := by
  rw [urank_def, sInf_natCast_set_eq_top_iff]

/-- The unitary rank `urank c` is never `0`. -/
theorem urank_ne_zero (c : ℕ → ℂ) : urank c ≠ 0 := sInf_natCast_set_ne_zero _

end UnitaryRank

/-! ### 3. Generating functions, rational series, and formal exponential/log transforms -/

section PowerSeriesDefs

/-- The ordinary generating function $\Phi(X) = \sum_{n \ge 0} c_n X^n \in R⟦X⟧$. -/
def ogf {R : Type*} (c : ℕ → R) : R⟦X⟧ := PowerSeries.mk c

theorem ogf_def {R : Type*} (c : ℕ → R) : ogf c = PowerSeries.mk c := by rfl

@[simp, grind =]
theorem coeff_ogf {R : Type*} [Semiring R] (c : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (ogf c) = c n := by
  rw [ogf_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_ogf {R : Type*} [Semiring R] (c : ℕ → R) :
    PowerSeries.constantCoeff (ogf c) = c 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ogf]

/-- The positive-index ordinary generating function $\Phi(X) = \sum_{n \ge 1} c_n X^n \in R⟦X⟧$. -/
def ogfPos {R : Type*} [Semiring R] (c : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else c n

theorem ogfPos_def {R : Type*} [Semiring R] (c : ℕ → R) :
    ogfPos c = PowerSeries.mk fun n ↦ if n = 0 then 0 else c n := by rfl

@[simp, grind =]
theorem constantCoeff_ogfPos {R : Type*} [Semiring R] (c : ℕ → R) :
    PowerSeries.constantCoeff (ogfPos c) = 0 := by
  simp [ogfPos_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp, grind =]
theorem coeff_ogfPos_zero {R : Type*} [Semiring R] (c : ℕ → R) :
    PowerSeries.coeff 0 (ogfPos c) = 0 := by simp [ogfPos_def]

@[simp, grind =]
theorem coeff_ogfPos_succ {R : Type*} [Semiring R] (c : ℕ → R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (ogfPos c) = c (n + 1) := by simp [ogfPos_def]

/-- `Φ : ℂ⟦X⟧` represents a reduced rational function `P / Q` with `Q(0) = 1` and `r` simple finite
poles in `ℂ` (without constraining `deg P < deg Q`). -/
def IsRationalSeriesWithSimplePoles (Φ : ℂ⟦X⟧) (r : ℕ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ Q.Separable ∧ Q.natDegree = r ∧
    (Q : ℂ⟦X⟧) * Φ = (P : ℂ⟦X⟧)

@[grind =]
theorem isRationalSeriesWithSimplePoles_iff {Φ : ℂ⟦X⟧} {r : ℕ} :
    IsRationalSeriesWithSimplePoles Φ r ↔
      ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ Q.Separable ∧ Q.natDegree = r ∧
        (Q : ℂ⟦X⟧) * Φ = (P : ℂ⟦X⟧) := Iff.rfl

/-- `Φ : ℂ⟦X⟧` represents a strictly proper reduced rational function `P / Q` with `Q(0) = 1`,
`deg P < r = deg Q`, and `r` simple poles in `ℂ`. -/
def IsStrictlyProperSimplePoleSeries (Φ : ℂ⟦X⟧) (r : ℕ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ Q.Separable ∧ Q.natDegree = r ∧
    P.degree < r ∧ (Q : ℂ⟦X⟧) * Φ = (P : ℂ⟦X⟧)

@[grind =]
theorem isStrictlyProperSimplePoleSeries_iff {Φ : ℂ⟦X⟧} {r : ℕ} :
    IsStrictlyProperSimplePoleSeries Φ r ↔
      ∃ P Q : Polynomial ℂ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧ Q.Separable ∧ Q.natDegree = r ∧
        P.degree < r ∧ (Q : ℂ⟦X⟧) * Φ = (P : ℂ⟦X⟧) := Iff.rfl

/-- Every strictly proper rational series with `r` simple poles is a rational series with `r`
simple finite poles. -/
theorem IsStrictlyProperSimplePoleSeries.isRationalSeriesWithSimplePoles {Φ : ℂ⟦X⟧} {r : ℕ}
    (h : IsStrictlyProperSimplePoleSeries Φ r) : IsRationalSeriesWithSimplePoles Φ r := by
  rw [isStrictlyProperSimplePoleSeries_iff] at h
  rw [isRationalSeriesWithSimplePoles_iff]
  obtain ⟨P, Q, hQ0, hcop, hsep, hdeg, _, hmul⟩ := h
  exact ⟨P, Q, hQ0, hcop, hsep, hdeg, hmul⟩

/-- The formal integral $-\int X^{-1} \Phi(X) \, \mathrm{d}X = -\sum_{n \ge 1} \frac{c_n}{n} X^n$
with constant term normalized to `0`. -/
noncomputable def negIntDivOgf (c : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else -(c n / (n : ℂ))

theorem negIntDivOgf_def (c : ℕ → ℂ) :
    negIntDivOgf c = PowerSeries.mk fun n ↦ if n = 0 then 0 else -(c n / (n : ℂ)) := by rfl

@[simp, grind =]
theorem constantCoeff_negIntDivOgf (c : ℕ → ℂ) :
    PowerSeries.constantCoeff (negIntDivOgf c) = 0 := by
  simp [negIntDivOgf_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp, grind =]
theorem coeff_negIntDivOgf_zero (c : ℕ → ℂ) : PowerSeries.coeff 0 (negIntDivOgf c) = 0 := by
  simp [negIntDivOgf_def]

@[simp, grind =]
theorem coeff_negIntDivOgf_succ (c : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (negIntDivOgf c) = -(c (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
  simp [negIntDivOgf_def]

/-- `negIntDivOgf c` has zero constant coefficient and can be substituted into power series. -/
theorem hasSubst_negIntDivOgf (c : ℕ → ℂ) : PowerSeries.HasSubst (negIntDivOgf c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_negIntDivOgf c)

/-- The formal exponential
$\exp\bigl(-\int X^{-1} \Phi(X) \, \mathrm{d}X\bigr) \in \mathbb{C}⟦X⟧$. -/
noncomputable def expNegIntDivOgf (c : ℕ → ℂ) : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (negIntDivOgf c)

theorem expNegIntDivOgf_def (c : ℕ → ℂ) :
    expNegIntDivOgf c = (PowerSeries.exp ℂ).subst (negIntDivOgf c) := by rfl

@[simp, grind =]
theorem constantCoeff_expNegIntDivOgf (c : ℕ → ℂ) :
    PowerSeries.constantCoeff (expNegIntDivOgf c) = 1 := by
  rw [expNegIntDivOgf_def, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_negIntDivOgf c),
    PowerSeries.constantCoeff_exp, map_one]

end PowerSeriesDefs

/-! ### 4. Homogeneous binary Hankel and Waring forms -/

section BinaryForms

/-- The homogeneous degree-`2r` bivariate Hankel (catalecticant) form
$\sum_{j = 0}^{2r} \binom{2r}{j} c_{j + t} x^{2r - j} y^j \in \mathbb{C}[x, y]$. -/
noncomputable def hankelBinaryForm (c : ℕ → ℂ) (r t : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ Finset.range (2 * r + 1),
    MvPolynomial.C (((2 * r).choose j : ℂ) * c (j + t)) *
      MvPolynomial.X 0 ^ (2 * r - j) * MvPolynomial.X 1 ^ j

theorem hankelBinaryForm_def (c : ℕ → ℂ) (r t : ℕ) :
    hankelBinaryForm c r t =
      ∑ j ∈ Finset.range (2 * r + 1),
        MvPolynomial.C (((2 * r).choose j : ℂ) * c (j + t)) *
          MvPolynomial.X 0 ^ (2 * r - j) * MvPolynomial.X 1 ^ j := by rfl

/-- Evaluation of `hankelBinaryForm c r t` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_hankelBinaryForm (c : ℕ → ℂ) (r t : ℕ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (hankelBinaryForm c r t) =
      ∑ j ∈ Finset.range (2 * r + 1),
        ((2 * r).choose j : ℂ) * c (j + t) * x 0 ^ (2 * r - j) * x 1 ^ j := by
  rw [hankelBinaryForm_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- `hankelBinaryForm c r t` is homogeneous of degree `2 * r`. -/
theorem isHomogeneous_hankelBinaryForm (c : ℕ → ℂ) (r t : ℕ) :
    (hankelBinaryForm c r t).IsHomogeneous (2 * r) := by
  rw [hankelBinaryForm_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hj_le : j ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h0 : (MvPolynomial.X (0 : Fin 2) ^ (2 * r - j) : MvPolynomial (Fin 2) ℂ).IsHomogeneous
      (2 * r - j) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow (2 * r - j)
  have h1 : (MvPolynomial.X (1 : Fin 2) ^ j : MvPolynomial (Fin 2) ℂ).IsHomogeneous j := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow j
  have hm := ((h0.C_mul (((2 * r).choose j : ℂ) * c (j + t))).mul h1)
  rwa [Nat.sub_add_cancel hj_le] at hm

/-- The `r`-term Waring linear-form power decomposition
$\sum_{j = 1}^r \lambda_j (\beta_j / \alpha_j)^t (\alpha_j x + \beta_j y)^{2r}$ in
$\mathbb{C}[x, y]$. -/
noncomputable def waringBinaryForm {r : ℕ} (α β lam : Fin r → ℂ) (t : ℕ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ j : Fin r,
    MvPolynomial.C (lam j * (β j / α j) ^ t) *
      (MvPolynomial.C (α j) * MvPolynomial.X 0 + MvPolynomial.C (β j) * MvPolynomial.X 1) ^ (2 * r)

theorem waringBinaryForm_def {r : ℕ} (α β lam : Fin r → ℂ) (t : ℕ) :
    waringBinaryForm α β lam t =
      ∑ j : Fin r,
        MvPolynomial.C (lam j * (β j / α j) ^ t) *
          (MvPolynomial.C (α j) * MvPolynomial.X 0 +
            MvPolynomial.C (β j) * MvPolynomial.X 1) ^ (2 * r) := by rfl

/-- Evaluation of `waringBinaryForm α β lam t` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_waringBinaryForm {r : ℕ} (α β lam : Fin r → ℂ) (t : ℕ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (waringBinaryForm α β lam t) =
      ∑ j : Fin r, lam j * (β j / α j) ^ t * (α j * x 0 + β j * x 1) ^ (2 * r) := by
  rw [waringBinaryForm_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- `waringBinaryForm α β lam t` is homogeneous of degree `2 * r`. -/
theorem isHomogeneous_waringBinaryForm {r : ℕ} (α β lam : Fin r → ℂ) (t : ℕ) :
    (waringBinaryForm α β lam t).IsHomogeneous (2 * r) := by
  rw [waringBinaryForm_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have hlin : (MvPolynomial.C (α j) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (β j) * MvPolynomial.X 1).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_C_mul_X (α j) 0).add
      (MvPolynomial.isHomogeneous_C_mul_X (β j) 1)
  simpa using (hlin.pow (2 * r)).C_mul (lam j * (β j / α j) ^ t)

end BinaryForms

end Papers.arxiv_2101_00302
