module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Zhdanok and Anna Khuruma (A. I. Zhdanok, A. K. Khuruma), "Decompositions of finitely
additive Markov chains and invariant measures in discrete space", arXiv:2105.10418 (v2),
https://arxiv.org/abs/2105.10418. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Charge
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.DiscreteUlam
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.MarkovKernel

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spaces of Bounded Charges, Markov Operators, and Invariant Sets (Section 2)

Formalizes Section 2 of A. I. Zhdanok and A. K. Khuruma, *Decompositions of finitely additive
Markov chains and invariant measures in discrete space* (`arXiv:2105.10418v2`, compiled source
`zai_hak_arXiv_5_v2.tex`).

## Main declarations

- `Papers.arxiv_2105_10418.Vba`, `Vca`, `Vpfa`, `Sba`, `Sca`, `Spfa`: nonnegative unit-ball
  cones and probability simplices in `BoundedCharge X`.
- `Papers.arxiv_2105_10418.definition_2_1_pfa_iff`, `definition_2_1_pfa_nonneg_iff`,
  `pfa_apply_singleton_eq_zero`, `borel_lebesgue_singleton_zero_not_pfa`,
  `comment_2_1_zero_ca_and_pfa`, `theorem_2_1_yosida_hewitt`: purely finitely additive charges,
  Borel Lebesgue counterexample, and the Alexandroff–Yosida–Hewitt decomposition.
- `Papers.arxiv_2105_10418.definition_2_2_classical_markov_kernel`,
  `markovOp_duality_and_bounds`, `definition_2_4_finitely_additive_markov_kernel`,
  `definition_2_5_submarkov_and_markov_kernels`: classical and finitely additive Markov/sub-Markov
  kernels and dual Markov operators `T = P.funcOp` and `A = P.chargeOp`.
- `Papers.arxiv_2105_10418.markovSeq`, `IsInvariant`, `IsStationaryDistribution`, `DeltaBa`,
  `DeltaCa`, `DeltaPfa`, `sidak_deltaBa_nonempty`, `sidak_invariant_splitting`,
  `proposition_2_1_pointwise_kernel_splitting`: Markov iterations, invariant charges and
  stationary distributions, Šidák's existence and splitting theorems, and pointwise kernel
  decomposition.
- `Papers.arxiv_2105_10418.symWalkInt`, `symWalkInt_deltaCa_empty_and_deltaBa_nonempty`:
  symmetric simple random walk on `ℤ` with `Δ_{ca} = ∅` and `Δ_{ba} ≠ ∅`.

## Source correspondence

- Section 2 cones and simplices (`zai_hak_arXiv_5_v2.tex:131-173`): `Vba`, `Vca`, `Vpfa`, `Sba`,
  `Sca`, `Spfa`.
- `Definition 2.1` (``, lines 141–145): `definition_2_1_pfa_iff`,
  `definition_2_1_pfa_nonneg_iff`, `pfa_apply_singleton_eq_zero`,
  `borel_lebesgue_singleton_zero_not_pfa`.
- `Comment 2.1` (lines 147–151): `comment_2_1_zero_ca_and_pfa`.
- `Theorem 2.1` (lines 153–160): `theorem_2_1_yosida_hewitt`.
- `Definition 2.2` (``, lines 175–185), Markov operators (lines 193–217),
  `Definition 2.4` (``, lines 260–261), and `Definition 2.5` (lines 277–292):
  `definition_2_2_classical_markov_kernel`, `markovOp_duality_and_bounds`,
  `definition_2_4_finitely_additive_markov_kernel`,
  `definition_2_5_submarkov_and_markov_kernels`, `markovSeq`, `chargeOp_ca_mem_ca`,
  `exists_chargeOp_ba_not_ca`, `exists_finitelyAdditive_chargeOp_ca_not_ca`.
- `Definition 2.3` (``, lines 231–247): `IsInvariant`, `IsStationaryDistribution`,
  `DeltaBa`, `DeltaCa`, `DeltaPfa`.
- Symmetric walk on `ℤ` and Šidák theorems (lines 249–256): `symWalkInt`,
  `symWalkInt_deltaCa_empty_and_deltaBa_nonempty`, `sidak_deltaBa_nonempty`,
  `sidak_invariant_splitting`.
- `Proposition 2.1` (lines 296–303): `proposition_2_1_pointwise_kernel_splitting`.

## Formalization Notes

None in Section 2. (The typographical omission of `_{pfa}` in the prose statement of Šidák's
splitting theorem at line 255 is noted as a source typo; the formal statement is proved in
`PaperLib.MeasureTheory.FinitelyAdditive.MarkovKernel`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10418

open MeasureTheory PaperLib.MeasureTheory Set

section ConesAndYosidaHewitt

variable (X : Type*) [MeasurableSpace X]

/-- The cone `V_{ba}` of nonnegative bounded charges with total mass at most `1`. -/
def Vba : Set (BoundedCharge X) := {μ | 0 ≤ μ ∧ μ Set.univ ≤ 1}

/-- The cone `V_{ca}` of nonnegative countably additive bounded charges with total mass `≤ 1`. -/
def Vca : Set (BoundedCharge X) := {μ | 0 ≤ μ ∧ μ.IsCountablyAdditive ∧ μ Set.univ ≤ 1}

/-- The cone `V_{pfa}` of nonnegative purely finitely additive bounded charges with mass `≤ 1`. -/
def Vpfa : Set (BoundedCharge X) := {μ | 0 ≤ μ ∧ μ.IsPurelyFinitelyAdditive ∧ μ Set.univ ≤ 1}

/-- The simplex `S_{ba}` of finitely additive probability charges on `(X, Σ)`. -/
def Sba : Set (BoundedCharge X) := {μ | 0 ≤ μ ∧ μ Set.univ = 1}

/-- The simplex `S_{ca}` of countably additive probability charges on `(X, Σ)`. -/
def Sca : Set (BoundedCharge X) := {μ | 0 ≤ μ ∧ μ.IsCountablyAdditive ∧ μ Set.univ = 1}

/-- The simplex `S_{pfa}` of purely finitely additive probability charges on `(X, Σ)`. -/
def Spfa : Set (BoundedCharge X) := {μ | 0 ≤ μ ∧ μ.IsPurelyFinitelyAdditive ∧ μ Set.univ = 1}

variable {X}

@[simp] theorem mem_Vba {μ : BoundedCharge X} : μ ∈ Vba X ↔ 0 ≤ μ ∧ μ Set.univ ≤ 1 := Iff.rfl

@[simp] theorem mem_Vca {μ : BoundedCharge X} :
    μ ∈ Vca X ↔ 0 ≤ μ ∧ μ.IsCountablyAdditive ∧ μ Set.univ ≤ 1 := Iff.rfl

@[simp] theorem mem_Vpfa {μ : BoundedCharge X} :
    μ ∈ Vpfa X ↔ 0 ≤ μ ∧ μ.IsPurelyFinitelyAdditive ∧ μ Set.univ ≤ 1 := Iff.rfl

@[simp] theorem mem_Sba {μ : BoundedCharge X} : μ ∈ Sba X ↔ 0 ≤ μ ∧ μ Set.univ = 1 := Iff.rfl

@[simp] theorem mem_Sca {μ : BoundedCharge X} :
    μ ∈ Sca X ↔ 0 ≤ μ ∧ μ.IsCountablyAdditive ∧ μ Set.univ = 1 := Iff.rfl

@[simp] theorem mem_Spfa {μ : BoundedCharge X} :
    μ ∈ Spfa X ↔ 0 ≤ μ ∧ μ.IsPurelyFinitelyAdditive ∧ μ Set.univ = 1 := Iff.rfl

theorem Sba.subset_Vba : Sba X ⊆ Vba X := fun _ h ↦ ⟨h.1, h.2.le⟩

theorem Sca.subset_Vca : Sca X ⊆ Vca X := fun _ h ↦ ⟨h.1, h.2.1, h.2.2.le⟩

theorem Spfa.subset_Vpfa : Spfa X ⊆ Vpfa X := fun _ h ↦ ⟨h.1, h.2.1, h.2.2.le⟩

theorem Sca.subset_Sba : Sca X ⊆ Sba X := fun _ h ↦ ⟨h.1, h.2.2⟩

theorem Spfa.subset_Sba : Spfa X ⊆ Sba X := fun _ h ↦ ⟨h.1, h.2.2⟩

theorem Vca.subset_Vba : Vca X ⊆ Vba X := fun _ h ↦ ⟨h.1, h.2.2⟩

theorem Vpfa.subset_Vba : Vpfa X ⊆ Vba X := fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Purely finitely additive characterization: a bounded charge `μ` on `(X, Σ)` is purely finitely
additive iff every countably additive `0 ≤ ν ≤ μ.posPart` and `0 ≤ ν ≤ μ.negPart` vanishes. -/
theorem definition_2_1_pfa_iff (μ : BoundedCharge X) :
    μ.IsPurelyFinitelyAdditive ↔
      (∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ.posPart → ν.IsCountablyAdditive → ν = 0) ∧
        (∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ.negPart → ν.IsCountablyAdditive → ν = 0) :=
  BoundedCharge.isPurelyFinitelyAdditive_def μ

/-- Nonnegative purely finitely additive characterization: a nonnegative bounded charge `μ` is
purely finitely additive iff every countably additive charge `0 ≤ ν ≤ μ` vanishes. -/
theorem definition_2_1_pfa_nonneg_iff {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    μ.IsPurelyFinitelyAdditive ↔
      ∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ → ν.IsCountablyAdditive → ν = 0 :=
  BoundedCharge.isPurelyFinitelyAdditive_iff_of_nonneg hμ

/-- When all singletons are measurable (`[MeasurableSingletonClass X]`), every purely finitely
additive charge vanishes on every singleton `{x}`. -/
theorem pfa_apply_singleton_eq_zero [MeasurableSingletonClass X] {μ : BoundedCharge X}
    (hpfa : μ.IsPurelyFinitelyAdditive) (x : X) : μ {x} = 0 :=
  hpfa.apply_singleton_eq_zero (measurableSet_singleton x)

/-- Counterexample to the converse on a non-discrete σ-algebra: Lebesgue measure on `[0, 1]` with
its Borel σ-algebra vanishes on every singleton, yet is countably additive and nonzero (hence not
purely finitely additive). -/
theorem borel_lebesgue_singleton_zero_not_pfa :
    have : IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
      Measure.borel_sharpness_Icc_zero_one.1
    let lebCharge : BoundedCharge (Set.Icc (0 : ℝ) 1) :=
      BoundedCharge.ofMeasure (Measure.comap Subtype.val volume)
    lebCharge ∈ Sca (Set.Icc (0 : ℝ) 1) ∧ (∀ x : Set.Icc (0 : ℝ) 1, lebCharge {x} = 0) ∧
      ¬ lebCharge.IsPurelyFinitelyAdditive := by
  have h := Measure.borel_sharpness_Icc_zero_one
  dsimp only at h
  obtain ⟨hprob, _, hsingle, _, _⟩ := h
  let ν : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have : IsProbabilityMeasure ν := hprob
  let lebCharge : BoundedCharge (Set.Icc (0 : ℝ) 1) := BoundedCharge.ofMeasure ν
  refine ⟨⟨BoundedCharge.ofMeasure_nonneg ν, BoundedCharge.isCountablyAdditive_ofMeasure ν, ?_⟩,
    fun x ↦ ?_, fun hpfa ↦ ?_⟩
  · rw [BoundedCharge.ofMeasure_apply ν MeasurableSet.univ, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  · rw [BoundedCharge.ofMeasure_apply ν (measurableSet_singleton x), measureReal_def,
      hsingle x, ENNReal.toReal_zero]
  · have h0 := BoundedCharge.eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      (BoundedCharge.isCountablyAdditive_ofMeasure ν) hpfa
    have h1 := congrArg (fun τ : BoundedCharge (Set.Icc (0 : ℝ) 1) ↦ τ Set.univ) h0
    rw [BoundedCharge.ofMeasure_apply ν MeasurableSet.univ, measureReal_def, measure_univ,
      ENNReal.toReal_one, zero_apply] at h1
    norm_num at h1

/-- The zero charge is simultaneously countably additive and purely finitely additive. -/
theorem comment_2_1_zero_ca_and_pfa :
    (0 : BoundedCharge X).IsCountablyAdditive ∧ (0 : BoundedCharge X).IsPurelyFinitelyAdditive :=
  ⟨BoundedCharge.isCountablyAdditive_zero, BoundedCharge.isPurelyFinitelyAdditive_zero⟩

/-- Alexandroff–Yosida–Hewitt decomposition: every bounded charge decomposes uniquely into its
countably additive and purely finitely additive parts, yielding complementary closed subspaces
`caSubmodule X` and `pfaSubmodule X`. -/
theorem theorem_2_1_yosida_hewitt (μ : BoundedCharge X) :
    μ.caPart + μ.pfaPart = μ ∧
      μ.caPart.IsCountablyAdditive ∧ μ.pfaPart.IsPurelyFinitelyAdditive ∧
      (∀ μ₁ μ₂ : BoundedCharge X,
        μ₁ + μ₂ = μ → μ₁.IsCountablyAdditive → μ₂.IsPurelyFinitelyAdditive →
          μ₁ = μ.caPart ∧ μ₂ = μ.pfaPart) ∧
      IsCompl (BoundedCharge.caSubmodule X) (BoundedCharge.pfaSubmodule X) :=
  ⟨BoundedCharge.caPart_add_pfaPart μ,
    BoundedCharge.isCountablyAdditive_caPart μ,
    BoundedCharge.isPurelyFinitelyAdditive_pfaPart μ,
    fun _ _ hsum h₁ h₂ ↦ BoundedCharge.eq_caPart_and_pfaPart hsum h₁ h₂,
    BoundedCharge.isCompl_caSubmodule_pfaSubmodule⟩

end ConesAndYosidaHewitt

section MarkovKernelsAndInvariance

variable {X : Type*} [MeasurableSpace X]

/-- Classical Markov chain transition function: `P` is a countably additive Markov kernel iff for
all `x ∈ X` and `E ∈ Σ`, `0 ≤ P x E ≤ 1`, `x ↦ P x E` is measurable for measurable `E`, `P x` is
countably additive, and `P x Set.univ = 1`. -/
theorem definition_2_2_classical_markov_kernel (P : FinitelyAdditiveSubMarkovKernel X) :
    P.IsCountablyAdditive ∧ P.IsMarkov ↔
      (∀ x E, 0 ≤ P x E ∧ P x E ≤ 1) ∧
        (∀ E, MeasurableSet E → Measurable fun x ↦ P x E) ∧
        (∀ x, (P x).IsCountablyAdditive) ∧
        (∀ x, P x Set.univ = 1) := by
  rw [P.isCountablyAdditive_def, P.isMarkov_def]
  exact ⟨fun ⟨hca, hm⟩ ↦ ⟨fun x E ↦ ⟨P.apply_nonneg x E, P.apply_le_one x E⟩,
      fun _ hE ↦ P.measurable_apply hE, hca, hm⟩,
    fun ⟨_, _, hca, hm⟩ ↦ ⟨hca, hm⟩⟩

/-- Dual Markov operators `T = P.funcOp` on `B(X, Σ)` and `A = P.chargeOp` on `ba(X, Σ)`:
`A = T^*` is topologically conjugate to `T`, both operators are contractions (`‖T‖ ≤ 1`,
`‖A‖ ≤ 1`), and both are positive. -/
theorem markovOp_duality_and_bounds (P : FinitelyAdditiveSubMarkovKernel X) :
    (∀ μ f, (P.chargeOp μ).integral f = μ.integral (P.funcOp f)) ∧
      ‖P.funcOp‖ ≤ 1 ∧ ‖P.chargeOp‖ ≤ 1 ∧
      (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ P.funcOp f x) ∧
      (∀ μ, 0 ≤ μ → 0 ≤ P.chargeOp μ) :=
  ⟨P.chargeOp_integral, P.norm_funcOp_le, P.norm_chargeOp_le,
    fun _ hf x ↦ P.funcOp_nonneg hf x, fun _ hμ ↦ P.chargeOp_nonneg hμ⟩

/-- Iterative Markov sequence `μ_n = A^n μ_0` generated by a kernel `P` from `μ_0`. -/
def markovSeq (P : FinitelyAdditiveSubMarkovKernel X) (μ₀ : BoundedCharge X) (n : ℕ) :
    BoundedCharge X :=
  (P.chargeOp ^ n) μ₀

@[simp] theorem markovSeq_zero (P : FinitelyAdditiveSubMarkovKernel X) (μ₀ : BoundedCharge X) :
    markovSeq P μ₀ 0 = μ₀ := by
  rw [markovSeq, pow_zero, one_apply_eq_self]

@[simp] theorem markovSeq_succ (P : FinitelyAdditiveSubMarkovKernel X) (μ₀ : BoundedCharge X)
    (n : ℕ) : markovSeq P μ₀ (n + 1) = P.chargeOp (markovSeq P μ₀ n) := by
  rw [markovSeq, markovSeq, pow_succ', ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]

theorem markovSeq_mem_Sba {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov)
    {μ₀ : BoundedCharge X} (hμ₀ : μ₀ ∈ Sba X) (n : ℕ) : markovSeq P μ₀ n ∈ Sba X := by
  induction n with
  | zero => simpa using hμ₀
  | succ n ih =>
    rw [markovSeq_succ]
    refine ⟨P.chargeOp_nonneg ih.1, ?_⟩
    rw [P.chargeOp_apply_univ_of_isMarkov hP, ih.2]

theorem markovSeq_mem_Sca {P : FinitelyAdditiveSubMarkovKernel X} (hPca : P.IsCountablyAdditive)
    (hPm : P.IsMarkov) {μ₀ : BoundedCharge X} (hμ₀ : μ₀ ∈ Sca X) (n : ℕ) :
    markovSeq P μ₀ n ∈ Sca X := by
  induction n with
  | zero => simpa using hμ₀
  | succ n ih =>
    rw [markovSeq_succ]
    refine ⟨P.chargeOp_nonneg ih.1, P.isCountablyAdditive_chargeOp hPca ih.2.1, ?_⟩
    rw [P.chargeOp_apply_univ_of_isMarkov hPm, ih.2.2]

/-- A nonnegative bounded charge `μ` is invariant for `P` if `P.chargeOp μ = μ`. -/
def IsInvariant (P : FinitelyAdditiveSubMarkovKernel X) (μ : BoundedCharge X) : Prop :=
  0 ≤ μ ∧ P.chargeOp μ = μ

/-- An invariant countably additive probability charge (`μ ∈ S_{ca}` with `A μ = μ`) is a
stationary distribution of `P`. -/
def IsStationaryDistribution (P : FinitelyAdditiveSubMarkovKernel X) (μ : BoundedCharge X) :
    Prop :=
  μ ∈ Sca X ∧ P.chargeOp μ = μ

@[simp] theorem mem_isStationaryDistribution {P : FinitelyAdditiveSubMarkovKernel X}
    {μ : BoundedCharge X} :
    IsStationaryDistribution P μ ↔
      0 ≤ μ ∧ μ.IsCountablyAdditive ∧ μ Set.univ = 1 ∧ P.chargeOp μ = μ := by
  simp only [IsStationaryDistribution, mem_Sca, and_assoc]

/-- `Δ_{ba}`: nonzero invariant charges in `V_{ba}`. -/
def DeltaBa (P : FinitelyAdditiveSubMarkovKernel X) : Set (BoundedCharge X) :=
  {μ ∈ Vba X | μ ≠ 0 ∧ P.chargeOp μ = μ}

/-- `Δ_{ca}`: nonzero countably additive invariant charges in `V_{ca}`. -/
def DeltaCa (P : FinitelyAdditiveSubMarkovKernel X) : Set (BoundedCharge X) :=
  {μ ∈ Vca X | μ ≠ 0 ∧ P.chargeOp μ = μ}

/-- `Δ_{pfa}`: nonzero purely finitely additive invariant charges in `V_{pfa}`. -/
def DeltaPfa (P : FinitelyAdditiveSubMarkovKernel X) : Set (BoundedCharge X) :=
  {μ ∈ Vpfa X | μ ≠ 0 ∧ P.chargeOp μ = μ}

@[simp] theorem mem_DeltaBa {P : FinitelyAdditiveSubMarkovKernel X} {μ : BoundedCharge X} :
    μ ∈ DeltaBa P ↔ μ ∈ Vba X ∧ μ ≠ 0 ∧ P.chargeOp μ = μ := Iff.rfl

@[simp] theorem mem_DeltaCa {P : FinitelyAdditiveSubMarkovKernel X} {μ : BoundedCharge X} :
    μ ∈ DeltaCa P ↔ μ ∈ Vca X ∧ μ ≠ 0 ∧ P.chargeOp μ = μ := Iff.rfl

@[simp] theorem mem_DeltaPfa {P : FinitelyAdditiveSubMarkovKernel X} {μ : BoundedCharge X} :
    μ ∈ DeltaPfa P ↔ μ ∈ Vpfa X ∧ μ ≠ 0 ∧ P.chargeOp μ = μ := Iff.rfl

theorem DeltaCa.subset_DeltaBa {P : FinitelyAdditiveSubMarkovKernel X} :
    DeltaCa P ⊆ DeltaBa P :=
  fun _ h ↦ ⟨Vca.subset_Vba h.1, h.2⟩

theorem DeltaPfa.subset_DeltaBa {P : FinitelyAdditiveSubMarkovKernel X} :
    DeltaPfa P ⊆ DeltaBa P :=
  fun _ h ↦ ⟨Vpfa.subset_Vba h.1, h.2⟩

/-- For a countably additive kernel `P`, `A = P.chargeOp` preserves `ca(X, Σ)`. -/
theorem chargeOp_ca_mem_ca {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsCountablyAdditive)
    {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) : (P.chargeOp μ).IsCountablyAdditive :=
  P.isCountablyAdditive_chargeOp hP hμ

/-- Even for a countably additive Markov kernel on `(ℕ, ⊤)`, `A[ba] ⊈ ca`. -/
theorem exists_chargeOp_ba_not_ca :
    let P := FinitelyAdditiveSubMarkovKernel.diracKernel ℕ
    P.IsCountablyAdditive ∧ P.IsMarkov ∧
      ∃ μ ∈ Sba ℕ, ¬ (P.chargeOp μ).IsCountablyAdditive := by
  refine ⟨FinitelyAdditiveSubMarkovKernel.diracKernel_isCountablyAdditive,
    FinitelyAdditiveSubMarkovKernel.diracKernel_isMarkov,
    BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ),
    ⟨BoundedCharge.ofUltrafilter_nonneg _, BoundedCharge.ofUltrafilter_univ _⟩, ?_⟩
  rw [FinitelyAdditiveSubMarkovKernel.chargeOp_diracKernel, ContinuousLinearMap.id_apply]
  exact BoundedCharge.not_isCountablyAdditive_ofUltrafilter_hyperfilter_nat

/-- For a general finitely additive Markov kernel on `(ℕ, ⊤)`, even `A[ca] ⊈ ca` fails. -/
theorem exists_finitelyAdditive_chargeOp_ca_not_ca :
    ∃ (P : FinitelyAdditiveSubMarkovKernel ℕ), P.IsMarkov ∧
      ∃ μ ∈ Sca ℕ, ¬ (P.chargeOp μ).IsCountablyAdditive := by
  let η : BoundedCharge ℕ := BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ)
  let P : FinitelyAdditiveSubMarkovKernel ℕ :=
    { toFun := fun _ ↦ η
      nonneg' := fun _ ↦ BoundedCharge.ofUltrafilter_nonneg _
      apply_univ_le_one' := fun _ ↦ (BoundedCharge.ofUltrafilter_univ _).le
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  have hPm : P.IsMarkov := (FinitelyAdditiveSubMarkovKernel.isMarkov_def P).2 fun _ ↦
    BoundedCharge.ofUltrafilter_univ (Filter.hyperfilter ℕ)
  refine ⟨P, hPm, BoundedCharge.dirac 0,
    ⟨BoundedCharge.dirac_nonneg 0, BoundedCharge.isCountablyAdditive_dirac 0,
      BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.univ (Set.mem_univ 0)⟩, ?_⟩
  rw [P.chargeOp_dirac]
  exact BoundedCharge.not_isCountablyAdditive_ofUltrafilter_hyperfilter_nat

/-- **Šidák existence (1962)** for any Markov kernel: `Δ_{ba} ≠ ∅`, witnessed in `S_{ba}`. -/
theorem sidak_deltaBa_nonempty [Nonempty X] {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsMarkov) : (DeltaBa P).Nonempty ∧ ∃ μ ∈ Sba X, P.chargeOp μ = μ := by
  obtain ⟨μ, hμ0, hμ1, hμinv⟩ := P.exists_invariant_prob_charge hP
  have hne : μ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun τ : BoundedCharge X ↦ τ Set.univ) h0
    rw [hμ1, zero_apply] at h1
    norm_num at h1
  exact ⟨⟨μ, ⟨hμ0, hμ1.le⟩, hne, hμinv⟩, ⟨μ, ⟨hμ0, hμ1⟩, hμinv⟩⟩

/-- **Šidák invariance splitting (1962)**: for a countably additive Markov kernel, every invariant
nonnegative charge splits into individually invariant `ca` and `pfa` components. -/
theorem sidak_invariant_splitting {P : FinitelyAdditiveSubMarkovKernel X}
    (hPca : P.IsCountablyAdditive) (hPm : P.IsMarkov) {μ : BoundedCharge X}
    (hinv : IsInvariant P μ) :
    P.chargeOp μ.caPart = μ.caPart ∧ P.chargeOp μ.pfaPart = μ.pfaPart :=
  P.sidak_invariant_splitting hPca hPm hinv.1 hinv.2

/-- Symmetric simple random walk on `(ℤ, ⊤)`: `P x = (1/2) δ_{x - 1} + (1/2) δ_{x + 1}`. -/
def symWalkInt : FinitelyAdditiveSubMarkovKernel ℤ where
  toFun x := ((1 / 2 : ℝ) • BoundedCharge.dirac (x - 1)) +
    ((1 / 2 : ℝ) • BoundedCharge.dirac (x + 1))
  nonneg' x := add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg _))
    (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg _))
  apply_univ_le_one' x := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _),
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _)]
    norm_num
  measurable_apply' _ _ := Measurable.of_discrete

private lemma symWalkInt_apply (x : ℤ) :
    symWalkInt x = ((1 / 2 : ℝ) • BoundedCharge.dirac (x - 1)) +
      ((1 / 2 : ℝ) • BoundedCharge.dirac (x + 1)) :=
  rfl

theorem symWalkInt_isMarkov : symWalkInt.IsMarkov :=
  (FinitelyAdditiveSubMarkovKernel.isMarkov_def symWalkInt).2 fun x ↦ by
    rw [symWalkInt_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _),
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _)]
    norm_num

theorem symWalkInt_isCountablyAdditive : symWalkInt.IsCountablyAdditive :=
  (FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_def symWalkInt).2 fun x ↦ by
    rw [symWalkInt_apply]
    exact (BoundedCharge.isCountablyAdditive_dirac (x - 1)).smul.add
      (BoundedCharge.isCountablyAdditive_dirac (x + 1)).smul

private lemma symWalkInt_chargeOp_singleton (μ : BoundedCharge ℤ) (k : ℤ) :
    symWalkInt.chargeOp μ {k} = (1 / 2 : ℝ) * μ {k + 1} + (1 / 2 : ℝ) * μ {k - 1} := by
  rw [symWalkInt.chargeOp_apply μ MeasurableSet.of_discrete]
  have hfn : symWalkInt.toBoundedBorelMap {k} MeasurableSet.of_discrete =
      (1 / 2 : ℝ) • BoundedBorelMap.indicator {k + 1} MeasurableSet.of_discrete +
        (1 / 2 : ℝ) • BoundedBorelMap.indicator {k - 1} MeasurableSet.of_discrete := by
    ext x
    rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.add_apply,
      BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedBorelMap.indicator_apply, BoundedBorelMap.indicator_apply, symWalkInt_apply,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply _ MeasurableSet.of_discrete,
      BoundedCharge.dirac_apply _ MeasurableSet.of_discrete]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    split_ifs <;> (try omega) <;> linarith
  rw [hfn, BoundedCharge.integral_add, BoundedCharge.integral_smul, BoundedCharge.integral_smul,
    BoundedCharge.integral_indicator, BoundedCharge.integral_indicator]

/-- The symmetric random walk on `ℤ` has no nonzero countably additive invariant measure
(`Δ_{ca} = ∅`), while `Δ_{ba} ≠ ∅` by Šidák's theorem. -/
theorem symWalkInt_deltaCa_empty_and_deltaBa_nonempty :
    DeltaCa symWalkInt = ∅ ∧ (DeltaBa symWalkInt).Nonempty := by
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ ?_,
    (sidak_deltaBa_nonempty symWalkInt_isMarkov).1⟩
  rcases hμ with ⟨⟨hμ0, hμca, _⟩, hμne, hμinv⟩
  let D : Set ℤ := {x : ℤ | 0 < μ {x}}
  obtain ⟨hD_ne, _, _, _, _, hsum_univ, _⟩ :=
    BoundedCharge.exists_countable_atomic_support_of_isUlamNonmeasurable
      isUlamNonmeasurable_int hμ0 hμca hμne
  have hharm : ∀ k : ℤ, μ {k} = (1 / 2 : ℝ) * μ {k + 1} + (1 / 2 : ℝ) * μ {k - 1} := fun k ↦ by
    have heq := congrArg (fun τ : BoundedCharge ℤ ↦ τ {k}) hμinv
    rw [symWalkInt_chargeOp_singleton] at heq
    exact heq.symm
  have hsumm : Summable fun k : ℤ ↦ μ {k} := by
    have hsumD : Summable ((fun k : ℤ ↦ μ {k}) ∘ Subtype.val : D → ℝ) := hsum_univ.summable
    refine (summable_subtype_iff_indicator.1 hsumD).congr fun k ↦ ?_
    by_cases hk : k ∈ D
    · simp [hk]
    · have hk0 : μ {k} = 0 := le_antisymm
        (not_lt.1 fun hpos ↦ hk (by simpa [D] using hpos))
        (BoundedCharge.nonneg_apply hμ0 {k})
      simp [hk, hk0]
  have hconst_pos : ∀ k₀ : ℤ, 0 < μ {k₀} → False := fun k₀ hk₀ ↦ by
    have hfin : Set.Finite {k : ℤ | μ {k₀} / 2 ≤ μ {k}} := by
      have hev : ∀ᶠ k in Filter.cofinite, μ {k} < μ {k₀} / 2 :=
        hsumm.tendsto_cofinite_zero.eventually (eventually_lt_nhds (half_pos hk₀))
      have hsub : {k : ℤ | μ {k₀} / 2 ≤ μ {k}} ⊆ {k : ℤ | ¬ (μ {k} < μ {k₀} / 2)} :=
        fun k hk hlt ↦ by rw [Set.mem_ofPred_eq] at hk; exact not_lt_of_ge hk hlt
      exact (Filter.eventually_cofinite.1 hev).subset hsub
    have hne : {k : ℤ | μ {k₀} / 2 ≤ μ {k}}.Nonempty := ⟨k₀, by dsimp; linarith⟩
    let S := hfin.toFinset
    have hSne : S.Nonempty := by simpa [S] using hne
    obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S (fun k ↦ μ {k}) hSne
    have hmax_all : ∀ k : ℤ, μ {k} ≤ μ {m} := fun k ↦ by
      by_cases hkS : k ∈ S
      · exact hmmax k hkS
      · have hlt : μ {k} < μ {k₀} / 2 := by simpa [S] using hkS
        have hmge : μ {k₀} / 2 ≤ μ {m} := by simpa [S] using hmS
        linarith
    have hstep (k : ℤ) : μ {k} = μ {m} → μ {k + 1} = μ {m} := fun hk ↦ by
      have hk_eq := hharm k
      rw [hk] at hk_eq
      linarith [hmax_all (k + 1), hmax_all (k - 1)]
    have hnat (n : ℕ) : μ {(m + n : ℤ)} = μ {m} := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact hstep (m + n) ih
    have hm_pos : 0 < μ {m} := lt_of_lt_of_le (half_pos hk₀) (by simpa [S] using hmS)
    have hinj : Function.Injective fun n : ℕ ↦ (m + n : ℤ) :=
      fun _ _ hab ↦ Int.ofNat.inj (add_left_cancel hab)
    have hlim_m : Filter.Tendsto (fun n : ℕ ↦ μ {(m + n : ℤ)}) Filter.atTop (nhds 0) :=
      hsumm.tendsto_cofinite_zero.comp
        (hinj.tendsto_cofinite.mono_left (Nat.cofinite_eq_atTop ▸ le_rfl))
    have hlim_c : Filter.Tendsto (fun n : ℕ ↦ μ {(m + n : ℤ)}) Filter.atTop (nhds (μ {m})) := by
      simp_rw [hnat]; exact tendsto_const_nhds
    have h0 := tendsto_nhds_unique hlim_c hlim_m
    linarith
  obtain ⟨k₀, hk₀⟩ := hD_ne
  exact hconst_pos k₀ (by simpa [D] using hk₀)

/-- Finitely additive Markov chain transition function: since `P x` is already a bounded
finitely additive charge in `ba(X, Σ)` for every `x ∈ X` (condition `(3')`), `P` is a finitely
additive Markov kernel iff `0 ≤ P x E ≤ 1`, `x ↦ P x E` is measurable for `E ∈ Σ`, and
`P x Set.univ = 1`. -/
theorem definition_2_4_finitely_additive_markov_kernel (P : FinitelyAdditiveSubMarkovKernel X) :
    P.IsMarkov ↔
      (∀ x E, 0 ≤ P x E ∧ P x E ≤ 1) ∧
        (∀ E, MeasurableSet E → Measurable fun x ↦ P x E) ∧
        (∀ x, P x Set.univ = 1) := by
  rw [P.isMarkov_def]
  exact ⟨fun hm ↦ ⟨fun x E ↦ ⟨P.apply_nonneg x E, P.apply_le_one x E⟩,
      fun _ hE ↦ P.measurable_apply hE, hm⟩,
    fun ⟨_, _, hm⟩ ↦ hm⟩

/-- Sub-Markov and Markov kernels across `ba`, `ca`, and `pfa`: a sub-Markov kernel `P` satisfies
`P x ∈ V_{ba}` for all `x`, and is Markov (`ba`), sub-Markov/Markov `ca`, or sub-Markov/Markov
`pfa` iff `P x` belongs pointwise to `S_{ba}`, `V_{ca}`, `S_{ca}`, `V_{pfa}`, or `S_{pfa}`
respectively. -/
theorem definition_2_5_submarkov_and_markov_kernels (P : FinitelyAdditiveSubMarkovKernel X) :
    (∀ x, P x ∈ Vba X) ∧
      (P.IsMarkov ↔ ∀ x, P x ∈ Sba X) ∧
      (P.IsCountablyAdditive ↔ ∀ x, P x ∈ Vca X) ∧
      (P.IsCountablyAdditive ∧ P.IsMarkov ↔ ∀ x, P x ∈ Sca X) ∧
      (P.IsPurelyFinitelyAdditive ↔ ∀ x, P x ∈ Vpfa X) ∧
      (P.IsPurelyFinitelyAdditive ∧ P.IsMarkov ↔ ∀ x, P x ∈ Spfa X) := by
  rw [P.isMarkov_def, P.isCountablyAdditive_def, P.isPurelyFinitelyAdditive_def]
  refine ⟨fun x ↦ ⟨P.nonneg x, P.apply_univ_le_one x⟩,
    ⟨fun hm x ↦ ⟨P.nonneg x, hm x⟩, fun h x ↦ (h x).2⟩,
    ⟨fun hca x ↦ ⟨P.nonneg x, hca x, P.apply_univ_le_one x⟩, fun h x ↦ (h x).2.1⟩,
    ⟨fun ⟨hca, hm⟩ x ↦ ⟨P.nonneg x, hca x, hm x⟩, fun h ↦ ⟨fun x ↦ (h x).2.1, fun x ↦ (h x).2.2⟩⟩,
    ⟨fun hpfa x ↦ ⟨P.nonneg x, hpfa x, P.apply_univ_le_one x⟩, fun h x ↦ (h x).2.1⟩,
    ⟨fun ⟨hpfa, hm⟩ x ↦ ⟨P.nonneg x, hpfa x, hm x⟩, fun h ↦ ⟨fun x ↦ (h x).2.1, fun x ↦ (h x).2.2⟩⟩⟩

/-- On any measurable space `(X, Σ)`, any Markov kernel `P` splits pointwise as
`P x = (P x).caPart + (P x).pfaPart` with unique countably additive and purely finitely additive
components summing to `1` on `Set.univ`. -/
theorem proposition_2_1_pointwise_kernel_splitting
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov) (x : X) :
    (P x).caPart + (P x).pfaPart = P x ∧
      (P x).caPart.IsCountablyAdditive ∧ (P x).pfaPart.IsPurelyFinitelyAdditive ∧
      (P x).caPart Set.univ + (P x).pfaPart Set.univ = 1 ∧
      ∀ μ₁ μ₂ : BoundedCharge X,
        μ₁ + μ₂ = P x → μ₁.IsCountablyAdditive → μ₂.IsPurelyFinitelyAdditive →
          μ₁ = (P x).caPart ∧ μ₂ = (P x).pfaPart := by
  refine ⟨BoundedCharge.caPart_add_pfaPart (P x),
    BoundedCharge.isCountablyAdditive_caPart (P x),
    BoundedCharge.isPurelyFinitelyAdditive_pfaPart (P x), ?_,
    fun _ _ hsum h₁ h₂ ↦ BoundedCharge.eq_caPart_and_pfaPart hsum h₁ h₂⟩
  rw [← add_apply, BoundedCharge.caPart_add_pfaPart, hP.apply_univ x]

end MarkovKernelsAndInvariance

end Papers.arxiv_2105_10418

end
