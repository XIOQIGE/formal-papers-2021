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
public import Papers.arxiv_2105_10418.SpacesAndOperators

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Markov Kernels on Discrete Spaces and Yosida–Hewitt Kernel Splitting (Section 3)

Formalizes Section 3 of A. I. Zhdanok and A. K. Khuruma, *Decompositions of finitely additive
Markov chains and invariant measures in discrete space* (`arXiv:2105.10418v2`, compiled source
`zai_hak_arXiv_5_v2.tex`).

## Main declarations

- `Papers.arxiv_2105_10418.definition_3_1_discrete_clopen`,
  `definition_3_1_discrete_borel`, `IsAtom`, `IsAtomicCharge`, `pfa_not_isAtom`,
  `IsAtomicCharge.exists_dirac_series`, `MeasureTheory.IsUlamNonmeasurable`: discrete clopen
  sets, discrete Borel σ-algebra, atomic charges, Dirac series expansion, atomlessness of purely
  finitely additive charges, and Ulam-nonmeasurable spaces.
- `Papers.arxiv_2105_10418.theorem_3_1_ulam_aleph_one`, `theorem_3_1_ulam_continuum_of_CH`,
  `definition_3_3_discrete_space`, `comment_3_1_extended_ulam`: Ulam nonmeasurability up to `ℵ₁`,
  for `𝔠` under `Cardinal.ContinuumHypothesis`, arbitrary discrete spaces, and `ℵ_n` and `ℵ_ω`.
- `Papers.arxiv_2105_10418.theorem_3_2_atomic_measure`, `theorem_3_2_isAtomicCharge`,
  `countable_isAtomicCharge`, `theorem_3_3_pfa_iff_singleton_zero`,
  `theorem_3_4_ca_kernel_atomic`, `corollary_3_1_pfa_at_point_iff`,
  `corollary_3_2_pow_singleton_zero`, `theorem_3_5_pfa_chargeOp_mem_pfa`,
  `theorem_3_5_pfa_chargeOp_ca_and_pfa`, `proposition_3_1_discrete_kernel_splitting`,
  `corollary_3_3_superpositions`: pure atomicity, singleton-vanishing characterization, discrete
  kernel splitting with uniqueness, and operator range/superposition inclusions.
- `Papers.arxiv_2105_10418.etaNearZero`, `example_3_1_lebesgue_borel_kernel`,
  `example_3_2_pfa_kernel`, `example_3_3_pow_two_zero_not_pfa`,
  `comment_3_2_noncommuting_caPart_pfaPart`: constructive near-zero charge on `([0, 1], ⊤)`,
  counterexamples, and non-commutativity of `A_{ca}` and `A_{pfa}`.

## Source correspondence

- `Definition 3.1` (`zai_hak_arXiv_5_v2.tex:325-336`): `definition_3_1_discrete_clopen`,
  `definition_3_1_discrete_borel`.
- `Definition 3.2` (lines 345–361): `IsAtom`, `IsAtomicCharge`,
  `IsAtomicCharge.exists_dirac_series`, `pfa_not_isAtom`, `countable_isAtomicCharge`,
  `theorem_3_2_isAtomicCharge`.
- `Theorem 3.1` (lines 371–378): `theorem_3_1_ulam_aleph_one`,
  `theorem_3_1_ulam_continuum_of_CH`.
- `Comment 3.1` and `Definition 3.3` (lines 380–386): `comment_3_1_extended_ulam`,
  `definition_3_3_discrete_space`, `MeasureTheory.IsUlamNonmeasurable`.
- `Theorem 3.2` (lines 390–392): `theorem_3_2_atomic_measure`, `theorem_3_2_isAtomicCharge`.
- `Theorem 3.3` (lines 433–435): `theorem_3_3_pfa_iff_singleton_zero`.
- `Theorem 3.4` (lines 441–445): `theorem_3_4_ca_kernel_atomic`.
- `Corollary 3.1` (lines 447–449): `corollary_3_1_pfa_at_point_iff`,
  `isPurelyFinitelyAdditive_kernel_iff`.
- `Example 3.1`–`3.3` and `Corollary 3.2` (lines 457–481): `example_3_1_lebesgue_borel_kernel`,
  `etaNearZero`, `example_3_2_pfa_kernel`, `corollary_3_2_pow_singleton_zero`,
  `example_3_3_pow_two_zero_not_pfa`.
- `Theorem 3.5` (lines 492–494): `theorem_3_5_pfa_chargeOp_mem_pfa`,
  `theorem_3_5_pfa_chargeOp_ca_and_pfa`.
- `Proposition 3.1` (lines 527–537): `proposition_3_1_discrete_kernel_splitting`.
- `Corollary 3.3` (lines 575–582): `corollary_3_3_superpositions`.
- `Comment 3.2` (lines 584–586): `comment_3_2_noncommuting_caPart_pfaPart`.

## Formalization Notes

None in Section 3. (The missing closing parenthesis in `\eta(\{y\} = 0` at line 479 of
`zai_hak_arXiv_5_v2.tex` is a pure typographical omission.)
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10418

open Filter MeasureTheory PaperLib PaperLib.MeasureTheory Set
open scoped Cardinal Topology

section DiscreteAndUlam

/-- In a discrete topological space `X`, every subset `s : Set X` is clopen (both open and
closed). -/
theorem definition_3_1_discrete_clopen (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    (s : Set X) : IsClopen s :=
  isClopen_discrete s

/-- In a discrete topological space `X`, the Borel σ-algebra coincides with the discrete
σ-algebra `⊤`. -/
theorem definition_3_1_discrete_borel (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    borel X = ⊤ :=
  borel_eq_top_of_discrete

/-- Every set of cardinality at most `ℵ₁` is Ulam-nonmeasurable under standard Lean axioms. -/
theorem theorem_3_1_ulam_aleph_one {X : Type*} (hcard : #X ≤ Cardinal.aleph 1) :
    IsUlamNonmeasurable X :=
  isUlamNonmeasurable_of_card_le_aleph_one hcard

/-- Under `Cardinal.ContinuumHypothesis`, every set of cardinality at most the continuum `𝔠` is
Ulam-nonmeasurable. -/
theorem theorem_3_1_ulam_continuum_of_CH (hCH : Cardinal.ContinuumHypothesis) {X : Type*}
    (hcard : #X ≤ 𝔠) : IsUlamNonmeasurable X :=
  isUlamNonmeasurable_of_card_le_continuum_of_CH hCH hcard

/-- An arbitrary discrete measurable space `(X, Σ_d)` has every subset measurable (`Σ_d = 2^X`)
and is Ulam-nonmeasurable iff every finite countably additive measure on `(X, Σ_d)` vanishing on
all singletons is identically zero. -/
theorem definition_3_3_discrete_space (X : Type*) [MeasurableSpace X]
    [DiscreteMeasurableSpace X] :
    (∀ s : Set X, MeasurableSet s) ∧
      (IsUlamNonmeasurable X ↔
        ∀ μ : Measure X, IsFiniteMeasure μ → (∀ x : X, μ {x} = 0) → μ = 0) := by
  obtain rfl : ‹MeasurableSpace X› = ⊤ := MeasurableSpace.ext fun _ ↦
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun _ ↦ MeasurableSet.of_discrete⟩
  exact ⟨fun _ ↦ MeasurableSpace.measurableSet_top, MeasureTheory.isUlamNonmeasurable_iff⟩

/-- Every cardinal `ℵ_n` (`n : ℕ`) and `ℵ_ω` is not real-valued measurable in Lean with standard
axioms, and under `Cardinal.ContinuumHypothesis`, Ulam nonmeasurability of `X` is equivalent to
no cardinal `κ ≤ #X` being measurable (`Cardinal.IsMeasurable`). -/
theorem comment_3_1_extended_ulam (n : ℕ) :
    ¬ Cardinal.IsRealValuedMeasurable (Cardinal.aleph (n : Ordinal)) ∧
      ¬ Cardinal.IsRealValuedMeasurable (Cardinal.aleph Ordinal.omega0) ∧
      (Cardinal.ContinuumHypothesis → ∀ {X : Type*},
        IsUlamNonmeasurable X ↔ ∀ κ ≤ #X, ¬ Cardinal.IsMeasurable κ) :=
  ⟨Cardinal.not_isRealValuedMeasurable_aleph_nat n,
    Cardinal.not_isRealValuedMeasurable_aleph_omega0,
    fun hCH X ↦ isUlamNonmeasurable_iff_forall_le_not_isMeasurable_of_CH hCH X⟩

end DiscreteAndUlam

section AtomsAndAtomicCharges

variable {X : Type*} [MeasurableSpace X]

/-- An element `x : X` is an atom of a bounded charge `μ` if `μ {x} ≠ 0`. -/
def IsAtom (μ : BoundedCharge X) (x : X) : Prop :=
  μ {x} ≠ 0

@[simp] theorem isAtom_iff (μ : BoundedCharge X) (x : X) : IsAtom μ x ↔ μ {x} ≠ 0 := Iff.rfl

/-- A nonnegative bounded charge `μ` on `(X, Σ)` is atomic (discrete) if it has a measurable
countable support `D` consisting of atoms (`IsAtom μ x` for all `x ∈ D`) such that
`μ D = μ Set.univ` and `HasSum (fun x : D ↦ μ {x.1}) (μ Set.univ)`. -/
def IsAtomicCharge (μ : BoundedCharge X) : Prop :=
  0 ≤ μ ∧ ∃ D : Set X, MeasurableSet D ∧ D.Countable ∧ (∀ x ∈ D, IsAtom μ x) ∧
    μ D = μ Set.univ ∧ HasSum (fun x : D ↦ μ {x.1}) (μ Set.univ)

theorem isAtomicCharge_iff (μ : BoundedCharge X) :
    IsAtomicCharge μ ↔
      0 ≤ μ ∧ ∃ D : Set X, MeasurableSet D ∧ D.Countable ∧ (∀ x ∈ D, IsAtom μ x) ∧
        μ D = μ Set.univ ∧ HasSum (fun x : D ↦ μ {x.1}) (μ Set.univ) :=
  Iff.rfl

/-- Every purely finitely additive bounded charge on a measurable space with measurable singletons
has no atoms (`μ {x} = 0` for all `x`). -/
theorem pfa_not_isAtom [MeasurableSingletonClass X] {μ : BoundedCharge X}
    (hpfa : μ.IsPurelyFinitelyAdditive) (x : X) : ¬ IsAtom μ x := by
  rw [isAtom_iff, not_not]
  exact pfa_apply_singleton_eq_zero hpfa x

/-- Every atomic bounded charge `μ ≥ 0` on a nonempty measurable space with measurable singletons
admits a countable Dirac series representation `μ(E) = ∑' n, α_n δ_{x_n}(E)` with `α_n ≥ 0` and
`∑' n, α_n = μ(X)`. -/
theorem IsAtomicCharge.exists_dirac_series [MeasurableSingletonClass X] [Nonempty X]
    {μ : BoundedCharge X} (hμ : IsAtomicCharge μ) :
    ∃ (x : ℕ → X) (α : ℕ → ℝ), (∀ n, 0 ≤ α n) ∧ HasSum α (μ Set.univ) ∧
      ∀ s : Set X, MeasurableSet s →
        HasSum (fun n ↦ α n * BoundedCharge.dirac (x n) s) (μ s) := by
  classical
  obtain ⟨hμ0, D, _, hD_cnt, _, _, hf_sum⟩ := (isAtomicCharge_iff μ).1 hμ
  let f : D → ℝ := fun d ↦ μ {d.1}
  let ind : Set X → D → ℝ := fun t d ↦ if d.1 ∈ t then μ {d.1} else 0
  have hf_nonneg : ∀ d : D, 0 ≤ f d := fun d ↦ BoundedCharge.nonneg_apply hμ0 {d.1}
  have hf_summable : Summable f := hf_sum.summable
  have hfin_le (t : Set X) (ht : MeasurableSet t) (F : Finset D) :
      (∑ d ∈ F, ind t d) ≤ μ t := by
    let Ft : Finset D := F.filter fun d : D ↦ d.1 ∈ t
    have hsum_eq : (∑ d ∈ F, ind t d) = ∑ d ∈ Ft, μ {d.1} := by
      rw [← Finset.sum_filter]
    have hmeas : MeasurableSet (⋃ d ∈ Ft, ({d.1} : Set X)) :=
      Finset.measurableSet_biUnion Ft fun d _ ↦ measurableSet_singleton d.1
    have hdisj : (Ft : Set D).PairwiseDisjoint fun d : D ↦ ({d.1} : Set X) :=
      fun d₁ _ d₂ _ hne ↦ Set.disjoint_singleton.2 (Subtype.coe_ne_coe.mpr hne)
    have hsub : (⋃ d ∈ Ft, ({d.1} : Set X)) ⊆ t :=
      Set.iUnion₂_subset fun d hd y hy ↦ (Set.mem_singleton_iff.1 hy) ▸ (Finset.mem_filter.1 hd).2
    rw [hsum_eq, ← μ.apply_biUnion_finset Ft (fun d _ ↦ measurableSet_singleton d.1) hdisj]
    exact BoundedCharge.mono_of_nonneg hμ0 hmeas ht hsub
  have hind_nonneg (t : Set X) (d : D) : 0 ≤ ind t d := by
    dsimp only [ind]; split_ifs
    · exact hf_nonneg d
    · exact le_rfl
  have hind_le (t : Set X) (d : D) : ind t d ≤ f d := by
    dsimp only [ind, f]; split_ifs
    · exact le_rfl
    · exact hf_nonneg d
  have hD_sum (s : Set X) (hs : MeasurableSet s) :
      HasSum (ind s) (μ s) := by
    have hg_sum : Summable (ind s) :=
      Summable.of_nonneg_of_le (hind_nonneg s) (hind_le s) hf_summable
    have hh_sum : Summable (ind sᶜ) :=
      Summable.of_nonneg_of_le (hind_nonneg sᶜ) (hind_le sᶜ) hf_summable
    have hg_tsum : ∑' d : D, ind s d ≤ μ s := hg_sum.tsum_le_of_sum_le (hfin_le s hs)
    have hh_tsum : ∑' d : D, ind sᶜ d ≤ μ sᶜ := hh_sum.tsum_le_of_sum_le (hfin_le sᶜ hs.compl)
    have hadd_fun : (fun d : D ↦ ind s d + ind sᶜ d) = f := by
      ext d
      dsimp only [ind, f]
      by_cases hds : d.1 ∈ s <;> simp [hds]
    have htsum_add : (∑' d : D, ind s d) + (∑' d : D, ind sᶜ d) = μ s + μ sᶜ := by
      rw [← hg_sum.tsum_add hh_sum, hadd_fun, hf_sum.tsum_eq,
        ← μ.apply_union hs hs.compl disjoint_compl_right, Set.union_compl_self]
    have htsum_eq : ∑' d : D, ind s d = μ s := by linarith
    exact htsum_eq ▸ hg_sum.hasSum
  have : Countable D := hD_cnt.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat D
  let x : ℕ → X := fun n ↦
    if h : n ∈ Set.range e then (Classical.choose h).1 else Classical.arbitrary X
  let α : ℕ → ℝ := fun n ↦
    if h : n ∈ Set.range e then μ {(Classical.choose h).1} else 0
  have hα_nonneg : ∀ n, 0 ≤ α n := fun n ↦ by
    dsimp only [α]
    split_ifs
    · exact BoundedCharge.nonneg_apply hμ0 _
    · exact le_rfl
  have hsum_nat (s : Set X) (hs : MeasurableSet s) :
      HasSum (fun n ↦ α n * BoundedCharge.dirac (x n) s) (μ s) := by
    have hcomp : HasSum (fun d : D ↦ α (e d) * BoundedCharge.dirac (x (e d)) s) (μ s) := by
      refine (hD_sum s hs).congr_fun fun d ↦ ?_
      have hex : e d ∈ Set.range e := ⟨d, rfl⟩
      have hch : Classical.choose hex = d := he (Classical.choose_spec hex)
      simp only [ind, α, x, dite_eq_left_of_eq_true (eq_true hex), hch]
      by_cases hds : d.1 ∈ s <;> simp [hs, hds]
    refine (Function.Injective.hasSum_iff he ?_).1 hcomp
    intro n hn
    dsimp only [α]
    simp only [dite_eq_right_of_eq_false (eq_false hn), zero_mul]
  refine ⟨x, α, hα_nonneg, ?_, hsum_nat⟩
  have htot := hsum_nat Set.univ MeasurableSet.univ
  refine htot.congr_fun fun n ↦ ?_
  rw [BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _), mul_one]

end AtomsAndAtomicCharges

section DiscreteMeasuresAndKernels

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- On an Ulam-nonmeasurable discrete space `(X, Σ_d)`, every nonzero nonnegative countably
additive bounded charge `μ` has nonempty countable support `D = {x | 0 < μ {x}}`, full mass
`μ D = μ Set.univ`, `μ Dᶜ = 0`, unconditional sum `HasSum (fun x : D ↦ μ {x.1}) (μ Set.univ)`,
and an `ℕ`-indexed nonnegative Dirac expansion. -/
theorem theorem_3_2_atomic_measure (hX : IsUlamNonmeasurable X) {μ : BoundedCharge X}
    (hμ0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive) (hμ : μ ≠ 0) :
    let D : Set X := {x : X | 0 < μ {x}}
    D.Nonempty ∧ D.Countable ∧ (∀ x ∈ D, 0 < μ {x}) ∧
      μ D = μ Set.univ ∧ μ Dᶜ = 0 ∧
      HasSum (fun x : D ↦ μ {x.1}) (μ Set.univ) ∧
      (∀ s : Set X, HasSum (fun x : D ↦ s.indicator (fun y ↦ μ {y}) x.1) (μ s)) ∧
      ∃ (x : ℕ → X) (α : ℕ → ℝ),
        (∀ n, 0 ≤ α n) ∧ HasSum α (μ Set.univ) ∧
          ∀ s : Set X, HasSum (fun n ↦ α n * BoundedCharge.dirac (x n) s) (μ s) := by
  have hsup := BoundedCharge.exists_countable_atomic_support_of_isUlamNonmeasurable hX hμ0 hca hμ
  refine ⟨hsup.1, hsup.2.1, hsup.2.2.1, hsup.2.2.2.1, hsup.2.2.2.2.1, hsup.2.2.2.2.2.1,
    hsup.2.2.2.2.2.2, ?_⟩
  let D : Set X := {x : X | 0 < μ {x}}
  have : Nonempty D := hsup.1.to_subtype
  have : Countable D := hsup.2.1.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat D
  classical
  let x : ℕ → X := fun n ↦
    if h : n ∈ Set.range e then (Classical.choose h).1 else hsup.1.some
  let α : ℕ → ℝ := fun n ↦
    if h : n ∈ Set.range e then μ {(Classical.choose h).1} else 0
  have hα_nonneg : ∀ n, 0 ≤ α n := fun n ↦ by
    dsimp only [α]
    split_ifs
    · exact BoundedCharge.nonneg_apply hμ0 _
    · exact le_rfl
  have hsum_nat (s : Set X) :
      HasSum (fun n ↦ α n * BoundedCharge.dirac (x n) s) (μ s) := by
    have hD_s := hsup.2.2.2.2.2.2 s
    have hcomp : HasSum (fun d : D ↦ α (e d) * BoundedCharge.dirac (x (e d)) s) (μ s) := by
      refine hD_s.congr_fun fun d ↦ ?_
      have hex : e d ∈ Set.range e := ⟨d, rfl⟩
      have hch : Classical.choose hex = d := he (Classical.choose_spec hex)
      simp only [α, x, dite_eq_left_of_eq_true (eq_true hex), hch,
        BoundedCharge.dirac_apply _ MeasurableSet.of_discrete]
      by_cases hds : d.1 ∈ s <;> simp [hds]
    refine (Function.Injective.hasSum_iff he ?_).1 hcomp
    intro n hn
    dsimp only [α]
    simp only [dite_eq_right_of_eq_false (eq_false hn), zero_mul]
  refine ⟨x, α, hα_nonneg, ?_, hsum_nat⟩
  have htot := hsum_nat Set.univ
  refine htot.congr_fun fun n ↦ ?_
  rw [BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _), mul_one]

/-- On an Ulam-nonmeasurable discrete space `(X, Σ_d)`, every nonzero nonnegative countably
additive bounded charge `μ` is atomic (`IsAtomicCharge μ`). -/
theorem theorem_3_2_isAtomicCharge (hX : IsUlamNonmeasurable X) {μ : BoundedCharge X}
    (hμ0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive) (hμ : μ ≠ 0) : IsAtomicCharge μ := by
  have h := theorem_3_2_atomic_measure hX hμ0 hca hμ
  exact ⟨hμ0, {x : X | 0 < μ {x}}, MeasurableSet.of_discrete, h.2.1,
    fun x hx ↦ (h.2.2.1 x hx).ne', h.2.2.2.1, h.2.2.2.2.2.1⟩

/-- On a countable discrete measurable space `(X, Σ_d)`, every nonzero nonnegative countably
additive bounded charge `μ` is atomic (`IsAtomicCharge μ`). -/
theorem countable_isAtomicCharge [Countable X] {μ : BoundedCharge X}
    (hμ0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive) (hμ : μ ≠ 0) : IsAtomicCharge μ :=
  theorem_3_2_isAtomicCharge
    (theorem_3_1_ulam_aleph_one (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_aleph_one.le))
    hμ0 hca hμ

/-- On an Ulam-nonmeasurable discrete space `(X, Σ_d)`, a bounded charge `μ` (in particular any
nonnegative charge) is purely finitely additive if and only if `μ {x} = 0` for all `x : X`. -/
theorem theorem_3_3_pfa_iff_singleton_zero (hX : IsUlamNonmeasurable X)
    (μ : BoundedCharge X) : μ.IsPurelyFinitelyAdditive ↔ ∀ x : X, μ {x} = 0 :=
  BoundedCharge.isPurelyFinitelyAdditive_iff_forall_singleton_eq_zero hX μ

/-- For a countably additive sub-Markov kernel `P` on an Ulam-nonmeasurable discrete space
`(X, Σ_d)` with `0 < P x Set.univ` for all `x`, each transition charge `P x` is atomic with
nonempty countable support `D x = {y | 0 < P x {y}}`. -/
theorem theorem_3_4_ca_kernel_atomic (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hPca : P.IsCountablyAdditive)
    (hPpos : ∀ x : X, 0 < P x Set.univ) (x : X) :
    let D : Set X := {y : X | 0 < P x {y}}
    D.Nonempty ∧ D.Countable ∧ (∀ y ∈ D, 0 < P x {y}) ∧
      P x D = P x Set.univ ∧ P x Dᶜ = 0 ∧
      HasSum (fun y : D ↦ P x {y.1}) (P x Set.univ) := by
  have hne : P x ≠ 0 := fun h0 ↦ by
    have h1 := hPpos x
    rw [h0, zero_apply] at h1
    exact lt_irrefl 0 h1
  have hPca_x : (P x).IsCountablyAdditive :=
    (FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_def P).1 hPca x
  have hsup := BoundedCharge.exists_countable_atomic_support_of_isUlamNonmeasurable hX
    (P.nonneg x) hPca_x hne
  exact ⟨hsup.1, hsup.2.1, hsup.2.2.1, hsup.2.2.2.1, hsup.2.2.2.2.1, hsup.2.2.2.2.2.1⟩

/-- For a finitely additive sub-Markov kernel `P` on an Ulam-nonmeasurable discrete space
`(X, Σ_d)` and fixed `x₀ : X`, `P x₀` is purely finitely additive iff `P x₀ {y} = 0` for all
`y : X`. -/
theorem corollary_3_1_pfa_at_point_iff (hX : IsUlamNonmeasurable X)
    (P : FinitelyAdditiveSubMarkovKernel X) (x₀ : X) :
    (P x₀).IsPurelyFinitelyAdditive ↔ ∀ y : X, P x₀ {y} = 0 :=
  BoundedCharge.isPurelyFinitelyAdditive_iff_forall_singleton_eq_zero hX (P x₀)

/-- On an Ulam-nonmeasurable discrete space `(X, Σ_d)`, a finitely additive sub-Markov kernel `P`
is purely finitely additive iff `P x {y} = 0` for all `x, y : X`. -/
theorem isPurelyFinitelyAdditive_kernel_iff (hX : IsUlamNonmeasurable X)
    (P : FinitelyAdditiveSubMarkovKernel X) :
    P.IsPurelyFinitelyAdditive ↔ ∀ x y : X, P x {y} = 0 :=
  ⟨fun hP x y ↦ (corollary_3_1_pfa_at_point_iff hX P x).1
      ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).1 hP x) y,
    fun h ↦ (FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).2 fun x ↦
      (corollary_3_1_pfa_at_point_iff hX P x).2 (h x)⟩

/-- If `P` is a purely finitely additive sub-Markov kernel on an Ulam-nonmeasurable discrete space
`(X, Σ_d)`, then every `n`-step convolution kernel (`1 ≤ n`) satisfies `P.pow n x {y} = 0` for all
`x, y : X`. -/
theorem corollary_3_2_pow_singleton_zero (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsPurelyFinitelyAdditive) :
    ∀ n : ℕ, 1 ≤ n → ∀ x y : X, P.pow n x {y} = 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    intro x y
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [P.pow_one]
      exact (corollary_3_1_pfa_at_point_iff hX P x).1
        ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).1 hP x) y
    · rw [P.pow_succ_apply k x MeasurableSet.of_discrete]
      refine BoundedCharge.integral_eq_zero_of_eq_zero_on_univ fun z ↦ ?_
      rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply]
      exact ih hkpos z y

/-- If `P` is a purely finitely additive sub-Markov kernel on an Ulam-nonmeasurable discrete space
`(X, Σ_d)`, then `P.chargeOp` maps all of `BoundedCharge X` into purely finitely additive
charges. -/
theorem theorem_3_5_pfa_chargeOp_mem_pfa (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsPurelyFinitelyAdditive)
    (μ : BoundedCharge X) : (P.chargeOp μ).IsPurelyFinitelyAdditive := by
  rw [BoundedCharge.isPurelyFinitelyAdditive_iff_forall_singleton_eq_zero hX]
  intro y
  rw [P.chargeOp_apply μ MeasurableSet.of_discrete]
  refine BoundedCharge.integral_eq_zero_of_eq_zero_on_univ fun x ↦ ?_
  rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply]
  exact ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).1
    hP x).apply_singleton_eq_zero MeasurableSet.of_discrete

/-- If `P` is a purely finitely additive sub-Markov kernel on an Ulam-nonmeasurable discrete space
`(X, Σ_d)`, then `A = P.chargeOp` satisfies `A[ba(X, Σ_d)] ⊆ pfa(X, Σ_d)`, and in particular
`A[ca(X, Σ_d)] ⊆ pfa(X, Σ_d)` and `A[pfa(X, Σ_d)] ⊆ pfa(X, Σ_d)`. -/
theorem theorem_3_5_pfa_chargeOp_ca_and_pfa (hX : IsUlamNonmeasurable X)
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsPurelyFinitelyAdditive) :
    (∀ μ : BoundedCharge X, (P.chargeOp μ).IsPurelyFinitelyAdditive) ∧
      (∀ μ : BoundedCharge X, μ.IsCountablyAdditive →
        (P.chargeOp μ).IsPurelyFinitelyAdditive) ∧
      (∀ μ : BoundedCharge X, μ.IsPurelyFinitelyAdditive →
        (P.chargeOp μ).IsPurelyFinitelyAdditive) :=
  ⟨theorem_3_5_pfa_chargeOp_mem_pfa hX hP,
    fun μ _ ↦ theorem_3_5_pfa_chargeOp_mem_pfa hX hP μ,
    fun μ _ ↦ theorem_3_5_pfa_chargeOp_mem_pfa hX hP μ⟩

/-- On an Ulam-nonmeasurable discrete space `(X, Σ_d)`, every finitely additive sub-Markov kernel
`P` decomposes uniquely as `P.caPart + P.pfaPart` into a countably additive and a purely finitely
additive sub-Markov kernel, inducing `P.chargeOp = P.caPart.chargeOp + P.pfaPart.chargeOp` with
contractive positive components satisfying `A_{ca}[ca] ⊆ ca` and `A_{pfa}[ba] ⊆ pfa`. -/
theorem proposition_3_1_discrete_kernel_splitting (hX : IsUlamNonmeasurable X)
    (P : FinitelyAdditiveSubMarkovKernel X) :
    (∀ x, P.caPart x + P.pfaPart x = P x) ∧
      P.caPart.IsCountablyAdditive ∧ P.pfaPart.IsPurelyFinitelyAdditive ∧
      (∀ Q₁ Q₂ : FinitelyAdditiveSubMarkovKernel X,
        (∀ x, Q₁ x + Q₂ x = P x) → Q₁.IsCountablyAdditive → Q₂.IsPurelyFinitelyAdditive →
          Q₁ = P.caPart ∧ Q₂ = P.pfaPart) ∧
      P.chargeOp = P.caPart.chargeOp + P.pfaPart.chargeOp ∧
      ‖P.caPart.chargeOp‖ ≤ 1 ∧ ‖P.pfaPart.chargeOp‖ ≤ 1 ∧
      (∀ μ : BoundedCharge X, 0 ≤ μ → 0 ≤ P.caPart.chargeOp μ ∧ 0 ≤ P.pfaPart.chargeOp μ) ∧
      (∀ μ : BoundedCharge X, μ.IsCountablyAdditive →
        (P.caPart.chargeOp μ).IsCountablyAdditive) ∧
      (∀ μ : BoundedCharge X, (P.pfaPart.chargeOp μ).IsPurelyFinitelyAdditive) :=
  ⟨P.caPart_add_pfaPart_apply,
    P.isCountablyAdditive_caPart,
    P.isPurelyFinitelyAdditive_pfaPart,
    fun Q₁ Q₂ hsum hQ₁ hQ₂ ↦
      have hpt (x : X) := BoundedCharge.eq_caPart_and_pfaPart (hsum x)
        ((FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_def Q₁).1 hQ₁ x)
        ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def Q₂).1 hQ₂ x)
      ⟨FinitelyAdditiveSubMarkovKernel.ext fun x _ _ ↦ by
        rw [(hpt x).1, P.caPart_apply],
       FinitelyAdditiveSubMarkovKernel.ext fun x _ _ ↦ by
        rw [(hpt x).2, P.pfaPart_apply]⟩,
    P.chargeOp_eq_caPart_add_pfaPart,
    P.caPart.norm_chargeOp_le,
    P.pfaPart.norm_chargeOp_le,
    fun _ hμ ↦ ⟨P.caPart.chargeOp_nonneg hμ, P.pfaPart.chargeOp_nonneg hμ⟩,
    fun _ hμ ↦ P.caPart.isCountablyAdditive_chargeOp P.isCountablyAdditive_caPart hμ,
    fun μ ↦ theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart μ⟩

/-- On an Ulam-nonmeasurable discrete space `(X, Σ_d)`, for any sub-Markov kernel `P` the operator
superpositions `A_{ca} = P.caPart.chargeOp` and `A_{pfa} = P.pfaPart.chargeOp` satisfy:
(1) `A_{ca}(A_{ca}(ca)) ⊆ ca`;
(2) `A_{pfa}(A_{pfa}(ba)) ⊆ pfa`;
(3) `A_{pfa}(A_{ca}(ba)) ⊆ pfa`. -/
theorem corollary_3_3_superpositions (hX : IsUlamNonmeasurable X)
    (P : FinitelyAdditiveSubMarkovKernel X) :
    (∀ μ : BoundedCharge X, μ.IsCountablyAdditive →
      (P.caPart.chargeOp (P.caPart.chargeOp μ)).IsCountablyAdditive) ∧
    (∀ μ : BoundedCharge X, (P.pfaPart.chargeOp (P.pfaPart.chargeOp μ)).IsPurelyFinitelyAdditive) ∧
    (∀ μ : BoundedCharge X, (P.pfaPart.chargeOp (P.caPart.chargeOp μ)).IsPurelyFinitelyAdditive) :=
  ⟨fun _ hμ ↦ P.caPart.isCountablyAdditive_chargeOp P.isCountablyAdditive_caPart
      (P.caPart.isCountablyAdditive_chargeOp P.isCountablyAdditive_caPart hμ),
    fun _ ↦ theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart _,
    fun _ ↦ theorem_3_5_pfa_chargeOp_mem_pfa hX P.isPurelyFinitelyAdditive_pfaPart _⟩

end DiscreteMeasuresAndKernels

section ConcreteExamplesAndNoncommutativity

/-- On `X = [0, 1]` equipped with the Euclidean Borel σ-algebra, the kernel `P x = λ` (Lebesgue
measure) is a countably additive Markov kernel vanishing on all singletons, yet not purely
finitely additive. -/
theorem example_3_1_lebesgue_borel_kernel :
    let X := Set.Icc (0 : ℝ) 1
    have : IsProbabilityMeasure (Measure.comap (Subtype.val : X → ℝ) volume) :=
      Measure.borel_sharpness_Icc_zero_one.1
    let lebCharge : BoundedCharge X :=
      BoundedCharge.ofMeasure (Measure.comap Subtype.val volume)
    let P : FinitelyAdditiveSubMarkovKernel X :=
      { toFun := fun _ ↦ lebCharge
        nonneg' := fun _ ↦ BoundedCharge.ofMeasure_nonneg _
        apply_univ_le_one' := fun _ ↦ by
          rw [BoundedCharge.ofMeasure_apply _ MeasurableSet.univ, measureReal_def, measure_univ,
            ENNReal.toReal_one]
        measurable_apply' := fun _ _ ↦ measurable_const }
    P.IsCountablyAdditive ∧ P.IsMarkov ∧ (∀ x y : X, P x {y} = 0) ∧
      ¬ P.IsPurelyFinitelyAdditive := by
  have h := Measure.borel_sharpness_Icc_zero_one
  dsimp only at h
  obtain ⟨hprob, _, hsingle, _, _⟩ := h
  let X := Set.Icc (0 : ℝ) 1
  let ν : Measure X := Measure.comap Subtype.val volume
  have : IsProbabilityMeasure ν := hprob
  let lebCharge : BoundedCharge X := BoundedCharge.ofMeasure ν
  let P : FinitelyAdditiveSubMarkovKernel X :=
    { toFun := fun _ ↦ lebCharge
      nonneg' := fun _ ↦ BoundedCharge.ofMeasure_nonneg ν
      apply_univ_le_one' := fun _ ↦ by
        rw [BoundedCharge.ofMeasure_apply ν MeasurableSet.univ, measureReal_def, measure_univ,
          ENNReal.toReal_one]
      measurable_apply' := fun _ _ ↦ measurable_const }
  have hPca : P.IsCountablyAdditive :=
    (FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_def P).2 fun _ ↦
      BoundedCharge.isCountablyAdditive_ofMeasure ν
  have hPm : P.IsMarkov :=
    (FinitelyAdditiveSubMarkovKernel.isMarkov_def P).2 fun _ ↦ by
      change lebCharge Set.univ = 1
      rw [BoundedCharge.ofMeasure_apply ν MeasurableSet.univ, measureReal_def, measure_univ,
        ENNReal.toReal_one]
  refine ⟨hPca, hPm, fun _ y ↦ ?_, fun hpfa ↦ ?_⟩
  · change lebCharge {y} = 0
    rw [BoundedCharge.ofMeasure_apply ν (measurableSet_singleton y), measureReal_def,
      hsingle y, ENNReal.toReal_zero]
  · have h0 := BoundedCharge.eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      (BoundedCharge.isCountablyAdditive_ofMeasure ν)
      ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).1 hpfa
        ⟨0, le_rfl, zero_le_one⟩)
    have h1 := congrArg (fun τ : BoundedCharge X ↦ τ Set.univ) h0
    rw [BoundedCharge.ofMeasure_apply ν MeasurableSet.univ, measureReal_def, measure_univ,
      ENNReal.toReal_one, zero_apply] at h1
    norm_num at h1

private def nearZeroFilter : Filter (Set.Icc (0 : ℝ) 1) :=
  ⨅ ε ∈ Set.Ioi (0 : ℝ), 𝓟 {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < ε}

private lemma mem_nearZeroFilter {s : Set (Set.Icc (0 : ℝ) 1)} :
    s ∈ nearZeroFilter ↔ ∃ ε > (0 : ℝ), {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < ε} ⊆ s := by
  rw [nearZeroFilter]
  refine (Filter.mem_biInf_of_directed ?_ ⟨1, zero_lt_one⟩).trans ?_
  · intro a ha b hb
    refine ⟨min a b, lt_min ha hb, Filter.principal_mono.2 fun x hx ↦ ⟨hx.1, hx.2.trans_le
      (min_le_left _ _)⟩, Filter.principal_mono.2 fun x hx ↦ ⟨hx.1, hx.2.trans_le
      (min_le_right _ _)⟩⟩
  · simp [Filter.mem_principal]

private instance instNeBot_nearZeroFilter : nearZeroFilter.NeBot :=
  Filter.neBot_iff.2 fun hbot ↦ by
    have hempty : (∅ : Set (Set.Icc (0 : ℝ) 1)) ∈ nearZeroFilter :=
      hbot ▸ Filter.empty_mem_iff_bot.2 rfl
    obtain ⟨ε, hε, hsub⟩ := mem_nearZeroFilter.1 hempty
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hmem : (⟨δ, hδ0.le, hδ1⟩ : Set.Icc (0 : ℝ) 1) ∈
        {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < ε} :=
      ⟨hδ0, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    exact hsub hmem

private def nearZeroUltrafilter : Ultrafilter (Set.Icc (0 : ℝ) 1) :=
  Ultrafilter.of nearZeroFilter

private def nearZeroShell (n : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  match n with
  | 0 => {x | x.1 = 0 ∨ 1 / 2 ≤ x.1}
  | k + 1 => {x | 1 / ((k : ℝ) + 3) ≤ x.1 ∧ x.1 < 1 / ((k : ℝ) + 2)}

private lemma iUnion_nearZeroShell : (⋃ n : ℕ, nearZeroShell n) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ?_
  by_cases h0 : x.1 = 0 ∨ 1 / 2 ≤ x.1
  · exact ⟨0, h0⟩
  · push Not at h0
    obtain ⟨hxpos_ne, hxlt⟩ := h0
    have hxpos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hxpos_ne)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hxpos
    let hex : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x.1 := ⟨m, hm⟩
    let k := Nat.find hex
    have hk : 1 / ((k : ℝ) + 1) < x.1 := Nat.find_spec hex
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with hk0 | hk1
      · rw [hk0] at hk; norm_num at hk; linarith [x.2.2]
      · rw [hk1] at hk; norm_num at hk; linarith
    obtain ⟨j, hj_eq_k⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
    have hj_not : ¬ (1 / (((j + 1 : ℕ) : ℝ) + 1) < x.1) :=
      Nat.find_min hex (by omega : j + 1 < k)
    have hj_le : x.1 ≤ 1 / ((j : ℝ) + 2) := by
      have h1 : (j : ℝ) + 2 = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      simpa [h1] using not_lt.1 hj_not
    by_cases hj_eq : x.1 = 1 / ((j : ℝ) + 2)
    · have hj_pos : 1 ≤ j := by
        by_contra hj0
        have hjz : j = 0 := by omega
        rw [hjz] at hj_eq
        norm_num at hj_eq
        linarith
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
      refine ⟨i + 1, ?_⟩
      change 1 / ((i : ℝ) + 3) ≤ x.1 ∧ x.1 < 1 / ((i : ℝ) + 2)
      have h3 : (i : ℝ) + 3 = ((i + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hj_eq, ← h3]
      refine ⟨le_rfl, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
    · refine ⟨j + 1, ?_⟩
      change 1 / ((j : ℝ) + 3) ≤ x.1 ∧ x.1 < 1 / ((j : ℝ) + 2)
      have h3 : (j : ℝ) + 3 = ((j + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h3, ← hj_eq_k]
      exact ⟨hk.le, lt_of_le_of_ne hj_le hj_eq⟩

private lemma nearZeroShell_notMem (n : ℕ) : nearZeroShell n ∉ nearZeroUltrafilter := by
  intro hmem
  have hε_mem : {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < 1 / ((n : ℝ) + 3)} ∈ nearZeroFilter :=
    mem_nearZeroFilter.2 ⟨1 / ((n : ℝ) + 3), by positivity, Set.Subset.rfl⟩
  have hU_mem :
      {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < 1 / ((n : ℝ) + 3)} ∈ nearZeroUltrafilter :=
    Ultrafilter.of_le nearZeroFilter hε_mem
  have hinter := Filter.inter_mem hmem hU_mem
  have hempty : nearZeroShell n ∩ {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < 1 / ((n : ℝ) + 3)} =
      ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    cases n with
    | zero =>
      rintro (hx0_eq | hhalf) hx0 hxlt
      · exact absurd hx0_eq hx0.ne'
      · norm_num at hxlt; linarith
    | succ k =>
      rintro ⟨hle, _⟩ _ hxlt
      have hle' : 1 / (((k + 1 : ℕ) : ℝ) + 3) < 1 / ((k : ℝ) + 3) :=
        one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      linarith
  rw [hempty] at hinter
  exact nearZeroUltrafilter.empty_notMem hinter

section DiscreteUnitInterval

/-- The discrete measurable space `⊤` on `[0, 1]`. -/
abbrev discreteIccMeasurableSpace : MeasurableSpace (Set.Icc (0 : ℝ) 1) := ⊤

attribute [local instance] discreteIccMeasurableSpace

/-- Constructive purely finitely additive probability charge `η ∈ S_{pfa}` on discrete `[0, 1]`
satisfying `η((0, ε)) = 1` for every `ε > 0`, constructed under standard Lean axioms via
`Ultrafilter.of`. -/
def etaNearZero : BoundedCharge (Set.Icc (0 : ℝ) 1) :=
  BoundedCharge.ofUltrafilter nearZeroUltrafilter

theorem etaNearZero_mem_Spfa :
    etaNearZero ∈ Spfa (Set.Icc (0 : ℝ) 1) := by
  rw [mem_Spfa]
  refine ⟨BoundedCharge.ofUltrafilter_nonneg nearZeroUltrafilter, ?_,
    BoundedCharge.ofUltrafilter_univ nearZeroUltrafilter⟩
  exact BoundedCharge.isPurelyFinitelyAdditive_ofUltrafilter_of_iUnion_eq_univ
    nearZeroUltrafilter iUnion_nearZeroShell nearZeroShell_notMem

theorem etaNearZero_apply_Ioo {ε : ℝ} (hε : 0 < ε) :
    etaNearZero {x : Set.Icc (0 : ℝ) 1 | 0 < x.1 ∧ x.1 < ε} = 1 :=
  BoundedCharge.ofUltrafilter_apply_of_mem nearZeroUltrafilter <|
    Ultrafilter.of_le nearZeroFilter <| mem_nearZeroFilter.2 ⟨ε, hε, Set.Subset.rfl⟩

theorem etaNearZero_apply_singleton (y : Set.Icc (0 : ℝ) 1) :
    etaNearZero {y} = 0 :=
  ((mem_Spfa.1 etaNearZero_mem_Spfa).2.1).apply_singleton_eq_zero MeasurableSet.of_discrete

/-- On discrete `[0, 1]`, the constant kernel `P x = etaNearZero` is a purely finitely additive
Markov kernel with `P x {y} = 0` for all `x, y` and `P x ((0, ε)) = 1` for all `ε > 0`. -/
theorem example_3_2_pfa_kernel :
    let hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
    let P : FinitelyAdditiveSubMarkovKernel (Set.Icc (0 : ℝ) 1) :=
      { toFun := fun _ ↦ etaNearZero
        nonneg' := fun _ ↦ hSpfa.1
        apply_univ_le_one' := fun _ ↦ hSpfa.2.2.le
        measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
    P.IsMarkov ∧ P.IsPurelyFinitelyAdditive ∧
      (∀ x y, P x {y} = 0) ∧
      (∀ (x : Set.Icc (0 : ℝ) 1) {ε : ℝ}, 0 < ε →
        P x {y : Set.Icc (0 : ℝ) 1 | 0 < y.1 ∧ y.1 < ε} = 1) := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  let P : FinitelyAdditiveSubMarkovKernel (Set.Icc (0 : ℝ) 1) :=
    { toFun := fun _ ↦ etaNearZero
      nonneg' := fun _ ↦ hSpfa.1
      apply_univ_le_one' := fun _ ↦ hSpfa.2.2.le
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  refine ⟨(FinitelyAdditiveSubMarkovKernel.isMarkov_def P).2 fun _ ↦ hSpfa.2.2,
    (FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).2 fun _ ↦ hSpfa.2.1,
    fun _ y ↦ etaNearZero_apply_singleton y, fun _ _ hε ↦ etaNearZero_apply_Ioo hε⟩

/-- On discrete `[0, 1]`, defining `P 0 = δ_1` and `P x = etaNearZero` for `x ≠ 0` gives a
Markov kernel whose 2-step convolution satisfies `P^2(x, {y}) = 0` for all `x, y`, yet
`P(0, {1}) = 1` so `P` is not purely finitely additive. -/
theorem example_3_3_pow_two_zero_not_pfa :
    let hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let P : FinitelyAdditiveSubMarkovKernel (Set.Icc (0 : ℝ) 1) :=
      { toFun := fun x ↦ if x = x₀ then BoundedCharge.dirac x₁ else etaNearZero
        nonneg' := fun x ↦ by
          split_ifs
          · exact BoundedCharge.dirac_nonneg x₁
          · exact hSpfa.1
        apply_univ_le_one' := fun x ↦ by
          split_ifs
          · rw [BoundedCharge.dirac_apply_of_mem x₁ MeasurableSet.univ (Set.mem_univ x₁)]
          · exact hSpfa.2.2.le
        measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
    P.IsMarkov ∧ (∀ x y, P.pow 2 x {y} = 0) ∧ P x₀ {x₁} = 1 ∧
      ¬ P.IsPurelyFinitelyAdditive := by
  have hSpfa := mem_Spfa.1 etaNearZero_mem_Spfa
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let P : FinitelyAdditiveSubMarkovKernel (Set.Icc (0 : ℝ) 1) :=
    { toFun := fun x ↦ if x = x₀ then BoundedCharge.dirac x₁ else etaNearZero
      nonneg' := fun x ↦ by
        split_ifs
        · exact BoundedCharge.dirac_nonneg x₁
        · exact hSpfa.1
      apply_univ_le_one' := fun x ↦ by
        split_ifs
        · rw [BoundedCharge.dirac_apply_of_mem x₁ MeasurableSet.univ (Set.mem_univ x₁)]
        · exact hSpfa.2.2.le
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  have hPmarkov : P.IsMarkov := (FinitelyAdditiveSubMarkovKernel.isMarkov_def P).2 fun x ↦ by
    change (if x = x₀ then BoundedCharge.dirac x₁ else etaNearZero) Set.univ = 1
    split_ifs
    · exact BoundedCharge.dirac_apply_of_mem x₁ MeasurableSet.univ (Set.mem_univ x₁)
    · exact hSpfa.2.2
  have hPx₀_x₁ : P x₀ {x₁} = 1 := by
    change (if x₀ = x₀ then BoundedCharge.dirac x₁ else etaNearZero) {x₁} = 1
    rw [ite_eq_left_iff.2 (fun hne ↦ absurd rfl hne),
      BoundedCharge.dirac_apply_of_mem x₁ MeasurableSet.of_discrete (Set.mem_singleton x₁)]
  have hx₁_ne_x₀ : x₁ ≠ x₀ := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [x₀, x₁] at this
  have hP1 : ∀ z y, z ≠ x₀ → P z {y} = 0 := fun z y hz ↦ by
    change (if z = x₀ then BoundedCharge.dirac x₁ else etaNearZero) {y} = 0
    rw [ite_eq_right_iff.2 (fun heq ↦ absurd heq hz)]
    exact etaNearZero_apply_singleton y
  have hP2 : ∀ x y, P.pow 2 x {y} = 0 := fun x y ↦ by
    rw [P.pow_succ_apply 1 x MeasurableSet.of_discrete, P.pow_one]
    by_cases hx : x = x₀
    · subst hx
      have hPx0 : P x₀ = BoundedCharge.dirac x₁ := by
        change (if x₀ = x₀ then BoundedCharge.dirac x₁ else etaNearZero) = BoundedCharge.dirac x₁
        exact ite_eq_left_iff.2 fun hne ↦ absurd rfl hne
      rw [hPx0, BoundedCharge.integral_dirac,
        FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply]
      exact hP1 x₁ y hx₁_ne_x₀
    · have hPx : P x = etaNearZero := by
        change (if x = x₀ then BoundedCharge.dirac x₁ else etaNearZero) = etaNearZero
        exact ite_eq_right_iff.2 fun heq ↦ absurd heq hx
      rw [hPx]
      have hdiff : P.toBoundedBorelMap {y} MeasurableSet.of_discrete =
          (P x₀ {y}) • BoundedBorelMap.indicator {x₀} MeasurableSet.of_discrete := by
        ext z
        rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, BoundedBorelMap.smul_apply,
          smul_eq_mul, BoundedBorelMap.indicator_apply]
        by_cases hz : z = x₀
        · subst hz; simp
        · simp [hz, hP1 z y hz]
      rw [hdiff, BoundedCharge.integral_smul, BoundedCharge.integral_indicator,
        etaNearZero_apply_singleton x₀, mul_zero]
  refine ⟨hPmarkov, hP2, hPx₀_x₁, fun hpfa ↦ ?_⟩
  have h0 := ((FinitelyAdditiveSubMarkovKernel.isPurelyFinitelyAdditive_def P).1
    hpfa x₀).apply_singleton_eq_zero (x := x₁) MeasurableSet.of_discrete
  rw [hPx₀_x₁] at h0
  norm_num at h0

end DiscreteUnitInterval

/-- On `(ℕ, ⊤)`, the operators `A_{ca} = P.caPart.chargeOp` and `A_{pfa} = P.pfaPart.chargeOp`
do not commute in general. -/
theorem comment_3_2_noncommuting_caPart_pfaPart :
    ∃ P : FinitelyAdditiveSubMarkovKernel ℕ, P.IsMarkov ∧
      P.caPart.chargeOp.comp P.pfaPart.chargeOp ≠
        P.pfaPart.chargeOp.comp P.caPart.chargeOp := by
  let η : BoundedCharge ℕ := BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ)
  have hη0 : 0 ≤ η := BoundedCharge.ofUltrafilter_nonneg _
  have hη1 : η Set.univ = 1 := BoundedCharge.ofUltrafilter_univ _
  have hηpfa : η.IsPurelyFinitelyAdditive :=
    BoundedCharge.isPurelyFinitelyAdditive_ofUltrafilter_hyperfilter_nat
  let P : FinitelyAdditiveSubMarkovKernel ℕ :=
    { toFun := fun x ↦
        (1 / 2 : ℝ) • BoundedCharge.dirac (if x = 0 then (0 : ℕ) else 1) + (1 / 2 : ℝ) • η
      nonneg' := fun x ↦ add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg _))
        (smul_nonneg (by norm_num) hη0)
      apply_univ_le_one' := fun x ↦ by
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _), hη1]
        norm_num
      measurable_apply' := fun _ _ ↦ Measurable.of_discrete }
  have hPmarkov : P.IsMarkov := (FinitelyAdditiveSubMarkovKernel.isMarkov_def P).2 fun x ↦ by
    change ((1 / 2 : ℝ) • BoundedCharge.dirac (if x = 0 then (0 : ℕ) else 1) + (1 / 2 : ℝ) • η)
      Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (Set.mem_univ _), hη1]
    norm_num
  have hsplit (x : ℕ) :
      P.caPart x = (1 / 2 : ℝ) • BoundedCharge.dirac (if x = 0 then (0 : ℕ) else 1) ∧
        P.pfaPart x = (1 / 2 : ℝ) • η := by
    rw [FinitelyAdditiveSubMarkovKernel.caPart_apply, FinitelyAdditiveSubMarkovKernel.pfaPart_apply]
    have hsum : (1 / 2 : ℝ) • BoundedCharge.dirac (if x = 0 then (0 : ℕ) else 1) +
        (1 / 2 : ℝ) • η = P x := rfl
    have heq := BoundedCharge.eq_caPart_and_pfaPart hsum
      (BoundedCharge.isCountablyAdditive_dirac _).smul hηpfa.smul
    exact ⟨heq.1.symm, heq.2.symm⟩
  refine ⟨P, hPmarkov, fun hcomm ↦ ?_⟩
  have hval := congrArg (fun L : BoundedCharge ℕ →L[ℝ] BoundedCharge ℕ ↦
    L (BoundedCharge.dirac 0) {1}) hcomm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hval
  have hpfa_d0 : P.pfaPart.chargeOp (BoundedCharge.dirac 0) = (1 / 2 : ℝ) • η := by
    rw [P.pfaPart.chargeOp_dirac, (hsplit 0).2]
  have hca_d0 :
      P.caPart.chargeOp (BoundedCharge.dirac 0) = (1 / 2 : ℝ) • BoundedCharge.dirac 0 := by
    rw [P.caPart.chargeOp_dirac, (hsplit 0).1]
    simp
  have hLHS : P.caPart.chargeOp (P.pfaPart.chargeOp (BoundedCharge.dirac 0)) {1} = 1 / 4 := by
    rw [hpfa_d0, map_smul, smul_apply, smul_eq_mul,
      P.caPart.chargeOp_apply η MeasurableSet.of_discrete]
    have hfn : P.caPart.toBoundedBorelMap {1} MeasurableSet.of_discrete =
        (1 / 2 : ℝ) • BoundedBorelMap.indicator {0}ᶜ MeasurableSet.of_discrete := by
      ext x
      rw [FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply, (hsplit x).1, smul_apply,
        smul_eq_mul, BoundedBorelMap.smul_apply, smul_eq_mul, BoundedBorelMap.indicator_apply]
      by_cases hx : x = 0
      · subst hx; simp [BoundedCharge.dirac_apply_of_notMem]
      · simp [hx, BoundedCharge.dirac_apply_of_mem _ MeasurableSet.of_discrete]
    rw [hfn, BoundedCharge.integral_smul, BoundedCharge.integral_indicator]
    have hc0 : ({0}ᶜ : Set ℕ) ∈ Filter.hyperfilter ℕ :=
      Filter.compl_mem_hyperfilter_of_finite (Set.finite_singleton 0)
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * BoundedCharge.ofUltrafilter (Filter.hyperfilter ℕ) {0}ᶜ) =
      1 / 4
    rw [BoundedCharge.ofUltrafilter_apply_of_mem _ hc0]
    norm_num
  have hRHS : P.pfaPart.chargeOp (P.caPart.chargeOp (BoundedCharge.dirac 0)) {1} = 0 := by
    rw [hca_d0, map_smul, smul_apply, smul_eq_mul, P.pfaPart.chargeOp_dirac, (hsplit 0).2,
      smul_apply, smul_eq_mul]
    have h0 : η {1} = 0 := hηpfa.apply_singleton_eq_zero MeasurableSet.of_discrete
    rw [h0, mul_zero, mul_zero]
  rw [hLHS, hRHS] at hval
  norm_num at hval

end ConcreteExamplesAndNoncommutativity

end Papers.arxiv_2105_10418

end
