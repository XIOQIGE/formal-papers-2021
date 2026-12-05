module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies

/-!
# Elementary Events, Sequential Setwise Convergence, Tightness, and Subsequence Criteria

Elementary events (atoms of a `σ`-algebra), Type-I and Type-II sequential setwise convergence,
setwise relative compactness, tightness of families of probability measures, and the subsequence
convergence criterion for topological spaces for Liangang Ma's *Topological description of the
Borel probability space* (`arXiv:2101.09702`).

## Main declarations

- **Elementary events**: `IsElementaryEvent`, `isElementaryEvent_empty`,
  `IsNonemptyElementaryEvent`, `countable_isElementaryEvent_iff`,
  `disjoint_of_ne_isNonemptyElementaryEvent`.
- **Sequential setwise convergence**: `SetwiseConverges`, `setwiseConverges_iff_coeFn`,
  `setwiseConverges_iff_measure`, `SetwiseConvergesII`,
  `setwiseConverges_iff_tendsto_setwiseI`, `setwiseConvergesII_iff_tendsto_setwiseII`,
  `setwiseConverges_iff_setwiseConvergesII`.
- **Setwise relative compactness and tightness**: `IsSetwiseRelCompact`,
  `IsSetwiseRelCompact.mono`, `IsTightProbabilityFamily`,
  `IsTightProbabilityFamily.of_isTightMeasureSet`,
  `isTightProbabilityFamily_iff_isTightMeasureSet`.
- **Subsequence convergence criterion**: `tendsto_of_subseq_tendsto_topology`,
  `tendsto_iff_subseq_tendsto_topology`, `tendsto_vagueI_iff_subseq`,
  `tendsto_vagueII_iff_subseq`, `tendsto_setwiseI_iff_subseq`, `tendsto_setwiseII_iff_subseq`,
  `tendsto_tvTopology_iff_subseq`, `setwiseConverges_iff_subseq`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (line 219, `\label{def1}` at lines 251–257, `\label{def2}` at
  lines 275–282, and line 318), and Section 5 (lines 842–846 and `\label{lem3}` at lines 984–991).
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

namespace Papers.arxiv_2101_09702

/-! ### Elementary events -/

section ElementaryEvents

/-- An event `A` in a measurable space `X` is an *elementary event* if it is measurable and
contains no nonempty proper measurable subset. Note that `∅` vacuously satisfies this condition. -/
def IsElementaryEvent (X : Type*) [MeasurableSpace X] (A : Set X) : Prop :=
  MeasurableSet A ∧ ∀ B : Set X, MeasurableSet B → B ⊆ A → B.Nonempty → B = A

theorem isElementaryEvent_def (X : Type*) [MeasurableSpace X] (A : Set X) :
    IsElementaryEvent X A =
      (MeasurableSet A ∧ ∀ B : Set X, MeasurableSet B → B ⊆ A → B.Nonempty → B = A) := rfl

@[simp, grind =]
theorem isElementaryEvent_iff {X : Type*} [MeasurableSpace X] (A : Set X) :
    IsElementaryEvent X A ↔
      MeasurableSet A ∧ ∀ B : Set X, MeasurableSet B → B ⊆ A → B.Nonempty → B = A := Iff.rfl

/-- The empty set vacuously satisfies `IsElementaryEvent`. -/
theorem isElementaryEvent_empty (X : Type*) [MeasurableSpace X] : IsElementaryEvent X ∅ :=
  ⟨MeasurableSet.empty, fun _ _ hsub hne ↦
    (Set.not_nonempty_empty (Set.subset_empty_iff.mp hsub ▸ hne)).elim⟩

/-- A *nonempty elementary event* is a nonempty set satisfying `IsElementaryEvent`. -/
def IsNonemptyElementaryEvent (X : Type*) [MeasurableSpace X] (A : Set X) : Prop :=
  A.Nonempty ∧ IsElementaryEvent X A

theorem isNonemptyElementaryEvent_def (X : Type*) [MeasurableSpace X] (A : Set X) :
    IsNonemptyElementaryEvent X A = (A.Nonempty ∧ IsElementaryEvent X A) := rfl

@[simp, grind =]
theorem isNonemptyElementaryEvent_iff {X : Type*} [MeasurableSpace X] (A : Set X) :
    IsNonemptyElementaryEvent X A ↔ A.Nonempty ∧ IsElementaryEvent X A := Iff.rfl

/-- The collection of all elementary events is countable if and only if the collection of all
nonempty elementary events is countable. -/
theorem countable_isElementaryEvent_iff (X : Type*) [MeasurableSpace X] :
    {A : Set X | IsElementaryEvent X A}.Countable ↔
      {A : Set X | IsNonemptyElementaryEvent X A}.Countable := by
  have heq : {A : Set X | IsElementaryEvent X A} =
      insert ∅ {A : Set X | IsNonemptyElementaryEvent X A} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, isNonemptyElementaryEvent_iff]
    refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · rcases Set.eq_empty_or_nonempty A with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, hA⟩
    · rcases hA with rfl | ⟨_, hA⟩
      · exact isElementaryEvent_empty X
      · exact hA
  rw [heq, Set.countable_insert]

/-- Any two distinct nonempty elementary events are disjoint. -/
theorem disjoint_of_ne_isNonemptyElementaryEvent {X : Type*} [MeasurableSpace X]
    {A B : Set X} (hA : IsNonemptyElementaryEvent X A) (hB : IsNonemptyElementaryEvent X B)
    (hne : A ≠ B) : Disjoint A B := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hinter
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hinter
  have hm : MeasurableSet (A ∩ B) := hA.2.1.inter hB.2.1
  exact hne ((hA.2.2 (A ∩ B) hm Set.inter_subset_left ⟨x, hx⟩).symm.trans
    (hB.2.2 (A ∩ B) hm Set.inter_subset_right ⟨x, hx⟩))

end ElementaryEvents

/-! ### Sequential setwise convergence, relative compactness, and tightness -/

section SequentialNotions

variable {X : Type*} [MeasurableSpace X]

/-- Type-I sequential setwise convergence of probability measures: `νs n A → ν A` for every
measurable set `A`. -/
def SetwiseConverges (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    Tendsto (fun n ↦ (νs n : Measure X).real A) atTop (𝓝 ((ν : Measure X).real A))

theorem setwiseConverges_def (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) :
    SetwiseConverges νs ν = (∀ A : Set X, MeasurableSet A →
      Tendsto (fun n ↦ (νs n : Measure X).real A) atTop (𝓝 ((ν : Measure X).real A))) := rfl

@[simp, grind =]
theorem setwiseConverges_iff {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ ∀ A : Set X, MeasurableSet A →
      Tendsto (fun n ↦ (νs n : Measure X).real A) atTop (𝓝 ((ν : Measure X).real A)) := Iff.rfl

/-- Characterization of `SetwiseConverges` in `ℝ≥0` via `DFunLike` coercion. -/
theorem setwiseConverges_iff_coeFn {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔
      ∀ A : Set X, MeasurableSet A → Tendsto (fun n ↦ νs n A) atTop (𝓝 (ν A)) := by
  simp only [setwiseConverges_iff, measureReal_eq_coe_coeFn]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ NNReal.tendsto_coe.mp h, fun h ↦ NNReal.tendsto_coe.mpr h⟩

/-- Characterization of `SetwiseConverges` in `ℝ≥0∞`. -/
theorem setwiseConverges_iff_measure {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ ∀ A : Set X, MeasurableSet A →
      Tendsto (fun n ↦ (νs n : Measure X) A) atTop (𝓝 ((ν : Measure X) A)) := by
  rw [setwiseConverges_iff_coeFn]
  refine forall₂_congr fun A _ ↦ ?_
  simp_rw [← ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.tendsto_coe]

/-- Type-II sequential setwise convergence of probability measures: `∫ f d(νs n) → ∫ f dν` for
every bounded measurable function `f`. -/
def SetwiseConvergesII (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) : Prop :=
  ∀ f ∈ boundedMeasurableRealSet X,
    Tendsto (fun n ↦ ∫ x, f x ∂(νs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X)))

theorem setwiseConvergesII_def (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) :
    SetwiseConvergesII νs ν = (∀ f ∈ boundedMeasurableRealSet X,
      Tendsto (fun n ↦ ∫ x, f x ∂(νs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X)))) :=
  rfl

@[simp, grind =]
theorem setwiseConvergesII_iff {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConvergesII νs ν ↔ ∀ f ∈ boundedMeasurableRealSet X,
      Tendsto (fun n ↦ ∫ x, f x ∂(νs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
  Iff.rfl

/-- Type-I sequential setwise convergence coincides with sequential convergence in `setwiseI X`. -/
theorem setwiseConverges_iff_tendsto_setwiseI {νs : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ Tendsto νs atTop (@nhds _ (setwiseI X) ν) :=
  tendsto_setwiseI_iff.symm

/-- Type-II sequential setwise convergence coincides with sequential convergence in
`setwiseII X`. -/
theorem setwiseConvergesII_iff_tendsto_setwiseII {νs : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} :
    SetwiseConvergesII νs ν ↔ Tendsto νs atTop (@nhds _ (setwiseII X) ν) :=
  tendsto_setwiseII_iff.symm

private lemma exists_partition_approx_boundedMeasurable {f : X → ℝ}
    (hf : f ∈ boundedMeasurableRealSet X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (A : ℤ → Set X),
      (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧
      (∀ x, ∃ k ∈ Finset.Ico (-(N : ℤ)) N, x ∈ A k) ∧
      (∀ x, |f x - ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
        (A k).indicator (fun _ ↦ (k : ℝ) * δ) x| ≤ δ) := by
  obtain ⟨hm, hbdd⟩ := hf
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℝ)
  let M' : ℝ := max M 1
  have hM'bd : ∀ x, |f x| ≤ M' := fun x ↦ by
    have hx := hM (Set.mem_range_self x)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    exact hx.trans (le_max_left M 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (M' / δ)
  have hNδ : M' < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  let A : ℤ → Set X := fun k ↦ f ⁻¹' Set.Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ hm measurableSet_Ico
  have hdisj_lt : ∀ k l : ℤ, k < l → Disjoint (A k) (A l) := by
    intro k l hlt
    rw [Set.disjoint_left]
    intro x hxk hxl
    have hle : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    exact (lt_of_lt_of_le hxk.2 (mul_le_mul_of_nonneg_right hle hδ.le)).not_ge hxl.1
  have hAdisj : Pairwise (Disjoint on A) := fun k l hkl ↦ by
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · exact hdisj_lt k l hlt
    · exact (hkl rfl).elim
    · exact (hdisj_lt l k hgt).symm
  have hAcov : ∀ x, ∃ k ∈ Finset.Ico (-(N : ℤ)) N, x ∈ A k := fun x ↦ by
    refine ⟨⌊f x / δ⌋, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast]
      have hx : -(M' : ℝ) ≤ f x := neg_le_of_abs_le (hM'bd x)
      exact ((lt_div_iff₀ hδ).mpr (by linarith)).le
    · rw [Int.floor_lt, Int.cast_natCast]
      exact (div_lt_iff₀ hδ).mpr ((le_of_abs_le (hM'bd x)).trans_lt hNδ)
    · exact ⟨(le_div_iff₀ hδ).mp (Int.floor_le (f x / δ)),
        (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (f x / δ))⟩
  refine ⟨N, A, hAm, hAdisj, hAcov, fun x ↦ ?_⟩
  obtain ⟨k₀, hk₀mem, hxk₀⟩ := hAcov x
  have hsum : ∑ k ∈ Finset.Ico (-(N : ℤ)) N, (A k).indicator (fun _ ↦ (k : ℝ) * δ) x =
      (k₀ : ℝ) * δ := by
    rw [Finset.sum_eq_single k₀]
    · simp [hxk₀]
    · intro k _ hkne
      have hnot : x ∉ A k := fun hxk ↦ (Set.disjoint_left.mp (hAdisj hkne) hxk) hxk₀
      simp [hnot]
    · intro habs; exact (habs hk₀mem).elim
  rw [hsum, abs_le]
  exact ⟨by linarith [hxk₀.1], by linarith [hxk₀.2]⟩

/-- Equivalence of Type-I and Type-II sequential setwise convergence of probability measures. -/
theorem setwiseConverges_iff_setwiseConvergesII {νs : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ SetwiseConvergesII νs ν := by
  constructor
  · intro h f hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, A, hAm, -, -, happrox⟩ :=
      exists_partition_approx_boundedMeasurable hf (by linarith : 0 < ε / 4)
    let S : Finset ℤ := Finset.Ico (-(N : ℤ)) N
    let g : X → ℝ := fun x ↦ ∑ k ∈ S, (A k).indicator (fun _ ↦ (k : ℝ) * (ε / 4)) x
    have hg_int (μ : ProbabilityMeasure X) : Integrable g (μ : Measure X) :=
      integrable_finsetSum S fun k _ ↦ (integrable_const ((k : ℝ) * (ε / 4))).indicator (hAm k)
    have hg_eq (μ : ProbabilityMeasure X) :
        ∫ x, g x ∂(μ : Measure X) =
          ∑ k ∈ S, ((k : ℝ) * (ε / 4)) * (μ : Measure X).real (A k) := by
      rw [integral_finsetSum S fun k _ ↦ (integrable_const _).indicator (hAm k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator_const _ (hAm k), smul_eq_mul, mul_comm]
    have hfg_bound (μ : ProbabilityMeasure X) :
        |∫ x, f x ∂(μ : Measure X) - ∫ x, g x ∂(μ : Measure X)| ≤ ε / 4 := by
      have hf_int := integrable_of_mem_boundedMeasurableRealSet hf (μ : Measure X)
      rw [← integral_sub hf_int (hg_int μ), ← Real.norm_eq_abs]
      calc ‖∫ x, f x - g x ∂(μ : Measure X)‖
          ≤ ∫ x, ‖f x - g x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (ε / 4 : ℝ) ∂(μ : Measure X) :=
          integral_mono (hf_int.sub (hg_int μ)).norm (integrable_const _)
            fun x ↦ by simpa [Real.norm_eq_abs] using happrox x
        _ = ε / 4 := by simp
    have hlim_g : Tendsto (fun n ↦ ∫ x, g x ∂(νs n : Measure X)) atTop
        (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
      simp_rw [hg_eq]; exact tendsto_finsetSum S fun k _ ↦ (h (A k) (hAm k)).const_mul _
    filter_upwards [Metric.tendsto_nhds.mp hlim_g (ε / 4) (by positivity)] with n hn
    rw [Real.dist_eq] at hn ⊢
    have htri := abs_sub_le (∫ x, f x ∂(νs n : Measure X))
      (∫ x, g x ∂(νs n : Measure X)) (∫ x, f x ∂(ν : Measure X))
    have htri2 := abs_sub_le (∫ x, g x ∂(νs n : Measure X))
      (∫ x, g x ∂(ν : Measure X)) (∫ x, f x ∂(ν : Measure X))
    have hb1 := hfg_bound (νs n)
    have hb2 : |∫ x, g x ∂(ν : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ ε / 4 := by
      rw [abs_sub_comm]; exact hfg_bound ν
    linarith
  · intro h A hA
    have heq : ∀ μ : ProbabilityMeasure X,
        ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure X) = (μ : Measure X).real A :=
      fun μ ↦ by simp [integral_indicator_const (1 : ℝ) hA]
    simpa [heq] using h (A.indicator (fun _ ↦ (1 : ℝ))) (indicator_mem_boundedMeasurableRealSet hA)

/-- A family `Ξ` of probability measures is *setwisely relatively compact* if every sequence in `Ξ`
admits a setwisely convergent subsequence with limit in `ProbabilityMeasure X`. -/
def IsSetwiseRelCompact (Ξ : Set (ProbabilityMeasure X)) : Prop :=
  ∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
    ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ SetwiseConverges (νs ∘ φ) ν

theorem isSetwiseRelCompact_def (Ξ : Set (ProbabilityMeasure X)) :
    IsSetwiseRelCompact Ξ = (∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
      ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ SetwiseConverges (νs ∘ φ) ν) := rfl

@[simp, grind =]
theorem isSetwiseRelCompact_iff (Ξ : Set (ProbabilityMeasure X)) :
    IsSetwiseRelCompact Ξ ↔ ∀ νs : ℕ → ProbabilityMeasure X, (∀ n, νs n ∈ Ξ) →
      ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ SetwiseConverges (νs ∘ φ) ν :=
  Iff.rfl

/-- Subsets of setwisely relatively compact families are setwisely relatively compact. -/
theorem IsSetwiseRelCompact.mono {Ξ₁ Ξ₂ : Set (ProbabilityMeasure X)} (hsub : Ξ₁ ⊆ Ξ₂)
    (hΞ₂ : IsSetwiseRelCompact Ξ₂) : IsSetwiseRelCompact Ξ₁ :=
  fun νs hmem ↦ hΞ₂ νs fun n ↦ hsub (hmem n)

/-- A family `Ξ` of probability measures on a topological space `X` is *tight* if for every
`ε > 0`, there exists a compact set `K ⊆ X` such that `ν.real K > 1 - ε` for all `ν ∈ Ξ`. -/
def IsTightProbabilityFamily [TopologicalSpace X] (Ξ : Set (ProbabilityMeasure X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ ν ∈ Ξ, 1 - ε < (ν : Measure X).real K

theorem isTightProbabilityFamily_def [TopologicalSpace X] (Ξ : Set (ProbabilityMeasure X)) :
    IsTightProbabilityFamily Ξ =
      (∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ ν ∈ Ξ, 1 - ε < (ν : Measure X).real K) := rfl

@[simp, grind =]
theorem isTightProbabilityFamily_iff [TopologicalSpace X] (Ξ : Set (ProbabilityMeasure X)) :
    IsTightProbabilityFamily Ξ ↔ ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ ∀ ν ∈ Ξ, 1 - ε < (ν : Measure X).real K := Iff.rfl

/-- Tightness in Mathlib's `IsTightMeasureSet` implies `IsTightProbabilityFamily`. -/
theorem IsTightProbabilityFamily.of_isTightMeasureSet [TopologicalSpace X]
    {Ξ : Set (ProbabilityMeasure X)}
    (h : IsTightMeasureSet ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) '' Ξ)) :
    IsTightProbabilityFamily Ξ := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h
  intro ε hε
  obtain ⟨K, hKc, hK⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨K, hKc, fun ν hν ↦ ?_⟩
  have hcompl := hK (ν : Measure X) ⟨ν, hν, rfl⟩
  have hsum : (1 : ℝ≥0∞) ≤ (ν : Measure X) K + (ν : Measure X) Kᶜ := by
    calc (1 : ℝ≥0∞) = (ν : Measure X) Set.univ := measure_univ.symm
      _ = (ν : Measure X) (K ∪ Kᶜ) := by rw [Set.union_compl_self]
      _ ≤ (ν : Measure X) K + (ν : Measure X) Kᶜ := measure_union_le K Kᶜ
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.real_def, ← Measure.real_def] at hreal
  have hcompl_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl
  rw [ENNReal.toReal_ofReal (half_pos hε).le, ← Measure.real_def] at hcompl_real
  linarith

/-- On Hausdorff spaces with measurable open sets, `IsTightProbabilityFamily Ξ` is equivalent to
Mathlib's `IsTightMeasureSet` on the image of `Ξ` in `Measure X`. -/
theorem isTightProbabilityFamily_iff_isTightMeasureSet [TopologicalSpace X] [T2Space X]
    [OpensMeasurableSpace X] (Ξ : Set (ProbabilityMeasure X)) :
    IsTightProbabilityFamily Ξ ↔
      IsTightMeasureSet ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) '' Ξ) := by
  refine ⟨fun h ↦ ?_, IsTightProbabilityFamily.of_isTightMeasureSet⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  obtain ⟨K, hKc, hK⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨K, hKc, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have hcompl : (ν : Measure X).real Kᶜ = 1 - (ν : Measure X).real K := by
    rw [measureReal_compl hKc.isClosed.measurableSet, _root_.MeasureTheory.probReal_univ]
  have hof := ENNReal.ofReal_le_ofReal (by linarith [hK ν hν] : (ν : Measure X).real Kᶜ ≤ ε.toReal)
  rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal htop] at hof

end SequentialNotions

/-! ### Subsequence convergence criterion -/

section SubsequenceConvergence

/-- Subsequence criterion for sequential convergence in any topological space: a sequence `u`
converges to `a` if every subsequence of `u` admits a further subsequence converging to `a`. -/
theorem tendsto_of_subseq_tendsto_topology {α : Type*} [TopologicalSpace α] {u : ℕ → α} {a : α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hnot
  rw [Filter.tendsto_iff_eventually] at hnot; push Not at hnot
  obtain ⟨U, hU, hfreq⟩ := hnot
  obtain ⟨φ, hφ, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, _, hlim⟩ := h φ hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim hU)
  exact hφ_not (ψ N) (hN N le_rfl)

/-- Full equivalence form of the subsequence convergence criterion in any topological space. -/
theorem tendsto_iff_subseq_tendsto_topology {α : Type*} [TopologicalSpace α] {u : ℕ → α} {a : α} :
    Tendsto u atTop (𝓝 a) ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 a) :=
  ⟨fun h _φ hφ ↦ ⟨id, strictMono_id, h.comp hφ.tendsto_atTop⟩, tendsto_of_subseq_tendsto_topology⟩

/-- Subsequence convergence characterization for `vagueI`. -/
theorem tendsto_vagueI_iff_subseq {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs atTop (@nhds _ (vagueI X) ν) ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (νs ∘ φ ∘ ψ) atTop (@nhds _ (vagueI X) ν) :=
  @tendsto_iff_subseq_tendsto_topology (ProbabilityMeasure X) (vagueI X) νs ν

/-- Subsequence convergence characterization for `vagueII`. -/
theorem tendsto_vagueII_iff_subseq {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs atTop (@nhds _ (vagueII X) ν) ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (νs ∘ φ ∘ ψ) atTop (@nhds _ (vagueII X) ν) :=
  @tendsto_iff_subseq_tendsto_topology (ProbabilityMeasure X) (vagueII X) νs ν

/-- Subsequence convergence characterization for `setwiseI`. -/
theorem tendsto_setwiseI_iff_subseq {X : Type*} [MeasurableSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs atTop (@nhds _ (setwiseI X) ν) ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (νs ∘ φ ∘ ψ) atTop (@nhds _ (setwiseI X) ν) :=
  @tendsto_iff_subseq_tendsto_topology (ProbabilityMeasure X) (setwiseI X) νs ν

/-- Subsequence convergence characterization for `setwiseII`. -/
theorem tendsto_setwiseII_iff_subseq {X : Type*} [MeasurableSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs atTop (@nhds _ (setwiseII X) ν) ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (νs ∘ φ ∘ ψ) atTop (@nhds _ (setwiseII X) ν) :=
  @tendsto_iff_subseq_tendsto_topology (ProbabilityMeasure X) (setwiseII X) νs ν

/-- Subsequence convergence characterization for `tvTopology`. -/
theorem tendsto_tvTopology_iff_subseq {X : Type*} [MeasurableSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs atTop (@nhds _ (tvTopology X) ν) ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (νs ∘ φ ∘ ψ) atTop (@nhds _ (tvTopology X) ν) :=
  @tendsto_iff_subseq_tendsto_topology (ProbabilityMeasure X) (tvTopology X) νs ν

/-- Subsequence criterion for sequential setwise convergence. -/
theorem setwiseConverges_iff_subseq {X : Type*} [MeasurableSpace X]
    {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ SetwiseConverges (νs ∘ φ ∘ ψ) ν := by
  simp only [setwiseConverges_iff_tendsto_setwiseI]; exact tendsto_setwiseI_iff_subseq

end SubsequenceConvergence

end Papers.arxiv_2101_09702
