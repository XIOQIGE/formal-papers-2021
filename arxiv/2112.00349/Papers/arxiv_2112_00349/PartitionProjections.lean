module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2112_00349.Preliminaries
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Averaging Projections and Approximation on F-Admissible Spaces

This module formalizes the second half of Section 2 (Theorem 2.6, Lemmas 2.7--2.10, Lemma 2.12,
and Theorem 2.14) from Maciej Ciesielski and Grzegorz Lewicki, *"Admissibility of Frechet
spaces"* (`arXiv:2112.00349v1`), under standard Lean axioms.

For a finite measurable $\mu$-partition `K` and a $\mu$-essentially bounded function
$f \in L_0(T, W)$ (or a simple function in $S_F$), we construct the conditional expectation /
averaging projection
$$P_K(f) = \sum_{A \in K} \left(\frac{1}{\mu(A)} \int_A f \, d\mu\right) \chi_A$$
and establish its uniform Cauchy property on bounded $\mu$-a.e. Cauchy simple sequences,
approximation of bounded functions in $X$ by $W^{4M}$, $\mu$-a.e. convergent subsequences from
$F$-norm convergence, well-definedness and continuity of $P_K$ on bounded sets, invariance on
coarser-partition simple functions, and uniform approximation by $P_K$ on essentially bounded
compact subsets of $X$.

## Main declarations

* `Papers.arxiv_2112_00349.partitionAvg`, `Papers.arxiv_2112_00349.partitionProj`,
  `Papers.arxiv_2112_00349.partitionProjX`,
  `Papers.arxiv_2112_00349.partitionProjWithFNorm`: conditional averaging projection $P_K$ on
  `T →ₘ[μ] W`, on an $F$-admissible subspace `X`, and on `WithFNorm N`.
* `Papers.arxiv_2112_00349.partitionProjX_uniform_cauchy`: uniform Cauchy property of $P_K$
  over all measurable partitions on bounded $\mu$-a.e. Cauchy sequences of simple functions.
* `Papers.arxiv_2112_00349.exists_boundedSimple_ae_and_fNorm_tendsto`: approximation of
  $\mu$-essentially bounded $f \in X$ by simple functions in $W^{4M}$ both $\mu$-a.e. and in
  $F$-norm.
* `Papers.arxiv_2112_00349.tendstoInMeasure_of_tendsto_fNorm`,
  `Papers.arxiv_2112_00349.exists_subseq_ae_tendsto_of_tendsto_fNorm`: $F$-norm convergence in
  an $F$-admissible space implies convergence in measure and $\mu$-a.e. convergence along a
  subsequence.
* `Papers.arxiv_2112_00349.tendsto_partitionProjX_of_boundedSimple_ae`,
  `Papers.arxiv_2112_00349.partitionProjX_limit_unique_of_boundedSimple_ae`: limit
  representation and sequence-independence of $P_K(f)$.
* `Papers.arxiv_2112_00349.tendsto_partitionProjX_of_norm_le`,
  `Papers.arxiv_2112_00349.continuousOn_partitionProjWithFNorm`: continuity of $P_K$ on
  uniformly $\mu$-essentially bounded subsets of $X$.
* `Papers.arxiv_2112_00349.partitionProj_eq_self_of_le`: invariance $P_G(s) = s$ when $K \le G$
  and $s$ is constant on atoms of $K$.
* `Papers.arxiv_2112_00349.exists_partition_sup_partitionProjX_sub_lt`: uniform approximation by
  $P_K$ on compact subsets of $X$ that are uniformly $\mu$-essentially bounded.

## Source correspondence

* Section 2, Theorem 2.6 (`main.tex:183-237`) -> `partitionAvg`, `partitionProj`, `partitionProjX`,
  `partitionProjX_uniform_cauchy`
* Section 2, Lemma 2.7 (`main.tex:239-266`) -> `exists_boundedSimple_ae_and_fNorm_tendsto`
* Section 2, Lemma 2.8 (`main.tex:268-292`) -> `tendstoInMeasure_of_tendsto_fNorm`,
  `exists_subseq_ae_tendsto_of_tendsto_fNorm`
* Section 2, Lemma 2.9 (`main.tex:294-309`) -> `tendsto_partitionProjX_of_boundedSimple_ae`,
  `partitionProjX_limit_unique_of_boundedSimple_ae`
* Section 2, Lemma 2.10 (`main.tex:311-334`) -> `tendsto_partitionProjX_of_norm_le`,
  `continuousOn_partitionProjWithFNorm`
* Section 2, Lemma 2.12 (`main.tex:346-368`) -> `partitionProj_eq_self_of_le`
* Section 2, Theorem 2.14 (`main.tex:382-422`) -> `exists_partition_sup_partitionProjX_sub_lt`

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2112_00349

/-! ### Conditional Averaging Projections $P_K$ and Their Properties -/

section PartitionProjection

variable {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W]

/-- Average value $z_A(f) = \mu(A)^{-1} \int_A f \, d\mu$ of `f : T →ₘ[μ] W` on a partition atom
`A ∈ K.parts`. -/
noncomputable def partitionAvg (_K : MeasurablePartition μ) (A : Set T) (f : T →ₘ[μ] W) : W :=
  (μ.real A)⁻¹ • ∫ t in A, f t ∂μ

theorem partitionAvg_def (K : MeasurablePartition μ) (A : Set T) (f : T →ₘ[μ] W) :
    partitionAvg K A f = (μ.real A)⁻¹ • ∫ t in A, f t ∂μ :=
  by rfl

/-- Conditional averaging projection $P_K(f) = \sum_{A \in K} z_A(f) \chi_A$ in `T →ₘ[μ] W`. -/
noncomputable def partitionProj (μ : Measure T) (K : MeasurablePartition μ) (f : T →ₘ[μ] W) :
    T →ₘ[μ] W :=
  ∑ A ∈ K.parts,
    if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A f) else 0

omit [NormedSpace 𝕜 W] in
theorem partitionProj_eq_sum (K : MeasurablePartition μ) (f : T →ₘ[μ] W) :
    partitionProj μ K f =
      ∑ A ∈ K.parts,
        if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A f)
        else 0 :=
  by rfl

/-- Conditional averaging projection evaluated inside `simpleFiniteSupport 𝕜 μ W`. -/
theorem partitionProj_mem_simpleFiniteSupport (K : MeasurablePartition μ) (f : T →ₘ[μ] W) :
    partitionProj μ K f ∈ simpleFiniteSupport 𝕜 μ W := by
  classical
  rw [partitionProj_eq_sum]
  refine Submodule.sum_mem _ fun A hA ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true hA)]
  exact aeIndicator_mem_simpleFiniteSupport 𝕜 μ W
    (K.measurableSet_mem A hA) (K.measure_lt_top A hA) (partitionAvg K A f)

/-- `partitionProj μ K` maps into any $F$-admissible subspace `X`. -/
theorem partitionProj_mem_of_isFAdmissible {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) (f : T →ₘ[μ] W) :
    partitionProj μ K f ∈ X :=
  hX.simple_le (partitionProj_mem_simpleFiniteSupport K f)

/-- Conditional averaging projection viewed as a map into `X`. -/
@[expose]
noncomputable def partitionProjX {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) (f : T →ₘ[μ] W) : X :=
  ⟨partitionProj μ K f, partitionProj_mem_of_isFAdmissible hX K f⟩

@[simp, grind =]
theorem partitionProjX_coe {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) (f : T →ₘ[μ] W) :
    (partitionProjX hX K f : T →ₘ[μ] W) = partitionProj μ K f :=
  rfl

/-- Conditional averaging projection as a map on `WithFNorm N`. -/
@[expose]
noncomputable def partitionProjWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) (x : WithFNorm N) :
    WithFNorm N :=
  WithFNorm.ofVal (partitionProjX hX K x.val.1)

@[simp, grind =]
theorem partitionProjWithFNorm_val {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) (x : WithFNorm N) :
    (partitionProjWithFNorm hX K x).val = partitionProjX hX K x.val.1 :=
  rfl

omit [NormedSpace ℝ W] [NormedSpace 𝕜 W] in
/-- Almost-everywhere finite sum helper in `T →ₘ[μ] W`. -/
theorem coeFn_finset_sum_ae {ι : Type*} (s : Finset ι) (g : ι → T →ₘ[μ] W) :
    ∀ᵐ t ∂μ, (∑ i ∈ s, g i : T →ₘ[μ] W) t = ∑ i ∈ s, (g i : T → W) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht
    simp [ht]
  | @insert a s ha ih =>
    filter_upwards [ih, AEEqFun.coeFn_add (g a) (∑ i ∈ s, g i)] with t iht hadd
    simp only [Finset.sum_insert ha, hadd, Pi.add_apply, iht]

omit [NormedSpace ℝ W] [NormedSpace 𝕜 W] in
/-- Helper: every `μ`-essentially bounded function in `T →ₘ[μ] W` is integrable on every
finite-measure measurable set `A`. -/
theorem integrableOn_of_ae_norm_le {A : Set T} (hA : μ A < ⊤) {f : T →ₘ[μ] W}
    {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) :
    IntegrableOn (f : T → W) A μ := by
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hA⟩
  exact ⟨f.aestronglyMeasurable.restrict, HasFiniteIntegral.of_bounded (ae_restrict_of_ae hC)⟩

omit [NormedSpace 𝕜 W] in
/-- Additivity of `partitionAvg` on `μ`-essentially bounded functions. -/
theorem partitionAvg_add (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts)
    {f g : T →ₘ[μ] W} (hf : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖f t‖ ≤ C)
    (hg : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    partitionAvg K A (f + g) = partitionAvg K A f + partitionAvg K A g := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hint_f : IntegrableOn (f : T → W) A μ :=
    integrableOn_of_ae_norm_le (K.measure_lt_top A hA) hCf
  have hint_g : IntegrableOn (g : T → W) A μ :=
    integrableOn_of_ae_norm_le (K.measure_lt_top A hA) hCg
  have hcongr : ∫ t in A, (f + g : T →ₘ[μ] W) t ∂μ = ∫ t in A, (f t + g t) ∂μ := by
    refine setIntegral_congr_ae (K.measurableSet_mem A hA) ?_
    filter_upwards [AEEqFun.coeFn_add f g] with t ht _
    simpa using ht
  rw [partitionAvg_def, hcongr, integral_add hint_f hint_g, smul_add]
  rfl

omit [NormedSpace 𝕜 W] in
/-- Subtraction formula for `partitionAvg` on `μ`-essentially bounded functions. -/
theorem partitionAvg_sub (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts)
    {f g : T →ₘ[μ] W} (hf : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖f t‖ ≤ C)
    (hg : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    partitionAvg K A (f - g) = partitionAvg K A f - partitionAvg K A g := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hint_f : IntegrableOn (f : T → W) A μ :=
    integrableOn_of_ae_norm_le (K.measure_lt_top A hA) hCf
  have hint_g : IntegrableOn (g : T → W) A μ :=
    integrableOn_of_ae_norm_le (K.measure_lt_top A hA) hCg
  have hcongr : ∫ t in A, (f - g : T →ₘ[μ] W) t ∂μ = ∫ t in A, (f t - g t) ∂μ := by
    refine setIntegral_congr_ae (K.measurableSet_mem A hA) ?_
    filter_upwards [AEEqFun.coeFn_sub f g] with t ht _
    simpa using ht
  rw [partitionAvg_def, hcongr, integral_sub hint_f hint_g, smul_sub]
  rfl

omit [NormedSpace 𝕜 W] in
/-- Additivity of `partitionProj` on `μ`-essentially bounded functions. -/
theorem partitionProj_add (K : MeasurablePartition μ) {f g : T →ₘ[μ] W}
    (hf : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖f t‖ ≤ C) (hg : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    partitionProj μ K (f + g) = partitionProj μ K f + partitionProj μ K g := by
  classical
  simp only [partitionProj_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true hA), dite_eq_left_of_eq_true (eq_true hA),
    dite_eq_left_of_eq_true (eq_true hA), partitionAvg_add K hA hf hg, aeIndicator_add]

omit [NormedSpace 𝕜 W] in
/-- Subtraction formula for `partitionProj` on `μ`-essentially bounded functions. -/
theorem partitionProj_sub (K : MeasurablePartition μ) {f g : T →ₘ[μ] W}
    (hf : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖f t‖ ≤ C) (hg : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) :
    partitionProj μ K (f - g) = partitionProj μ K f - partitionProj μ K g := by
  classical
  simp only [partitionProj_eq_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true hA), dite_eq_left_of_eq_true (eq_true hA),
    dite_eq_left_of_eq_true (eq_true hA), partitionAvg_sub K hA hf hg, aeIndicator_sub]

omit [NormedSpace 𝕜 W] in
/-- Almost-everywhere evaluation of `partitionProj μ K f` in terms of the unique containing atom. -/
theorem partitionProj_ae_eq_on_atom (K : MeasurablePartition μ) (f : T →ₘ[μ] W) :
    ∀ᵐ t ∂μ, ∀ A ∈ K.parts, t ∈ A → (partitionProj μ K f : T → W) t = partitionAvg K A f := by
  classical
  have hind : ∀ A : Set T, ∀ᵐ t ∂μ,
      ((if hA : A ∈ K.parts then
        aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A f) else 0 : T →ₘ[μ] W) :
        T → W) t =
      if A ∈ K.parts then A.indicator (fun _ ↦ partitionAvg K A f) t else 0 := by
    intro A
    by_cases hA : A ∈ K.parts
    · rw [dite_eq_left_of_eq_true (eq_true hA)]
      filter_upwards [aeIndicator_coeFn μ A (K.measurableSet_mem A hA) (partitionAvg K A f)]
        with t ht
      rwa [ite_eq_left hA]
    · rw [dite_eq_right_of_eq_false (eq_false hA)]
      filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht
      simp [ht, ite_eq_right hA]
  have hall : ∀ᵐ t ∂μ, ∀ A ∈ (K.parts : Set (Set T)),
      ((if hA : A ∈ K.parts then
        aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A f) else 0 : T →ₘ[μ] W) :
        T → W) t =
      A.indicator (fun _ ↦ partitionAvg K A f) t := by
    rw [ae_ball_iff K.parts.countable_toSet]
    intro A hA
    filter_upwards [hind A] with t ht
    simpa [Finset.mem_coe.mp hA] using ht
  filter_upwards [coeFn_finset_sum_ae K.parts (fun A ↦
    if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A f)
    else 0), hall] with t hsum hall_t A hA htA
  rw [partitionProj_eq_sum, hsum]
  rw [Finset.sum_eq_single A]
  · rw [hall_t A hA, Set.indicator_of_mem htA]
  · intro B hB hBA
    rw [hall_t B hB, Set.indicator_of_notMem]
    exact fun htB ↦ hBA (K.eq_of_mem_of_mem hB hA htB htA)
  · intro hnot
    exact (hnot hA).elim

omit [NormedSpace 𝕜 W] in
/-- Norm bound on `partitionAvg K A f` from a uniform `μ`-a.e. norm bound on `f` over `A`. -/
theorem norm_partitionAvg_le_of_ae_on (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts)
    {f : T →ₘ[μ] W} {C : ℝ} (hf : ∀ᵐ t ∂μ, t ∈ A → ‖f t‖ ≤ C) :
    ‖partitionAvg K A f‖ ≤ C := by
  have hnorm_int : ‖∫ t in A, f t ∂μ‖ ≤ C * μ.real A :=
    norm_setIntegral_le_of_norm_le_const_ae' (K.measure_lt_top A hA) hf
  have hpos : 0 < μ.real A := K.measureReal_pos hA
  rw [partitionAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    (μ.real A)⁻¹ * ‖∫ t in A, f t ∂μ‖ ≤ (μ.real A)⁻¹ * (C * μ.real A) :=
      mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hpos.le)
    _ = C := by
      rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

omit [NormedSpace 𝕜 W] in
/-- Norm bound on `partitionProj μ K f` from a global `μ`-a.e. bound `‖f t‖ ≤ C`. -/
theorem norm_partitionProj_le_of_ae (K : MeasurablePartition μ) {f : T →ₘ[μ] W} {C : ℝ}
    (hf : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) :
    ∀ᵐ t ∂μ, ‖(partitionProj μ K f : T → W) t‖ ≤ C := by
  filter_upwards [partitionProj_ae_eq_on_atom K f, K.ae_mem_parts] with t hproj ⟨A, hA, htA⟩
  rw [hproj A hA htA]
  exact norm_partitionAvg_le_of_ae_on K hA (hf.mono fun _ ht _ ↦ ht)

omit [NormedSpace 𝕜 W] in
/-- Pointwise norm bound on `partitionProj μ K f` on each atom `A ∈ K.parts`, decomposed over
an exceptional measurable set `E` and its complement. -/
theorem norm_partitionProj_le_add_of_ae_split (K : MeasurablePartition μ)
    {f : T →ₘ[μ] W} {E : Set T} (hE : MeasurableSet E) {M δ : ℝ}
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hfδ : ∀ᵐ t ∂μ, t ∈ Eᶜ → ‖f t‖ ≤ δ) :
    ∀ᵐ t ∂μ, ∀ A ∈ K.parts, t ∈ A →
      ‖(partitionProj μ K f : T → W) t‖ ≤
        (μ.real A)⁻¹ * (μ.real (A ∩ E) * M + μ.real (A \ E) * δ) := by
  have hfin : μ Set.univ < ⊤ := by
    have hsub : Set.univ ⊆ (Set.univ \ ⋃ A ∈ K.parts, A) ∪ ⋃ A ∈ K.parts, A := by
      intro t _
      by_cases h : t ∈ ⋃ A ∈ K.parts, A
      · exact Or.inr h
      · exact Or.inl ⟨Set.mem_univ t, h⟩
    calc
      μ Set.univ ≤ μ ((Set.univ \ ⋃ A ∈ K.parts, A) ∪ ⋃ A ∈ K.parts, A) :=
        measure_mono hsub
      _ ≤ μ (Set.univ \ ⋃ A ∈ K.parts, A) + μ (⋃ A ∈ K.parts, A) := measure_union_le _ _
      _ = 0 + μ (⋃ A ∈ K.parts, A) := by rw [K.ae_cover]
      _ = μ (⋃ A ∈ K.parts, A) := zero_add _
      _ ≤ ∑ A ∈ K.parts, μ A := measure_biUnion_finset_le K.parts id
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun A hA ↦ K.measure_lt_top A hA
  have hint : Integrable (f : T → W) μ := by
    have : IsFiniteMeasure μ := ⟨hfin⟩
    exact ⟨f.aestronglyMeasurable, HasFiniteIntegral.of_bounded hfM⟩
  filter_upwards [partitionProj_ae_eq_on_atom K f] with t hproj A hA htA
  rw [hproj A hA htA, partitionAvg_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (K.measureReal_pos hA).le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (K.measureReal_pos hA).le)
  have hsplit : A = (A ∩ E) ∪ (A \ E) := (Set.inter_union_sdiff A E).symm
  have hdisj : Disjoint (A ∩ E) (A \ E) :=
    Set.disjoint_left.mpr fun _ hxE hxs ↦ hxs.2 hxE.2
  have hA_int : ∫ x in A, f x ∂μ =
      ∫ x in A ∩ E, f x ∂μ + ∫ x in A \ E, f x ∂μ := by
    nth_rw 1 [hsplit]
    exact setIntegral_union hdisj ((K.measurableSet_mem A hA).diff hE)
      hint.integrableOn hint.integrableOn
  rw [hA_int]
  have h1 : ‖∫ x in A ∩ E, f x ∂μ‖ ≤ M * μ.real (A ∩ E) :=
    norm_setIntegral_le_of_norm_le_const_ae'
      ((measure_mono Set.inter_subset_left).trans_lt (K.measure_lt_top A hA))
      (hfM.mono fun x hx _ ↦ hx)
  have h2 : ‖∫ x in A \ E, f x ∂μ‖ ≤ δ * μ.real (A \ E) :=
    norm_setIntegral_le_of_norm_le_const_ae'
      ((measure_mono Set.sdiff_subset).trans_lt (K.measure_lt_top A hA))
      (hfδ.mono fun x hx hxAE ↦ hx hxAE.2)
  calc
    ‖∫ x in A ∩ E, f x ∂μ + ∫ x in A \ E, f x ∂μ‖ ≤
        ‖∫ x in A ∩ E, f x ∂μ‖ + ‖∫ x in A \ E, f x ∂μ‖ := norm_add_le _ _
    _ ≤ M * μ.real (A ∩ E) + δ * μ.real (A \ E) := add_le_add h1 h2
    _ = μ.real (A ∩ E) * M + μ.real (A \ E) * δ := by ring

omit [NormedSpace 𝕜 W] in
/-- Partition-atom Markov decomposition: away from a bad union of atoms `B` of measure at most
`r⁻¹ * μ E`, the projection `partitionProj μ K f` is bounded `μ`-a.e. by `r * M + δ`. -/
theorem partitionProj_ae_bound_on_good_atoms (K : MeasurablePartition μ)
    {f : T →ₘ[μ] W} {E : Set T} (hE : MeasurableSet E) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hfδ : ∀ᵐ t ∂μ, t ∈ Eᶜ → ‖f t‖ ≤ δ)
    {r : ℝ} (hr : 0 < r) :
    ∃ B : Set T, MeasurableSet B ∧ μ B ≤ ENNReal.ofReal (r⁻¹) * μ E ∧
      ∀ᵐ t ∂μ, t ∈ Bᶜ → ‖(partitionProj μ K f : T → W) t‖ ≤ r * M + δ := by
  classical
  let badParts := K.parts.filter (fun A ↦ r * μ.real A ≤ μ.real (A ∩ E))
  let B : Set T := ⋃ A ∈ badParts, A
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biUnion badParts fun A hA ↦
      K.measurableSet_mem A (Finset.mem_filter.mp hA).1
  have hμE_lt : μ E < ⊤ := by
    have hsub : Set.univ ⊆ (Set.univ \ ⋃ A ∈ K.parts, A) ∪ ⋃ A ∈ K.parts, A := by
      intro t _
      by_cases h : t ∈ ⋃ A ∈ K.parts, A
      · exact Or.inr h
      · exact Or.inl ⟨Set.mem_univ t, h⟩
    calc
      μ E ≤ μ Set.univ := measure_mono (Set.subset_univ E)
      _ ≤ μ ((Set.univ \ ⋃ A ∈ K.parts, A) ∪ ⋃ A ∈ K.parts, A) := measure_mono hsub
      _ ≤ μ (Set.univ \ ⋃ A ∈ K.parts, A) + μ (⋃ A ∈ K.parts, A) := measure_union_le _ _
      _ = μ (⋃ A ∈ K.parts, A) := by rw [K.ae_cover, zero_add]
      _ ≤ ∑ A ∈ K.parts, μ A := measure_biUnion_finset_le K.parts id
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun A hA ↦ K.measure_lt_top A hA
  have hB_le : μ B ≤ ENNReal.ofReal (r⁻¹) * μ E := by
    have hsum_le : ∑ A ∈ badParts, μ.real A ≤ r⁻¹ * ∑ A ∈ badParts, μ.real (A ∩ E) := by
      calc
        ∑ A ∈ badParts, μ.real A = r⁻¹ * ∑ A ∈ badParts, (r * μ.real A) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ ≤ r⁻¹ * ∑ A ∈ badParts, μ.real (A ∩ E) := by
          gcongr with A hA
          exact (Finset.mem_filter.mp hA).2
    have hdisj_bad : (badParts : Set (Set T)).PairwiseDisjoint (fun A ↦ A ∩ E) := by
      intro A₁ h₁ A₂ h₂ hne
      exact (K.pairwiseDisjoint (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne).mono
        Set.inter_subset_left Set.inter_subset_left
    have hAE_le : ∑ A ∈ badParts, μ.real (A ∩ E) ≤ μ.real E := by
      have h_enn : ∑ A ∈ badParts, μ (A ∩ E) ≤ μ E := by
        have hm : ∀ A ∈ badParts, MeasurableSet (A ∩ E) := fun A hA ↦
          (K.measurableSet_mem A (Finset.mem_filter.mp hA).1).inter hE
        rw [← measure_biUnion_finset hdisj_bad hm]
        exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
      have h_ne_top : ∀ A ∈ badParts, μ (A ∩ E) ≠ ⊤ := fun A hA ↦
        (measure_lt_top_of_subset Set.inter_subset_right hμE_lt.ne).ne
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum h_ne_top]
      exact ENNReal.toReal_mono hμE_lt.ne h_enn
    have hB_enn : μ B ≤ ∑ A ∈ badParts, μ A := measure_biUnion_finset_le badParts id
    have hB_real : μ.real B ≤ r⁻¹ * μ.real E := by
      have h1 : μ.real B ≤ ∑ A ∈ badParts, μ.real A := by
        simp only [measureReal_def]
        rw [← ENNReal.toReal_sum (fun A hA ↦
          K.measure_ne_top (Finset.mem_filter.mp hA).1)]
        exact ENNReal.toReal_mono
          (ENNReal.sum_lt_top.mpr fun A hA ↦ K.measure_lt_top A (Finset.mem_filter.mp hA).1).ne
          hB_enn
      exact h1.trans (hsum_le.trans (mul_le_mul_of_nonneg_left hAE_le (inv_nonneg.mpr hr.le)))
    have hB_lt : μ B < ⊤ :=
      hB_enn.trans_lt (ENNReal.sum_lt_top.mpr fun A hA ↦
        K.measure_lt_top A (Finset.mem_filter.mp hA).1)
    calc
      μ B = ENNReal.ofReal (μ.real B) := (ofReal_measureReal hB_lt.ne).symm
      _ ≤ ENNReal.ofReal (r⁻¹ * μ.real E) := ENNReal.ofReal_le_ofReal hB_real
      _ = ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (μ.real E) :=
        ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)
      _ = ENNReal.ofReal (r⁻¹) * μ E := by rw [ofReal_measureReal hμE_lt.ne]
  refine ⟨B, hB_meas, hB_le, ?_⟩
  filter_upwards [norm_partitionProj_le_add_of_ae_split K hE hfM hfδ,
    K.ae_mem_parts] with t hsplit ⟨A, hA, htA⟩ htBc
  have hAn : μ.real (A ∩ E) < r * μ.real A := by
    by_contra! hbad
    apply htBc
    exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hbad⟩, htA⟩
  have hA_pos : 0 < μ.real A := K.measureReal_pos hA
  have hAE_sub : μ.real (A \ E) ≤ μ.real A :=
    measureReal_mono Set.sdiff_subset (K.measure_ne_top hA)
  calc
    ‖(partitionProj μ K f : T → W) t‖ ≤
        (μ.real A)⁻¹ * (μ.real (A ∩ E) * M + μ.real (A \ E) * δ) := hsplit A hA htA
    _ ≤ (μ.real A)⁻¹ * ((r * μ.real A) * M + μ.real A * δ) := by gcongr
    _ = r * M + δ := by
      have : (μ.real A)⁻¹ * ((r * μ.real A) * M + μ.real A * δ) =
          ((μ.real A)⁻¹ * μ.real A) * (r * M + δ) := by ring
      rw [this, inv_mul_cancel₀ hA_pos.ne', one_mul]

omit [NormedSpace ℝ W] in
/-- Auxiliary F-norm smallness estimate for bounded functions whose norm is small outside a
small-measure measurable set. -/
theorem fNorm_lt_of_ae_split {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η > 0, ∃ δ > 0, ∀ g : X, ∀ E : Set T, MeasurableSet E → μ E ≤ ENNReal.ofReal η →
      (∀ᵐ t ∂μ, ‖(g : T →ₘ[μ] W) t‖ ≤ M) →
      (∀ᵐ t ∂μ, t ∈ Eᶜ → ‖(g : T →ₘ[μ] W) t‖ ≤ δ) →
      N g < ε := by
  by_cases hW : Subsingleton W
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun g _ _ _ _ _ ↦ ?_⟩
    have hg0 : g = 0 := by
      ext1
      apply AEEqFun.ext
      exact Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
    simpa [hg0] using hε
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
  obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀ : W, w₀ ≠ 0 := exists_ne (0 : W)
  let wM : W := (((M / ‖w₀‖ : ℝ) : 𝕜)) • w₀
  have hwM_norm : ‖wM‖ = M := by
    dsimp [wM]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₀_ne)]
  obtain ⟨η, hη, hη_ind⟩ := hX.exists_delta_indicator_lt wM (half_pos hε)
  have hz_tendsto : Tendsto (fun k : ℕ ↦ ‖((1 / ((k : ℝ) + 1) : ℝ) : 𝕜) • w₀‖) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ‖((1 / ((k : ℝ) + 1) : ℝ) : 𝕜) • w₀‖) =
        fun k : ℕ ↦ 1 / ((k : ℝ) + 1) * ‖w₀‖ := by
      funext k
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rw [heq]
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) * ‖w₀‖) atTop (𝓝 (0 * ‖w₀‖)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖w₀‖
    simpa using h0
  have h_unif := hX.tendsto_indicator_of_norm MeasurableSet.univ hμ
    (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : 𝕜) • w₀) hz_tendsto
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp h_unif) (ε / 2) (half_pos hε))
  let δ : ℝ := ‖((1 / ((k₀ : ℝ) + 1) : ℝ) : 𝕜) • w₀‖
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    exact mul_pos (by positivity) (norm_pos_iff.mpr hw₀_ne)
  refine ⟨η, hη, δ, hδ, fun g E hE hμE hgM hgδ ↦ ?_⟩
  have hElt : μ E < ⊤ := hμE.trans_lt ENNReal.ofReal_lt_top
  have h_mem1 : aeRestrictSet μ E hE (g : T →ₘ[μ] W) ∈ X :=
    hX.mem_of_norm_le (g := g) (aeRestrictSet_norm_le_ae μ E hE g.1)
  have h_mem2 : aeRestrictSet μ Eᶜ hE.compl (g : T →ₘ[μ] W) ∈ X :=
    hX.mem_of_norm_le (g := g) (aeRestrictSet_norm_le_ae μ Eᶜ hE.compl g.1)
  have hg_split : g = ⟨aeRestrictSet μ E hE g.1, h_mem1⟩ +
      ⟨aeRestrictSet μ Eᶜ hE.compl g.1, h_mem2⟩ := by
    ext1
    exact (aeRestrictSet_add_compl μ E hE g.1).symm
  have h1 : N ⟨aeRestrictSet μ E hE g.1, h_mem1⟩ ≤ N (hX.indicatorX E hE hElt wM) := by
    refine hX.norm_le_of_ae_le ?_
    filter_upwards [aeRestrictSet_coeFn μ E hE g.1, hgM,
      aeIndicator_norm_ae μ E hE wM] with t ht_rest htM h_ind
    rw [ht_rest, IsFAdmissible.indicatorX_coe, h_ind]
    by_cases htE : t ∈ E
    · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE, hwM_norm]
      exact htM
    · simp [htE]
  have h2 : N ⟨aeRestrictSet μ Eᶜ hE.compl g.1, h_mem2⟩ ≤
      N (hX.indicatorX Set.univ MeasurableSet.univ hμ
        (((1 / ((k₀ : ℝ) + 1) : ℝ) : 𝕜) • w₀)) := by
    refine hX.norm_le_of_ae_le ?_
    filter_upwards [aeRestrictSet_coeFn μ Eᶜ hE.compl g.1, hgδ,
      aeIndicator_norm_ae μ Set.univ MeasurableSet.univ
        (((1 / ((k₀ : ℝ) + 1) : ℝ) : 𝕜) • w₀)]
      with t ht_rest htδ h_ind
    rw [ht_rest, IsFAdmissible.indicatorX_coe, h_ind, Set.indicator_of_mem (Set.mem_univ t)]
    by_cases htEc : t ∈ Eᶜ
    · rw [Set.indicator_of_mem htEc]
      exact htδ htEc
    · simp [htEc, norm_nonneg]
  have h1_lt : N (hX.indicatorX E hE hElt wM) < ε / 2 := hη_ind E hE hElt hμE
  have h2_lt : N (hX.indicatorX Set.univ MeasurableSet.univ hμ
      (((1 / ((k₀ : ℝ) + 1) : ℝ) : 𝕜) • w₀)) < ε / 2 := by
    have hlt := hk₀ k₀ le_rfl
    rw [IsFAdmissible.indicatorX_def]
    simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hlt
  calc
    N g = N (⟨aeRestrictSet μ E hE g.1, h_mem1⟩ +
        ⟨aeRestrictSet μ Eᶜ hE.compl g.1, h_mem2⟩) := congrArg N hg_split
    _ ≤ N ⟨aeRestrictSet μ E hE g.1, h_mem1⟩ + N ⟨aeRestrictSet μ Eᶜ hE.compl g.1, h_mem2⟩ :=
        N.map_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h1_lt) (h2.trans_lt h2_lt)
    _ = ε := add_halves ε

/-- Uniform Cauchy property of the conditional averaging projections $P_K$ across all finite
measurable partitions `K`, for any sequence $\{s_n\} \subset W^M$ which is Cauchy $\mu$-almost
everywhere. -/
theorem partitionProjX_uniform_cauchy [CompleteSpace W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    {M : ℝ} (hM : 0 ≤ M) (s : ℕ → T →ₘ[μ] W)
    (hs_mem : ∀ n, s n ∈ boundedSimple 𝕜 μ W M)
    (hs_cauchy : ∀ᵐ t ∂μ, CauchySeq (fun n ↦ s n t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ K : MeasurablePartition μ,
      N (partitionProjX hX K (s n) - partitionProjX hX K (s m)) ≤ ε := by
  obtain ⟨η, hη, δ, hδ, hsplit_fn⟩ := fNorm_lt_of_ae_split hX hμ (M := 2 * M) (by positivity) hε
  let r : ℝ := δ / (2 * (2 * M + 1))
  have hr : 0 < r := by positivity
  have hmeasure_small : 0 < r * η := mul_pos hr hη
  obtain ⟨E, hE_meas, hE_lt, hE_unif⟩ := egorov_ae_cauchy hμ s hs_cauchy hmeasure_small
  obtain ⟨n₀, hn₀⟩ := hE_unif (δ / 2) (half_pos hδ)
  refine ⟨n₀, fun n hn m hm K ↦ ?_⟩
  have hsn : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖s n t‖ ≤ C := ⟨M, (hs_mem n).2⟩
  have hsm : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖s m t‖ ≤ C := ⟨M, (hs_mem m).2⟩
  have hdiff_M : ∀ᵐ t ∂μ, ‖(s n - s m : T →ₘ[μ] W) t‖ ≤ 2 * M := by
    filter_upwards [(hs_mem n).2, (hs_mem m).2, AEEqFun.coeFn_sub (s n) (s m)] with
      t htn htm hsub
    rw [hsub, Pi.sub_apply]
    calc
      ‖s n t - s m t‖ ≤ ‖s n t‖ + ‖s m t‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add htn htm
      _ = 2 * M := by ring
  have hdiff_δ : ∀ᵐ t ∂μ, t ∈ Eᶜ → ‖(s n - s m : T →ₘ[μ] W) t‖ ≤ δ / 2 := by
    filter_upwards [AEEqFun.coeFn_sub (s n) (s m)] with t hsub htEc
    rw [hsub, Pi.sub_apply]
    exact hn₀ m hm n hn t ⟨Set.mem_univ t, htEc⟩
  obtain ⟨B, hB_meas, hB_le, hB_bound⟩ :=
    partitionProj_ae_bound_on_good_atoms K hE_meas (by positivity) (half_pos hδ).le
      hdiff_M hdiff_δ hr
  have hμB_le_η : μ B ≤ ENNReal.ofReal η := by
    calc
      μ B ≤ ENNReal.ofReal (r⁻¹) * μ E := hB_le
      _ ≤ ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (r * η) :=
        mul_le_mul_of_nonneg_left hE_lt.le (by positivity)
      _ = ENNReal.ofReal (r⁻¹ * (r * η)) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)).symm
      _ = ENNReal.ofReal η := by
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hproj_sub : partitionProjX hX K (s n) - partitionProjX hX K (s m) =
      partitionProjX hX K (s n - s m) := by
    ext1
    exact (partitionProj_sub K hsn hsm).symm
  rw [hproj_sub]
  refine (hsplit_fn (partitionProjX hX K (s n - s m)) B hB_meas hμB_le_η ?_ ?_).le
  · exact norm_partitionProj_le_of_ae K hdiff_M
  · filter_upwards [hB_bound] with t ht htBc
    have h1 := ht htBc
    have h_rM : r * (2 * M) ≤ δ / 2 := by
      have hpos : 0 < 2 * M + 1 := by positivity
      have hmul : r * (2 * M) = (δ / 2) * ((2 * M) / (2 * M + 1)) := by
        dsimp [r]
        have hne : (2 * M + 1 : ℝ) ≠ 0 := hpos.ne'
        field_simp [hne]
      rw [hmul]
      calc
        (δ / 2) * ((2 * M) / (2 * M + 1)) ≤ (δ / 2) * 1 := by
          gcongr
          rw [div_le_one hpos]
          linarith
        _ = δ / 2 := mul_one _
    calc
      ‖(partitionProjX hX K (s n - s m) : T →ₘ[μ] W) t‖ ≤ r * (2 * M) + δ / 2 := h1
      _ ≤ δ / 2 + δ / 2 := add_le_add h_rM le_rfl
      _ = δ := add_halves δ

/-! ### Bounded Simple Approximation and Convergence in Measure -/

omit [NormedSpace 𝕜 W] in
/-- Rescaling a vector to norm at most `2M` whenever its norm exceeds `4M` stays strictly closer
to any vector `v` with `‖v‖ ≤ M` than the original vector. -/
theorem norm_rescale_sub_lt_of_norm_gt {w v : W} {M : ℝ} (hM : 0 ≤ M) (hv : ‖v‖ ≤ M)
    (hw : 4 * M < ‖w‖) :
    ‖((2 * M / ‖w‖ : ℝ) • w) - v‖ < ‖w - v‖ := by
  have hw_pos : 0 < ‖w‖ := (mul_nonneg (by positivity) hM).trans_lt hw
  have h_rescaled_norm : ‖(2 * M / ‖w‖ : ℝ) • w‖ = 2 * M := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
  calc
    ‖((2 * M / ‖w‖ : ℝ) • w) - v‖ ≤ ‖((2 * M / ‖w‖ : ℝ) • w)‖ + ‖v‖ := norm_sub_le _ _
    _ = 2 * M + ‖v‖ := by rw [h_rescaled_norm]
    _ ≤ 3 * M := by linarith
    _ < ‖w‖ - M := by linarith
    _ ≤ ‖w‖ - ‖v‖ := by linarith
    _ ≤ ‖w - v‖ := norm_sub_norm_le w v

omit [NormedSpace ℝ W] in
/-- Every `MeasureTheory.SimpleFunc T W` on a finite measure space lies in
`simpleFiniteSupport 𝕜 μ W` as an `AEEqFun`. -/
theorem simpleFunc_toAEEqFun_mem_simpleFiniteSupport (hμ : μ Set.univ < ⊤)
    (s : SimpleFunc T W) :
    AEEqFun.mk s s.stronglyMeasurable.aestronglyMeasurable ∈ simpleFiniteSupport 𝕜 μ W := by
  classical
  have hsum : AEEqFun.mk s s.stronglyMeasurable.aestronglyMeasurable =
      ∑ w ∈ s.range, aeIndicator μ (s ⁻¹' {w}) (s.measurableSet_fiber w) w := by
    apply AEEqFun.ext
    have hall : ∀ᵐ t ∂μ, ∀ w ∈ (s.range : Set W),
        (aeIndicator μ (s ⁻¹' {w}) (s.measurableSet_fiber w) w : T → W) t =
          (s ⁻¹' {w}).indicator (fun _ ↦ w) t := by
      rw [ae_ball_iff s.range.countable_toSet]
      intro w _
      exact aeIndicator_coeFn μ (s ⁻¹' {w}) (s.measurableSet_fiber w) w
    filter_upwards [AEEqFun.coeFn_mk s s.stronglyMeasurable.aestronglyMeasurable,
      coeFn_finset_sum_ae s.range (fun w ↦ aeIndicator μ (s ⁻¹' {w}) (s.measurableSet_fiber w) w),
      hall] with t hmk hcoe hall_t
    rw [hmk, hcoe]
    rw [Finset.sum_eq_single (s t)]
    · rw [hall_t (s t) (s.mem_range_self t), Set.indicator_of_mem]
      exact Set.mem_preimage.mpr rfl
    · intro w hw hne
      rw [hall_t w hw, Set.indicator_of_notMem]
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using hne.symm
    · intro hnot
      exact (hnot (s.mem_range_self t)).elim
  rw [hsum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  exact aeIndicator_mem_simpleFiniteSupport 𝕜 μ W
    (s.measurableSet_fiber w) ((measure_mono (Set.subset_univ _)).trans_lt hμ) w

omit [NormedSpace ℝ W] in
private theorem tendsto_fNorm_of_boundedSimple_ae
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (f : X) {M : ℝ} (hM : 0 ≤ M)
    (hf_bound : ∀ᵐ t ∂μ, ‖(f : T →ₘ[μ] W) t‖ ≤ M)
    (w : ℕ → T →ₘ[μ] W) (hw_mem : ∀ n, w n ∈ boundedSimple 𝕜 μ W (4 * M))
    (hw_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ w n t) atTop (𝓝 ((f : T →ₘ[μ] W) t))) :
    Tendsto (fun n ↦ N (⟨w n, hX.simple_le (hw_mem n).1⟩ - f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, δ, hδ, hsplit_fn⟩ :=
    fNorm_lt_of_ae_split hX hμ (M := 5 * M) (by positivity) hε
  obtain ⟨E, hE_meas, hE_lt, hE_unif⟩ := egorov_ae_tendsto hμ w (f : T →ₘ[μ] W) hw_ae hη
  obtain ⟨n₀, hn₀⟩ := hE_unif δ hδ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hgM : ∀ᵐ t ∂μ, ‖((⟨w n, hX.simple_le (hw_mem n).1⟩ - f : X) : T →ₘ[μ] W) t‖ ≤ 5 * M := by
    filter_upwards [(hw_mem n).2, hf_bound,
      AEEqFun.coeFn_sub (w n) (f : T →ₘ[μ] W)] with t hwn hft hsub
    change ‖(w n - (f : T →ₘ[μ] W)) t‖ ≤ 5 * M
    rw [hsub, Pi.sub_apply]
    calc
      ‖w n t - (f : T →ₘ[μ] W) t‖ ≤ ‖w n t‖ + ‖(f : T →ₘ[μ] W) t‖ := norm_sub_le _ _
      _ ≤ 4 * M + M := add_le_add hwn hft
      _ = 5 * M := by ring
  have hgδ : ∀ᵐ t ∂μ, t ∈ Eᶜ →
      ‖((⟨w n, hX.simple_le (hw_mem n).1⟩ - f : X) : T →ₘ[μ] W) t‖ ≤ δ := by
    filter_upwards [AEEqFun.coeFn_sub (w n) (f : T →ₘ[μ] W)] with t hsub htEc
    change ‖(w n - (f : T →ₘ[μ] W)) t‖ ≤ δ
    rw [hsub, Pi.sub_apply]
    exact hn₀ n hn t ⟨Set.mem_univ t, htEc⟩
  have hlt := hsplit_fn (⟨w n, hX.simple_le (hw_mem n).1⟩ - f) E hE_meas hE_lt.le hgM hgδ
  simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hlt

/-- Every $\mu$-essentially bounded $f \in X$ with $\|f(t)\| \le M$ $\mu$-a.e. can be approximated
$\mu$-a.e. and in $F$-norm by a sequence $\{w_n\} \subset W^{4M}$. -/
theorem exists_boundedSimple_ae_and_fNorm_tendsto
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (f : X) {M : ℝ} (hM : 0 ≤ M)
    (hf_bound : ∀ᵐ t ∂μ, ‖(f : T →ₘ[μ] W) t‖ ≤ M) :
    ∃ (w : ℕ → T →ₘ[μ] W) (hw_mem : ∀ n, w n ∈ boundedSimple 𝕜 μ W (4 * M)),
      (∀ᵐ t ∂μ, Tendsto (fun n ↦ w n t) atTop (𝓝 ((f : T →ₘ[μ] W) t))) ∧
      Tendsto (fun n ↦ N (⟨w n, hX.simple_le (hw_mem n).1⟩ - f)) atTop (𝓝 0) := by
  let sf : ℕ → SimpleFunc T W := (f : T →ₘ[μ] W).stronglyMeasurable.approxBounded (4 * M)
  let w : ℕ → T →ₘ[μ] W := fun n ↦ AEEqFun.mk (sf n) (sf n).stronglyMeasurable.aestronglyMeasurable
  have hw_mem : ∀ n, w n ∈ boundedSimple 𝕜 μ W (4 * M) := by
    intro n
    refine ⟨simpleFunc_toAEEqFun_mem_simpleFiniteSupport hμ (sf n), ?_⟩
    filter_upwards [AEEqFun.coeFn_mk (sf n) (sf n).stronglyMeasurable.aestronglyMeasurable]
      with t ht
    rw [ht]
    exact (f : T →ₘ[μ] W).stronglyMeasurable.norm_approxBounded_le (by positivity) n t
  have hw_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ w n t) atTop (𝓝 ((f : T →ₘ[μ] W) t)) := by
    have h4M : ∀ᵐ t ∂μ, ‖(f : T →ₘ[μ] W) t‖ ≤ 4 * M :=
      hf_bound.mono fun t ht ↦ ht.trans (by linarith)
    have h_approx := (f : T →ₘ[μ] W).stronglyMeasurable.tendsto_approxBounded_ae h4M
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, w n t = sf n t := by
      rw [ae_all_iff]
      intro n
      exact AEEqFun.coeFn_mk (sf n) (sf n).stronglyMeasurable.aestronglyMeasurable
    filter_upwards [h_approx, hall] with t ht_approx ht_eq
    exact ht_approx.congr fun n ↦ (ht_eq n).symm
  exact ⟨w, hw_mem, hw_ae, tendsto_fNorm_of_boundedSimple_ae hX hμ f hM hf_bound w hw_mem hw_ae⟩

omit [NormedSpace ℝ W] in
/-- Convergence to `f` in $F$-norm inside an $F$-admissible space implies convergence in
`μ`-measure. -/
theorem tendstoInMeasure_of_tendsto_fNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (fn : ℕ → X) (f : X) (hfn : Tendsto (fun n ↦ N (fn n - f)) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ↦ (fn n : T →ₘ[μ] W)) atTop (f : T →ₘ[μ] W) := by
  by_cases hW : Subsingleton W
  · intro ε hε
    have h0 : ∀ n, {x : T | ε ≤ edist ((fn n : T →ₘ[μ] W) x) ((f : T →ₘ[μ] W) x)} = ∅ := by
      intro n
      ext x
      have hed : edist ((fn n : T →ₘ[μ] W) x) ((f : T →ₘ[μ] W) x) = 0 := by
        rw [Subsingleton.elim ((fn n : T →ₘ[μ] W) x) ((f : T →ₘ[μ] W) x), edist_self]
      simp [hed, hε.ne']
    have h0' : (fun n ↦ μ {x : T | ε ≤ edist ((fn n : T →ₘ[μ] W) x) ((f : T →ₘ[μ] W) x)}) =
        fun _ ↦ 0 := by
      funext n
      rw [h0 n, measure_empty]
    simp [h0']
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
  obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀ : W, w₀ ≠ 0 := exists_ne (0 : W)
  rw [tendstoInMeasure_iff_norm]
  intro d hd
  let z : W := (((d / ‖w₀‖ : ℝ) : 𝕜)) • w₀
  have hz_ne : z ≠ 0 := by
    dsimp [z]
    refine smul_ne_zero ?_ hw₀_ne
    rw [RCLike.ofReal_ne_zero]
    exact div_ne_zero hd.ne' (norm_ne_zero_iff.mpr hw₀_ne)
  have hz_norm : ‖z‖ = d := by
    dsimp [z]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₀_ne)]
  let A : ℕ → Set T := fun n ↦ {t : T | d ≤ ‖(fn n : T →ₘ[μ] W) t - (f : T →ₘ[μ] W) t‖}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    ((fn n : T →ₘ[μ] W).stronglyMeasurable.sub
      (f : T →ₘ[μ] W).stronglyMeasurable).norm.measurable measurableSet_Ici
  have hA_lt : ∀ n, μ (A n) < ⊤ := fun n ↦ (measure_mono (Set.subset_univ _)).trans_lt hμ
  rw [← hX.tendsto_indicator_iff_measure A hA_meas hA_lt hz_ne]
  refine squeeze_zero (fun n ↦ N.apply_nonneg _) (fun n ↦ ?_) hfn
  refine hX.norm_le_of_ae_le ?_
  filter_upwards [aeIndicator_norm_ae μ (A n) (hA_meas n) z,
    AEEqFun.coeFn_sub (fn n : X).1 (f : X).1] with t hind hsub
  rw [hind]
  change (A n).indicator (fun _ ↦ ‖z‖) t ≤ ‖((fn n).1 - f.1 : T →ₘ[μ] W) t‖
  rw [hsub, Pi.sub_apply]
  by_cases htA : t ∈ A n
  · rw [Set.indicator_of_mem htA, hz_norm]
    exact htA
  · rw [Set.indicator_of_notMem htA]
    exact norm_nonneg _

omit [NormedSpace ℝ W] in
/-- Every $F$-norm convergent sequence in an $F$-admissible space has a subsequence converging
`μ`-almost everywhere to its limit. -/
theorem exists_subseq_ae_tendsto_of_tendsto_fNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (fn : ℕ → X) (f : X) (hfn : Tendsto (fun n ↦ N (fn n - f)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ t ∂μ, Tendsto (fun k ↦ (fn (ns k) : T →ₘ[μ] W) t) atTop (𝓝 ((f : T →ₘ[μ] W) t)) :=
  (tendstoInMeasure_of_tendsto_fNorm hX hμ fn f hfn).exists_seq_tendsto_ae

/-! ### Limit Characterization, Continuity, Invariance, and Compact Uniform Approximation -/

/-- For any bounded simple sequence $\{w_n\} \subset W^{4M}$ converging $\mu$-a.e. to $f$,
$P_K(w_n) \to P_K(f)$ in $F$-norm. -/
theorem tendsto_partitionProjX_of_boundedSimple_ae
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N)
    (K : MeasurablePartition μ) (f : T →ₘ[μ] W) {M : ℝ}
    (w : ℕ → T →ₘ[μ] W) (hw_mem : ∀ n, w n ∈ boundedSimple 𝕜 μ W (4 * M))
    (hw_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ w n t) atTop (𝓝 (f t))) :
    Tendsto (fun n ↦ N (partitionProjX hX K (w n) - partitionProjX hX K f)) atTop (𝓝 0) := by
  by_cases hW : Subsingleton W
  · have h0 : ∀ n, partitionProjX hX K (w n) - partitionProjX hX K f = 0 := by
      intro n
      ext1
      apply AEEqFun.ext
      exact Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
    simp [h0]
  have hw_avg : ∀ A ∈ K.parts, Tendsto (fun n ↦ partitionAvg K A (w n)) atTop
      (𝓝 (partitionAvg K A f)) := by
    intro A hA
    simp_rw [partitionAvg_def]
    refine tendsto_const_nhds.smul ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * M)
      (fun n ↦ (w n).aestronglyMeasurable.restrict) ?_ ?_ ?_
    · have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using K.measure_lt_top A hA⟩
      exact integrable_const (4 * M)
    · intro n
      exact ae_restrict_of_ae (hw_mem n).2
    · exact ae_restrict_of_ae hw_ae
  have hproj_sub (n : ℕ) :
      partitionProjX hX K (w n) - partitionProjX hX K f =
        ∑ A ∈ K.parts,
          if hA : A ∈ K.parts then
            hX.indicatorX A (K.measurableSet_mem A hA) (K.measure_lt_top A hA)
              (partitionAvg K A (w n) - partitionAvg K A f)
          else 0 := by
    ext1
    rw [Submodule.coe_sub, partitionProjX_coe, partitionProjX_coe,
      partitionProj_eq_sum, partitionProj_eq_sum, Submodule.coe_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hA), dite_eq_left_of_eq_true (eq_true hA)]
    change aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A (w n)) -
        aeIndicator μ A (K.measurableSet_mem A hA) (partitionAvg K A f) =
      ((if hA' : A ∈ K.parts then
        hX.indicatorX A (K.measurableSet_mem A hA') (K.measure_lt_top A hA')
          (partitionAvg K A (w n) - partitionAvg K A f)
        else 0 : X) : T →ₘ[μ] W)
    rw [dite_eq_left_of_eq_true (eq_true hA), IsFAdmissible.indicatorX_coe, aeIndicator_sub]
  have hterm (A : Set T) :
      Tendsto (fun n ↦ N (if hA : A ∈ K.parts then
        hX.indicatorX A (K.measurableSet_mem A hA) (K.measure_lt_top A hA)
          (partitionAvg K A (w n) - partitionAvg K A f) else 0)) atTop (𝓝 0) := by
    by_cases hA : A ∈ K.parts
    · have hlim : Tendsto (fun n ↦ ‖partitionAvg K A (w n) - partitionAvg K A f‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          ((tendsto_sub_nhds_zero_iff).mpr (hw_avg A hA))
      have hind := hX.tendsto_indicator_of_norm (K.measurableSet_mem A hA) (K.measure_lt_top A hA)
        (fun n ↦ partitionAvg K A (w n) - partitionAvg K A f) hlim
      refine hind.congr fun n ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true hA), IsFAdmissible.indicatorX_def]
    · simp [dite_eq_right_of_eq_false (eq_false hA)]
  have hsum_tendsto :
      Tendsto (fun n ↦ ∑ A ∈ K.parts, N (if hA : A ∈ K.parts then
        hX.indicatorX A (K.measurableSet_mem A hA) (K.measure_lt_top A hA)
          (partitionAvg K A (w n) - partitionAvg K A f) else 0)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum K.parts fun A _ ↦ hterm A
  refine squeeze_zero (fun n ↦ N.apply_nonneg _) (fun n ↦ ?_) hsum_tendsto
  rw [hproj_sub n]
  exact N.map_finset_sum_le K.parts _

/-- Uniqueness of the limit of conditional averaging projections: if $\{w_n\}, \{z_n\} \subset
W^{4M}$ both converge $\mu$-a.e. to $f$, then $\{P_K(w_n)\}$ and $\{P_K(z_n)\}$ converge to the
same limit $P_K(f)$ in $F$-norm. -/
theorem partitionProjX_limit_unique_of_boundedSimple_ae
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N)
    (K : MeasurablePartition μ) (f : T →ₘ[μ] W) {M : ℝ}
    (w z : ℕ → T →ₘ[μ] W)
    (hw_mem : ∀ n, w n ∈ boundedSimple 𝕜 μ W (4 * M))
    (hz_mem : ∀ n, z n ∈ boundedSimple 𝕜 μ W (4 * M))
    (hw_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ w n t) atTop (𝓝 (f t)))
    (hz_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ z n t) atTop (𝓝 (f t))) :
    Tendsto (fun n ↦ N (partitionProjX hX K (w n) - partitionProjX hX K (z n))) atTop (𝓝 0) := by
  have hw := tendsto_partitionProjX_of_boundedSimple_ae hX K f w hw_mem hw_ae
  have hz := tendsto_partitionProjX_of_boundedSimple_ae hX K f z hz_mem hz_ae
  refine squeeze_zero (fun n ↦ N.apply_nonneg _) (fun n ↦ ?_) (by simpa using hw.add hz)
  have hsub := N.sub_le (partitionProjX hX K (w n)) (partitionProjX hX K f)
    (partitionProjX hX K (z n))
  rw [N.map_sub_rev (partitionProjX hX K f) (partitionProjX hX K (z n))] at hsub
  exact hsub

/-- Uniform equicontinuity of the family $\{P_G\}_G$ of conditional averaging projections on
uniformly $\mu$-essentially bounded subsets of an $F$-admissible space. -/
private theorem exists_fNorm_delta_partitionProjX_sub_lt
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ γ > 0, ∀ (f g : X),
      (∀ᵐ t ∂μ, ‖(f : T →ₘ[μ] W) t‖ ≤ M) →
      (∀ᵐ t ∂μ, ‖(g : T →ₘ[μ] W) t‖ ≤ M) →
      N (f - g) < γ →
      ∀ G : MeasurablePartition μ,
        N (partitionProjX hX G (f : T →ₘ[μ] W) - partitionProjX hX G (g : T →ₘ[μ] W)) < ε := by
  by_cases hW : Subsingleton W
  · refine ⟨1, zero_lt_one, fun f g _ _ _ G ↦ ?_⟩
    have h0 : partitionProjX hX G (f : T →ₘ[μ] W) - partitionProjX hX G (g : T →ₘ[μ] W) = 0 := by
      ext1
      apply AEEqFun.ext
      exact Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
    simpa [h0] using hε
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
  obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀ : W, w₀ ≠ 0 := exists_ne (0 : W)
  obtain ⟨η, hη, δ, hδ, hsplit_fn⟩ :=
    fNorm_lt_of_ae_split hX hμ (M := 2 * M) (by positivity) hε
  let r : ℝ := δ / (2 * (2 * M + 1))
  have hr : 0 < r := by positivity
  let z : W := ((((δ / 2) / ‖w₀‖ : ℝ) : 𝕜)) • w₀
  have hz_ne : z ≠ 0 := by
    dsimp [z]
    refine smul_ne_zero ?_ hw₀_ne
    rw [RCLike.ofReal_ne_zero]
    exact div_ne_zero (half_pos hδ).ne' (norm_ne_zero_iff.mpr hw₀_ne)
  have hz_norm : ‖z‖ = δ / 2 := by
    dsimp [z]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hex_γ : ∃ γ > 0, ∀ (E : Set T) (hE : MeasurableSet E),
      N (hX.indicatorX E hE ((measure_mono (Set.subset_univ E)).trans_lt hμ) z) < γ →
      μ E ≤ ENNReal.ofReal (r * η) := by
    by_contra! hcontra
    have hex : ∀ n : ℕ, ∃ (E : Set T) (hE : MeasurableSet E),
        N (hX.indicatorX E hE ((measure_mono (Set.subset_univ E)).trans_lt hμ) z) <
          1 / (n + 1 : ℝ) ∧
        ENNReal.ofReal (r * η) < μ E := by
      intro n
      exact hcontra (1 / (n + 1 : ℝ)) (by positivity)
    choose E hE hN_lt hμ_gt using hex
    have hE_lt : ∀ n, μ (E n) < ⊤ := fun n ↦ (measure_mono (Set.subset_univ _)).trans_lt hμ
    have hN_tendsto : Tendsto (fun n ↦ N ⟨aeIndicator μ (E n) (hE n) z,
        hX.simple_le (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W (hE n) (hE_lt n) z)⟩)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ N.apply_nonneg _) (fun n ↦ (hN_lt n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hμ_tendsto := (hX.tendsto_indicator_iff_measure E hE hE_lt hz_ne).mp hN_tendsto
    rw [ENNReal.tendsto_atTop_zero] at hμ_tendsto
    obtain ⟨n₀, hn₀⟩ :=
      hμ_tendsto (ENNReal.ofReal (r * η)) (ENNReal.ofReal_pos.mpr (mul_pos hr hη))
    exact (hn₀ n₀ le_rfl).not_gt (hμ_gt n₀)
  obtain ⟨γ, hγ, hγ_meas⟩ := hex_γ
  refine ⟨γ, hγ, fun f g hf_bound hg_bound hfg G ↦ ?_⟩
  have hproj_diff :
      partitionProjX hX G (f : T →ₘ[μ] W) - partitionProjX hX G (g : T →ₘ[μ] W) =
        partitionProjX hX G ((f : T →ₘ[μ] W) - (g : T →ₘ[μ] W)) := by
    ext1
    exact (partitionProj_sub G ⟨M, hf_bound⟩ ⟨M, hg_bound⟩).symm
  rw [hproj_diff]
  let E : Set T := {t : T | δ / 2 ≤ ‖(f : T →ₘ[μ] W) t - (g : T →ₘ[μ] W) t‖}
  have hE_meas : MeasurableSet E :=
    ((f : T →ₘ[μ] W).stronglyMeasurable.sub
      (g : T →ₘ[μ] W).stronglyMeasurable).norm.measurable measurableSet_Ici
  have h_ind_le :
      N (hX.indicatorX E hE_meas ((measure_mono (Set.subset_univ E)).trans_lt hμ) z) ≤
        N (f - g) := by
    refine hX.norm_le_of_ae_le ?_
    filter_upwards [aeIndicator_norm_ae μ E hE_meas z,
      AEEqFun.coeFn_sub f.1 g.1] with t hind hsub
    rw [IsFAdmissible.indicatorX_coe, hind]
    change E.indicator (fun _ ↦ ‖z‖) t ≤ ‖(f.1 - g.1 : T →ₘ[μ] W) t‖
    rw [hsub, Pi.sub_apply]
    by_cases htE : t ∈ E
    · rw [Set.indicator_of_mem htE, hz_norm]
      exact htE
    · rw [Set.indicator_of_notMem htE]
      exact norm_nonneg _
  have hμE : μ E ≤ ENNReal.ofReal (r * η) := hγ_meas E hE_meas (h_ind_le.trans_lt hfg)
  have hdiff_M : ∀ᵐ t ∂μ, ‖((f : T →ₘ[μ] W) - (g : T →ₘ[μ] W)) t‖ ≤ 2 * M := by
    filter_upwards [hf_bound, hg_bound,
      AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (g : T →ₘ[μ] W)] with t h1 h2 hsub
    rw [hsub, Pi.sub_apply]
    calc
      ‖(f : T →ₘ[μ] W) t - (g : T →ₘ[μ] W) t‖ ≤
          ‖(f : T →ₘ[μ] W) t‖ + ‖(g : T →ₘ[μ] W) t‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  have hdiff_δ : ∀ᵐ t ∂μ, t ∈ Eᶜ → ‖((f : T →ₘ[μ] W) - (g : T →ₘ[μ] W)) t‖ ≤ δ / 2 := by
    filter_upwards [AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (g : T →ₘ[μ] W)] with t hsub htEc
    rw [hsub, Pi.sub_apply]
    have hlt : ‖(f : T →ₘ[μ] W) t - (g : T →ₘ[μ] W) t‖ < δ / 2 := by
      simpa [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using htEc
    exact hlt.le
  obtain ⟨B, hB_meas, hB_le, hB_bound⟩ :=
    partitionProj_ae_bound_on_good_atoms G hE_meas (by positivity) (half_pos hδ).le
      hdiff_M hdiff_δ hr
  have hμB_le_η : μ B ≤ ENNReal.ofReal η := by
    calc
      μ B ≤ ENNReal.ofReal (r⁻¹) * μ E := hB_le
      _ ≤ ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (r * η) :=
        mul_le_mul_of_nonneg_left hμE (by positivity)
      _ = ENNReal.ofReal (r⁻¹ * (r * η)) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)).symm
      _ = ENNReal.ofReal η := by
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  exact hsplit_fn (partitionProjX hX G ((f : T →ₘ[μ] W) - (g : T →ₘ[μ] W)))
    B hB_meas hμB_le_η (norm_partitionProj_le_of_ae G hdiff_M) (by
      filter_upwards [hB_bound] with t ht htBc
      have h1 := ht htBc
      have h_rM : r * (2 * M) ≤ δ / 2 := by
        have hpos : 0 < 2 * M + 1 := by positivity
        have hmul : r * (2 * M) = (δ / 2) * ((2 * M) / (2 * M + 1)) := by
          dsimp [r]
          have hne : (2 * M + 1 : ℝ) ≠ 0 := hpos.ne'
          field_simp [hne]
        rw [hmul]
        calc
          (δ / 2) * ((2 * M) / (2 * M + 1)) ≤ (δ / 2) * 1 := by
            gcongr
            rw [div_le_one hpos]
            linarith
          _ = δ / 2 := mul_one _
      calc
        ‖(partitionProjX hX G ((f : T →ₘ[μ] W) - (g : T →ₘ[μ] W)) : T →ₘ[μ] W) t‖ ≤
            r * (2 * M) + δ / 2 := h1
        _ ≤ δ / 2 + δ / 2 := add_le_add h_rM le_rfl
        _ = δ := add_halves δ)

/-- Continuity of $P_K$ on uniformly $\mu$-essentially bounded sequences converging in $F$-norm. -/
theorem tendsto_partitionProjX_of_norm_le {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (K : MeasurablePartition μ) (fn : ℕ → X) (f : X) {M : ℝ} (hM : 0 ≤ M)
    (hfn_bound : ∀ n, ∀ᵐ t ∂μ, ‖(fn n : T →ₘ[μ] W) t‖ ≤ M)
    (hf_bound : ∀ᵐ t ∂μ, ‖(f : T →ₘ[μ] W) t‖ ≤ M)
    (hfn : Tendsto (fun n ↦ N (fn n - f)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ N (partitionProjX hX K (fn n : T →ₘ[μ] W) -
      partitionProjX hX K (f : T →ₘ[μ] W))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨γ, hγ, hγ_unif⟩ := exists_fNorm_delta_partitionProjX_sub_lt hX hμ hM hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hfn) γ hγ)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hfg : N (fn n - f) < γ := by
    simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hn₀ n hn
  have hlt := hγ_unif (fn n) f (hfn_bound n) hf_bound hfg K
  simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hlt

/-- Continuity of `partitionProjWithFNorm hX K` on every uniformly $\mu$-essentially bounded
subset `{x : WithFNorm N | ∀ᵐ t ∂μ, ‖(x.val : T →ₘ[μ] W) t‖ ≤ M}`. -/
theorem continuousOn_partitionProjWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (K : MeasurablePartition μ) {M : ℝ} (hM : 0 ≤ M) :
    ContinuousOn (partitionProjWithFNorm hX K)
      {x : WithFNorm N | ∀ᵐ t ∂μ, ‖(x.val : T →ₘ[μ] W) t‖ ≤ M} := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨γ, hγ, hγ_unif⟩ := exists_fNorm_delta_partitionProjX_sub_lt hX hμ hM hε
  refine ⟨γ, hγ, fun y hy hdy ↦ ?_⟩
  exact hγ_unif y.val x.val hy hx hdy K

omit [NormedSpace 𝕜 W] in
/-- If `s` is a simple function constant on the atoms of a partition `K`, and `G` is a refinement
of `K` (`K ≤ G`), then $P_G(s) = s$. -/
theorem partitionProj_eq_self_of_le [CompleteSpace W]
    (K G : MeasurablePartition μ) (hKG : K ≤ G)
    (w : Set T → W) :
    partitionProj μ G
        (∑ A ∈ K.parts,
          if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0) =
      ∑ A ∈ K.parts,
        if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0 := by
  classical
  let s : T →ₘ[μ] W := ∑ A ∈ K.parts,
    if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0
  have hs_ae : ∀ᵐ t ∂μ, ∀ A ∈ K.parts, t ∈ A → (s : T → W) t = w A := by
    have hall : ∀ᵐ t ∂μ, ∀ A ∈ (K.parts : Set (Set T)),
        ((if hA : A ∈ K.parts then
          aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0 : T →ₘ[μ] W) : T → W) t =
        A.indicator (fun _ ↦ w A) t := by
      rw [ae_ball_iff K.parts.countable_toSet]
      intro A hA
      filter_upwards [aeIndicator_coeFn μ A (K.measurableSet_mem A hA) (w A)] with t ht
      simpa [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hA))] using ht
    filter_upwards [coeFn_finset_sum_ae K.parts (fun A ↦
      if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0),
      hall] with t hsum hall_t A hA htA
    dsimp [s]
    rw [hsum, Finset.sum_eq_single A]
    · rw [hall_t A hA, Set.indicator_of_mem htA]
    · intro B hB hBA
      rw [hall_t B hB, Set.indicator_of_notMem]
      exact fun htB ↦ hBA (K.eq_of_mem_of_mem hB hA htB htA)
    · intro hnot
      exact (hnot hA).elim
  have havg : ∀ B ∈ G.parts, ∃ A ∈ K.parts, μ (B \ A) = 0 ∧ partitionAvg G B s = w A := by
    intro B hB
    obtain ⟨A, hA, hBA⟩ := hKG B hB
    refine ⟨A, hA, hBA, ?_⟩
    have hnot_diff : ∀ᵐ t ∂μ, t ∉ B \ A := by
      rw [ae_iff]
      have hset : {a : T | ¬a ∉ B \ A} = B \ A := by ext a; simp
      rw [hset]
      exact hBA
    have hs_on_B : ∀ᵐ t ∂μ, t ∈ B → (s : T → W) t = w A := by
      filter_upwards [hs_ae, hnot_diff] with t hst htdiff htB
      have htA : t ∈ A := by
        by_contra htnA
        exact htdiff ⟨htB, htnA⟩
      exact hst A hA htA
    have hcongr : ∫ t in B, (s : T → W) t ∂μ = ∫ t in B, (fun _ ↦ w A) t ∂μ :=
      setIntegral_congr_ae (G.measurableSet_mem B hB) hs_on_B
    rw [partitionAvg_def, hcongr, setIntegral_const, smul_smul,
      inv_mul_cancel₀ (G.measureReal_ne_zero hB), one_smul]
  have hG_null : ∀ᵐ t ∂μ, ∀ B ∈ (G.parts : Set (Set T)), ∀ A ∈ (K.parts : Set (Set T)),
      μ (B \ A) = 0 → t ∉ B \ A := by
    rw [ae_ball_iff G.parts.countable_toSet]
    intro B hB
    rw [ae_ball_iff K.parts.countable_toSet]
    intro A hA
    rw [eventually_imp_distrib_left]
    intro hBA
    rw [ae_iff]
    have hset : {a : T | ¬a ∉ B \ A} = B \ A := by ext a; simp
    rw [hset]
    exact hBA
  apply AEEqFun.ext
  filter_upwards [partitionProj_ae_eq_on_atom G s, hs_ae, G.ae_mem_parts, hG_null] with
    t hproj hst ⟨B, hB, htB⟩ hnull
  obtain ⟨A, hA, hBA, havg_eq⟩ := havg B hB
  have htA : t ∈ A := by
    by_contra htnA
    exact hnull B hB A hA hBA ⟨htB, htnA⟩
  rw [hproj B hB htB, havg_eq, hst A hA htA]

omit [NormedSpace ℝ W] [NormedSpace 𝕜 W] in
/-- Finite measurable partition formed by the positive-measure fibers of `s : SimpleFunc T W`. -/
private noncomputable def partitionOfSimpleFunc (hμ : μ Set.univ < ⊤) (s : SimpleFunc T W) :
    MeasurablePartition μ where
  parts :=
    (@Finset.image W (Set T) (Classical.decEq _) (fun w ↦ s ⁻¹' {w}) s.range).filter
      (fun A ↦ 0 < μ A)
  measurableSet_mem A hA := by
    classical
    change A ∈ (@Finset.image W (Set T) (Classical.decEq _) (fun w ↦ s ⁻¹' {w}) s.range).filter
      (fun B ↦ 0 < μ B) at hA
    rw [Finset.mem_filter, Finset.mem_image] at hA
    obtain ⟨⟨w, _, rfl⟩, _⟩ := hA
    exact s.measurableSet_fiber w
  measure_pos A hA := by
    classical
    exact (Finset.mem_filter.mp hA).2
  measure_lt_top A _ := (measure_mono (Set.subset_univ A)).trans_lt hμ
  pairwiseDisjoint A₁ h₁ A₂ h₂ hne := by
    classical
    rw [Finset.mem_coe] at h₁ h₂
    change A₁ ∈ (@Finset.image W (Set T) (Classical.decEq _) (fun w ↦ s ⁻¹' {w}) s.range).filter
      (fun B ↦ 0 < μ B) at h₁
    change A₂ ∈ (@Finset.image W (Set T) (Classical.decEq _) (fun w ↦ s ⁻¹' {w}) s.range).filter
      (fun B ↦ 0 < μ B) at h₂
    rw [Finset.mem_filter, Finset.mem_image] at h₁ h₂
    obtain ⟨⟨w₁, _, rfl⟩, _⟩ := h₁
    obtain ⟨⟨w₂, _, rfl⟩, _⟩ := h₂
    have hw : w₁ ≠ w₂ := fun h ↦ hne (h ▸ rfl)
    exact Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ hw (ht₁.symm.trans ht₂)
  ae_cover := by
    classical
    let P := (@Finset.image W (Set T) (Classical.decEq _) (fun w ↦ s ⁻¹' {w}) s.range).filter
      (fun A ↦ 0 < μ A)
    have hsub : Set.univ \ (⋃ A ∈ P, A) ⊆
        ⋃ w ∈ s.range, if 0 < μ (s ⁻¹' {w}) then ∅ else s ⁻¹' {w} := by
      intro t ⟨_, htn⟩
      refine Set.mem_iUnion₂.mpr ⟨s t, s.mem_range_self t, ?_⟩
      split_ifs with hpos
      · exfalso
        refine htn (Set.mem_iUnion₂.mpr ⟨s ⁻¹' {s t}, ?_, Set.mem_preimage.mpr rfl⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨s t, s.mem_range_self t, rfl⟩, hpos⟩
      · exact Set.mem_preimage.mpr rfl
    refine measure_mono_null hsub ?_
    have hbi : μ (⋃ w ∈ (s.range : Set W),
        if 0 < μ (s ⁻¹' {w}) then ∅ else s ⁻¹' {w}) = 0 := by
      rw [measure_biUnion_null_iff s.range.countable_toSet]
      intro w _
      split_ifs with hpos
      · simp
      · exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    simpa only [Finset.mem_coe] using hbi

omit [NormedSpace 𝕜 W] in
/-- Any refinement `G` of `partitionOfSimpleFunc hμ s` fixes `s` under `partitionProj μ G`. -/
private theorem partitionProj_simpleFunc_eq_self_of_le [CompleteSpace W]
    (hμ : μ Set.univ < ⊤) (s : SimpleFunc T W) (G : MeasurablePartition μ)
    (hKG : partitionOfSimpleFunc hμ s ≤ G) :
    partitionProj μ G (AEEqFun.mk s s.stronglyMeasurable.aestronglyMeasurable) =
      AEEqFun.mk s s.stronglyMeasurable.aestronglyMeasurable := by
  classical
  let K := partitionOfSimpleFunc hμ s
  let w : Set T → W := fun A ↦ if h : A.Nonempty then s h.some else 0
  have hs_eq : AEEqFun.mk s s.stronglyMeasurable.aestronglyMeasurable =
      ∑ A ∈ K.parts,
        if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0 := by
    apply AEEqFun.ext
    have hall : ∀ᵐ t ∂μ, ∀ A ∈ (K.parts : Set (Set T)),
        ((if hA : A ∈ K.parts then
          aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0 : T →ₘ[μ] W) : T → W) t =
        A.indicator (fun _ ↦ w A) t := by
      rw [ae_ball_iff K.parts.countable_toSet]
      intro A hA
      filter_upwards [aeIndicator_coeFn μ A (K.measurableSet_mem A hA) (w A)] with t ht
      simpa [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hA))] using ht
    filter_upwards [AEEqFun.coeFn_mk s s.stronglyMeasurable.aestronglyMeasurable,
      K.ae_mem_parts,
      coeFn_finset_sum_ae K.parts (fun A ↦
        if hA : A ∈ K.parts then aeIndicator μ A (K.measurableSet_mem A hA) (w A) else 0),
      hall] with t hmk ⟨A, hA, htA⟩ hsum hall_t
    rw [hmk, hsum, Finset.sum_eq_single A]
    · rw [hall_t A hA, Set.indicator_of_mem htA]
      have hAne : A.Nonempty := ⟨t, htA⟩
      have hwA : w A = s hAne.some := dite_eq_left_of_eq_true (eq_true hAne)
      rw [hwA]
      have hA_mem : A ∈ (@Finset.image W (Set T) (Classical.decEq _) (fun v ↦ s ⁻¹' {v})
          s.range).filter (fun B ↦ 0 < μ B) := hA
      rw [Finset.mem_filter, Finset.mem_image] at hA_mem
      obtain ⟨⟨v, _, rfl⟩, _⟩ := hA_mem
      have h1 : s t = v := htA
      have h2 : s hAne.some = v := hAne.some_mem
      exact h1.trans h2.symm
    · intro B hB hBA
      rw [hall_t B hB, Set.indicator_of_notMem]
      exact fun htB ↦ hBA (K.eq_of_mem_of_mem hB hA htB htA)
    · intro hnot
      exact (hnot hA).elim
  rw [hs_eq]
  exact partitionProj_eq_self_of_le K G hKG w

/-- Single-element eventual partition approximation: for any bounded $g \in X$ and $\delta > 0$,
there exists a measurable partition `Kg` such that $N(P_G(g) - g) < \delta$ for every refinement
$G \ge K_g$. -/
private theorem exists_partition_eventually_partitionProjX_sub_lt [CompleteSpace W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    (g : X) {M : ℝ} (hM : 0 ≤ M) (hg_bound : ∀ᵐ t ∂μ, ‖(g : T →ₘ[μ] W) t‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kg : MeasurablePartition μ, ∀ G : MeasurablePartition μ, Kg ≤ G →
      N (partitionProjX hX G (g : T →ₘ[μ] W) - g) < δ := by
  let sf : ℕ → SimpleFunc T W := (g : T →ₘ[μ] W).stronglyMeasurable.approxBounded (4 * M)
  let w : ℕ → T →ₘ[μ] W := fun n ↦ AEEqFun.mk (sf n) (sf n).stronglyMeasurable.aestronglyMeasurable
  have hw_mem : ∀ n, w n ∈ boundedSimple 𝕜 μ W (4 * M) := by
    intro n
    refine ⟨simpleFunc_toAEEqFun_mem_simpleFiniteSupport hμ (sf n), ?_⟩
    filter_upwards [AEEqFun.coeFn_mk (sf n) (sf n).stronglyMeasurable.aestronglyMeasurable]
      with t ht
    rw [ht]
    exact (g : T →ₘ[μ] W).stronglyMeasurable.norm_approxBounded_le (by positivity) n t
  have hw_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ w n t) atTop (𝓝 ((g : T →ₘ[μ] W) t)) := by
    have h4M : ∀ᵐ t ∂μ, ‖(g : T →ₘ[μ] W) t‖ ≤ 4 * M :=
      hg_bound.mono fun t ht ↦ ht.trans (by linarith)
    have h_approx := (g : T →ₘ[μ] W).stronglyMeasurable.tendsto_approxBounded_ae h4M
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, w n t = sf n t := by
      rw [ae_all_iff]
      intro n
      exact AEEqFun.coeFn_mk (sf n) (sf n).stronglyMeasurable.aestronglyMeasurable
    filter_upwards [h_approx, hall] with t ht_approx ht_eq
    exact ht_approx.congr fun n ↦ (ht_eq n).symm
  have hw_fNorm := tendsto_fNorm_of_boundedSimple_ae hX hμ g hM hg_bound w hw_mem hw_ae
  have hw_cauchy : ∀ᵐ t ∂μ, CauchySeq (fun n ↦ w n t) :=
    hw_ae.mono fun _ ht ↦ ht.cauchySeq
  obtain ⟨n₁, hn₁⟩ :=
    partitionProjX_uniform_cauchy hX hμ (M := 4 * M) (by positivity) w hw_mem hw_cauchy
      (ε := δ / 3) (by positivity)
  obtain ⟨n₂, hn₂⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp hw_fNorm) (δ / 3) (by positivity))
  let n₀ : ℕ := max n₁ n₂
  refine ⟨partitionOfSimpleFunc hμ (sf n₀), fun G hG ↦ ?_⟩
  have hw_fix : partitionProjX hX G (w n₀) = ⟨w n₀, hX.simple_le (hw_mem n₀).1⟩ := by
    ext1
    exact partitionProj_simpleFunc_eq_self_of_le hμ (sf n₀) G hG
  have hlimG := tendsto_partitionProjX_of_boundedSimple_ae hX G (g : T →ₘ[μ] W) w hw_mem hw_ae
  have h1 : N (partitionProjX hX G (w n₀) - partitionProjX hX G (g : T →ₘ[μ] W)) ≤ δ / 3 := by
    have hlim_rhs : Tendsto (fun m ↦ δ / 3 +
        N (partitionProjX hX G (w m) - partitionProjX hX G (g : T →ₘ[μ] W)))
        atTop (𝓝 (δ / 3)) := by
      simpa using tendsto_const_nhds.add hlimG
    refine ge_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨n₁, fun m hm ↦ ?_⟩)
    calc
      N (partitionProjX hX G (w n₀) - partitionProjX hX G (g : T →ₘ[μ] W)) ≤
          N (partitionProjX hX G (w n₀) - partitionProjX hX G (w m)) +
            N (partitionProjX hX G (w m) - partitionProjX hX G (g : T →ₘ[μ] W)) :=
        N.sub_le _ _ _
      _ ≤ δ / 3 + N (partitionProjX hX G (w m) - partitionProjX hX G (g : T →ₘ[μ] W)) :=
        add_le_add (hn₁ n₀ (le_max_left n₁ n₂) m hm G) le_rfl
  have h1' : N (partitionProjX hX G (g : T →ₘ[μ] W) - ⟨w n₀, hX.simple_le (hw_mem n₀).1⟩) ≤
      δ / 3 := by
    rw [← hw_fix, N.map_sub_rev]
    exact h1
  have h2 : N (⟨w n₀, hX.simple_le (hw_mem n₀).1⟩ - g) < δ / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hn₂ n₀ (le_max_right n₁ n₂)
  calc
    N (partitionProjX hX G (g : T →ₘ[μ] W) - g) ≤
        N (partitionProjX hX G (g : T →ₘ[μ] W) - ⟨w n₀, hX.simple_le (hw_mem n₀).1⟩) +
          N (⟨w n₀, hX.simple_le (hw_mem n₀).1⟩ - g) :=
      N.sub_le _ _ _
    _ < δ / 3 + δ / 3 := add_lt_add_of_le_of_lt h1' h2
    _ < δ := by linarith

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W] in
/-- Every finite family of measurable partitions on a finite measure space admits a common
refinement. -/
private theorem exists_commonRefinement_finset {ι : Type*} (hμ : μ Set.univ < ⊤)
    (s : Finset ι) (P : ι → MeasurablePartition μ) :
    ∃ K : MeasurablePartition μ, ∀ i ∈ s, P i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨MeasurablePartition.trivial μ hμ, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨K', hK'⟩ := ih
    refine ⟨(P a).commonRefinement K', fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact MeasurablePartition.le_commonRefinement_left (P i) K'
    · exact (hK' i his).trans (MeasurablePartition.le_commonRefinement_right (P a) K')

/-- Uniform approximation of compact uniformly $\mu$-essentially bounded subsets of an
$F$-admissible space by conditional averaging projections $P_K$. -/
theorem exists_partition_sup_partitionProjX_sub_lt [CompleteSpace W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (hμ : μ Set.univ < ⊤)
    {Z : Set (WithFNorm N)} (hZ : IsCompact Z) {M : ℝ} (hM : 0 ≤ M)
    (hZ_bound : ∀ z ∈ Z, ∀ᵐ t ∂μ, ‖(z.val : T →ₘ[μ] W) t‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : MeasurablePartition μ,
      (∀ z ∈ Z, N (partitionProjX hX K (z.val : T →ₘ[μ] W) - z.val) < ε) ∧
      sSup ((fun z : WithFNorm N ↦
        N (partitionProjX hX K (z.val : T →ₘ[μ] W) - z.val)) '' Z) < ε := by
  obtain ⟨γ, hγ, hγ_unif⟩ :=
    exists_fNorm_delta_partitionProjX_sub_lt hX hμ hM (ε := ε / 6) (by positivity)
  let ρ : ℝ := min γ (ε / 6)
  have hρ : 0 < ρ := lt_min hγ (by positivity)
  rcases hZ.elim_nhds_subcover (fun z ↦ Metric.ball z ρ)
    (fun z _ ↦ Metric.ball_mem_nhds z hρ) with ⟨F, hFZ, hZF⟩
  have hexK : ∀ g : F, ∃ Kg : MeasurablePartition μ, ∀ G : MeasurablePartition μ, Kg ≤ G →
      N (partitionProjX hX G (g.1.val : T →ₘ[μ] W) - g.1.val) < ε / 6 :=
    fun g ↦ exists_partition_eventually_partitionProjX_sub_lt hX hμ g.1.val hM
      (hZ_bound g.1 (hFZ g.1 g.2)) (by positivity)
  choose Kg hKg using hexK
  obtain ⟨K, hK⟩ := exists_commonRefinement_finset hμ (Finset.univ : Finset F) Kg
  have h_half : ∀ z ∈ Z, N (partitionProjX hX K (z.val : T →ₘ[μ] W) - z.val) ≤ ε / 2 := by
    intro z hz
    obtain ⟨g, hgF, hball⟩ := Set.mem_iUnion₂.mp (hZF hz)
    have hdist : N (z.val - g.val) < ρ := by
      simpa [Metric.mem_ball] using hball
    have h1 : N (partitionProjX hX K (z.val : T →ₘ[μ] W) -
        partitionProjX hX K (g.val : T →ₘ[μ] W)) < ε / 6 :=
      hγ_unif z.val g.val (hZ_bound z hz) (hZ_bound g (hFZ g hgF))
        (hdist.trans_le (min_le_left _ _)) K
    have h2 : N (partitionProjX hX K (g.val : T →ₘ[μ] W) - g.val) < ε / 6 :=
      hKg ⟨g, hgF⟩ K (hK ⟨g, hgF⟩ (Finset.mem_univ _))
    have h3 : N (g.val - z.val) < ε / 6 := by
      rw [N.map_sub_rev]
      exact hdist.trans_le (min_le_right _ _)
    calc
      N (partitionProjX hX K (z.val : T →ₘ[μ] W) - z.val) ≤
          N (partitionProjX hX K (z.val : T →ₘ[μ] W) -
              partitionProjX hX K (g.val : T →ₘ[μ] W)) +
            N (partitionProjX hX K (g.val : T →ₘ[μ] W) - z.val) :=
        N.sub_le _ _ _
      _ ≤ N (partitionProjX hX K (z.val : T →ₘ[μ] W) -
              partitionProjX hX K (g.val : T →ₘ[μ] W)) +
            (N (partitionProjX hX K (g.val : T →ₘ[μ] W) - g.val) + N (g.val - z.val)) :=
        add_le_add le_rfl (N.sub_le _ _ _)
      _ ≤ ε / 6 + (ε / 6 + ε / 6) := by linarith
      _ = ε / 2 := by ring
  refine ⟨K, fun z hz ↦ (h_half z hz).trans_lt (half_lt_self hε), ?_⟩
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simpa using hε
  · refine (csSup_le (hZne.image _) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨z, hz, rfl⟩
    exact h_half z hz

end PartitionProjection

end Papers.arxiv_2112_00349
