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

public import Papers.arxiv_2112_00349.PartitionProjections
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Admissibility and Truncation Maps on F-Admissible Spaces

This module formalizes Section 3 (Proposition 3.1, Lemma 3.2, and Lemma 3.3) of Maciej Ciesielski
and Grzegorz Lewicki, *"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), in Lean with
standard axioms.

We prove:
1. **Proposition 3.1**: Every `𝕜`-subspace spanned by constant indicators over a finite pairwise
   disjoint collection of measurable sets of strictly positive finite measure (and in particular,
   every finite-partition simple subspace $S_K$) is Klee admissible.
2. **Lemma 3.2**: Truncation maps $F_n(f) = f \cdot \chi_{T_n}$ along an increasing finite-measure
   exhaustion $T_n \uparrow T$ are 1-Lipschitz on $(X, N)$ and converge uniformly on compact sets to
   the identity.
3. **Lemma 3.3**: Radial retraction cutoffs $T_a(f)(t) = R_a(f(t))$ are 2-Lipschitz on $(X, N)$
   and converge uniformly on compact sets to the identity as $a \to \infty$.

The main admissibility theorem (`Theorem 3.4`) and fixed-point theorems (`Theorems 3.5` and `3.6`)
are proved in `Papers/arxiv_2112_00349/Admissibility.lean`.

## Main declarations

* `Papers.arxiv_2112_00349.disjointIndicatorSubmodule`,
  `Papers.arxiv_2112_00349.partitionSubspace`: finite-partition simple subspaces in `WithFNorm N`.
* `Papers.arxiv_2112_00349.isAdmissibleSubset_span_disjoint_indicators`,
  `Papers.arxiv_2112_00349.isAdmissibleSubset_partitionSubspace`: Klee admissibility of
  finite-partition simple subspaces (Proposition 3.1).
* `Papers.arxiv_2112_00349.truncExhaustion`,
  `Papers.arxiv_2112_00349.truncExhaustionWithFNorm`,
  `Papers.arxiv_2112_00349.exists_truncExhaustion_sup_sub_lt`: 1-Lipschitz exhaustion
  truncations and uniform approximation on compact sets (Lemma 3.2).
* `Papers.arxiv_2112_00349.radialTrunc`, `Papers.arxiv_2112_00349.radialTruncWithFNorm`,
  `Papers.arxiv_2112_00349.exists_radialTrunc_sup_sub_lt`: 2-Lipschitz radial cutoffs and
  uniform approximation on compact sets (Lemma 3.3).

## Source correspondence

* Section 3, Proposition 3.1 (`main.tex:441-511`) -> `isAdmissibleSubset_span_disjoint_indicators`,
  `isAdmissibleSubset_partitionSubspace`
* Section 3, Lemma 3.2 (`main.tex:515-556`) -> `truncExhaustion`, `fNorm_truncExhaustion_sub_le`,
  `exists_truncExhaustion_sup_sub_lt`
* Section 3, Lemma 3.3 (`main.tex:571-618`) -> `radialTrunc`, `fNorm_radialTrunc_sub_le`,
  `exists_radialTrunc_sup_sub_lt`
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

/-! ### Proposition 3.1: Admissibility of Finite-Partition Simple Subspaces -/

section FiniteDisjointSubspace

variable {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W]

/-- Submodule of `WithFNorm N` spanned by constant indicators over a finite collection `P` of
measurable sets of finite measure. -/
@[expose]
noncomputable def disjointIndicatorSubmodule {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (P : Finset (Set T))
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hlt : ∀ A ∈ P, μ A < ⊤) :
    Submodule 𝕜 (WithFNorm N) :=
  Submodule.span 𝕜
    {g : WithFNorm N | ∃ A : Set T, ∃ hA : A ∈ P, ∃ w : W,
      g = WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) w)}

omit [NormedSpace ℝ W] in
theorem disjointIndicatorSubmodule_def {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (P : Finset (Set T))
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hlt : ∀ A ∈ P, μ A < ⊤) :
    disjointIndicatorSubmodule hX P hmeas hlt =
      Submodule.span 𝕜
        {g : WithFNorm N | ∃ A : Set T, ∃ hA : A ∈ P, ∃ w : W,
          g = WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) w)} :=
  rfl

/-- Subspace $S_K$ of functions in `WithFNorm N` constant on atoms of a measurable partition
`K`. -/
@[expose]
noncomputable def partitionSubspace {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) :
    Submodule 𝕜 (WithFNorm N) :=
  disjointIndicatorSubmodule hX K.parts K.measurableSet_mem K.measure_lt_top

omit [NormedSpace ℝ W] in
theorem partitionSubspace_def {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) :
    partitionSubspace hX K =
      disjointIndicatorSubmodule hX K.parts K.measurableSet_mem K.measure_lt_top :=
  rfl

private noncomputable def setAvg (μ : Measure T) (A : Set T) (f : T →ₘ[μ] W) : W :=
  (μ.real A)⁻¹ • ∫ t in A, f t ∂μ

omit [NormedSpace 𝕜 W] in
private theorem setAvg_add {A : Set T} (hA : MeasurableSet A)
    {f g : T →ₘ[μ] W} (hf : IntegrableOn (f : T → W) A μ) (hg : IntegrableOn (g : T → W) A μ) :
    setAvg μ A (f + g) = setAvg μ A f + setAvg μ A g := by
  have hcongr : ∫ t in A, (f + g : T →ₘ[μ] W) t ∂μ = ∫ t in A, (f t + g t) ∂μ := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [AEEqFun.coeFn_add f g] with t ht _
    simpa using ht
  rw [setAvg, hcongr, integral_add hf hg, smul_add]
  rfl

private theorem setAvg_smul [SMulCommClass ℝ 𝕜 W] {A : Set T} (hA : MeasurableSet A)
    (c : 𝕜) {f : T →ₘ[μ] W} :
    setAvg μ A (c • f) = c • setAvg μ A f := by
  have hcongr : ∫ t in A, (c • f : T →ₘ[μ] W) t ∂μ = ∫ t in A, c • f t ∂μ := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [AEEqFun.coeFn_smul c f] with t ht _
    simpa using ht
  dsimp [setAvg]
  rw [hcongr, integral_smul, smul_comm]

omit [NormedSpace 𝕜 W] in
private theorem setAvg_aeIndicator_same [CompleteSpace W] {A : Set T} (hA : MeasurableSet A)
    (hpos : 0 < μ A) (hlt : μ A < ⊤) (w : W) :
    setAvg μ A (aeIndicator μ A hA w) = w := by
  have hcongr : ∫ t in A, (aeIndicator μ A hA w : T → W) t ∂μ = ∫ t in A, w ∂μ := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [aeIndicator_coeFn μ A hA w] with t ht htA
    rw [ht, Set.indicator_of_mem htA]
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' hlt.ne
  rw [setAvg, hcongr, setIntegral_const, smul_smul, inv_mul_cancel₀ hreal_pos.ne', one_smul]

omit [NormedSpace 𝕜 W] in
private theorem setAvg_aeIndicator_disjoint {A B : Set T} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hdisj : Disjoint A B) (w : W) :
    setAvg μ A (aeIndicator μ B hB w) = 0 := by
  have hcongr : ∫ t in A, (aeIndicator μ B hB w : T → W) t ∂μ = ∫ _ in A, (0 : W) ∂μ := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [aeIndicator_coeFn μ B hB w] with t ht htA
    rw [ht, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj htA)]
  rw [setAvg, hcongr, integral_zero, smul_zero]

omit [NormedSpace ℝ W] in
private theorem integrableOn_disjointIndicator {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {P : Finset (Set T)}
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hlt : ∀ A ∈ P, μ A < ⊤)
    {B : Set T} (hB_lt : μ B < ⊤)
    {g : WithFNorm N}
    (hg : g ∈ disjointIndicatorSubmodule hX P hmeas hlt) :
    IntegrableOn ((g.val : T →ₘ[μ] W) : T → W) B μ := by
  classical
  have hmem : g ∈ Submodule.span 𝕜
      {x : WithFNorm N | ∃ A : Set T, ∃ hA : A ∈ P, ∃ w : W,
        x = WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) w)} := hg
  refine Submodule.span_induction (p := fun x _ ↦
      IntegrableOn ((x.val : T →ₘ[μ] W) : T → W) B μ)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨A, hA, w, rfl⟩
    have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hB_lt⟩
    refine ⟨((aeIndicator μ A (hmeas A hA) w).aestronglyMeasurable).restrict, ?_⟩
    refine HasFiniteIntegral.of_bounded (C := ‖w‖) ?_
    filter_upwards [ae_restrict_of_ae (aeIndicator_norm_ae μ A (hmeas A hA) w)] with t ht
    change ‖(aeIndicator μ A (hmeas A hA) w : T → W) t‖ ≤ ‖w‖
    rw [ht]
    by_cases htA : t ∈ A
    · simp [htA]
    · simp [htA, norm_nonneg]
  · refine IntegrableOn.congr_fun_ae (f := fun _ ↦ (0 : W)) integrableOn_zero ?_
    exact ae_restrict_of_ae (AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)).symm
  · intro x y _ _ hx hy
    refine (hx.add hy).congr_fun_ae ?_
    exact ae_restrict_of_ae
      (AEEqFun.coeFn_add (x.val : T →ₘ[μ] W) (y.val : T →ₘ[μ] W)).symm
  · intro c x _ hx
    have hsm : IntegrableOn (fun t ↦ c • ((x.val : T →ₘ[μ] W) : T → W) t) B μ :=
      MeasureTheory.Integrable.smul c hx
    refine hsm.congr_fun_ae ?_
    exact ae_restrict_of_ae (AEEqFun.coeFn_smul c (x.val : T →ₘ[μ] W)).symm

private theorem eq_sum_setAvg_of_mem_disjointIndicatorSubmodule [CompleteSpace W]
    [SMulCommClass ℝ 𝕜 W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {P : Finset (Set T)}
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hpos : ∀ A ∈ P, 0 < μ A) (hlt : ∀ A ∈ P, μ A < ⊤)
    (hdisj : (P : Set (Set T)).PairwiseDisjoint id)
    {g : WithFNorm N} (hg : g ∈ disjointIndicatorSubmodule hX P hmeas hlt) :
    g = ∑ A ∈ P,
      if hA : A ∈ P then
        WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
          (setAvg μ A (g.val : T →ₘ[μ] W)))
      else 0 := by
  classical
  refine Submodule.span_induction (p := fun x _ ↦
      x = ∑ A ∈ P,
        if hA : A ∈ P then
          WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
            (setAvg μ A (x.val : T →ₘ[μ] W)))
        else 0) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨B, hB, w, rfl⟩
    rw [Finset.sum_eq_single B]
    · rw [dite_eq_left_of_eq_true (eq_true hB)]
      change WithFNorm.ofVal (hX.indicatorX B (hmeas B hB) (hlt B hB) w) =
        WithFNorm.ofVal (hX.indicatorX B (hmeas B hB) (hlt B hB)
          (setAvg μ B (aeIndicator μ B (hmeas B hB) w)))
      rw [setAvg_aeIndicator_same (hmeas B hB) (hpos B hB) (hlt B hB) w]
    · intro A hA hAB
      rw [dite_eq_left_of_eq_true (eq_true hA)]
      have hdisjAB : Disjoint A B := hdisj hA hB hAB
      change WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
        (setAvg μ A (aeIndicator μ B (hmeas B hB) w))) = 0
      rw [setAvg_aeIndicator_disjoint (hmeas A hA) (hmeas B hB) hdisjAB w]
      ext1; ext1; simp
    · intro hnot
      exact (hnot hB).elim
  · rw [Finset.sum_eq_zero]
    intro A hA
    rw [dite_eq_left_of_eq_true (eq_true hA)]
    have h0 : setAvg μ A ((0 : WithFNorm N).val : T →ₘ[μ] W) = 0 := by
      have hcongr : ∫ t in A, ((0 : WithFNorm N).val : T →ₘ[μ] W) t ∂μ = ∫ _ in A, (0 : W) ∂μ := by
        refine setIntegral_congr_ae (hmeas A hA) ?_
        filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht _
        exact ht
      rw [setAvg, hcongr, integral_zero, smul_zero]
    rw [h0]
    ext1; ext1; simp
  · intro x y hxmem hymem hx hy
    nth_rw 1 [hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hxint := integrableOn_disjointIndicator hX hmeas hlt (hlt A hA) hxmem
    have hyint := integrableOn_disjointIndicator hX hmeas hlt (hlt A hA) hymem
    simp only [dite_eq_left_of_eq_true (eq_true hA)]
    rw [WithFNorm.ext_iff, Subtype.ext_iff]
    simp only [WithFNorm.val_add, Submodule.coe_add, IsFAdmissible.indicatorX_coe]
    rw [setAvg_add (hmeas A hA) hxint hyint, aeIndicator_add]
  · intro c x _ hx
    nth_rw 1 [hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    simp only [dite_eq_left_of_eq_true (eq_true hA)]
    rw [WithFNorm.ext_iff, Subtype.ext_iff]
    simp only [WithFNorm.val_smul, Submodule.coe_smul, IsFAdmissible.indicatorX_coe]
    rw [setAvg_smul (hmeas A hA) c, aeIndicator_smul]

private theorem ae_repr_disjointIndicatorSubmodule [CompleteSpace W] [SMulCommClass ℝ 𝕜 W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {P : Finset (Set T)}
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hpos : ∀ A ∈ P, 0 < μ A) (hlt : ∀ A ∈ P, μ A < ⊤)
    (hdisj : (P : Set (Set T)).PairwiseDisjoint id)
    {g : WithFNorm N} (hg : g ∈ disjointIndicatorSubmodule hX P hmeas hlt) :
    ∀ᵐ t ∂μ, ∀ A ∈ P, t ∈ A →
      ((g.val : T →ₘ[μ] W) : T → W) t = setAvg μ A (g.val : T →ₘ[μ] W) := by
  classical
  have hg_eq := eq_sum_setAvg_of_mem_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj hg
  let term : Set T → T →ₘ[μ] W := fun A ↦
    if hA : A ∈ P then
      aeIndicator μ A (hmeas A hA) (setAvg μ A (g.val : T →ₘ[μ] W))
    else 0
  have hval : (g.val : T →ₘ[μ] W) = ∑ A ∈ P, term A := by
    have h1 := congrArg (fun x : WithFNorm N ↦ (x.val : T →ₘ[μ] W)) hg_eq
    have hval_sum : ∀ (S : Finset (Set T)) (f : Set T → WithFNorm N),
        ((∑ A ∈ S, f A).val : T →ₘ[μ] W) = ∑ A ∈ S, ((f A).val : T →ₘ[μ] W) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hval_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun A hA ↦ ?_)
    simp only [dite_eq_left_of_eq_true (eq_true hA), term, IsFAdmissible.indicatorX_coe]
  have hall : ∀ᵐ t ∂μ, ∀ A ∈ (P : Set (Set T)),
      (term A : T → W) t = A.indicator (fun _ ↦ setAvg μ A (g.val : T →ₘ[μ] W)) t := by
    rw [ae_ball_iff P.countable_toSet]
    intro A hA
    have hAP : A ∈ P := Finset.mem_coe.mp hA
    filter_upwards [aeIndicator_coeFn μ A (hmeas A hAP) (setAvg μ A (g.val : T →ₘ[μ] W))]
      with t ht
    simpa [term, dite_eq_left_of_eq_true (eq_true hAP)] using ht
  filter_upwards [coeFn_finset_sum_ae P term, hall] with t hsum hall_t A hA htA
  nth_rw 1 [hval]
  rw [hsum, Finset.sum_eq_single A]
  · rw [hall_t A hA, Set.indicator_of_mem htA]
  · intro B hB hBA
    rw [hall_t B hB, Set.indicator_of_notMem]
    exact fun htB ↦ Set.disjoint_left.mp (hdisj hB hA hBA) htB htA
  · intro hnot
    exact (hnot hA).elim

private theorem continuousOn_setAvg_disjointIndicatorSubmodule [CompleteSpace W]
    [SMulCommClass ℝ 𝕜 W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {P : Finset (Set T)}
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hpos : ∀ A ∈ P, 0 < μ A) (hlt : ∀ A ∈ P, μ A < ⊤)
    (hdisj : (P : Set (Set T)).PairwiseDisjoint id)
    {A : Set T} (hA : A ∈ P) :
    ContinuousOn (fun g : WithFNorm N ↦ setAvg μ A (g.val : T →ₘ[μ] W))
      (disjointIndicatorSubmodule hX P hmeas hlt : Set (WithFNorm N)) := by
  by_cases hW : Subsingleton W
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_const fun x y ↦ Subsingleton.elim _ _
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, w₀ ≠ 0 := exists_ne 0
  rw [Metric.continuousOn_iff]
  intro x hx d hd
  let z : W := (((d / ‖w₀‖ : ℝ) : 𝕜)) • w₀
  have hz_ne : z ≠ 0 := by
    refine smul_ne_zero ?_ hw₀
    rw [RCLike.ofReal_ne_zero]
    exact div_ne_zero hd.ne' (norm_ne_zero_iff.mpr hw₀)
  have hz_norm : ‖z‖ = d := by
    dsimp [z]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₀)]
  let γ : ℝ := N (hX.indicatorX A (hmeas A hA) (hlt A hA) z)
  have hγ : 0 < γ := hX.indicatorX_pos_of_measure_pos (hmeas A hA) (hpos A hA) (hlt A hA) hz_ne
  refine ⟨γ, hγ, fun y hy hdy ↦ ?_⟩
  by_contra! hge
  have h_le : γ ≤ dist y x := by
    refine hX.norm_le_of_ae_le ?_
    filter_upwards [aeIndicator_norm_ae μ A (hmeas A hA) z,
      ae_repr_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj hy,
      ae_repr_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj hx,
      AEEqFun.coeFn_sub (y.val : T →ₘ[μ] W) (x.val : T →ₘ[μ] W)] with t hind hyt hxt hsub
    rw [IsFAdmissible.indicatorX_coe, hind]
    change A.indicator (fun _ ↦ ‖z‖) t ≤ ‖((y - x).val : T →ₘ[μ] W) t‖
    rw [WithFNorm.val_sub, Submodule.coe_sub, hsub, Pi.sub_apply]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, hz_norm, hyt A hA htA, hxt A hA htA, ← dist_eq_norm]
      exact hge
    · rw [Set.indicator_of_notMem htA]
      exact norm_nonneg _
  exact hdy.not_ge h_le

private theorem isAdmissibleSubset_span_disjoint_indicators_aux [CompleteSpace W]
    [SMulCommClass ℝ 𝕜 W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (P : Finset (Set T))
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hpos : ∀ A ∈ P, 0 < μ A) (hlt : ∀ A ∈ P, μ A < ⊤)
    (hdisj : (P : Set (Set T)).PairwiseDisjoint id) :
    IsAdmissibleSubset 𝕜 (disjointIndicatorSubmodule hX P hmeas hlt : Set (WithFNorm N)) := by
  classical
  rw [isAdmissibleSubset_iff_dist]
  intro Z hZP hZ ε hε
  by_cases hP : P = ∅
  · refine ⟨fun _ ↦ 0, continuous_const, fun y hy ↦ ?_, ?_, fun z ↦ ?_⟩
    · rcases hy with ⟨_, rfl⟩
      exact (disjointIndicatorSubmodule hX P hmeas hlt).zero_mem
    · have hle : Submodule.span 𝕜 (Set.range (fun _ : Z ↦ (0 : WithFNorm N))) ≤ ⊥ := by
        rw [Submodule.span_le]
        rintro _ ⟨_, rfl⟩
        exact Submodule.zero_mem ⊥
      exact Submodule.finiteDimensional_of_le hle
    · have hz0 : (z : WithFNorm N) = 0 := by
        have hz_eq := eq_sum_setAvg_of_mem_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj
          (hZP z.2)
        simpa [hP] using hz_eq
      simpa [hz0] using hε
  by_cases hW : Subsingleton W
  · refine ⟨fun _ ↦ 0, continuous_const, fun y hy ↦ ?_, ?_, fun z ↦ ?_⟩
    · rcases hy with ⟨_, rfl⟩
      exact (disjointIndicatorSubmodule hX P hmeas hlt).zero_mem
    · have hle : Submodule.span 𝕜 (Set.range (fun _ : Z ↦ (0 : WithFNorm N))) ≤ ⊥ := by
        rw [Submodule.span_le]
        rintro _ ⟨_, rfl⟩
        exact Submodule.zero_mem ⊥
      exact Submodule.finiteDimensional_of_le hle
    · have hz0 : (z : WithFNorm N) = 0 := by
        ext1; ext1; apply AEEqFun.ext
        exact Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
      simpa [hz0] using hε
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, w₀ ≠ 0 := exists_ne 0
  let w₁ : W := (‖w₀‖⁻¹ : 𝕜) • w₀
  have hw₁ : ‖w₁‖ = 1 := by
    dsimp [w₁]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  let C : Set W := ⋃ A ∈ P, (fun g : WithFNorm N ↦ setAvg μ A (g.val : T →ₘ[μ] W)) '' Z
  have hC : IsCompact C := by
    refine P.isCompact_biUnion fun A hA ↦ ?_
    exact hZ.image_of_continuousOn
      ((continuousOn_setAvg_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj hA).mono hZP)
  have hP_pos : (0 : ℝ) < P.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP))
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Set T) (hA : A ∈ P),
      N (hX.indicatorX A (hmeas A hA) (hlt A hA) ((δ : 𝕜) • w₁)) < ε / P.card := by
    have hδ_A : ∀ A : P, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| ≤ δ →
        N (hX.indicatorX A.1 (hmeas A.1 A.2) (hlt A.1 A.2) ((r : 𝕜) • w₁)) < ε / P.card := by
      intro A
      have htend : Tendsto (fun r : ℝ ↦
          N ((r : 𝕜) • hX.indicatorX A.1 (hmeas A.1 A.2) (hlt A.1 A.2) w₁)) (𝓝 0) (𝓝 0) :=
        N.tendsto_const_smul_zero _
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / P.card) (div_pos hε hP_pos)
      refine ⟨δ / 2, half_pos hδ, fun r hr ↦ ?_⟩
      have hdist : dist r 0 < δ := by
        simpa [Real.dist_eq] using hr.trans_lt (half_lt_self hδ)
      have hres := hδ_lt hdist
      have hsmul : (r : 𝕜) • hX.indicatorX A.1 (hmeas A.1 A.2) (hlt A.1 A.2) w₁ =
          hX.indicatorX A.1 (hmeas A.1 A.2) (hlt A.1 A.2) ((r : 𝕜) • w₁) := by
        ext1
        simp only [Submodule.coe_smul, IsFAdmissible.indicatorX_coe, aeIndicator_smul]
      rw [hsmul] at hres
      simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hres
    choose δ_fn hδ_pos hδ_bound using hδ_A
    let δ : ℝ :=
      P.attach.inf' (Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr hP))
        (fun A ↦ δ_fn A)
    have hδ_pos' : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro A _
      exact hδ_pos A
    refine ⟨δ, hδ_pos', fun A hA ↦ hδ_bound ⟨A, hA⟩ δ ?_⟩
    rw [abs_of_pos hδ_pos']
    exact Finset.inf'_le _ (Finset.mem_attach _ ⟨A, hA⟩)
  obtain ⟨δ, hδ, hδ_bound⟩ := hex_δ
  have hW_adm := isAdmissibleSpace_of_normedSpace 𝕜 W
  rw [isAdmissibleSpace_iff_dist] at hW_adm
  obtain ⟨H_W, hHW_cont, hHW_fd, hHW_dist⟩ := hW_adm C hC δ hδ
  have hind_cont (A : Set T) (hA : A ∈ P) :
      Continuous (fun w : W ↦
        (WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) w) : WithFNorm N)) := by
    refine SeqContinuous.continuous fun u w hu ↦ ?_
    change Tendsto (fun n ↦
        (WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) (u n)) : WithFNorm N))
      atTop (𝓝 (WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) w)))
    rw [WithFNorm.tendsto_iff_fNorm]
    have hnorm : Tendsto (fun n ↦ ‖u n - w‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp ((tendsto_sub_nhds_zero_iff).mpr hu)
    have htend := hX.tendsto_indicator_of_norm (hmeas A hA) (hlt A hA) (fun n ↦ u n - w) hnorm
    refine htend.congr fun n ↦ ?_
    change N (hX.indicatorX A (hmeas A hA) (hlt A hA) (u n - w)) =
      N ((WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) (u n))).val -
        (WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA) w)).val)
    congr 1
    ext1
    change aeIndicator μ A (hmeas A hA) (u n - w) =
      aeIndicator μ A (hmeas A hA) (u n) - aeIndicator μ A (hmeas A hA) w
    exact aeIndicator_sub μ A (hmeas A hA) (u n) w
  let H : Z → WithFNorm N := fun z ↦ ∑ A ∈ P,
    if hA : A ∈ P then
      WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
        (H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩))
    else 0
  have hH_cont : Continuous H := by
    refine continuous_finsetSum P fun A _ ↦ ?_
    by_cases hA : A ∈ P
    · have havg : Continuous (fun z : Z ↦ setAvg μ A (z.1.val : T →ₘ[μ] W)) :=
        continuousOn_iff_continuous_domRestrict.mp
          ((continuousOn_setAvg_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj hA).mono hZP)
      have havgC : Continuous (fun z : Z ↦
          (⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩ : C)) :=
        havg.subtype_mk _
      have hcomp : Continuous (fun z : Z ↦
          (WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
            (H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W),
              Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩)) : WithFNorm N)) :=
        (hind_cont A hA).comp (hHW_cont.comp havgC)
      refine hcomp.congr fun z ↦ ?_
      simp [dite_eq_left_of_eq_true (eq_true hA)]
    · refine (continuous_const (y := (0 : WithFNorm N))).congr fun z ↦ ?_
      simp [dite_eq_right_of_eq_false (eq_false hA)]
  have hH_mem : Set.range H ⊆ (disjointIndicatorSubmodule hX P hmeas hlt : Set (WithFNorm N)) := by
    rintro _ ⟨z, rfl⟩
    refine Submodule.sum_mem _ fun A hA ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hA)]
    exact Submodule.subset_span ⟨A, hA, _, rfl⟩
  let V_W := Submodule.span 𝕜 (Set.range H_W)
  let B := Module.Basis.ofVectorSpace 𝕜 V_W
  have hB_fin : Finite (Module.Basis.ofVectorSpaceIndex 𝕜 V_W) := Module.Finite.finite_basis B
  let gens : Set (WithFNorm N) :=
    ⋃ (A : P) (i : Module.Basis.ofVectorSpaceIndex 𝕜 V_W),
      {WithFNorm.ofVal (hX.indicatorX A.1 (hmeas A.1 A.2) (hlt A.1 A.2) (B i : W))}
  have hgens_fin : gens.Finite := by
    refine Set.finite_iUnion fun A ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _
  have hH_span : Submodule.span 𝕜 (Set.range H) ≤ Submodule.span 𝕜 gens := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    refine Submodule.sum_mem _ fun A hA ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hA)]
    let v : V_W := ⟨H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W),
      Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩, Submodule.subset_span ⟨_, rfl⟩⟩
    let _instFin : Fintype (Module.Basis.ofVectorSpaceIndex 𝕜 V_W) :=
      Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex 𝕜 V_W)
    have hv_eq : (v : W) = ∑ i : Module.Basis.ofVectorSpaceIndex 𝕜 V_W,
        (B.repr v i : 𝕜) • (B i : W) := by
      have hsum := B.sum_repr v
      have hcoe := congrArg Subtype.val hsum
      rw [← hcoe, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Submodule.coe_smul _ _
    have hind_sum : WithFNorm.toWithFNorm N (hX.indicatorX A (hmeas A hA) (hlt A hA) (v : W)) =
        ∑ i : Module.Basis.ofVectorSpaceIndex 𝕜 V_W,
          (B.repr v i : 𝕜) •
            WithFNorm.toWithFNorm N (hX.indicatorX A (hmeas A hA) (hlt A hA) (B i : W)) := by
      rw [hv_eq]
      ext1; ext1
      simp only [WithFNorm.val_toWithFNorm, IsFAdmissible.indicatorX_coe]
      clear hv_eq
      induction (Finset.univ : Finset (Module.Basis.ofVectorSpaceIndex 𝕜 V_W))
        using Finset.induction_on
      with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, aeIndicator_add, aeIndicator_smul, ih]
        rfl
    have hin : WithFNorm.toWithFNorm N (hX.indicatorX A (hmeas A hA) (hlt A hA) (v : W)) ∈
        Submodule.span 𝕜 gens := by
      rw [hind_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨A, hA⟩, Set.mem_iUnion.mpr ⟨i, rfl⟩⟩)
    exact hin
  have hgens_fd : FiniteDimensional 𝕜 (Submodule.span 𝕜 gens) :=
    FiniteDimensional.span_of_finite 𝕜 hgens_fin
  have hH_fd : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) :=
    Submodule.finiteDimensional_of_le hH_span
  refine ⟨H, hH_cont, hH_mem, hH_fd, fun z ↦ ?_⟩
  have hz_eq := eq_sum_setAvg_of_mem_disjointIndicatorSubmodule hX hmeas hpos hlt hdisj (hZP z.2)
  have hdiff_eq : (z : WithFNorm N) - H z = ∑ A ∈ P,
      if hA : A ∈ P then
        WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
          (setAvg μ A (z.1.val : T →ₘ[μ] W) -
            H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩))
      else 0 := by
    nth_rw 1 [hz_eq]
    dsimp [H]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    simp only [dite_eq_left_of_eq_true (eq_true hA)]
    ext1; ext1
    simp [aeIndicator_sub]
  have hval_sum : ∀ (S : Finset (Set T)) (f : Set T → WithFNorm N),
      (∑ A ∈ S, f A).val = ∑ A ∈ S, (f A).val := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [WithFNorm.dist_eq, WithFNorm.val_zero, sub_zero, hdiff_eq, hval_sum]
  calc
    N (∑ A ∈ P, (if hA : A ∈ P then
        WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
          (setAvg μ A (z.1.val : T →ₘ[μ] W) -
            H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩))
      else 0).val)
        ≤ ∑ A ∈ P, N (if hA : A ∈ P then
            WithFNorm.ofVal (hX.indicatorX A (hmeas A hA) (hlt A hA)
              (setAvg μ A (z.1.val : T →ₘ[μ] W) -
                H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩))
          else 0).val := N.map_finset_sum_le P _
    _ < ∑ _A ∈ P, (ε / P.card) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hP) fun A hA ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true hA)]
      let wdiff : W := setAvg μ A (z.1.val : T →ₘ[μ] W) -
        H_W ⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩
      have hw_dist : ‖wdiff‖ < δ := by
        simpa [wdiff, dist_zero_right] using
          hHW_dist ⟨setAvg μ A (z.1.val : T →ₘ[μ] W), Set.mem_biUnion hA ⟨z.1, z.2, rfl⟩⟩
      have h_le_ind : N (hX.indicatorX A (hmeas A hA) (hlt A hA) wdiff) ≤
          N (hX.indicatorX A (hmeas A hA) (hlt A hA) ((δ : 𝕜) • w₁)) := by
        refine hX.norm_le_of_ae_le ?_
        filter_upwards [aeIndicator_norm_ae μ A (hmeas A hA) wdiff,
          aeIndicator_norm_ae μ A (hmeas A hA) ((δ : 𝕜) • w₁)] with t h1 h2
        rw [IsFAdmissible.indicatorX_coe, IsFAdmissible.indicatorX_coe, h1, h2]
        by_cases htA : t ∈ A
        · simp only [Set.indicator_of_mem htA, norm_smul, RCLike.norm_ofReal, abs_of_pos hδ,
            hw₁, mul_one]
          exact hw_dist.le
        · simp [htA]
      exact h_le_ind.trans_lt (hδ_bound A hA)
    _ = ε := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hP_pos.ne']

omit [NormedSpace ℝ W] in
/-- The `𝕜`-subspace spanned by constant indicators on a finite pairwise-disjoint collection of
measurable sets of strictly positive finite measure is Klee admissible. -/
theorem isAdmissibleSubset_span_disjoint_indicators [CompleteSpace W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (P : Finset (Set T))
    (hmeas : ∀ A ∈ P, MeasurableSet A) (hpos : ∀ A ∈ P, 0 < μ A) (hlt : ∀ A ∈ P, μ A < ⊤)
    (hdisj : (P : Set (Set T)).PairwiseDisjoint id) :
    IsAdmissibleSubset 𝕜 (disjointIndicatorSubmodule hX P hmeas hlt : Set (WithFNorm N)) := by
  let instR : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  let instComm : SMulCommClass ℝ 𝕜 W :=
    ⟨fun r c w ↦ by
      have hr : (r : ℝ) • (c • w) = (r : 𝕜) • (c • w) :=
        RCLike.real_smul_eq_coe_smul (K := 𝕜) r (c • w)
      have hw : (r : ℝ) • w = (r : 𝕜) • w :=
        RCLike.real_smul_eq_coe_smul (K := 𝕜) r w
      rw [hr, hw, smul_smul, smul_smul, mul_comm]⟩
  exact @isAdmissibleSubset_span_disjoint_indicators_aux 𝕜 T W _ _ μ _ instR _ _ instComm
    X N hX P hmeas hpos hlt hdisj

omit [NormedSpace ℝ W] in
/-- For every finite measurable partition `K` of `T`, the subspace `partitionSubspace hX K` of
simple functions constant on the atoms of `K` is Klee admissible. -/
theorem isAdmissibleSubset_partitionSubspace [CompleteSpace W]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (K : MeasurablePartition μ) :
    IsAdmissibleSubset 𝕜 (partitionSubspace hX K : Set (WithFNorm N)) :=
  isAdmissibleSubset_span_disjoint_indicators hX K.parts K.measurableSet_mem K.measure_pos
    K.measure_lt_top K.pairwiseDisjoint

end FiniteDisjointSubspace

/-! ### Lemma 3.2: Exhaustion Truncation Maps -/

section ExhaustionTruncation

variable {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Truncation `F_n(f) = f · χ_{T_n}` of `f ∈ X` to a measurable set `A`, lying in `X` by
solidity. -/
@[expose]
noncomputable def truncExhaustion {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) (f : X) : X :=
  ⟨aeRestrictSet μ A hA (f : T →ₘ[μ] W),
    hX.mem_of_norm_le (aeRestrictSet_norm_le_ae μ A hA (f : T →ₘ[μ] W))⟩

theorem truncExhaustion_def {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) (f : X) :
    truncExhaustion hX hA f =
      ⟨aeRestrictSet μ A hA (f : T →ₘ[μ] W),
        hX.mem_of_norm_le (aeRestrictSet_norm_le_ae μ A hA (f : T →ₘ[μ] W))⟩ :=
  rfl

@[simp, grind =]
theorem truncExhaustion_coe {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) (f : X) :
    (truncExhaustion hX hA f : T →ₘ[μ] W) = aeRestrictSet μ A hA (f : T →ₘ[μ] W) :=
  rfl

/-- Exhaustion truncation map viewed on `WithFNorm N`. -/
@[expose]
noncomputable def truncExhaustionWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) (x : WithFNorm N) :
    WithFNorm N :=
  WithFNorm.ofVal (truncExhaustion hX hA x.val)

@[simp, grind =]
theorem truncExhaustionWithFNorm_val {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) (x : WithFNorm N) :
    (truncExhaustionWithFNorm hX hA x).val = truncExhaustion hX hA x.val :=
  rfl

/-- Exhaustion truncation is 1-Lipschitz on `(X, N)`:
`N (truncExhaustion hX hA f - truncExhaustion hX hA g) ≤ N (f - g)`. -/
theorem fNorm_truncExhaustion_sub_le {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) (f g : X) :
    N (truncExhaustion hX hA f - truncExhaustion hX hA g) ≤ N (f - g) := by
  refine hX.norm_le_of_ae_le ?_
  filter_upwards [AEEqFun.coeFn_sub (truncExhaustion hX hA f : T →ₘ[μ] W)
      (truncExhaustion hX hA g : T →ₘ[μ] W),
    aeRestrictSet_coeFn μ A hA (f : T →ₘ[μ] W),
    aeRestrictSet_coeFn μ A hA (g : T →ₘ[μ] W),
    AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (g : T →ₘ[μ] W)] with t hsub1 hrf hrg hsub2
  change ‖((truncExhaustion hX hA f : T →ₘ[μ] W) - (truncExhaustion hX hA g : T →ₘ[μ] W)) t‖ ≤
    ‖((f : T →ₘ[μ] W) - (g : T →ₘ[μ] W)) t‖
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, truncExhaustion_coe, truncExhaustion_coe,
    hrf, hrg]
  by_cases ht : t ∈ A
  · simp [ht]
  · simp [ht, norm_nonneg]

/-- Exhaustion truncation is 1-Lipschitz (hence continuous) on `WithFNorm N`. -/
theorem lipschitzWith_truncExhaustionWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) :
    LipschitzWith 1 (truncExhaustionWithFNorm hX hA) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, WithFNorm.dist_eq, WithFNorm.dist_eq]
  exact fNorm_truncExhaustion_sub_le hX hA x.val y.val

theorem continuous_truncExhaustionWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) :
    Continuous (truncExhaustionWithFNorm hX hA) :=
  (lipschitzWith_truncExhaustionWithFNorm hX hA).continuous

/-- Pointwise convergence of exhaustion truncations in `F`-norm for any exhaustion `Tn` covering
`Set.univ`. -/
theorem tendsto_truncExhaustion_self {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {Tn : ℕ → Set T}
    (hTn_meas : ∀ n, MeasurableSet (Tn n)) (hTn_mono : Monotone Tn)
    (hTn_union : ⋃ n, Tn n = Set.univ) (f : X) :
    Tendsto (fun n ↦ N (f - truncExhaustion hX (hTn_meas n) f)) atTop (𝓝 0) := by
  have hae : ∀ᵐ t ∂μ,
      Tendsto (fun n ↦ ((truncExhaustion hX (hTn_meas n) f : T →ₘ[μ] W) : T → W) t) atTop
        (𝓝 ((f : T →ₘ[μ] W) t)) := by
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ,
        ((truncExhaustion hX (hTn_meas n) f : T →ₘ[μ] W) : T → W) t =
          (Tn n).indicator ((f : T →ₘ[μ] W) : T → W) t := by
      rw [ae_all_iff]
      intro n
      exact aeRestrictSet_coeFn μ (Tn n) (hTn_meas n) (f : T →ₘ[μ] W)
    refine hall.mono fun t ht ↦ ?_
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, t ∈ Tn n₀ :=
      Set.mem_iUnion.mp (hTn_union ▸ Set.mem_univ t)
    refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ ?_
    rw [ht n, Set.indicator_of_mem (hTn_mono hn hn₀)]
  have hdom : ∀ n, ∀ᵐ t ∂μ,
      ‖((truncExhaustion hX (hTn_meas n) f : T →ₘ[μ] W) : T → W) t‖ ≤
        ‖((f : T →ₘ[μ] W) : T → W) t‖ := fun n ↦
    aeRestrictSet_norm_le_ae μ (Tn n) (hTn_meas n) (f : T →ₘ[μ] W)
  have htend := hX.tendsto_of_ae_tendsto f (fun n ↦ truncExhaustion hX (hTn_meas n) f) hae hdom
  refine htend.congr fun n ↦ ?_
  rw [N.map_sub_rev]

/-- Monotonicity of truncation approximation error along an increasing exhaustion: if `m ≤ n`, then
`N (f - truncExhaustion hX (hTn_meas n) f) ≤ N (f - truncExhaustion hX (hTn_meas m) f)`. -/
theorem fNorm_sub_truncExhaustion_antitone {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A B : Set T} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (f : X) :
    N (f - truncExhaustion hX hB f) ≤ N (f - truncExhaustion hX hA f) := by
  refine hX.norm_le_of_ae_le ?_
  filter_upwards [AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (truncExhaustion hX hB f : T →ₘ[μ] W),
    AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (truncExhaustion hX hA f : T →ₘ[μ] W),
    aeRestrictSet_coeFn μ B hB (f : T →ₘ[μ] W),
    aeRestrictSet_coeFn μ A hA (f : T →ₘ[μ] W)] with t hsubB hsubA hB_eq hA_eq
  change ‖((f : T →ₘ[μ] W) - (truncExhaustion hX hB f : T →ₘ[μ] W)) t‖ ≤
    ‖((f : T →ₘ[μ] W) - (truncExhaustion hX hA f : T →ₘ[μ] W)) t‖
  rw [hsubB, Pi.sub_apply, hsubA, Pi.sub_apply, truncExhaustion_coe, truncExhaustion_coe,
    hB_eq, hA_eq]
  by_cases htA : t ∈ A
  · simp [htA, hAB htA]
  · by_cases htB : t ∈ B <;> simp [htA, htB, norm_nonneg]

/-- On any compact subset `Z ⊆ WithFNorm N` and measurable exhaustion `Tn` of `T`, the exhaustion
truncations `truncExhaustion hX (hTn_meas n)` converge uniformly on `Z` to the identity. -/
theorem exists_truncExhaustion_sup_sub_lt {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {Tn : ℕ → Set T}
    (hTn_meas : ∀ n, MeasurableSet (Tn n)) (hTn_mono : Monotone Tn)
    (hTn_union : ⋃ n, Tn n = Set.univ)
    {Z : Set (WithFNorm N)} (hZ : IsCompact Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ z ∈ Z, N (z.val - truncExhaustion hX (hTn_meas n) z.val) < ε) ∧
      sSup ((fun z : WithFNorm N ↦
        N (z.val - truncExhaustion hX (hTn_meas n) z.val)) '' Z) < ε := by
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · exact ⟨0, fun _ _ ↦ ⟨fun _ h ↦ False.elim h, by simpa using hε⟩⟩
  let r : ℝ := ε / 6
  have hr : 0 < r := by positivity
  rcases hZ.elim_nhds_subcover (fun z ↦ Metric.ball z r)
    (fun z _ ↦ Metric.ball_mem_nhds z hr) with ⟨F, hFZ, hZF⟩
  have hex_n : ∀ g : F, ∃ ng : ℕ,
      N (g.1.val - truncExhaustion hX (hTn_meas ng) g.1.val) < r := by
    intro g
    have htend := tendsto_truncExhaustion_self hX hTn_meas hTn_mono hTn_union g.1.val
    obtain ⟨ng, hng⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) r hr)
    refine ⟨ng, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hng ng le_rfl
  choose ng hng using hex_n
  let n₀ : ℕ := F.attach.sup ng
  have h_half : ∀ n ≥ n₀, ∀ z ∈ Z,
      N (z.val - truncExhaustion hX (hTn_meas n) z.val) ≤ ε / 2 := by
    intro n hn z hz
    obtain ⟨g, hgF, hball⟩ := Set.mem_iUnion₂.mp (hZF hz)
    have hdist : N (z.val - g.val) < r := by simpa [Metric.mem_ball] using hball
    have h1 : N (truncExhaustion hX (hTn_meas n) g.val -
        truncExhaustion hX (hTn_meas n) z.val) ≤ N (g.val - z.val) :=
      fNorm_truncExhaustion_sub_le hX (hTn_meas n) g.val z.val
    have h1' : N (truncExhaustion hX (hTn_meas n) g.val -
        truncExhaustion hX (hTn_meas n) z.val) < r := by
      rw [N.map_sub_rev g.val z.val] at h1
      exact h1.trans_lt hdist
    have h2 : N (g.val - truncExhaustion hX (hTn_meas n) g.val) < r := by
      have hle : ng ⟨g, hgF⟩ ≤ n := (Finset.le_sup (Finset.mem_attach _ ⟨g, hgF⟩)).trans hn
      exact (fNorm_sub_truncExhaustion_antitone hX (hTn_meas _) (hTn_meas _)
        (hTn_mono hle) g.val).trans_lt (hng ⟨g, hgF⟩)
    calc
      N (z.val - truncExhaustion hX (hTn_meas n) z.val) ≤
          N (z.val - g.val) + N (g.val - truncExhaustion hX (hTn_meas n) z.val) :=
        N.sub_le _ _ _
      _ ≤ N (z.val - g.val) +
            (N (g.val - truncExhaustion hX (hTn_meas n) g.val) +
              N (truncExhaustion hX (hTn_meas n) g.val -
                truncExhaustion hX (hTn_meas n) z.val)) :=
        add_le_add le_rfl (N.sub_le _ _ _)
      _ ≤ r + (r + r) := by linarith
      _ = ε / 2 := by dsimp [r]; ring
  refine ⟨n₀, fun n hn ↦ ⟨fun z hz ↦ (h_half n hn z hz).trans_lt (half_lt_self hε), ?_⟩⟩
  refine (csSup_le (hZne.image _) ?_).trans_lt (half_lt_self hε)
  rintro _ ⟨z, hz, rfl⟩
  exact h_half n hn z hz

end ExhaustionTruncation

/-! ### Lemma 3.3: Radial Retraction Cutoff Maps -/

section RadialTruncation

/-- Pointwise radial retraction cutoff $T_a(f)(t) = R_a(f(t))$ on `T →ₘ[μ] W` for `0 ≤ a`. -/
@[expose]
noncomputable def radialTruncAE {T : Type*} [MeasurableSpace T] (μ : Measure T) (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (a : ℝ) (ha : 0 ≤ a) (f : T →ₘ[μ] W) :
    T →ₘ[μ] W :=
  AEEqFun.comp (TauCeti.radialRetraction (E := W) a)
    (TauCeti.lipschitzWith_radialRetraction ha).continuous f

variable {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W]

theorem radialTruncAE_coeFn (a : ℝ) (ha : 0 ≤ a) (f : T →ₘ[μ] W) :
    (radialTruncAE μ W a ha f : T → W) =ᵐ[μ] fun t ↦ TauCeti.radialRetraction (E := W) a (f t) :=
  AEEqFun.coeFn_comp _ _ f

theorem radialTruncAE_norm_le_ae (a : ℝ) (ha : 0 ≤ a) (f : T →ₘ[μ] W) :
    ∀ᵐ t ∂μ, ‖(radialTruncAE μ W a ha f : T → W) t‖ ≤ ‖f t‖ := by
  filter_upwards [radialTruncAE_coeFn a ha f] with t ht
  rw [ht, TauCeti.norm_radialRetraction ha]
  exact min_le_left _ _

theorem radialTruncAE_norm_le_bound_ae (a : ℝ) (ha : 0 ≤ a) (f : T →ₘ[μ] W) :
    ∀ᵐ t ∂μ, ‖(radialTruncAE μ W a ha f : T → W) t‖ ≤ a := by
  filter_upwards [radialTruncAE_coeFn a ha f] with t ht
  rw [ht, TauCeti.norm_radialRetraction ha]
  exact min_le_right _ _

/-- Radial retraction cutoff $T_a(f)$ as a self-map of an $F$-admissible subspace `X`. -/
@[expose]
noncomputable def radialTrunc {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) (f : X) : X :=
  ⟨radialTruncAE μ W a ha (f : T →ₘ[μ] W),
    hX.mem_of_norm_le (radialTruncAE_norm_le_ae a ha (f : T →ₘ[μ] W))⟩

theorem radialTrunc_def {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) (f : X) :
    radialTrunc hX a ha f =
      ⟨radialTruncAE μ W a ha (f : T →ₘ[μ] W),
        hX.mem_of_norm_le (radialTruncAE_norm_le_ae a ha (f : T →ₘ[μ] W))⟩ :=
  rfl

@[simp, grind =]
theorem radialTrunc_coe {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) (f : X) :
    (radialTrunc hX a ha f : T →ₘ[μ] W) = radialTruncAE μ W a ha (f : T →ₘ[μ] W) :=
  rfl

/-- Radial retraction cutoff viewed on `WithFNorm N`. -/
@[expose]
noncomputable def radialTruncWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) (x : WithFNorm N) : WithFNorm N :=
  WithFNorm.ofVal (radialTrunc hX a ha x.val)

@[simp, grind =]
theorem radialTruncWithFNorm_val {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) (x : WithFNorm N) :
    (radialTruncWithFNorm hX a ha x).val = radialTrunc hX a ha x.val :=
  rfl

/-- Two-Lipschitz bound for radial truncation:
`N (radialTrunc hX a ha f - radialTrunc hX a ha g) ≤ 2 * N (f - g)`. -/
theorem fNorm_radialTrunc_sub_le {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) (f g : X) :
    N (radialTrunc hX a ha f - radialTrunc hX a ha g) ≤ 2 * N (f - g) := by
  let u : X := radialTrunc hX a ha f - radialTrunc hX a ha g
  have hhalf : N (((2 : 𝕜)⁻¹) • u) ≤ N (f - g) := by
    refine hX.norm_le_of_ae_le ?_
    filter_upwards [AEEqFun.coeFn_smul ((2 : 𝕜)⁻¹) (u : T →ₘ[μ] W),
      AEEqFun.coeFn_sub (radialTrunc hX a ha f : T →ₘ[μ] W) (radialTrunc hX a ha g : T →ₘ[μ] W),
      radialTruncAE_coeFn a ha (f : T →ₘ[μ] W),
      radialTruncAE_coeFn a ha (g : T →ₘ[μ] W),
      AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (g : T →ₘ[μ] W)] with t hsmul hsubu hrf hrg hsubfg
    rw [Submodule.coe_smul, hsmul, Pi.smul_apply, Submodule.coe_sub, hsubu, Pi.sub_apply,
      radialTrunc_coe, radialTrunc_coe, hrf, hrg, Submodule.coe_sub, hsubfg, Pi.sub_apply]
    rw [norm_smul, norm_inv, RCLike.norm_ofNat]
    have h2 : ‖TauCeti.radialRetraction (E := W) a ((f : T →ₘ[μ] W) t) -
        TauCeti.radialRetraction (E := W) a ((g : T →ₘ[μ] W) t)‖ ≤
        2 * ‖((f : T →ₘ[μ] W) t) - ((g : T →ₘ[μ] W) t)‖ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using
        (TauCeti.lipschitzWith_radialRetraction (E := W) ha).dist_le_mul
          ((f : T →ₘ[μ] W) t) ((g : T →ₘ[μ] W) t)
    linarith
  have hu_eq : u = (2 : 𝕜) • (((2 : 𝕜)⁻¹) • u) := by
    rw [smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]
  calc
    N u = N ((2 : 𝕜) • (((2 : 𝕜)⁻¹) • u)) := congrArg N hu_eq
    _ ≤ 2 * N (((2 : 𝕜)⁻¹) • u) := N.map_two_smul_le _
    _ ≤ 2 * N (f - g) := mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- Radial truncation is 2-Lipschitz (hence continuous) on `WithFNorm N`. -/
theorem lipschitzWith_radialTruncWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) :
    LipschitzWith 2 (radialTruncWithFNorm hX a ha) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, WithFNorm.dist_eq, WithFNorm.dist_eq]
  exact fNorm_radialTrunc_sub_le hX a ha x.val y.val

theorem continuous_radialTruncWithFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (a : ℝ) (ha : 0 ≤ a) :
    Continuous (radialTruncWithFNorm hX a ha) :=
  (lipschitzWith_radialTruncWithFNorm hX a ha).continuous

/-- Monotonicity of radial truncation error in the cutoff radius: for `0 ≤ a ≤ b`,
`N (f - radialTrunc hX b hb f) ≤ N (f - radialTrunc hX a ha f)`. -/
theorem fNorm_sub_radialTrunc_antitone {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) (f : X) :
    N (f - radialTrunc hX b hb f) ≤ N (f - radialTrunc hX a ha f) := by
  refine hX.norm_le_of_ae_le ?_
  filter_upwards [AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (radialTrunc hX b hb f : T →ₘ[μ] W),
    AEEqFun.coeFn_sub (f : T →ₘ[μ] W) (radialTrunc hX a ha f : T →ₘ[μ] W),
    radialTruncAE_coeFn b hb (f : T →ₘ[μ] W),
    radialTruncAE_coeFn a ha (f : T →ₘ[μ] W)] with t hsubb hsuba hrb hra
  rw [Submodule.coe_sub, hsubb, Pi.sub_apply, Submodule.coe_sub, hsuba, Pi.sub_apply,
    radialTrunc_coe, radialTrunc_coe, hrb, hra,
    TauCeti.norm_sub_radialRetraction hb, TauCeti.norm_sub_radialRetraction ha]
  exact max_le_max (sub_le_sub_left hab _) le_rfl

/-- Pointwise convergence of radial cutoffs `radialTrunc hX a ha f` as `a → ∞` (along `ℕ`). -/
theorem tendsto_radialTrunc_self {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) (f : X) :
    Tendsto (fun n : ℕ ↦ N (f - radialTrunc hX n n.cast_nonneg f)) atTop (𝓝 0) := by
  have hae : ∀ᵐ t ∂μ,
      Tendsto (fun n : ℕ ↦ ((radialTrunc hX n n.cast_nonneg f : T →ₘ[μ] W) : T → W) t) atTop
        (𝓝 ((f : T →ₘ[μ] W) t)) := by
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ,
        ((radialTrunc hX n n.cast_nonneg f : T →ₘ[μ] W) : T → W) t =
          TauCeti.radialRetraction (E := W) n ((f : T →ₘ[μ] W) t) := by
      rw [ae_all_iff]
      intro n
      exact radialTruncAE_coeFn n n.cast_nonneg (f : T →ₘ[μ] W)
    refine hall.mono fun t ht ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖(f : T →ₘ[μ] W) t‖
    refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ ?_
    rw [ht n]
    exact TauCeti.radialRetraction_of_norm_le (hn₀.trans (Nat.cast_le.mpr hn))
  have hdom : ∀ n : ℕ, ∀ᵐ t ∂μ,
      ‖((radialTrunc hX n n.cast_nonneg f : T →ₘ[μ] W) : T → W) t‖ ≤
        ‖((f : T →ₘ[μ] W) : T → W) t‖ := fun n ↦
    radialTruncAE_norm_le_ae n n.cast_nonneg (f : T →ₘ[μ] W)
  have htend := hX.tendsto_of_ae_tendsto f (fun n : ℕ ↦ radialTrunc hX n n.cast_nonneg f) hae hdom
  refine htend.congr fun n ↦ ?_
  rw [N.map_sub_rev]

/-- On every compact subset `Z ⊆ WithFNorm N` and for every `ε > 0`, there exists `a > 0` such
that `N (z.val - radialTrunc hX a ha z.val) < ε` for all `z ∈ Z`. -/
theorem exists_radialTrunc_sup_sub_lt {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {Z : Set (WithFNorm N)} (hZ : IsCompact Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ ha : 0 ≤ a,
      (∀ z ∈ Z, N (z.val - radialTrunc hX a ha z.val) < ε) ∧
      sSup ((fun z : WithFNorm N ↦
        N (z.val - radialTrunc hX a ha z.val)) '' Z) < ε := by
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · exact ⟨1, zero_lt_one, zero_le_one, fun _ h ↦ False.elim h, by simpa using hε⟩
  let r : ℝ := ε / 8
  have hr : 0 < r := by positivity
  rcases hZ.elim_nhds_subcover (fun z ↦ Metric.ball z r)
    (fun z _ ↦ Metric.ball_mem_nhds z hr) with ⟨F, hFZ, hZF⟩
  have hex_n : ∀ g : F, ∃ ng : ℕ, 1 ≤ ng ∧
      N (g.1.val - radialTrunc hX ng ng.cast_nonneg g.1.val) < r := by
    intro g
    have htend := tendsto_radialTrunc_self hX g.1.val
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) r hr)
    let ng : ℕ := max n₁ 1
    refine ⟨ng, le_max_right n₁ 1, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hn₁ ng (le_max_left n₁ 1)
  choose ng hng_pos hng using hex_n
  let n₀ : ℕ := max (F.attach.sup ng) 1
  have hn₀_pos : (0 : ℝ) < n₀ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have h_half : ∀ z ∈ Z, N (z.val - radialTrunc hX n₀ hn₀_pos.le z.val) ≤ ε / 2 := by
    intro z hz
    obtain ⟨g, hgF, hball⟩ := Set.mem_iUnion₂.mp (hZF hz)
    have hdist : N (z.val - g.val) < r := by simpa [Metric.mem_ball] using hball
    have h1 : N (radialTrunc hX n₀ hn₀_pos.le g.val - radialTrunc hX n₀ hn₀_pos.le z.val) ≤
        2 * N (g.val - z.val) :=
      fNorm_radialTrunc_sub_le hX n₀ hn₀_pos.le g.val z.val
    have h1' : N (radialTrunc hX n₀ hn₀_pos.le g.val - radialTrunc hX n₀ hn₀_pos.le z.val) <
        2 * r := by
      rw [N.map_sub_rev g.val z.val] at h1
      linarith
    have h2 : N (g.val - radialTrunc hX n₀ hn₀_pos.le g.val) < r := by
      have hle : ng ⟨g, hgF⟩ ≤ n₀ :=
        (Finset.le_sup (Finset.mem_attach _ ⟨g, hgF⟩)).trans (le_max_left _ _)
      exact (fNorm_sub_radialTrunc_antitone hX (ng ⟨g, hgF⟩).cast_nonneg hn₀_pos.le
        (Nat.cast_le.mpr hle) g.val).trans_lt (hng ⟨g, hgF⟩)
    calc
      N (z.val - radialTrunc hX n₀ hn₀_pos.le z.val) ≤
          N (z.val - g.val) + N (g.val - radialTrunc hX n₀ hn₀_pos.le z.val) :=
        N.sub_le _ _ _
      _ ≤ N (z.val - g.val) +
            (N (g.val - radialTrunc hX n₀ hn₀_pos.le g.val) +
              N (radialTrunc hX n₀ hn₀_pos.le g.val -
                radialTrunc hX n₀ hn₀_pos.le z.val)) :=
        add_le_add le_rfl (N.sub_le _ _ _)
      _ ≤ r + (r + 2 * r) := by linarith
      _ = ε / 2 := by dsimp [r]; ring
  refine ⟨n₀, hn₀_pos, hn₀_pos.le,
    fun z hz ↦ (h_half z hz).trans_lt (half_lt_self hε), ?_⟩
  refine (csSup_le (hZne.image _) ?_).trans_lt (half_lt_self hε)
  rintro _ ⟨z, hz, rfl⟩
  exact h_half z hz

end RadialTruncation

end Papers.arxiv_2112_00349
