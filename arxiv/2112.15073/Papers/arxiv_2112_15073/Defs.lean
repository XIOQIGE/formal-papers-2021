module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Foundations of the `μ`-Norm of an Operator

This module introduces the basic definitions and immediate properties of the `μ`-norm of a
bounded linear operator on `L²(X, μ)` over a finite (or probability) measure space `(X, μ)`:

* `Papers.«arxiv-2112.15073».projSet`: the orthogonal projection `π_Y : L²(X, μ) →L[ℂ] L²(X, μ)`
  multiplying by the indicator of a measurable set `Y`.
* `Papers.«arxiv-2112.15073».AEPartition`: a finite measurable partition of a measurable set `Y`
  up to `μ`-null sets, together with refinement (`AEPartition.refine`) and subpartition relations
  (`AEPartition.IsSubpartition`), plus bridges to `Finpartition`.
* `Papers.«arxiv-2112.15073».partitionMeanSq`: the partition functional `M_χ(W)`.
* `Papers.«arxiv-2112.15073».muNormSq`, `Papers.«arxiv-2112.15073».muNorm`: `‖W‖_μ²` and `‖W‖_μ`.
* `Papers.«arxiv-2112.15073».muDim`: the `μ`-dimension `dim_μ(H) = ‖π_H‖_μ²` of a closed subspace.
* Basic properties: `‖id‖_μ = 1` (for a probability measure), `‖W‖_μ ≤ ‖W‖`, `‖W₁ W₂‖_μ ≤
  ‖W₁‖ ‖W₂‖_μ`, `‖λ W‖_μ = ‖λ‖ ‖W‖_μ`, and left isometry/unitary invariance `‖U W‖_μ = ‖W‖_μ`.

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 1 (`sec:intro`), equations `(\ref{imath})`, `(\ref{calM})`, `(\ref{mumeasure})`,
  `(\ref{|1|})`, `(\ref{WW})`, `(\ref{lambdaW})`, `(\ref{UWWU})`.
* Section 3.4, definition of `dim_μ(H)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace

section Projectors

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Orthogonal projection `π_s : L²(X, μ) →L[ℂ] L²(X, μ)` acting by pointwise multiplication
with the indicator of a measurable set `s`. -/
def projSet {s : Set X} (hs : MeasurableSet s) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Lp.multiplicationOperator (indicatorConstLp ∞ hs (measure_ne_top μ s) (1 : ℂ))

theorem projSet_def {s : Set X} (hs : MeasurableSet s) :
    projSet μ hs =
      Lp.multiplicationOperator (indicatorConstLp ∞ hs (measure_ne_top μ s) (1 : ℂ)) := by
  rw [projSet]

/-- `π_s f` equals `s.indicator f` almost everywhere. -/
theorem projSet_apply_ae {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    projSet μ hs f =ᵐ[μ] s.indicator f := by
  rw [projSet_def]
  filter_upwards [Lp.multiplicationOperator_ae
    (indicatorConstLp ∞ hs (measure_ne_top μ s) (1 : ℂ)) f,
    indicatorConstLp_coeFn (μ := μ) (p := ∞) (hs := hs)
      (hμs := measure_ne_top μ s) (c := (1 : ℂ))] with x hmul hind
  rw [hmul, hind]
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx]

/-- Two measurable sets that agree `μ`-a.e. induce the same projector. -/
theorem projSet_congr_ae {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s =ᵐ[μ] t) : projSet μ hs = projSet μ ht := by
  ext f
  filter_upwards [projSet_apply_ae μ hs f, projSet_apply_ae μ ht f, hst] with x h1 h2 hx
  rw [h1, h2]
  by_cases hxs : x ∈ s
  · have hxt : x ∈ t := hx.mp hxs
    simp [hxs, hxt]
  · have hxt : x ∉ t := fun h ↦ hxs (hx.mpr h)
    simp [hxs, hxt]

@[simp]
theorem projSet_empty : projSet μ MeasurableSet.empty = 0 := by
  rw [projSet_def, indicatorConstLp_empty, Lp.multiplicationOperator_zero]

@[simp]
theorem projSet_univ : projSet μ MeasurableSet.univ = 1 := by
  rw [projSet_def, indicatorConstLp_univ, Lp.multiplicationOperator_const, one_smul]
  rfl

@[simp]
theorem projSet_comp_projSet {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    projSet μ hs ∘L projSet μ ht = projSet μ (hs.inter ht) := by
  ext f
  filter_upwards [projSet_apply_ae μ hs (projSet μ ht f), projSet_apply_ae μ ht f,
    projSet_apply_ae μ (hs.inter ht) f] with x h1 h2 h3
  rw [comp_apply, h1, h3]
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · simp [hxs, hxt, h2]
    · simp [hxs, hxt, h2]
  · simp [hxs]

@[simp]
theorem projSet_mul_projSet {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    projSet μ hs * projSet μ ht = projSet μ (hs.inter ht) :=
  projSet_comp_projSet μ hs ht

theorem projSet_add_projSet {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    projSet μ hs + projSet μ ht = projSet μ (hs.union ht) + projSet μ (hs.inter ht) := by
  ext f
  simp only [_root_.add_apply]
  filter_upwards [Lp.coeFn_add (projSet μ hs f) (projSet μ ht f),
    Lp.coeFn_add (projSet μ (hs.union ht) f) (projSet μ (hs.inter ht) f),
    projSet_apply_ae μ hs f, projSet_apply_ae μ ht f,
    projSet_apply_ae μ (hs.union ht) f, projSet_apply_ae μ (hs.inter ht) f] with
    x hadd1 hadd2 hsx htx hux hix
  rw [hadd1, hadd2, Pi.add_apply, Pi.add_apply, hsx, htx, hux, hix]
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]

@[simp]
theorem isIdempotentElem_projSet {s : Set X} (hs : MeasurableSet s) :
    IsIdempotentElem (projSet μ hs) := by
  rw [IsIdempotentElem]
  simp [projSet_mul_projSet]

@[simp]
theorem adjoint_projSet {s : Set X} (hs : MeasurableSet s) :
    ContinuousLinearMap.adjoint (projSet μ hs) = projSet μ hs := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [projSet_apply_ae μ hs f, projSet_apply_ae μ hs g] with x hf hg
  rw [hf, hg]
  by_cases hx : x ∈ s <;> simp [hx]

@[simp]
theorem star_projSet {s : Set X} (hs : MeasurableSet s) :
    star (projSet μ hs) = projSet μ hs := by
  rw [star_eq_adjoint, adjoint_projSet]

theorem isStarProjection_projSet {s : Set X} (hs : MeasurableSet s) :
    IsStarProjection (projSet μ hs) :=
  ⟨isIdempotentElem_projSet μ hs, isSelfAdjoint_iff'.2 (adjoint_projSet μ hs)⟩

/-- `π_s` is the orthogonal projection onto the closed range `range (π_s)`. -/
theorem projSet_eq_starProjection {s : Set X} (hs : MeasurableSet s) :
    ∃ (_ : (LinearMap.range (projSet μ hs : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)).HasOrthogonalProjection),
      projSet μ hs =
        (LinearMap.range (projSet μ hs : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)).starProjection := by
  have hsp := (isStarProjection_iff_eq_starProjection_range).1 (isStarProjection_projSet μ hs)
  rcases hsp with ⟨inst, heq⟩
  exact ⟨inst, heq⟩

theorem norm_projSet_apply_le {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ‖projSet μ hs f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [projSet_apply_ae μ hs f] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

theorem norm_projSet_le {s : Set X} (hs : MeasurableSet s) : ‖projSet μ hs‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun f ↦ (norm_projSet_apply_le μ hs f).trans_eq (one_mul _).symm

theorem projSet_eq_zero_of_measure_zero {s : Set X} (hs : MeasurableSet s) (h0 : μ s = 0) :
    projSet μ hs = 0 := by
  have hst : s =ᵐ[μ] (∅ : Set X) := MeasureTheory.ae_eq_empty.mpr h0
  exact (projSet_congr_ae μ hs MeasurableSet.empty hst).trans (projSet_empty μ)

theorem projSet_apply_indicatorConstLp {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsub : t ⊆ s) (c : ℂ) :
    projSet μ hs (indicatorConstLp 2 ht (measure_ne_top μ t) c) =
      indicatorConstLp 2 ht (measure_ne_top μ t) c := by
  apply Lp.ext
  filter_upwards [projSet_apply_ae μ hs (indicatorConstLp 2 ht (measure_ne_top μ t) c),
    indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := ht) (hμs := measure_ne_top μ t) (c := c)]
    with x hx hxt
  rw [hx]
  by_cases hx_t : x ∈ t
  · simp [hsub hx_t]
  · simp [hxt, hx_t]

theorem norm_projSet_of_pos {s : Set X} (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ‖projSet μ hs‖ = 1 := by
  refine le_antisymm (norm_projSet_le μ hs) ?_
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)
  have hfpos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    have hm : 0 < μ.real s := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ s)
    have hpow : 0 < μ.real s ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hm _
    simpa using hpow
  have hfix : projSet μ hs f = f := projSet_apply_indicatorConstLp μ hs hs Subset.rfl 1
  have hle : ‖f‖ ≤ ‖projSet μ hs‖ * ‖f‖ := by
    simpa only [hfix] using (projSet μ hs).le_opNorm f
  exact (mul_le_mul_iff_left₀ hfpos).mp (by simpa only [one_mul] using hle)

theorem norm_projSet_sq_eq {s : Set X} (hs : MeasurableSet s) :
    ‖projSet μ hs‖ ^ 2 = if 0 < μ s then 1 else 0 := by
  by_cases hpos : 0 < μ s
  · simp [hpos, norm_projSet_of_pos μ hs hpos]
  · have h0 : μ s = 0 := le_antisymm (not_lt.mp hpos) zero_le
    simp [hpos, projSet_eq_zero_of_measure_zero μ hs h0]

theorem norm_comp_projSet_le_of_ae_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Lp ℂ 2 μ →L[ℂ] E) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : μ (s \ t) = 0) :
    ‖W ∘L projSet μ hs‖ ≤ ‖W ∘L projSet μ ht‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have hfac : projSet μ hs f = projSet μ ht (projSet μ hs f) := by
    apply Lp.ext
    filter_upwards [projSet_apply_ae μ ht (projSet μ hs f), projSet_apply_ae μ hs f,
      measure_eq_zero_iff_ae_notMem.1 hst] with x h1 h2 hx
    rw [h1]
    by_cases hxt : x ∈ t
    · simp [hxt]
    · simp only [Set.indicator_of_notMem hxt]
      rw [h2]
      by_cases hxs : x ∈ s
      · exact False.elim (hx ⟨hxs, hxt⟩)
      · simp [hxs]
  calc
    ‖(W ∘L projSet μ hs) f‖ = ‖(W ∘L projSet μ ht) (projSet μ hs f)‖ := by
      rw [comp_apply, comp_apply, ← hfac]
    _ ≤ ‖W ∘L projSet μ ht‖ * ‖projSet μ hs f‖ := (W ∘L projSet μ ht).le_opNorm _
    _ ≤ ‖W ∘L projSet μ ht‖ * ‖f‖ := by
      gcongr
      exact norm_projSet_apply_le μ hs f

theorem norm_comp_projSet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Lp ℂ 2 μ →L[ℂ] E) {s : Set X} (hs : MeasurableSet s) :
    ‖W ∘L projSet μ hs‖ ≤ ‖W‖ := by
  calc
    ‖W ∘L projSet μ hs‖ ≤ ‖W‖ * ‖projSet μ hs‖ := opNorm_comp_le _ _
    _ ≤ ‖W‖ * 1 := by gcongr; exact norm_projSet_le μ hs
    _ = ‖W‖ := mul_one _

end Projectors

section Partitions

variable {X : Type*} [MeasurableSpace X]

/-- A finite measurable partition of a set `Y` up to `μ`-null sets. -/
structure AEPartition (μ : Measure X) (Y : Set X) where
  /-- Number of parts in the partition. -/
  size : ℕ
  /-- The indexed family of measurable parts. -/
  part : Fin size → Set X
  /-- Each part is measurable. -/
  measurableSet_part : ∀ i, MeasurableSet (part i)
  /-- Each part is contained in `Y` up to a `μ`-null set. -/
  ae_subset : ∀ i, μ (part i \ Y) = 0
  /-- The union of the parts covers `Y` up to a `μ`-null set. -/
  ae_cover : μ (Y \ ⋃ i, part i) = 0
  /-- Distinct parts intersect in a `μ`-null set. -/
  ae_pairwiseDisjoint : ∀ i j, i ≠ j → μ (part i ∩ part j) = 0

namespace AEPartition

/-- The trivial single-part partition `{Y}` of a measurable set `Y`. -/
def trivial (μ : Measure X) {Y : Set X} (hY : MeasurableSet Y) : AEPartition μ Y where
  size := 1
  part _ := Y
  measurableSet_part _ := hY
  ae_subset _ := by simp
  ae_cover := by
    have hcov : Y \ ⋃ _ : Fin 1, Y = (∅ : Set X) := by ext x; simp
    simp [hcov]
  ae_pairwiseDisjoint i j hij := False.elim (hij (Subsingleton.elim i j))

/-- The two-part partition `{A, Y \ A}` of a measurable set `Y`. -/
def ofBipartition (μ : Measure X) {Y A : Set X} (hY : MeasurableSet Y) (hA : MeasurableSet A)
    (hAY : A ⊆ Y) : AEPartition μ Y where
  size := 2
  part i := if i = 0 then A else Y \ A
  measurableSet_part i := by fin_cases i <;> [exact hA; exact hY.diff hA]
  ae_subset i := by
    fin_cases i
    · simp [sdiff_eq_empty.2 hAY]
    · simp
  ae_cover := by
    have hcov : Y \ ⋃ i : Fin 2, (if i = 0 then A else Y \ A) = ∅ := by
      ext x
      simp only [mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hx h
      by_cases hxA : x ∈ A
      · exact h 0 (by simp [hxA])
      · exact h 1 (by simp [hx, hxA])
    simp [hcov]
  ae_pairwiseDisjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp
    · simp
    · exact False.elim (hij rfl)

/-- Common refinement `χ ∨ κ = {Y_j ∩ X_k}` of two `μ`-a.e. partitions of `Y`. -/
@[expose] def refine {μ : Measure X} {Y : Set X} (χ κ : AEPartition μ Y) : AEPartition μ Y where
  size := χ.size * κ.size
  part p := χ.part (finProdFinEquiv.symm p).1 ∩ κ.part (finProdFinEquiv.symm p).2
  measurableSet_part p :=
    (χ.measurableSet_part _).inter (κ.measurableSet_part _)
  ae_subset p :=
    measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) (χ.ae_subset _)
  ae_cover := by
    have hsub : Y \ ⋃ p : Fin (χ.size * κ.size),
        (χ.part (finProdFinEquiv.symm p).1 ∩ κ.part (finProdFinEquiv.symm p).2) ⊆
        (Y \ ⋃ i, χ.part i) ∪ (Y \ ⋃ j, κ.part j) := by
      intro x hx
      simp only [mem_sdiff, mem_iUnion, not_exists] at hx
      by_cases h1 : ∃ i, x ∈ χ.part i
      · obtain ⟨i, hi⟩ := h1
        right
        refine ⟨hx.1, ?_⟩
        rw [mem_iUnion]
        rintro ⟨j, hj⟩
        exact hx.2 (finProdFinEquiv (i, j)) (by simpa using ⟨hi, hj⟩)
      · left
        exact ⟨hx.1, by simpa [mem_iUnion] using h1⟩
    exact measure_mono_null hsub (measure_union_null χ.ae_cover κ.ae_cover)
  ae_pairwiseDisjoint p q hpq := by
    rcases ne_or_eq (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 with h1 | h1
    · have hsub :
          (χ.part (finProdFinEquiv.symm p).1 ∩ κ.part (finProdFinEquiv.symm p).2) ∩
          (χ.part (finProdFinEquiv.symm q).1 ∩ κ.part (finProdFinEquiv.symm q).2) ⊆
          χ.part (finProdFinEquiv.symm p).1 ∩ χ.part (finProdFinEquiv.symm q).1 := by
        intro x hx; exact ⟨hx.1.1, hx.2.1⟩
      exact measure_mono_null hsub (χ.ae_pairwiseDisjoint _ _ h1)
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        intro h2
        apply hpq
        apply finProdFinEquiv.symm.injective
        exact Prod.ext h1 h2
      have hsub :
          (χ.part (finProdFinEquiv.symm p).1 ∩ κ.part (finProdFinEquiv.symm p).2) ∩
          (χ.part (finProdFinEquiv.symm q).1 ∩ κ.part (finProdFinEquiv.symm q).2) ⊆
          κ.part (finProdFinEquiv.symm p).2 ∩ κ.part (finProdFinEquiv.symm q).2 := by
        intro x hx; exact ⟨hx.1.2, hx.2.2⟩
      exact measure_mono_null hsub (κ.ae_pairwiseDisjoint _ _ h2)

theorem refine_size {μ : Measure X} {Y : Set X} (χ κ : AEPartition μ Y) :
    (χ.refine κ).size = χ.size * κ.size :=
  rfl

@[simp]
theorem refine_part {μ : Measure X} {Y : Set X} (χ κ : AEPartition μ Y)
    (p : Fin (χ.refine κ).size) :
    (χ.refine κ).part p =
      χ.part (finProdFinEquiv.symm (p.cast (refine_size χ κ))).1 ∩
        κ.part (finProdFinEquiv.symm (p.cast (refine_size χ κ))).2 :=
  rfl

/-- `χ'` is a subpartition of `χ` if every part of `χ'` is `μ`-a.e. contained in some part
of `χ`. -/
def IsSubpartition {μ : Measure X} {Y : Set X} (χ' χ : AEPartition μ Y) : Prop :=
  ∀ i', ∃ i, μ (χ'.part i' \ χ.part i) = 0

theorem isSubpartition_iff {μ : Measure X} {Y : Set X} (χ' χ : AEPartition μ Y) :
    χ'.IsSubpartition χ ↔ ∀ i', ∃ i, μ (χ'.part i' \ χ.part i) = 0 :=
  Iff.rfl

theorem isSubpartition_refl {μ : Measure X} {Y : Set X} (χ : AEPartition μ Y) :
    χ.IsSubpartition χ :=
  fun i ↦ ⟨i, by simp⟩

theorem isSubpartition_trans {μ : Measure X} {Y : Set X} {χ₁ χ₂ χ₃ : AEPartition μ Y}
    (h₁₂ : χ₁.IsSubpartition χ₂) (h₂₃ : χ₂.IsSubpartition χ₃) :
    χ₁.IsSubpartition χ₃ := by
  intro i₁
  obtain ⟨i₂, hi₂⟩ := h₁₂ i₁
  obtain ⟨i₃, hi₃⟩ := h₂₃ i₂
  refine ⟨i₃, measure_mono_null (fun x hx ↦ ?_) (measure_union_null hi₂ hi₃)⟩
  by_cases hx2 : x ∈ χ₂.part i₂
  · exact Or.inr ⟨hx2, hx.2⟩
  · exact Or.inl ⟨hx.1, hx2⟩

theorem refine_isSubpartition_left {μ : Measure X} {Y : Set X} (χ κ : AEPartition μ Y) :
    (χ.refine κ).IsSubpartition χ := by
  intro p
  refine ⟨(finProdFinEquiv.symm (p.cast (refine_size χ κ))).1, ?_⟩
  simp [sdiff_eq_empty.2 inter_subset_left]

theorem refine_isSubpartition_right {μ : Measure X} {Y : Set X} (χ κ : AEPartition μ Y) :
    (χ.refine κ).IsSubpartition κ := by
  intro p
  refine ⟨(finProdFinEquiv.symm (p.cast (refine_size χ κ))).2, ?_⟩
  simp [sdiff_eq_empty.2 inter_subset_right]

/-- Finite subpartition of a measurable `Finpartition` of `univ`. -/
@[expose] def ofFinpartition (μ : Measure X) (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) : AEPartition μ Set.univ where
  size := P.parts.card
  part i := (P.parts.equivFin.symm i).1
  measurableSet_part i := hP _ (P.parts.equivFin.symm i).2
  ae_subset _ := by simp
  ae_cover := by
    have hcov : (Set.univ : Set X) \ ⋃ i : Fin P.parts.card,
        (P.parts.equivFin.symm i).1 = ∅ := by
      ext x
      simp only [mem_sdiff, mem_univ, mem_iUnion, true_and, mem_empty_iff_false, iff_false,
        not_not]
      have hx : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ x
      rw [Finset.sup_eq_iSup] at hx
      simp only [iSup_eq_iUnion, id_eq, mem_iUnion, exists_prop] at hx
      obtain ⟨A, hAP, hxA⟩ := hx
      refine ⟨P.parts.equivFin ⟨A, hAP⟩, ?_⟩
      simpa using hxA
    simp [hcov]
  ae_pairwiseDisjoint i j hij := by
    have hne : (P.parts.equivFin.symm i).1 ≠ (P.parts.equivFin.symm j).1 := fun heq ↦
      hij (P.parts.equivFin.symm.injective (Subtype.ext heq))
    have hdisj : Disjoint (P.parts.equivFin.symm i).1 (P.parts.equivFin.symm j).1 :=
      P.disjoint (P.parts.equivFin.symm i).2 (P.parts.equivFin.symm j).2 hne
    simp [hdisj.inter_eq]

theorem ofFinpartition_size (μ : Measure X) (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    (ofFinpartition μ P hP).size = P.parts.card :=
  rfl

@[simp]
theorem ofFinpartition_part (μ : Measure X) (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (i : Fin (ofFinpartition μ P hP).size) :
    (ofFinpartition μ P hP).part i =
      (P.parts.equivFin.symm (i.cast (ofFinpartition_size μ P hP))).1 :=
  rfl

/-- Measure of a union of `μ`-a.e. pairwise disjoint measurable sets equals the sum of their
measures. -/
theorem measure_iUnion_eq_sum_of_ae_pairwiseDisjoint {ι : Type*} [Fintype ι]
    {μ : Measure X} {s : ι → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hdisj : ∀ i j, i ≠ j → μ (s i ∩ s j) = 0) :
    μ (⋃ i, s i) = ∑ i, μ (s i) := by
  classical
  have hind : ∀ n : ℕ, ∀ (f : Fin n → Set X), (∀ i, MeasurableSet (f i)) →
      (∀ i j, i ≠ j → μ (f i ∩ f j) = 0) → μ (⋃ i, f i) = ∑ i, μ (f i) := by
    intro n
    induction n with
    | zero => intro f _ _; simp
    | succ n ih =>
      intro f hf hfd
      have hsplit : (⋃ i : Fin (n + 1), f i) =
          (⋃ i : Fin n, f i.castSucc) ∪ f (Fin.last n) := by
        ext x
        simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
      rw [hsplit]
      have hm2 : MeasurableSet (f (Fin.last n)) := hf (Fin.last n)
      have hinter : μ ((⋃ i : Fin n, f i.castSucc) ∩ f (Fin.last n)) = 0 := by
        rw [iUnion_inter]
        refine measure_iUnion_null fun i ↦ hfd i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne
      have hadd := measure_union_add_inter (μ := μ) (⋃ i : Fin n, f i.castSucc) hm2
      rw [hinter, add_zero] at hadd
      rw [hadd, ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
        (fun i j hij ↦ hfd _ _ (Fin.castSucc_injective n |>.ne hij)), Fin.sum_univ_castSucc]
  let e := Fintype.equivFin ι
  rw [← Function.Surjective.iUnion_comp e.symm.surjective s,
    ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
  exact hind (Fintype.card ι) (fun i ↦ s (e.symm i)) (fun i ↦ hs _)
    (fun i j hij ↦ hdisj _ _ (e.symm.injective.ne hij))

/-- Sum of `μ`-measures of parts of an `AEPartition` of `Y` equals `μ Y`. -/
theorem sum_measure_eq {μ : Measure X} {Y : Set X} (χ : AEPartition μ Y) :
    ∑ i : Fin χ.size, μ (χ.part i) = μ Y := by
  have h1 : μ (⋃ i, χ.part i) = ∑ i, μ (χ.part i) :=
    measure_iUnion_eq_sum_of_ae_pairwiseDisjoint χ.measurableSet_part χ.ae_pairwiseDisjoint
  have hsub_null : μ ((⋃ i, χ.part i) \ Y) = 0 := by
    rw [iUnion_sdiff]
    exact measure_iUnion_null χ.ae_subset
  have h2 : μ (⋃ i, χ.part i) = μ Y :=
    measure_congr (MeasureTheory.ae_eq_set.mpr ⟨hsub_null, χ.ae_cover⟩)
  rw [← h1, h2]

/-- Sum of `μ.real` of parts of an `AEPartition` of `Y` equals `μ.real Y`. -/
theorem sum_measureReal_eq {μ : Measure X} [IsFiniteMeasure μ] {Y : Set X}
    (χ : AEPartition μ Y) :
    ∑ i : Fin χ.size, μ.real (χ.part i) = μ.real Y := by
  have hsum := sum_measure_eq χ
  have hne : ∀ i : Fin χ.size, μ (χ.part i) ≠ ⊤ := fun i ↦ measure_ne_top μ _
  rw [measureReal_def, ← hsum, ENNReal.toReal_sum fun i _ ↦ hne i]
  rfl

end AEPartition

end Partitions

section MuNorm

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Partition functional `M_χ(W) = ∑ j, μ(Y_j) ‖W π_{Y_j}‖²` for `χ = {Y_1, ..., Y_J}`. -/
def partitionMeanSq (χ : AEPartition μ Set.univ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : ℝ :=
  ∑ i : Fin χ.size, μ.real (χ.part i) * ‖W ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2

theorem partitionMeanSq_def (χ : AEPartition μ Set.univ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ χ W =
      ∑ i : Fin χ.size, μ.real (χ.part i) * ‖W ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2 := by
  rw [partitionMeanSq]

theorem partitionMeanSq_nonneg (χ : AEPartition μ Set.univ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    0 ≤ partitionMeanSq μ χ W := by
  rw [partitionMeanSq_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

theorem partitionMeanSq_le_opNorm_sq (χ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ χ W ≤ μ.real Set.univ * ‖W‖ ^ 2 := by
  rw [partitionMeanSq_def]
  calc
    ∑ i : Fin χ.size, μ.real (χ.part i) * ‖W ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2
        ≤ ∑ i : Fin χ.size, μ.real (χ.part i) * ‖W‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      gcongr
      exact norm_comp_projSet_le μ W (χ.measurableSet_part i)
    _ = (∑ i : Fin χ.size, μ.real (χ.part i)) * ‖W‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = μ.real Set.univ * ‖W‖ ^ 2 := by
      rw [AEPartition.sum_measureReal_eq χ]

theorem partitionMeanSq_smul (χ : AEPartition μ Set.univ) (c : ℂ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ χ (c • W) = ‖c‖ ^ 2 * partitionMeanSq μ χ W := by
  simp only [partitionMeanSq_def, ContinuousLinearMap.smul_comp, norm_smul, mul_pow,
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem partitionMeanSq_comp_le (χ : AEPartition μ Set.univ)
    (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ χ (W₁ ∘L W₂) ≤ ‖W₁‖ ^ 2 * partitionMeanSq μ χ W₂ := by
  simp only [partitionMeanSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomp : (W₁ ∘L W₂) ∘L projSet μ (χ.measurableSet_part i) =
      W₁ ∘L (W₂ ∘L projSet μ (χ.measurableSet_part i)) := rfl
  have hnorm : ‖(W₁ ∘L W₂) ∘L projSet μ (χ.measurableSet_part i)‖ ≤
      ‖W₁‖ * ‖W₂ ∘L projSet μ (χ.measurableSet_part i)‖ := by
    rw [hcomp]
    exact opNorm_comp_le _ _
  have hsq : ‖(W₁ ∘L W₂) ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2 ≤
      ‖W₁‖ ^ 2 * ‖W₂ ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa [mul_pow] using h1
  calc
    μ.real (χ.part i) * ‖(W₁ ∘L W₂) ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2
        ≤ μ.real (χ.part i) * (‖W₁‖ ^ 2 * ‖W₂ ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq measureReal_nonneg
    _ = ‖W₁‖ ^ 2 * (μ.real (χ.part i) * ‖W₂ ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2) := by
      ring

/-- Squared `μ`-norm `‖W‖_μ² = inf_χ M_χ(W)`. -/
def muNormSq (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : ℝ :=
  ⨅ χ : AEPartition μ Set.univ, partitionMeanSq μ χ W

theorem muNormSq_def (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNormSq μ W = ⨅ χ : AEPartition μ Set.univ, partitionMeanSq μ χ W := by
  rw [muNormSq]

/-- The `μ`-norm `‖W‖_μ = √(inf_χ M_χ(W))`. -/
def muNorm (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : ℝ :=
  Real.sqrt (muNormSq μ W)

theorem muNorm_def (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ W = Real.sqrt (muNormSq μ W) := by
  rw [muNorm]

private lemma bddBelow_partitionMeanSq (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    BddBelow (Set.range fun χ : AEPartition μ Set.univ ↦ partitionMeanSq μ χ W) :=
  ⟨0, by rintro _ ⟨χ, rfl⟩; exact partitionMeanSq_nonneg μ χ W⟩

omit [IsFiniteMeasure μ] in
private lemma nonempty_aePartition : Nonempty (AEPartition μ Set.univ) :=
  ⟨AEPartition.trivial μ MeasurableSet.univ⟩

theorem muNormSq_nonneg (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : 0 ≤ muNormSq μ W := by
  have := nonempty_aePartition μ
  rw [muNormSq_def]
  exact le_ciInf fun χ ↦ partitionMeanSq_nonneg μ χ W

@[simp]
theorem muNorm_sq (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : muNorm μ W ^ 2 = muNormSq μ W :=
  Real.sq_sqrt (muNormSq_nonneg μ W)

theorem muNorm_nonneg (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : 0 ≤ muNorm μ W :=
  Real.sqrt_nonneg _

theorem muNormSq_le_partitionMeanSq (χ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNormSq μ W ≤ partitionMeanSq μ χ W := by
  rw [muNormSq_def]
  exact ciInf_le (bddBelow_partitionMeanSq μ W) χ

theorem muNorm_le_sqrt_partitionMeanSq (χ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ W ≤ Real.sqrt (partitionMeanSq μ χ W) :=
  Real.sqrt_le_sqrt (muNormSq_le_partitionMeanSq μ χ W)

theorem muNorm_eq_iInf (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ W = ⨅ χ : AEPartition μ Set.univ, Real.sqrt (partitionMeanSq μ χ W) := by
  have := nonempty_aePartition μ
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun χ ↦ muNorm_le_sqrt_partitionMeanSq μ χ W
  · rw [← Real.sqrt_sq (le_ciInf fun χ ↦ Real.sqrt_nonneg (partitionMeanSq μ χ W)), muNorm_def]
    refine Real.sqrt_le_sqrt (le_ciInf fun χ ↦ ?_)
    have hle : ⨅ κ : AEPartition μ Set.univ, Real.sqrt (partitionMeanSq μ κ W) ≤
        Real.sqrt (partitionMeanSq μ χ W) :=
      ciInf_le ⟨0, by rintro _ ⟨κ, rfl⟩; exact Real.sqrt_nonneg _⟩ χ
    calc
      (⨅ κ : AEPartition μ Set.univ, Real.sqrt (partitionMeanSq μ κ W)) ^ 2
          ≤ Real.sqrt (partitionMeanSq μ χ W) ^ 2 :=
        pow_le_pow_left₀ (le_ciInf fun _ ↦ Real.sqrt_nonneg _) hle 2
      _ = partitionMeanSq μ χ W := Real.sq_sqrt (partitionMeanSq_nonneg μ χ W)

theorem le_muNormSq_iff {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {a : ℝ} :
    a ≤ muNormSq μ W ↔ ∀ χ : AEPartition μ Set.univ, a ≤ partitionMeanSq μ χ W := by
  have := nonempty_aePartition μ
  rw [muNormSq_def]
  exact le_ciInf_iff (bddBelow_partitionMeanSq μ W)

theorem exists_partitionMeanSq_lt {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : AEPartition μ Set.univ, partitionMeanSq μ χ W < muNormSq μ W + ε := by
  have := nonempty_aePartition μ
  rw [muNormSq_def]
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

theorem exists_sqrt_partitionMeanSq_lt {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : AEPartition μ Set.univ, Real.sqrt (partitionMeanSq μ χ W) < muNorm μ W + ε := by
  have := nonempty_aePartition μ
  rw [muNorm_eq_iInf]
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

/-- **Equation `(\ref{|1|})` (bound)**: `‖W‖_μ ≤ √(μ(X)) ‖W‖`, and in particular `‖W‖_μ ≤ ‖W‖`
when `μ` is a probability measure. -/
theorem muNorm_le_sqrt_measure_mul_opNorm (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ W ≤ Real.sqrt (μ.real Set.univ) * ‖W‖ := by
  have h1 : muNormSq μ W ≤ μ.real Set.univ * ‖W‖ ^ 2 :=
    (muNormSq_le_partitionMeanSq μ (AEPartition.trivial μ MeasurableSet.univ) W).trans
      (partitionMeanSq_le_opNorm_sq μ _ W)
  rw [muNorm_def]
  calc
    Real.sqrt (muNormSq μ W) ≤ Real.sqrt (μ.real Set.univ * ‖W‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (μ.real Set.univ) * ‖W‖ := by
      rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (norm_nonneg W)]

/-- **Equation `(\ref{|1|})` (bound on probability space)**: `‖W‖_μ ≤ ‖W‖`. -/
theorem muNorm_le_opNorm [IsProbabilityMeasure μ] (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ W ≤ ‖W‖ := by
  simpa using muNorm_le_sqrt_measure_mul_opNorm μ W

/-- **Equation `(\ref{|1|})` (identity)**: `‖id‖_μ = 1` for a probability measure. -/
@[simp]
theorem muNorm_id [IsProbabilityMeasure μ] :
    muNorm μ (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) = 1 := by
  have hsq : muNormSq μ (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) = 1 := by
    refine le_antisymm ?_ ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
    · have hle := muNorm_le_opNorm μ (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ))
      rw [← muNorm_sq]
      nlinarith [norm_id_le (𝕜 := ℂ) (E := Lp ℂ 2 μ), muNorm_nonneg μ (.id ℂ (Lp ℂ 2 μ))]
    · refine le_of_eq ?_
      rw [partitionMeanSq_def]
      calc
        (1 : ℝ) = μ.real Set.univ := by simp
        _ = ∑ i : Fin χ.size, μ.real (χ.part i) :=
          (AEPartition.sum_measureReal_eq χ).symm
        _ = ∑ i : Fin χ.size, μ.real (χ.part i) * ‖projSet μ (χ.measurableSet_part i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_projSet_sq_eq]
          split_ifs with hpos
          · ring
          · have h0 : μ (χ.part i) = 0 := le_antisymm (not_lt.1 hpos) zero_le
            simp [measureReal_def, h0]
        _ = ∑ i : Fin χ.size, μ.real (χ.part i) *
              ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2 :=
          rfl
  rw [muNorm_def, hsq, Real.sqrt_one]

@[simp]
theorem muNorm_one [IsProbabilityMeasure μ] :
    muNorm μ (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 :=
  muNorm_id μ

@[simp]
theorem muNorm_zero : muNorm μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 0 := by
  refine le_antisymm ?_ (muNorm_nonneg μ 0)
  calc
    muNorm μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≤
        Real.sqrt (μ.real Set.univ) * ‖(0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ :=
      muNorm_le_sqrt_measure_mul_opNorm μ 0
    _ = 0 := by simp

/-- **Equation `(\ref{WW})`**: `‖W₁ W₂‖_μ ≤ ‖W₁‖ ‖W₂‖_μ`. -/
theorem muNorm_comp_le (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (W₁ ∘L W₂) ≤ ‖W₁‖ * muNorm μ W₂ := by
  have := nonempty_aePartition μ
  rw [muNorm_def, muNorm_def]
  calc
    Real.sqrt (muNormSq μ (W₁ ∘L W₂))
        ≤ Real.sqrt (‖W₁‖ ^ 2 * muNormSq μ W₂) := by
          refine Real.sqrt_le_sqrt ?_
          have h1 : ∀ χ : AEPartition μ Set.univ,
              muNormSq μ (W₁ ∘L W₂) ≤ ‖W₁‖ ^ 2 * partitionMeanSq μ χ W₂ := fun χ ↦
            (muNormSq_le_partitionMeanSq μ χ (W₁ ∘L W₂)).trans (partitionMeanSq_comp_le μ χ W₁ W₂)
          by_cases hW1 : ‖W₁‖ = 0
          · have h0 := h1 (AEPartition.trivial μ MeasurableSet.univ)
            simpa [hW1] using h0
          · have hpos : 0 < ‖W₁‖ ^ 2 := sq_pos_of_ne_zero hW1
            rw [← div_le_iff₀' hpos, le_muNormSq_iff]
            intro χ
            rw [div_le_iff₀' hpos]
            exact h1 χ
    _ = ‖W₁‖ * Real.sqrt (muNormSq μ W₂) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg W₁)]

theorem muNorm_mul_le (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (W₁ * W₂) ≤ ‖W₁‖ * muNorm μ W₂ :=
  muNorm_comp_le μ W₁ W₂

/-- **Equation `(\ref{lambdaW})`**: `‖λ W‖_μ = ‖λ‖ ‖W‖_μ` for any scalar `λ ∈ ℂ`. -/
@[simp]
theorem muNorm_smul (c : ℂ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (c • W) = ‖c‖ * muNorm μ W := by
  have hle : ∀ (d : ℂ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      muNormSq μ (d • T) ≤ ‖d‖ ^ 2 * muNormSq μ T := by
    intro d T
    by_cases hd : d = 0
    · subst hd
      have h0 : muNormSq μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 0 := by
        rw [← muNorm_sq, muNorm_zero]; norm_num
      rw [zero_smul ℂ T, h0]
      simp
    · have hdpos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd)
      have h : ∀ χ, muNormSq μ (d • T) ≤ ‖d‖ ^ 2 * partitionMeanSq μ χ T := fun χ ↦
        (muNormSq_le_partitionMeanSq μ χ (d • T)).trans_eq (partitionMeanSq_smul μ χ d T)
      rw [← div_le_iff₀' hdpos, le_muNormSq_iff]
      intro χ
      rw [div_le_iff₀' hdpos]
      exact h χ
  have hsq : muNormSq μ (c • W) = ‖c‖ ^ 2 * muNormSq μ W := by
    refine le_antisymm (hle c W) ?_
    by_cases hc : c = 0
    · simp [hc, muNormSq_nonneg μ]
    · have hcpos : 0 < ‖c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hc)
      have hinv := hle c⁻¹ (c • W)
      rw [inv_smul_smul₀ hc, norm_inv, inv_pow] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hcpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul
  rw [muNorm_def, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c), ← muNorm_def]

@[simp]
theorem muNorm_neg (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : muNorm μ (-W) = muNorm μ W := by
  rw [← neg_one_smul ℂ W, muNorm_smul]
  simp

/-- Left composition with a linear isometry preserves the `μ`-norm: `‖U W‖_μ = ‖W‖_μ`. -/
theorem muNorm_isometry_comp {U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ}
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (U.toContinuousLinearMap ∘L W) = muNorm μ W := by
  have heq : ∀ χ : AEPartition μ Set.univ,
      partitionMeanSq μ χ (U.toContinuousLinearMap ∘L W) = partitionMeanSq μ χ W := by
    intro χ
    rw [partitionMeanSq_def, partitionMeanSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hnorm : ‖(U.toContinuousLinearMap ∘L W) ∘L projSet μ (χ.measurableSet_part i)‖ =
        ‖W ∘L projSet μ (χ.measurableSet_part i)‖ := by
      refine le_antisymm ?_ ?_
      · refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
        simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
        exact (W ∘L projSet μ (χ.measurableSet_part i)).le_opNorm f
      · refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
        have hle :=
          ((U.toContinuousLinearMap ∘L W) ∘L projSet μ (χ.measurableSet_part i)).le_opNorm f
        simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometry.norm_map] using hle
    rw [hnorm]
  simp only [muNorm_def, muNormSq_def, heq]

/-- **Equation `(\ref{UWWU})`**: `‖U W‖_μ = ‖W‖_μ` for any unitary operator `U` (represented as a
linear isometry equivalence `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ`). -/
theorem muNorm_unitary_comp (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (U.toLinearIsometry.toContinuousLinearMap ∘L W) = muNorm μ W :=
  muNorm_isometry_comp μ (U := U.toLinearIsometry) W

/-- The `μ`-dimension `dim_μ(H) = ‖π_H‖_μ²` of a closed subspace `H ⊆ L²(X, μ)`. -/
def muDim (H : Submodule ℂ (Lp ℂ 2 μ)) [H.HasOrthogonalProjection] : ℝ :=
  muNormSq μ H.starProjection

theorem muDim_def (H : Submodule ℂ (Lp ℂ 2 μ)) [H.HasOrthogonalProjection] :
    muDim μ H = muNormSq μ H.starProjection := by
  rw [muDim]

theorem muDim_nonneg (H : Submodule ℂ (Lp ℂ 2 μ)) [H.HasOrthogonalProjection] :
    0 ≤ muDim μ H :=
  muNormSq_nonneg μ _

end MuNorm

end Papers.arxiv_2112_15073

