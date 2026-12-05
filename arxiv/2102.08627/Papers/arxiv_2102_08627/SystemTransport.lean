/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Dynamics.Ergodic.Exactness
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic

import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Measure-Theoretic System Transport, Averaged Fiber Measures, and Fiber-Splitting Entropy

Reusable paper-level measure-theoretic infrastructure for É. Charlier, C. Cisternino, and
K. Dajani, *Dynamical behavior of alternate base expansions* (`arXiv:2102.08627v1`):

1. **Mod-0 isomorphism invariance of Kolmogorov–Sinai entropy**:
   `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_le_of_ae_semiconj` and
   `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_eq_of_isMeasurablyIsomorphic`, extending
   exact-conjugacy
   invariance (`MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_congr_equiv`) to
   almost-everywhere semiconjugacies and mod-0 measurable isomorphisms
   (`MeasureTheory.IsMeasurablyIsomorphic`).
2. **Averaged fiber measures on `Fin p × X`**:
   `Papers.«arxiv-2102.08627».finAvgMeasure`, modeling $\mu_{\boldsymbol{\beta}}$ and $\lambda_p$ on
   $\mathcal{T}_p$, together with probability preservation, absolute-continuity equivalence,
   slice integration (`Papers.«arxiv-2102.08627».lintegral_finAvgMeasure_slice` and
   `Papers.«arxiv-2102.08627».integral_finAvgMeasure_slice`), and density transport
   (`Papers.«arxiv-2102.08627».finAvgMeasure_withDensity`,
   `Papers.«arxiv-2102.08627».fiberDensity_eq_sum_indicator`).
3. **Fiber-splitting Kolmogorov–Sinai entropy on `Fin p × X`**:
   `Papers.«arxiv-2102.08627».measurePreserving_prod_fiberMap`,
   `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_prod_fiberMap`, and the cyclic skew-product
   corollary
   `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_cyclic_skew` via Abramov's forward power law.
4. **Measurable-retraction dynamical system transport**:
   `Papers.«arxiv-2102.08627».transport_system_of_leftInverse` and its `MeasurableEquiv`
   specialization
   `Papers.«arxiv-2102.08627».transport_system_of_measurableEquiv`, transporting probability,
   invariance, mod-0
   isomorphism, measure equivalence, ergodicity, Kolmogorov–Sinai entropy, and uniqueness of
   absolutely continuous invariant probability measures in a single step.

## Main declarations

- `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_le_of_ae_semiconj`,
  `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_eq_of_isMeasurablyIsomorphic`.
- `Papers.«arxiv-2102.08627».finAvgMeasure`, `Papers.«arxiv-2102.08627».finAvgMeasure_def`,
  `Papers.«arxiv-2102.08627».finAvgMeasure_apply`,
  `Papers.«arxiv-2102.08627».finAvgMeasure_apply_singleton_prod`,
  `Papers.«arxiv-2102.08627».finAvgMeasure_apply_iUnion_slice`,
  `Papers.«arxiv-2102.08627».isProbabilityMeasure_finAvgMeasure`,
  `Papers.«arxiv-2102.08627».finAvgMeasure_absolutelyContinuous_iff`,
  `Papers.«arxiv-2102.08627».lintegral_finAvgMeasure_slice`,
  `Papers.«arxiv-2102.08627».integral_finAvgMeasure_slice`,
  `Papers.«arxiv-2102.08627».finAvgMeasure_withDensity`,
  `Papers.«arxiv-2102.08627».fiberDensity_eq_sum_indicator`.
- `Papers.«arxiv-2102.08627».measurePreserving_prod_fiberMap`,
  `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_prod_fiberMap`,
  `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_cyclic_skew`.
- `Papers.«arxiv-2102.08627».transport_system_of_leftInverse`,
  `Papers.«arxiv-2102.08627».transport_system_of_measurableEquiv`.

## Source correspondence

Corresponds to `Charlier-Cisternino-Dajani.tex`:
- Section 4 (`Pro : Entropy`, lines 1090–1103): `kolmogorovSinaiEntropy_prod_fiberMap`,
  `kolmogorovSinaiEntropy_cyclic_skew`.
- Section 4 (`Thm : GlobalTheoremAlternateBaseExtended`, lines 1162–1181),
  Section 5 (`Thm : IsomorphismLazy` and lazy theorems, lines 1396–1466),
  Section 6 (`Thm : AlternateBaseIsomorphism`, $\sigma_p$ theorem, and lazy-shift remark,
  lines 1520–1573): `kolmogorovSinaiEntropy_le_of_ae_semiconj`,
  `kolmogorovSinaiEntropy_eq_of_isMeasurablyIsomorphic`, `transport_system_of_leftInverse`,
  `transport_system_of_measurableEquiv`.
- Section 4.3 (`Lem : Samuel`, `Pro : DensityMuB`, `Eq : densite`, lines 1269–1305):
  `finAvgMeasure`, `isProbabilityMeasure_finAvgMeasure`,
  `finAvgMeasure_absolutelyContinuous_iff`, `lintegral_finAvgMeasure_slice`,
  `integral_finAvgMeasure_slice`, `finAvgMeasure_withDensity`,
  `fiberDensity_eq_sum_indicator`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Mod-0 isomorphism invariance of Kolmogorov–Sinai entropy -/

section ModZeroEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}

private lemma sum_erase_empty_image_aux {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set β → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬ φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

private lemma sum_parts_preimage_eq {α β M : Type*} [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set β)) (f : α → β) (g : Set α → M) (hg : g ∅ = 0) :
    ∑ B ∈ (P.preimage f).parts, g B = ∑ A ∈ P.parts, g (f ⁻¹' A) :=
  Finpartition.parts_preimage P f ▸ sum_erase_empty_image_aux P.parts (f ⁻¹' ·)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage f) g hg

private lemma sum_parts_inf_eq {α M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set α)) (g : Set α → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image_aux (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

private lemma sum_parts_preimage_dynamicalRefinement_eq {α β M : Type*} [AddCommMonoid M]
    (Q : Finpartition (Set.univ : Set β)) (φ : α → β) (f : α → α) (g : Set α → M) (hg : g ∅ = 0)
    (hnonempty : Nonempty α) :
    ∀ n : ℕ, ∑ A ∈ ((Q.preimage φ).dynamicalRefinement f n).parts, g A =
      ∑ w : Fin n → Q.parts, g (⋂ k : Fin n, f^[k.1] ⁻¹' (φ ⁻¹' (w k : Set β))) := by
  intro n
  induction n generalizing g with
  | zero =>
    obtain ⟨x₀⟩ := hnonempty
    have hne : (Set.univ : Set α) ≠ ⊥ := Set.nonempty_iff_ne_empty.mp ⟨x₀, Set.mem_univ _⟩
    simp [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top hne]
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, sum_parts_inf_eq _ _ g hg,
      sum_parts_preimage_eq Q φ _ (by simp [hg])]
    have hstep : ∀ B ∈ Q.parts,
        ∑ C ∈ (((Q.preimage φ).dynamicalRefinement f n).preimage f).parts, g (φ ⁻¹' B ∩ C) =
          ∑ w : Fin n → Q.parts,
            g (φ ⁻¹' B ∩ f ⁻¹' (⋂ k : Fin n, f^[k.1] ⁻¹' (φ ⁻¹' (w k : Set β)))) := fun B _ ↦ by
      rw [sum_parts_preimage_eq _ f (fun C ↦ g (φ ⁻¹' B ∩ C)) (by simp [hg])]
      exact ih (fun C ↦ g (φ ⁻¹' B ∩ f ⁻¹' C)) (by simp [hg])
    rw [sum_congr rfl hstep, ← Finset.sum_coe_sort Q.parts]
    let e : Q.parts × (Fin n → Q.parts) ≃ (Fin (n + 1) → Q.parts) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ Q.parts)
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Fintype.sum_congr _ _ fun ⟨B, w⟩ ↦ congrArg g ?_
    ext x
    simp only [e, Fin.consEquiv_apply, mem_inter_iff, Set.mem_preimage, mem_iInter]
    refine ⟨fun ⟨hxB, hxw⟩ k ↦ Fin.cases (by simpa using hxB) (fun j ↦ ?_) k,
      fun h ↦ ⟨by simpa using h 0, fun j ↦ ?_⟩⟩
    · simpa [Function.iterate_succ_apply] using (hxw j : φ (f^[j.1] (f x)) ∈ (w j : Set β))
    · have hj : φ (f^[j.succ.1] x) ∈ (w j : Set β) := by simpa using h j.succ
      simpa [Function.iterate_succ_apply] using hj

private lemma partitionEntropy_ae_eq_of_ae_semiconj [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {φ : X → Y} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) (hφ : MeasurePreserving φ μ ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (n : ℕ) :
    partitionEntropy μ ((Q.preimage φ).dynamicalRefinement T n) =
      partitionEntropy ν (Q.dynamicalRefinement S n) := by
  have hX : Nonempty X := by
    obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp); exact ⟨x⟩
  have hY : Nonempty Y := by
    obtain ⟨y, -⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := Set.univ) (by simp); exact ⟨y⟩
  have hiter : ∀ᵐ x ∂μ, ∀ k : Fin n, φ (T^[k.1] x) = S^[k.1] (φ x) :=
    ae_all_iff.mpr fun k ↦ hT.ae_semiconj_iterate hsemi k.1
  have hsumY := sum_parts_preimage_dynamicalRefinement_eq Q id S
    (fun B ↦ Real.negMulLog (ν.real B)) (by simp) hY n
  simp only [Finpartition.preimage_id, Set.preimage_id] at hsumY
  rw [partitionEntropy_def, partitionEntropy_def,
    sum_parts_preimage_dynamicalRefinement_eq Q φ T (fun A ↦ Real.negMulLog (μ.real A))
      (by simp) hX n, hsumY]
  refine Fintype.sum_congr _ _ fun w ↦ congrArg Real.negMulLog ?_
  have hmeasY : MeasurableSet (⋂ k : Fin n, S^[k.1] ⁻¹' (w k : Set Y)) :=
    MeasurableSet.iInter fun k ↦ (hS.iterate k.1).measurable (hQ (w k).1 (w k).2)
  have hae : (⋂ k : Fin n, T^[k.1] ⁻¹' (φ ⁻¹' (w k : Set Y))) =ᵐ[μ]
      φ ⁻¹' (⋂ k : Fin n, S^[k.1] ⁻¹' (w k : Set Y)) := by
    filter_upwards [hiter] with x hx
    simp only [mem_iInter, Set.mem_preimage]
    exact forall_congr' fun k ↦ by rw [hx k]
  rw [measureReal_def, measureReal_def, measure_congr hae,
    hφ.measure_preimage hmeasY.nullMeasurableSet]

/-- **Almost-everywhere factor monotonicity of Kolmogorov–Sinai entropy.** If `φ : X → Y` is a
measure-preserving map between probability spaces `(X, μ)` and `(Y, ν)` intertwining
measure-preserving maps `T` and `S` almost everywhere (`φ ∘ T =ᵐ[μ] S ∘ φ`), then
`kolmogorovSinaiEntropy S ν ≤ kolmogorovSinaiEntropy T μ`. -/
theorem kolmogorovSinaiEntropy_le_of_ae_semiconj [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X → Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hφ : MeasurePreserving φ μ ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    kolmogorovSinaiEntropy S ν ≤ kolmogorovSinaiEntropy T μ := by
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun Q hQ ↦ ?_
  have hpre : ∀ A ∈ (Q.preimage φ).parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hQ hφ.measurable
  have hdeq : dynamicalPartitionEntropy S ν Q = dynamicalPartitionEntropy T μ (Q.preimage φ) :=
    tendsto_nhds_unique (hS.tendsto_partitionEntropy_div hQ)
      ((hT.tendsto_partitionEntropy_div hpre).congr fun n ↦ by
        rw [partitionEntropy_ae_eq_of_ae_semiconj hT hS hφ hsemi hQ n])
  rw [hdeq, kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ P))
    (Q.preimage φ) hpre

/-- **Mod-0 measurable isomorphism invariance of Kolmogorov–Sinai entropy.** If `(X, μ, T)` and
`(Y, ν, S)` are measure-preserving probability dynamical systems that are measurably isomorphic
modulo null sets (`MeasureTheory.IsMeasurablyIsomorphic`), then their Kolmogorov–Sinai entropies
are equal. -/
theorem kolmogorovSinaiEntropy_eq_of_isMeasurablyIsomorphic [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hiso : IsMeasurablyIsomorphic T μ S ν) :
    kolmogorovSinaiEntropy T μ = kolmogorovSinaiEntropy S ν := by
  rw [isMeasurablyIsomorphic_iff] at hiso
  rcases hiso with ⟨φ, ψ, hφ, hψ, _, _, hφT, hψS⟩
  exact le_antisymm
    (kolmogorovSinaiEntropy_le_of_ae_semiconj hS hT hψ hψS)
    (kolmogorovSinaiEntropy_le_of_ae_semiconj hT hS hφ hφT)

end ModZeroEntropy

/-! ### 2. Averaged fiber measures on `Fin p × X` -/

section FinAvgMeasure

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- The uniformly averaged fiber measure `(p : ℝ≥0∞)⁻¹ • ∑_{i : Fin p} (Prod.mk i)_* (μs i)` on
`Fin p × X`, modeling $\mu_{\boldsymbol{\beta}}$ and $\lambda_p$ on $\mathcal{T}_p$. -/
noncomputable def finAvgMeasure (μs : Fin p → Measure X) : Measure (Fin p × X) :=
  (p : ℝ≥0∞)⁻¹ • Measure.sum fun i : Fin p ↦ (μs i).map (Prod.mk i)

/-- Definitional equality unfolding `Papers.«arxiv-2102.08627».finAvgMeasure`. -/
lemma finAvgMeasure_def (μs : Fin p → Measure X) :
    finAvgMeasure μs = (p : ℝ≥0∞)⁻¹ • Measure.sum fun i : Fin p ↦ (μs i).map (Prod.mk i) := rfl

private lemma measurable_prodMk_left (i : Fin p) : Measurable (Prod.mk i : X → Fin p × X) :=
  measurable_const.prodMk measurable_id

/-- Evaluation of `finAvgMeasure μs` on a measurable set `A : Set (Fin p × X)`. -/
@[simp, grind =]
lemma finAvgMeasure_apply (μs : Fin p → Measure X) {A : Set (Fin p × X)} (hA : MeasurableSet A) :
    finAvgMeasure μs A = (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, μs i (Prod.mk i ⁻¹' A) := by
  rw [finAvgMeasure_def, smul_apply, smul_eq_mul, Measure.sum_apply _ hA, tsum_fintype]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Measure.map_apply (measurable_prodMk_left i) hA)

/-- Evaluation of `finAvgMeasure μs` on a single fiber slice `{i} ×ˢ B`. -/
@[simp, grind =]
lemma finAvgMeasure_apply_singleton_prod (μs : Fin p → Measure X) (i : Fin p) {B : Set X}
    (hB : MeasurableSet B) :
    finAvgMeasure μs (({i} : Set (Fin p)) ×ˢ B) = (p : ℝ≥0∞)⁻¹ * μs i B := by
  rw [finAvgMeasure_apply μs ((measurableSet_singleton i).prod hB)]
  congr 1
  rw [Finset.sum_eq_single i]
  · congr 1; ext x; simp
  · intro j _ hji; rw [show Prod.mk j ⁻¹' (({i} : Set (Fin p)) ×ˢ B) = ∅ by ext x; simp [hji],
      measure_empty]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluation of `finAvgMeasure μs` on a union of fiber slices `⋃ i, {i} ×ˢ B i`. -/
@[simp]
lemma finAvgMeasure_apply_iUnion_slice (μs : Fin p → Measure X) {B : Fin p → Set X}
    (hB : ∀ i : Fin p, MeasurableSet (B i)) :
    finAvgMeasure μs (⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ B i) =
      (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, μs i (B i) := by
  rw [finAvgMeasure_apply μs (MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hB i))]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (μs i) (by ext x; simp))

/-- If each fiber measure `μs i` is a probability measure and `p ≠ 0`, then `finAvgMeasure μs` is
a probability measure. -/
theorem isProbabilityMeasure_finAvgMeasure [NeZero p] (μs : Fin p → Measure X)
    [∀ i, IsProbabilityMeasure (μs i)] : IsProbabilityMeasure (finAvgMeasure μs) := by
  refine ⟨?_⟩
  rw [finAvgMeasure_apply μs MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p)

/-- Absolute continuity between averaged fiber measures holds if and only if it holds fiberwise. -/
theorem finAvgMeasure_absolutelyContinuous_iff (μs νs : Fin p → Measure X) :
    finAvgMeasure μs ≪ finAvgMeasure νs ↔ ∀ i : Fin p, μs i ≪ νs i := by
  have hp0 : (p : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top p)
  refine ⟨fun hac i ↦ Measure.AbsolutelyContinuous.mk fun B hB hνB ↦ ?_,
    fun hac ↦ Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_⟩
  · have h1 := hac (by rw [finAvgMeasure_apply_singleton_prod νs i hB, hνB, mul_zero])
    rw [finAvgMeasure_apply_singleton_prod μs i hB, mul_eq_zero] at h1
    exact h1.resolve_left hp0
  · rw [finAvgMeasure_apply νs hA, mul_eq_zero] at hνA
    have hsum0 := Finset.sum_eq_zero_iff.mp (hνA.resolve_left hp0)
    rw [finAvgMeasure_apply μs hA, Finset.sum_eq_zero fun i hi ↦ hac i (hsum0 i hi), mul_zero]

private lemma restrict_finAvgMeasure_singleton_prod (μs : Fin p → Measure X) (i : Fin p)
    {B : Set X} (hB : MeasurableSet B) :
    (finAvgMeasure μs).restrict (({i} : Set (Fin p)) ×ˢ B) =
      (p : ℝ≥0∞)⁻¹ • ((μs i).restrict B).map (Prod.mk i) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.restrict_apply hA,
    finAvgMeasure_apply μs (hA.inter ((measurableSet_singleton i).prod hB)), smul_apply,
    smul_eq_mul, Measure.map_apply (measurable_prodMk_left i) hA,
    Measure.restrict_apply (measurable_prodMk_left i hA)]
  congr 1
  rw [Finset.sum_eq_single i]
  · congr 1; ext x; simp
  · intro j _ hji
    rw [show Prod.mk j ⁻¹' (A ∩ ({i} : Set (Fin p)) ×ˢ B) = ∅ by ext x; simp [hji], measure_empty]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Generalized slice Lebesgue integral for `finAvgMeasure` (`ℝ≥0∞`-valued). -/
theorem lintegral_finAvgMeasure_slice (μs : Fin p → Measure X) (i : Fin p)
    {B : Set X} (hB : MeasurableSet B) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in ({i} : Set (Fin p)) ×ˢ B, f z.2 ∂(finAvgMeasure μs) =
      (p : ℝ≥0∞)⁻¹ * ∫⁻ x in B, f x ∂(μs i) := by
  rw [restrict_finAvgMeasure_singleton_prod μs i hB, lintegral_smul_measure, smul_eq_mul]
  exact congrArg _ (lintegral_map (f := fun z : Fin p × X ↦ f z.2) (hf.comp measurable_snd)
    (measurable_prodMk_left i))

/-- Generalized slice Bochner integral for `finAvgMeasure` (`ℝ`-valued). -/
theorem integral_finAvgMeasure_slice (μs : Fin p → Measure X) (i : Fin p)
    {B : Set X} (hB : MeasurableSet B) {f : X → ℝ} (hf : Measurable f) :
    ∫ z in ({i} : Set (Fin p)) ×ˢ B, f z.2 ∂(finAvgMeasure μs) =
      (p : ℝ)⁻¹ * ∫ x in B, f x ∂(μs i) := by
  rw [restrict_finAvgMeasure_singleton_prod μs i hB, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact congrArg _ (integral_map (f := fun z : Fin p × X ↦ f z.2)
    (measurable_prodMk_left i).aemeasurable (hf.comp measurable_snd).aestronglyMeasurable)

omit [MeasurableSpace X] in
/-- Pointwise indicator decomposition of a fiber density `(i, x) ↦ ρ i x` on `Fin p × X`. -/
theorem fiberDensity_eq_sum_indicator (ρ : Fin p → X → ℝ≥0∞) :
    (fun z : Fin p × X ↦ ρ z.1 z.2) =
      fun z ↦ ∑ i : Fin p,
        (({i} : Set (Fin p)) ×ˢ (Set.univ : Set X)).indicator (fun w ↦ ρ i w.2) z := by
  ext ⟨j, x⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact Set.indicator_of_notMem (by simp [Ne.symm hij]) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Density composition law for averaged fiber measures:
`finAvgMeasure (fun i ↦ (νs i).withDensity (ρ i))` equals
`(finAvgMeasure νs).withDensity (fun z ↦ ρ z.1 z.2)`. -/
theorem finAvgMeasure_withDensity (νs : Fin p → Measure X) {ρ : Fin p → X → ℝ≥0∞}
    (hρ : ∀ i : Fin p, Measurable (ρ i)) :
    finAvgMeasure (fun i ↦ (νs i).withDensity (ρ i)) =
      (finAvgMeasure νs).withDensity (fun z ↦ ρ z.1 z.2) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [finAvgMeasure_apply _ hA, withDensity_apply _ hA]
  have hA_eq : A = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ (Prod.mk i ⁻¹' A) := by ext ⟨i, x⟩; simp
  have hdisj : Pairwise (Disjoint on fun i : Fin p ↦ ({i} : Set (Fin p)) ×ˢ (Prod.mk i ⁻¹' A)) := by
    intro i j hij; change Disjoint _ _; rw [Set.disjoint_left]
    rintro ⟨k, x⟩ hki hkj; exact hij (hki.1.symm.trans hkj.1)
  have hmeas : ∀ i : Fin p, MeasurableSet (({i} : Set (Fin p)) ×ˢ (Prod.mk i ⁻¹' A)) :=
    fun i ↦ (measurableSet_singleton i).prod (measurable_prodMk_left i hA)
  conv_rhs => rw [hA_eq]
  rw [lintegral_iUnion hmeas hdisj, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr := setLIntegral_congr_fun (μ := finAvgMeasure νs) (hmeas i)
    (f := fun z : Fin p × X ↦ ρ z.1 z.2) (g := fun z : Fin p × X ↦ ρ i z.2)
    (fun z hz ↦ by dsimp only; rw [show z.1 = i from hz.1])
  rw [hcongr, lintegral_finAvgMeasure_slice νs i (measurable_prodMk_left i hA) (hρ i),
    withDensity_apply _ (measurable_prodMk_left i hA)]

end FinAvgMeasure

/-! ### 3. Fiber-splitting Kolmogorov–Sinai entropy on `Fin p × X` -/

section FiberSplittingEntropy

variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- A fiberwise map `F (i, x) = (i, S i x)` preserves `finAvgMeasure μs` whenever each `S i`
preserves `μs i`. -/
theorem measurePreserving_prod_fiberMap (μs : Fin p → Measure X) (S : Fin p → X → X)
    (hS : ∀ i : Fin p, MeasurePreserving (S i) (μs i) (μs i)) :
    MeasurePreserving (fun z : Fin p × X ↦ (z.1, S z.1 z.2))
      (finAvgMeasure μs) (finAvgMeasure μs) := by
  let F : Fin p × X → Fin p × X := fun z ↦ (z.1, S z.1 z.2)
  have hF_meas : Measurable F := fun A hA ↦ by
    rw [show F ⁻¹' A = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ (S i ⁻¹' (Prod.mk i ⁻¹' A)) by
      ext ⟨i, x⟩; simp [F]]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_singleton i).prod ((hS i).measurable (measurable_prodMk_left i hA))
  refine ⟨hF_meas, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hF_meas hA, finAvgMeasure_apply μs (hF_meas hA), finAvgMeasure_apply μs hA]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show Prod.mk i ⁻¹' (F ⁻¹' A) = S i ⁻¹' (Prod.mk i ⁻¹' A) by ext x; simp [F],
    (hS i).measure_preimage (measurable_prodMk_left i hA).nullMeasurableSet]

private noncomputable def indexPartition (p : ℕ) (X : Type*) :
    Finpartition (Set.univ : Set (Fin p × X)) :=
  Finpartition.ofErase
    (Finset.univ.image fun i : Fin p ↦ ({i} : Set (Fin p)) ×ˢ (Set.univ : Set X))
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      change Disjoint _ _; rw [Set.disjoint_left]
      rintro ⟨k, x⟩ hki hkj; exact hAB (by rw [hki.1.symm.trans hkj.1]))
    (by rw [Finset.sup_image, Finset.sup_eq_iSup]; ext ⟨i, x⟩; simp)

private lemma measurableSet_of_mem_indexPartition {A : Set (Fin p × X)}
    (hA : A ∈ (indexPartition p X).parts) : MeasurableSet A := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hA)
  exact (measurableSet_singleton i).prod MeasurableSet.univ

private noncomputable def fiberGluePartition (P : Fin p → Finpartition (Set.univ : Set X)) :
    Finpartition (Set.univ : Set (Fin p × X)) :=
  Finpartition.ofErase
    (Finset.univ.biUnion fun i : Fin p ↦ (P i).parts.image fun A ↦ ({i} : Set (Fin p)) ×ˢ A)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun C₁ h₁ C₂ h₂ hne ↦ by
      obtain ⟨i₁, -, hC₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h₁)
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨i₂, -, hC₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h₂)
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hC₂
      change Disjoint _ _; rw [Set.disjoint_left]; rintro ⟨k, x⟩ h₁' h₂'
      rcases ne_or_eq i₁ i₂ with hij | rfl
      · exact hij (h₁'.1.symm.trans h₂'.1)
      · exact Set.disjoint_left.mp ((P i₁).disjoint hA₁ hA₂ fun h ↦ hne (by rw [h])) h₁'.2 h₂'.2)
    (by
      rw [Finset.sup_eq_iSup]; ext ⟨i, x⟩
      simp only [Set.mem_univ, iff_true, iSup_eq_iUnion, Set.mem_iUnion, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      have hsup : (⋃ A ∈ (P i).parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (P i).sup_parts
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      exact ⟨({i} : Set (Fin p)) ×ˢ A, ⟨i, A, hA, rfl⟩, rfl, hxA⟩)

private lemma measurableSet_of_mem_fiberGluePartition {P : Fin p → Finpartition (Set.univ : Set X)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) {C : Set (Fin p × X)}
    (hC : C ∈ (fiberGluePartition P).parts) : MeasurableSet C := by
  obtain ⟨i, -, hCi⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase hC)
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hCi
  exact (measurableSet_singleton i).prod (hP i A hA)

omit [MeasurableSpace X] in
private lemma mem_parts_fiberGluePartition_iff {P : Fin p → Finpartition (Set.univ : Set X)}
    {C : Set (Fin p × X)} :
    C ∈ (fiberGluePartition P).parts ↔
      ∃ (i : Fin p) (A : Set X), A ∈ (P i).parts ∧ ({i} : Set (Fin p)) ×ˢ A = C := by
  change C ∈ (Finset.univ.biUnion fun i : Fin p ↦
      (P i).parts.image fun A ↦ ({i} : Set (Fin p)) ×ˢ A).erase ∅ ↔ _
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨_, i, A, hA, h⟩ ↦ ⟨i, A, hA, h⟩, fun ⟨i, A, hA, h⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr ((P i).ne_bot hA)
  exact ⟨h ▸ Set.nonempty_iff_ne_empty.mp ⟨(i, x), rfl, hx⟩, i, A, hA, h⟩

omit [MeasurableSpace X] in
private lemma fiberGluePartition_dynamicalRefinement (P : Fin p → Finpartition (Set.univ : Set X))
    (S : Fin p → X → X) (n : ℕ) (hn : 1 ≤ n) :
    (fiberGluePartition P).dynamicalRefinement (fun z : Fin p × X ↦ (z.1, S z.1 z.2)) n =
      fiberGluePartition (fun i ↦ (P i).dynamicalRefinement (S i) n) := by
  let F : Fin p × X → Fin p × X := fun z ↦ (z.1, S z.1 z.2)
  have hinter (i : Fin p) (A B : Set X) :
      (({i} : Set (Fin p)) ×ˢ A) ∩ F ⁻¹' (({i} : Set (Fin p)) ×ˢ B) =
        ({i} : Set (Fin p)) ×ˢ (A ∩ S i ⁻¹' B) := by
    ext ⟨r, x⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Set.mem_preimage, F]
    exact ⟨fun ⟨⟨hri, hxA⟩, ⟨_, hxB⟩⟩ ↦ ⟨hri, hxA, hri ▸ hxB⟩,
      fun ⟨hri, hxA, hxB⟩ ↦ ⟨⟨hri, hxA⟩, ⟨hri, hri.symm ▸ hxB⟩⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [Nat.zero_add, Finpartition.dynamicalRefinement_one]
    exact congrArg fiberGluePartition
      (funext fun i ↦ (Finpartition.dynamicalRefinement_one _ _).symm)
  | succ k ih =>
    rw [Nat.succ_add, Finpartition.dynamicalRefinement_succ, ih (Nat.le_add_left 1 k)]
    ext C
    simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
      Finset.mem_product, Prod.exists, Finpartition.mem_parts_preimage_iff,
      mem_parts_fiberGluePartition_iff]
    constructor
    · rintro ⟨hCne, C₁, C₂, ⟨⟨i, A, hA, rfl⟩, ⟨_, C₃, ⟨j, B, hB, rfl⟩, rfl⟩⟩, rfl⟩
      obtain ⟨⟨r, x⟩, ⟨hri, _⟩, ⟨hrj, _⟩⟩ := Set.nonempty_iff_ne_empty.mpr hCne
      obtain rfl : i = j := hri.symm.trans hrj
      rw [hinter] at hCne ⊢
      have hAB_ne : A ∩ S i ⁻¹' B ≠ ∅ := fun h ↦ hCne (by simp [h])
      refine ⟨i, A ∩ S i ⁻¹' B, ?_, rfl⟩
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
        Set.bot_eq_empty, Finset.mem_image]
      refine ⟨hAB_ne, (A, S i ⁻¹' B), Finset.mem_product.mpr ⟨hA,
        Finpartition.mem_parts_preimage_iff.mpr ⟨fun h ↦ hAB_ne ?_, B, hB, rfl⟩⟩, rfl⟩
      dsimp only at h; rw [h, Set.inter_empty]
    · rintro ⟨i, D, hD, rfl⟩
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
        Set.bot_eq_empty, Finset.mem_image] at hD
      obtain ⟨hDne, ⟨A, B'⟩, hAB', rfl⟩ := hD
      obtain ⟨hA, hB'⟩ := Finset.mem_product.mp hAB'
      obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB'
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hDne
      exact ⟨Set.nonempty_iff_ne_empty.mp ⟨(i, x), rfl, hx⟩, ({i} : Set (Fin p)) ×ˢ A,
        F ⁻¹' (({i} : Set (Fin p)) ×ˢ B),
        ⟨⟨i, A, hA, rfl⟩, ⟨Set.nonempty_iff_ne_empty.mp ⟨(i, x), rfl, hx.2⟩,
          ({i} : Set (Fin p)) ×ˢ B, ⟨i, B, hB, rfl⟩, rfl⟩⟩, hinter i A B⟩

private lemma partitionEntropy_fiberGluePartition [NeZero p] (μs : Fin p → Measure X)
    [∀ i, IsProbabilityMeasure (μs i)] (P : Fin p → Finpartition (Set.univ : Set X))
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    partitionEntropy (finAvgMeasure μs) (fiberGluePartition P) =
      (p : ℝ)⁻¹ * (∑ i : Fin p, partitionEntropy (μs i) (P i)) + Real.log p := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hbi : (fiberGluePartition P).parts =
      Finset.univ.biUnion fun i : Fin p ↦ (P i).parts.image fun A ↦ ({i} : Set (Fin p)) ×ˢ A := by
    ext C; rw [mem_parts_fiberGluePartition_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  have hsum_parts :
      ∑ C ∈ (fiberGluePartition P).parts, Real.negMulLog ((finAvgMeasure μs).real C) =
        ∑ i : Fin p, ∑ A ∈ (P i).parts,
          Real.negMulLog ((finAvgMeasure μs).real (({i} : Set (Fin p)) ×ˢ A)) := by
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun A₁ _ A₂ _ heq ↦ by
        ext x; simpa using congrArg (fun S : Set (Fin p × X) ↦ (i, x) ∈ S) heq
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
      intro C hCi hCj
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hCi
      obtain ⟨A₂, _, heq⟩ := Finset.mem_image.mp hCj
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr ((P i).ne_bot hA₁)
      have hmem : (i, x) ∈ ({j} : Set (Fin p)) ×ˢ A₂ := by rw [heq]; exact ⟨rfl, hx⟩
      exact hij hmem.1
  rw [partitionEntropy_def, hsum_parts]
  have hfiber (i : Fin p) :
      ∑ A ∈ (P i).parts, Real.negMulLog ((finAvgMeasure μs).real (({i} : Set (Fin p)) ×ˢ A)) =
        (p : ℝ)⁻¹ * partitionEntropy (μs i) (P i) + (p : ℝ)⁻¹ * Real.log p := by
    have hterm (A : Set X) (hA : A ∈ (P i).parts) :
        Real.negMulLog ((finAvgMeasure μs).real (({i} : Set (Fin p)) ×ˢ A)) =
          (p : ℝ)⁻¹ * Real.negMulLog ((μs i).real A) +
            ((p : ℝ)⁻¹ * Real.log p) * (μs i).real A := by
      have hreal : (finAvgMeasure μs).real (({i} : Set (Fin p)) ×ˢ A) =
          (p : ℝ)⁻¹ * (μs i).real A := by
        rw [measureReal_def, finAvgMeasure_apply_singleton_prod μs i (hP i A hA),
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
      rw [hreal, Real.negMulLog_mul, Real.negMulLog, Real.log_inv]; ring
    have hsum1 : ∑ A ∈ (P i).parts, (μs i).real A = 1 := by
      have hsup : (⋃ A ∈ (P i).parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (P i).sup_parts
      simpa [hsup] using (measureReal_biUnion_finset (μ := μs i) (f := id)
        (fun _ h₁ _ h₂ hne ↦ (P i).disjoint h₁ h₂ hne) (fun A hA ↦ hP i A hA)).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum1, mul_one, ← partitionEntropy_def]
  rw [Finset.sum_congr rfl fun i _ ↦ hfiber i, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [show (fun n ↦ ∑ i ∈ insert j t, f i n) = fun n ↦ f j n + ∑ i ∈ t, f i n from
      funext fun n ↦ Finset.sum_insert hj, Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dynamicalPartitionEntropy_fiberGluePartition [NeZero p] (μs : Fin p → Measure X)
    [∀ i, IsProbabilityMeasure (μs i)] (S : Fin p → X → X)
    (hS : ∀ i : Fin p, MeasurePreserving (S i) (μs i) (μs i))
    (P : Fin p → Finpartition (Set.univ : Set X))
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    dynamicalPartitionEntropy (fun z : Fin p × X ↦ (z.1, S z.1 z.2)) (finAvgMeasure μs)
        (fiberGluePartition P) =
      (p : ℝ)⁻¹ * ∑ i : Fin p, dynamicalPartitionEntropy (S i) (μs i) (P i) := by
  have : IsProbabilityMeasure (finAvgMeasure μs) := isProbabilityMeasure_finAvgMeasure μs
  have hF := measurePreserving_prod_fiberMap μs S hS
  have ht_sum := (tendsto_finset_sum_real Finset.univ _ _ fun i _ ↦
    (hS i).tendsto_partitionEntropy_div (hP i)).const_mul (p : ℝ)⁻¹
  have ht_rhs := ht_sum.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (p : ℝ) / (n : ℝ)) atTop (𝓝 0))
  rw [add_zero] at ht_rhs
  refine tendsto_nhds_unique (hF.tendsto_partitionEntropy_div fun _ ↦
      measurableSet_of_mem_fiberGluePartition hP)
    (ht_rhs.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  dsimp only
  rw [fiberGluePartition_dynamicalRefinement P S n hn,
    partitionEntropy_fiberGluePartition μs _ (fun i _ ↦
      (P i).measurableSet_of_mem_dynamicalRefinement (hP i) (hS i).measurable n),
    add_div, mul_div_assoc, Finset.sum_div]

omit [MeasurableSpace X] in
private lemma inf_indexPartition_eq_fiberGluePartition
    (Q : Finpartition (Set.univ : Set (Fin p × X))) :
    Q ⊓ indexPartition p X = fiberGluePartition (fun i : Fin p ↦ Q.preimage (Prod.mk i)) := by
  have hinter (i : Fin p) (A : Set (Fin p × X)) :
      A ∩ (({i} : Set (Fin p)) ×ˢ (Set.univ : Set X)) =
        ({i} : Set (Fin p)) ×ˢ (Prod.mk i ⁻¹' A) := by
    ext ⟨r, x⟩
    simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Set.mem_univ, and_true, Set.mem_preimage]
    exact ⟨fun ⟨hxA, hri⟩ ↦ ⟨hri, hri ▸ hxA⟩, fun ⟨hri, hxA⟩ ↦ ⟨hri.symm ▸ hxA, hri⟩⟩
  ext C
  simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, mem_parts_fiberGluePartition_iff,
    Finpartition.mem_parts_preimage_iff]
  constructor
  · rintro ⟨hCne, A, B, ⟨hA, hB⟩, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    rw [hinter] at hCne ⊢
    exact ⟨i, Prod.mk i ⁻¹' A, ⟨fun h ↦ hCne (by simp [h]), A, hA, rfl⟩, rfl⟩
  · rintro ⟨i, D, ⟨hDne, A, hA, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hDne
    have hBmem : ({i} : Set (Fin p)) ×ˢ (Set.univ : Set X) ∈ (indexPartition p X).parts :=
      Finset.mem_erase.mpr ⟨Set.nonempty_iff_ne_empty.mp ⟨(i, x), rfl, trivial⟩,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    exact ⟨Set.nonempty_iff_ne_empty.mp ⟨(i, x), rfl, hx⟩, A,
      ({i} : Set (Fin p)) ×ˢ (Set.univ : Set X), ⟨hA, hBmem⟩, hinter i A⟩

private lemma dynamicalPartitionEntropy_anti {α : Type*} [MeasurableSpace α]
    {T : α → α} {μ : Measure α} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set α)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hQP : Q ≤ P) :
    dynamicalPartitionEntropy T μ P ≤ dynamicalPartitionEntropy T μ Q := by
  have hQleP : ∀ n : ℕ, Q.dynamicalRefinement T n ≤ P.dynamicalRefinement T n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => exact inf_le_inf hQP (Finpartition.preimage_mono ih T)
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hP)
    (hT.tendsto_partitionEntropy_div hQ) ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  exact div_le_div_of_nonneg_right
    (partitionEntropy_anti
      (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable n) (hQleP n))
    (Nat.cast_nonneg n)

private lemma sum_iSup_le_of_forall_pi {ι : Type*} {s : Finset ι} {α : ι → Type*}
    {f : ∀ i, α i → ℝ≥0∞} {c : ℝ≥0∞} (hne : ∀ i, Nonempty (α i))
    (h : ∀ g : ∀ i, α i, ∑ i ∈ s, f i (g i) ≤ c) :
    ∑ i ∈ s, ⨆ a : α i, f i a ≤ c := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    have : Nonempty (α j) := hne j
    rw [ENNReal.iSup_add]
    refine iSup_le fun a ↦ ?_
    have h0 := h (Function.update (fun i ↦ Classical.choice (hne i)) j a)
    rw [Finset.sum_insert hj, Function.update_self] at h0
    by_cases hfa : f j a = ⊤
    · rw [hfa, top_add, top_le_iff] at h0; rw [h0]; exact le_top
    · have hle : ∑ i ∈ t, ⨆ b : α i, f i b ≤ c - f j a := ih fun g ↦ by
        have hg := h (Function.update g j a)
        rw [Finset.sum_insert hj, Function.update_self] at hg
        have hsum_eq : ∑ i ∈ t, f i (Function.update g j a i) = ∑ i ∈ t, f i (g i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
            rw [Function.update_of_ne hij]
        rw [hsum_eq, add_comm] at hg
        exact ENNReal.le_sub_of_add_le_right hfa hg
      exact (add_le_add_right hle (f j a)).trans_eq (add_tsub_cancel_of_le (le_self_add.trans h0))

/-- **Fiber-splitting formula for Kolmogorov–Sinai entropy on `Fin p × X`.** For a fiberwise
measure-preserving map `F (i, x) = (i, S i x)` with respect to `finAvgMeasure μs`,
`kolmogorovSinaiEntropy F (finAvgMeasure μs)` equals
`(p : ℝ≥0∞)⁻¹ * ∑ i, kolmogorovSinaiEntropy (S i) (μs i)`. -/
theorem kolmogorovSinaiEntropy_prod_fiberMap [NeZero p] (μs : Fin p → Measure X)
    [∀ i, IsProbabilityMeasure (μs i)] (S : Fin p → X → X)
    (hS : ∀ i : Fin p, MeasurePreserving (S i) (μs i) (μs i)) :
    kolmogorovSinaiEntropy (fun z : Fin p × X ↦ (z.1, S z.1 z.2)) (finAvgMeasure μs) =
      (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, kolmogorovSinaiEntropy (S i) (μs i) := by
  have : IsProbabilityMeasure (finAvgMeasure μs) := isProbabilityMeasure_finAvgMeasure μs
  let F : Fin p × X → Fin p × X := fun z ↦ (z.1, S z.1 z.2)
  have hF := measurePreserving_prod_fiberMap μs S hS
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hpinv_coe : ENNReal.ofReal (p : ℝ)⁻¹ = (p : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun Q hQ ↦ ?_
    have hinf_m : ∀ C ∈ (Q ⊓ indexPartition p X).parts, MeasurableSet C := fun _ ↦
      Finpartition.measurableSet_of_mem_inf hQ (fun _ ↦ measurableSet_of_mem_indexPartition)
    have hle1 := dynamicalPartitionEntropy_anti hF hQ hinf_m inf_le_left
    rw [inf_indexPartition_eq_fiberGluePartition Q,
      dynamicalPartitionEntropy_fiberGluePartition μs S hS _ (fun i _ ↦
        Finpartition.measurableSet_of_mem_preimage hQ (measurable_prodMk_left i))] at hle1
    refine (ENNReal.ofReal_le_ofReal hle1).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), hpinv_coe,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ dynamicalPartitionEntropy_nonneg (S i) _)]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    rw [kolmogorovSinaiEntropy_def]
    exact le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set X))
      (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦
        ENNReal.ofReal (dynamicalPartitionEntropy (S i) (μs i) P))
      (Q.preimage (Prod.mk i))
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ (measurable_prodMk_left i))
  · let α := {P : Finpartition (Set.univ : Set X) // ∀ A ∈ P.parts, MeasurableSet A}
    have hα_ne : Nonempty α := ⟨⟨⊤, fun A hA ↦
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ⟩⟩
    have hsum_eq : ∑ i : Fin p, kolmogorovSinaiEntropy (S i) (μs i) =
        ∑ i : Fin p, ⨆ P : α, ENNReal.ofReal (dynamicalPartitionEntropy (S i) (μs i) P.1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [kolmogorovSinaiEntropy_def, iSup_subtype']
    rw [hsum_eq, ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr (NeZero.ne p))
      (ENNReal.natCast_ne_top p)]
    refine sum_iSup_le_of_forall_pi (fun _ ↦ hα_ne) fun P ↦ ?_
    have hle_ks : ENNReal.ofReal (dynamicalPartitionEntropy F (finAvgMeasure μs)
        (fiberGluePartition (fun i ↦ (P i).1))) ≤ kolmogorovSinaiEntropy F (finAvgMeasure μs) := by
      rw [kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set (Fin p × X)))
        (_ : ∀ A ∈ R.parts, MeasurableSet A) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy F (finAvgMeasure μs) R))
        (fiberGluePartition (fun i ↦ (P i).1))
        (fun _ ↦ measurableSet_of_mem_fiberGluePartition (fun i ↦ (P i).2))
    rw [dynamicalPartitionEntropy_fiberGluePartition μs S hS (fun i ↦ (P i).1) (fun i ↦ (P i).2),
      ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), hpinv_coe,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ dynamicalPartitionEntropy_nonneg (S i) _)] at hle_ks
    exact (ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr (NeZero.ne p))
      (ENNReal.natCast_ne_top p)).mp hle_ks

/-- **Cyclic skew-product Kolmogorov–Sinai entropy formula.** If `T : Fin p × X → Fin p × X`
preserves `finAvgMeasure μs` and its `p`-th iterate acts fiberwise as `T^[p] (i, x) = (i, S i x)`
with each fiber map `S i` preserving `μs i` and having common entropy `h`, then
`kolmogorovSinaiEntropy T (finAvgMeasure μs) = (p : ℝ≥0∞)⁻¹ * h`. -/
theorem kolmogorovSinaiEntropy_cyclic_skew [NeZero p] (μs : Fin p → Measure X)
    [∀ i, IsProbabilityMeasure (μs i)] {T : Fin p × X → Fin p × X}
    (hT : MeasurePreserving T (finAvgMeasure μs) (finAvgMeasure μs))
    (S : Fin p → X → X) (hS : ∀ i : Fin p, MeasurePreserving (S i) (μs i) (μs i))
    (hiter : ∀ z : Fin p × X, T^[p] z = (z.1, S z.1 z.2))
    {h : ℝ≥0∞} (hent : ∀ i : Fin p, kolmogorovSinaiEntropy (S i) (μs i) = h) :
    kolmogorovSinaiEntropy T (finAvgMeasure μs) = (p : ℝ≥0∞)⁻¹ * h := by
  have : IsProbabilityMeasure (finAvgMeasure μs) := isProbabilityMeasure_finAvgMeasure μs
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp_netop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have h1 := hT.kolmogorovSinaiEntropy_iterate p
  rw [show T^[p] = fun z : Fin p × X ↦ (z.1, S z.1 z.2) from funext hiter,
    kolmogorovSinaiEntropy_prod_fiberMap μs S hS, nsmul_eq_mul,
    show ∑ i : Fin p, kolmogorovSinaiEntropy (S i) (μs i) = (p : ℝ≥0∞) * h by simp [hent],
    ← mul_assoc, ENNReal.inv_mul_cancel hp_ne0 hp_netop, one_mul] at h1
  calc kolmogorovSinaiEntropy T (finAvgMeasure μs)
      = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * kolmogorovSinaiEntropy T (finAvgMeasure μs)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hp_ne0 hp_netop, one_mul]
    _ = (p : ℝ≥0∞)⁻¹ * h := by rw [← h1]

end FiberSplittingEntropy

/-! ### 4. Measurable-retraction dynamical system transport -/

section SystemTransport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem transport_system_of_leftInverse_ae {T : X → X} {S : Y → Y} {μ lam : Measure X}
    [IsProbabilityMeasure μ] {φ : X → Y} {π : Y → X} (hφ : Measurable φ) (hπ : Measurable π)
    (hleft : ∀ x : X, π (φ x) = x) (hright_ae : φ ∘ π =ᵐ[μ.map φ] id)
    (hconj : ∀ x : X, φ (T x) = S (φ x)) (hS_meas : Measurable S)
    (hT_mp : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ)
    (hμ_ac : μ ≪ lam) (hlam_ac : lam ≪ μ)
    (huniq : ∀ ρ : Measure X, IsProbabilityMeasure ρ → ρ ≪ lam →
      MeasurePreserving T ρ ρ → ρ = μ) :
    IsProbabilityMeasure (μ.map φ) ∧
      MeasurePreserving S (μ.map φ) (μ.map φ) ∧
      IsMeasurablyIsomorphic T μ S (μ.map φ) ∧
      (μ.map φ ≪ lam.map φ ∧ lam.map φ ≪ μ.map φ) ∧
      Ergodic S (μ.map φ) ∧
      kolmogorovSinaiEntropy S (μ.map φ) = kolmogorovSinaiEntropy T μ ∧
      (∀ ρ : Measure Y, IsProbabilityMeasure ρ → ρ ≪ lam.map φ →
        MeasurePreserving S ρ ρ → ρ = μ.map φ) := by
  have hprob : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have hS_mp : MeasurePreserving S (μ.map φ) (μ.map φ) := ⟨hS_meas, by
    rw [Measure.map_map hS_meas hφ, show S ∘ φ = φ ∘ T from (funext hconj).symm,
      ← Measure.map_map hφ hT_mp.measurable, hT_mp.map_eq]⟩
  have hπ_mp : MeasurePreserving π (μ.map φ) μ := ⟨hπ, by
    rw [Measure.map_map hπ hφ, show π ∘ φ = id from funext hleft, Measure.map_id]⟩
  have hiso : IsMeasurablyIsomorphic T μ S (μ.map φ) :=
    IsMeasurablyIsomorphic.of_ae_inv_pair hT_mp.quasiMeasurePreserving (hφ.measurePreserving μ)
      hπ_mp (Eventually.of_forall hleft) hright_ae (Eventually.of_forall hconj)
  refine ⟨hprob, hS_mp, hiso, ⟨hμ_ac.map hφ, hlam_ac.map hφ⟩,
    (hiso.ergodic_iff hT_mp hS_mp).mp hT_erg,
    (kolmogorovSinaiEntropy_eq_of_isMeasurablyIsomorphic hT_mp hS_mp hiso).symm, ?_⟩
  intro ρ hρ_prob hρ_ac hρ_mp
  have hρπ_prob : IsProbabilityMeasure (ρ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr hρ_prob
  have hρπ_ac : ρ.map π ≪ lam := by
    have h1 := hρ_ac.map hπ
    rwa [Measure.map_map hπ hφ, show π ∘ φ = id from funext hleft, Measure.map_id] at h1
  have hsymm_eq {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hemp : φ ⁻¹' (symmDiff A B) = ∅) : ρ A = ρ B := by
    have h0 : (lam.map φ) (symmDiff A B) = 0 := by
      rw [Measure.map_apply hφ (hA.symmDiff hB), hemp, measure_empty]
    exact measure_congr (ae_eq_set.mpr ⟨measure_mono_null subset_union_left (hρ_ac h0),
      measure_mono_null subset_union_right (hρ_ac h0)⟩)
  have hρ_eq_map : ρ = (ρ.map π).map φ := Measure.ext fun A hA ↦ by
    rw [Measure.map_apply hφ hA, Measure.map_apply hπ (hφ hA)]
    exact hsymm_eq hA ((hφ.comp hπ) hA) (by
      ext x; simp only [Set.mem_preimage, Set.mem_symmDiff, mem_empty_iff_false, iff_false, hleft]
      tauto)
  have hρπ_mp : MeasurePreserving T (ρ.map π) (ρ.map π) :=
    ⟨hT_mp.measurable, Measure.ext fun B hB ↦ by
      rw [Measure.map_apply hT_mp.measurable hB, Measure.map_apply hπ (hT_mp.measurable hB),
        Measure.map_apply hπ hB,
        hsymm_eq (hπ (hT_mp.measurable hB)) (hS_meas (hπ hB)) (by
          ext x; simp only [Set.mem_preimage, Set.mem_symmDiff, mem_empty_iff_false, iff_false,
            hleft, ← hconj]; tauto),
        hρ_mp.measure_preimage (hπ hB).nullMeasurableSet]⟩
  rw [hρ_eq_map, huniq (ρ.map π) hρπ_prob hρπ_ac hρπ_mp]

/-- **Dynamical system transport along a measurable map with a measurable left-inverse.**
Given `(X, μ, T)` and a reference measure `lam` with `μ ≪ lam`, `lam ≪ μ`, `T` ergodic and
preserving `μ`, and `μ` the unique `T`-invariant probability measure absolutely continuous with
respect to `lam`, any measurable `φ : X → Y` into a space `[MeasurableEq Y]` with a measurable
left-inverse `π : Y → X` (`∀ x, π (φ x) = x`) intertwining `T` with a measurable `S : Y → Y`
(`∀ x, φ (T x) = S (φ x)`) transports the full dynamical package to `(Y, μ.map φ, S)` with
reference measure `lam.map φ`. -/
theorem transport_system_of_leftInverse [MeasurableEq Y]
    {T : X → X} {S : Y → Y} {μ lam : Measure X} [IsProbabilityMeasure μ]
    {φ : X → Y} {π : Y → X} (hφ : Measurable φ) (hπ : Measurable π)
    (hleft : ∀ x : X, π (φ x) = x) (hconj : ∀ x : X, φ (T x) = S (φ x))
    (hS_meas : Measurable S) (hT_mp : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ)
    (hμ_ac : μ ≪ lam) (hlam_ac : lam ≪ μ)
    (huniq : ∀ ρ : Measure X, IsProbabilityMeasure ρ → ρ ≪ lam →
      MeasurePreserving T ρ ρ → ρ = μ) :
    IsProbabilityMeasure (μ.map φ) ∧
      MeasurePreserving S (μ.map φ) (μ.map φ) ∧
      IsMeasurablyIsomorphic T μ S (μ.map φ) ∧
      (μ.map φ ≪ lam.map φ ∧ lam.map φ ≪ μ.map φ) ∧
      Ergodic S (μ.map φ) ∧
      kolmogorovSinaiEntropy S (μ.map φ) = kolmogorovSinaiEntropy T μ ∧
      (∀ ρ : Measure Y, IsProbabilityMeasure ρ → ρ ≪ lam.map φ →
        MeasurePreserving S ρ ρ → ρ = μ.map φ) := by
  have hright_ae : φ ∘ π =ᵐ[μ.map φ] id := by
    change ∀ᵐ y ∂(μ.map φ), (φ ∘ π) y = id y
    rw [ae_map_iff hφ.aemeasurable (measurableSet_eq_fun (hφ.comp hπ) measurable_id)]
    exact Eventually.of_forall fun x ↦ by simp [hleft]
  exact transport_system_of_leftInverse_ae hφ hπ hleft hright_ae hconj
    hS_meas hT_mp hT_erg hμ_ac hlam_ac huniq

/-- **Dynamical system transport along a measurable equivalence `e : X ≃ᵐ Y`.**
Specialization of the measurable-retraction transport theorem to `φ = e` and `π = e.symm`,
requiring no `MeasurableEq Y` assumption. -/
theorem transport_system_of_measurableEquiv
    {T : X → X} {S : Y → Y} {μ lam : Measure X} [IsProbabilityMeasure μ]
    (e : X ≃ᵐ Y) (hconj : ∀ x : X, e (T x) = S (e x))
    (hS_meas : Measurable S) (hT_mp : MeasurePreserving T μ μ) (hT_erg : Ergodic T μ)
    (hμ_ac : μ ≪ lam) (hlam_ac : lam ≪ μ)
    (huniq : ∀ ρ : Measure X, IsProbabilityMeasure ρ → ρ ≪ lam →
      MeasurePreserving T ρ ρ → ρ = μ) :
    IsProbabilityMeasure (μ.map e) ∧
      MeasurePreserving S (μ.map e) (μ.map e) ∧
      IsMeasurablyIsomorphic T μ S (μ.map e) ∧
      (μ.map e ≪ lam.map e ∧ lam.map e ≪ μ.map e) ∧
      Ergodic S (μ.map e) ∧
      kolmogorovSinaiEntropy S (μ.map e) = kolmogorovSinaiEntropy T μ ∧
      (∀ ρ : Measure Y, IsProbabilityMeasure ρ → ρ ≪ lam.map e →
        MeasurePreserving S ρ ρ → ρ = μ.map e) :=
  transport_system_of_leftInverse_ae e.measurable e.symm.measurable e.symm_apply_apply
    (Eventually.of_forall e.apply_symm_apply) hconj hS_meas hT_mp hT_erg hμ_ac hlam_ac huniq

end SystemTransport

end Papers.arxiv_2102_08627
