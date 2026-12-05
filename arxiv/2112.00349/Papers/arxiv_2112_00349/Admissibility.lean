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

public import Papers.arxiv_2112_00349.FinitePartitionAndTruncations
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Admissibility and Fixed-Point Theorems for F-Admissible Spaces

This module formalizes Theorems 3.4, 3.5, and 3.6 of Maciej Ciesielski and Grzegorz Lewicki,
*"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), under standard Lean axioms.

Using Proposition 3.1 and Lemmas 3.2--3.3 from
`Papers/arxiv-2112.00349/FinitePartitionAndTruncations.lean` together with the conditional
averaging approximation theorem (`exists_partition_sup_partitionProjX_sub_lt`) from
`Papers/arxiv-2112.00349/PartitionProjections.lean`, we prove:
1. **Theorem 3.4**: Every $F$-admissible $F$-space `(X, N)` over a $\sigma$-finite measure space
   `(T, μ)` with Banach codomain `W` is Klee admissible (`IsAdmissibleSpace 𝕜 (WithFNorm N)`).
2. **Theorem 3.5**: Every continuous compact self-map on an admissible Hausdorff topological
   vector space over `𝕜` (`ℝ` or `ℂ`, and in particular on an admissible $F$-space) has a fixed
   point.
3. **Theorem 3.6**: Every continuous self-map on a continuous retract `Z` of an admissible
   Hausdorff topological vector space over `𝕜` whose image has compact closure in the ambient
   space has a fixed point in `Z`.

Concrete $L^p$ examples (`1 ≤ p < ∞` and `0 < p ≤ 1`) and modular-space Klee admissibility
applications are formalized in `Papers/arxiv-2112.00349/ModularFixedPoints.lean`,
`Papers/arxiv-2112.00349/Examples.lean`, and `Papers/arxiv-2112.00349/RiedrichLp.lean`.

## Main declarations

* `Papers.«arxiv-2112.00349».isAdmissibleSpace_of_isFAdmissible`: main theorem showing every
  $F$-admissible $F$-space is Klee admissible.
* `Papers.«arxiv-2112.00349».IsAdmissibleSubset.restrictScalars_real`,
  `Papers.«arxiv-2112.00349».IsAdmissibleSpace.restrictScalars_real`: scalar restriction of Klee
  admissibility from `𝕜` (`RCLike 𝕜`) to `ℝ`.
* `Papers.«arxiv-2112.00349».exists_fixedPoint_of_isAdmissibleSpace_tvs`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_of_isAdmissible_fSpace`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_of_retract`: fixed-point theorems for compact
  continuous self-maps on admissible spaces and their continuous retracts over `𝕜`.

## Source correspondence

* Section 3, Theorem 3.4 (`\label{thm1}`) -> `isAdmissibleSpace_of_isFAdmissible`
* Section 3, Theorem 3.5 (`\label{fixpoint}`) -> `exists_fixedPoint_of_isAdmissibleSpace_tvs`,
  `exists_fixedPoint_of_isAdmissible_fSpace`
* Section 3, Theorem 3.6 (`\label{fixpoint2}`) -> `exists_fixedPoint_of_retract`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

/-! ### Theorem 3.4: Main Admissibility Theorem for F-Admissible Spaces -/

section MainTheorem

variable {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]

private noncomputable def restrictExtendAE (μ : Measure T) {A : Set T} (hA : MeasurableSet A)
    (g : T →ₘ[μ.restrict A] W) : T →ₘ[μ] W :=
  AEEqFun.mk (A.indicator g) ((aestronglyMeasurable_indicator_iff hA).mpr g.aestronglyMeasurable)

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_coeFn {A : Set T} (hA : MeasurableSet A)
    (g : T →ₘ[μ.restrict A] W) :
    (restrictExtendAE μ hA g : T → W) =ᵐ[μ] A.indicator g :=
  AEEqFun.coeFn_mk _ _

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_zero {A : Set T} (hA : MeasurableSet A) :
    restrictExtendAE μ hA (0 : T →ₘ[μ.restrict A] W) = 0 := by
  apply AEEqFun.ext
  have h0_μ : ∀ᵐ t ∂μ, t ∈ A → (0 : T →ₘ[μ.restrict A] W) t = 0 :=
    (ae_restrict_iff' hA).mp AEEqFun.coeFn_zero
  filter_upwards [restrictExtendAE_coeFn hA (0 : T →ₘ[μ.restrict A] W),
    AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ), h0_μ] with t h1 h2 hr
  rw [h1, h2]
  by_cases htA : t ∈ A
  · simp [htA, hr htA]
  · simp [htA]

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_add {A : Set T} (hA : MeasurableSet A)
    (g₁ g₂ : T →ₘ[μ.restrict A] W) :
    restrictExtendAE μ hA (g₁ + g₂) =
      restrictExtendAE μ hA g₁ + restrictExtendAE μ hA g₂ := by
  apply AEEqFun.ext
  have hadd_restrict : (g₁ + g₂ : T →ₘ[μ.restrict A] W) =ᵐ[μ.restrict A] ⇑g₁ + ⇑g₂ :=
    AEEqFun.coeFn_add g₁ g₂
  have hadd_μ : ∀ᵐ t ∂μ, t ∈ A → (g₁ + g₂ : T →ₘ[μ.restrict A] W) t = g₁ t + g₂ t :=
    (ae_restrict_iff' hA).mp hadd_restrict
  filter_upwards [restrictExtendAE_coeFn hA (g₁ + g₂),
    AEEqFun.coeFn_add (restrictExtendAE μ hA g₁) (restrictExtendAE μ hA g₂),
    restrictExtendAE_coeFn hA g₁, restrictExtendAE_coeFn hA g₂, hadd_μ]
    with t h12 hadd h1 h2 hr
  rw [h12, hadd, Pi.add_apply, h1, h2]
  by_cases ht : t ∈ A
  · simp [ht, hr ht]
  · simp [ht]

omit [CompleteSpace W] in
private theorem restrictExtendAE_smul {A : Set T} (hA : MeasurableSet A) (c : 𝕜)
    (g : T →ₘ[μ.restrict A] W) :
    restrictExtendAE μ hA (c • g) = c • restrictExtendAE μ hA g := by
  apply AEEqFun.ext
  have hsmul_restrict : (c • g : T →ₘ[μ.restrict A] W) =ᵐ[μ.restrict A] c • ⇑g :=
    AEEqFun.coeFn_smul c g
  have hsmul_μ : ∀ᵐ t ∂μ, t ∈ A → (c • g : T →ₘ[μ.restrict A] W) t = c • g t :=
    (ae_restrict_iff' hA).mp hsmul_restrict
  filter_upwards [restrictExtendAE_coeFn hA (c • g),
    AEEqFun.coeFn_smul c (restrictExtendAE μ hA g),
    restrictExtendAE_coeFn hA g, hsmul_μ] with t hc hsm h1 hr
  rw [hc, hsm, Pi.smul_apply, h1]
  by_cases ht : t ∈ A
  · simp [ht, hr ht]
  · simp [ht]

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_neg {A : Set T} (hA : MeasurableSet A)
    (g : T →ₘ[μ.restrict A] W) :
    restrictExtendAE μ hA (-g) = -restrictExtendAE μ hA g := by
  apply AEEqFun.ext
  have hneg_μ : ∀ᵐ t ∂μ, t ∈ A → (-g : T →ₘ[μ.restrict A] W) t = -g t :=
    (ae_restrict_iff' hA).mp (AEEqFun.coeFn_neg g)
  filter_upwards [restrictExtendAE_coeFn hA (-g),
    AEEqFun.coeFn_neg (restrictExtendAE μ hA g),
    restrictExtendAE_coeFn hA g, hneg_μ] with t h1 h2 hg hr
  rw [h1, h2, Pi.neg_apply, hg]
  by_cases ht : t ∈ A
  · simp [ht, hr ht]
  · simp [ht]

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_sub {A : Set T} (hA : MeasurableSet A)
    (g₁ g₂ : T →ₘ[μ.restrict A] W) :
    restrictExtendAE μ hA (g₁ - g₂) =
      restrictExtendAE μ hA g₁ - restrictExtendAE μ hA g₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, restrictExtendAE_add hA, restrictExtendAE_neg hA]

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_aeIndicator {A B : Set T} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (w : W) :
    restrictExtendAE μ hA (aeIndicator (μ.restrict A) B hB w) =
      aeIndicator μ (A ∩ B) (hA.inter hB) w := by
  apply AEEqFun.ext
  have hind_μ : ∀ᵐ t ∂μ, t ∈ A →
      (aeIndicator (μ.restrict A) B hB w : T → W) t = B.indicator (fun _ ↦ w) t :=
    (ae_restrict_iff' hA).mp (aeIndicator_coeFn (μ.restrict A) B hB w)
  filter_upwards [restrictExtendAE_coeFn hA (aeIndicator (μ.restrict A) B hB w),
    aeIndicator_coeFn μ (A ∩ B) (hA.inter hB) w, hind_μ] with t h1 h2 hr
  rw [h1, h2]
  by_cases htA : t ∈ A
  · by_cases htB : t ∈ B <;> simp [htA, htB, hr htA]
  · simp [htA]

private noncomputable def toRestrictAE (μ : Measure T) (A : Set T) (f : T →ₘ[μ] W) :
    T →ₘ[μ.restrict A] W :=
  AEEqFun.compQuasiMeasurePreserving f id
    ⟨measurable_id.aemeasurable, by
      intro s hs
      rw [Measure.map_id]
      exact Measure.restrict_le_self.absolutelyContinuous hs⟩

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem toRestrictAE_coeFn (A : Set T) (f : T →ₘ[μ] W) :
    (toRestrictAE μ A f : T → W) =ᵐ[μ.restrict A] f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving f _

omit [NormedSpace 𝕜 W] [CompleteSpace W] in
private theorem restrictExtendAE_toRestrictAE {A : Set T} (hA : MeasurableSet A)
    (f : T →ₘ[μ] W) :
    restrictExtendAE μ hA (toRestrictAE μ A f) = aeRestrictSet μ A hA f := by
  apply AEEqFun.ext
  have hto_μ : ∀ᵐ t ∂μ, t ∈ A → (toRestrictAE μ A f : T → W) t = f t :=
    (ae_restrict_iff' hA).mp (toRestrictAE_coeFn A f)
  filter_upwards [restrictExtendAE_coeFn hA (toRestrictAE μ A f),
    aeRestrictSet_coeFn μ A hA f, hto_μ] with t h1 h2 hr
  rw [h1, h2]
  by_cases htA : t ∈ A
  · simp [htA, hr htA]
  · simp [htA]

private noncomputable def restrictedSubmodule {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (_hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) :
    Submodule 𝕜 (T →ₘ[μ.restrict A] W) where
  carrier := {g : T →ₘ[μ.restrict A] W | restrictExtendAE μ hA g ∈ X}
  add_mem' {g₁ g₂} h₁ h₂ := by
    change restrictExtendAE μ hA (g₁ + g₂) ∈ X
    rw [restrictExtendAE_add hA]
    exact X.add_mem h₁ h₂
  zero_mem' := by
    change restrictExtendAE μ hA 0 ∈ X
    rw [restrictExtendAE_zero hA]
    exact X.zero_mem
  smul_mem' c {g} hg := by
    change restrictExtendAE μ hA (c • g) ∈ X
    rw [restrictExtendAE_smul hA]
    exact X.smul_mem c hg

private noncomputable def restrictedFNorm {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) :
    FNorm 𝕜 (restrictedSubmodule hX hA) where
  toFun g := N ⟨restrictExtendAE μ hA (g : T →ₘ[μ.restrict A] W), g.2⟩
  nonneg _ := N.nonneg _
  eq_zero_iff g := by
    change N ⟨restrictExtendAE μ hA g.1, g.2⟩ = 0 ↔ g = 0
    rw [N.map_eq_zero_iff]
    constructor
    · intro hg
      have h0 : restrictExtendAE μ hA g.1 = 0 := congrArg Subtype.val hg
      ext1
      apply AEEqFun.ext
      have hcoe : (restrictExtendAE μ hA g.1 : T → W) =ᵐ[μ] (0 : T → W) :=
        h0 ▸ AEEqFun.coeFn_zero
      have h_ind : A.indicator g.1 =ᵐ[μ] (0 : T → W) :=
        (restrictExtendAE_coeFn hA g.1).symm.trans hcoe
      have h_rest : ∀ᵐ t ∂(μ.restrict A), (g.1 : T → W) t = 0 := by
        rw [ae_restrict_iff' hA]
        filter_upwards [h_ind] with t ht htA
        simpa [htA] using ht
      have hzero_ae : ((0 : T →ₘ[μ.restrict A] W) : T → W) =ᵐ[μ.restrict A] (0 : T → W) :=
        AEEqFun.coeFn_zero
      filter_upwards [h_rest, hzero_ae] with t ht1 ht2
      exact ht1.trans ht2.symm
    · rintro rfl
      ext1
      exact restrictExtendAE_zero hA
  map_smul_of_norm_eq_one a g ha := by
    have hsm : (⟨restrictExtendAE μ hA ((a • g : restrictedSubmodule hX hA) :
        T →ₘ[μ.restrict A] W), (a • g).2⟩ : X) =
        a • ⟨restrictExtendAE μ hA (g : T →ₘ[μ.restrict A] W), g.2⟩ := by
      ext1
      exact restrictExtendAE_smul hA a g.1
    rw [hsm]
    exact N.map_smul_of_norm_eq_one a _ ha
  add_le g₁ g₂ := by
    have hadd : (⟨restrictExtendAE μ hA ((g₁ + g₂ : restrictedSubmodule hX hA) :
        T →ₘ[μ.restrict A] W), (g₁ + g₂).2⟩ : X) =
        ⟨restrictExtendAE μ hA (g₁ : T →ₘ[μ.restrict A] W), g₁.2⟩ +
          ⟨restrictExtendAE μ hA (g₂ : T →ₘ[μ.restrict A] W), g₂.2⟩ := by
      ext1
      exact restrictExtendAE_add hA g₁.1 g₂.1
    rw [hadd]
    exact N.add_le _ _
  tendsto_smul {g gseq c cseq} hg hc := by
    have hg' : Tendsto (fun n ↦ N (⟨restrictExtendAE μ hA (gseq n).1, (gseq n).2⟩ -
        ⟨restrictExtendAE μ hA g.1, g.2⟩)) atTop (𝓝 0) := by
      refine hg.congr fun n ↦ ?_
      congr 1
      ext1
      change restrictExtendAE μ hA ((gseq n).1 - g.1) =
        restrictExtendAE μ hA (gseq n).1 - restrictExtendAE μ hA g.1
      exact restrictExtendAE_sub hA (gseq n).1 g.1
    have hres := N.tendsto_smul hg' hc
    refine hres.congr fun n ↦ ?_
    congr 1
    ext1
    change cseq n • restrictExtendAE μ hA (gseq n).1 - c • restrictExtendAE μ hA g.1 =
      restrictExtendAE μ hA (cseq n • (gseq n).1 - c • g.1)
    rw [← restrictExtendAE_smul (𝕜 := 𝕜) hA (cseq n) (gseq n).1,
      ← restrictExtendAE_smul (𝕜 := 𝕜) hA c g.1,
      ← restrictExtendAE_sub hA]

omit [CompleteSpace W] in
private theorem isFAdmissible_restricted {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T} (hA : MeasurableSet A) :
    IsFAdmissible 𝕜 (μ.restrict A) W (restrictedSubmodule hX hA) (restrictedFNorm hX hA) where
  simple_le := by
    rw [simpleFiniteSupport_def, Submodule.span_le]
    rintro g ⟨B, hB, hμB, w, rfl⟩
    change restrictExtendAE μ hA (aeIndicator (μ.restrict A) B hB w) ∈ X
    rw [restrictExtendAE_aeIndicator hA hB w]
    have hμAB : μ (A ∩ B) < ⊤ := by
      rw [Set.inter_comm, ← Measure.restrict_apply hB]
      exact hμB
    exact hX.mem_of_aeIndicator (hA.inter hB) hμAB w
  solid {f g} hfg := by
    let gX : X := ⟨restrictExtendAE μ hA g.1, g.2⟩
    have hf_le_μ : ∀ᵐ t ∂μ, ‖(restrictExtendAE μ hA f : T → W) t‖ ≤ ‖(gX : T →ₘ[μ] W) t‖ := by
      have hfg_μ : ∀ᵐ t ∂μ, t ∈ A → ‖f t‖ ≤ ‖(g : T →ₘ[μ.restrict A] W) t‖ :=
        (ae_restrict_iff' hA).mp hfg
      filter_upwards [restrictExtendAE_coeFn hA f,
        restrictExtendAE_coeFn hA g.1, hfg_μ] with t hf1 hg1 hle
      change ‖(restrictExtendAE μ hA f : T → W) t‖ ≤ ‖(restrictExtendAE μ hA g.1 : T → W) t‖
      rw [hf1, hg1]
      by_cases htA : t ∈ A
      · simp [htA, hle htA]
      · simp [htA]
    obtain ⟨hfX, hNle⟩ := hX.solid (f := restrictExtendAE μ hA f) (g := gX) hf_le_μ
    exact ⟨hfX, hNle⟩
  tendsto_indicator_of_norm {B} hB hμB w hw := by
    have hμAB : μ (A ∩ B) < ⊤ := by
      rw [Set.inter_comm, ← Measure.restrict_apply hB]
      exact hμB
    have htend := hX.tendsto_indicator_of_norm (hA.inter hB) hμAB w hw
    refine htend.congr fun n ↦ ?_
    exact congrArg N (Subtype.ext (restrictExtendAE_aeIndicator hA hB (w n)).symm)
  tendsto_indicator_iff_measure B hB hμB {w} hw := by
    have hμAB : ∀ n, μ (A ∩ B n) < ⊤ := fun n ↦ by
      rw [Set.inter_comm, ← Measure.restrict_apply (hB n)]
      exact hμB n
    have hiff := hX.tendsto_indicator_iff_measure (fun n ↦ A ∩ B n)
      (fun n ↦ hA.inter (hB n)) hμAB hw
    have heq_meas : (fun n ↦ (μ.restrict A) (B n)) = fun n ↦ μ (A ∩ B n) := by
      funext n
      rw [Measure.restrict_apply (hB n), Set.inter_comm]
    rw [heq_meas]
    refine Iff.trans ?_ hiff
    refine Filter.tendsto_congr fun n ↦ ?_
    exact congrArg N (Subtype.ext (restrictExtendAE_aeIndicator hA (hB n) w))
  tendsto_of_ae_tendsto f fn hfn hdom := by
    have hfn_μ : ∀ᵐ t ∂μ, Tendsto (fun n ↦ (restrictExtendAE μ hA (fn n).1 : T → W) t) atTop
        (𝓝 ((restrictExtendAE μ hA f.1 : T → W) t)) := by
      have hae_lim : ∀ᵐ t ∂μ, t ∈ A → Tendsto (fun n ↦ (fn n : T →ₘ[μ.restrict A] W) t) atTop
          (𝓝 ((f : T →ₘ[μ.restrict A] W) t)) :=
        (ae_restrict_iff' hA).mp hfn
      have hall : ∀ᵐ t ∂μ, ∀ n : ℕ,
          (restrictExtendAE μ hA (fn n).1 : T → W) t = A.indicator (fn n).1 t := by
        rw [ae_all_iff]
        intro n
        exact restrictExtendAE_coeFn hA (fn n).1
      filter_upwards [hall, restrictExtendAE_coeFn hA f.1, hae_lim] with t hfn_eq hf_eq hlim
      rw [hf_eq]
      by_cases htA : t ∈ A
      · simp only [Set.indicator_of_mem htA]
        refine (hlim htA).congr fun n ↦ ?_
        rw [hfn_eq n, Set.indicator_of_mem htA]
      · simp only [Set.indicator_of_notMem htA]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [hfn_eq n, Set.indicator_of_notMem htA]
    have hdom_μ : ∀ n, ∀ᵐ t ∂μ, ‖(restrictExtendAE μ hA (fn n).1 : T → W) t‖ ≤
        ‖(restrictExtendAE μ hA f.1 : T → W) t‖ := by
      intro n
      have hdom_n : ∀ᵐ t ∂μ, t ∈ A →
          ‖(fn n : T →ₘ[μ.restrict A] W) t‖ ≤ ‖(f : T →ₘ[μ.restrict A] W) t‖ :=
        (ae_restrict_iff' hA).mp (hdom n)
      filter_upwards [restrictExtendAE_coeFn hA (fn n).1,
        restrictExtendAE_coeFn hA f.1, hdom_n] with t hfn_eq hf_eq hd
      rw [hfn_eq, hf_eq]
      by_cases htA : t ∈ A
      · simp [htA, hd htA]
      · simp [htA]
    have htend := hX.tendsto_of_ae_tendsto
      ⟨restrictExtendAE μ hA f.1, f.2⟩
      (fun n ↦ ⟨restrictExtendAE μ hA (fn n).1, (fn n).2⟩) hfn_μ hdom_μ
    refine htend.congr fun n ↦ ?_
    exact congrArg N (Subtype.ext (restrictExtendAE_sub hA (fn n).1 f.1).symm)

/-- Theorem 3.4: every $F$-admissible $F$-space `(X, N)` over a $\sigma$-finite measure space
`(T, μ)` with Banach codomain `W` is Klee admissible (`IsAdmissibleSpace 𝕜 (WithFNorm N)`). -/
theorem isAdmissibleSpace_of_isFAdmissible [SigmaFinite μ]
    {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) :
    IsAdmissibleSpace 𝕜 (WithFNorm N) := by
  classical
  rw [isAdmissibleSpace_iff_dist]
  intro K hK ε hε
  let Tn : ℕ → Set T := MeasureTheory.spanningSets μ
  have hTn_meas : ∀ n, MeasurableSet (Tn n) := fun n ↦ measurableSet_spanningSets μ n
  have hTn_mono : Monotone Tn := monotone_spanningSets μ
  have hTn_lt : ∀ n, μ (Tn n) < ⊤ := fun n ↦ measure_spanningSets_lt_top μ n
  have hTn_union : ⋃ n, Tn n = Set.univ := iUnion_spanningSets μ
  obtain ⟨n₀, hn₀⟩ :=
    exists_truncExhaustion_sup_sub_lt hX hTn_meas hTn_mono hTn_union hK (ε := ε / 4) (by positivity)
  let A : Set T := Tn n₀
  have hA : MeasurableSet A := hTn_meas n₀
  have hμA : μ A < ⊤ := hTn_lt n₀
  have hμ_rest : (μ.restrict A) Set.univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hμA
  let Fn : WithFNorm N → WithFNorm N := truncExhaustionWithFNorm hX hA
  have hFn_cont : Continuous Fn := continuous_truncExhaustionWithFNorm hX hA
  let Z₁ : Set (WithFNorm N) := Fn '' K
  have hZ₁ : IsCompact Z₁ := hK.image hFn_cont
  have hFn_err : ∀ x : K, N (x.1.val - (Fn x.1).val) < ε / 4 := fun x ↦ (hn₀ n₀ le_rfl).1 x.1 x.2
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  obtain ⟨a, ha_pos, ha_nn, ha_err⟩ :=
    exists_radialTrunc_sup_sub_lt hX hZ₁ (ε := ε / 4) (by positivity)
  let Ta : WithFNorm N → WithFNorm N := radialTruncWithFNorm hX a ha_nn
  have hTa_cont : Continuous Ta := continuous_radialTruncWithFNorm hX a ha_nn
  let Z₂ : Set (WithFNorm N) := Ta '' Z₁
  have hZ₂ : IsCompact Z₂ := hZ₁.image hTa_cont
  let hXA := isFAdmissible_restricted hX hA
  let NA := restrictedFNorm hX hA
  let ι : WithFNorm NA → WithFNorm N := fun y ↦
    WithFNorm.ofVal ⟨restrictExtendAE μ hA y.val.1, y.val.2⟩
  have hι_dist : ∀ y₁ y₂ : WithFNorm NA, dist (ι y₁) (ι y₂) = dist y₁ y₂ := by
    intro y₁ y₂
    rw [WithFNorm.dist_eq, WithFNorm.dist_eq]
    exact congrArg N (Subtype.ext (restrictExtendAE_sub hA y₁.val.1 y₂.val.1).symm)
  have hι_isometry : Isometry ι := Isometry.of_dist_eq hι_dist
  let π : WithFNorm N → WithFNorm NA := fun x ↦
    WithFNorm.ofVal ⟨toRestrictAE μ A x.val.1, by
      change restrictExtendAE μ hA (toRestrictAE μ A x.val.1) ∈ X
      rw [restrictExtendAE_toRestrictAE hA]
      exact hX.mem_of_norm_le (aeRestrictSet_norm_le_ae μ A hA x.val.1)⟩
  have hπ_norm : ∀ x₁ x₂ : WithFNorm N, dist (π x₁) (π x₂) ≤ ((1 : ℝ≥0) : ℝ) * dist x₁ x₂ := by
    intro x₁ x₂
    rw [NNReal.coe_one, one_mul, ← hι_dist (π x₁) (π x₂), WithFNorm.dist_eq, WithFNorm.dist_eq]
    have h1 : (ι (π x₁)).val - (ι (π x₂)).val =
        truncExhaustion hX hA x₁.val - truncExhaustion hX hA x₂.val := by
      ext1
      change restrictExtendAE μ hA (toRestrictAE μ A x₁.val.1) -
          restrictExtendAE μ hA (toRestrictAE μ A x₂.val.1) =
        aeRestrictSet μ A hA x₁.val.1 - aeRestrictSet μ A hA x₂.val.1
      rw [restrictExtendAE_toRestrictAE hA, restrictExtendAE_toRestrictAE hA]
    rw [h1]
    exact fNorm_truncExhaustion_sub_le hX hA x₁.val x₂.val
  have hπ_cont : Continuous π := (LipschitzWith.of_dist_le_mul hπ_norm).continuous
  have hιπ_Fn : ∀ x : WithFNorm N, ι (π x) = Fn x := by
    intro x
    ext1; ext1
    exact restrictExtendAE_toRestrictAE hA x.val.1
  have hZ₂_bound : ∀ z ∈ Z₂, ∀ᵐ t ∂μ, ‖(z.val : T →ₘ[μ] W) t‖ ≤ a := by
    rintro _ ⟨z₁, hz₁, rfl⟩
    exact radialTruncAE_norm_le_bound_ae a ha_nn z₁.val.1
  have hZ₂_supp : ∀ z ∈ Z₂, ι (π z) = z := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hιπ_Fn]
    ext1; ext1
    apply AEEqFun.ext
    filter_upwards [aeRestrictSet_coeFn μ A hA (Ta (Fn x)).val.1,
      radialTruncAE_coeFn a ha_nn (Fn x).val.1,
      aeRestrictSet_coeFn μ A hA x.val.1] with t ht_rest ht_rad ht_fn
    rw [truncExhaustionWithFNorm_val, truncExhaustion_coe, ht_rest]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA]
    · rw [Set.indicator_of_notMem htA]
      have h0 : (Ta (Fn x)).val.1 t = 0 := by
        change (radialTruncAE μ W a ha_nn (Fn x).val.1 : T → W) t = 0
        rw [ht_rad]
        change TauCeti.radialRetraction a ((aeRestrictSet μ A hA x.val.1 : T → W) t) = 0
        rw [ht_fn, Set.indicator_of_notMem htA,
          TauCeti.radialRetraction_of_norm_le (by simp [ha_nn])]
      exact h0.symm
  let Z₂A : Set (WithFNorm NA) := π '' Z₂
  have hZ₂A : IsCompact Z₂A := hZ₂.image hπ_cont
  have hZ₂A_bound : ∀ y ∈ Z₂A, ∀ᵐ t ∂(μ.restrict A), ‖(y.val : T →ₘ[μ.restrict A] W) t‖ ≤ a := by
    rintro _ ⟨z, hz, rfl⟩
    filter_upwards [ae_restrict_of_ae (hZ₂_bound z hz), toRestrictAE_coeFn A z.val.1]
      with t hle hto
    rw [hto]
    exact hle
  obtain ⟨G, hG_bound⟩ :=
    exists_partition_sup_partitionProjX_sub_lt hXA hμ_rest hZ₂A ha_nn hZ₂A_bound (ε := ε / 4)
      (by positivity)
  let PG : WithFNorm NA → WithFNorm NA := partitionProjWithFNorm hXA G
  have hPG_cont : ContinuousOn PG {y : WithFNorm NA | ∀ᵐ t ∂(μ.restrict A),
      ‖(y.val : T →ₘ[μ.restrict A] W) t‖ ≤ a} :=
    continuousOn_partitionProjWithFNorm hXA hμ_rest G ha_nn
  have hPG_contZ₂A : Continuous (fun y : Z₂A ↦ PG y.1) :=
    continuousOn_iff_continuous_domRestrict.mp (hPG_cont.mono hZ₂A_bound)
  let Z₃A : Set (WithFNorm NA) := PG '' Z₂A
  have hZ₃A : IsCompact Z₃A := by
    have heq : Z₃A = (fun y : Z₂A ↦ PG y.1) '' Set.univ := by
      ext u
      simp [Z₃A]
    rw [heq]
    have : CompactSpace Z₂A := isCompact_iff_compactSpace.mp hZ₂A
    exact isCompact_univ.image hPG_contZ₂A
  have hZ₃A_sub : Z₃A ⊆ (partitionSubspace hXA G : Set (WithFNorm NA)) := by
    rintro _ ⟨y, _, rfl⟩
    change partitionProjWithFNorm hXA G y ∈
      disjointIndicatorSubmodule hXA G.parts G.measurableSet_mem G.measure_lt_top
    have hsum : partitionProjWithFNorm hXA G y = ∑ B ∈ G.parts,
        if hB : B ∈ G.parts then
          WithFNorm.ofVal (hXA.indicatorX B (G.measurableSet_mem B hB) (G.measure_lt_top B hB)
            (partitionAvg G B y.val.1))
        else 0 := by
      ext1; ext1
      have hval_sum : ∀ (S : Finset (Set T)) (f : Set T → WithFNorm NA),
          ((∑ B ∈ S, f B).val : T →ₘ[μ.restrict A] W) =
            ∑ B ∈ S, ((f B).val : T →ₘ[μ.restrict A] W) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hval_sum, partitionProjWithFNorm_val, partitionProjX_coe, partitionProj_eq_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      simp [dite_eq_left_of_eq_true (eq_true hB)]
    rw [hsum]
    refine Submodule.sum_mem _ fun B hB ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hB)]
    exact Submodule.subset_span ⟨B, hB, _, rfl⟩
  have hS_adm := isAdmissibleSubset_partitionSubspace hXA G
  rw [isAdmissibleSubset_iff_dist] at hS_adm
  obtain ⟨H_S, hHS_cont, hHS_mem, hHS_fd, hHS_dist⟩ :=
    hS_adm Z₃A hZ₃A_sub hZ₃A (ε / 4) (by positivity)
  let map2 : K → Z₂A := fun x ↦
    ⟨π (Ta (Fn x.1)), ⟨Ta (Fn x.1), ⟨Fn x.1, ⟨x.1, x.2, rfl⟩, rfl⟩, rfl⟩⟩
  have hmap2_cont : Continuous map2 :=
    ((hπ_cont.comp (hTa_cont.comp hFn_cont)).comp continuous_subtype_val).subtype_mk _
  let map3 : K → Z₃A := fun x ↦ ⟨PG (map2 x).1, ⟨(map2 x).1, (map2 x).2, rfl⟩⟩
  have hmap3_cont : Continuous map3 :=
    (hPG_contZ₂A.comp hmap2_cont).subtype_mk _
  let H : K → WithFNorm N := fun x ↦ ι (H_S (map3 x))
  have hH_cont : Continuous H := hι_isometry.continuous.comp (hHS_cont.comp hmap3_cont)
  let hι_lin : WithFNorm NA →ₗ[𝕜] WithFNorm N :=
    { toFun := ι
      map_add' y₁ y₂ := by
        ext1; ext1
        exact restrictExtendAE_add hA y₁.val.1 y₂.val.1
      map_smul' c y := by
        ext1; ext1
        exact restrictExtendAE_smul (𝕜 := 𝕜) hA c y.val.1 }
  have hH_span : Submodule.span 𝕜 (Set.range H) ≤
      (Submodule.span 𝕜 (Set.range H_S)).map hι_lin := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨H_S (map3 x), Submodule.subset_span ⟨map3 x, rfl⟩, rfl⟩
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H_S)) := hHS_fd
  have : FiniteDimensional 𝕜 ((Submodule.span 𝕜 (Set.range H_S)).map hι_lin) :=
    Module.Finite.map (Submodule.span 𝕜 (Set.range H_S)) hι_lin
  have hH_fd : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) :=
    Submodule.finiteDimensional_of_le hH_span
  refine ⟨H, hH_cont, hH_fd, fun x ↦ ?_⟩
  have h1 : dist x.1 (Fn x.1) < ε / 4 := by
    rw [WithFNorm.dist_eq]
    exact hFn_err x
  have h2 : dist (Fn x.1) (Ta (Fn x.1)) < ε / 4 := by
    rw [WithFNorm.dist_eq]
    exact (ha_err.1) (Fn x.1) ⟨x.1, x.2, rfl⟩
  have h3 : dist (Ta (Fn x.1)) (ι (PG (π (Ta (Fn x.1))))) < ε / 4 := by
    have hz₂ : Ta (Fn x.1) ∈ Z₂ := ⟨Fn x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
    calc
      dist (Ta (Fn x.1)) (ι (PG (π (Ta (Fn x.1))))) =
          dist (ι (π (Ta (Fn x.1)))) (ι (PG (π (Ta (Fn x.1))))) := by
        rw [hZ₂_supp _ hz₂]
      _ = dist (π (Ta (Fn x.1))) (PG (π (Ta (Fn x.1)))) := hι_dist _ _
      _ = dist (PG (π (Ta (Fn x.1)))) (π (Ta (Fn x.1))) := dist_comm _ _
      _ < ε / 4 := by
        rw [WithFNorm.dist_eq]
        exact (hG_bound.1) (π (Ta (Fn x.1))) ⟨Ta (Fn x.1), hz₂, rfl⟩
  have h4 : dist (ι (PG (π (Ta (Fn x.1))))) (H x) < ε / 4 := by
    have heq : PG (π (Ta (Fn x.1))) = (map3 x : WithFNorm NA) := rfl
    change dist (ι (PG (π (Ta (Fn x.1))))) (ι (H_S (map3 x))) < ε / 4
    rw [hι_dist, heq]
    simpa [WithFNorm.dist_zero_right] using hHS_dist (map3 x)
  rw [WithFNorm.dist_zero_right, WithFNorm.val_sub, ← WithFNorm.dist_eq]
  calc
    dist (x : WithFNorm N) (H x) ≤
        dist (x : WithFNorm N) (Fn x.1) + dist (Fn x.1) (H x) := dist_triangle _ _ _
    _ ≤ dist (x : WithFNorm N) (Fn x.1) +
          (dist (Fn x.1) (Ta (Fn x.1)) + dist (Ta (Fn x.1)) (H x)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ dist (x : WithFNorm N) (Fn x.1) +
          (dist (Fn x.1) (Ta (Fn x.1)) +
            (dist (Ta (Fn x.1)) (ι (PG (π (Ta (Fn x.1))))) +
              dist (ι (PG (π (Ta (Fn x.1))))) (H x))) :=
        add_le_add le_rfl (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε / 4 + (ε / 4 + (ε / 4 + ε / 4)) := by linarith
    _ = ε := by ring

end MainTheorem

/-! ### Theorems 3.5 and 3.6: Fixed-Point Theorems -/

section FixedPointTheorems

/-- Restricting scalars from `𝕜` (`RCLike 𝕜`) to `ℝ` preserves Klee admissibility of subsets. -/
theorem IsAdmissibleSubset.restrictScalars_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {Z : Set E}
    (hZ : IsAdmissibleSubset 𝕜 Z) : IsAdmissibleSubset ℝ Z := by
  rw [isAdmissibleSubset_iff] at hZ ⊢
  intro K hKZ hK V hV
  obtain ⟨H, hH_cont, hH_mem, hH_fd, hH_approx⟩ := hZ K hKZ hK V hV
  refine ⟨H, hH_cont, hH_mem, ?_, hH_approx⟩
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range H)
  have hle : Submodule.span ℝ (Set.range H) ≤ S.restrictScalars ℝ := by
    rw [Submodule.span_le]
    exact Submodule.subset_span
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  have hfg : (S.restrictScalars ℝ).FG := (Module.Finite.iff_fg.mp hH_fd).restrictScalars
  have : FiniteDimensional ℝ (S.restrictScalars ℝ) := Module.Finite.iff_fg.mpr hfg
  exact Submodule.finiteDimensional_of_le hle

/-- Restricting scalars from `𝕜` (`RCLike 𝕜`) to `ℝ` preserves Klee admissibility of topological
modules. -/
theorem IsAdmissibleSpace.restrictScalars_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hE : IsAdmissibleSpace 𝕜 E) : IsAdmissibleSpace ℝ E :=
  IsAdmissibleSubset.restrictScalars_real hE

private theorem exists_fixedPoint_of_isAdmissibleSpace_tvs_real {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (hE : IsAdmissibleSpace ℝ E) (f : C(E, E))
    (hcompact : IsCompact (closure (Set.range f))) :
    ∃ x : E, f x = x := by
  classical
  let K : Set E := closure (Set.range f)
  have hK_ne : K.Nonempty := ⟨f 0, subset_closure ⟨0, rfl⟩⟩
  have hK_sub : Set.range f ⊆ K := subset_closure
  rw [isAdmissibleSpace_iff] at hE
  have h_approx_ne : ∀ V ∈ 𝓝 (0 : E), ∃ x : E, f x - x ∈ V := by
    intro V hV
    obtain ⟨H, hH_cont, hH_fd, hH_mem⟩ := hE K hcompact V hV
    let V_fin : Submodule ℝ E := Submodule.span ℝ (Set.range H)
    have : FiniteDimensional ℝ V_fin := hH_fd
    let H_fin : K → V_fin := fun k ↦ ⟨H k, Submodule.subset_span ⟨k, rfl⟩⟩
    have hH_fin_cont : Continuous H_fin := hH_cont.subtype_mk _
    have hK_cpctSpace : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
    let C_fin : Set V_fin := convexHull ℝ (Set.range H_fin)
    have hC_compact : IsCompact C_fin := (isCompact_range hH_fin_cont).convexHull
    have hC_convex : Convex ℝ C_fin := convex_convexHull ℝ _
    have hC_ne : C_fin.Nonempty := by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      exact ⟨H_fin ⟨k₀, hk₀⟩, subset_convexHull ℝ _ ⟨⟨k₀, hk₀⟩, rfl⟩⟩
    let g_fin : C_fin → C_fin := fun v ↦
      let fk : K := ⟨f v.1.1, hK_sub ⟨v.1.1, rfl⟩⟩
      ⟨H_fin fk, subset_convexHull ℝ _ ⟨fk, rfl⟩⟩
    have hg_cont : Continuous g_fin := by
      refine Continuous.subtype_mk ?_ _
      exact hH_fin_cont.comp ((f.continuous.comp continuous_subtype_val.subtype_val).subtype_mk _)
    have : Nonempty C_fin := hC_ne.to_subtype
    let b := Module.Basis.ofVectorSpace ℝ V_fin
    have : Finite (Module.Basis.ofVectorSpaceIndex ℝ V_fin) := Module.Finite.finite_basis b
    have : Fintype (Module.Basis.ofVectorSpaceIndex ℝ V_fin) :=
      Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℝ V_fin)
    let e : V_fin ≃L[ℝ] EuclideanSpace ℝ (Module.Basis.ofVectorSpaceIndex ℝ V_fin) :=
      (b.equivFunL).trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm
    let C_euc : Set (EuclideanSpace ℝ (Module.Basis.ofVectorSpaceIndex ℝ V_fin)) := e '' C_fin
    have hC_euc_compact : IsCompact C_euc := hC_compact.image e.continuous
    have hC_euc_convex : Convex ℝ C_euc := hC_convex.linear_image e.toLinearMap
    have hC_euc_ne : C_euc.Nonempty := hC_ne.image e
    have hmem_e : ∀ w : C_euc, e.symm w.1 ∈ C_fin := by
      intro w
      rcases w.2 with ⟨v, hv, hvw⟩
      have heq : e.symm w.1 = v := by
        rw [← hvw]
        exact e.symm_apply_apply v
      rw [heq]
      exact hv
    let g_euc : C_euc → C_euc := fun w ↦
      ⟨e (g_fin ⟨e.symm w.1, hmem_e w⟩).1, ⟨_, (g_fin _).2, rfl⟩⟩
    have hg_euc_cont : Continuous g_euc := by
      refine Continuous.subtype_mk ?_ _
      refine e.continuous.comp (continuous_subtype_val.comp (hg_cont.comp ?_))
      exact (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
    obtain ⟨w₀, hw₀⟩ :=
      TauCeti.brouwerFixedPoint_compactConvex hC_euc_compact hC_euc_convex hC_euc_ne
        ⟨g_euc, hg_euc_cont⟩
    let v₀ : C_fin := ⟨e.symm w₀.1, hmem_e w₀⟩
    have hv₀ : g_fin v₀ = v₀ := by
      ext1
      have h1 := congrArg (fun u : C_euc ↦ e.symm u.1) hw₀
      simpa [g_euc, v₀] using h1
    have hv₀_eq : H ⟨f v₀.1.1, hK_sub ⟨v₀.1.1, rfl⟩⟩ = (v₀ : E) :=
      congrArg (fun u : C_fin ↦ (u.1 : E)) hv₀
    refine ⟨v₀.1.1, ?_⟩
    have hdiff := hH_mem ⟨f v₀.1.1, hK_sub ⟨v₀.1.1, rfl⟩⟩
    simpa [hv₀_eq] using hdiff
  let ι := {V : Set E // V ∈ 𝓝 (0 : E)}
  have : Nonempty ι := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  choose xV hxV using h_approx_ne
  let yV : ι → E := fun V ↦ f (xV V.1 V.2)
  have hyV_mem : ∀ V : ι, yV V ∈ K := fun V ↦ hK_sub ⟨_, rfl⟩
  let B : ι → Set ι := fun V ↦ {W : ι | W.1 ⊆ V.1}
  have hB_ne : ∀ V : ι, (B V).Nonempty := fun V ↦ ⟨V, Subset.rfl⟩
  let 𝒢 : Filter ι := ⨅ V : ι, 𝓟 (B V)
  have h𝒢_neBot : 𝒢.NeBot := by
    refine iInf_neBot_of_directed ?_ fun V ↦ Filter.principal_neBot_iff.mpr (hB_ne V)
    intro V₁ V₂
    refine ⟨⟨V₁.1 ∩ V₂.1, Filter.inter_mem V₁.2 V₂.2⟩, ?_, ?_⟩
    · refine Filter.principal_mono.mpr ?_
      intro W hW
      exact Set.Subset.trans hW Set.inter_subset_left
    · refine Filter.principal_mono.mpr ?_
      intro W hW
      exact Set.Subset.trans hW Set.inter_subset_right
  have h𝒢_tend : Tendsto (fun V : ι ↦ f (xV V.1 V.2) - xV V.1 V.2) 𝒢 (𝓝 0) := by
    rw [Filter.tendsto_def]
    intro S hS
    refine Filter.mem_iInf_of_mem ⟨S, hS⟩ (Filter.mem_principal.mpr fun W hW ↦ ?_)
    exact hW (hxV W.1 W.2)
  have hyV_le : Filter.map yV 𝒢 ≤ 𝓟 K :=
    Filter.tendsto_principal.mpr (Eventually.of_forall hyV_mem)
  obtain ⟨y, _, hy_cl⟩ := hcompact.exists_mapClusterPt hyV_le
  have hmap_neBot : (Filter.map yV 𝒢 ⊓ 𝓝 y).NeBot := by
    rw [inf_comm]
    exact hy_cl.neBot
  let ℋ : Filter ι := 𝒢 ⊓ Filter.comap yV (𝓝 y)
  have hℋ_neBot : ℋ.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : ∅ ∈ 𝒢 ⊓ Filter.comap yV (𝓝 y) := by
      change ∅ ∈ ℋ
      rw [hbot]
      trivial
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_inf_iff.mp hempty
    obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.mp hV
    have hmem : {x : E | x ∈ W} ∈ 𝓝 y := hW_nhds
    have hdisj : (yV '' U) ∩ W = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨i, hi, rfl⟩ hzW
      have hiV : i ∈ V := hW_sub hzW
      have : i ∈ U ∩ V := ⟨hi, hiV⟩
      rw [← hUV] at this
      exact this
    have hnot : (yV '' U) ∩ W ∈ Filter.map yV 𝒢 ⊓ 𝓝 y :=
      Filter.inter_mem_inf (Filter.image_mem_map hU) hmem
    rw [hdisj] at hnot
    exact hmap_neBot.ne (Filter.empty_mem_iff_bot.mp hnot)
  have hy_lim : Tendsto yV ℋ (𝓝 y) :=
    tendsto_iff_comap.mpr inf_le_right
  have hdiff_lim : Tendsto (fun V : ι ↦ f (xV V.1 V.2) - xV V.1 V.2) ℋ (𝓝 0) :=
    h𝒢_tend.mono_left inf_le_left
  have hx_lim : Tendsto (fun V : ι ↦ xV V.1 V.2) ℋ (𝓝 y) := by
    have heq : (fun V : ι ↦ xV V.1 V.2) =
        fun V : ι ↦ yV V - (f (xV V.1 V.2) - xV V.1 V.2) := by
      funext V
      abel
    rw [heq]
    simpa using hy_lim.sub hdiff_lim
  have hfx_lim : Tendsto yV ℋ (𝓝 (f y)) := f.continuous.tendsto y |>.comp hx_lim
  exact ⟨y, (tendsto_nhds_unique hy_lim hfx_lim).symm⟩

/-- Every continuous self-map `f : C(E, E)` with relatively compact image on an admissible
Hausdorff topological vector space `E` over `𝕜` (`ℝ` or `ℂ`) has a fixed point. -/
theorem exists_fixedPoint_of_isAdmissibleSpace_tvs {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    (hE : IsAdmissibleSpace 𝕜 E) (f : C(E, E))
    (hcompact : IsCompact (closure (Set.range f))) :
    ∃ x : E, f x = x := by
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E :=
    ⟨fun r c x ↦ by
      change (r • c) • x = algebraMap ℝ 𝕜 r • (c • x)
      rw [Algebra.smul_def, mul_smul]⟩
  let _ : ContinuousSMul ℝ E :=
    ⟨by
      change Continuous (fun p : ℝ × E ↦ algebraMap ℝ 𝕜 p.1 • p.2)
      have halg : Continuous (algebraMap ℝ 𝕜) := by
        simpa [RCLike.algebraMap_eq_ofReal] using RCLike.continuous_ofReal (K := 𝕜)
      exact (halg.comp continuous_fst).smul continuous_snd⟩
  exact exists_fixedPoint_of_isAdmissibleSpace_tvs_real hE.restrictScalars_real f hcompact

/-- Every continuous self-map `f : C(WithFNorm N, WithFNorm N)` with relatively compact image on
an admissible $F$-space `WithFNorm N` over `𝕜` has a fixed point. -/
theorem exists_fixedPoint_of_isAdmissible_fSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {N : FNorm 𝕜 X} (hadm : IsAdmissibleSpace 𝕜 (WithFNorm N))
    (f : C(WithFNorm N, WithFNorm N))
    (hcompact : IsCompact (closure (Set.range f))) :
    ∃ x : WithFNorm N, f x = x :=
  exists_fixedPoint_of_isAdmissibleSpace_tvs hadm f hcompact

/-- If `Z ⊆ E` is a continuous retract of an admissible Hausdorff topological vector space `E`
over `𝕜` (via a continuous retraction `r : C(E, Z)` restricting to the identity on `Z`), then
every continuous self-map `f : C(Z, Z)` whose image has compact closure in `E` has a fixed point
in `Z`. -/
theorem exists_fixedPoint_of_retract {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    (hE : IsAdmissibleSpace 𝕜 E) {Z : Set E} (r : C(E, Z)) (hr : ∀ z : Z, r z = z)
    (f : C(Z, Z)) (hcompact : IsCompact (closure (Subtype.val '' Set.range f))) :
    ∃ z : Z, f z = z := by
  let F : C(E, E) := ⟨fun x ↦ (f (r x) : E),
    continuous_subtype_val.comp (f.continuous.comp r.continuous)⟩
  have hrange : Set.range F ⊆ Subtype.val '' Set.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f (r x), ⟨r x, rfl⟩, rfl⟩
  have hF_compact : IsCompact (closure (Set.range F)) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono hrange)
  obtain ⟨x, hx⟩ := exists_fixedPoint_of_isAdmissibleSpace_tvs hE F hF_compact
  have hxZ : x ∈ Z := by
    have : F x ∈ Z := (f (r x)).2
    simpa [hx] using this
  have hrx : r x = ⟨x, hxZ⟩ := hr ⟨x, hxZ⟩
  refine ⟨⟨x, hxZ⟩, ?_⟩
  ext1
  have hfx : (f (r x) : E) = x := hx
  simpa [hrx] using hfx

end FixedPointTheorems

end Papers.arxiv_2112_00349
