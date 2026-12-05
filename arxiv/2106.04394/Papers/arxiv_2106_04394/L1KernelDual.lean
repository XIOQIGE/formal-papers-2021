module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04394.Theorem21

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Isometric Identification of the `2`-Dual of `L^1[0, 1]` with `Y^\infty`

This module completes the `p = 1, q = ∞` identification noted in Akshay S. Rane, *A note on the
2-dual space of `L^p[0, 1]`*, `arXiv:2106.04394v1` (`main.tex`,
line 266): unlike the reflexive range `2 ≤ p < ∞` (where surjectivity fails), the canonical linear
isometry `lpKernelSpaceInftyToBilinLI` from `Y_{[0,1] \times [0,1]}^\infty` (`LpKernelSpace 1 ∞`)
into the `(2, 1)`-dual space of `(L^1[0, 1], ‖·‖_1)` is surjective, yielding an isometric
linear isomorphism `lpKernelSpaceInftyEquivBilin`.

The proof decomposes finite linear combinations of measurable rectangles into disjoint Boolean
atoms on `I` and `I × I`, establishes the `L^1(I × I)`-norm bound on the induced bilinear form,
extends continuously from the dense rectangle span using `ContinuousLinearMap.extend`, and obtains
a measurable `L^\infty(I × I)` kernel representative via `MeasureTheory.Lp.dualOneEquivSigmaFinite`.

## Main declarations

* `Papers.arxiv_2106_04394.surjective_lpKernelSpaceInftyToBilinLI`: surjectivity of
  `lpKernelSpaceInftyToBilinLI`.
* `Papers.arxiv_2106_04394.lpKernelSpaceInftyEquivBilin`,
  `Papers.arxiv_2106_04394.lpKernelSpaceInftyEquivBilin_apply`: isometric linear isomorphism
  `LpKernelSpace 1 ∞ ≃ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 volume) ℝ`.

## Source correspondence

* Section 2 (`main.tex`, line 266): isometric identification of the `2`-dual space of
  `(L^1[0, 1], ‖·‖_1)` with `(Y_{[0,1] \times [0,1]}^\infty, ‖·‖_{Y^\infty})`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2106_04394

section L1Surjectivity

private def ind1 {A : Set I} (hA : MeasurableSet A) : Lp ℝ 1 (volume : Measure I) :=
  indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ)

private def ind1Prod {U : Set (I × I)} (hU : MeasurableSet U) :
    Lp ℝ 1 (volume : Measure (I × I)) :=
  indicatorConstLp 1 hU (measure_ne_top _ _) (1 : ℝ)

private lemma norm_ind1 {A : Set I} (hA : MeasurableSet A) :
    ‖ind1 hA‖ = (volume : Measure I).real A := by
  rw [ind1, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp

private lemma lp_coeFn_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (↑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E p μ] with a ha
      simpa only [Finset.sum_empty, Pi.zero_apply] using ha
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with a ha1 ha2
      rw [ha1, Pi.add_apply, ha2, Finset.sum_insert hi]

private def boolAtom {k : ℕ} (F : Fin k → Set I) (s : Fin k → Bool) : Set I :=
  ⋂ i : Fin k, if s i then F i else (F i)ᶜ

private lemma measurableSet_boolAtom {k : ℕ} {F : Fin k → Set I}
    (hF : ∀ i, MeasurableSet (F i)) (s : Fin k → Bool) :
    MeasurableSet (boolAtom F s) :=
  MeasurableSet.iInter fun i ↦ by cases h : s i <;> simp [hF i, (hF i).compl]

private lemma mem_boolAtom_iff {k : ℕ} (F : Fin k → Set I) (s : Fin k → Bool) (u : I) :
    u ∈ boolAtom F s ↔ ∀ i : Fin k, (u ∈ F i ↔ s i = true) := by
  simp only [boolAtom, mem_iInter]
  refine forall_congr' fun i ↦ ?_
  cases h : s i <;> simp

private lemma notMem_boolAtom_of_exists_ne {k : ℕ} (F : Fin k → Set I)
    (s s₀ : Fin k → Bool) (u : I) (hs₀ : ∀ i, u ∈ F i ↔ s₀ i = true) (hne : s ≠ s₀) :
    u ∉ boolAtom F s := by
  intro hu
  apply hne
  ext i
  rw [mem_boolAtom_iff] at hu
  cases hsi : s i <;> cases hs₀i : s₀ i <;> simp_all

private lemma sum_boolAtom_prod_eq {k₁ k₂ : ℕ} {F₁ : Fin k₁ → Set I} {F₂ : Fin k₂ → Set I}
    (w : (Fin k₁ → Bool) → (Fin k₂ → Bool) → ℝ) (z : I × I)
    (s₁₀ : Fin k₁ → Bool) (hs₁ : ∀ i, z.1 ∈ F₁ i ↔ s₁₀ i = true)
    (s₂₀ : Fin k₂ → Bool) (hs₂ : ∀ j, z.2 ∈ F₂ j ↔ s₂₀ j = true) :
    (∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
        w s₁ s₂ * (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z) =
      w s₁₀ s₂₀ := by
  have hz₁ : z.1 ∈ boolAtom F₁ s₁₀ := (mem_boolAtom_iff F₁ s₁₀ z.1).mpr hs₁
  have hz₂ : z.2 ∈ boolAtom F₂ s₂₀ := (mem_boolAtom_iff F₂ s₂₀ z.2).mpr hs₂
  rw [Finset.sum_eq_single s₁₀, Finset.sum_eq_single s₂₀]
  · rw [indicator_of_mem (mk_mem_prod hz₁ hz₂), mul_one]
  · intro s₂ _ hne
    rw [indicator_of_notMem (fun hmem ↦
      notMem_boolAtom_of_exists_ne F₂ s₂ s₂₀ z.2 hs₂ hne (mem_prod.mp hmem).2), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ s₂₀) hmem
  · intro s₁ _ hne
    refine Finset.sum_eq_zero fun s₂ _ ↦ ?_
    rw [indicator_of_notMem (fun hmem ↦
      notMem_boolAtom_of_exists_ne F₁ s₁ s₁₀ z.1 hs₁ hne (mem_prod.mp hmem).1), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ s₁₀) hmem

private lemma ind1_eq_sum_boolAtom {k : ℕ} {F : Fin k → Set I}
    (hF : ∀ i, MeasurableSet (F i)) (i : Fin k) :
    ind1 (hF i) =
      ∑ s : Fin k → Bool,
        (if s i then (1 : ℝ) else 0) • ind1 (measurableSet_boolAtom hF s) := by
  classical
  refine Lp.ext ?_
  have hsum_ae :
      (↑(∑ s : Fin k → Bool,
          (if s i then (1 : ℝ) else 0) • ind1 (measurableSet_boolAtom hF s)) : I → ℝ) =ᵐ[volume]
        fun u : I ↦ ∑ s : Fin k → Bool,
          (if s i then (1 : ℝ) else 0) * (boolAtom F s).indicator (fun _ ↦ (1 : ℝ)) u := by
    refine (lp_coeFn_sum Finset.univ _).trans ?_
    have hterm : ∀ s : Fin k → Bool,
        (↑((if s i then (1 : ℝ) else 0) • ind1 (measurableSet_boolAtom hF s)) : I → ℝ) =ᵐ[volume]
          fun u : I ↦
            (if s i then (1 : ℝ) else 0) * (boolAtom F s).indicator (fun _ ↦ (1 : ℝ)) u := by
      intro s
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞))
        (hs := measurableSet_boolAtom hF s) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
        with u hu
      rw [Pi.smul_apply, smul_eq_mul]
      dsimp only [ind1]
      rw [hu]
    filter_upwards [ae_all_iff.mpr hterm] with u hu
    simp_rw [hu]
  filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := hF i)
    (hμs := measure_ne_top _ _) (c := (1 : ℝ)), hsum_ae] with u hleft hright
  rw [hright]
  dsimp only [ind1]
  rw [hleft]
  let s₀ : Fin k → Bool := fun j ↦ decide (u ∈ F j)
  have hs₀ : ∀ j, u ∈ F j ↔ s₀ j = true := fun j ↦ by simp [s₀]
  have hu₀ : u ∈ boolAtom F s₀ := (mem_boolAtom_iff F s₀ u).mpr hs₀
  rw [Finset.sum_eq_single s₀]
  · rw [indicator_of_mem hu₀]
    by_cases hui : u ∈ F i <;> simp [s₀, hui]
  · intro s _ hne
    rw [indicator_of_notMem (notMem_boolAtom_of_exists_ne F s s₀ u hs₀ hne), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ s₀) hmem

private lemma ind1Prod_eq_sum_boolAtom {k₁ k₂ : ℕ} {F₁ : Fin k₁ → Set I} {F₂ : Fin k₂ → Set I}
    (hF₁ : ∀ i, MeasurableSet (F₁ i)) (hF₂ : ∀ j, MeasurableSet (F₂ j))
    (i : Fin k₁) (j : Fin k₂) :
    ind1Prod ((hF₁ i).prod (hF₂ j)) =
      ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
        (if s₁ i ∧ s₂ j then (1 : ℝ) else 0) •
          ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂)) := by
  classical
  refine Lp.ext ?_
  have hsum_ae :
      (↑(∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
          (if s₁ i ∧ s₂ j then (1 : ℝ) else 0) •
            ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))) :
          I × I → ℝ) =ᵐ[volume]
        fun z : I × I ↦ ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
          (if s₁ i ∧ s₂ j then (1 : ℝ) else 0) *
            (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z := by
    refine (lp_coeFn_sum Finset.univ _).trans ?_
    have hterm₁ : ∀ s₁ : Fin k₁ → Bool,
        (↑(∑ s₂ : Fin k₂ → Bool, (if s₁ i ∧ s₂ j then (1 : ℝ) else 0) •
            ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))) :
            I × I → ℝ) =ᵐ[volume]
          fun z : I × I ↦ ∑ s₂ : Fin k₂ → Bool,
            (if s₁ i ∧ s₂ j then (1 : ℝ) else 0) *
              (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z := by
      intro s₁
      refine (lp_coeFn_sum Finset.univ _).trans ?_
      have hterm₂ : ∀ s₂ : Fin k₂ → Bool,
          (↑((if s₁ i ∧ s₂ j then (1 : ℝ) else 0) •
              ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))) :
              I × I → ℝ) =ᵐ[volume]
            fun z : I × I ↦ (if s₁ i ∧ s₂ j then (1 : ℝ) else 0) *
              (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z := by
        intro s₂
        refine (Lp.coeFn_smul _ _).trans ?_
        filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞))
          (hs := (measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))
          (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with z hz
        rw [Pi.smul_apply, smul_eq_mul]
        dsimp only [ind1Prod]
        rw [hz]
      filter_upwards [ae_all_iff.mpr hterm₂] with z hz
      simp_rw [hz]
    filter_upwards [ae_all_iff.mpr hterm₁] with z hz
    simp_rw [hz]
  filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := (hF₁ i).prod (hF₂ j))
    (hμs := measure_ne_top _ _) (c := (1 : ℝ)), hsum_ae] with z hleft hright
  let s₁₀ : Fin k₁ → Bool := fun a ↦ decide (z.1 ∈ F₁ a)
  let s₂₀ : Fin k₂ → Bool := fun b ↦ decide (z.2 ∈ F₂ b)
  have hs₁ : ∀ a, z.1 ∈ F₁ a ↔ s₁₀ a = true := fun a ↦ by simp [s₁₀]
  have hs₂ : ∀ b, z.2 ∈ F₂ b ↔ s₂₀ b = true := fun b ↦ by simp [s₂₀]
  rw [hright]
  dsimp only [ind1Prod]
  rw [hleft, sum_boolAtom_prod_eq _ z s₁₀ hs₁ s₂₀ hs₂]
  by_cases hz₁ : z.1 ∈ F₁ i <;> by_cases hz₂ : z.2 ∈ F₂ j <;> simp [s₁₀, s₂₀, hz₁, hz₂]

private lemma norm_sum_boolAtom_prod {k₁ k₂ : ℕ} {F₁ : Fin k₁ → Set I} {F₂ : Fin k₂ → Set I}
    (hF₁ : ∀ i, MeasurableSet (F₁ i)) (hF₂ : ∀ j, MeasurableSet (F₂ j))
    (α : (Fin k₁ → Bool) → (Fin k₂ → Bool) → ℝ) :
    ‖∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
        α s₁ s₂ •
          ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))‖ =
      ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
        |α s₁ s₂| * (volume : Measure (I × I)).real (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂) := by
  classical
  let X : Lp ℝ 1 (volume : Measure (I × I)) :=
    ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
      α s₁ s₂ • ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))
  let g : I × I → ℝ := fun z ↦ ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
    α s₁ s₂ * (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z
  let h : I × I → ℝ := fun z ↦ ∑ s₁ : Fin k₁ → Bool, ∑ s₂ : Fin k₂ → Bool,
    |α s₁ s₂| * (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z
  have hX_ae : (X : I × I → ℝ) =ᵐ[volume] g := by
    refine (lp_coeFn_sum Finset.univ _).trans ?_
    have hterm₁ : ∀ s₁ : Fin k₁ → Bool,
        (↑(∑ s₂ : Fin k₂ → Bool, α s₁ s₂ •
            ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))) :
            I × I → ℝ) =ᵐ[volume]
          fun z : I × I ↦ ∑ s₂ : Fin k₂ → Bool,
            α s₁ s₂ * (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z := by
      intro s₁
      refine (lp_coeFn_sum Finset.univ _).trans ?_
      have hterm₂ : ∀ s₂ : Fin k₂ → Bool,
          (↑(α s₁ s₂ •
              ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))) :
              I × I → ℝ) =ᵐ[volume]
            fun z : I × I ↦
              α s₁ s₂ * (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z := by
        intro s₂
        refine (Lp.coeFn_smul _ _).trans ?_
        filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞))
          (hs := (measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))
          (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with z hz
        rw [Pi.smul_apply, smul_eq_mul]
        dsimp only [ind1Prod]
        rw [hz]
      filter_upwards [ae_all_iff.mpr hterm₂] with z hz
      simp_rw [hz]
    filter_upwards [ae_all_iff.mpr hterm₁] with z hz
    dsimp only [g]
    simp_rw [hz]
  have habs_eq : (fun z : I × I ↦ ‖g z‖) = h := by
    ext z
    rw [Real.norm_eq_abs]
    dsimp only [g, h]
    let s₁₀ : Fin k₁ → Bool := fun a ↦ decide (z.1 ∈ F₁ a)
    let s₂₀ : Fin k₂ → Bool := fun b ↦ decide (z.2 ∈ F₂ b)
    have hs₁ : ∀ a, z.1 ∈ F₁ a ↔ s₁₀ a = true := fun a ↦ by simp [s₁₀]
    have hs₂ : ∀ b, z.2 ∈ F₂ b ↔ s₂₀ b = true := fun b ↦ by simp [s₂₀]
    rw [sum_boolAtom_prod_eq α z s₁₀ hs₁ s₂₀ hs₂,
      sum_boolAtom_prod_eq (fun s₁ s₂ ↦ |α s₁ s₂|) z s₁₀ hs₁ s₂₀ hs₂]
  have hg_asm : AEStronglyMeasurable g (volume : Measure (I × I)) :=
    (Lp.aestronglyMeasurable X).congr hX_ae
  have hint : ∀ s₁ s₂, Integrable
      (fun z : I × I ↦
        |α s₁ s₂| * (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂).indicator (fun _ ↦ (1 : ℝ)) z) volume :=
    fun s₁ s₂ ↦ ((integrable_const (1 : ℝ)).indicator
      ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂))).const_mul _
  change ‖X‖ = _
  rw [Lp.norm_def, eLpNorm_congr_ae hX_ae, eLpNorm_one_eq_lintegral_eNorm hg_asm,
    ← integral_norm_eq_lintegral_eNorm hg_asm, habs_eq]
  dsimp only [h]
  rw [integral_finsetSum _ fun s₁ _ ↦ integrable_finsetSum _ fun s₂ _ ↦ hint s₁ s₂]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [integral_finsetSum _ fun s₂ _ ↦ hint s₁ s₂]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [integral_const_mul, integral_indicator
    ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂)),
    setIntegral_const, smul_eq_mul, mul_one, mul_comm]

private abbrev RectPair : Type :=
  { p : Set I × Set I // MeasurableSet p.1 ∧ MeasurableSet p.2 }

private def rectMap : (RectPair →₀ ℝ) →ₗ[ℝ] Lp ℝ 1 (volume : Measure (I × I)) :=
  Finsupp.linearCombination ℝ fun p : RectPair ↦ ind1Prod (p.2.1.prod p.2.2)

private def bilinEval
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ) :
    (RectPair →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun p : RectPair ↦ f ![ind1 p.2.1, ind1 p.2.2]

private lemma rectMap_single_one (p : RectPair) :
    rectMap (Finsupp.single p 1) = ind1Prod (p.2.1.prod p.2.2) := by
  simp [rectMap, Finsupp.linearCombination_single]

private lemma bilinEval_single_one
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    (p : RectPair) :
    bilinEval f (Finsupp.single p 1) = f ![ind1 p.2.1, ind1 p.2.2] := by
  simp [bilinEval, Finsupp.linearCombination_single]

private lemma eval_fst_add
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    (u₁ u₂ y : Lp ℝ 1 (volume : Measure I)) :
    f ![u₁ + u₂, y] = f ![u₁, y] + f ![u₂, y] := by
  have h := f.map_update_add ![u₁, y] 0 u₁ u₂
  have hu : Function.update ![u₁, y] 0 (u₁ + u₂) = ![u₁ + u₂, y] := by
    ext i; fin_cases i <;> rfl
  have hu₁ : Function.update ![u₁, y] 0 u₁ = ![u₁, y] := by ext i; fin_cases i <;> rfl
  have hu₂ : Function.update ![u₁, y] 0 u₂ = ![u₂, y] := by ext i; fin_cases i <;> rfl
  rwa [hu, hu₁, hu₂] at h

private lemma eval_fst_smul
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    (c : ℝ) (u y : Lp ℝ 1 (volume : Measure I)) :
    f ![c • u, y] = c * f ![u, y] := by
  have h := f.map_update_smul ![u, y] 0 c u
  have hcu : Function.update ![u, y] 0 (c • u) = ![c • u, y] := by ext i; fin_cases i <;> rfl
  have hu : Function.update ![u, y] 0 u = ![u, y] := by ext i; fin_cases i <;> rfl
  rwa [hcu, hu, smul_eq_mul] at h

private lemma eval_snd_add
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    (x v₁ v₂ : Lp ℝ 1 (volume : Measure I)) :
    f ![x, v₁ + v₂] = f ![x, v₁] + f ![x, v₂] := by
  have h := f.map_update_add ![x, v₁] 1 v₁ v₂
  have hv : Function.update ![x, v₁] 1 (v₁ + v₂) = ![x, v₁ + v₂] := by
    ext i; fin_cases i <;> rfl
  have hv₁ : Function.update ![x, v₁] 1 v₁ = ![x, v₁] := by ext i; fin_cases i <;> rfl
  have hv₂ : Function.update ![x, v₁] 1 v₂ = ![x, v₂] := by ext i; fin_cases i <;> rfl
  rwa [hv, hv₁, hv₂] at h

private lemma eval_snd_smul
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    (c : ℝ) (x v : Lp ℝ 1 (volume : Measure I)) :
    f ![x, c • v] = c * f ![x, v] := by
  have h := f.map_update_smul ![x, v] 1 c v
  have hcv : Function.update ![x, v] 1 (c • v) = ![x, c • v] := by ext i; fin_cases i <;> rfl
  have hv : Function.update ![x, v] 1 v = ![x, v] := by ext i; fin_cases i <;> rfl
  rwa [hcv, hv, smul_eq_mul] at h

private lemma eval_fst_sum
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → Lp ℝ 1 (volume : Measure I))
    (y : Lp ℝ 1 (volume : Measure I)) :
    f ![∑ i ∈ s, w i • x i, y] = ∑ i ∈ s, w i * f ![x i, y] := by
  let L : Lp ℝ 1 (volume : Measure I) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ f ![u, y]
      map_add' := fun u₁ u₂ ↦ eval_fst_add f u₁ u₂ y
      map_smul' := fun c u ↦ eval_fst_smul f c u y }
  change L (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i * L (x i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma eval_snd_sum
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : Lp ℝ 1 (volume : Measure I))
    (y : ι → Lp ℝ 1 (volume : Measure I)) :
    f ![x, ∑ j ∈ s, w j • y j] = ∑ j ∈ s, w j * f ![x, y j] := by
  let L : Lp ℝ 1 (volume : Measure I) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ f ![x, v]
      map_add' := fun v₁ v₂ ↦ eval_snd_add f x v₁ v₂
      map_smul' := fun c v ↦ eval_snd_smul f c x v }
  change L (∑ j ∈ s, w j • y j) = ∑ j ∈ s, w j * L (y j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma abs_bilinEval_le
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ)
    (c : RectPair →₀ ℝ) :
    |bilinEval f c| ≤ ‖f‖ * ‖rectMap c‖ := by
  let k : ℕ := c.support.card
  let e : Fin k ≃ c.support := (Finset.equivFin c.support).symm
  let F₁ : Fin k → Set I := fun i ↦ (e i).1.1.1
  let F₂ : Fin k → Set I := fun i ↦ (e i).1.1.2
  have hF₁ : ∀ i, MeasurableSet (F₁ i) := fun i ↦ (e i).1.2.1
  have hF₂ : ∀ i, MeasurableSet (F₂ i) := fun i ↦ (e i).1.2.2
  let α : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun s₁ s₂ ↦
    ∑ i : Fin k, if s₁ i ∧ s₂ i then c (e i).1 else 0
  have heval : bilinEval f c =
      ∑ s₁ : Fin k → Bool, ∑ s₂ : Fin k → Bool,
        α s₁ s₂ *
          f ![ind1 (measurableSet_boolAtom hF₁ s₁), ind1 (measurableSet_boolAtom hF₂ s₂)] := by
    rw [bilinEval, Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_coe_sort c.support, ← Equiv.sum_comp e]
    have hexpand : ∀ i : Fin k,
        c (e i).1 • f ![ind1 (hF₁ i), ind1 (hF₂ i)] =
          ∑ s₁ : Fin k → Bool, ∑ s₂ : Fin k → Bool,
            (if s₁ i ∧ s₂ i then c (e i).1 else 0) *
              f ![ind1 (measurableSet_boolAtom hF₁ s₁), ind1 (measurableSet_boolAtom hF₂ s₂)] := by
      intro i
      rw [smul_eq_mul]
      conv_lhs => rw [ind1_eq_sum_boolAtom hF₁ i, eval_fst_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      conv_lhs => rw [ind1_eq_sum_boolAtom hF₂ i, eval_snd_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      by_cases hs₁ : s₁ i <;> by_cases hs₂ : s₂ i <;> simp [hs₁, hs₂]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [← Finset.sum_mul]
  have hrect : rectMap c =
      ∑ s₁ : Fin k → Bool, ∑ s₂ : Fin k → Bool,
        α s₁ s₂ •
          ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂)) := by
    rw [rectMap, Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_coe_sort c.support, ← Equiv.sum_comp e]
    have hexpand : ∀ i : Fin k,
        c (e i).1 • ind1Prod ((hF₁ i).prod (hF₂ i)) =
          ∑ s₁ : Fin k → Bool, ∑ s₂ : Fin k → Bool,
            (if s₁ i ∧ s₂ i then c (e i).1 else 0) •
              ind1Prod ((measurableSet_boolAtom hF₁ s₁).prod (measurableSet_boolAtom hF₂ s₂)) := by
      intro i
      conv_lhs => rw [ind1Prod_eq_sum_boolAtom hF₁ hF₂ i i]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [smul_smul]
      by_cases hs₁ : s₁ i <;> by_cases hs₂ : s₂ i <;> simp [hs₁, hs₂]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [← Finset.sum_smul]
  rw [heval, hrect, norm_sum_boolAtom_prod hF₁ hF₂ α, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s₁ _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s₂ _ ↦ ?_)
  rw [abs_mul]
  have hbound : |f ![ind1 (measurableSet_boolAtom hF₁ s₁), ind1 (measurableSet_boolAtom hF₂ s₂)]| ≤
      ‖f‖ * (volume : Measure (I × I)).real (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂) := by
    have hle := f.le_opNorm ![ind1 (measurableSet_boolAtom hF₁ s₁),
      ind1 (measurableSet_boolAtom hF₂ s₂)]
    have hprod : (volume : Measure (I × I)).real (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂) =
        (volume : Measure I).real (boolAtom F₁ s₁) *
          (volume : Measure I).real (boolAtom F₂ s₂) := by
      rw [Measure.volume_eq_prod I I, measureReal_prod_prod]
    rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, norm_ind1, norm_ind1, ← hprod] at hle
    simpa only [mul_assoc] using hle
  calc |α s₁ s₂| *
        |f ![ind1 (measurableSet_boolAtom hF₁ s₁), ind1 (measurableSet_boolAtom hF₂ s₂)]|
      ≤ |α s₁ s₂| *
          (‖f‖ * (volume : Measure (I × I)).real (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂)) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = ‖f‖ *
          (|α s₁ s₂| * (volume : Measure (I × I)).real (boolAtom F₁ s₁ ×ˢ boolAtom F₂ s₂)) := by
        ring

private lemma ker_rectMap_le_ker_bilinEval
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ) :
    LinearMap.ker rectMap ≤ LinearMap.ker (bilinEval f) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have hle := abs_bilinEval_le f c
  rw [hc, norm_zero, mul_zero] at hle
  exact abs_nonpos_iff.mp hle

private lemma ind1Prod_in_topologicalClosure (U : Set (I × I)) (hU : MeasurableSet U) :
    ind1Prod hU ∈ (LinearMap.range rectMap).topologicalClosure := by
  let R := LinearMap.range rectMap
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    (C := fun U hU ↦ ind1Prod hU ∈ R.topologicalClosure) ?_ ?_ ?_ ?_ U hU
  · have h0 : ind1Prod MeasurableSet.empty = 0 := by
      rw [ind1Prod]; exact indicatorConstLp_empty
    rw [h0]; exact R.topologicalClosure.zero_mem
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.le_topologicalClosure R ?_
    exact ⟨Finsupp.single ⟨(A, B), hA, hB⟩ 1, rectMap_single_one ⟨(A, B), hA, hB⟩⟩
  · intro t ht hmem
    have huniv : ind1Prod MeasurableSet.univ ∈ R.topologicalClosure := by
      refine Submodule.le_topologicalClosure R ?_
      refine ⟨Finsupp.single ⟨(univ, univ), MeasurableSet.univ, MeasurableSet.univ⟩ 1, ?_⟩
      rw [rectMap_single_one, ind1Prod, ind1Prod]
      simp [univ_prod_univ]
    have hcomp : ind1Prod ht.compl = ind1Prod MeasurableSet.univ - ind1Prod ht := by
      refine Lp.ext ?_
      filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := ht.compl)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        Lp.coeFn_sub (ind1Prod MeasurableSet.univ) (ind1Prod ht),
        indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := ht)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with z hc hsub hu ht'
      rw [hsub, Pi.sub_apply]
      dsimp only [ind1Prod]
      rw [hc, hu, ht']
      by_cases hz : z ∈ t <;> simp [hz]
    rw [hcomp]
    exact R.topologicalClosure.sub_mem huniv hmem
  · intro g hdisj hgm ih
    let t : ℕ → Set (I × I) := fun N ↦ ⋃ i ∈ Finset.range N, g i
    have ht_meas : ∀ N, MeasurableSet (t N) := fun N ↦
      MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hgm i
    have ht_eq_sum : ∀ N, ind1Prod (ht_meas N) =
        ∑ i ∈ Finset.range N, ind1Prod (hgm i) := by
      intro N
      induction N with
      | zero =>
          have h0 : t 0 = ∅ := by simp [t]
          rw [Finset.range_zero, Finset.sum_empty]
          refine Lp.ext ?_
          filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := ht_meas 0)
            (hμs := measure_ne_top _ _) (c := (1 : ℝ)), Lp.coeFn_zero ℝ 1 volume] with z hz hz0
          dsimp only [ind1Prod]
          rw [hz, h0, indicator_empty, hz0, Pi.zero_apply]
      | succ n ihn =>
          have hstep : t (n + 1) = t n ∪ g n := by
            ext z
            simp only [t, mem_iUnion, Finset.mem_range, mem_union, exists_prop]
            constructor
            · rintro ⟨i, hi, hzi⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
              · exact Or.inl ⟨i, hlt, hzi⟩
              · exact Or.inr hzi
            · rintro (⟨i, hi, hzi⟩ | hzn)
              · exact ⟨i, Nat.lt_succ_of_lt hi, hzi⟩
              · exact ⟨n, Nat.lt_succ_self n, hzn⟩
          have hdisj_n : Disjoint (t n) (g n) := by
            rw [Set.disjoint_left]
            intro z hzt hzg
            simp only [t, mem_iUnion, Finset.mem_range] at hzt
            obtain ⟨i, hi, hzi⟩ := hzt
            exact Set.disjoint_left.mp (hdisj hi.ne) hzi hzg
          have hunion : ind1Prod (ht_meas (n + 1)) =
              ind1Prod ((ht_meas n).union (hgm n)) := by
            refine Lp.ext ?_
            filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := ht_meas (n + 1))
                (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := (ht_meas n).union (hgm n))
                (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with z h1 h2
            dsimp only [ind1Prod]
            rw [h1, h2, hstep]
          have hadd : ind1Prod ((ht_meas n).union (hgm n)) =
              ind1Prod (ht_meas n) + ind1Prod (hgm n) :=
            indicatorConstLp_disjoint_union (ht_meas n) (hgm n)
              (measure_ne_top _ _) (measure_ne_top _ _) hdisj_n (1 : ℝ)
          rw [hunion, hadd, ihn, Finset.sum_range_succ]
    have ht_mem : ∀ N, ind1Prod (ht_meas N) ∈ R.topologicalClosure := fun N ↦ by
      rw [ht_eq_sum N]
      exact R.topologicalClosure.sum_mem fun i _ ↦ ih i
    have ht_sub : ∀ N, t N ⊆ ⋃ i, g i := fun N z hz ↦ by
      simp only [t, mem_iUnion, Finset.mem_range] at hz ⊢
      obtain ⟨i, _, hi⟩ := hz
      exact ⟨i, hi⟩
    have hsymm_diff : ∀ N, symmDiff (t N) (⋃ i, g i) = (⋃ i, g i) \ t N := fun N ↦ by
      ext z
      simp only [mem_symmDiff, Set.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact absurd (ht_sub N h1) h2
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact Or.inr ⟨h1, h2⟩
    have ht_mono : Monotone t := by
      intro m n hmn z hz
      simp only [t, mem_iUnion, Finset.mem_range] at hz ⊢
      obtain ⟨i, hi, hzi⟩ := hz
      exact ⟨i, lt_of_lt_of_le hi hmn, hzi⟩
    have hvol_mono : Monotone fun N ↦ (volume : Measure (I × I)) (t N) :=
      fun _ _ hmn ↦ measure_mono (ht_mono hmn)
    have hiUnion_eq : (⋃ N, t N) = ⋃ i, g i := by
      ext z
      simp only [t, mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨N, i, _, hzi⟩; exact ⟨i, hzi⟩
      · rintro ⟨i, hzi⟩; exact ⟨i + 1, i, lt_add_one i, hzi⟩
    have hvol_sup : (⨆ N, (volume : Measure (I × I)) (t N)) =
        (volume : Measure (I × I)) (⋃ i, g i) := by
      rw [← ht_mono.measure_iUnion, hiUnion_eq]
    have htend_symm : Tendsto (fun N ↦ (volume : Measure (I × I)) (symmDiff (t N) (⋃ i, g i)))
        atTop (𝓝 0) := by
      have hsub_meas : ∀ N, (volume : Measure (I × I)) (symmDiff (t N) (⋃ i, g i)) =
          (volume : Measure (I × I)) (⋃ i, g i) - (volume : Measure (I × I)) (t N) := fun N ↦ by
        rw [hsymm_diff N, measure_sdiff (ht_sub N) (ht_meas N).nullMeasurableSet
          (measure_ne_top _ _)]
      simp_rw [hsub_meas]
      have htend_vol : Tendsto (fun N ↦ (volume : Measure (I × I)) (t N)) atTop
          (𝓝 ((volume : Measure (I × I)) (⋃ i, g i))) := by
        rw [← hvol_sup]
        exact tendsto_atTop_iSup hvol_mono
      have hsub_tend := ENNReal.Tendsto.sub tendsto_const_nhds htend_vol
        (Or.inl (measure_ne_top (volume : Measure (I × I)) (⋃ i, g i)))
      rwa [tsub_self] at hsub_tend
    have htend_lp : Tendsto (fun N ↦ ind1Prod (ht_meas N)) atTop
        (𝓝 (ind1Prod (MeasurableSet.iUnion hgm))) :=
      tendsto_indicatorConstLp_set ENNReal.one_ne_top htend_symm
    exact isClosed_closure.mem_of_tendsto htend_lp (Eventually.of_forall ht_mem)

private lemma denseRange_rectRange_subtypeL :
    DenseRange (LinearMap.range rectMap).subtypeL := by
  let R := LinearMap.range rectMap
  have hdense : ∀ z : Lp ℝ 1 (volume : Measure (I × I)), z ∈ R.topologicalClosure := by
    refine Lp.induction (E := ℝ) (p := 1) (μ := (volume : Measure (I × I)))
      ENNReal.one_ne_top (fun z ↦ z ∈ R.topologicalClosure) ?_ ?_ ?_
    · intro c U hU hμU
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hsmul : indicatorConstLp (1 : ℝ≥0∞) hU hμU.ne c = c • ind1Prod hU := by
        have hs := TauCeti.indicatorConstLp_smul (p := (1 : ℝ≥0∞)) hU hμU.ne c (1 : ℝ)
        rwa [smul_eq_mul, mul_one, ← ind1Prod] at hs
      rw [hsmul]
      exact R.topologicalClosure.smul_mem c (ind1Prod_in_topologicalClosure U hU)
    · intro f g hf hg _ hf_mem hg_mem
      exact R.topologicalClosure.add_mem hf_mem hg_mem
    · exact isClosed_closure
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_val,
    dense_iff_closure_eq]
  ext z
  simp only [mem_univ, iff_true]
  exact hdense z

/-- **Theorem 2.1 (`p = 1, q = ∞` surjectivity)**: every continuous bilinear `2`-functional on
`L^1[0, 1]` is represented by a kernel in `LpKernelSpace 1 ∞`. -/
theorem surjective_lpKernelSpaceInftyToBilinLI :
    Function.Surjective lpKernelSpaceInftyToBilinLI := by
  intro f
  let R := LinearMap.range rectMap
  let Φ_R_lin : R →ₗ[ℝ] ℝ :=
    (Submodule.liftQ (LinearMap.ker rectMap) (bilinEval f) (ker_rectMap_le_ker_bilinEval f)).comp
      (rectMap.quotKerEquivRange).symm.toLinearMap
  have hΦ_R_bound : ∀ z : R, ‖Φ_R_lin z‖ ≤ ‖f‖ * ‖z‖ := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := hz
    have hval : Φ_R_lin ⟨rectMap c, LinearMap.mem_range_self rectMap c⟩ = bilinEval f c := by
      dsimp only [Φ_R_lin, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hq : (rectMap.quotKerEquivRange).symm ⟨rectMap c, LinearMap.mem_range_self rectMap c⟩ =
          Submodule.Quotient.mk c := by
        apply rectMap.quotKerEquivRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [hq, Submodule.liftQ_apply]
    rw [hval, Real.norm_eq_abs]
    exact abs_bilinEval_le f c
  let Φ_R : R →L[ℝ] ℝ := Φ_R_lin.mkContinuous ‖f‖ hΦ_R_bound
  let Φ : StrongDual ℝ (Lp ℝ 1 (volume : Measure (I × I))) := Φ_R.extend R.subtypeL
  have hΦ_rect : ∀ (A : Set I) (hA : MeasurableSet A) (B : Set I) (hB : MeasurableSet B),
      Φ (ind1Prod (hA.prod hB)) = f ![ind1 hA, ind1 hB] := by
    intro A hA B hB
    let p : RectPair := ⟨(A, B), hA, hB⟩
    let z : R :=
      ⟨rectMap (Finsupp.single p 1), LinearMap.mem_range_self rectMap (Finsupp.single p 1)⟩
    have hz : R.subtypeL z = ind1Prod (hA.prod hB) := rectMap_single_one p
    rw [← hz, ContinuousLinearMap.extend_eq Φ_R denseRange_rectRange_subtypeL ⟨rfl⟩ z]
    dsimp only [Φ_R]
    rw [LinearMap.mkContinuous_apply]
    have hq : (rectMap.quotKerEquivRange).symm
        ⟨rectMap (Finsupp.single p 1), LinearMap.mem_range_self rectMap (Finsupp.single p 1)⟩ =
        Submodule.Quotient.mk (Finsupp.single p 1) := by
      apply rectMap.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    dsimp only [Φ_R_lin, LinearMap.comp_apply, LinearEquiv.coe_coe, z]
    rw [hq, Submodule.liftQ_apply, bilinEval_single_one]
  let g : Lp ℝ ∞ (volume : Measure (I × I)) :=
    (MeasureTheory.Lp.dualOneEquivSigmaFinite ℝ (volume : Measure (I × I))).symm Φ
  let θ : I × I → ℝ := g
  have hθ_meas : Measurable θ := (Lp.stronglyMeasurable g).measurable
  have hθ_mem : MemLp θ ∞ (volume : Measure (I × I)) := Lp.memLp g
  have hθ_infty : IsLpKernelInfty θ :=
    (isLpKernelInfty_iff_measurable_memLp θ).mpr ⟨hθ_meas, hθ_mem⟩
  have hθ : IsLpKernel 1 ∞ θ := hθ_infty.2
  let θ_sub : lpKernelSubmodule 1 ∞ := ⟨θ, (mem_lpKernelSubmodule_iff 1 ∞).mpr hθ⟩
  refine ⟨Submodule.Quotient.mk θ_sub, ?_⟩
  rw [lpKernelSpaceInftyToBilinLI_apply, lpKernelSpaceToBilinLI_mk]
  have h_rect_eval : ∀ (A : Set I) (hA : MeasurableSet A) (B : Set I) (hB : MeasurableSet B),
      lpKernelToBilin 1 ∞ θ hθ ![ind1 hA, ind1 hB] = f ![ind1 hA, ind1 hB] := by
    intro A hA B hB
    rw [← hΦ_rect A hA B hB]
    let C : ℝ := (eLpNorm θ ∞ (volume : Measure (I × I))).toReal
    have hθ_ae : ∀ᵐ z ∂(volume : Measure (I × I)), |θ z| ≤ C := by
      have hfin : eLpNorm θ ∞ (volume : Measure (I × I)) ≠ ∞ := hθ_mem.eLpNorm_lt_top.ne
      have hle : ∀ᵐ z ∂(volume : Measure (I × I)),
          ‖θ z‖ₑ ≤ eLpNorm θ ∞ (volume : Measure (I × I)) := by
        rw [eLpNorm_exponent_top hθ_mem.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
        exact ae_le_eLpNormEssSup
      filter_upwards [hle] with z hz
      have hr := ENNReal.toReal_mono hfin hz
      rwa [toReal_eNorm, Real.norm_eq_abs] at hr
    have hxy_int : Integrable (fun z : I × I ↦ ind1 hA z.1 * ind1 hB z.2) volume := by
      rw [Measure.volume_eq_prod I I]
      exact (memLp_one_iff_integrable.mp (Lp.memLp (ind1 hA))).mul_prod
        (memLp_one_iff_integrable.mp (Lp.memLp (ind1 hB)))
    have hint_prod : Integrable (fun z : I × I ↦ ind1 hA z.1 * ind1 hB z.2 * θ z) volume := by
      refine (hxy_int.norm.const_mul C).mono' ?_ ?_
      · exact (((Lp.stronglyMeasurable (ind1 hA)).comp_measurable measurable_fst).mul
          ((Lp.stronglyMeasurable (ind1 hB)).comp_measurable measurable_snd)).mul
          hθ_meas.stronglyMeasurable |>.aestronglyMeasurable
      · filter_upwards [hθ_ae] with z hz
        rw [Real.norm_eq_abs, abs_mul, mul_comm C, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    have hint_prod' : Integrable (fun z : I × I ↦ ind1 hA z.1 * ind1 hB z.2 * θ z)
        ((volume : Measure I).prod (volume : Measure I)) := by
      rwa [← Measure.volume_eq_prod I I]
    have hint_outer : ∀ z : I × I,
        ind1 hA z.1 * ind1 hB z.2 * θ z = θ z * (ind1 hA z.1 * ind1 hB z.2) :=
      fun z ↦ by ring
    have h12 : (ind1Prod (hA.prod hB) : I × I → ℝ) =ᵐ[volume]
        (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have hqmp₁ : QuasiMeasurePreserving Prod.fst (volume : Measure (I × I)) volume := by
      rw [Measure.volume_eq_prod I I]; exact Measure.quasiMeasurePreserving_fst
    have hqmp₂ : QuasiMeasurePreserving Prod.snd (volume : Measure (I × I)) volume := by
      rw [Measure.volume_eq_prod I I]; exact Measure.quasiMeasurePreserving_snd
    have hae_ind : (fun z : I × I ↦ θ z * (ind1 hA z.1 * ind1 hB z.2)) =ᵐ[volume]
        fun z : I × I ↦ θ z * ind1Prod (hA.prod hB) z := by
      filter_upwards [QuasiMeasurePreserving.ae_eq_comp hqmp₁
          (indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := hA) (hμs := measure_ne_top _ _)
            (c := (1 : ℝ))),
        QuasiMeasurePreserving.ae_eq_comp hqmp₂
          (indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := hB) (hμs := measure_ne_top _ _)
            (c := (1 : ℝ))),
        h12] with z h1 h2 h3
      simp only [Function.comp_apply] at h1 h2
      rw [h3]
      dsimp only [ind1]
      rw [h1, h2]
      by_cases hz₁ : z.1 ∈ A <;> by_cases hz₂ : z.2 ∈ B <;> simp [hz₁, hz₂]
    calc lpKernelToBilin 1 ∞ θ hθ ![ind1 hA, ind1 hB]
        = ∫ v : I, ind1 hB v * ∫ u : I, ind1 hA u * θ (u, v) :=
          lpKernelToBilin_eq_iterated_integral 1 ∞ θ hθ (ind1 hA) (ind1 hB)
      _ = ∫ v : I, ∫ u : I, ind1 hA u * ind1 hB v * θ (u, v) := by
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
      _ = ∫ z : I × I, ind1 hA z.1 * ind1 hB z.2 * θ z := by
          rw [Measure.volume_eq_prod I I]
          exact (integral_prod_symm _ hint_prod').symm
      _ = ∫ z : I × I, θ z * ind1Prod (hA.prod hB) z := by
          simp_rw [hint_outer]
          exact integral_congr_ae hae_ind
      _ = Φ (ind1Prod (hA.prod hB)) :=
          Lp.integral_dualOneEquivSigmaFinite_symm_mul Φ (ind1Prod (hA.prod hB))
  have h_left_ind : ∀ (A : Set I) (hA : MeasurableSet A) (y : Lp ℝ 1 (volume : Measure I)),
      lpKernelToBilin 1 ∞ θ hθ ![ind1 hA, y] = f ![ind1 hA, y] := by
    intro A hA
    refine Lp.induction (E := ℝ) (p := 1) (μ := (volume : Measure I)) ENNReal.one_ne_top
      (fun y ↦ lpKernelToBilin 1 ∞ θ hθ ![ind1 hA, y] = f ![ind1 hA, y]) ?_ ?_ ?_
    · intro c B hB hμB
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hsmul : indicatorConstLp (1 : ℝ≥0∞) hB hμB.ne c = c • ind1 hB := by
        simpa [ind1, smul_eq_mul, mul_one] using
          TauCeti.indicatorConstLp_smul (p := (1 : ℝ≥0∞)) hB hμB.ne c (1 : ℝ)
      rw [hsmul, eval_snd_smul, eval_snd_smul, h_rect_eval A hA B hB]
    · intro g₁ g₂ hg₁ hg₂ _ h1 h2
      rw [eval_snd_add, eval_snd_add, h1, h2]
    · have hc_arg : Continuous (fun y : Lp ℝ 1 (volume : Measure I) ↦ ![ind1 hA, y]) :=
        continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_id
      exact isClosed_eq ((lpKernelToBilin 1 ∞ θ hθ).cont.comp hc_arg) (f.cont.comp hc_arg)
  have h_all : ∀ (x y : Lp ℝ 1 (volume : Measure I)),
      lpKernelToBilin 1 ∞ θ hθ ![x, y] = f ![x, y] := by
    intro x y
    revert x
    refine Lp.induction (E := ℝ) (p := 1) (μ := (volume : Measure I)) ENNReal.one_ne_top
      (fun x ↦ lpKernelToBilin 1 ∞ θ hθ ![x, y] = f ![x, y]) ?_ ?_ ?_
    · intro c A hA hμA
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hsmul : indicatorConstLp (1 : ℝ≥0∞) hA hμA.ne c = c • ind1 hA := by
        simpa [ind1, smul_eq_mul, mul_one] using
          TauCeti.indicatorConstLp_smul (p := (1 : ℝ≥0∞)) hA hμA.ne c (1 : ℝ)
      rw [hsmul, eval_fst_smul, eval_fst_smul, h_left_ind A hA y]
    · intro g₁ g₂ hg₁ hg₂ _ h1 h2
      rw [eval_fst_add, eval_fst_add, h1, h2]
    · have hc_arg : Continuous (fun x : Lp ℝ 1 (volume : Measure I) ↦ ![x, y]) :=
        continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_id
          · exact continuous_const
      exact isClosed_eq ((lpKernelToBilin 1 ∞ θ hθ).cont.comp hc_arg) (f.cont.comp hc_arg)
  ext x
  have hcons : (![x 0, x 1] : Fin 2 → Lp ℝ 1 (volume : Measure I)) = x := by
    ext i; fin_cases i <;> rfl
  rw [← hcons]
  exact h_all (x 0) (x 1)

/-- **Theorem 2.1 (`p = 1, q = ∞` isometric equivalence)**: the integral-kernel space
`Y_{[0,1] \times [0,1]}^\infty` (`LpKernelSpace 1 ∞`) is isometrically linearly isomorphic to
the `(2, 1)`-dual space of `(L^1[0, 1], ‖·‖_1)` (`main.tex`, line 266). -/
def lpKernelSpaceInftyEquivBilin :
    LpKernelSpace 1 ∞ ≃ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ 1 (volume : Measure I)) ℝ :=
  LinearIsometryEquiv.ofSurjective lpKernelSpaceInftyToBilinLI
    surjective_lpKernelSpaceInftyToBilinLI

@[simp, grind =]
theorem lpKernelSpaceInftyEquivBilin_apply (ζ : LpKernelSpace 1 ∞) :
    lpKernelSpaceInftyEquivBilin ζ = lpKernelSpaceInftyToBilinLI ζ := by
  unfold lpKernelSpaceInftyEquivBilin
  exact congrFun (LinearIsometryEquiv.coe_ofSurjective lpKernelSpaceInftyToBilinLI
    surjective_lpKernelSpaceInftyToBilinLI) ζ

end L1Surjectivity

end Papers.arxiv_2106_04394

end
