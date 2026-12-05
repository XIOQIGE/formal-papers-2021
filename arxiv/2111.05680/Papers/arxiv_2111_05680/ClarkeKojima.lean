module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2111_05680.KojimaLinearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Bouligand and Clarke Generalized Jacobians of the Kojima Map (`lem:Snsing`)

Formalizes exact descriptions of `bouligandJacobian P.kojimaMap z*` and
`clarkeJacobian P.kojimaMap z*`, and proves Lemma `\label{lem:Snsing}`
(`HasPropertyA \implies HasMaximalRankClarkeJacobian`) from Section 4 of Dai and Zhang (2021,
`arXiv:2111.05680v1`).

## Main declarations

- `w_ne_zero_of_differentiableAt_kojimaMap`, `xi_ne_zero_of_differentiableAt_kojimaMap`:
  nonvanishing of inequality coordinates at differentiability points of `P.kojimaMap`.
- `bouligandJacobian_kojimaMap_eq`: exact Bouligand generalized Jacobian.
- `clarkeJacobian_kojimaMap_eq`: exact Clarke generalized Jacobian.
- `hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA`: `(a) \implies (b)` of `\label{th:sR}`.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. Differentiability Points and Bouligand Generalized Jacobian (`eq:SgJ`) -/

section BouligandFormula

/-- At any point `z` where `P.kojimaMap` is Fréchet differentiable, every upper inequality
coordinate `z.1.2.2 i` is nonzero. -/
theorem w_ne_zero_of_differentiableAt_kojimaMap {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {z : PrimalDual X Y ιH ιG ιh ιg} (hd : DifferentiableAt ℝ P.kojimaMap z) (i : ιG) :
    z.1.2.2 i ≠ 0 := by
  classical
  intro hz0
  let e : PrimalDual X Y ιH ιG ιh ιg :=
    ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) (Pi.single i (1 : ℝ)) 0
  let π : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (ιH → ℝ) (ιG → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ X ((ιH → ℝ) × (ιG → ℝ))).comp
          (ContinuousLinearMap.fst ℝ _ _)))
  let line : ℝ → PrimalDual X Y ιH ιG ιh ιg := fun t ↦ z + t • e
  have hline : DifferentiableAt ℝ line 0 :=
    (differentiableAt_const z).add (differentiableAt_id.smul_const e)
  have hd_line : DifferentiableAt ℝ P.kojimaMap (line 0) := by
    simpa [line] using hd
  have hφ : DifferentiableAt ℝ (π ∘ P.kojimaMap ∘ line) 0 :=
    (π.differentiableAt.comp _ hd_line).comp 0 hline
  have hd0 := hφ.hasDerivAt
  have hval : ∀ t : ℝ, (π ∘ P.kojimaMap ∘ line) t = P.upperIneq i z.1.1 - min 0 t := fun t ↦ by
    rw [Function.comp_apply]; dsimp only [π, line, e]; rw [ineqPad_def]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      P.kojimaMap_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, negPart_apply]
    simp [hz0]
  have hpos : HasDerivWithinAt (π ∘ P.kojimaMap ∘ line) 0 (Ici (0 : ℝ)) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (P.upperIneq i z.1.1)).hasDerivWithinAt).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) ?_
    · rw [hval t, min_eq_left ht, sub_zero]
    · rw [hval 0, min_self, sub_zero]
  have hneg : HasDerivWithinAt (π ∘ P.kojimaMap ∘ line) (-1) (Iic (0 : ℝ)) 0 := by
    have hconst := (hasDerivAt_const (0 : ℝ) (P.upperIneq i z.1.1)).sub (hasDerivAt_id (0 : ℝ))
    rw [zero_sub] at hconst
    refine hconst.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) ?_
    · rw [hval t, min_eq_right ht]; rfl
    · rw [hval 0, min_self, sub_zero]; simp
  have h1 : deriv (π ∘ P.kojimaMap ∘ line) 0 = 0 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd0.hasDerivWithinAt hpos
  have h2 : deriv (π ∘ P.kojimaMap ∘ line) 0 = -1 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd0.hasDerivWithinAt hneg
  linarith

/-- At any point `z` where `P.kojimaMap` is Fréchet differentiable, every lower inequality
coordinate `z.2.2.2 j` is nonzero. -/
theorem xi_ne_zero_of_differentiableAt_kojimaMap {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {z : PrimalDual X Y ιH ιG ιh ιg} (hd : DifferentiableAt ℝ P.kojimaMap z) (j : ιg) :
    z.2.2.2 j ≠ 0 := by
  classical
  intro hz0
  let e : PrimalDual X Y ιH ιG ιh ιg :=
    ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) 0 (Pi.single j (1 : ℝ))
  let π : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      ((ContinuousLinearMap.snd ℝ (ιh → ℝ) (ιg → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ Y ((ιh → ℝ) × (ιg → ℝ))).comp
          (ContinuousLinearMap.snd ℝ _ _)))
  let line : ℝ → PrimalDual X Y ιH ιG ιh ιg := fun t ↦ z + t • e
  have hline : DifferentiableAt ℝ line 0 :=
    (differentiableAt_const z).add (differentiableAt_id.smul_const e)
  have hd_line : DifferentiableAt ℝ P.kojimaMap (line 0) := by
    simpa [line] using hd
  have hφ : DifferentiableAt ℝ (π ∘ P.kojimaMap ∘ line) 0 :=
    (π.differentiableAt.comp _ hd_line).comp 0 hline
  have hd0 := hφ.hasDerivAt
  have hval : ∀ t : ℝ, (π ∘ P.kojimaMap ∘ line) t = -P.lowerIneq j z.1.1 z.2.1 + min 0 t :=
    fun t ↦ by
      rw [Function.comp_apply]; dsimp only [π, line, e]; rw [ineqPad_def]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, P.kojimaMap_def,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, negPart_apply]
      simp [hz0]
  have hpos : HasDerivWithinAt (π ∘ P.kojimaMap ∘ line) 0 (Ici (0 : ℝ)) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (-P.lowerIneq j z.1.1 z.2.1)).hasDerivWithinAt)
        |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) ?_
    · rw [hval t, min_eq_left ht, add_zero]
    · rw [hval 0, min_self, add_zero]
  have hneg : HasDerivWithinAt (π ∘ P.kojimaMap ∘ line) 1 (Iic (0 : ℝ)) 0 := by
    have hconst := (hasDerivAt_const (0 : ℝ) (-P.lowerIneq j z.1.1 z.2.1)).add
      (hasDerivAt_id (0 : ℝ))
    rw [zero_add] at hconst
    refine hconst.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) ?_
    · rw [hval t, min_eq_right ht]; rfl
    · rw [hval 0, min_self, add_zero]; simp
  have h1 : deriv (π ∘ P.kojimaMap ∘ line) 0 = 0 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd0.hasDerivWithinAt hpos
  have h2 : deriv (π ∘ P.kojimaMap ∘ line) 0 = 1 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd0.hasDerivWithinAt hneg
  linarith

/-- **Exact Bouligand generalized Jacobian** of `P.kojimaMap` at
`zStar = ((xStar, uStar, vStar + G(xStar)), (yStar, μStar, lamStar + g(xStar, yStar)))` under
`$C^2$` regularity, `HasUpperKKT`, and `HasLowerJUC`. -/
theorem bouligandJacobian_kojimaMap_eq {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg] [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hkkt : P.HasUpperKKT xStar uStar vStar yStar μStar lamStar)
    (hlow : P.HasLowerJUC xStar yStar μStar lamStar) :
    let wStar := vStar + fun i ↦ P.upperIneq i xStar
    let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
    let zStar : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
    let β := Finset.univ.filter fun i : ιG ↦ P.upperIneq i xStar = 0
    let β_pos := Finset.univ.filter fun i : ιG ↦ i ∈ β ∧ 0 < vStar i
    let α := P.lowerActiveFinset xStar yStar
    VariationalAnalysis.bouligandJacobian P.kojimaMap zStar =
      {L | ∃ S : Finset ιG, β_pos ⊆ S ∧ S ⊆ β ∧
        L = P.kojimaLinear α xStar uStar vStar yStar μStar lamStar
          (fun i ↦ if i ∈ S then 1 else 0)} := by
  intro wStar ξStar zStar β β_pos α
  have hw_pos : ∀ i ∈ β_pos, 0 < wStar i := fun i hi ↦ by
    obtain ⟨hiβ, hv⟩ := (Finset.mem_filter.1 hi).2
    simpa [wStar, (Finset.mem_filter.1 hiβ).2] using hv
  have hw_neg : ∀ i ∉ β, wStar i < 0 := fun i hi ↦ by
    have hi' : P.upperIneq i xStar ≠ 0 := fun h ↦
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    have hv0 : vStar i = 0 := (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right hi'
    have hlt : P.upperIneq i xStar < 0 := lt_of_le_of_ne (hkkt.1.2 i) hi'
    simpa [wStar, hv0] using hlt
  have hξ_pos : ∀ j ∈ α, 0 < ξStar j := fun j hj ↦ by
    have hj' : P.lowerIneq j xStar yStar = 0 :=
      P.mem_lowerActive_iff.1 (P.mem_lowerActiveFinset_iff.1 hj)
    simpa [ξStar, hj'] using hlow.2.2.1 j
  have hξ_neg : ∀ j ∉ α, ξStar j < 0 := fun j hj ↦ by
    have hj' : j ∉ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.not.1 hj
    have hl0 : lamStar j = 0 := (mul_eq_zero.1 (hlow.1.2.2.1 j)).resolve_right hj'
    have hlt : P.lowerIneq j xStar yStar < 0 := lt_of_le_of_ne (hlow.1.1.2 j) hj'
    simpa [ξStar, hl0] using hlt
  have hmask_v : ∀ S : Finset ιG, β_pos ⊆ S → S ⊆ β →
      (fun i ↦ if i ∈ S then wStar i else 0) = vStar := fun S hsub1 hsub2 ↦ funext fun i ↦ by
    by_cases hiS : i ∈ S
    · have hiβ : P.upperIneq i xStar = 0 := (Finset.mem_filter.1 (hsub2 hiS)).2
      simp [hiS, wStar, hiβ]
    · have hi_np : i ∉ β_pos := fun h ↦ hiS (hsub1 h)
      by_cases hiβ : i ∈ β
      · have hle : ¬ 0 < vStar i := fun hv ↦
          hi_np (Finset.mem_filter.2 ⟨Finset.mem_univ i, hiβ, hv⟩)
        have hv0 : vStar i = 0 := le_antisymm (not_lt.1 hle) (hkkt.2.1 i)
        simp [hiS, hv0]
      · have hi' : P.upperIneq i xStar ≠ 0 := fun h ↦
          hiβ (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        have hv0 : vStar i = 0 := (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right hi'
        simp [hiS, hv0]
  have hmask_lam : (fun j ↦ if j ∈ α then ξStar j else 0) = lamStar := funext fun j ↦ by
    by_cases hj : j ∈ α
    · have hj' : P.lowerIneq j xStar yStar = 0 :=
        P.mem_lowerActive_iff.1 (P.mem_lowerActiveFinset_iff.1 hj)
      simp [hj, ξStar, hj']
    · have hj' : j ∉ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.not.1 hj
      have hl0 : lamStar j = 0 := (mul_eq_zero.1 (hlow.1.2.2.1 j)).resolve_right hj'
      simp [hj, hl0]
  refine subset_antisymm ?_ ?_
  · rintro M ⟨z, hz_tend, hz_diff, hfd_tend⟩
    let px : PrimalDual X Y ιH ιG ιh ιg → X := fun w ↦ w.1.1
    let py : PrimalDual X Y ιH ιG ιh ιg → Y := fun w ↦ w.2.1
    have hpx_t : Tendsto (fun k ↦ (px (z k), py (z k))) atTop (𝓝 (xStar, yStar)) :=
      ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hz_tend).prodMk_nhds
        ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hz_tend)
    have hcd_ev : ∀ᶠ k in atTop,
        ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (px (z k), py (z k)) ∧
        (∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2)
          (px (z k), py (z k))) ∧
        (∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2)
          (px (z k), py (z k))) ∧
        (∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) (px (z k))) ∧
        (∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) (px (z k))) :=
      (hpx_t.eventually ((hobj.eventually (by simp)).and
        ((Filter.eventually_all.2 fun i ↦ (hlowerEq i).eventually (by simp)).and
          (Filter.eventually_all.2 fun j ↦ (hlowerIneq j).eventually (by simp))))).and
      (((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hz_tend).eventually
        ((Filter.eventually_all.2 fun j ↦ (hupperEq j).eventually (by simp)).and
          (Filter.eventually_all.2 fun i ↦ (hupperIneq i).eventually (by simp)))) |>.mono
        fun _ ⟨⟨a, b, c⟩, d, e⟩ ↦ ⟨a, b, c, d, e⟩
    have hw_ev : ∀ᶠ k in atTop,
        (∀ i ∈ β_pos, 0 < (z k).1.2.2 i) ∧ (∀ i ∉ β, (z k).1.2.2 i < 0) ∧
        (∀ j ∈ α, 0 < (z k).2.2.2 j) ∧ (∀ j ∉ α, (z k).2.2.2 j < 0) :=
      (Filter.eventually_all.2 fun i ↦ by
        by_cases hi : i ∈ β_pos
        · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
            continuous_fst))).continuousAt.tendsto.comp hz_tend).eventually
            (Ioi_mem_nhds (hw_pos i hi))).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ absurd h hi).and
      ((Filter.eventually_all.2 fun i ↦ by
        by_cases hi : i ∈ β
        · exact Eventually.of_forall fun _ h ↦ absurd hi h
        · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
            continuous_fst))).continuousAt.tendsto.comp hz_tend).eventually
            (Iio_mem_nhds (hw_neg i hi))).mono fun _ h _ ↦ h).and
      ((Filter.eventually_all.2 fun j ↦ by
        by_cases hj : j ∈ α
        · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
            continuous_snd))).continuousAt.tendsto.comp hz_tend).eventually
            (Ioi_mem_nhds (hξ_pos j hj))).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
      (Filter.eventually_all.2 fun j ↦ by
        by_cases hj : j ∈ α
        · exact Eventually.of_forall fun _ h ↦ absurd hj h
        · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
            continuous_snd))).continuousAt.tendsto.comp hz_tend).eventually
            (Iio_mem_nhds (hξ_neg j hj))).mono fun _ h _ ↦ h)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hcd_ev.and hw_ev)
    let Sk : ℕ → Finset ιG := fun k ↦ Finset.univ.filter fun i : ιG ↦ 0 < (z (k + N)).1.2.2 i
    obtain ⟨S, hS_inf⟩ := Finite.exists_infinite_fiber Sk
    have hS_freq : ∃ᶠ k in atTop, Sk k = S :=
      Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hS_inf)
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hS_freq
    have hN0 := hN (φ 0 + N) (Nat.le_add_left N (φ 0))
    have hS_sub1 : β_pos ⊆ S := fun i hi ↦ by
      rw [← hφ_eq 0, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hN0.2.1 i hi⟩
    have hS_sub2 : S ⊆ β := fun i hi ↦ by
      by_contra hiβ
      rw [← hφ_eq 0, Finset.mem_filter] at hi
      linarith [hN0.2.2.1 i hiβ]
    have hfd_eq : ∀ m : ℕ,
        fderiv ℝ P.kojimaMap (z (φ m + N)) = fderiv ℝ (P.kojimaSmooth S α) (z (φ m + N)) :=
      fun m ↦ by
        have hNm := hN (φ m + N) (Nat.le_add_left N (φ m))
        have hw_nhds : ∀ᶠ w in 𝓝 (z (φ m + N)),
            (∀ i ∈ S, 0 ≤ w.1.2.2 i) ∧ (∀ i ∉ S, w.1.2.2 i ≤ 0) :=
          (Filter.eventually_all.2 fun i ↦ by
            by_cases hi : i ∈ S
            · have hi' : 0 < (z (φ m + N)).1.2.2 i := by
                have := hφ_eq m; rw [← this, Finset.mem_filter] at hi; exact hi.2
              exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
                continuous_fst))).continuousAt.tendsto).eventually (Ioi_mem_nhds hi')).mono
                fun _ h _ ↦ h.le
            · exact Eventually.of_forall fun _ h ↦ absurd h hi).and
          (Filter.eventually_all.2 fun i ↦ by
            by_cases hi : i ∈ S
            · exact Eventually.of_forall fun _ h ↦ absurd hi h
            · have hne : (z (φ m + N)).1.2.2 i ≠ 0 :=
                w_ne_zero_of_differentiableAt_kojimaMap P (hz_diff (φ m + N)) i
              have hlt : (z (φ m + N)).1.2.2 i < 0 := lt_of_le_of_ne (not_lt.1 fun h ↦
                hi (hφ_eq m ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) hne
              exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
                continuous_fst))).continuousAt.tendsto).eventually (Iio_mem_nhds hlt)).mono
                fun _ h _ ↦ h.le)
        have hξ_nhds : ∀ᶠ w in 𝓝 (z (φ m + N)),
            (∀ j ∈ α, 0 ≤ w.2.2.2 j) ∧ (∀ j ∉ α, w.2.2.2 j ≤ 0) :=
          (Filter.eventually_all.2 fun j ↦ by
            by_cases hj : j ∈ α
            · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
                continuous_snd))).continuousAt.tendsto).eventually
                (Ioi_mem_nhds (hNm.2.2.2.1 j hj))).mono fun _ h _ ↦ h.le
            · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
          (Filter.eventually_all.2 fun j ↦ by
            by_cases hj : j ∈ α
            · exact Eventually.of_forall fun _ h ↦ absurd hj h
            · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
                continuous_snd))).continuousAt.tendsto).eventually
                (Iio_mem_nhds (hNm.2.2.2.2 j hj))).mono fun _ h _ ↦ h.le)
        exact Filter.EventuallyEq.fderiv_eq (by
          filter_upwards [hw_nhds, hξ_nhds] with w hw hξ
          exact P.kojimaMap_eq_kojimaSmooth S α hw hξ)
    have hsm_cont : ContinuousAt (fderiv ℝ (P.kojimaSmooth S α)) zStar :=
      ((contDiffAt_kojimaSmooth P S α hobj hlowerEq hlowerIneq hupperEq hupperIneq).fderiv_right
        (m := 0) le_rfl).continuousAt
    have hsm_tend : Tendsto (fun m ↦ fderiv ℝ (P.kojimaSmooth S α) (z (φ m + N))) atTop
        (𝓝 (fderiv ℝ (P.kojimaSmooth S α) zStar)) :=
      hsm_cont.tendsto.comp ((hz_tend.comp (tendsto_add_atTop_nat N)).comp hφ_mono.tendsto_atTop)
    have hM_tend : Tendsto (fun m ↦ fderiv ℝ (P.kojimaSmooth S α) (z (φ m + N))) atTop (𝓝 M) :=
      ((hfd_tend.comp (tendsto_add_atTop_nat N)).comp hφ_mono.tendsto_atTop).congr hfd_eq
    have hM_eq := tendsto_nhds_unique hM_tend hsm_tend
    have hsm_fd := (hasFDerivAt_kojimaSmooth P S α (z := zStar)
      hobj hlowerEq hlowerIneq hupperEq hupperIneq).fderiv
    rw [hmask_v S hS_sub1 hS_sub2, hmask_lam] at hsm_fd
    exact ⟨S, hS_sub1, hS_sub2, hM_eq.trans hsm_fd⟩
  · rintro _ ⟨S, hS_sub1, hS_sub2, rfl⟩
    let u : ℕ → PrimalDual X Y ιH ιG ιh ιg := fun k ↦
      ((xStar, uStar, fun i ↦ wStar i + if i ∈ S then ((k : ℝ) + 1)⁻¹ else -((k : ℝ) + 1)⁻¹),
       (yStar, μStar, ξStar))
    have hu_tend : Tendsto u atTop (𝓝 zStar) := by
      have hw_t : Tendsto (fun k : ℕ ↦ fun i : ιG ↦
          wStar i + if i ∈ S then ((k : ℝ) + 1)⁻¹ else -((k : ℝ) + 1)⁻¹) atTop (𝓝 wStar) := by
        rw [tendsto_pi_nhds]; intro i
        have h0 : Tendsto (fun k : ℕ ↦ if i ∈ S then ((k : ℝ) + 1)⁻¹ else -((k : ℝ) + 1)⁻¹)
            atTop (𝓝 0) := by
          have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]; exact ht
          · simp only [hi, ↓reduceIte]; simpa using ht.neg
        simpa using tendsto_const_nhds.add h0
      exact (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds hw_t)).prodMk_nhds tendsto_const_nhds
    have hu_ev : ∀ k : ℕ, P.kojimaMap =ᶠ[𝓝 (u k)] P.kojimaSmooth S α := fun k ↦ by
      have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hw_k : (∀ i ∈ S, 0 < (u k).1.2.2 i) ∧ (∀ i ∉ S, (u k).1.2.2 i < 0) := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have hw0 : 0 ≤ wStar i := by
            by_cases hiβ : i ∈ β
            · have hiβ' : P.upperIneq i xStar = 0 := (Finset.mem_filter.1 hiβ).2
              simpa [wStar, hiβ'] using hkkt.2.1 i
            · exact absurd (hS_sub2 hi) hiβ
          dsimp [u]; simp only [hi, ↓reduceIte]; linarith
        · have hw0 : wStar i ≤ 0 := by
            by_cases hiβ : i ∈ β
            · have hi_np : i ∉ β_pos := fun h ↦ hi (hS_sub1 h)
              have hle : ¬ 0 < vStar i := fun hv ↦
                hi_np (Finset.mem_filter.2 ⟨Finset.mem_univ i, hiβ, hv⟩)
              have hv0 : vStar i = 0 := le_antisymm (not_lt.1 hle) (hkkt.2.1 i)
              simp [wStar, hv0, (Finset.mem_filter.1 hiβ).2]
            · exact (hw_neg i hiβ).le
          dsimp [u]; simp only [hi, ↓reduceIte]; linarith
      have hw_nhds : ∀ᶠ w in 𝓝 (u k), (∀ i ∈ S, 0 ≤ w.1.2.2 i) ∧ (∀ i ∉ S, w.1.2.2 i ≤ 0) :=
        (Filter.eventually_all.2 fun i ↦ by
          by_cases hi : i ∈ S
          · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
              continuous_fst))).continuousAt.tendsto).eventually (Ioi_mem_nhds (hw_k.1 i hi))).mono
              fun _ h _ ↦ h.le
          · exact Eventually.of_forall fun _ h ↦ absurd h hi).and
        (Filter.eventually_all.2 fun i ↦ by
          by_cases hi : i ∈ S
          · exact Eventually.of_forall fun _ h ↦ absurd hi h
          · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
              continuous_fst))).continuousAt.tendsto).eventually (Iio_mem_nhds (hw_k.2 i hi))).mono
              fun _ h _ ↦ h.le)
      have hξ_nhds : ∀ᶠ w in 𝓝 (u k), (∀ j ∈ α, 0 ≤ w.2.2.2 j) ∧ (∀ j ∉ α, w.2.2.2 j ≤ 0) :=
        (Filter.eventually_all.2 fun j ↦ by
          by_cases hj : j ∈ α
          · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
              continuous_snd))).continuousAt.tendsto).eventually (Ioi_mem_nhds (hξ_pos j hj))).mono
              fun _ h _ ↦ h.le
          · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
        (Filter.eventually_all.2 fun j ↦ by
          by_cases hj : j ∈ α
          · exact Eventually.of_forall fun _ h ↦ absurd hj h
          · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
              continuous_snd))).continuousAt.tendsto).eventually (Iio_mem_nhds (hξ_neg j hj))).mono
              fun _ h _ ↦ h.le)
      filter_upwards [hw_nhds, hξ_nhds] with w hw hξ
      exact P.kojimaMap_eq_kojimaSmooth S α hw hξ
    have hu_diff : ∀ k : ℕ, DifferentiableAt ℝ P.kojimaMap (u k) := fun k ↦
      ((contDiffAt_kojimaSmooth P S α (z := u k) hobj hlowerEq hlowerIneq hupperEq
        hupperIneq).differentiableAt one_ne_zero).congr_of_eventuallyEq (hu_ev k)
    have hsm_cont : ContinuousAt (fderiv ℝ (P.kojimaSmooth S α)) zStar :=
      ((contDiffAt_kojimaSmooth P S α hobj hlowerEq hlowerIneq hupperEq hupperIneq).fderiv_right
        (m := 0) le_rfl).continuousAt
    have hsm_fd := (hasFDerivAt_kojimaSmooth P S α (z := zStar)
      hobj hlowerEq hlowerIneq hupperEq hupperIneq).fderiv
    rw [hmask_v S hS_sub1 hS_sub2, hmask_lam] at hsm_fd
    refine ⟨u, hu_tend, hu_diff, ?_⟩
    rw [← hsm_fd]
    exact (hsm_cont.tendsto.comp hu_tend).congr fun k ↦ (hu_ev k).fderiv_eq.symm

end BouligandFormula

/-! ### 2. Clarke Generalized Jacobian Formula (`SV`) and `lem:Snsing` -/

section ClarkeFormula

private lemma weightBox_eq_convexHull_vertices {ιG : Type*} [DecidableEq ιG]
    (T : Finset ιG) :
    ∀ (A : Finset ιG), Disjoint A T →
      {wgt : ιG → ℝ | (∀ i ∈ A, wgt i = 1) ∧ (∀ i ∉ A ∪ T, wgt i = 0) ∧
        (∀ i : ιG, wgt i ∈ Icc 0 1)} =
      convexHull ℝ {f : ιG → ℝ | ∃ S : Finset ιG, A ⊆ S ∧ S ⊆ A ∪ T ∧
        f = fun i ↦ if i ∈ S then (1 : ℝ) else 0} := by
  induction T using Finset.induction_on with
  | empty =>
    intro A _
    have hbox : {wgt : ιG → ℝ | (∀ i ∈ A, wgt i = 1) ∧ (∀ i ∉ A ∪ ∅, wgt i = 0) ∧
        (∀ i : ιG, wgt i ∈ Icc 0 1)} = {fun i ↦ if i ∈ A then (1 : ℝ) else 0} := by
      ext wgt; simp only [Finset.union_empty, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h0, -⟩; ext i
        by_cases hi : i ∈ A <;> [simp [hi, h1 i hi]; simp [hi, h0 i hi]]
      · intro heq; subst heq; refine ⟨fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi],
          fun i ↦ by dsimp; split_ifs <;> norm_num⟩
    have hvert : {f : ιG → ℝ | ∃ S : Finset ιG, A ⊆ S ∧ S ⊆ A ∪ ∅ ∧
        f = fun i ↦ if i ∈ S then (1 : ℝ) else 0} = {fun i ↦ if i ∈ A then (1 : ℝ) else 0} := by
      ext f; simp only [Finset.union_empty, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨S, h1, h2, rfl⟩; rw [Finset.Subset.antisymm h2 h1]
      · intro rfl; exact ⟨A, Subset.rfl, Subset.rfl, rfl⟩
    rw [hbox, hvert, convexHull_singleton]
  | @insert a T ha ih =>
    intro A hdisj
    have haA : a ∉ A := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self a T)
    have hdisjT : Disjoint A T := hdisj.mono_right (Finset.subset_insert a T)
    have hdisjAT : Disjoint (insert a A) T := Finset.disjoint_insert_left.2 ⟨ha, hdisjT⟩
    let V := {f : ιG → ℝ | ∃ S : Finset ιG, A ⊆ S ∧ S ⊆ A ∪ insert a T ∧
      f = fun i ↦ if i ∈ S then (1 : ℝ) else 0}
    refine subset_antisymm ?_ ?_
    · intro wgt ⟨hA, hOut, hIcc⟩
      let t := wgt a
      have ht : t ∈ Icc (0 : ℝ) 1 := hIcc a
      let w0 : ιG → ℝ := fun i ↦ if i = a then 0 else wgt i
      let w1 : ιG → ℝ := fun i ↦ if i = a then 1 else wgt i
      have hw0_in : w0 ∈ {w : ιG → ℝ | (∀ i ∈ A, w i = 1) ∧ (∀ i ∉ A ∪ T, w i = 0) ∧
          (∀ i : ιG, w i ∈ Icc 0 1)} := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
        · have hne : i ≠ a := fun h ↦ haA (h ▸ hi)
          simp [w0, hne, hA i hi]
        · by_cases hia : i = a
          · simp [w0, hia]
          · simp only [w0, hia, ↓reduceIte]
            exact hOut i (fun h ↦ hi (by
              rcases Finset.mem_union.1 h with h' | h'
              · exact Finset.mem_union_left _ h'
              · exact Finset.mem_union_right _
                  ((Finset.mem_insert.1 h').resolve_left hia)))
        · by_cases hia : i = a <;> [simp [w0, hia]; simpa [w0, hia] using hIcc i]
      have hw1_in : w1 ∈ {w : ιG → ℝ | (∀ i ∈ insert a A, w i = 1) ∧
          (∀ i ∉ insert a A ∪ T, w i = 0) ∧ (∀ i : ιG, w i ∈ Icc 0 1)} := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hiA
          · simp [w1]
          · by_cases hia : i = a <;> simp [w1, hia, hA i hiA]
        · have hia : i ≠ a := fun h ↦ hi (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self a A))
          simp only [w1, hia, ↓reduceIte]
          exact hOut i (fun h ↦ hi (by
            rcases Finset.mem_union.1 h with h' | h'
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h')
            · exact Finset.mem_union_right _
                ((Finset.mem_insert.1 h').resolve_left hia)))
        · by_cases hia : i = a <;> [simp [w1, hia]; simpa [w1, hia] using hIcc i]
      rw [ih A hdisjT] at hw0_in
      rw [ih (insert a A) hdisjAT] at hw1_in
      have hsub0 : {f : ιG → ℝ | ∃ S : Finset ιG, A ⊆ S ∧ S ⊆ A ∪ T ∧
          f = fun i ↦ if i ∈ S then (1 : ℝ) else 0} ⊆ V := by
        rintro f ⟨S, h1, h2, rfl⟩
        exact ⟨S, h1, h2.trans (Finset.union_subset_union_right (Finset.subset_insert a T)), rfl⟩
      have hsub1 : {f : ιG → ℝ | ∃ S : Finset ιG, insert a A ⊆ S ∧ S ⊆ insert a A ∪ T ∧
          f = fun i ↦ if i ∈ S then (1 : ℝ) else 0} ⊆ V := by
        rintro f ⟨S, h1, h2, rfl⟩
        refine ⟨S, (Finset.subset_insert a A).trans h1, h2.trans ?_, rfl⟩
        intro i hi; rcases Finset.mem_union.1 hi with h' | h'
        · rcases Finset.mem_insert.1 h' with ha' | h'
          · rw [ha']; exact Finset.mem_union_right _ (Finset.mem_insert_self a T)
          · exact Finset.mem_union_left _ h'
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h')
      have hw0_V : w0 ∈ convexHull ℝ V := convexHull_mono hsub0 hw0_in
      have hw1_V : w1 ∈ convexHull ℝ V := convexHull_mono hsub1 hw1_in
      have heq : wgt = (1 - t) • w0 + t • w1 := by
        ext i; by_cases hia : i = a
        · simp [w0, w1, t, hia]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w0, w1, hia, ↓reduceIte]; ring
      rw [heq]
      exact (convex_convexHull ℝ V) hw0_V hw1_V (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨S, h1, h2, rfl⟩
        refine ⟨fun i hi ↦ by simp [h1 hi], fun i hi ↦ ?_,
          fun i ↦ by dsimp; split_ifs <;> norm_num⟩
        have hiS : i ∉ S := fun h ↦ hi (h2 h)
        simp [hiS]
      · intro w₁ hw₁ w₂ hw₂ s t hs ht hst
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
        · simp [hw₁.1 i hi, hw₂.1 i hi, hst]
        · simp [hw₁.2.1 i hi, hw₂.2.1 i hi]
        · simp only [mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨add_nonneg (mul_nonneg hs (hw₁.2.2 i).1) (mul_nonneg ht (hw₂.2.2 i).1),
            by nlinarith [(hw₁.2.2 i).2, (hw₂.2.2 i).2]⟩

private lemma kojimaLinear_sub_zero {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (α : Finset ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ)
    (wgt : ιG → ℝ) (d : PrimalDual X Y ιH ιG ιh ιg) :
    (P.kojimaLinear α x u v y μ lam wgt - P.kojimaLinear α x u v y μ lam 0) d =
      (((InnerProductSpace.toDual ℝ X).symm
            (∑ i : ιG, (wgt i * d.1.2.2 i) • fderiv ℝ (P.upperIneq i) x),
          (0 : ιH → ℝ), fun i ↦ wgt i * d.1.2.2 i),
        ((0 : Y), (0 : ιh → ℝ), (0 : ιg → ℝ))) := by
  simp only [sub_apply, P.kojimaLinear_apply]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.fst_sub, ← map_sub, Pi.zero_apply, zero_mul, zero_smul,
      Finset.sum_const_zero, add_zero, add_sub_cancel_left]
  · ext _; simp
  · ext i; simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.zero_apply]; ring
  · simp
  · ext _; simp
  · ext _; simp

/-- **Exact Clarke generalized Jacobian** of `P.kojimaMap` at `zStar`: the set of
all linearized Kojima operators `P.kojimaLinear α ... wgt` with `wgt = 1` on `I_+`, `wgt = 0`
off `I`, and `wgt i ∈ [0, 1]` on `I_0`. -/
theorem clarkeJacobian_kojimaMap_eq {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg] [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hkkt : P.HasUpperKKT xStar uStar vStar yStar μStar lamStar)
    (hlow : P.HasLowerJUC xStar yStar μStar lamStar) :
    let wStar := vStar + fun i ↦ P.upperIneq i xStar
    let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
    let zStar : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
    let β := Finset.univ.filter fun i : ιG ↦ P.upperIneq i xStar = 0
    let β_pos := Finset.univ.filter fun i : ιG ↦ i ∈ β ∧ 0 < vStar i
    let α := P.lowerActiveFinset xStar yStar
    VariationalAnalysis.clarkeJacobian P.kojimaMap zStar =
      {L | ∃ wgt : ιG → ℝ,
        (∀ i ∈ β_pos, wgt i = 1) ∧ (∀ i ∉ β, wgt i = 0) ∧ (∀ i : ιG, wgt i ∈ Icc 0 1) ∧
        L = P.kojimaLinear α xStar uStar vStar yStar μStar lamStar wgt} := by
  intro wStar ξStar zStar β β_pos α
  let PD := PrimalDual X Y ιH ιG ιh ιg
  let Lbase : PD →L[ℝ] PD := P.kojimaLinear α xStar uStar vStar yStar μStar lamStar 0
  have hsub := kojimaLinear_sub_zero P α xStar uStar vStar yStar μStar lamStar
  have hL_add : ∀ (w₁ w₂ : ιG → ℝ) (d : PD),
      (P.kojimaLinear α xStar uStar vStar yStar μStar lamStar (w₁ + w₂) - Lbase) d =
        ((P.kojimaLinear α xStar uStar vStar yStar μStar lamStar w₁ - Lbase) +
          (P.kojimaLinear α xStar uStar vStar yStar μStar lamStar w₂ - Lbase)) d := by
    intro w₁ w₂ d
    rw [add_apply, hsub (w₁ + w₂) d, hsub w₁ d, hsub w₂ d]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add, ← map_add, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
    · ext _; simp
    · ext _; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    · simp
    · ext _; simp
    · ext _; simp
  have hL_smul : ∀ (c : ℝ) (w : ιG → ℝ) (d : PD),
      (P.kojimaLinear α xStar uStar vStar yStar μStar lamStar (c • w) - Lbase) d =
        (c • (P.kojimaLinear α xStar uStar vStar yStar μStar lamStar w - Lbase)) d := by
    intro c w d
    rw [smul_apply, hsub (c • w) d, hsub w d]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, ← map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← smul_smul, ← Finset.smul_sum]
    · ext _; simp
    · ext _; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
    · simp
    · ext _; simp
    · ext _; simp
  let Lw : (ιG → ℝ) →ₗ[ℝ] (PD →L[ℝ] PD) := {
    toFun := fun wgt ↦ P.kojimaLinear α xStar uStar vStar yStar μStar lamStar wgt - Lbase
    map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext (hL_add w₁ w₂)
    map_smul' := fun c w ↦ ContinuousLinearMap.ext (hL_smul c w) }
  let φ : (ιG → ℝ) →ᵃ[ℝ] (PD →L[ℝ] PD) := {
    toFun := fun wgt ↦ P.kojimaLinear α xStar uStar vStar yStar μStar lamStar wgt
    linear := Lw
    map_vadd' := fun p v ↦ ContinuousLinearMap.ext fun d ↦ by
      change P.kojimaLinear α xStar uStar vStar yStar μStar lamStar (v + p) d =
        (Lw v + P.kojimaLinear α xStar uStar vStar yStar μStar lamStar p) d
      have h := hL_add v p d
      simp only [add_apply, sub_apply] at h ⊢
      have h' := congrArg (· + Lbase d) h
      simpa only [Lw, LinearMap.coe_mk, AddHom.coe_mk, sub_apply, sub_add_cancel,
        add_assoc] using h' }
  let β_zero : Finset ιG := Finset.univ.filter fun i : ιG ↦ i ∈ β ∧ i ∉ β_pos
  have hdisj : Disjoint β_pos β_zero := Finset.disjoint_filter.2 fun i _ h1 h2 ↦
    h2.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩)
  have hunion : β_pos ∪ β_zero = β := by
    ext i; rw [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact (Finset.mem_filter.1 h).2.1
      · exact (Finset.mem_filter.1 h).2.1
    · intro h
      by_cases hp : i ∈ β_pos
      · exact Or.inl hp
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ i, h, hp⟩)
  have hbox := weightBox_eq_convexHull_vertices β_zero β_pos hdisj
  rw [hunion] at hbox
  rw [VariationalAnalysis.clarkeJacobian_def,
    bouligandJacobian_kojimaMap_eq P hobj hlowerEq hlowerIneq hupperEq hupperIneq hkkt hlow]
  have hB : {L | ∃ S : Finset ιG, β_pos ⊆ S ∧ S ⊆ β ∧
      L = P.kojimaLinear α xStar uStar vStar yStar μStar lamStar (fun i ↦ if i ∈ S then 1 else 0)} =
      φ '' {f : ιG → ℝ | ∃ S : Finset ιG, β_pos ⊆ S ∧ S ⊆ β ∧
        f = fun i ↦ if i ∈ S then (1 : ℝ) else 0} := by
    ext L; constructor
    · rintro ⟨S, h1, h2, rfl⟩; exact ⟨fun i ↦ if i ∈ S then 1 else 0, ⟨S, h1, h2, rfl⟩, rfl⟩
    · rintro ⟨f, ⟨S, h1, h2, rfl⟩, rfl⟩; exact ⟨S, h1, h2, rfl⟩
  have hC : {L | ∃ wgt : ιG → ℝ,
      (∀ i ∈ β_pos, wgt i = 1) ∧ (∀ i ∉ β, wgt i = 0) ∧ (∀ i : ιG, wgt i ∈ Icc 0 1) ∧
      L = P.kojimaLinear α xStar uStar vStar yStar μStar lamStar wgt} =
      φ '' {wgt : ιG → ℝ | (∀ i ∈ β_pos, wgt i = 1) ∧ (∀ i ∉ β, wgt i = 0) ∧
        (∀ i : ιG, wgt i ∈ Icc 0 1)} := by
    ext L; constructor
    · rintro ⟨wgt, h1, h2, h3, rfl⟩; exact ⟨wgt, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨wgt, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨wgt, h1, h2, h3, rfl⟩
  rw [hB, ← AffineMap.image_convexHull, ← hbox, hC]

/-- **Lemma `lem:Snsing` (`(a) \implies (b)` of Theorem `\label{th:sR}`)**: under `$C^2$` regularity
and **Property A**, every matrix in `clarkeJacobian P.kojimaMap zStar` is invertible
(`HasMaximalRankClarkeJacobian`). -/
theorem hasMaximalRankClarkeJacobian_kojimaMap_of_hasPropertyA {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hprop : P.HasPropertyA xStar uStar vStar yStar μStar lamStar) :
    VariationalAnalysis.HasMaximalRankClarkeJacobian P.kojimaMap
      ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
       (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar)) := by
  classical
  rcases hprop with ⟨hkkt, hlicq, hlow, hschur⟩
  rw [VariationalAnalysis.hasMaximalRankClarkeJacobian_iff_forall_injective rfl]
  rw [clarkeJacobian_kojimaMap_eq P hobj hlowerEq hlowerIneq hupperEq hupperIneq hkkt hlow]
  rintro M ⟨wgt, hwgt_pos, hwgt_off, hwgt_bd, rfl⟩
  refine injective_kojimaLinear P (P.lowerActiveFinset xStar yStar) hobj hlowerEq hlowerIneq
    hkkt hlicq hlow (fun _ ↦ P.mem_lowerActiveFinset_iff) ?_ ?_ hwgt_bd hschur
  · intro i hi hv
    exact hwgt_pos i (Finset.mem_filter.2 ⟨Finset.mem_univ i,
      Finset.mem_filter.2 ⟨Finset.mem_univ i, P.mem_upperActive_iff.1 hi⟩, hv⟩)
  · intro i hi
    exact hwgt_off i fun h ↦ hi (P.mem_upperActive_iff.2 (Finset.mem_filter.1 h).2)

end ClarkeFormula

end Papers.arxiv_2111_05680
