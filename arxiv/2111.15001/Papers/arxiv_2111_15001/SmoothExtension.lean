module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2111_15001.ProblemStatement

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Smooth Compactly Supported Extensions from `[0, 1]` and `[0, 1]^2`

Constructs global `C^2` (respectively `C^1`) extensions on `ℝ` and `ℝ × ℝ` for the model functions
`f`, `a`, and `A` defined on `[0, 1]^2` and `[0, 1]`, using three-point Hestenes reflections
`(6, -8, 3)` across each boundary face followed by smooth `ContDiffBump` localization.

## Main declarations

* `Papers.arxiv_2111_15001.extend1D`, `extend2D`: Hestenes `C^2` extensions to `[-1/3, 4/3]` and
  `[-1/3, 4/3]^2`.
* `Papers.arxiv_2111_15001.extendFlux`: global `C^2`, compactly supported, globally bounded,
  globally Lipschitz extension of `f` matching `f` on `[0, 1]^2`.
* `Papers.arxiv_2111_15001.extendAdsorption`: global `C^2`, compactly supported, globally
  bounded, globally Lipschitz extension of `a` matching `a` on `[0, 1]`.
* `Papers.arxiv_2111_15001.extendCapillary`: global `C^1`, globally bounded, globally Lipschitz
  extension of `A` matching `A` on `[0, 1]^2` and uniformly bounded below by a positive constant
  everywhere on `ℝ × ℝ`.

## Source correspondence

* Supports global ODE well-posedness and Hartman--Grobman linearization on `[0, 1]^2` in
  `04-Dyn-system.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2111_15001

/-! ### 1. 1D Three-Point Hestenes Reflection -/

section Hestenes1D

/-- Three-point reflection across `0` with weights `(α, β, γ)`. -/
def hestenesLeft (α β γ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then α * g (-x) + β * g (-2 * x) + γ * g (-3 * x) else g x

/-- Three-point reflection across `B` with weights `(α, β, γ)`. -/
def hestenesRight (α β γ B : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  hestenesLeft α β γ (fun t ↦ g (B - t)) (B - x)

private lemma hestenesLeft_eq_of_nonneg {α β γ : ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hestenesLeft α β γ g x = g x := by
  simp [hestenesLeft, not_lt.mpr hx]

private lemma hestenesLeft_eq_of_nonpos {α β γ : ℝ} (hsum : α + β + γ = 1) (g : ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 0) :
    hestenesLeft α β γ g x = α * g (-x) + β * g (-2 * x) + γ * g (-3 * x) := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [hestenesLeft, hlt]
  · simp only [hestenesLeft, lt_self_iff_false, ↓reduceIte, neg_zero, mul_zero]
    calc g 0 = (α + β + γ) * g 0 := by rw [hsum, one_mul]
      _ = α * g 0 + β * g 0 + γ * g 0 := by ring

private lemma continuousOn_hestenesLeft {α β γ B : ℝ} (hsum : α + β + γ = 1) (hB : 0 < B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 B)) :
    ContinuousOn (hestenesLeft α β γ g) (Icc (-B / 3) B) := by
  have h1 : ContinuousOn (hestenesLeft α β γ g) (Icc (-B / 3) 0) := by
    have hm1 : ContinuousOn (fun x : ℝ ↦ -x) (Icc (-B / 3) 0) := continuousOn_id.neg
    have hm2 : ContinuousOn (fun x : ℝ ↦ -2 * x) (Icc (-B / 3) 0) :=
      continuousOn_const.mul continuousOn_id
    have hm3 : ContinuousOn (fun x : ℝ ↦ -3 * x) (Icc (-B / 3) 0) :=
      continuousOn_const.mul continuousOn_id
    have hpoly : ContinuousOn (fun x ↦ α * g (-x) + β * g (-2 * x) + γ * g (-3 * x))
        (Icc (-B / 3) 0) :=
      ((continuousOn_const.mul (hg.comp hm1 fun x hx ↦
        ⟨by linarith [hx.2], by linarith [hx.1]⟩)).add
        (continuousOn_const.mul (hg.comp hm2 fun x hx ↦
          ⟨by linarith [hx.2], by linarith [hx.1]⟩))).add
        (continuousOn_const.mul (hg.comp hm3 fun x hx ↦
          ⟨by linarith [hx.2], by linarith [hx.1]⟩))
    exact hpoly.congr fun x hx ↦ hestenesLeft_eq_of_nonpos hsum g hx.2
  have h2 : ContinuousOn (hestenesLeft α β γ g) (Icc 0 B) :=
    hg.congr fun x hx ↦ hestenesLeft_eq_of_nonneg g hx.1
  have hunion : Icc (-B / 3) B = Icc (-B / 3) 0 ∪ Icc 0 B := by
    ext x
    simp only [mem_Icc, mem_union]
    constructor
    · intro hx
      rcases le_total x 0 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.trans hB.le⟩
      · exact ⟨(by linarith : -B / 3 ≤ 0).trans hx.1, hx.2⟩
  rw [hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma hasDerivWithinAt_hestenesLeft {α β γ B : ℝ} (hsum : α + β + γ = 1)
    (hsum' : -α + -2 * β + -3 * γ = 1) (hB : 0 < B)
    {g g' : ℝ → ℝ} (hg : ∀ x ∈ Icc 0 B, HasDerivWithinAt g (g' x) (Icc 0 B) x)
    (x : ℝ) (hx : x ∈ Icc (-B / 3) B) :
    HasDerivWithinAt (hestenesLeft α β γ g) (hestenesLeft (-α) (-2 * β) (-3 * γ) g' x)
      (Icc (-B / 3) B) x := by
  let L : ℝ → ℝ := fun y ↦ α * g (-y) + β * g (-2 * y) + γ * g (-3 * y)
  have hL_deriv : ∀ y ∈ Icc (-B / 3) 0,
      HasDerivWithinAt L (-α * g' (-y) + -2 * β * g' (-2 * y) + -3 * γ * g' (-3 * y))
        (Icc (-B / 3) 0) y := by
    intro y hy
    have hy1 : -y ∈ Icc 0 B := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hy2 : -2 * y ∈ Icc 0 B := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hy3 : -3 * y ∈ Icc 0 B := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hd1 : HasDerivWithinAt (fun z ↦ g (-z)) _ (Icc (-B / 3) 0) y :=
      (hg (-y) hy1).scomp y (hasDerivWithinAt_id y (Icc (-B / 3) 0)).neg
        (fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    have hd2 : HasDerivWithinAt (fun z ↦ g (-2 * z)) _ (Icc (-B / 3) 0) y :=
      (hg (-2 * y) hy2).scomp y ((hasDerivWithinAt_id y (Icc (-B / 3) 0)).const_mul (-2))
        (fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    have hd3 : HasDerivWithinAt (fun z ↦ g (-3 * z)) _ (Icc (-B / 3) 0) y :=
      (hg (-3 * y) hy3).scomp y ((hasDerivWithinAt_id y (Icc (-B / 3) 0)).const_mul (-3))
        (fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    refine (((hd1.const_mul α).add (hd2.const_mul β)).add (hd3.const_mul γ)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hleft_Icc : ∀ y ∈ Icc (-B / 3) 0,
      HasDerivWithinAt (hestenesLeft α β γ g) (hestenesLeft (-α) (-2 * β) (-3 * γ) g' y)
        (Icc (-B / 3) 0) y := by
    intro y hy
    rw [hestenesLeft_eq_of_nonpos hsum' g' hy.2]
    exact (hL_deriv y hy).congr (fun z hz ↦ hestenesLeft_eq_of_nonpos hsum g hz.2)
      (hestenesLeft_eq_of_nonpos hsum g hy.2)
  have hright_Icc : ∀ y ∈ Icc 0 B,
      HasDerivWithinAt (hestenesLeft α β γ g) (hestenesLeft (-α) (-2 * β) (-3 * γ) g' y)
        (Icc 0 B) y := by
    intro y hy
    rw [hestenesLeft_eq_of_nonneg g' hy.1]
    exact (hg y hy).congr (fun z hz ↦ hestenesLeft_eq_of_nonneg g hz.1)
      (hestenesLeft_eq_of_nonneg g hy.1)
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hmem : Icc (-B / 3) 0 ∈ 𝓝[Icc (-B / 3) B] x :=
      mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hx_neg)))
        fun y hy ↦ ⟨hy.1.1, hy.2⟩
    exact (hleft_Icc x ⟨hx.1, hx_neg.le⟩).mono_of_mem_nhdsWithin hmem
  · have h_iic : HasDerivWithinAt (hestenesLeft α β γ g)
        (hestenesLeft (-α) (-2 * β) (-3 * γ) g' 0) (Iic 0) 0 := by
      have h0 : Icc (-B / 3) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 := by
        rw [← nhdsWithin_Icc_eq_nhdsLE (by linarith : -B / 3 < 0)]
        exact self_mem_nhdsWithin
      exact (hleft_Icc 0 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin h0
    have h_ici : HasDerivWithinAt (hestenesLeft α β γ g)
        (hestenesLeft (-α) (-2 * β) (-3 * γ) g' 0) (Ici 0) 0 := by
      have h0 : Icc 0 B ∈ 𝓝[Ici (0 : ℝ)] 0 := by
        rw [← nhdsWithin_Icc_eq_nhdsGE hB]
        exact self_mem_nhdsWithin
      exact (hright_Icc 0 ⟨le_rfl, hB.le⟩).mono_of_mem_nhdsWithin h0
    have huniv : (Iic (0 : ℝ) ∪ Ici 0) = univ := Iic_union_Ici
    have hat : HasDerivAt (hestenesLeft α β γ g)
        (hestenesLeft (-α) (-2 * β) (-3 * γ) g' 0) 0 := by
      rw [← hasDerivWithinAt_univ, ← huniv]
      exact h_iic.union h_ici
    exact hat.hasDerivWithinAt
  · have hmem : Icc 0 B ∈ 𝓝[Icc (-B / 3) B] x :=
      mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ici_mem_nhds hx_pos)))
        fun y hy ↦ ⟨hy.2, hy.1.2⟩
    exact (hright_Icc x ⟨hx_pos.le, hx.2⟩).mono_of_mem_nhdsWithin hmem

private lemma hestenesRight_eq_of_le {α β γ B : ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ B) :
    hestenesRight α β γ B g x = g x := by
  simp only [hestenesRight, hestenesLeft_eq_of_nonneg _ (sub_nonneg.mpr hx), sub_sub_cancel]

private lemma hestenesRight_eq_of_ge {α β γ B : ℝ} (hsum : α + β + γ = 1) (g : ℝ → ℝ)
    {x : ℝ} (hx : B ≤ x) :
    hestenesRight α β γ B g x =
      α * g (2 * B - x) + β * g (3 * B - 2 * x) + γ * g (4 * B - 3 * x) := by
  simp only [hestenesRight, hestenesLeft_eq_of_nonpos hsum _ (sub_nonpos.mpr hx)]
  ring_nf

private lemma continuousOn_hestenesRight {α β γ A B : ℝ} (hsum : α + β + γ = 1) (hAB : A < B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc A B)) :
    ContinuousOn (hestenesRight α β γ B g) (Icc A (B + (B - A) / 3)) := by
  let h : ℝ → ℝ := fun t ↦ g (B - t)
  have hh : ContinuousOn h (Icc 0 (B - A)) :=
    hg.comp (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hext : ContinuousOn (hestenesLeft α β γ h) (Icc (-(B - A) / 3) (B - A)) :=
    continuousOn_hestenesLeft hsum (sub_pos.mpr hAB) hh
  exact hext.comp (continuousOn_const.sub continuousOn_id)
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma hasDerivWithinAt_hestenesRight {α β γ A B : ℝ} (hsum : α + β + γ = 1)
    (hsum' : -α + -2 * β + -3 * γ = 1) (hAB : A < B)
    {g g' : ℝ → ℝ} (hg : ∀ x ∈ Icc A B, HasDerivWithinAt g (g' x) (Icc A B) x)
    (x : ℝ) (hx : x ∈ Icc A (B + (B - A) / 3)) :
    HasDerivWithinAt (hestenesRight α β γ B g)
      (hestenesRight (-α) (-2 * β) (-3 * γ) B g' x) (Icc A (B + (B - A) / 3)) x := by
  let h : ℝ → ℝ := fun t ↦ g (B - t)
  let h' : ℝ → ℝ := fun t ↦ -g' (B - t)
  have hh : ∀ t ∈ Icc 0 (B - A), HasDerivWithinAt h (h' t) (Icc 0 (B - A)) t := by
    intro t ht
    have hd := (hg (B - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t
      ((hasDerivWithinAt_id t (Icc 0 (B - A))).const_sub B)
      (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    exact hd.congr_deriv (by simp [h'])
  have hd_left := hasDerivWithinAt_hestenesLeft hsum hsum' (sub_pos.mpr hAB) hh (B - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd_comp := hd_left.scomp x ((hasDerivWithinAt_id x (Icc A (B + (B - A) / 3))).const_sub B)
    (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  refine hd_comp.congr_deriv ?_
  simp only [smul_eq_mul]
  rcases le_total x B with hxB | hxB
  · rw [hestenesLeft_eq_of_nonneg h' (sub_nonneg.mpr hxB), hestenesRight_eq_of_le g' hxB]
    simp [h']
  · rw [hestenesLeft_eq_of_nonpos hsum' h' (sub_nonpos.mpr hxB),
      hestenesRight_eq_of_ge hsum' g' hxB]
    simp only [h']
    have e1 : B - -(B - x) = 2 * B - x := by ring
    have e2 : B - -2 * (B - x) = 3 * B - 2 * x := by ring
    have e3 : B - -3 * (B - x) = 4 * B - 3 * x := by ring
    rw [e1, e2, e3]
    ring

/-- Two-step 1D Hestenes reflection extending a function from `[0, 1]` to `[-1/3, 4/3]`. -/
def extend1D (g : ℝ → ℝ) : ℝ → ℝ :=
  hestenesRight 6 (-8) 3 1 (hestenesLeft 6 (-8) 3 g)

theorem extend1D_eq_on_Icc {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extend1D g x = g x := by
  rw [extend1D, hestenesRight_eq_of_le _ hx.2, hestenesLeft_eq_of_nonneg g hx.1]

theorem contDiffOn_extend1D {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (extend1D g) (Icc (-1 / 3 : ℝ) (4 / 3)) := by
  have hsub : Icc (-1 / 3 : ℝ) (4 / 3) ⊆ Icc (-1 / 3 : ℝ) (1 + (1 - (-1 / 3)) / 3) :=
    Icc_subset_Icc_right (by norm_num)
  refine ContDiffOn.mono ?_ hsub
  have hu01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h2eq : (2 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) + 1 := rfl
  have h1eq : ((1 : ℕ∞) : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) + 1 := rfl
  have h0eq : ((0 : ℕ∞) : ℕ∞ω) = 0 := rfl
  rw [h2eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu01] at hg
  rcases hg with ⟨_, f₁, hf₁_cd, hf₁⟩
  rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu01] at hf₁_cd
  rcases hf₁_cd with ⟨_, f₂, hf₂_cd, hf₂⟩
  rw [h0eq, contDiffOn_zero] at hf₂_cd
  let g₁ : ℝ → ℝ := fun x ↦ f₁ x 1
  let g₂ : ℝ → ℝ := fun x ↦ f₂ x 1 1
  have hg₁ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g₁ x) (Icc 0 1) x := fun x hx ↦
    (hf₁ x hx).hasDerivWithinAt
  have hg₂ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g₁ (g₂ x) (Icc 0 1) x := fun x hx ↦ by
    have hclm : HasFDerivWithinAt (fun y ↦ f₁ y 1) ((ContinuousLinearMap.apply ℝ ℝ 1).comp (f₂ x))
        (Icc 0 1) x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasFDerivWithinAt x (hf₂ x hx)
    simpa [g₁, g₂] using hclm.hasDerivWithinAt
  have hg₂_cont : ContinuousOn g₂ (Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)).continuous).comp_continuousOn hf₂_cd
  have hsum0 : (6 : ℝ) + -8 + 3 = 1 := by norm_num
  have hsum1 : (-6 : ℝ) + 16 + -9 = 1 := by norm_num
  have hsum1' : -(6 : ℝ) + -2 * -8 + -3 * 3 = 1 := by norm_num
  have hsum2 : (6 : ℝ) + -32 + 27 = 1 := by norm_num
  have hsum2' : -(-6 : ℝ) + -2 * 16 + -3 * -9 = 1 := by norm_num
  let G := hestenesLeft 6 (-8) 3 g
  let G₁ := hestenesLeft (-6) 16 (-9) g₁
  let G₂ := hestenesLeft 6 (-32) 27 g₂
  have hG : ∀ x ∈ Icc (-1 / 3 : ℝ) 1, HasDerivWithinAt G (G₁ x) (Icc (-1 / 3) 1) x := by
    intro x hx
    convert hasDerivWithinAt_hestenesLeft hsum0 hsum1' zero_lt_one hg₁ x hx using 2 <;> norm_num
  have hG₁ : ∀ x ∈ Icc (-1 / 3 : ℝ) 1, HasDerivWithinAt G₁ (G₂ x) (Icc (-1 / 3) 1) x := by
    intro x hx
    convert hasDerivWithinAt_hestenesLeft hsum1 hsum2' zero_lt_one hg₂ x hx using 2 <;> norm_num
  have hG₂_cont : ContinuousOn G₂ (Icc (-1 / 3 : ℝ) 1) :=
    continuousOn_hestenesLeft hsum2 zero_lt_one hg₂_cont
  let H := hestenesRight 6 (-8) 3 1 G
  let H₁ := hestenesRight (-6) 16 (-9) 1 G₁
  let H₂ := hestenesRight 6 (-32) 27 1 G₂
  have hAB : (-1 / 3 : ℝ) < 1 := by norm_num
  let J : Set ℝ := Icc (-1 / 3 : ℝ) (1 + (1 - (-1 / 3)) / 3)
  have hHJ : extend1D g = H := rfl
  rw [hHJ]
  have hH : ∀ x ∈ J, HasDerivWithinAt H (H₁ x) J x := by
    intro x hx
    convert hasDerivWithinAt_hestenesRight hsum0 hsum1' hAB hG x hx using 2 <;> norm_num
  have hH₁ : ∀ x ∈ J, HasDerivWithinAt H₁ (H₂ x) J x := by
    intro x hx
    convert hasDerivWithinAt_hestenesRight hsum1 hsum2' hAB hG₁ x hx using 2 <;> norm_num
  have hH₂_cont : ContinuousOn H₂ J := continuousOn_hestenesRight hsum2 hAB hG₂_cont
  have huJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by norm_num)
  rw [h2eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huJ]
  refine ⟨fun h ↦ absurd h (by decide),
    fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (H₁ x), ?_,
    fun x hx ↦ (hH x hx).hasFDerivWithinAt⟩
  rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huJ]
  let Ψ_clm : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  let Φ_clm : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)).comp Ψ_clm
  refine ⟨fun h ↦ absurd h (by decide),
    fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (H₂ x)), ?_, fun x hx ↦ ?_⟩
  · rw [h0eq, contDiffOn_zero]
    exact Φ_clm.continuous.comp_continuousOn hH₂_cont
  · have hcomp := Ψ_clm.hasFDerivAt.comp_hasFDerivWithinAt x (hH₁ x hx).hasFDerivWithinAt
    convert hcomp using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      simp [Ψ_clm]
      ring

end Hestenes1D

/-! ### 2. 2D Three-Point Hestenes Reflection -/

section Hestenes2D

private lemma hasFDerivWithinAt_prod_of_partials {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S₁ S₂ : Set ℝ} (hS₁ : Convex ℝ S₁) (hS₂ : Convex ℝ S₂)
    {h D₁ D₂ : ℝ × ℝ → F}
    (hD₁_cont : ContinuousOn D₁ (S₁ ×ˢ S₂)) (hD₂_cont : ContinuousOn D₂ (S₁ ×ˢ S₂))
    (h1 : ∀ p ∈ S₁ ×ˢ S₂, HasDerivWithinAt (fun x ↦ h (x, p.2)) (D₁ p) S₁ p.1)
    (h2 : ∀ p ∈ S₁ ×ˢ S₂, HasDerivWithinAt (fun y ↦ h (p.1, y)) (D₂ p) S₂ p.2)
    (p : ℝ × ℝ) (hp : p ∈ S₁ ×ˢ S₂) :
    HasFDerivWithinAt h
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (D₁ p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (D₂ p)) (S₁ ×ˢ S₂) p := by
  let L : (ℝ × ℝ) →L[ℝ] F :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (D₁ p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (D₂ p)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp (hD₁_cont p hp) (ε / 2) hε2
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp (hD₂_cont p hp) (ε / 2) hε2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq_ball hq_mem ↦ ?_⟩
  have hqp_norm : ‖q - p‖ < min δ₁ δ₂ := by simpa [dist_eq_norm] using hq_ball
  have hqp_1 : ‖q - p‖ < δ₁ := hqp_norm.trans_le (min_le_left _ _)
  have hqp_2 : ‖q - p‖ < δ₂ := hqp_norm.trans_le (min_le_right _ _)
  have hq1_le : ‖q.1 - p.1‖ ≤ ‖q - p‖ := le_max_left _ _
  have hq2_le : ‖q.2 - p.2‖ ≤ ‖q - p‖ := le_max_right _ _
  let φ₁ : ℝ → F := fun x ↦ h (x, q.2) - x • D₁ p
  have hφ₁_deriv : ∀ x ∈ segment ℝ p.1 q.1,
      HasDerivWithinAt φ₁ (D₁ (x, q.2) - D₁ p) (segment ℝ p.1 q.1) x := by
    intro x hx
    have hxS₁ : x ∈ S₁ := (hS₁.segment_subset hp.1 hq_mem.1) hx
    have hd := ((h1 (x, q.2) ⟨hxS₁, hq_mem.2⟩).sub
      ((hasDerivWithinAt_id x S₁).smul_const (D₁ p))).mono (hS₁.segment_subset hp.1 hq_mem.1)
    rw [one_smul] at hd
    exact hd
  have hφ₁_bound : ∀ x ∈ segment ℝ p.1 q.1, ‖D₁ (x, q.2) - D₁ p‖ ≤ ε / 2 := by
    intro x hx
    have hxS₁ : x ∈ S₁ := (hS₁.segment_subset hp.1 hq_mem.1) hx
    have hx_seg : ‖x - p.1‖ ≤ ‖q.1 - p.1‖ := by
      simpa [Real.norm_eq_abs] using norm_sub_le_of_mem_segment hx
    have hxq_norm : ‖(x, q.2) - p‖ < δ₁ := by
      change max ‖x - p.1‖ ‖q.2 - p.2‖ < δ₁
      exact (max_le (hx_seg.trans hq1_le) hq2_le).trans_lt hqp_1
    have hlt := hball₁ (x := (x, q.2)) ⟨hxS₁, hq_mem.2⟩ (by simpa [dist_eq_norm] using hxq_norm)
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hmv₁ := (convex_segment p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hφ₁_deriv hφ₁_bound (left_mem_segment ℝ p.1 q.1) (right_mem_segment ℝ p.1 q.1)
  have hφ₁_eq : φ₁ q.1 - φ₁ p.1 = h q - h (p.1, q.2) - (q.1 - p.1) • D₁ p := by
    dsimp [φ₁]
    rw [sub_smul]
    abel
  let φ₂ : ℝ → F := fun y ↦ h (p.1, y) - y • D₂ p
  have hφ₂_deriv : ∀ y ∈ segment ℝ p.2 q.2,
      HasDerivWithinAt φ₂ (D₂ (p.1, y) - D₂ p) (segment ℝ p.2 q.2) y := by
    intro y hy
    have hyS₂ : y ∈ S₂ := (hS₂.segment_subset hp.2 hq_mem.2) hy
    have hd := ((h2 (p.1, y) ⟨hp.1, hyS₂⟩).sub
      ((hasDerivWithinAt_id y S₂).smul_const (D₂ p))).mono (hS₂.segment_subset hp.2 hq_mem.2)
    rw [one_smul] at hd
    exact hd
  have hφ₂_bound : ∀ y ∈ segment ℝ p.2 q.2, ‖D₂ (p.1, y) - D₂ p‖ ≤ ε / 2 := by
    intro y hy
    have hyS₂ : y ∈ S₂ := (hS₂.segment_subset hp.2 hq_mem.2) hy
    have hy_seg : ‖y - p.2‖ ≤ ‖q.2 - p.2‖ := by
      simpa [Real.norm_eq_abs] using norm_sub_le_of_mem_segment hy
    have hpy_norm : ‖(p.1, y) - p‖ < δ₂ := by
      change max ‖p.1 - p.1‖ ‖y - p.2‖ < δ₂
      rw [sub_self, norm_zero]
      exact (max_le (norm_nonneg _) (hy_seg.trans hq2_le)).trans_lt hqp_2
    have hlt := hball₂ (x := (p.1, y)) ⟨hp.1, hyS₂⟩ (by simpa [dist_eq_norm] using hpy_norm)
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hmv₂ := (convex_segment p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
    hφ₂_deriv hφ₂_bound (left_mem_segment ℝ p.2 q.2) (right_mem_segment ℝ p.2 q.2)
  have hφ₂_eq : φ₂ q.2 - φ₂ p.2 = h (p.1, q.2) - h p - (q.2 - p.2) • D₂ p := by
    dsimp [φ₂]
    rw [sub_smul]
    abel
  have hL_eq : L (q - p) = (q.1 - p.1) • D₁ p + (q.2 - p.2) • D₂ p := by
    simp [L]
  have hsplit : h q - h p - L (q - p) = (φ₁ q.1 - φ₁ p.1) + (φ₂ q.2 - φ₂ p.2) := by
    rw [hφ₁_eq, hφ₂_eq, hL_eq]
    abel
  rw [hsplit]
  calc ‖(φ₁ q.1 - φ₁ p.1) + (φ₂ q.2 - φ₂ p.2)‖
      ≤ ‖φ₁ q.1 - φ₁ p.1‖ + ‖φ₂ q.2 - φ₂ p.2‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖q.1 - p.1‖ + (ε / 2) * ‖q.2 - p.2‖ := add_le_add hmv₁ hmv₂
    _ ≤ (ε / 2) * ‖q - p‖ + (ε / 2) * ‖q - p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hq1_le hε2.le)
          (mul_le_mul_of_nonneg_left hq2_le hε2.le)
    _ = ε * ‖q - p‖ := by ring

private lemma contDiffOn_two_of_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {h hs hc hss hsc hcs hcc : ℝ × ℝ → ℝ}
    (hss_cont : ContinuousOn hss (Icc a b ×ˢ Icc c d))
    (hsc_cont : ContinuousOn hsc (Icc a b ×ˢ Icc c d))
    (hcs_cont : ContinuousOn hcs (Icc a b ×ˢ Icc c d))
    (hcc_cont : ContinuousOn hcc (Icc a b ×ˢ Icc c d))
    (dh_s : ∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivWithinAt (fun x ↦ h (x, p.2)) (hs p) (Icc a b) p.1)
    (dh_c : ∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivWithinAt (fun y ↦ h (p.1, y)) (hc p) (Icc c d) p.2)
    (dhs_s : ∀ p ∈ Icc a b ×ˢ Icc c d,
      HasDerivWithinAt (fun x ↦ hs (x, p.2)) (hss p) (Icc a b) p.1)
    (dhs_c : ∀ p ∈ Icc a b ×ˢ Icc c d,
      HasDerivWithinAt (fun y ↦ hs (p.1, y)) (hsc p) (Icc c d) p.2)
    (dhc_s : ∀ p ∈ Icc a b ×ˢ Icc c d,
      HasDerivWithinAt (fun x ↦ hc (x, p.2)) (hcs p) (Icc a b) p.1)
    (dhc_c : ∀ p ∈ Icc a b ×ˢ Icc c d,
      HasDerivWithinAt (fun y ↦ hc (p.1, y)) (hcc p) (Icc c d) p.2) :
    ContDiffOn ℝ 2 h (Icc a b ×ˢ Icc c d) := by
  let S₁ : Set ℝ := Icc a b
  let S₂ : Set ℝ := Icc c d
  let S : Set (ℝ × ℝ) := S₁ ×ˢ S₂
  have hS₁_conv : Convex ℝ S₁ := convex_Icc a b
  have hS₂_conv : Convex ℝ S₂ := convex_Icc c d
  have huS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  have h2eq : (2 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) + 1 := rfl
  have h1eq : ((1 : ℕ∞) : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) + 1 := rfl
  have h0eq : ((0 : ℕ∞) : ℕ∞ω) = 0 := rfl
  let F₁ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let F₂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Φ_clm : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    F₁.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + F₂.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let h' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p ↦ Φ_clm (hs p, hc p)
  let D₁' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p ↦ Φ_clm (hss p, hcs p)
  let D₂' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p ↦ Φ_clm (hsc p, hcc p)
  have hD₁'_cont : ContinuousOn D₁' S :=
    Φ_clm.continuous.comp_continuousOn (hss_cont.prodMk hcs_cont)
  have hD₂'_cont : ContinuousOn D₂' S :=
    Φ_clm.continuous.comp_continuousOn (hsc_cont.prodMk hcc_cont)
  have dh'_s : ∀ p ∈ S, HasDerivWithinAt (fun x ↦ h' (x, p.2)) (D₁' p) S₁ p.1 := fun p hp ↦
    Φ_clm.hasFDerivAt.comp_hasDerivWithinAt p.1 ((dhs_s p hp).prodMk (dhc_s p hp))
  have dh'_c : ∀ p ∈ S, HasDerivWithinAt (fun y ↦ h' (p.1, y)) (D₂' p) S₂ p.2 := fun p hp ↦
    Φ_clm.hasFDerivAt.comp_hasDerivWithinAt p.2 ((dhs_c p hp).prodMk (dhc_c p hp))
  have hfderiv' := hasFDerivWithinAt_prod_of_partials hS₁_conv hS₂_conv hD₁'_cont hD₂'_cont
    dh'_s dh'_c
  have hcd1 : ContDiffOn ℝ ((1 : ℕ∞) : ℕ∞ω) h' S := by
    rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huS]
    refine ⟨fun h ↦ absurd h (by decide), _, ?_, hfderiv'⟩
    rw [h0eq, contDiffOn_zero]
    let G₁ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let G₂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (G₁.continuous.comp_continuousOn hD₁'_cont).add
      (G₂.continuous.comp_continuousOn hD₂'_cont)
  have hs_cont : ContinuousOn hs S :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      hcd1.continuousOn).congr fun p _ ↦ by simp [h', Φ_clm, F₁, F₂]
  have hc_cont : ContinuousOn hc S :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      hcd1.continuousOn).congr fun p _ ↦ by simp [h', Φ_clm, F₁, F₂]
  have hfderiv := hasFDerivWithinAt_prod_of_partials hS₁_conv hS₂_conv hs_cont hc_cont dh_s dh_c
  rw [h2eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huS]
  exact ⟨fun h ↦ absurd h (by decide), h', hcd1, hfderiv⟩

private lemma partials_of_contDiffOn_two {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Icc a b ×ˢ Icc c d)) :
    ∃ hs hc hss hsc hcs hcc : ℝ × ℝ → ℝ,
      ContinuousOn hss (Icc a b ×ˢ Icc c d) ∧
      ContinuousOn hsc (Icc a b ×ˢ Icc c d) ∧
      ContinuousOn hcs (Icc a b ×ˢ Icc c d) ∧
      ContinuousOn hcc (Icc a b ×ˢ Icc c d) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivWithinAt (fun x ↦ h (x, p.2)) (hs p) (Icc a b) p.1) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivWithinAt (fun y ↦ h (p.1, y)) (hc p) (Icc c d) p.2) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d,
        HasDerivWithinAt (fun x ↦ hs (x, p.2)) (hss p) (Icc a b) p.1) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d,
        HasDerivWithinAt (fun y ↦ hs (p.1, y)) (hsc p) (Icc c d) p.2) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d,
        HasDerivWithinAt (fun x ↦ hc (x, p.2)) (hcs p) (Icc a b) p.1) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d,
        HasDerivWithinAt (fun y ↦ hc (p.1, y)) (hcc p) (Icc c d) p.2) := by
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have huS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  have h2eq : (2 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) + 1 := rfl
  have h1eq : ((1 : ℕ∞) : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) + 1 := rfl
  have h0eq : ((0 : ℕ∞) : ℕ∞ω) = 0 := rfl
  rw [h2eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huS] at hh
  rcases hh with ⟨_, h₁, hh₁_cd, hh₁⟩
  rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huS] at hh₁_cd
  rcases hh₁_cd with ⟨_, h₂, hh₂_cd, hh₂⟩
  rw [h0eq, contDiffOn_zero] at hh₂_cd
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  refine ⟨fun p ↦ h₁ p e1, fun p ↦ h₁ p e2,
    fun p ↦ h₂ p e1 e1, fun p ↦ h₂ p e2 e1, fun p ↦ h₂ p e1 e2, fun p ↦ h₂ p e2 e2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp
      (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) e1).continuous).comp_continuousOn hh₂_cd
  · exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp
      (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) e2).continuous).comp_continuousOn hh₂_cd
  · exact ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.comp
      (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) e1).continuous).comp_continuousOn hh₂_cd
  · exact ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.comp
      (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) e2).continuous).comp_continuousOn hh₂_cd
  · intro p hp
    have hd_line : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) e1 (Icc a b) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc a b)).prodMk (hasDerivWithinAt_const p.1 (Icc a b) p.2)
    exact (hh₁ p hp).comp_hasDerivWithinAt p.1 hd_line
      (fun x (hx : x ∈ Icc a b) ↦ show (x, p.2) ∈ Icc a b ×ˢ Icc c d from ⟨hx, hp.2⟩)
  · intro p hp
    have hd_line : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) e2 (Icc c d) p.2 :=
      (hasDerivWithinAt_const p.2 (Icc c d) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc c d))
    exact (hh₁ p hp).comp_hasDerivWithinAt p.2 hd_line
      (fun y (hy : y ∈ Icc c d) ↦ show (p.1, y) ∈ Icc a b ×ˢ Icc c d from ⟨hp.1, hy⟩)
  · intro p hp
    have hd_line : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) e1 (Icc a b) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc a b)).prodMk (hasDerivWithinAt_const p.1 (Icc a b) p.2)
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp_hasFDerivWithinAt p
      (hh₂ p hp)).comp_hasDerivWithinAt p.1 hd_line
      (fun x (hx : x ∈ Icc a b) ↦ show (x, p.2) ∈ Icc a b ×ˢ Icc c d from ⟨hx, hp.2⟩)
  · intro p hp
    have hd_line : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) e2 (Icc c d) p.2 :=
      (hasDerivWithinAt_const p.2 (Icc c d) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc c d))
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp_hasFDerivWithinAt p
      (hh₂ p hp)).comp_hasDerivWithinAt p.2 hd_line
      (fun y (hy : y ∈ Icc c d) ↦ show (p.1, y) ∈ Icc a b ×ˢ Icc c d from ⟨hp.1, hy⟩)
  · intro p hp
    have hd_line : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) e1 (Icc a b) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc a b)).prodMk (hasDerivWithinAt_const p.1 (Icc a b) p.2)
    exact ((ContinuousLinearMap.apply ℝ ℝ e2).hasFDerivAt.comp_hasFDerivWithinAt p
      (hh₂ p hp)).comp_hasDerivWithinAt p.1 hd_line
      (fun x (hx : x ∈ Icc a b) ↦ show (x, p.2) ∈ Icc a b ×ˢ Icc c d from ⟨hx, hp.2⟩)
  · intro p hp
    have hd_line : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) e2 (Icc c d) p.2 :=
      (hasDerivWithinAt_const p.2 (Icc c d) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc c d))
    exact ((ContinuousLinearMap.apply ℝ ℝ e2).hasFDerivAt.comp_hasFDerivWithinAt p
      (hh₂ p hp)).comp_hasDerivWithinAt p.2 hd_line
      (fun y (hy : y ∈ Icc c d) ↦ show (p.1, y) ∈ Icc a b ×ˢ Icc c d from ⟨hp.1, hy⟩)

/-- One-sided three-point 2D Hestenes reflection across the first coordinate boundary `0`. -/
def hestenesLeft2D (α β γ : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  hestenesLeft α β γ (fun x ↦ h (x, p.2)) p.1

private lemma continuousOn_hestenesLeft2D {α β γ B c d : ℝ} (hsum : α + β + γ = 1) (hB : 0 < B)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Icc 0 B ×ˢ Icc c d)) :
    ContinuousOn (hestenesLeft2D α β γ G) (Icc (-B / 3) B ×ˢ Icc c d) := by
  let S_left : Set (ℝ × ℝ) := Icc (-B / 3) 0 ×ˢ Icc c d
  let S_right : Set (ℝ × ℝ) := Icc 0 B ×ˢ Icc c d
  have hunion : Icc (-B / 3) B ×ˢ Icc c d = S_left ∪ S_right := by
    ext ⟨x, y⟩
    simp only [S_left, S_right, mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨hx, hy⟩
      rcases le_total x 0 with h | h
      · exact Or.inl ⟨⟨hx.1, h⟩, hy⟩
      · exact Or.inr ⟨⟨h, hx.2⟩, hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨⟨hx.1, hx.2.trans hB.le⟩, hy⟩
      · exact ⟨⟨(by linarith : -B / 3 ≤ 0).trans hx.1, hx.2⟩, hy⟩
  have h1 : ContinuousOn (hestenesLeft2D α β γ G) S_left := by
    have hm1 : ContinuousOn (fun p : ℝ × ℝ ↦ (-p.1, p.2)) S_left :=
      continuous_fst.neg.continuousOn.prodMk continuousOn_snd
    have hm2 : ContinuousOn (fun p : ℝ × ℝ ↦ (-2 * p.1, p.2)) S_left :=
      (continuous_const.mul continuous_fst).continuousOn.prodMk continuousOn_snd
    have hm3 : ContinuousOn (fun p : ℝ × ℝ ↦ (-3 * p.1, p.2)) S_left :=
      (continuous_const.mul continuous_fst).continuousOn.prodMk continuousOn_snd
    have hpoly : ContinuousOn (fun p : ℝ × ℝ ↦
        α * G (-p.1, p.2) + β * G (-2 * p.1, p.2) + γ * G (-3 * p.1, p.2)) S_left :=
      ((continuousOn_const.mul (hG.comp hm1
        fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)).add
        (continuousOn_const.mul (hG.comp hm2
          fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩))).add
        (continuousOn_const.mul (hG.comp hm3
          fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩))
    exact hpoly.congr fun p hp ↦ hestenesLeft_eq_of_nonpos hsum (fun x ↦ G (x, p.2)) hp.1.2
  have h2 : ContinuousOn (hestenesLeft2D α β γ G) S_right :=
    hG.congr fun p hp ↦ hestenesLeft_eq_of_nonneg (fun x ↦ G (x, p.2)) hp.1.1
  rw [hunion]
  exact h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

private lemma hasDerivWithinAt_hestenesLeft2D_snd {α β γ B c d : ℝ} (_hsum : α + β + γ = 1)
    {G Gc : ℝ × ℝ → ℝ}
    (hGc : ∀ p ∈ Icc 0 B ×ˢ Icc c d, HasDerivWithinAt (fun y ↦ G (p.1, y)) (Gc p) (Icc c d) p.2)
    (p : ℝ × ℝ) (hp : p ∈ Icc (-B / 3) B ×ˢ Icc c d) :
    HasDerivWithinAt (fun y ↦ hestenesLeft2D α β γ G (p.1, y)) (hestenesLeft2D α β γ Gc p)
      (Icc c d) p.2 := by
  by_cases hneg : p.1 < 0
  · have hp1 : -p.1 ∈ Icc 0 B := ⟨by linarith, by linarith [hp.1.1]⟩
    have hp2 : -2 * p.1 ∈ Icc 0 B := ⟨by linarith, by linarith [hp.1.1]⟩
    have hp3 : -3 * p.1 ∈ Icc 0 B := ⟨by linarith, by linarith [hp.1.1]⟩
    have hd1 := (hGc (-p.1, p.2) ⟨hp1, hp.2⟩).const_mul α
    have hd2 := (hGc (-2 * p.1, p.2) ⟨hp2, hp.2⟩).const_mul β
    have hd3 := (hGc (-3 * p.1, p.2) ⟨hp3, hp.2⟩).const_mul γ
    have hsum_d := (hd1.add hd2).add hd3
    have hval : α * Gc (-p.1, p.2) + β * Gc (-2 * p.1, p.2) + γ * Gc (-3 * p.1, p.2) =
        hestenesLeft2D α β γ Gc p := by
      simp [hestenesLeft2D, hestenesLeft, hneg]
    rw [hval] at hsum_d
    refine hsum_d.congr (fun y _ ↦ ?_) ?_
    · simp [hestenesLeft2D, hestenesLeft, hneg]
    · simp [hestenesLeft2D, hestenesLeft, hneg]
  · have hnn : 0 ≤ p.1 := le_of_not_gt hneg
    have hmem : p ∈ Icc 0 B ×ˢ Icc c d := ⟨⟨hnn, hp.1.2⟩, hp.2⟩
    have hd := hGc p hmem
    have hval : Gc p = hestenesLeft2D α β γ Gc p := by
      simp [hestenesLeft2D, hestenesLeft, hneg]
    rw [hval] at hd
    refine hd.congr (fun y _ ↦ ?_) ?_
    · simp [hestenesLeft2D, hestenesLeft, hneg]
    · simp [hestenesLeft2D, hestenesLeft, hneg]

private lemma contDiffOn_hestenesLeft2D {B c d : ℝ} (hB : 0 < B) (hcd : c < d)
    {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Icc 0 B ×ˢ Icc c d)) :
    ContDiffOn ℝ 2 (hestenesLeft2D 6 (-8) 3 h) (Icc (-B / 3) B ×ˢ Icc c d) := by
  obtain ⟨hs, hc, hss, hsc, hcs, hcc, hss_c, hsc_c, hcs_c, hcc_c,
    dh_s, dh_c, dhs_s, dhs_c, dhc_s, dhc_c⟩ := partials_of_contDiffOn_two hB hcd hh
  have hsum0 : (6 : ℝ) + -8 + 3 = 1 := by norm_num
  have hsum1 : (-6 : ℝ) + 16 + -9 = 1 := by norm_num
  have hsum1' : -(6 : ℝ) + -2 * -8 + -3 * 3 = 1 := by norm_num
  have hsum2 : (6 : ℝ) + -32 + 27 = 1 := by norm_num
  have hsum2' : -(-6 : ℝ) + -2 * 16 + -3 * -9 = 1 := by norm_num
  refine contDiffOn_two_of_partials (by linarith : -B / 3 < B) hcd
    (continuousOn_hestenesLeft2D hsum2 hB hss_c)
    (continuousOn_hestenesLeft2D hsum1 hB hsc_c)
    (continuousOn_hestenesLeft2D hsum1 hB hcs_c)
    (continuousOn_hestenesLeft2D hsum0 hB hcc_c)
    (fun p hp ↦ by
      have d1 : ∀ x ∈ Icc 0 B, HasDerivWithinAt (fun t ↦ h (t, p.2)) (hs (x, p.2)) (Icc 0 B) x :=
        fun x hx ↦ dh_s (x, p.2) ⟨hx, hp.2⟩
      convert hasDerivWithinAt_hestenesLeft hsum0 hsum1' hB d1 p.1 hp.1 using 2
      · rfl
      · dsimp only [hestenesLeft2D, hestenesLeft]
        split_ifs <;> ring)
    (fun p hp ↦ hasDerivWithinAt_hestenesLeft2D_snd hsum0 dh_c p hp)
    (fun p hp ↦ by
      have d1 : ∀ x ∈ Icc 0 B,
          HasDerivWithinAt (fun t ↦ hs (t, p.2)) (hss (x, p.2)) (Icc 0 B) x :=
        fun x hx ↦ dhs_s (x, p.2) ⟨hx, hp.2⟩
      convert hasDerivWithinAt_hestenesLeft hsum1 hsum2' hB d1 p.1 hp.1 using 2
      · rfl
      · dsimp only [hestenesLeft2D, hestenesLeft]
        split_ifs <;> ring)
    (fun p hp ↦ hasDerivWithinAt_hestenesLeft2D_snd hsum1 dhs_c p hp)
    (fun p hp ↦ by
      have d1 : ∀ x ∈ Icc 0 B,
          HasDerivWithinAt (fun t ↦ hc (t, p.2)) (hcs (x, p.2)) (Icc 0 B) x :=
        fun x hx ↦ dhc_s (x, p.2) ⟨hx, hp.2⟩
      convert hasDerivWithinAt_hestenesLeft hsum0 hsum1' hB d1 p.1 hp.1 using 2
      · rfl
      · dsimp only [hestenesLeft2D, hestenesLeft]
        split_ifs <;> ring)
    (fun p hp ↦ hasDerivWithinAt_hestenesLeft2D_snd hsum0 dhc_c p hp)

/-- Two-step 2D Hestenes reflection extending a function from `[0, 1]^2` to `[-1/3, 4/3]^2`. -/
def extendInS (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  hestenesLeft2D 6 (-8) 3 (fun q ↦ hestenesLeft2D 6 (-8) 3 h (1 - q.1, q.2)) (1 - p.1, p.2)

/-- Two-dimensional Hestenes reflection extending a function from `[0, 1]^2` to `[-1/3, 4/3]^2`. -/
def extend2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  extendInS (fun q ↦ extendInS (fun r ↦ f (Prod.swap r)) (Prod.swap q)) p

theorem extendInS_eq_on {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    extendInS h p = h p := by
  dsimp only [extendInS, hestenesLeft2D]
  rw [hestenesLeft_eq_of_nonneg _ (sub_nonneg.mpr hp.2), sub_sub_cancel 1 p.1,
    hestenesLeft_eq_of_nonneg _ hp.1]

theorem extend2D_eq_on {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    extend2D f p = f p := by
  rw [extend2D, extendInS_eq_on hp.1, extendInS_eq_on hp.2]
  rfl

theorem contDiffOn_extendInS {c d : ℝ} (hcd : c < d)
    {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Icc (0 : ℝ) 1 ×ˢ Icc c d)) :
    ContDiffOn ℝ 2 (extendInS h) (Icc (-1 / 3 : ℝ) (4 / 3) ×ˢ Icc c d) := by
  have h1 := contDiffOn_hestenesLeft2D zero_lt_one hcd hh
  let h_rev : ℝ × ℝ → ℝ := fun q ↦ hestenesLeft2D 6 (-8) 3 h (1 - q.1, q.2)
  have hrev_cd : ContDiffOn ℝ 2 h_rev (Icc (0 : ℝ) (4 / 3) ×ˢ Icc c d) := by
    have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (1 - q.1, q.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    exact h1.comp hmap.contDiffOn fun ⟨q1, q2⟩ hq ↦
      ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have h2 := contDiffOn_hestenesLeft2D (by norm_num : (0 : ℝ) < 4 / 3) hcd hrev_cd
  have hmap2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact h2.comp hmap2.contDiffOn fun ⟨p1, p2⟩ hp ↦
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

theorem contDiffOn_extend2D {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (extend2D f) (Icc (-1 / 3 : ℝ) (4 / 3) ×ˢ Icc (-1 / 3 : ℝ) (4 / 3)) := by
  have hswap : ContDiff ℝ 2 (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hf_swap : ContDiffOn ℝ 2 (fun r : ℝ × ℝ ↦ f (Prod.swap r))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hf.comp hswap.contDiffOn fun r hr ↦ ⟨hr.2, hr.1⟩
  have h1 := contDiffOn_extendInS zero_lt_one hf_swap
  have h2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦
      extendInS (fun r ↦ f (Prod.swap r)) (Prod.swap q))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 3 : ℝ) (4 / 3)) :=
    h1.comp hswap.contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  exact contDiffOn_extendInS (by norm_num : (-1 / 3 : ℝ) < 4 / 3) h2

end Hestenes2D

/-! ### 3. Smooth Compactly Supported Global Extensions via `ContDiffBump` -/

section BumpExtensions

/-- Smooth bump function on `ℝ` equal to `1` on `[0, 1]` and supported inside `(-1/4, 5/4)`. -/
def unitBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma unitBump_eq_one_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitBump x = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
  change x - 1 / 2 ≤ 1 / 2 ∧ 1 / 2 - x ≤ 1 / 2
  constructor <;> linarith [hx.1, hx.2]

private lemma unitBump_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo (-1 / 4 : ℝ) (5 / 4)) :
    unitBump x = 0 := by
  apply unitBump.zero_of_le_dist
  change (3 / 4 : ℝ) ≤ dist x (1 / 2)
  rw [Real.dist_eq]
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h | h
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

private lemma unitBump_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Icc (-1 / 4 : ℝ) (5 / 4)) :
    unitBump x = 0 :=
  unitBump_eq_zero_of_notMem_Ioo fun h ↦ hx (Ioo_subset_Icc_self h)

/-- Global `C^2`, compactly supported extension of `f : ℝ × ℝ → ℝ` matching `f` on `[0, 1]^2`. -/
def extendFlux (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  unitBump p.1 * unitBump p.2 * extend2D f p

/-- Global `C^2`, compactly supported extension of `a : ℝ → ℝ` matching `a` on `[0, 1]`. -/
def extendAdsorption (a : ℝ → ℝ) (c : ℝ) : ℝ :=
  unitBump c * extend1D a c

theorem extendFlux_eq_on {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    extendFlux f p = f p := by
  rw [extendFlux, unitBump_eq_one_of_mem_Icc hp.1, unitBump_eq_one_of_mem_Icc hp.2,
    one_mul, one_mul, extend2D_eq_on hp]

theorem extendAdsorption_eq_on {a : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    extendAdsorption a c = a c := by
  rw [extendAdsorption, unitBump_eq_one_of_mem_Icc hc, one_mul, extend1D_eq_on_Icc hc]

theorem extendFlux_support_subset {f : ℝ × ℝ → ℝ} :
    Function.support (extendFlux f) ⊆ Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4) := by
  intro p hp
  by_contra hnot
  rw [Function.mem_support] at hp
  simp only [mem_prod, not_and_or] at hnot
  rcases hnot with h1 | h2
  · rw [extendFlux, unitBump_eq_zero_of_notMem_Icc h1, zero_mul, zero_mul] at hp
    exact hp rfl
  · rw [extendFlux, unitBump_eq_zero_of_notMem_Icc h2, mul_zero, zero_mul] at hp
    exact hp rfl

theorem extendAdsorption_support_subset {a : ℝ → ℝ} :
    Function.support (extendAdsorption a) ⊆ Icc (-1 / 4 : ℝ) (5 / 4) := by
  intro c hc
  by_contra hnot
  rw [Function.mem_support] at hc
  rw [extendAdsorption, unitBump_eq_zero_of_notMem_Icc hnot, zero_mul] at hc
  exact hc rfl

theorem contDiff_extendFlux {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContDiff ℝ 2 (extendFlux f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let U₁ : Set (ℝ × ℝ) := Ioo (-1 / 3 : ℝ) (4 / 3) ×ˢ Ioo (-1 / 3 : ℝ) (4 / 3)
  let U₂ : Set (ℝ × ℝ) := (Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4))ᶜ
  have hU₁ : IsOpen U₁ := isOpen_Ioo.prod isOpen_Ioo
  have hU₂ : IsOpen U₂ := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hb_cd : ContDiff ℝ 2 unitBump := unitBump.contDiff (n := (2 : ℕ∞))
  by_cases hp1 : p ∈ U₁
  · have hsub : U₁ ⊆ Icc (-1 / 3 : ℝ) (4 / 3) ×ˢ Icc (-1 / 3 : ℝ) (4 / 3) :=
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hext : ContDiffOn ℝ 2 (extend2D f) U₁ := (contDiffOn_extend2D hf).mono hsub
    have hprod : ContDiffOn ℝ 2 (extendFlux f) U₁ :=
      ((hb_cd.comp contDiff_fst).contDiffOn.mul
        (hb_cd.comp contDiff_snd).contDiffOn).mul hext
    exact hprod.contDiffAt (hU₁.mem_nhds hp1)
  · have hp2 : p ∈ U₂ := by
      simp only [U₁, U₂, mem_compl_iff, mem_prod, mem_Ioo, mem_Icc, not_and_or, not_lt, not_le]
        at hp1 ⊢
      rcases hp1 with (h | h) | (h | h)
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hev : extendFlux f =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU₂.mem_nhds hp2] with q hq
      by_contra hne
      exact hq (extendFlux_support_subset (Function.mem_support.mpr hne))
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem contDiff_extendAdsorption {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a (Icc (0 : ℝ) 1)) :
    ContDiff ℝ 2 (extendAdsorption a) := by
  rw [contDiff_iff_contDiffAt]
  intro c
  let U₁ : Set ℝ := Ioo (-1 / 3 : ℝ) (4 / 3)
  let U₂ : Set ℝ := (Icc (-1 / 4 : ℝ) (5 / 4))ᶜ
  have hb_cd : ContDiff ℝ 2 unitBump := unitBump.contDiff (n := (2 : ℕ∞))
  by_cases hc1 : c ∈ U₁
  · have hext : ContDiffOn ℝ 2 (extend1D a) U₁ :=
      (contDiffOn_extend1D ha).mono Ioo_subset_Icc_self
    have hprod : ContDiffOn ℝ 2 (extendAdsorption a) U₁ :=
      hb_cd.contDiffOn.mul hext
    exact hprod.contDiffAt (isOpen_Ioo.mem_nhds hc1)
  · have hc2 : c ∈ U₂ := by
      simp only [U₁, U₂, mem_compl_iff, mem_Ioo, mem_Icc, not_and_or, not_lt, not_le] at hc1 ⊢
      rcases hc1 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hev : extendAdsorption a =ᶠ[𝓝 c] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc2] with y hy
      by_contra hne
      exact hy (extendAdsorption_support_subset (Function.mem_support.mpr hne))
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Global `C^1`, positive-bounded extension of `A : ℝ × ℝ → ℝ` matching `A` on `[0, 1]^2`. -/
theorem exists_extendCapillary {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    ∃ (Aext : ℝ × ℝ → ℝ) (m M : ℝ),
      ContDiff ℝ 1 Aext ∧
      0 < m ∧
      (∀ p : ℝ × ℝ, m ≤ Aext p ∧ Aext p ≤ M) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Aext p = A p) ∧
      (∀ p ∉ Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4), fderiv ℝ Aext p = 0) := by
  obtain ⟨m₀, M₀, hm₀, hA_bd⟩ := exists_bounds_of_capillaryAssumptions hA
  let S_big : Set (ℝ × ℝ) := Icc (-1 / 3 : ℝ) (4 / 3) ×ˢ Icc (-1 / 3 : ℝ) (4 / 3)
  let S_unit : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hu_big : UniqueDiffOn ℝ S_big :=
    (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))
  have hS_unit_sub : S_unit ⊆ S_big :=
    prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  have hu01 : UniqueDiffOn ℝ S_unit :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have h1eq : (1 : ℕ∞ω) = ((0 : ℕ∞) : ℕ∞ω) + 1 := rfl
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  have hsum0 : (6 : ℝ) + -8 + 3 = 1 := by norm_num
  have hsum1 : (-6 : ℝ) + 16 + -9 = 1 := by norm_num
  have hsum1' : -(6 : ℝ) + -2 * -8 + -3 * 3 = 1 := by norm_num
  have h0eq : ((0 : ℕ∞) : ℕ∞ω) = 0 := rfl
  -- Helper: 1-step left Hestenes preserves `ContDiffOn ℝ 1`
  have hleft1 : ∀ {B c d : ℝ} (hB : 0 < B) (hcd : c < d) {G Gs Gc : ℝ × ℝ → ℝ},
      ContinuousOn Gs (Icc 0 B ×ˢ Icc c d) → ContinuousOn Gc (Icc 0 B ×ˢ Icc c d) →
      (∀ p ∈ Icc 0 B ×ˢ Icc c d,
        HasDerivWithinAt (fun x ↦ G (x, p.2)) (Gs p) (Icc 0 B) p.1) →
      (∀ p ∈ Icc 0 B ×ˢ Icc c d,
        HasDerivWithinAt (fun y ↦ G (p.1, y)) (Gc p) (Icc c d) p.2) →
      ContDiffOn ℝ 1 (hestenesLeft2D 6 (-8) 3 G) (Icc (-B / 3) B ×ˢ Icc c d) := by
    intro B c d hB hcd G Gs Gc hGs_c hGc_c dGs dGc
    let S' : Set (ℝ × ℝ) := Icc (-B / 3) B ×ˢ Icc c d
    have huS' : UniqueDiffOn ℝ S' :=
      (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc hcd)
    let Hs' := hestenesLeft2D (-6) 16 (-9) Gs
    let Hc' := hestenesLeft2D 6 (-8) 3 Gc
    have hHs'_c : ContinuousOn Hs' S' := continuousOn_hestenesLeft2D hsum1 hB hGs_c
    have hHc'_c : ContinuousOn Hc' S' := continuousOn_hestenesLeft2D hsum0 hB hGc_c
    have hfderiv := hasFDerivWithinAt_prod_of_partials (convex_Icc (-B / 3) B) (convex_Icc c d)
      hHs'_c hHc'_c
      (fun p hp ↦ by
        refine (hasDerivWithinAt_hestenesLeft hsum0 hsum1' hB
          (fun x hx ↦ dGs (x, p.2) ⟨hx, hp.2⟩) p.1 hp.1).congr_deriv ?_
        dsimp only [Hs', hestenesLeft2D, hestenesLeft]
        split_ifs <;> ring)
      (fun p hp ↦ hasDerivWithinAt_hestenesLeft2D_snd hsum0 dGc p hp)
    rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huS']
    refine ⟨fun h ↦ absurd h (by decide), _, ?_, hfderiv⟩
    rw [h0eq, contDiffOn_zero]
    let G₁ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let G₂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (G₁.continuous.comp_continuousOn hHs'_c).add
      (G₂.continuous.comp_continuousOn hHc'_c)
  -- Helper: 2-step `s`-extension preserves `ContDiffOn ℝ 1`
  have hextS1 : ∀ {c d : ℝ} (hcd : c < d) {G : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 1 G (Icc (0 : ℝ) 1 ×ˢ Icc c d) →
      ContDiffOn ℝ 1 (extendInS G) (Icc (-1 / 3 : ℝ) (4 / 3) ×ˢ Icc c d) := by
    intro c d hcd G hG
    have huG : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc c d) :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hcd)
    rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huG] at hG
    rcases hG with ⟨_, G₁, hG₁_c, dhG⟩
    rw [h0eq, contDiffOn_zero] at hG₁_c
    have h1 := hleft1 zero_lt_one hcd
      ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hG₁_c)
      ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.comp_continuousOn hG₁_c)
      (fun p hp ↦ by
        have hd_line : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) e1 (Icc 0 1) p.1 :=
          (hasDerivWithinAt_id p.1 (Icc 0 1)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 1) p.2)
        exact (dhG p hp).comp_hasDerivWithinAt p.1 hd_line
          (fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦
            show (x, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d from ⟨hx, hp.2⟩))
      (fun p hp ↦ by
        have hd_line : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) e2 (Icc c d) p.2 :=
          (hasDerivWithinAt_const p.2 (Icc c d) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc c d))
        exact (dhG p hp).comp_hasDerivWithinAt p.2 hd_line
          (fun y (hy : y ∈ Icc c d) ↦
            show (p.1, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d from ⟨hp.1, hy⟩))
    let G_rev : ℝ × ℝ → ℝ := fun q ↦ hestenesLeft2D 6 (-8) 3 G (1 - q.1, q.2)
    have hmap : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (1 - q.1, q.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hrev_cd : ContDiffOn ℝ 1 G_rev (Icc (0 : ℝ) (4 / 3) ×ˢ Icc c d) :=
      h1.comp hmap.contDiffOn fun ⟨q1, q2⟩ hq ↦
        ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
    have hu_rev : UniqueDiffOn ℝ (Icc (0 : ℝ) (4 / 3) ×ˢ Icc c d) :=
      (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc hcd)
    rw [h1eq, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu_rev] at hrev_cd
    rcases hrev_cd with ⟨_, Gr₁, hGr₁_c, dhGr⟩
    rw [h0eq, contDiffOn_zero] at hGr₁_c
    have h2 := hleft1 (by norm_num : (0 : ℝ) < 4 / 3) hcd
      ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hGr₁_c)
      ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.comp_continuousOn hGr₁_c)
      (fun p hp ↦ by
        have hd_line : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) e1 (Icc 0 (4 / 3)) p.1 :=
          (hasDerivWithinAt_id p.1 (Icc 0 (4 / 3))).prodMk
            (hasDerivWithinAt_const p.1 (Icc 0 (4 / 3)) p.2)
        exact (dhGr p hp).comp_hasDerivWithinAt p.1 hd_line
          (fun x (hx : x ∈ Icc (0 : ℝ) (4 / 3)) ↦
            show (x, p.2) ∈ Icc (0 : ℝ) (4 / 3) ×ˢ Icc c d from ⟨hx, hp.2⟩))
      (fun p hp ↦ by
        have hd_line : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) e2 (Icc c d) p.2 :=
          (hasDerivWithinAt_const p.2 (Icc c d) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc c d))
        exact (dhGr p hp).comp_hasDerivWithinAt p.2 hd_line
          (fun y (hy : y ∈ Icc c d) ↦
            show (p.1, y) ∈ Icc (0 : ℝ) (4 / 3) ×ˢ Icc c d from ⟨hp.1, hy⟩))
    exact h2.comp hmap.contDiffOn fun ⟨p1, p2⟩ hp ↦
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hswap : ContDiff ℝ 1 (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hA_swap : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ A (Prod.swap r)) S_unit :=
    hA.1.comp hswap.contDiffOn fun r hr ↦ ⟨hr.2, hr.1⟩
  have h1 := hextS1 zero_lt_one hA_swap
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
      extendInS (fun r ↦ A (Prod.swap r)) (Prod.swap q))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 3 : ℝ) (4 / 3)) :=
    h1.comp hswap.contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hA2D : ContDiffOn ℝ 1 (extend2D A) S_big :=
    hextS1 (by norm_num : (-1 / 3 : ℝ) < 4 / 3) h2
  -- Choose `δ ∈ (0, 1/4)` so `extend2D A ≥ m₀ / 2` on `[-δ, 1 + δ]^2`
  have huc : UniformContinuousOn (extend2D A) S_big :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hA2D.continuousOn
  obtain ⟨δ₀, hδ₀, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (m₀ / 2) (half_pos hm₀)
  let δ : ℝ := min (1 / 8 : ℝ) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀)
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  let bumpA : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 2
      rOut := 1 / 2 + δ
      rIn_pos := by norm_num
      rIn_lt_rOut := by linarith }
  let χ : ℝ × ℝ → ℝ := fun p ↦ bumpA p.1 * bumpA p.2
  let Aext : ℝ × ℝ → ℝ := fun p ↦ (1 - χ p) * m₀ + χ p * extend2D A p
  have hS_big_comp : IsCompact S_big := isCompact_Icc.prod isCompact_Icc
  obtain ⟨pmax, _, hpmax⟩ := hS_big_comp.exists_isMaxOn
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hA2D.continuousOn
  let M : ℝ := max m₀ (extend2D A pmax)
  have hχ_zero : ∀ q : ℝ × ℝ, q ∉ Icc (-δ) (1 + δ) ×ˢ Icc (-δ) (1 + δ) → χ q = 0 := by
    intro q hq
    have hb_out : ∀ x : ℝ, x ∉ Icc (-δ) (1 + δ) → bumpA x = 0 := by
      intro x hx
      apply bumpA.zero_of_le_dist
      change (1 / 2 + δ : ℝ) ≤ dist x (1 / 2)
      rw [Real.dist_eq]
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    simp only [mem_prod, not_and_or] at hq
    rcases hq with h | h
    · simp [χ, hb_out q.1 h]
    · simp [χ, hb_out q.2 h]
  refine ⟨Aext, m₀ / 2, M, ?_, half_pos hm₀, fun p ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    let U₁ : Set (ℝ × ℝ) := Ioo (-1 / 3 : ℝ) (4 / 3) ×ˢ Ioo (-1 / 3 : ℝ) (4 / 3)
    let U₂ : Set (ℝ × ℝ) := (Icc (-δ) (1 + δ) ×ˢ Icc (-δ) (1 + δ))ᶜ
    by_cases hp1 : p ∈ U₁
    · have hext : ContDiffOn ℝ 1 (extend2D A) U₁ :=
        hA2D.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hbA : ContDiff ℝ 1 bumpA := bumpA.contDiff (n := (1 : ℕ∞))
      have hχ : ContDiff ℝ 1 χ :=
        (hbA.comp contDiff_fst).mul (hbA.comp contDiff_snd)
      have hprod : ContDiffOn ℝ 1 Aext U₁ :=
        ((contDiff_const.sub hχ).contDiffOn.mul contDiffOn_const).add (hχ.contDiffOn.mul hext)
      exact hprod.contDiffAt (isOpen_Ioo.prod isOpen_Ioo |>.mem_nhds hp1)
    · have hp2 : p ∈ U₂ := by
        simp only [U₁, U₂, mem_compl_iff, mem_prod, mem_Ioo, mem_Icc, not_and_or, not_lt, not_le]
          at hp1 ⊢
        rcases hp1 with (h | h) | (h | h)
        · exact Or.inl (Or.inl (by linarith))
        · exact Or.inl (Or.inr (by linarith))
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
      have hev : Aext =ᶠ[𝓝 p] fun _ ↦ m₀ := by
        filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hp2] with q hq
        simp [Aext, hχ_zero q hq]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hχ_nn : 0 ≤ χ p := mul_nonneg (bumpA.nonneg (x := p.1)) (bumpA.nonneg (x := p.2))
    have hχ_le : χ p ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (bumpA.le_one (x := p.2)) (bumpA.nonneg (x := p.1))).trans_eq
        (mul_one (bumpA p.1))).trans (bumpA.le_one (x := p.1))
    by_cases hpδ : p ∈ Icc (-δ) (1 + δ) ×ˢ Icc (-δ) (1 + δ)
    · have hp_big : p ∈ S_big :=
        ⟨⟨by linarith [hpδ.1.1], by linarith [hpδ.1.2]⟩,
          ⟨by linarith [hpδ.2.1], by linarith [hpδ.2.2]⟩⟩
      let q : ℝ × ℝ := (min (max p.1 0) 1, min (max p.2 0) 1)
      have hq_unit : q ∈ S_unit :=
        ⟨⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩,
          ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
      have hdist_pq : dist p q < δ₀ := by
        have hclamp : ∀ x : ℝ, x ∈ Icc (-δ) (1 + δ) → |x - min (max x 0) 1| ≤ δ := by
          intro x hx
          rcases le_total x 0 with h0 | h0
          · have hmax : max x 0 = 0 := max_eq_right h0
            have hmin : min (max x 0) 1 = 0 := by rw [hmax]; exact min_eq_left zero_le_one
            rw [hmin, sub_zero, abs_of_nonpos h0]
            linarith [hx.1]
          · rcases le_total x 1 with h1' | h1'
            · have hmax : max x 0 = x := max_eq_left h0
              have hmin : min (max x 0) 1 = x := by rw [hmax]; exact min_eq_left h1'
              rw [hmin, sub_self, abs_zero]
              exact hδ_pos.le
            · have hmax : max x 0 = x := max_eq_left h0
              have hmin : min (max x 0) 1 = 1 := by rw [hmax]; exact min_eq_right h1'
              rw [hmin, abs_of_nonneg (sub_nonneg.mpr h1')]
              linarith [hx.2]
        change max |p.1 - q.1| |p.2 - q.2| < δ₀
        exact (max_le (hclamp p.1 hpδ.1) (hclamp p.2 hpδ.2)).trans_lt
          (by linarith [min_le_right (1 / 8 : ℝ) (δ₀ / 2)])
      have hdiff := hdist p hp_big q (hS_unit_sub hq_unit) hdist_pq
      rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
      have hAq : m₀ ≤ extend2D A q := by
        rw [extend2D_eq_on hq_unit]
        exact (hA_bd q hq_unit).1
      have hAp_lo : m₀ / 2 ≤ extend2D A p := by linarith
      have hAp_hi : extend2D A p ≤ extend2D A pmax := hpmax hp_big
      refine ⟨?_, ?_⟩
      · calc m₀ / 2 = (1 - χ p) * (m₀ / 2) + χ p * (m₀ / 2) := by ring
          _ ≤ (1 - χ p) * m₀ + χ p * extend2D A p :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hχ_le))
                (mul_le_mul_of_nonneg_left hAp_lo hχ_nn)
      · calc (1 - χ p) * m₀ + χ p * extend2D A p
            ≤ (1 - χ p) * M + χ p * M :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hχ_le))
                (mul_le_mul_of_nonneg_left (hAp_hi.trans (le_max_right _ _)) hχ_nn)
          _ = M := by ring
    · simp only [Aext, hχ_zero p hpδ, sub_zero, one_mul, zero_mul, add_zero]
      exact ⟨by linarith, le_max_left _ _⟩
  · have hb1 : bumpA p.1 = 1 := bumpA.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [hp.1.1, hp.1.2])
    have hb2 : bumpA p.2 = 1 := bumpA.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [hp.2.1, hp.2.2])
    have hχ1 : χ p = 1 := by simp [χ, hb1, hb2]
    simp [Aext, hχ1, extend2D_eq_on hp]
  · have hp_out : p ∈ (Icc (-1 / 4 : ℝ) (5 / 4) ×ˢ Icc (-1 / 4 : ℝ) (5 / 4))ᶜ := hp
    have hev : Aext =ᶠ[𝓝 p] fun _ ↦ m₀ := by
      filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hp_out] with q hq
      have hqδ : q ∉ Icc (-δ) (1 + δ) ×ˢ Icc (-δ) (1 + δ) := fun h ↦
        hq ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
          ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
      simp [Aext, hχ_zero q hqδ]
    rw [hev.fderiv_eq, fderiv_const_apply]

end BumpExtensions

end Papers.arxiv_2111_15001
