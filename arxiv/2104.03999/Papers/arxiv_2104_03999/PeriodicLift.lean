module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_03999.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Circle-Lift Extensions and Piecewise Affine Calculus (`arXiv:2104.03999`)

1-equivariant periodic extensions of functions on `[0, 1]` to `ℝ`, local derivative and turning
point criteria for piecewise affine lifts, surjectivity via unit-span, and dense avoidance
selection in `qPiSet` and `ℚ`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03999».periodicLiftExt`,
  `Papers.«arxiv-2104.03999».periodicLiftExt_add_one`,
  `Papers.«arxiv-2104.03999».periodicLiftExt_add_int`,
  `Papers.«arxiv-2104.03999».periodicLiftExt_eq_of_mem_Ico`,
  `Papers.«arxiv-2104.03999».periodicLiftExt_eq_of_mem_Icc`,
  `Papers.«arxiv-2104.03999».continuous_periodicLiftExt`: 1-equivariant extension of a map on
  `[0, 1]` with endpoint step `g 1 = g 0 + d`.
- `Papers.«arxiv-2104.03999».isPiecewiseAffineLift_periodicLiftExt`,
  `Papers.«arxiv-2104.03999».isOntoCircleLift_of_span_ge_one`: criteria for `IsPiecewiseAffineLift`
  and `IsOntoCircleLift`.
- `Papers.«arxiv-2104.03999».exists_qPiSet_mem_Ioo_avoiding`,
  `Papers.«arxiv-2104.03999».exists_rat_mem_Ioo_avoiding`: avoidance selection in open intervals.

## Source correspondence

- `main.tex`:
  - Sections 2.2 and 3.2 (`\label{r:1}`, `\label{e:41}`, `\label{l:7}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter Set
open scoped Topology

section PeriodicLiftAndCalculusHelpers

/-- Integer-equivariant periodic extension of a map `g : ℝ → ℝ` from `[0, 1)` to `ℝ` with
degree `d : ℤ`, defined by `g (Int.fract x) + ⌊x⌋ * d`. -/
noncomputable def periodicLiftExt (g : ℝ → ℝ) (d : ℤ) (x : ℝ) : ℝ :=
  g (Int.fract x) + (⌊x⌋ : ℝ) * (d : ℝ)

/-- Definitional equality for `periodicLiftExt`. -/
lemma periodicLiftExt_def (g : ℝ → ℝ) (d : ℤ) (x : ℝ) :
    periodicLiftExt g d x = g (Int.fract x) + (⌊x⌋ : ℝ) * (d : ℝ) := by
  rfl

/-- Translation by `1` shifts `periodicLiftExt g d` by `d`. -/
@[simp]
lemma periodicLiftExt_add_one (g : ℝ → ℝ) (d : ℤ) (x : ℝ) :
    periodicLiftExt g d (x + 1) = periodicLiftExt g d x + (d : ℝ) := by
  rw [periodicLiftExt_def, periodicLiftExt_def, Int.fract_add_one,
    show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
  push_cast
  ring

/-- Translation by any integer `k : ℤ` shifts `periodicLiftExt g d` by `k * d`. -/
theorem periodicLiftExt_add_int (g : ℝ → ℝ) (d : ℤ) (x : ℝ) (k : ℤ) :
    periodicLiftExt g d (x + k) = periodicLiftExt g d x + (k : ℝ) * (d : ℝ) := by
  rw [periodicLiftExt_def, periodicLiftExt_def, Int.fract_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

/-- On `[0, 1)`, `periodicLiftExt g d` agrees with `g`. -/
theorem periodicLiftExt_eq_of_mem_Ico (g : ℝ → ℝ) (d : ℤ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    periodicLiftExt g d x = g x := by
  rw [periodicLiftExt_def, Int.floor_eq_zero_iff.mpr hx, Int.fract_eq_self.mpr hx]
  simp

/-- On `[0, 1]`, `periodicLiftExt g d` agrees with `g` whenever `g 1 = g 0 + d`. -/
theorem periodicLiftExt_eq_of_mem_Icc {g : ℝ → ℝ} {d : ℤ} (hdeg : g 1 = g 0 + d)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : periodicLiftExt g d x = g x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [periodicLiftExt_def, hdeg]
  · exact periodicLiftExt_eq_of_mem_Ico g d ⟨hx.1, hlt⟩

/-- `periodicLiftExt g d` is continuous on `ℝ` whenever `g` is continuous on `[0, 1]` and
`g 1 = g 0 + d`. -/
theorem continuous_periodicLiftExt {g : ℝ → ℝ} {d : ℤ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hdeg : g 1 = g 0 + d) : Continuous (periodicLiftExt g d) := by
  have hcont_zero : ContinuousAt (periodicLiftExt g d) 0 := by
    have hR : ContinuousWithinAt (periodicLiftExt g d) (Set.Ici 0) 0 :=
      ((hg 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE zero_lt_one)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE (zero_lt_one (α := ℝ)))
          fun x hx ↦ periodicLiftExt_eq_of_mem_Ico g d hx)
        (periodicLiftExt_eq_of_mem_Ico g d ⟨le_rfl, zero_lt_one⟩)
    have hL : ContinuousWithinAt (periodicLiftExt g d) (Set.Iic 0) 0 := by
      have hg1 : ContinuousWithinAt g (Set.Iic 1) (0 + 1) := by
        simpa using (hg 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
      have hcomp : ContinuousWithinAt (fun x : ℝ ↦ g (x + 1)) (Set.Iic 0) 0 :=
        ContinuousWithinAt.comp (g := g) (f := fun t : ℝ ↦ t + 1) hg1
          (continuousWithinAt_id.add continuousWithinAt_const)
          (fun t ht ↦ show t + 1 ≤ 1 from by linarith [Set.mem_Iic.mp ht])
      refine (hcomp.sub (continuousWithinAt_const (b := (d : ℝ)))).congr_of_eventuallyEq ?_
        ((periodicLiftExt_eq_of_mem_Ico g d ⟨le_rfl, zero_lt_one⟩).trans
          (by simp only [Pi.sub_apply, zero_add, hdeg, add_sub_cancel_right]))
      filter_upwards [Ioc_mem_nhdsLE (show (-1 : ℝ) < 0 by norm_num)] with x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hxlt
      · exact (periodicLiftExt_eq_of_mem_Ico g d ⟨le_rfl, zero_lt_one⟩).trans
          (by simp only [Pi.sub_apply, zero_add, hdeg, add_sub_cancel_right])
      · have hshift := periodicLiftExt_add_one g d x
        rw [periodicLiftExt_eq_of_mem_Ico g d ⟨by linarith [hx.1], by linarith⟩] at hshift
        dsimp only [Pi.sub_apply]
        linarith
    exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxint : x = (⌊x⌋ : ℝ)
  · rw [hxint]
    have hrew : periodicLiftExt g d =
        fun t : ℝ ↦ periodicLiftExt g d (t - ⌊x⌋) + (⌊x⌋ : ℝ) * d := funext fun t ↦ by
      have := periodicLiftExt_add_int g d (t - ⌊x⌋) ⌊x⌋
      rwa [sub_add_cancel] at this
    rw [hrew]
    exact (ContinuousAt.comp (g := periodicLiftExt g d) (f := fun t : ℝ ↦ t - (⌊x⌋ : ℝ))
      (by simpa using hcont_zero) (continuousAt_id.sub continuousAt_const)).add continuousAt_const
  · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hxint)
    have hgt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hev : (fun t : ℝ ↦ g (t - ⌊x⌋) + (⌊x⌋ : ℝ) * d) =ᶠ[𝓝 x] periodicLiftExt g d := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt, hgt⟩] with t ht
      have ht01 : t - ⌊x⌋ ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
      have h := periodicLiftExt_add_int g d (t - ⌊x⌋) ⌊x⌋
      rw [sub_add_cancel, periodicLiftExt_eq_of_mem_Ico g d ht01] at h
      exact h.symm
    have hx01 : x - ⌊x⌋ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hg_at : ContinuousAt g (x - (⌊x⌋ : ℝ)) :=
      (hg (x - ⌊x⌋) (Ioo_subset_Icc_self hx01)).continuousAt (Icc_mem_nhds hx01.1 hx01.2)
    exact ((ContinuousAt.comp (g := g) (f := fun t : ℝ ↦ t - (⌊x⌋ : ℝ)) hg_at
      (continuousAt_id.sub continuousAt_const)).add continuousAt_const).congr hev

/-- Derivative of an affine function `t ↦ c + m * (t - a)` at `x`. -/
theorem hasDerivAt_affine_local (c m a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + m * (t - a)) m x := by
  convert (((hasDerivAt_id' x).sub_const a).const_mul m).const_add c using 1
  simp

/-- Differentiability and derivative value of an affine function on `(a, b)`. -/
theorem differentiableAt_and_deriv_of_affine_Ioo {F : ℝ → ℝ} {a b c m x : ℝ}
    (hx : x ∈ Set.Ioo a b) (hF : ∀ t ∈ Set.Ioo a b, F t = c + m * (t - a)) :
    DifferentiableAt ℝ F x ∧ deriv F x = m :=
  let hd := (hasDerivAt_affine_local c m a x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hF)
  ⟨hd.differentiableAt, hd.deriv⟩

/-- Equality of left and right slopes when `F` is differentiable at an interior breakpoint `x₀`. -/
theorem deriv_at_subdivision_node_local {F : ℝ → ℝ} {a x₀ b c₁ c₂ m₁ m₂ : ℝ}
    (hax : a < x₀) (hxb : x₀ < b)
    (hleft : ∀ x ∈ Set.Icc a x₀, F x = c₁ + m₁ * (x - a))
    (hright : ∀ x ∈ Set.Icc x₀ b, F x = c₂ + m₂ * (x - x₀))
    (hdiff : DifferentiableAt ℝ F x₀) : m₁ = deriv F x₀ ∧ m₂ = deriv F x₀ := by
  have hL : HasDerivWithinAt F m₁ (Set.Icc a x₀) x₀ :=
    (hasDerivAt_affine_local c₁ m₁ a x₀).hasDerivWithinAt.congr hleft (hleft x₀ ⟨hax.le, le_rfl⟩)
  have hR : HasDerivWithinAt F m₂ (Set.Icc x₀ b) x₀ :=
    (hasDerivAt_affine_local c₂ m₂ x₀ x₀).hasDerivWithinAt.congr hright (hright x₀ ⟨le_rfl, hxb.le⟩)
  exact ⟨((uniqueDiffOn_Icc hax x₀ ⟨hax.le, le_rfl⟩).eq_deriv (Set.Icc a x₀)
      hdiff.hasDerivAt.hasDerivWithinAt hL).symm,
    ((uniqueDiffOn_Icc hxb x₀ ⟨le_rfl, hxb.le⟩).eq_deriv (Set.Icc x₀ b)
      hdiff.hasDerivAt.hasDerivWithinAt hR).symm⟩

/-- Distinct left and right affine slopes witness non-differentiability at `x₀`. -/
theorem not_differentiableAt_of_two_slopes {F : ℝ → ℝ} {a x₀ b c₁ c₂ m₁ m₂ : ℝ}
    (hax : a < x₀) (hxb : x₀ < b) (hne : m₁ ≠ m₂)
    (hleft : ∀ t ∈ Set.Icc a x₀, F t = c₁ + m₁ * (t - a))
    (hright : ∀ t ∈ Set.Icc x₀ b, F t = c₂ + m₂ * (t - x₀)) : ¬ DifferentiableAt ℝ F x₀ :=
  fun hdiff ↦ let hd := deriv_at_subdivision_node_local hax hxb hleft hright hdiff
    hne (hd.1.trans hd.2.symm)

/-- Opposite-sign left and right affine slopes witness a local extremum at `x₀`. -/
theorem isLocalExtr_of_opposite_slopes {F : ℝ → ℝ} {a x₀ b c₁ c₂ m₁ m₂ : ℝ}
    (hax : a < x₀) (hxb : x₀ < b) (hopp : m₁ * m₂ < 0)
    (hleft : ∀ t ∈ Set.Icc a x₀, F t = c₁ + m₁ * (t - a))
    (hright : ∀ t ∈ Set.Icc x₀ b, F t = c₂ + m₂ * (t - x₀)) : IsLocalExtr F x₀ := by
  have hx0 : F x₀ = c₂ := by simpa using hright x₀ ⟨le_rfl, hxb.le⟩
  have hx0' : c₁ + m₁ * (x₀ - a) = c₂ := (hleft x₀ ⟨hax.le, le_rfl⟩).symm.trans hx0
  have hmem : Set.Ioo a b ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds ⟨hax, hxb⟩
  rcases mul_neg_iff.mp hopp with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
  · refine Or.inr (Filter.eventually_of_mem hmem fun t ht ↦ ?_)
    rcases le_or_gt t x₀ with htx | hxt
    · rw [hleft t ⟨ht.1.le, htx⟩, hx0, ← hx0']
      nlinarith
    · rw [hright t ⟨hxt.le, ht.2.le⟩, hx0]
      nlinarith
  · refine Or.inl (Filter.eventually_of_mem hmem fun t ht ↦ ?_)
    rcases le_or_gt t x₀ with htx | hxt
    · rw [hleft t ⟨ht.1.le, htx⟩, hx0, ← hx0']
      nlinarith
    · rw [hright t ⟨hxt.le, ht.2.le⟩, hx0]
      nlinarith

/-- Matching boundary slopes on `[0, a]` and `[b, 1]` ensure differentiability of
`periodicLiftExt g d` at `0` and `1` with derivative `m`. -/
theorem differentiableAt_periodicLiftExt_zero_one {g : ℝ → ℝ} {d : ℤ} {a b m : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hdeg : g 1 = g 0 + d)
    (hL : ∀ t ∈ Set.Icc 0 a, g t = g 0 + m * t)
    (hR : ∀ t ∈ Set.Icc b 1, g t = g 1 + m * (t - 1)) :
    (DifferentiableAt ℝ (periodicLiftExt g d) 0 ∧ deriv (periodicLiftExt g d) 0 = m) ∧
    (DifferentiableAt ℝ (periodicLiftExt g d) 1 ∧ deriv (periodicLiftExt g d) 1 = m) := by
  have h0_fn : ∀ t ∈ Set.Ioo (b - 1) a, periodicLiftExt g d t = g 0 + m * t := fun t ht ↦ by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [periodicLiftExt_eq_of_mem_Ico g d ⟨ht0, ht.2.trans ha1⟩, hL t ⟨ht0, ht.2.le⟩]
    · have hshift := periodicLiftExt_add_one g d t
      rw [periodicLiftExt_eq_of_mem_Ico g d ⟨by linarith [ht.1, hb0], by linarith⟩,
        hR (t + 1) ⟨by linarith [ht.1], by linarith⟩, hdeg] at hshift
      linarith
  have h0 : HasDerivAt (periodicLiftExt g d) m 0 :=
    (hasDerivAt_affine_local (g 0) m 0 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨show b - 1 < 0 by linarith, ha0⟩)
        fun t ht ↦ by simpa only [sub_zero] using h0_fn t ht)
  have h1 : HasDerivAt (periodicLiftExt g d) m 1 := by
    refine (hasDerivAt_affine_local (g 1) m 1 1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hb1, show (1 : ℝ) < 1 + a by linarith⟩] with t ht
    have hshift := periodicLiftExt_add_one g d (t - 1)
    rw [sub_add_cancel] at hshift
    rw [hshift, h0_fn (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩, hdeg]
    ring
  exact ⟨⟨h0.differentiableAt, h0.deriv⟩, ⟨h1.differentiableAt, h1.deriv⟩⟩

/-- Criterion for `IsPiecewiseAffineLift (periodicLiftExt g d)` from a subdivision of `[0, 1]`. -/
theorem isPiecewiseAffineLift_periodicLiftExt {g : ℝ → ℝ} {d : ℤ} {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1) (hm : ∀ k : Fin (N + 1), m k ≠ 0)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hdeg : g 1 = g 0 + d)
    (haff : ∀ k : Fin (N + 1), ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
      g x = g (s k.castSucc) + m k * (x - s k.castSucc)) :
    IsPiecewiseAffineLift (periodicLiftExt g d) := by
  rw [isPiecewiseAffineLift_iff]
  refine ⟨continuous_periodicLiftExt hg hdeg,
    ⟨d, periodicLiftExt_add_one g d⟩, N, s, m, hs, fun k ↦ ⟨hm k, fun x hx ↦ ?_⟩⟩
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hs.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hx.1,
     hx.2.trans (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
  rw [periodicLiftExt_eq_of_mem_Icc hdeg hx01,
    periodicLiftExt_eq_of_mem_Icc hdeg (hs.isIntervalSubdivision.mem_Icc k.castSucc)]
  exact haff k x hx

/-- Any continuous integer-equivariant function spanning at least `1` projects to a surjective
circle map (`IsOntoCircleLift`). -/
theorem isOntoCircleLift_of_span_ge_one {F : ℝ → ℝ} (hF : Continuous F) {d : ℤ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) {a b : ℝ} (hspan : 1 ≤ F b - F a) :
    IsOntoCircleLift F := by
  rw [isOntoCircleLift_iff]
  have hlift : IsCircleMapLift F (liftToCircleMap F hF hdeg) :=
    (funext (liftToCircleMap_apply F hF hdeg)).symm ▸ isCircleMapLift_liftToCircle hF hdeg
  refine ⟨liftToCircleMap F hF hdeg, hlift, fun z ↦ ?_⟩
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  let k : ℤ := ⌈F a - r⌉
  have hy_Icc : r + k ∈ Set.Icc (F a) (F b) :=
    ⟨by linarith [Int.le_ceil (F a - r)], by linarith [Int.ceil_lt_add_one (F a - r)]⟩
  obtain ⟨x, _, hFx⟩ := intermediate_value_uIcc hF.continuousOn (Set.Icc_subset_uIcc hy_Icc)
  refine ⟨(x : UnitAddCircle), ?_⟩
  rw [liftToCircleMap_apply, liftToCircle_coe F d hdeg x, hFx, UnitAddCircle.coe_add_int r k]
  exact AddCircle.coe_equivIco

private lemma exists_mem_Ioo_avoiding {S : Set ℝ}
    (hd : ∀ u v : ℝ, u < v → ∃ x ∈ Set.Ioo u v, x ∈ S)
    {a b : ℝ} (hab : a < b) (bad : Finset ℝ) :
    ∃ u ∈ Set.Ioo a b, u ∈ S ∧ u ∉ bad := by
  classical
  let bad' := bad.filter (· ∈ Set.Ioo a b)
  let b' := if h : bad'.Nonempty then bad'.min' h else b
  have hab' : a < b' := by
    dsimp only [b']
    split_ifs with h
    exacts [(Finset.mem_filter.mp (bad'.min'_mem h)).2.1, hab]
  have hbb' : b' ≤ b := by
    dsimp only [b']
    split_ifs with h
    exacts [(Finset.mem_filter.mp (bad'.min'_mem h)).2.2.le, le_rfl]
  obtain ⟨u, hu, huS⟩ := hd a b' hab'
  refine ⟨u, ⟨hu.1, hu.2.trans_le hbb'⟩, huS, fun hub ↦ ?_⟩
  have hu' : u ∈ bad' := Finset.mem_filter.mpr ⟨hub, hu.1, hu.2.trans_le hbb'⟩
  have hle : b' ≤ u := by
    have hne : bad'.Nonempty := ⟨u, hu'⟩
    simpa [b', hne] using bad'.min'_le u hu'
  linarith [hu.2]

/-- Select an element of `qPiSet ∩ (a, b)` avoiding any finite set `bad`. -/
theorem exists_qPiSet_mem_Ioo_avoiding {a b : ℝ} (hab : a < b) (bad : Finset ℝ) :
    ∃ u ∈ Set.Ioo a b, u ∈ qPiSet ∧ u ∉ bad :=
  exists_mem_Ioo_avoiding (fun u v huv ↦ by
    obtain ⟨x, hx, hxq⟩ := Metric.dense_iff.mp dense_qPiSet ((u + v) / 2) ((v - u) / 2)
      (half_pos (sub_pos.mpr huv))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨x, ⟨by linarith, by linarith⟩, hxq⟩) hab bad

/-- Select a rational in `(a, b)` avoiding any finite set `bad : Finset ℚ`. -/
theorem exists_rat_mem_Ioo_avoiding {a b : ℝ} (hab : a < b) (bad : Finset ℚ) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo a b ∧ q ∉ bad := by
  classical
  obtain ⟨u, hu, ⟨q, rfl⟩, hnot⟩ := exists_mem_Ioo_avoiding (S := Set.range ((↑) : ℚ → ℝ))
    (fun u v huv ↦ let ⟨q, h1, h2⟩ := exists_rat_btwn huv; ⟨(q : ℝ), ⟨h1, h2⟩, q, rfl⟩)
    hab (bad.image ((↑) : ℚ → ℝ))
  exact ⟨q, hu, fun hq ↦ hnot (Finset.mem_image_of_mem _ hq)⟩

end PeriodicLiftAndCalculusHelpers

end Papers.arxiv_2104_03999
