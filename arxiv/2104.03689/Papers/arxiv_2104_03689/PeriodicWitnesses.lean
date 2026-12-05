/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import Papers.arxiv_2104_03689.ExtremalTriples
public import Papers.arxiv_2104_03689.SuperlevelConvexity
public import Papers.arxiv_2104_03689.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic 2D Standing-Hypothesis Witness (`arXiv:2104.03689v2`)

Constructs a genuinely `(2πℤ)²`-periodic 2-dimensional droplet `periodicCosDroplet` and a
smooth non-degenerate double-well potential `periodicDoubleWell` on the torus `𝕋_{2π}²` (`d = 2`,
`p = 2π`, `φ = 1 / 64`, `lamPhi = 0`, `lamOmega = 0`, `c_* = 1 / 2`) simultaneously satisfying:

* `IsDoubleWellPotential periodicDoubleWell`
* `IsPhaseCutoff (1 / 64) standardPhaseCutoff`
* `IsTorusPeriodic 2 (2 * Real.pi) periodicCosDroplet`
* `SatisfiesUniformBounds (2 * Real.pi) (1 / 64) periodicCosDroplet`
* `IsSteinerSymmetricAtOrigin (2 * Real.pi) periodicCosDroplet`
* `SatisfiesCahnHilliardEL (2 * Real.pi) (1 / 64) 0 0 periodicDoubleWell standardPhaseCutoff
  periodicCosDroplet`
* `HypothesisH1 (2 * Real.pi) periodicCosDroplet (1 / 2)`
* Superharmonicity `Δ periodicCosDroplet x ≤ 0` on `S_{1/2}`

This shows that `periodic_standing_hypotheses_witness_2d` satisfies all listed Section 4.1 PDE,
double-well, phase-cutoff, periodicity, uniform-bound, Steiner-symmetry, and `(H1)` hypotheses
simultaneously even for genuinely periodic functions on the flat torus (excluding `HypothesisH2`
and the prescribed-mean / volume-constraint membership in `X_{ω,φ}`, since `periodicCosDroplet` has
average `0 ≠ -1 + 1 / 64`, whereas `nonconstant_mem_volumeConstrainedSpace_2d` in `Witnesses`
separately witnesses `VolumeConstrainedSpace`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_03689

open InnerProductSpace Laplacian Metric Set Filter Topology
open scoped ContDiff Laplacian

/-- Switching threshold `(511 / 512)²` for blending the linear-EL quadratic core into the
double-well outer profile `periodicWellProfile`. -/
def periodicWellCut : ℝ :=
  (511 / 512 : ℝ) ^ 2

/-- Radial well profile in `t = s²` smoothly interpolating from `(1 / 64)² * (1 - t / 2)` on
`t ≤ (511 / 512)²` to `(t - 1)²` on `t ≥ 1`. -/
def periodicWellProfile (t : ℝ) : ℝ :=
  let α := Real.smoothTransition ((t - periodicWellCut) / (1 - periodicWellCut))
  (1 - α) * ((1 / 64 : ℝ) ^ 2 * (1 - t / 2)) + α * (t - 1) ^ 2

/-- Smooth double-well potential `G(s) = periodicWellProfile (s²)` satisfying
`G'(s) = -(1 / 64)² * s` for `|s| < 511 / 512`. -/
def periodicDoubleWell (s : ℝ) : ℝ :=
  periodicWellProfile (s ^ 2)

/-- Smooth `(2πℤ)²`-periodic 2D cosine droplet
`u(x) = (255 / 256) * (cos(x₀) + cos(x₁)) / 2` on `Q_{2π} = (-π, π)²`. -/
def periodicCosDroplet (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (255 / 256 : ℝ) * (Real.cos (x 0) + Real.cos (x 1)) / 2

/-- Verification that `periodicDoubleWell` satisfies `IsDoubleWellPotential`. -/
theorem isDoubleWellPotential_periodicDoubleWell :
    IsDoubleWellPotential periodicDoubleWell := by
  let αfn : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - periodicWellCut) / (1 - periodicWellCut))
  let A : ℝ → ℝ := fun t ↦ (1 / 64 : ℝ) ^ 2 * (1 - t / 2)
  let B : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hden : 0 < 1 - periodicWellCut := by norm_num [periodicWellCut]
  have hα_cd : ContDiff ℝ ∞ αfn :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hprof_cd : ContDiff ℝ ∞ periodicWellProfile :=
    ((contDiff_const.sub hα_cd).mul (contDiff_const.mul (contDiff_const.sub
      (contDiff_id.div_const 2)))).add (hα_cd.mul ((contDiff_id.sub contDiff_const).pow 2))
  have hG_cd : ContDiff ℝ ∞ periodicDoubleWell := hprof_cd.comp (contDiff_id.pow 2)
  have hα_mono : Monotone αfn := fun t₁ t₂ hle ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hden.le)
  have hα_deriv_nn : ∀ t : ℝ, 0 ≤ deriv αfn t := fun t ↦ by
    have hd := (hα_cd.differentiable (by simp) t).hasDerivAt.tendsto_slope_zero
    have hgt := hd.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne')
    refine ge_of_tendsto hgt (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh ↦ ?_))
    have hnonneg : 0 ≤ αfn (t + h) - αfn t := sub_nonneg.mpr (hα_mono (by linarith [hh.out]))
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hh.out.le) hnonneg
  have hα_deriv_cut : ∀ t ≤ periodicWellCut, deriv αfn t = 0 := fun t ht ↦ by
    have heq : Set.EqOn αfn (fun _ ↦ (0 : ℝ)) (Iic periodicWellCut) := fun s hs ↦ by
      dsimp only [αfn]
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hden.le)
    have hconst := (hasDerivWithinAt_const t (Iic periodicWellCut) (0 : ℝ)).congr heq (heq ht)
    have h1 := hconst.derivWithin (uniqueDiffOn_Iic periodicWellCut t ht)
    rwa [(hα_cd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Iic periodicWellCut t ht)] at h1
  have hprof_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, deriv periodicWellProfile t ≤ 0 := fun t ht ↦ by
    have hα_diff := (hα_cd.differentiable (by simp) t).hasDerivAt
    have hA_diff : HasDerivAt A (-((1 / 64 : ℝ) ^ 2 / 2)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)
      refine (h1.const_mul ((1 / 64 : ℝ) ^ 2)).congr_deriv ?_
      ring
    have hB_diff : HasDerivAt B (2 * (t - 1)) t := by
      have h1 := ((hasDerivAt_id t).sub_const 1).pow 2
      refine h1.congr_deriv ?_
      simp only [id_eq]
      ring
    have hprof_diff := (((hasDerivAt_const t (1 : ℝ)).sub hα_diff).mul hA_diff).add
      (hα_diff.mul hB_diff)
    have hprof_eq : periodicWellProfile = ((fun _ ↦ (1 : ℝ)) - αfn) * A + αfn * B := rfl
    rw [hprof_eq, hprof_diff.deriv]
    have harg_le : (0 : ℝ) ≤ αfn t := Real.smoothTransition.nonneg _
    have harg_le1 : αfn t ≤ 1 := Real.smoothTransition.le_one _
    have hterm1 : (1 - αfn t) * (-((1 / 64 : ℝ) ^ 2 / 2)) ≤ 0 := by nlinarith
    have hterm2 : αfn t * (2 * (t - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos harg_le (by linarith [ht.2])
    have hterm3 : deriv αfn t * (B t - A t) ≤ 0 := by
      rcases le_or_gt t periodicWellCut with hcut | hgt
      · rw [hα_deriv_cut t hcut, zero_mul]
      · have hBA : B t ≤ A t := by
          have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have h1mcut : 1 - t ≤ 1 - periodicWellCut := by linarith
          have hB_le : B t ≤ (1 - periodicWellCut) ^ 2 := by
            have heqB : B t = (1 - t) ^ 2 := by dsimp only [B]; ring
            rw [heqB]
            exact pow_le_pow_left₀ h1mt h1mcut 2
          have hA_ge : (1 / 64 : ℝ) ^ 2 / 2 ≤ A t := by dsimp only [A]; nlinarith [ht.2]
          have hnum : (1 - periodicWellCut) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 / 2 := by
            norm_num [periodicWellCut]
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (hα_deriv_nn t) (sub_nonpos.mpr hBA)
    have h1m : ((fun _ : ℝ ↦ (1 : ℝ)) - αfn) t = 1 - αfn t := rfl
    rw [h1m]
    linarith
  let Q : ℝ → ℝ := fun s ↦ (s ^ 2 - 1) ^ 2
  have hQ_cd : ContDiff ℝ ∞ Q := by fun_prop
  have hQ_deriv : ∀ s : ℝ, deriv Q s = 4 * s * (s ^ 2 - 1) := fun s ↦ by
    have h1 : HasDerivAt Q (4 * s * (s ^ 2 - 1)) s :=
      (((hasDerivAt_pow 2 s).sub_const 1).pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    exact h1.deriv
  have hQ_deriv2_pm : ∀ s : ℝ, s = 1 ∨ s = -1 → deriv (deriv Q) s = 8 := fun s hs ↦ by
    have heq : deriv Q = fun t : ℝ ↦ 4 * t * (t ^ 2 - 1) := funext hQ_deriv
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t * (t ^ 2 - 1)) (12 * s ^ 2 - 4) s := by
      have ha := ((hasDerivAt_id s).const_mul 4).mul ((hasDerivAt_pow 2 s).sub_const 1)
      refine ha.congr_deriv ?_
      simp only [id_eq]
      ring
    rw [h1.deriv]
    rcases hs with rfl | rfl <;> norm_num
  refine ⟨hG_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hsm1 hs1
    have hne1 : s ^ 2 ≠ 1 := by
      intro hsq
      have hfac : (s - 1) * (s + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact hs1 (by linarith)
      · exact hsm1 (by linarith)
    change 0 < (1 - αfn (s ^ 2)) * A (s ^ 2) + αfn (s ^ 2) * B (s ^ 2)
    rcases le_or_gt (s ^ 2) periodicWellCut with hcut | hgt
    · have hα0 : αfn (s ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcut) hden.le)
      have hA_pos : 0 < A (s ^ 2) := by
        have hcut1 : periodicWellCut < 1 := by norm_num [periodicWellCut]
        have hlt2 : s ^ 2 < 2 := by nlinarith
        dsimp only [A]; nlinarith
      rw [hα0]; linarith
    · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have harg_pos : 0 < (s ^ 2 - periodicWellCut) / (1 - periodicWellCut) :=
          div_pos (sub_pos.mpr hgt) hden
        have harg_lt1 : (s ^ 2 - periodicWellCut) / (1 - periodicWellCut) < 1 :=
          (div_lt_one hden).mpr (by linarith)
        have hα_pos : 0 < αfn (s ^ 2) := Real.smoothTransition.pos_of_pos harg_pos
        have hα_lt1 : αfn (s ^ 2) < 1 := Real.smoothTransition.lt_one_of_lt_one harg_lt1
        have hA_pos : 0 < A (s ^ 2) := by dsimp only [A]; nlinarith
        have hB_pos : 0 < B (s ^ 2) := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
        nlinarith [mul_pos (sub_pos.mpr hα_lt1) hA_pos, mul_pos hα_pos hB_pos]
      · have harg_ge1 : 1 ≤ (s ^ 2 - periodicWellCut) / (1 - periodicWellCut) :=
          (one_le_div hden).mpr (by linarith)
        have hα1 : αfn (s ^ 2) = 1 := Real.smoothTransition.one_of_one_le harg_ge1
        have hB_pos : 0 < B (s ^ 2) := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
        rw [hα1]; linarith
  · have hα1 : αfn ((-1 : ℝ) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le
        (by rw [show ((-1 : ℝ) ^ 2) = 1 by norm_num, div_self hden.ne'])
    change (1 - αfn ((-1 : ℝ) ^ 2)) * A ((-1 : ℝ) ^ 2) + αfn ((-1 : ℝ) ^ 2) * B ((-1 : ℝ) ^ 2) = 0
    rw [hα1]
    simp [B]
  · have hα1 : αfn ((1 : ℝ) ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [one_pow, div_self hden.ne'])
    change (1 - αfn ((1 : ℝ) ^ 2)) * A ((1 : ℝ) ^ 2) + αfn ((1 : ℝ) ^ 2) * B ((1 : ℝ) ^ 2) = 0
    rw [hα1]
    simp [B]
  · intro s hs
    have hsq_mem : s ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have hcomp := (hprof_cd.differentiable (by simp) (s ^ 2)).hasDerivAt.comp s (hasDerivAt_pow 2 s)
    change deriv (periodicWellProfile ∘ fun y : ℝ ↦ y ^ 2) s ≥ 0
    rw [hcomp.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact mul_nonneg_of_nonpos_of_nonpos (hprof_nonpos (s ^ 2) hsq_mem) (by linarith [hs.2])
  · intro s hs
    have hsq_mem : s ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have hcomp := (hprof_cd.differentiable (by simp) (s ^ 2)).hasDerivAt.comp s (hasDerivAt_pow 2 s)
    change deriv (periodicWellProfile ∘ fun y : ℝ ↦ y ^ 2) s ≤ 0
    rw [hcomp.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    exact mul_nonpos_of_nonpos_of_nonneg (hprof_nonpos (s ^ 2) hsq_mem) (by linarith [hs.1])
  · have heq_Iic : Set.EqOn periodicDoubleWell Q (Iic (-1 : ℝ)) := fun s hs ↦ by
      have hs_le : s ≤ -1 := hs
      have hsq : 1 ≤ s ^ 2 := by nlinarith
      have hα1 : αfn (s ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))
      change (1 - αfn (s ^ 2)) * A (s ^ 2) + αfn (s ^ 2) * B (s ^ 2) = (s ^ 2 - 1) ^ 2
      rw [hα1]; simp [B]
    have hd1_eq : Set.EqOn (deriv periodicDoubleWell) (deriv Q) (Iic (-1 : ℝ)) := fun s hs ↦ by
      have hG_s := (hG_cd.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Iic (-1) s hs)
      have hQ_s := (hQ_cd.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Iic (-1) s hs)
      rw [← hG_s, ← hQ_s]
      exact derivWithin_congr heq_Iic (heq_Iic hs)
    have hG_cd2 : ContDiff ℝ 2 (deriv periodicDoubleWell) :=
      (hG_cd.of_le (by simp : (2 + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
    have hQ_cd2 : ContDiff ℝ 2 (deriv Q) :=
      (hQ_cd.of_le (by simp : (2 + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
    have hd2_eq : deriv (deriv periodicDoubleWell) (-1) = deriv (deriv Q) (-1) := by
      have hG_s := (hG_cd2.differentiable (by simp) (-1)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Iic (-1) (-1) le_rfl)
      have hQ_s := (hQ_cd2.differentiable (by simp) (-1)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Iic (-1) (-1) le_rfl)
      rw [← hG_s, ← hQ_s]
      exact derivWithin_congr hd1_eq (hd1_eq le_rfl)
    rw [hd2_eq, hQ_deriv2_pm (-1) (Or.inr rfl)]
    norm_num
  · have heq_Ici : Set.EqOn periodicDoubleWell Q (Ici (1 : ℝ)) := fun s hs ↦ by
      have hs_ge : (1 : ℝ) ≤ s := hs
      have hsq : 1 ≤ s ^ 2 := by nlinarith
      have hα1 : αfn (s ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))
      change (1 - αfn (s ^ 2)) * A (s ^ 2) + αfn (s ^ 2) * B (s ^ 2) = (s ^ 2 - 1) ^ 2
      rw [hα1]; simp [B]
    have hd1_eq : Set.EqOn (deriv periodicDoubleWell) (deriv Q) (Ici (1 : ℝ)) := fun s hs ↦ by
      have hG_s := (hG_cd.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 s hs)
      have hQ_s := (hQ_cd.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 s hs)
      rw [← hG_s, ← hQ_s]
      exact derivWithin_congr heq_Ici (heq_Ici hs)
    have hG_cd2 : ContDiff ℝ 2 (deriv periodicDoubleWell) :=
      (hG_cd.of_le (by simp : (2 + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
    have hQ_cd2 : ContDiff ℝ 2 (deriv Q) :=
      (hQ_cd.of_le (by simp : (2 + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
    have hd2_eq : deriv (deriv periodicDoubleWell) 1 = deriv (deriv Q) 1 := by
      have hG_s := (hG_cd2.differentiable (by simp) 1).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 1 le_rfl)
      have hQ_s := (hQ_cd2.differentiable (by simp) 1).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 1 le_rfl)
      rw [← hG_s, ← hQ_s]
      exact derivWithin_congr hd1_eq (hd1_eq le_rfl)
    rw [hd2_eq, hQ_deriv2_pm 1 (Or.inl rfl)]
    norm_num

/-- **Genuinely `(2πℤ)²`-periodic 2D standing-hypothesis witness**:
On `Q_{2π} = (-π, π)²` with `φ = 1 / 64`, `lamPhi = 0`, `lamOmega = 0`, `c_* = 1 / 2`,
`G = periodicDoubleWell`, `χ = standardPhaseCutoff`, and `u = periodicCosDroplet`, all listed
PDE, double-well, phase-cutoff, periodicity, uniform-bound, Steiner-symmetry, and `(H1)`
hypotheses hold simultaneously (`IsDoubleWellPotential`, `IsPhaseCutoff`, `IsTorusPeriodic`,
`SatisfiesUniformBounds`, `IsSteinerSymmetricAtOrigin`, `SatisfiesCahnHilliardEL`, `HypothesisH1`,
and `Δ u ≤ 0` on `S_{1/2}`), excluding `HypothesisH2` and the prescribed-mean /
volume-constraint membership in `X_{ω,φ}` (since `periodicCosDroplet` has average
`0 ≠ -1 + 1 / 64`, whereas `nonconstant_mem_volumeConstrainedSpace_2d` in `Witnesses`
separately witnesses `VolumeConstrainedSpace`). -/
theorem periodic_standing_hypotheses_witness_2d :
    IsDoubleWellPotential periodicDoubleWell ∧
    IsPhaseCutoff (1 / 64) standardPhaseCutoff ∧
    IsTorusPeriodic 2 (2 * Real.pi) periodicCosDroplet ∧
    SatisfiesUniformBounds (2 * Real.pi) (1 / 64) periodicCosDroplet ∧
    IsSteinerSymmetricAtOrigin (2 * Real.pi) periodicCosDroplet ∧
    SatisfiesCahnHilliardEL (2 * Real.pi) (1 / 64) 0 0 periodicDoubleWell
      standardPhaseCutoff periodicCosDroplet ∧
    HypothesisH1 (2 * Real.pi) periodicCosDroplet (1 / 2) ∧
    (∀ x ∈ superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2),
      Δ periodicCosDroplet x ≤ 0) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))
  have hc₀ : ∀ x : EuclideanSpace ℝ (Fin 2), c₀ x = x 0 := fun x ↦ by
    simp [c₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hc₁ : ∀ x : EuclideanSpace ℝ (Fin 2), c₁ x = x 1 := fun x ↦ by
    simp [c₁, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hcd_u : ContDiff ℝ ∞ periodicCosDroplet := by
    have heq : periodicCosDroplet = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (255 / 512 : ℝ) * (Real.cos (c₀ x) + Real.cos (c₁ x)) := by
      ext x; simp [periodicCosDroplet, hc₀, hc₁]; ring
    rw [heq]
    exact contDiff_const.mul ((Real.contDiff_cos.comp c₀.contDiff).add
      (Real.contDiff_cos.comp c₁.contDiff))
  have hfd_u : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ periodicCosDroplet x =
        -(255 / 512 : ℝ) • (Real.sin (x 0) • c₀ + Real.sin (x 1) • c₁) := by
    intro x
    have h0 : HasFDerivAt (fun y ↦ Real.cos (c₀ y)) ((-Real.sin (x 0)) • c₀) x :=
      ((c₀.hasFDerivAt (x := x)).cos).congr_fderiv (by
        ext v; simp [hc₀, smul_eq_mul])
    have h1 : HasFDerivAt (fun y ↦ Real.cos (c₁ y)) ((-Real.sin (x 1)) • c₁) x :=
      ((c₁.hasFDerivAt (x := x)).cos).congr_fderiv (by
        ext v; simp [hc₁, smul_eq_mul])
    have htot : HasFDerivAt periodicCosDroplet
        ((255 / 512 : ℝ) • (-Real.sin (x 0) • c₀ + -Real.sin (x 1) • c₁)) x :=
      ((h0.add h1).const_mul (255 / 512 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [periodicCosDroplet, hc₀, hc₁]; ring)
    rw [htot.fderiv]
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul, hc₀, hc₁]
    ring
  have hhess_u : ∀ (x v w : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fderiv ℝ periodicCosDroplet) x v w =
        -(255 / 512 : ℝ) * (Real.cos (x 0) * v 0 * w 0 + Real.cos (x 1) * v 1 * w 1) := by
    intro x v w
    have hfd_eq : fderiv ℝ periodicCosDroplet = fun y ↦
        (-(255 / 512 : ℝ) * Real.sin (c₀ y)) • c₀ +
          (-(255 / 512 : ℝ) * Real.sin (c₁ y)) • c₁ := by
      ext y z
      rw [hfd_u y]
      simp [hc₀, hc₁]
      ring
    have ha0 : HasFDerivAt (fun y ↦ -(255 / 512 : ℝ) * Real.sin (c₀ y))
        ((-(255 / 512 : ℝ) * Real.cos (x 0)) • c₀) x := by
      have h1 := ((c₀.hasFDerivAt (x := x)).sin).const_mul (-(255 / 512 : ℝ))
      refine h1.congr_fderiv ?_
      ext z; simp [hc₀, mul_assoc]
    have ha1 : HasFDerivAt (fun y ↦ -(255 / 512 : ℝ) * Real.sin (c₁ y))
        ((-(255 / 512 : ℝ) * Real.cos (x 1)) • c₁) x := by
      have h1 := ((c₁.hasFDerivAt (x := x)).sin).const_mul (-(255 / 512 : ℝ))
      refine h1.congr_fderiv ?_
      ext z; simp [hc₁, mul_assoc]
    have htot : HasFDerivAt (fderiv ℝ periodicCosDroplet)
        (((-(255 / 512 : ℝ) * Real.cos (x 0)) • c₀).smulRight c₀ +
          ((-(255 / 512 : ℝ) * Real.cos (x 1)) • c₁).smulRight c₁) x := by
      rw [hfd_eq]
      exact (ha0.smul_const c₀).add (ha1.smul_const c₁)
    rw [htot.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hc₀, hc₁]
    ring
  have hlap_u : ∀ x : EuclideanSpace ℝ (Fin 2),
      Δ periodicCosDroplet x = -periodicCosDroplet x := by
    intro x
    let orthB := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis periodicCosDroplet orthB) x,
      Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hhess_u x (orthB 0) (orthB 0), hhess_u x (orthB 1) (orthB 1)]
    have h00 : (orthB 0) 0 = 1 := by simp [orthB]
    have h01 : (orthB 0) 1 = 0 := by simp [orthB]
    have h10 : (orthB 1) 0 = 0 := by simp [orthB]
    have h11 : (orthB 1) 1 = 1 := by simp [orthB]
    simp only [h00, h01, h10, h11, periodicCosDroplet]
    ring
  have hu_at_0 : periodicCosDroplet 0 = 255 / 256 := by
    simp [periodicCosDroplet]; norm_num
  have hu_bound : ∀ x : EuclideanSpace ℝ (Fin 2), |periodicCosDroplet x| ≤ 255 / 256 := fun x ↦ by
    have hc0_le := Real.abs_cos_le_one (x 0)
    have hc1_le := Real.abs_cos_le_one (x 1)
    rw [periodicCosDroplet, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 255 / 256), show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_add_le (Real.cos (x 0)) (Real.cos (x 1))]
  have hhalf_pi : ∀ {t : ℝ}, |t| < Real.pi → 0 < Real.cos t → |t| < Real.pi / 2 := by
    intro t ht_pi hcos_pos
    by_contra hge
    push Not at hge
    have hmem2 : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨(half_pos Real.pi_pos).le, half_le_self Real.pi_pos.le⟩
    have hmem1' : |t| ∈ Icc (0 : ℝ) Real.pi := ⟨abs_nonneg t, ht_pi.le⟩
    have hanti := Real.strictAntiOn_cos.antitoneOn hmem2 hmem1' hge
    rw [Real.cos_pi_div_two, Real.cos_abs] at hanti
    linarith
  have hsuper_sub : superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| < Real.pi / 2} := by
    intro x hx i
    have hpi : |x i| < Real.pi := by simpa [mul_comm] using hx.1 i
    have hsum_gt : 1 < Real.cos (x 0) + Real.cos (x 1) := by
      have hgt : (1 / 2 : ℝ) < periodicCosDroplet x := hx.2
      rw [periodicCosDroplet] at hgt; linarith
    have hcos_pos : 0 < Real.cos (x i) := by
      fin_cases i <;> dsimp
      · linarith [Real.cos_le_one (x 1)]
      · linarith [Real.cos_le_one (x 0)]
    exact hhalf_pi hpi hcos_pos
  have hS_clos_sub : closure (superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2)) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ Real.pi / 2} := by
    refine closure_minimal (hsuper_sub.trans fun x hx i ↦ (hx i).le) ?_
    have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ Real.pi / 2} =
        ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | |x i| ≤ Real.pi / 2} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i))
      continuous_const
  have hS_clos_cube : closure (superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2)) ⊆
      fundamentalCube 2 (2 * Real.pi) := hS_clos_sub.trans fun x hx i ↦ by
    have hi : |x i| ≤ Real.pi / 2 := hx i
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    simpa [mem_fundamentalCube_iff] using lt_of_le_of_lt hi (half_lt_self hpi_pos)
  have hS_convex : Convex ℝ (superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2)) := by
    have hcos_conc : ConcaveOn ℝ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) Real.cos := by
      refine concaveOn_of_deriv2_nonpos' (convex_Ioo _ _)
        Real.differentiable_cos.differentiableOn
        (by
          have heq : deriv Real.cos = fun t ↦ -Real.sin t := funext fun _ ↦ Real.deriv_cos
          rw [heq]
          exact Real.differentiable_sin.neg.differentiableOn)
        fun t ht ↦ ?_
      have heq1 : deriv Real.cos = fun s ↦ -Real.sin s := funext fun _ ↦ Real.deriv_cos
      have heq2 : deriv (fun s ↦ -Real.sin s) = fun s ↦ -Real.cos s := by
        ext s; exact (Real.hasDerivAt_sin s).neg.deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, heq1, heq2]
      exact neg_nonpos.mpr (Real.cos_pos_of_mem_Ioo ht).le
    let halfCube : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, |x i| < Real.pi / 2}
    have hhalf_conv : Convex ℝ halfCube := by
      intro x hx y hy a b ha hb hab i
      have hcoord : (a • x + b • y) i = a * x i + b * y i := by simp
      rw [hcoord]
      calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (Real.pi / 2) + b * (Real.pi / 2) := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_mul, zero_add] at hab ⊢
              simpa [hab] using hy i
            · have h1 := mul_lt_mul_of_pos_left (hx i) ha'
              have h2 := mul_le_mul_of_nonneg_left (hy i).le hb
              linarith
        _ = Real.pi / 2 := by linear_combination (Real.pi / 2) * hab
    have hu_conc : ConcaveOn ℝ halfCube periodicCosDroplet := by
      refine ⟨hhalf_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hc0 := hcos_conc.2 (abs_lt.mp (hx 0)) (abs_lt.mp (hy 0)) ha hb hab
      have hc1 := hcos_conc.2 (abs_lt.mp (hx 1)) (abs_lt.mp (hy 1)) ha hb hab
      simp only [smul_eq_mul] at hc0 hc1 ⊢
      have hcoord0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
      have hcoord1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
      dsimp only [periodicCosDroplet]
      rw [hcoord0, hcoord1]
      linarith
    intro x hx y hy a b ha hb hab
    have hx_half := hsuper_sub hx
    have hy_half := hsuper_sub hy
    have hxy_half := hhalf_conv hx_half hy_half ha hb hab
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [show 2 * Real.pi / 2 = Real.pi by ring]
      exact lt_trans (hxy_half i) (half_lt_self Real.pi_pos)
    · have hconc := hu_conc.2 hx_half hy_half ha hb hab
      simp only [smul_eq_mul] at hconc
      have hlt_comb : (1 / 2 : ℝ) < a * periodicCosDroplet x + b * periodicCosDroplet y := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy.2
        · have h1 := mul_lt_mul_of_pos_left hx.2 ha'
          have h2 := mul_le_mul_of_nonneg_left hy.2.le hb
          have hhalf : a * (1 / 2 : ℝ) + b * (1 / 2 : ℝ) = 1 / 2 := by
            linear_combination (1 / 2 : ℝ) * hab
          linarith
      exact hlt_comb.trans_le hconc
  have hSteiner : IsSteinerSymmetricAtOrigin (2 * Real.pi) periodicCosDroplet := by
    refine ⟨hcd_u.contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x _
      unfold periodicCosDroplet
      fin_cases i <;> simp
    · intro x hx hx0
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (PiLp.ext hall)
      have hi₀_lt : Real.cos (x i₀) < 1 := by
        have hpi : |x i₀| < Real.pi := by simpa [mul_comm] using hx i₀
        have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg _, hpi.le⟩
          (abs_pos.mpr hi₀)
        rwa [Real.cos_zero, Real.cos_abs] at hlt
      have h0 := Real.cos_le_one (x 0)
      have h1 := Real.cos_le_one (x 1)
      rw [hu_at_0]
      fin_cases i₀ <;> dsimp at hi₀_lt <;> (unfold periodicCosDroplet; linarith)
    · intro e he s t hs hst ht_cube
      have hsome : ∃ i : Fin 2, e i ≠ 0 := by
        by_contra hall; push Not at hall
        have he0 : e = 0 := PiLp.ext hall
        rw [he0, norm_zero] at he; norm_num at he
      obtain ⟨i₀, hi₀⟩ := hsome
      have ht_pos : 0 < t := lt_of_le_of_lt hs hst
      have hcoord_le : ∀ i : Fin 2, Real.cos ((t • e) i) ≤ Real.cos ((s • e) i) := fun i ↦ by
        have hpi : |t * e i| < Real.pi := by simpa [mem_fundamentalCube_iff] using ht_cube i
        have hse_le : s * |e i| ≤ t * |e i| := mul_le_mul_of_nonneg_right hst.le (abs_nonneg _)
        have hte_abs : t * |e i| = |t * e i| := by rw [abs_mul, abs_of_pos ht_pos]
        have hse_abs : s * |e i| = |s * e i| := by rw [abs_mul, abs_of_nonneg hs]
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith⟩ ⟨abs_nonneg _, hpi.le⟩ (by linarith)
        rw [Real.cos_abs, Real.cos_abs] at hanti
        simpa using hanti
      have hcoord_lt : Real.cos ((t • e) i₀) < Real.cos ((s • e) i₀) := by
        have hpi : |t * e i₀| < Real.pi := by simpa [mem_fundamentalCube_iff] using ht_cube i₀
        have he_abs : 0 < |e i₀| := abs_pos.mpr hi₀
        have hlt := Real.strictAntiOn_cos
          ⟨mul_nonneg hs he_abs.le, by
            rw [abs_mul, abs_of_pos ht_pos] at hpi
            nlinarith [mul_le_mul_of_nonneg_right hst.le he_abs.le]⟩
          ⟨mul_nonneg ht_pos.le he_abs.le, by
            rw [abs_mul, abs_of_pos ht_pos] at hpi; exact hpi.le⟩
          (mul_lt_mul_of_pos_right hst he_abs)
        rw [← abs_of_nonneg hs, ← abs_mul, Real.cos_abs,
          ← abs_of_pos ht_pos, ← abs_mul, Real.cos_abs] at hlt
        simpa using hlt
      have hle0 : Real.cos (t * e 0) ≤ Real.cos (s * e 0) := by simpa using hcoord_le 0
      have hle1 : Real.cos (t * e 1) ≤ Real.cos (s * e 1) := by simpa using hcoord_le 1
      change (255 / 256 : ℝ) * (Real.cos (t * e 0) + Real.cos (t * e 1)) / 2 <
        (255 / 256 : ℝ) * (Real.cos (s * e 0) + Real.cos (s * e 1)) / 2
      fin_cases i₀ <;> dsimp at hcoord_lt <;> linarith
    · intro e _ he_pos x hx hx_pos
      rw [hfd_u x]
      have hs0 : 0 < Real.sin (x 0) :=
        Real.sin_pos_of_pos_of_lt_pi (hx_pos 0) (by simpa [mul_comm] using (abs_lt.mp (hx 0)).2)
      have hs1 : 0 < Real.sin (x 1) :=
        Real.sin_pos_of_pos_of_lt_pi (hx_pos 1) (by simpa [mul_comm] using (abs_lt.mp (hx 1)).2)
      simp only [smul_apply, add_apply, smul_eq_mul, hc₀, hc₁]
      nlinarith [mul_pos hs0 (he_pos 0), mul_pos hs1 (he_pos 1)]
    · intro i x hx hxi
      rw [hfd_u x]
      have hs : 0 < Real.sin (x i) :=
        Real.sin_pos_of_pos_of_lt_pi hxi (by simpa [mul_comm] using (abs_lt.mp (hx i)).2)
      simp only [smul_apply, add_apply, smul_eq_mul, hc₀, hc₁]
      fin_cases i <;> dsimp at hs ⊢ <;> simp <;> nlinarith
    · intro x hx
      constructor
      · intro hfd
        left
        ext i
        have hval := congrFun (congrArg DFunLike.coe hfd) (EuclideanSpace.single i 1)
        rw [hfd_u x] at hval
        simp only [smul_apply, add_apply, smul_eq_mul, hc₀, hc₁, zero_apply] at hval
        have hsin0 : Real.sin (x i) = 0 := by
          fin_cases i <;> simp at hval ⊢ <;> linarith
        have hpi : |x i| < Real.pi := by simpa [mul_comm] using hx i
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hlt_pi : -x i < Real.pi := (abs_lt.mp hpi).1 |> fun h ↦ by linarith
          have hsp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) hlt_pi
          rw [Real.sin_neg] at hsp; linarith
        · have hsp := Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hpi).2; linarith
      · rintro (rfl | hmin)
        · rw [hfd_u 0]; ext v; simp
        · exfalso
          let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
            if 0 ≤ x i then (x i + Real.pi) / 2 else (x i - Real.pi) / 2
          have hy : y ∈ fundamentalCube 2 (2 * Real.pi) := fun i ↦ by
            have hxi : |x i| < Real.pi := by simpa [mul_comm] using hx i
            have hxi' := abs_lt.mp hxi
            simp only [y]
            rw [show 2 * Real.pi / 2 = Real.pi by ring]
            split_ifs with h0
            · rw [abs_lt]; constructor <;> linarith
            · push Not at h0; rw [abs_lt]; constructor <;> linarith
          have hy_lt : ∀ i : Fin 2, Real.cos (y i) < Real.cos (x i) := fun i ↦ by
            have hxi : |x i| < Real.pi := by simpa [mul_comm] using hx i
            have hxi' := abs_lt.mp hxi
            have hyi_abs : |x i| < |y i| := by
              simp only [y]
              split_ifs with h0
              · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
              · push Not at h0
                rw [abs_of_neg h0, abs_of_neg (by linarith)]; linarith
            have hyi_pi : |y i| < Real.pi := by simpa [mul_comm] using hy i
            have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, hxi.le⟩ ⟨abs_nonneg _, hyi_pi.le⟩
              hyi_abs
            rwa [Real.cos_abs, Real.cos_abs] at hlt
          have hle := hmin y hy
          have h0 := hy_lt 0; have h1 := hy_lt 1
          unfold periodicCosDroplet at hle; linarith
  refine ⟨isDoubleWellPotential_periodicDoubleWell, isPhaseCutoff_witness, ?_, ?_, hSteiner, ?_,
    ?_, fun x hx ↦ ?_⟩
  · -- Periodicity with respect to `(2πℤ)²`
    intro x m
    unfold periodicCosDroplet
    have h0 : (x + WithLp.toLp 2 fun i : Fin 2 ↦ (m i : ℝ) * (2 * Real.pi)) 0 =
        x 0 + (m 0 : ℝ) * (2 * Real.pi) := rfl
    have h1 : (x + WithLp.toLp 2 fun i : Fin 2 ↦ (m i : ℝ) * (2 * Real.pi)) 1 =
        x 1 + (m 1 : ℝ) * (2 * Real.pi) := rfl
    rw [h0, h1, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · -- Uniform bounds for `φ = 1 / 64` (`φ^{1/3} = 1 / 4`)
    have hrpow : (1 / 64 : ℝ) ^ ((1 : ℝ) / 3) = 1 / 4 := by
      rw [show (1 / 64 : ℝ) = ((1 / 4 : ℝ) ^ (3 : ℕ)) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hne_im : (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)).Nonempty :=
      ⟨periodicCosDroplet 0, 0, zero_mem_fundamentalCube Real.two_pi_pos, rfl⟩
    have hbdd_below : BddBelow (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)) :=
      ⟨-(255 / 256 : ℝ), by rintro _ ⟨x, _, rfl⟩; exact (abs_le.mp (hu_bound x)).1⟩
    have hbdd_above : BddAbove (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)) :=
      ⟨(255 / 256 : ℝ), by rintro _ ⟨x, _, rfl⟩; exact (abs_le.mp (hu_bound x)).2⟩
    have hinf_ge :
        -(255 / 256 : ℝ) ≤ sInf (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)) :=
      le_csInf hne_im fun _ ⟨x, _, hx⟩ ↦ hx ▸ (abs_le.mp (hu_bound x)).1
    have hsup_le : sSup (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)) ≤ 255 / 256 :=
      csSup_le hne_im fun _ ⟨x, _, hx⟩ ↦ hx ▸ (abs_le.mp (hu_bound x)).2
    have hsup_ge : (255 / 256 : ℝ) ≤ sSup (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)) :=
      hu_at_0 ▸ le_csSup hbdd_above ⟨0, zero_mem_fundamentalCube Real.two_pi_pos, rfl⟩
    let x_near : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi - 1 / 16, Real.pi - 1 / 16]
    have hx_near_mem : x_near ∈ fundamentalCube 2 (2 * Real.pi) := fun i ↦ by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      fin_cases i <;> dsimp <;> simp only [x_near, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, show 2 * Real.pi / 2 = Real.pi by ring] <;>
        rw [abs_of_pos (by linarith)] <;> linarith
    have hx_near_le : periodicCosDroplet x_near ≤ -63 / 64 := by
      have hcos_eq : Real.cos (Real.pi - 1 / 16) = -Real.cos (1 / 16) := Real.cos_pi_sub (1 / 16)
      have hcos_ge : 511 / 512 ≤ Real.cos (1 / 16) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 16 : ℝ)); linarith
      have h0 : x_near 0 = Real.pi - 1 / 16 := rfl
      have h1 : x_near 1 = Real.pi - 1 / 16 := rfl
      rw [periodicCosDroplet, h0, h1, hcos_eq]; linarith
    have hinf_le : sInf (periodicCosDroplet '' fundamentalCube 2 (2 * Real.pi)) ≤ -63 / 64 :=
      (csInf_le hbdd_below ⟨x_near, hx_near_mem, rfl⟩).trans hx_near_le
    refine ⟨Real.two_pi_pos, by norm_num, hbdd_below, hbdd_above, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rw [hrpow]
    all_goals linarith
  · -- Euler–Lagrange equation `-(1/64) Δ u + 64 G'(u) = 0`
    intro x _
    have hu_small : |periodicCosDroplet x| < 511 / 512 :=
      lt_of_le_of_lt (hu_bound x) (by norm_num)
    have hG_eq : ∀ s ∈ Ioo (-(511 / 512 : ℝ)) (511 / 512),
        periodicDoubleWell s = (1 / 64 : ℝ) ^ 2 * (1 - s ^ 2 / 2) := fun s hs ↦ by
      have hsq : s ^ 2 ≤ periodicWellCut := (sq_lt_sq' hs.1 hs.2).le
      have hα0 : Real.smoothTransition ((s ^ 2 - periodicWellCut) / (1 - periodicWellCut)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by norm_num [periodicWellCut]))
      change (1 - Real.smoothTransition ((s ^ 2 - periodicWellCut) / (1 - periodicWellCut))) *
          ((1 / 64 : ℝ) ^ 2 * (1 - s ^ 2 / 2)) +
          Real.smoothTransition ((s ^ 2 - periodicWellCut) / (1 - periodicWellCut)) *
            (s ^ 2 - 1) ^ 2 = (1 / 64 : ℝ) ^ 2 * (1 - s ^ 2 / 2)
      rw [hα0]; ring
    have hev : periodicDoubleWell =ᶠ[𝓝 (periodicCosDroplet x)]
        fun s : ℝ ↦ (1 / 64 : ℝ) ^ 2 * (1 - s ^ 2 / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hu_small)] with s hs
      exact hG_eq s hs
    have hderiv_quad : HasDerivAt (fun s : ℝ ↦ (1 / 64 : ℝ) ^ 2 * (1 - s ^ 2 / 2))
        (-((1 / 64 : ℝ) ^ 2 * periodicCosDroplet x)) (periodicCosDroplet x) := by
      have h1 := ((hasDerivAt_const (periodicCosDroplet x) (1 : ℝ)).sub
        ((hasDerivAt_pow 2 (periodicCosDroplet x)).div_const 2)).const_mul ((1 / 64 : ℝ) ^ 2)
      refine h1.congr_deriv ?_; ring
    have hG_deriv : deriv periodicDoubleWell (periodicCosDroplet x) =
        -(1 / 64 : ℝ) ^ 2 * periodicCosDroplet x := by
      rw [hev.deriv_eq, hderiv_quad.deriv]; ring
    rw [hlap_u x, hG_deriv]; ring
  · -- Hypothesis `(H1)` for `c_* = 1 / 2`
    let y_low : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2]
    have hy_low_mem : y_low ∈ fundamentalCube 2 (2 * Real.pi) := fun i ↦ by
      have hpi : 0 < Real.pi := Real.pi_pos
      fin_cases i <;> dsimp <;> simp only [y_low, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, show 2 * Real.pi / 2 = Real.pi by ring] <;>
        rw [abs_of_pos (half_pos hpi)] <;> exact half_lt_self hpi
    have hy_low_val : periodicCosDroplet y_low = 0 := by simp [periodicCosDroplet, y_low]
    refine ⟨by rw [hu_at_0]; norm_num, ⟨y_low, hy_low_mem, by rw [hy_low_val]; norm_num⟩,
      hS_convex, hS_clos_cube, ?_⟩
    intro z₀ hz₀
    have hz₀_clos : z₀ ∈ closure (superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2)) :=
      frontier_subset_closure hz₀
    have hz₀_cube : z₀ ∈ fundamentalCube 2 (2 * Real.pi) := hS_clos_cube hz₀_clos
    have hz₀_not : z₀ ∉ superlevelSet (2 * Real.pi) periodicCosDroplet (1 / 2) := by
      intro hmem
      have hopenS := isOpen_superlevelSet (p := 2 * Real.pi) hcd_u.continuous.continuousOn (1 / 2)
      exact hz₀.2 (hopenS.interior_eq.symm ▸ hmem)
    have huz₀_eq : periodicCosDroplet z₀ = 1 / 2 := le_antisymm
      (by by_contra hgt; push Not at hgt; exact hz₀_not ⟨hz₀_cube, hgt⟩)
      (le_of_mem_closure_superlevelSet hcd_u.continuous.continuousOn hS_clos_cube hz₀_clos)
    have hz₀_ne0 : z₀ ≠ 0 := fun h0 ↦ by rw [h0, hu_at_0] at huz₀_eq; norm_num at huz₀_eq
    have hgz₀_ne : fderiv ℝ periodicCosDroplet z₀ ≠ 0 := by
      intro hfd0
      rcases (hSteiner.2.2.2.2.2.2 z₀ hz₀_cube).mp hfd0 with h0 | hmin
      · exact hz₀_ne0 h0
      · have hle := hmin y_low hy_low_mem
        rw [huz₀_eq, hy_low_val] at hle; norm_num at hle
    let g : EuclideanSpace ℝ (Fin 2) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (fderiv ℝ periodicCosDroplet z₀)
    have hg_inner : ∀ w : EuclideanSpace ℝ (Fin 2),
        inner ℝ g w = fderiv ℝ periodicCosDroplet z₀ w := fun _ ↦
      InnerProductSpace.toDual_symm_apply
    have hg_norm : ‖g‖ = ‖fderiv ℝ periodicCosDroplet z₀‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.norm_map _
    have hg_pos : 0 < ‖g‖ := by
      rw [hg_norm]; exact norm_pos_iff.mpr hgz₀_ne
    let n : EuclideanSpace ℝ (Fin 2) := ‖g‖⁻¹ • g
    have hn_norm : ‖n‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg_pos).le, inv_mul_cancel₀ hg_pos.ne']
    let R : ℝ := min ‖g‖ (1 / 2)
    have hR_pos : 0 < R := lt_min hg_pos (by norm_num)
    let yCenter : EuclideanSpace ℝ (Fin 2) := z₀ + R • n
    refine ⟨yCenter, R, hR_pos, fun x hx ↦ ?_, ?_⟩
    · have hx_dist_R : ‖x - yCenter‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx_z₀_lt : ‖x - z₀‖ < 2 * R := by
        have htri := norm_add_le (x - yCenter) (R • n)
        have hsub : x - yCenter + R • n = x - z₀ := by dsimp only [yCenter]; abel
        have hRn : ‖R • n‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hn_norm, mul_one]
        rw [hsub, hRn] at htri; linarith
      have hx_cube : x ∈ fundamentalCube 2 (2 * Real.pi) := fun i ↦ by
        have hz₀i : |z₀ i| ≤ Real.pi / 2 := hS_clos_sub hz₀_clos i
        have hxi_diff : |x i - z₀ i| < 1 := by
          have h1 : |x i - z₀ i| ≤ ‖x - z₀‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z₀) i
          have h2 : 2 * R ≤ 1 := by linarith [min_le_right ‖g‖ (1 / 2 : ℝ)]
          linarith
        have hpi3 : 3 < Real.pi := Real.pi_gt_three
        have hxi_abs : |x i| < Real.pi := by
          have htri := abs_add_le (x i - z₀ i) (z₀ i)
          rw [sub_add_cancel] at htri; linarith
        simpa [mem_fundamentalCube_iff] using hxi_abs
      obtain ⟨t₀, _, hrem⟩ := exists_second_order_remainder isOpen_univ
        (hcd_u.of_le (by simp)).contDiffOn (x₀ := z₀) (h := x - z₀) (fun _ _ ↦ mem_univ _)
      have hquad_bound :
          |fderiv ℝ (fderiv ℝ periodicCosDroplet) (z₀ + t₀ • (x - z₀)) (x - z₀) (x - z₀)| ≤
            (1 / 2 : ℝ) * ‖x - z₀‖ ^ 2 := by
        rw [hhess_u]
        have hx0 : (x - z₀) 0 = x 0 - z₀ 0 := rfl
        have hx1 : (x - z₀) 1 = x 1 - z₀ 1 := rfl
        rw [hx0, hx1]
        set d₀ := x 0 - z₀ 0
        set d₁ := x 1 - z₀ 1
        have hnorm2 : ‖x - z₀‖ ^ 2 = d₀ ^ 2 + d₁ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, d₀, d₁]
        have hc0 := Real.abs_cos_le_one ((z₀ + t₀ • (x - z₀)) 0)
        have hc1 := Real.abs_cos_le_one ((z₀ + t₀ • (x - z₀)) 1)
        have hsum_abs : |Real.cos ((z₀ + t₀ • (x - z₀)) 0) * d₀ * d₀ +
            Real.cos ((z₀ + t₀ • (x - z₀)) 1) * d₁ * d₁| ≤ d₀ ^ 2 + d₁ ^ 2 := by
          have htri := abs_add_le (Real.cos ((z₀ + t₀ • (x - z₀)) 0) * d₀ * d₀)
            (Real.cos ((z₀ + t₀ • (x - z₀)) 1) * d₁ * d₁)
          have h0 : |Real.cos ((z₀ + t₀ • (x - z₀)) 0) * d₀ * d₀| ≤ d₀ ^ 2 := by
            rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs]
            nlinarith [sq_nonneg d₀, (abs_le.mp hc0).1, (abs_le.mp hc0).2]
          have h1 : |Real.cos ((z₀ + t₀ • (x - z₀)) 1) * d₁ * d₁| ≤ d₁ ^ 2 := by
            rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs]
            nlinarith [sq_nonneg d₁, (abs_le.mp hc1).1, (abs_le.mp hc1).2]
          linarith
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 255 / 512), hnorm2]
        have hmul : (255 / 512 : ℝ) * |Real.cos ((z₀ + t₀ • (x - z₀)) 0) * d₀ * d₀ +
            Real.cos ((z₀ + t₀ • (x - z₀)) 1) * d₁ * d₁| ≤
            (255 / 512 : ℝ) * (d₀ ^ 2 + d₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
        nlinarith [sq_nonneg d₀, sq_nonneg d₁]
      have hfd_gt : (1 / 2 : ℝ) * ‖x - z₀‖ ^ 2 < fderiv ℝ periodicCosDroplet z₀ (x - z₀) := by
        have hsq : ‖x - z₀ - R • n‖ ^ 2 < R ^ 2 := by
          have hrew : x - z₀ - R • n = x - yCenter := by dsimp only [yCenter]; abel
          rw [hrew]; exact pow_lt_pow_left₀ hx_dist_R (norm_nonneg _) two_ne_zero
        have hRn_norm : ‖R • n‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hn_norm, mul_one]
        rw [norm_sub_sq_real, hRn_norm, inner_smul_right, real_inner_comm] at hsq
        have hinner_gt : ‖x - z₀‖ ^ 2 < 2 * R * inner ℝ n (x - z₀) := by linarith
        have hfd_eq : fderiv ℝ periodicCosDroplet z₀ (x - z₀) =
            ‖g‖ * inner ℝ n (x - z₀) := by
          rw [← hg_inner (x - z₀)]
          change inner ℝ g (x - z₀) = ‖g‖ * inner ℝ (‖g‖⁻¹ • g) (x - z₀)
          rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hg_pos.ne']
        have h2 : R * inner ℝ n (x - z₀) ≤ ‖g‖ * inner ℝ n (x - z₀) := by
          have hn_pos : 0 < inner ℝ n (x - z₀) := by nlinarith [sq_nonneg ‖x - z₀‖]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
        have h3 : R * ‖x - z₀‖ ^ 2 < R * (2 * R * inner ℝ n (x - z₀)) :=
          mul_lt_mul_of_pos_left hinner_gt hR_pos
        have hpos_R : (1 / 2 : ℝ) * ‖x - z₀‖ ^ 2 < R * inner ℝ n (x - z₀) := by nlinarith
        linarith
      have hrem_err := (abs_le.mp hquad_bound).1
      rw [add_sub_cancel] at hrem
      exact ⟨hx_cube, by linarith [huz₀_eq, sq_nonneg ‖x - z₀‖]⟩
    · have hz_sub : z₀ - yCenter = -(R • n) := by dsimp only [yCenter]; abel
      rw [Metric.mem_sphere, dist_eq_norm, hz_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg hR_pos.le, hn_norm, mul_one]
  · -- Superharmonicity `Δ u ≤ 0` on `S_{1/2}`
    rw [hlap_u x]; linarith [hx.2]

end Papers.arxiv_2104_03689
