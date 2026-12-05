module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01091.EquilibriumExcessWork

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Concrete 1D Linear-Robin Witness for Quasi-Static Equilibrium Optimality

This module proves `quasiStatic_equilibrium_nonvacuous`, establishing joint satisfiability and
non-degeneracy of `tendsto_totalWork_quasiStatic_equilibrium` (Section 5, `\eqref{12}`) via an
explicit spatially inhomogeneous linear-Robin cosine-eigenmode protocol on `(0, 1)` transitioning
from `rhoBar₀ = 0` to `rhoBar₁(x) = cos((π / 2)(x₀ - 1 / 2)) ≠ 0`.

## Main declarations

* `Papers.arxiv_2112_01091.quasiStatic_equilibrium_nonvacuous`.

## Source correspondence

* `main.tex`, Section 5 (`\label{sec4}`, lines 1183–1246,
  `\eqref{12}`): non-vacuity and non-degeneracy witness for
  `tendsto_totalWork_quasiStatic_equilibrium`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

section LinearRobinWitness

private def bernWeight (z : ℝ) : ℝ :=
  if z = 0 then 1 else z / (Real.exp z - 1)

private lemma bernWeight_pos (z : ℝ) : 0 < bernWeight z := by
  unfold bernWeight
  split_ifs with hz
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · exact div_pos_of_neg_of_neg hneg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg))
    · exact div_pos hpos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos))

private lemma bernWeight_mul_exp_sub_one (z : ℝ) :
    bernWeight z * (Real.exp z - 1) = z := by
  unfold bernWeight
  split_ifs with hz
  · subst hz; simp
  · exact div_mul_cancel₀ z
      (sub_ne_zero.mpr (by simpa [Real.exp_zero] using Real.exp_injective.ne hz))

private lemma bernWeight_le_one_add_abs (z : ℝ) :
    bernWeight z ≤ 1 + |z| := by
  unfold bernWeight
  split_ifs with hz
  · subst hz; simp
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · have h1 : Real.exp z * (1 - z) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
        linarith
      have hden : 0 < 1 - Real.exp z := sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
      have hnum : -z ≤ (1 + (-z)) * (1 - Real.exp z) := by nlinarith
      rw [abs_of_neg hneg, show z / (Real.exp z - 1) = (-z) / (1 - Real.exp z) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact (div_le_iff₀ hden).mpr hnum
    · have hden : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      have h1 : z / (Real.exp z - 1) ≤ 1 :=
        (div_le_one hden).mpr (by linarith [Real.add_one_le_exp z])
      linarith [abs_nonneg z]

private lemma one_sub_abs_le_bernWeight (z : ℝ) :
    1 - |z| ≤ bernWeight z := by
  unfold bernWeight
  split_ifs with hz
  · subst hz; simp
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hden : 0 < 1 - Real.exp z := sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
      have h1 : 1 ≤ (-z) / (1 - Real.exp z) :=
        (one_le_div hden).mpr (by linarith [Real.add_one_le_exp z])
      rw [show z / (Real.exp z - 1) = (-z) / (1 - Real.exp z) by
        rw [← neg_div_neg_eq]; ring_nf]
      linarith [abs_nonneg z]
    · have hden : 0 < Real.exp z - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      have h1 : (1 - z) * Real.exp z ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
        nlinarith
      have h2 : (1 - z) * (Real.exp z - 1) ≤ z := by nlinarith
      rw [abs_of_pos hpos]
      exact (le_div_iff₀ hden).mpr h2

private lemma bernWeight_continuous : Continuous bernWeight := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    have hbern0 : bernWeight 0 = 1 := by simp [bernWeight]
    rw [hbern0, Real.dist_eq, abs_lt]
    exact ⟨by linarith [one_sub_abs_le_bernWeight y],
      by linarith [bernWeight_le_one_add_abs y]⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ x / (Real.exp x - 1)) z :=
      continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const)
        (sub_ne_zero.mpr (by simpa [Real.exp_zero] using Real.exp_injective.ne hz))
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    simp [bernWeight, hx]

private def modelLinearRobin : DiffusiveMedium 1 where
  domain := MeasureTheory.euclideanInterval 0 1
  densityRange := Set.univ
  potentialRange := Set.univ
  kappa := fun _ ↦ Real.pi / 2
  diffusivity := fun _ ↦ 1
  mobility := fun _ ↦ 1
  freeEnergy := fun r ↦ r ^ 2 / 2
  bdJumpMeasure := fun l r ↦
    ENNReal.ofReal (bernWeight (l - r) * Real.exp (l - r)) • Measure.dirac 1 +
      ENNReal.ofReal (bernWeight (l - r)) • Measure.dirac (-1)

private lemma modelLinearRobin_freeEnergyDeriv (r : ℝ) :
    freeEnergyDeriv modelLinearRobin r = r := by
  rw [freeEnergyDeriv_def]
  exact (by convert (hasDerivAt_pow 2 r).div_const 2 using 1; ring :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) r r).deriv

private lemma modelLinearRobin_freeEnergySecondDeriv (r : ℝ) :
    freeEnergySecondDeriv modelLinearRobin r = 1 := by
  rw [freeEnergySecondDeriv_def]
  have hfe : deriv modelLinearRobin.freeEnergy = id := funext fun s ↦ by
    rw [← freeEnergyDeriv_def, modelLinearRobin_freeEnergyDeriv]; rfl
  rw [hfe]; exact (hasDerivAt_id r).deriv

private lemma modelLinearRobin_integrable_exp (l r q : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (q * x)) (modelLinearRobin.bdJumpMeasure l r) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma modelLinearRobin_bdMoment (l r p : ℝ) :
    bdMoment modelLinearRobin l r p =
      bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1) +
        bernWeight (l - r) * (Real.exp (-p) - 1) :=
  bdMoment_dirac_pair modelLinearRobin l r p
    (bernWeight (l - r) * Real.exp (l - r)) (bernWeight (l - r))
    (mul_pos (bernWeight_pos _) (Real.exp_pos _)).le (bernWeight_pos _).le rfl

private lemma modelLinearRobin_bdMomentDerivP_zero (l r : ℝ) :
    bdMomentDerivP modelLinearRobin l r 0 = l - r := by
  rw [bdMomentDerivP_def,
    show bdMoment modelLinearRobin l r = _ from funext (modelLinearRobin_bdMoment l r)]
  have hd1 : HasDerivAt (fun p : ℝ ↦ bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1))
      (bernWeight (l - r) * Real.exp (l - r)) 0 := by
    convert ((Real.hasDerivAt_exp 0).sub_const 1).const_mul
      (bernWeight (l - r) * Real.exp (l - r)) using 1
    simp
  have hd2 : HasDerivAt (fun p : ℝ ↦ bernWeight (l - r) * (Real.exp (-p) - 1))
      (-bernWeight (l - r)) 0 := by
    have hneg : HasDerivAt (fun p : ℝ ↦ Real.exp (-p)) (-1) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).neg).exp using 1; norm_num
    convert (hneg.sub_const 1).const_mul (bernWeight (l - r)) using 1; ring
  have hsum : HasDerivAt
      (fun p : ℝ ↦ bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1) +
        bernWeight (l - r) * (Real.exp (-p) - 1))
      (bernWeight (l - r) * Real.exp (l - r) + -bernWeight (l - r)) 0 := hd1.add hd2
  rw [hsum.deriv]
  calc bernWeight (l - r) * Real.exp (l - r) + -bernWeight (l - r)
      = bernWeight (l - r) * (Real.exp (l - r) - 1) := by ring
    _ = l - r := bernWeight_mul_exp_sub_one (l - r)

private lemma modelLinearRobin_isDiffusiveMedium : IsDiffusiveMedium modelLinearRobin := by
  have hpd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp [dotProduct, mul_self_pos.mpr hx0]
  rw [isDiffusiveMedium_iff]
  refine ⟨isBoundedLipschitzDomain_euclideanInterval zero_lt_one,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), by
      dsimp only [modelLinearRobin]; rw [mem_euclideanInterval]; simp; norm_num⟩,
    isOpen_univ, univ_nonempty, isOpen_univ, univ_nonempty, continuous_const,
    fun _ ↦ half_pos Real.pi_pos, fun _ _ ↦ ⟨hpd, hpd⟩, fun _ _ ↦ contDiffOn_const,
    fun _ _ ↦ contDiffOn_const, ((contDiff_id.pow 2).div_const 2).contDiffOn, ?_,
    fun l _ r _ ↦ ?_⟩
  · rw [hasEinsteinRelation_iff]
    intro r _; rw [modelLinearRobin_freeEnergySecondDeriv]; simp; rfl
  · dsimp only [modelLinearRobin]
    have _ : IsFiniteMeasure
        (ENNReal.ofReal (bernWeight (l - r) * Real.exp (l - r)) • Measure.dirac (1 : ℝ)) :=
      (Measure.dirac 1).smul_finite ENNReal.ofReal_ne_top
    have _ : IsFiniteMeasure (ENNReal.ofReal (bernWeight (l - r)) • Measure.dirac (-1 : ℝ)) :=
      (Measure.dirac (-1)).smul_finite ENNReal.ofReal_ne_top
    infer_instance

private lemma modelLinearRobin_isEquilibriumBoundary : IsEquilibriumBoundary modelLinearRobin := by
  rw [isEquilibriumBoundary_iff]
  intro l _ r _
  refine ⟨modelLinearRobin_integrable_exp l r _, ?_,
    ⟨-1, 1, by norm_num, by norm_num, modelLinearRobin_integrable_exp l r (-1),
      modelLinearRobin_integrable_exp l r 1⟩, ?_, ?_⟩
  · rw [modelLinearRobin_freeEnergyDeriv, modelLinearRobin_bdMoment]
    have h1 : Real.exp (l - r) * Real.exp (r - l) = 1 := by
      rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
    have h2 : Real.exp (-(r - l)) = Real.exp (l - r) := by congr 1; ring
    rw [mul_assoc, mul_sub, mul_one, h1, h2]
    ring
  · rw [modelLinearRobin_freeEnergyDeriv, modelLinearRobin_bdMomentDerivP_zero]
    nlinarith [sq_nonneg (r - l)]
  · rw [modelLinearRobin_freeEnergyDeriv, modelLinearRobin_bdMomentDerivP_zero, sub_eq_zero,
      eq_comm]

private lemma modelLinearRobin_bdTaylorFunctional (y : EuclideanSpace ℝ (Fin 1)) (l r p : ℝ) :
    bdTaylorFunctional modelLinearRobin y l r p =
      (Real.pi / 2) * (bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1 - p) +
        bernWeight (l - r) * (Real.exp (-p) - 1 - (-p))) := by
  rw [bdTaylorFunctional_eq_sub, modelLinearRobin_bdMoment, modelLinearRobin_bdMomentDerivP_zero]
  have hbw := bernWeight_mul_exp_sub_one (l - r)
  change (Real.pi / 2) *
      ((bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1) +
        bernWeight (l - r) * (Real.exp (-p) - 1)) - p * (l - r)) = _
  calc (Real.pi / 2) *
        ((bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1) +
          bernWeight (l - r) * (Real.exp (-p) - 1)) - p * (l - r))
      = (Real.pi / 2) *
          ((bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1) +
            bernWeight (l - r) * (Real.exp (-p) - 1)) -
            p * (bernWeight (l - r) * (Real.exp (l - r) - 1))) := by rw [hbw]
    _ = _ := by ring

private lemma exp_sub_one_sub_le_sq_of_abs {B p : ℝ} (hB : 0 ≤ B) (hp : |p| ≤ B) :
    Real.exp p - 1 - p ≤ Real.exp B * p ^ 2 := by
  rcases le_or_gt 0 p with hp0 | hp0
  · let g : ℝ → ℝ := fun s ↦ Real.exp B * s ^ 2 - (Real.exp s - 1 - s)
    let g' : ℝ → ℝ := fun s ↦ 2 * Real.exp B * s - (Real.exp s - 1)
    have hg_d : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp B * τ ^ 2) (2 * Real.exp B * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul (Real.exp B) using 1; ring
      exact h1.sub (((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s))
    have hg'_d : ∀ s, HasDerivAt g' (2 * Real.exp B - Real.exp s) s := fun s ↦
      (by convert (hasDerivAt_id' s).const_mul (2 * Real.exp B) using 1; ring :
        HasDerivAt (fun τ : ℝ ↦ 2 * Real.exp B * τ) (2 * Real.exp B) s).sub
          ((Real.hasDerivAt_exp s).sub_const 1)
    have hg'_mono : MonotoneOn g' (Set.Iic B) :=
      monotoneOn_of_deriv_nonneg (convex_Iic B)
        (fun s _ ↦ (hg'_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg'_d s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hg'_d s).deriv]
          linarith [Real.exp_le_exp.mpr (interior_subset hs : s ≤ B), Real.exp_pos B]
    have hg'0 : g' 0 = 0 := by simp [g']
    have hg0 : g 0 = 0 := by simp [g]
    have h0 : 0 ≤ g p := by
      rw [← hg0]
      exact monotoneOn_of_deriv_nonneg (convex_Icc 0 B)
        (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hg_d s).deriv, ← hg'0]
          have hs' : s ∈ Set.Icc (0 : ℝ) B := interior_subset hs
          exact hg'_mono (mem_Iic.mpr hB) hs'.2 hs'.1)
        ⟨le_rfl, hB⟩ ⟨hp0, (abs_le.mp hp).2⟩ hp0
    dsimp only [g] at h0; linarith
  · have h1 : Real.exp p - 1 - p ≤ (1 / 2 : ℝ) * p ^ 2 := by
      let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - (Real.exp s - 1 - s)
      have hg_d : ∀ s, HasDerivAt g (s - (Real.exp s - 1)) s := fun s ↦ by
        have h := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
        convert h.sub (((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)) using 1
        ring
      have hmono : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
            rw [(hg_d s).deriv]
            linarith [Real.add_one_le_exp s]
      have hle := hmono hp0.le le_rfl hp0.le
      simp only [g, zero_pow two_ne_zero, mul_zero, Real.exp_zero, sub_self] at hle
      linarith
    have hexpB : (1 / 2 : ℝ) ≤ Real.exp B := by linarith [Real.one_le_exp hB]
    nlinarith [sq_nonneg p]

private lemma modelLinearRobin_bdTaylor_le_sq (y : EuclideanSpace ℝ (Fin 1)) {l r p R B : ℝ}
    (hB : 0 ≤ B) (hl : |l| ≤ R) (hr : |r| ≤ R) (hp : |p| ≤ B) :
    bdTaylorFunctional modelLinearRobin y l r p ≤
      ((Real.pi / 2) * (1 + 2 * R) * (Real.exp (2 * R) + 1) * Real.exp B) * p ^ 2 := by
  rw [modelLinearRobin_bdTaylorFunctional]
  have hdiff : |l - r| ≤ 2 * R := by
    calc |l - r| ≤ |l| + |r| := abs_sub _ _
      _ ≤ 2 * R := by linarith
  have hbw_le : bernWeight (l - r) ≤ 1 + 2 * R :=
    (bernWeight_le_one_add_abs _).trans (by linarith)
  have hexp_lr : Real.exp (l - r) ≤ Real.exp (2 * R) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hdiff)
  have hp1 : Real.exp p - 1 - p ≤ Real.exp B * p ^ 2 := exp_sub_one_sub_le_sq_of_abs hB hp
  have hp2 : Real.exp (-p) - 1 - (-p) ≤ Real.exp B * p ^ 2 := by
    have h := exp_sub_one_sub_le_sq_of_abs hB (by rwa [abs_neg])
    rwa [neg_sq] at h
  have hnn1 : 0 ≤ Real.exp p - 1 - p := by linarith [Real.add_one_le_exp p]
  have hnn2 : 0 ≤ Real.exp (-p) - 1 - (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hbw_exp : bernWeight (l - r) * Real.exp (l - r) ≤ (1 + 2 * R) * Real.exp (2 * R) :=
    mul_le_mul hbw_le hexp_lr (Real.exp_pos _).le (by linarith [abs_nonneg l, hl])
  have hterm1 : bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1 - p) ≤
      ((1 + 2 * R) * Real.exp (2 * R)) * (Real.exp B * p ^ 2) :=
    mul_le_mul hbw_exp hp1 hnn1 (mul_nonneg (by linarith [abs_nonneg l, hl]) (Real.exp_pos _).le)
  have hterm2 : bernWeight (l - r) * (Real.exp (-p) - 1 - (-p)) ≤
      (1 + 2 * R) * (Real.exp B * p ^ 2) :=
    mul_le_mul hbw_le hp2 hnn2 (by linarith [abs_nonneg l, hl])
  have hsum : bernWeight (l - r) * Real.exp (l - r) * (Real.exp p - 1 - p) +
      bernWeight (l - r) * (Real.exp (-p) - 1 - (-p)) ≤
      ((1 + 2 * R) * (Real.exp (2 * R) + 1) * Real.exp B) * p ^ 2 := by
    linarith
  nlinarith [half_pos Real.pi_pos]

private lemma modelLinearRobin_hasQuadraticBoundaryTaylor :
    HasQuadraticBoundaryTaylor modelLinearRobin := by
  rw [hasQuadraticBoundaryTaylor_iff]
  refine ⟨fun y l r p _ _ _ ↦ ?_, fun K_l _ hKl K_r _ hKr ↦ ?_⟩
  · rw [modelLinearRobin_bdTaylorFunctional]
    exact mul_nonneg (half_pos Real.pi_pos).le
      (add_nonneg
        (mul_nonneg (mul_nonneg (bernWeight_pos _).le (Real.exp_pos _).le)
          (by linarith [Real.add_one_le_exp p]))
        (mul_nonneg (bernWeight_pos _).le (by linarith [Real.add_one_le_exp (-p)])))
  · obtain ⟨Ml, hMl⟩ := hKl.exists_bound_of_continuousOn continuous_id.continuousOn
    obtain ⟨Mr, hMr⟩ := hKr.exists_bound_of_continuousOn continuous_id.continuousOn
    let R : ℝ := max (max Ml 0) (max Mr 0)
    have hR_nn : 0 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    let C₀ : ℝ := (Real.pi / 2) * (1 + 2 * R) * (Real.exp (2 * R) + 1) * Real.exp 1
    refine ⟨1, one_pos, C₀, by positivity, fun y _ l hl r hr p hp ↦ ?_⟩
    have hl_le : |l| ≤ R := by
      have h := hMl l hl; rw [id_eq, Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hr_le : |r| ≤ R := by
      have h := hMr r hr; rw [id_eq, Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    exact modelLinearRobin_bdTaylor_le_sq y zero_le_one hl_le hr_le hp

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
  ext i
  fin_cases i
  simp [Matrix.toEuclideanLin]

/-- Non-vacuity witness for `tendsto_totalWork_quasiStatic_equilibrium`: a spatially inhomogeneous
1D linear-Robin equilibrium protocol on `(0, 1)` transitioning from `rhoBar₀ = 0` to
`rhoBar₁(x) = cos((π/2)(x₀ - 1/2)) ≠ 0` jointly satisfies `rhoBar₀ ≠ rhoBar₁` and every hypothesis
and conclusion of `tendsto_totalWork_quasiStatic_equilibrium`. -/
theorem quasiStatic_equilibrium_nonvacuous :
    ∃ (M : DiffusiveMedium 1)
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (T δ₀ : ℝ)
      (K_l K_r : Set ℝ)
      (E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (lam rhoBar : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (rhoBar₀ rhoBar₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsDiffusiveMedium M ∧ IsEquilibriumBoundary M ∧ HasQuadraticBoundaryTaylor M ∧
      IsOpen U ∧ closure M.domain ⊆ U ∧
      0 < T ∧ 0 < δ₀ ∧
      K_l ⊆ M.potentialRange ∧ IsCompact K_l ∧
      K_r ⊆ M.densityRange ∧ IsCompact K_r ∧
      rhoBar₀ ≠ rhoBar₁ ∧
      (∀ s ≥ 0, IsEquilibriumState M (E s) (lam s) (rhoBar s)) ∧
      (∀ s ≥ T, rhoBar s = rhoBar₁) ∧
      (∀ s ≥ 0, ContDiffOn ℝ 1 (rhoBar s) U ∧ MapsTo (rhoBar s) U K_r) ∧
      (∀ s ≥ 0, ContDiffOn ℝ 1 (E s) U) ∧
      (∀ s ≥ 0, ContinuousOn (lam s) (frontier M.domain) ∧
        MapsTo (lam s) (frontier M.domain) K_l) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, u δ 0 = rhoBar₀) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀,
        SolvesHydrodynamicEq M (rescaleTime δ E) (rescaleTime δ lam) (Set.Ici 0) (u δ)) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ici 0,
        ContDiffOn ℝ 2 (u δ t) U ∧ MapsTo (u δ t) U K_r) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, ∀ R ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 R, ∀ x ∈ M.domain,
        |freeEnergyDeriv M (u δ t x) * divergence (current M (rescaleTime δ E t) (u δ t)) x| ≤
          C) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, Tendsto (fun R ↦ freeEnergyFunctional M (u δ R)) atTop
        (𝓝 (freeEnergyFunctional M rhoBar₁))) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ instantaneousPower M (rescaleTime δ lam t)
        (rescaleTime δ E t) (u δ t)) (Set.Ici 0)) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ x in M.domain,
        ⟪current M (rescaleTime δ E t) (u δ t) x,
          Matrix.toEuclideanLin (M.mobility (u δ t x))⁻¹
            (current M (rescaleTime δ E t) (u δ t) x)⟫_ℝ) (Set.Ici 0)) ∧
      (∀ δ ∈ Set.Ioo 0 δ₀, IntegrableOn (fun t ↦ ∫ y,
        bdTaylorFunctional M y (rescaleTime δ lam t y) (u δ t y)
          (freeEnergyDeriv M (u δ t y) - rescaleTime δ lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) (Set.Ici 0)) ∧
      (∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        (∀ t ∈ Set.Icc 0 (T / δ),
          (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
            ∇ (fun z ↦ freeEnergyDeriv M (rhoBar (δ * t) z)) x‖ ≤ C_tr * δ) ∧
          (∀ y ∈ frontier M.domain,
            |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar (δ * t) y)| ≤ C_tr * δ)) ∧
        (∀ t ≥ T / δ,
          (∀ x ∈ M.domain, ‖∇ (fun z ↦ freeEnergyDeriv M (u δ t z)) x -
            ∇ (fun z ↦ freeEnergyDeriv M (rhoBar₁ z)) x‖ ≤
              C_tr * δ * Real.exp (-γ * (t - T / δ))) ∧
          (∀ y ∈ frontier M.domain,
            |freeEnergyDeriv M (u δ t y) - freeEnergyDeriv M (rhoBar₁ y)| ≤
              C_tr * δ * Real.exp (-γ * (t - T / δ))))) ∧
      Tendsto (fun δ ↦ totalWork M (rescaleTime δ lam) (rescaleTime δ E) (u δ))
        (𝓝[>] 0) (𝓝 (freeEnergyFunctional M rhoBar₁ - freeEnergyFunctional M rhoBar₀)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let om : ℝ := Real.pi / 2
  let μ : ℝ := om ^ 2
  have hom : 0 < om := half_pos Real.pi_pos
  have hμ : 0 < μ := sq_pos_of_pos hom
  let U1D : Set (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.euclideanInterval (-1 / 4) (5 / 4)
  have hdom_cl : closure modelLinearRobin.domain ⊆ U1D := by
    change closure (MeasureTheory.euclideanInterval 0 1) ⊆ U1D
    rw [← modelOneD_domain]
    exact closure_modelOneD_subset_U1D
  let K : Set ℝ := Set.Icc (-(1 + 1 / μ)) (1 + 1 / μ)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (om * (x 0 - 1 / 2))
  let gradφ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (-om * Real.sin (om * (x 0 - 1 / 2))) • e₀
  let c : ℝ → ℝ := fun s ↦ max 0 (min s 1)
  let h : ℝ → ℝ → ℝ := fun δ t ↦
    if t ≤ 1 / δ then δ * t - (δ / μ) * (1 - Real.exp (-μ * t))
    else 1 - (δ / μ) * (1 - Real.exp (-μ / δ)) * Real.exp (-μ * (t - 1 / δ))
  let g : ℝ → ℝ → ℝ := fun δ t ↦ h δ t - c (δ * t)
  let E : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun s x ↦ c s • gradφ x
  let lam : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s x ↦ c s * φ x
  let rhoBar : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s x ↦ c s * φ x
  let rhoBar₀ : EuclideanSpace ℝ (Fin 1) → ℝ := 0
  let rhoBar₁ : EuclideanSpace ℝ (Fin 1) → ℝ := φ
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun δ t x ↦ h δ t * φ x
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀
  have hproj_L0 : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 = L0 x := fun x ↦ by
    simp [L0, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hL0_fd : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) L0 x := fun x ↦ by
    rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = ⇑L0 from funext hproj_L0]
    exact L0.hasFDerivAt
  have harg_fd : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ om * (z 0 - 1 / 2)) (om • L0) x := fun x ↦
    ((hL0_fd x).sub_const (1 / 2 : ℝ)).const_mul om
  have hφ_hasGrad : ∀ x, HasGradientAt φ (gradφ x) x := fun x ↦ by
    have hderiv_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (gradφ x) =
        (-Real.sin (om * (x 0 - 1 / 2))) • (om • L0) := by
      ext v
      simp [gradφ, L0, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      ring
    rw [HasGradientAt, HasGradientAtFilter, hderiv_eq]
    exact (Real.hasDerivAt_cos (om * (x 0 - 1 / 2))).comp_hasFDerivAt x (harg_fd x)
  have hφ_grad : ∀ x, ∇ φ x = gradφ x := fun x ↦ (hφ_hasGrad x).gradient
  have hφ_cmul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ∇ (fun z ↦ a * φ z) x = a • gradφ x := fun a x ↦ by
    have hd : HasGradientAt (fun z ↦ a * φ z) (a • gradφ x) x := by
      rw [HasGradientAt, HasGradientAtFilter, map_smul]
      exact HasFDerivAt.const_mul (hφ_hasGrad x) a
    exact hd.gradient
  have hgradφ_div : ∀ x, divergence gradφ x = -μ * φ x := fun x ↦ by
    let gφ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -om * Real.sin (om * (z 0 - 1 / 2))
    have hgφ_fd : HasFDerivAt gφ ((-μ * φ x) • L0) x := by
      have hderiv_eq : (-μ * φ x) • L0 =
          (-om) • (Real.cos (om * (x 0 - 1 / 2)) • (om • L0)) := by
        ext v
        simp [φ, μ]
        ring
      rw [hderiv_eq]
      exact ((Real.hasDerivAt_sin (om * (x 0 - 1 / 2))).comp_hasFDerivAt x
        (harg_fd x)).const_mul (-om)
    have hfd : HasFDerivAt gradφ (((-μ * φ x) • L0).smulRight e₀) x :=
      hgφ_fd.smul_const e₀
    rw [divergence_def, hfd.fderiv]
    let b := EuclideanSpace.basisFun (Fin 1) ℝ
    have htr := LinearMap.trace_eq_sum_inner
      ((↑(((-μ * φ x) • L0).smulRight e₀) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))) b
    rw [htr, Fin.sum_univ_one]
    have hb0 : b 0 = e₀ := by
      ext i; fin_cases i; simp [b, e₀]
    rw [hb0]
    simp [L0, e₀, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left, inner_self_eq_norm_sq_to_K]
  have hlin_cd : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ om * (z 0 - 1 / 2)) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ om * (z 0 - 1 / 2)) =
        fun z ↦ om * (L0 z - 1 / 2) from funext fun z ↦ by rw [hproj_L0 z]]
    exact contDiff_const.mul (L0.contDiff.sub contDiff_const)
  have hφ_cd : ∀ {n : ℕ∞}, ContDiffOn ℝ n φ U1D := fun {_} ↦
    ((Real.contDiff_cos.comp hlin_cd).of_le le_top).contDiffOn
  have hgradφ_cd : ContDiffOn ℝ 1 gradφ U1D :=
    (((contDiff_const.mul (Real.contDiff_sin.comp hlin_cd)).smul contDiff_const).of_le
      (by norm_num)).contDiffOn
  have hφ_abs_le : ∀ x, |φ x| ≤ 1 := fun x ↦ Real.abs_cos_le_one _
  have hgradφ_norm_le : ∀ x, ‖gradφ x‖ ≤ om := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hom]
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    rw [he0, mul_one]
    exact mul_le_of_le_one_right hom.le (Real.abs_sin_le_one _)
  have hc_bounds : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc_zero : c 0 = 0 := by simp [c]
  have hc_ge_one : ∀ s ≥ 1, c s = 1 := fun s hs ↦ by
    simp [c, min_eq_right hs]
  have hc_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, c s = s := fun s hs ↦ by
    simp [c, min_eq_left hs.2, max_eq_right hs.1]
  have hc_cont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcur_eq : ∀ r : EuclideanSpace ℝ (Fin 1) → ℝ, ∀ (a b : ℝ),
      (∀ x, r x = b * φ x) → (∀ x, ∇ r x = b • gradφ x) →
      ∀ x, current modelLinearRobin (fun z ↦ a • gradφ z) r x = (a - b) • gradφ x :=
    fun r a b _ hgr x ↦ by
      rw [current_apply, hgr x]
      dsimp only [modelLinearRobin]
      rw [toEuclideanLin_one_apply, toEuclideanLin_one_apply, ← neg_smul, ← add_smul,
        neg_add_eq_sub]
  have hE_grad : ∀ s x, ∇ (rhoBar s) x = E s x := fun s x ↦ hφ_cmul (c s) x
  have heq_s : ∀ s ≥ 0, IsEquilibriumState modelLinearRobin (E s) (lam s) (rhoBar s) := fun s _ ↦ by
    have hcur0 : ∀ x, current modelLinearRobin (E s) (rhoBar s) x = 0 := fun x ↦ by
      have h := hcur_eq (rhoBar s) (c s) (c s) (fun _ ↦ rfl) (hE_grad s) x
      simpa [E] using h
    rw [isEquilibriumState_iff, isStationaryProfile_iff]
    refine ⟨⟨fun x _ ↦ ?_, fun y _ ↦ ?_⟩, fun x _ ↦ hcur0 x, fun y _ ↦ hcur0 y⟩
    · rw [show current modelLinearRobin (E s) (rhoBar s) = 0 from funext hcur0, divergence_def]
      simp
    · rw [hcur0 y, inner_zero_left, bdHamiltonianDerivF_def]
      change (0 : ℝ) = -((Real.pi / 2) * bdMomentDerivP modelLinearRobin (lam s y) (rhoBar s y) 0)
      rw [modelLinearRobin_bdMomentDerivP_zero]
      simp [lam, rhoBar]
  have hfr_eq : frontier modelLinearRobin.domain =
      {EuclideanSpace.single (0 : Fin 1) 0, EuclideanSpace.single (0 : Fin 1) 1} :=
    frontier_euclideanInterval zero_lt_one
  have hbd_dot : ∀ y ∈ frontier modelLinearRobin.domain,
      ⟪gradφ y, outerUnitNormal modelLinearRobin.domain y⟫_ℝ = -om * φ y := fun y hy ↦ by
    rw [hfr_eq, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [outerUnitNormal_def]
      change ⟪gradφ (EuclideanSpace.single (0 : Fin 1) 0),
        TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
          (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single (0 : Fin 1) 0)⟫_ℝ = _
      rw [outerNormal_euclideanInterval_left zero_lt_one, inner_neg_right,
        inner_smul_left, EuclideanSpace.inner_single_right]
      simp only [e₀, PiLp.single_apply, ↓reduceIte, conj_trivial, mul_one,
        show om * (0 - 1 / 2) = -(Real.pi / 4) by simp [om]; ring, Real.sin_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four, φ, Real.cos_neg]
      ring
    · rw [outerUnitNormal_def]
      change ⟪gradφ (EuclideanSpace.single (0 : Fin 1) 1),
        TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
          (MeasureTheory.euclideanInterval 0 1) (EuclideanSpace.single (0 : Fin 1) 1)⟫_ℝ = _
      rw [outerNormal_euclideanInterval_right zero_lt_one, inner_smul_left,
        EuclideanSpace.inner_single_right]
      simp only [e₀, PiLp.single_apply, ↓reduceIte, conj_trivial, mul_one,
        show om * (1 - 1 / 2) = Real.pi / 4 by simp [om]; ring, Real.sin_pi_div_four,
        Real.cos_pi_div_four, φ]
  have hg_le_part1 : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (1 / δ),
      g δ t = -(δ / μ) * (1 - Real.exp (-μ * t)) ∧ |g δ t| ≤ δ / μ := fun δ hδ t ht ↦ by
    have hδ_pos : 0 < δ := hδ.1
    have hc_t : c (δ * t) = δ * t := hc_Icc (δ * t)
      ⟨mul_nonneg hδ_pos.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hδ_pos.le).trans
        (by rw [mul_one_div_cancel hδ_pos.ne'])⟩
    have hg_eq : g δ t = -(δ / μ) * (1 - Real.exp (-μ * t)) := by
      dsimp only [g, h]
      split_ifs with hif
      · rw [hc_t]; ring
      · exact False.elim (hif ht.2)
    refine ⟨hg_eq, ?_⟩
    rw [hg_eq, abs_mul, abs_neg, abs_of_pos (div_pos hδ_pos hμ)]
    have h1 : 0 ≤ 1 - Real.exp (-μ * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    have h2 : 1 - Real.exp (-μ * t) ≤ 1 := by linarith [Real.exp_pos (-μ * t)]
    rw [abs_of_nonneg h1]
    exact mul_le_of_le_one_right (div_pos hδ_pos hμ).le h2
  have hg_le_part2 : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ (1 / δ),
      g δ t = -(δ / μ) * (1 - Real.exp (-μ / δ)) * Real.exp (-μ * (t - 1 / δ)) ∧
      |g δ t| ≤ (δ / μ) * Real.exp (-μ * (t - 1 / δ)) := fun δ hδ t ht ↦ by
    have hδ_pos : 0 < δ := hδ.1
    have hdt : 1 ≤ δ * t := (by rw [mul_one_div_cancel hδ_pos.ne'] : 1 = δ * (1 / δ)).le.trans
      (mul_le_mul_of_nonneg_left ht hδ_pos.le)
    have hc_t : c (δ * t) = 1 := hc_ge_one (δ * t) hdt
    have hg_eq : g δ t = -(δ / μ) * (1 - Real.exp (-μ / δ)) * Real.exp (-μ * (t - 1 / δ)) := by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · dsimp only [g, h]
        split_ifs with hif
        · have h1δ : δ * (1 / δ) = 1 := mul_one_div_cancel hδ_pos.ne'
          have h2δ : -μ * (1 / δ) = -μ / δ := by ring
          rw [hc_t, sub_self, mul_zero, Real.exp_zero, mul_one, h1δ, h2δ]; ring
        · exact False.elim (hif le_rfl)
      · dsimp only [g, h]
        split_ifs with hif
        · exact False.elim (not_le.mpr hgt hif)
        · rw [hc_t]; ring
    refine ⟨hg_eq, ?_⟩
    rw [hg_eq, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hδ_pos hμ),
      abs_of_pos (Real.exp_pos _)]
    have h1 : 0 ≤ 1 - Real.exp (-μ / δ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le)
        hδ_pos.le))
    have h2 : 1 - Real.exp (-μ / δ) ≤ 1 := by linarith [Real.exp_pos (-μ / δ)]
    rw [abs_of_nonneg h1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_pos hδ_pos hμ).le h2)
      (Real.exp_pos _).le
  have hg_abs_all : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0, |g δ t| ≤ δ / μ := fun δ hδ t ht ↦ by
    rcases le_or_gt t (1 / δ) with hle | hgt
    · exact (hg_le_part1 δ hδ t ⟨ht, hle⟩).2
    · have h2 := (hg_le_part2 δ hδ t hgt.le).2
      have hexp : Real.exp (-μ * (t - 1 / δ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (by linarith))
      exact h2.trans (mul_le_of_le_one_right (div_pos hδ.1 hμ).le hexp)
  have hg_exp_tail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ (1 / δ),
      |g δ t| ≤ ((δ / μ) * Real.exp (μ / δ)) * Real.exp (-μ * t) := fun δ hδ t ht ↦ by
    calc |g δ t| ≤ (δ / μ) * Real.exp (-μ * (t - 1 / δ)) := (hg_le_part2 δ hδ t ht).2
      _ = ((δ / μ) * Real.exp (μ / δ)) * Real.exp (-μ * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hδ.1.ne']; ring
  have hh_deriv : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivAt (h δ) (-μ * g δ t) t := fun δ hδ t ht ↦ by
    have hδ_pos : 0 < δ := hδ.1
    let h₁ : ℝ → ℝ := fun τ ↦ δ * τ - (δ / μ) * (1 - Real.exp (-μ * τ))
    let h₂ : ℝ → ℝ := fun τ ↦ 1 - (δ / μ) * (1 - Real.exp (-μ / δ)) * Real.exp (-μ * (τ - 1 / δ))
    have hd1 : ∀ τ, HasDerivAt h₁ (δ * (1 - Real.exp (-μ * τ))) τ := fun τ ↦ by
      have hlin := (hasDerivAt_id' τ).const_mul δ
      have hexp := ((hasDerivAt_id' τ).const_mul (-μ)).exp
      have hd := hlin.sub (((hasDerivAt_const τ 1).sub hexp).const_mul (δ / μ))
      convert hd using 1
      field_simp [hμ.ne']
      ring
    have hd2 : ∀ τ, HasDerivAt h₂
        (δ * (1 - Real.exp (-μ / δ)) * Real.exp (-μ * (τ - 1 / δ))) τ := fun τ ↦ by
      have hexp := (((hasDerivAt_id' τ).sub_const (1 / δ)).const_mul (-μ)).exp
      have hd := (hasDerivAt_const τ 1).sub
        (hexp.const_mul ((δ / μ) * (1 - Real.exp (-μ / δ))))
      convert hd using 1
      field_simp [hμ.ne']
      ring
    rcases lt_trichotomy t (1 / δ) with hlt | rfl | hgt
    · have heq : h δ =ᶠ[𝓝 t] h₁ := by
        filter_upwards [Iio_mem_nhds hlt] with τ hτ
        dsimp only [h, h₁]; split_ifs with hif
        · rfl
        · exact False.elim (hif hτ.le)
      have hg1 := (hg_le_part1 δ hδ t ⟨ht, hlt.le⟩).1
      rw [show -μ * g δ t = δ * (1 - Real.exp (-μ * t)) by rw [hg1]; field_simp [hμ.ne']]
      exact (hd1 t).congr_of_eventuallyEq heq
    · have heq1 : Set.EqOn (h δ) h₁ (Set.Iic (1 / δ)) := fun τ hτ ↦ by
        dsimp only [h, h₁]; split_ifs with hif
        · rfl
        · exact False.elim (hif hτ)
      have heq2 : Set.EqOn (h δ) h₂ (Set.Ici (1 / δ)) := fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ with rfl | hgt'
        · dsimp only [h, h₂]
          split_ifs with hif
          · have h1δ : δ * (1 / δ) = 1 := mul_one_div_cancel hδ_pos.ne'
            have h2δ : -μ * (1 / δ) = -μ / δ := by ring
            rw [sub_self, mul_zero, Real.exp_zero, mul_one, h1δ, h2δ]
          · exact False.elim (hif le_rfl)
        · dsimp only [h, h₂]
          split_ifs with hif
          · exact False.elim (not_le.mpr hgt' hif)
          · rfl
      have hw1 : HasDerivWithinAt (h δ) (δ * (1 - Real.exp (-μ / δ))) (Set.Iic (1 / δ)) (1 / δ) :=
        ((hd1 (1 / δ)).hasDerivWithinAt.congr heq1 (heq1 le_rfl)).congr_deriv
          (by rw [show -μ * (1 / δ) = -μ / δ by ring])
      have hw2 : HasDerivWithinAt (h δ) (δ * (1 - Real.exp (-μ / δ))) (Set.Ici (1 / δ)) (1 / δ) :=
        ((hd2 (1 / δ)).hasDerivWithinAt.congr heq2 (heq2 le_rfl)).congr_deriv
          (by simp)
      have hw_all := hw1.union hw2
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hw_all
      have hg1 := (hg_le_part2 δ hδ (1 / δ) le_rfl).1
      rw [show -μ * g δ (1 / δ) = δ * (1 - Real.exp (-μ / δ)) by
        rw [hg1, sub_self, mul_zero, Real.exp_zero, mul_one]; field_simp [hμ.ne']]
      exact hw_all
    · have heq : h δ =ᶠ[𝓝 t] h₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with τ hτ
        dsimp only [h, h₂]; split_ifs with hif
        · exact False.elim (not_le.mpr hτ hif)
        · rfl
      have hg2 := (hg_le_part2 δ hδ t hgt.le).1
      rw [show -μ * g δ t = δ * (1 - Real.exp (-μ / δ)) * Real.exp (-μ * (t - 1 / δ)) by
        rw [hg2]; field_simp [hμ.ne']]
      exact (hd2 t).congr_of_eventuallyEq heq
  have hh_cont : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (h δ) (Set.Ici 0) := fun δ hδ t ht ↦
    (hh_deriv δ hδ t ht).continuousAt.continuousWithinAt
  have hg_cont : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (g δ) (Set.Ici 0) := fun δ hδ ↦
    (hh_cont δ hδ).sub (hc_cont.comp (continuous_const.mul continuous_id)).continuousOn
  have hK_pot : K ⊆ modelLinearRobin.potentialRange := subset_univ K
  have hK_den : K ⊆ modelLinearRobin.densityRange := subset_univ K
  have hrho_maps : ∀ s ≥ 0, MapsTo (rhoBar s) U1D K := fun s _ x _ ↦ by
    have hcs := hc_bounds s
    have hle : |c s * φ x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hcs.1]
      exact (mul_le_of_le_one_right hcs.1 (hφ_abs_le x)).trans hcs.2
    rw [mem_Icc, ← abs_le]
    exact hle.trans (by linarith [div_pos zero_lt_one hμ])
  have hu_maps : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ici 0, MapsTo (u δ t) U1D K :=
    fun δ hδ t ht x _ ↦ by
      have hg_bnd : |g δ t| ≤ 1 / μ := (hg_abs_all δ hδ t ht).trans
        (div_le_div_of_nonneg_right hδ.2.le hμ.le)
      have hcs := hc_bounds (δ * t)
      have hh_eq : h δ t = c (δ * t) + g δ t := by dsimp only [g]; ring
      have hh_bnd : |h δ t| ≤ 1 + 1 / μ := by
        rw [hh_eq]
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg hcs.1]; exact hcs.2) hg_bnd)
      rw [mem_Icc, ← abs_le]
      dsimp only [u]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hφ_abs_le x)).trans hh_bnd
  have hu_cur : ∀ δ t z, current modelLinearRobin (rescaleTime δ E t) (u δ t) z =
      (-g δ t) • gradφ z := fun δ t z ↦ by
    have hc_eq := hcur_eq (u δ t) (c (δ * t)) (h δ t) (fun _ ↦ rfl) (hφ_cmul (h δ t)) z
    simpa [rescaleTime_apply, E, g] using hc_eq
  have hu_div : ∀ δ t, ∀ x ∈ modelLinearRobin.domain,
      divergence (current modelLinearRobin (rescaleTime δ E t) (u δ t)) x = μ * g δ t * φ x :=
    fun δ t x hx ↦ by
      have hxU : x ∈ U1D := hdom_cl (subset_closure hx)
      have hfd_smul : fderiv ℝ (fun z ↦ (-g δ t) • gradφ z) x = (-g δ t) • fderiv ℝ gradφ x :=
        (((hgradφ_cd.differentiableOn one_ne_zero x hxU).differentiableAt
          ((isOpen_euclideanInterval (-1 / 4) (5 / 4)).mem_nhds hxU)).hasFDerivAt.const_smul
            (-g δ t)).fderiv
      rw [show current modelLinearRobin (rescaleTime δ E t) (u δ t) =
          fun z ↦ (-g δ t) • gradφ z from funext (hu_cur δ t),
        divergence_def, hfd_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul,
        smul_eq_mul, ← divergence_def, hgradφ_div x]
      ring
  have hsol : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      SolvesHydrodynamicEq modelLinearRobin (rescaleTime δ E) (rescaleTime δ lam) (Set.Ici 0)
        (u δ) := fun δ hδ ↦ by
    rw [solvesHydrodynamicEq_iff]
    refine ⟨fun t ht x hx ↦ ?_, fun t ht y hy ↦ ?_⟩
    · rw [hu_div δ t x hx]
      convert (hh_deriv δ hδ t ht).mul_const (φ x) using 1
      ring
    · rw [hu_cur δ t y, inner_smul_left, hbd_dot y hy, bdHamiltonianDerivF_def]
      simp only [conj_trivial, Pi.zero_apply, rescaleTime_apply]
      change (-g δ t) * (-om * φ y) =
        -((Real.pi / 2) * bdMomentDerivP modelLinearRobin (lam (δ * t) y) (u δ t y) 0)
      rw [modelLinearRobin_bdMomentDerivP_zero]
      dsimp only [om, g, lam, u]
      ring
  have hbulk_int_eq : ∀ δ t,
      (∫ x in modelLinearRobin.domain,
        ⟪current modelLinearRobin (rescaleTime δ E t) (u δ t) x,
          Matrix.toEuclideanLin (modelLinearRobin.mobility (u δ t x))⁻¹
            (current modelLinearRobin (rescaleTime δ E t) (u δ t) x)⟫_ℝ) =
      (g δ t) ^ 2 * ∫ x in modelLinearRobin.domain, ‖gradφ x‖ ^ 2 := fun δ t ↦ by
    have hpt : ∀ x, ⟪current modelLinearRobin (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (modelLinearRobin.mobility (u δ t x))⁻¹
          (current modelLinearRobin (rescaleTime δ E t) (u δ t) x)⟫_ℝ =
        (g δ t) ^ 2 * ‖gradφ x‖ ^ 2 := fun x ↦ by
      rw [hu_cur]
      dsimp only [modelLinearRobin]
      rw [inv_one, toEuclideanLin_one_apply, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, conj_trivial]
      ring
    simp_rw [hpt, integral_const_mul]
  have hpower_eq : ∀ δ t,
      instantaneousPower modelLinearRobin (rescaleTime δ lam t) (rescaleTime δ E t) (u δ t) =
      (c (δ * t) * g δ t) *
        ((∫ y, φ y * ⟪gradφ y, outerUnitNormal modelLinearRobin.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) -
          ∫ x in modelLinearRobin.domain, ‖gradφ x‖ ^ 2) := fun δ t ↦ by
    rw [instantaneousPower_def]
    simp_rw [hu_cur, rescaleTime_apply]
    dsimp only [lam, E]
    simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
    have h1 : (∫ y, (c (δ * t) * φ y) *
          (-g δ t * ⟪gradφ y, outerUnitNormal modelLinearRobin.domain y⟫_ℝ)
        ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) =
        -(c (δ * t) * g δ t) *
          ∫ y, φ y * ⟪gradφ y, outerUnitNormal modelLinearRobin.domain y⟫_ℝ
            ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have h2 : (∫ x in modelLinearRobin.domain, c (δ * t) * (-g δ t * ‖gradφ x‖ ^ 2)) =
        -(c (δ * t) * g δ t) * ∫ x in modelLinearRobin.domain, ‖gradφ x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_euclideanInterval 0 1).measurableSet fun x _ ↦ by ring
    rw [h1, h2]
    ring
  have hbd_cont_eval : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ContinuousOn (fun t ↦ ∫ y, bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y)
        (u δ t y) (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) (Set.Ici 0) := fun δ hδ ↦ by
    have hsurf : ∀ t, (∫ y, bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y)
        (u δ t y) (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) =
        bdTaylorFunctional modelLinearRobin (EuclideanSpace.single 0 0)
          (rescaleTime δ lam t (EuclideanSpace.single 0 0))
          (u δ t (EuclideanSpace.single 0 0))
          (freeEnergyDeriv modelLinearRobin (u δ t (EuclideanSpace.single 0 0)) -
            rescaleTime δ lam t (EuclideanSpace.single 0 0)) +
        bdTaylorFunctional modelLinearRobin (EuclideanSpace.single 0 1)
          (rescaleTime δ lam t (EuclideanSpace.single 0 1))
          (u δ t (EuclideanSpace.single 0 1))
          (freeEnergyDeriv modelLinearRobin (u δ t (EuclideanSpace.single 0 1)) -
            rescaleTime δ lam t (EuclideanSpace.single 0 1)) := fun t ↦ by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact setIntegral_frontier_euclideanInterval zero_lt_one _
    simp_rw [hsurf, rescaleTime_apply, modelLinearRobin_freeEnergyDeriv,
      modelLinearRobin_bdTaylorFunctional]
    have hpt_cont : ∀ y : EuclideanSpace ℝ (Fin 1), ContinuousOn (fun t ↦
        (Real.pi / 2) * (bernWeight (c (δ * t) * φ y - h δ t * φ y) *
          Real.exp (c (δ * t) * φ y - h δ t * φ y) *
            (Real.exp (h δ t * φ y - c (δ * t) * φ y) - 1 - (h δ t * φ y - c (δ * t) * φ y)) +
          bernWeight (c (δ * t) * φ y - h δ t * φ y) *
            (Real.exp (-(h δ t * φ y - c (δ * t) * φ y)) - 1 -
              (-(h δ t * φ y - c (δ * t) * φ y))))) (Set.Ici 0) := fun y ↦ by
      have hc_sub : ContinuousOn (fun t ↦ c (δ * t) * φ y) (Set.Ici 0) :=
        ((hc_cont.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
      have hh_sub : ContinuousOn (fun t ↦ h δ t * φ y) (Set.Ici 0) :=
        (hh_cont δ hδ).mul continuousOn_const
      have hbw : ContinuousOn (fun t ↦ bernWeight (c (δ * t) * φ y - h δ t * φ y)) (Set.Ici 0) :=
        bernWeight_continuous.comp_continuousOn (hc_sub.sub hh_sub)
      have hexp1 : ContinuousOn (fun t ↦ Real.exp (c (δ * t) * φ y - h δ t * φ y)) (Set.Ici 0) :=
        Real.continuous_exp.comp_continuousOn (hc_sub.sub hh_sub)
      have hexp2 : ContinuousOn
          (fun t ↦ Real.exp (h δ t * φ y - c (δ * t) * φ y) - 1 - (h δ t * φ y - c (δ * t) * φ y))
          (Set.Ici 0) :=
        ((Real.continuous_exp.comp_continuousOn (hh_sub.sub hc_sub)).sub continuousOn_const).sub
          (hh_sub.sub hc_sub)
      have hexp3 : ContinuousOn
          (fun t ↦ Real.exp (-(h δ t * φ y - c (δ * t) * φ y)) - 1 -
            (-(h δ t * φ y - c (δ * t) * φ y))) (Set.Ici 0) :=
        ((Real.continuous_exp.comp_continuousOn (hh_sub.sub hc_sub).neg).sub
          continuousOn_const).sub (hh_sub.sub hc_sub).neg
      exact continuousOn_const.mul (((hbw.mul hexp1).mul hexp2).add (hbw.mul hexp3))
    exact (hpt_cont _).add (hpt_cont _)
  have hrho_ne : rhoBar₀ ≠ rhoBar₁ := by
    intro heq
    have h0 := congrFun heq (EuclideanSpace.single 0 (1 / 2))
    simp [rhoBar₀, rhoBar₁, φ] at h0
  have heq_s' := heq_s
  have hpost_s : ∀ s ≥ 1, rhoBar s = rhoBar₁ := fun s hs ↦ by
    ext x; dsimp only [rhoBar, rhoBar₁]; rw [hc_ge_one s hs, one_mul]
  have hrho_reg_s : ∀ s ≥ 0, ContDiffOn ℝ 1 (rhoBar s) U1D ∧ MapsTo (rhoBar s) U1D K :=
    fun s hs ↦ ⟨hφ_cd.const_smul (c s), hrho_maps s hs⟩
  have hE_reg_s : ∀ s ≥ 0, ContDiffOn ℝ 1 (E s) U1D := fun s _ ↦ hgradφ_cd.const_smul (c s)
  have hlam_reg_s : ∀ s ≥ 0, ContinuousOn (lam s) (frontier modelLinearRobin.domain) ∧
      MapsTo (lam s) (frontier modelLinearRobin.domain) K := fun s hs ↦
    ⟨((hφ_cd (n := 1)).continuousOn.const_smul (c s)).mono (frontier_subset_closure.trans hdom_cl),
      (hrho_maps s hs).mono_left (frontier_subset_closure.trans hdom_cl)⟩
  have hu_init_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, u δ 0 = rhoBar₀ := fun δ hδ ↦ by
    ext x; dsimp only [u, rhoBar₀, h]
    split_ifs with hif
    · simp
    · exact False.elim (hif (div_nonneg zero_le_one hδ.1.le))
  have hu_reg_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ici 0,
      ContDiffOn ℝ 2 (u δ t) U1D ∧ MapsTo (u δ t) U1D K :=
    fun δ hδ t ht ↦ ⟨hφ_cd.const_smul (h δ t), hu_maps δ hδ t ht⟩
  have hdom_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ R ≥ 0, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 R,
      ∀ x ∈ modelLinearRobin.domain,
      |freeEnergyDeriv modelLinearRobin (u δ t x) *
        divergence (current modelLinearRobin (rescaleTime δ E t) (u δ t)) x| ≤ C :=
    fun δ hδ R _ ↦ ⟨(1 + 1 / μ) * (μ * (1 / μ) * 1), fun t ht x hx ↦ by
      have hdom_u := hu_maps δ hδ t ht.1 (hdom_cl (subset_closure hx))
      rw [mem_Icc, ← abs_le] at hdom_u
      rw [modelLinearRobin_freeEnergyDeriv, hu_div δ t x hx, abs_mul (u δ t x),
        abs_mul (μ * g δ t), abs_mul μ (g δ t), abs_of_pos hμ]
      have hg_bnd : |g δ t| ≤ 1 / μ :=
        (hg_abs_all δ hδ t ht.1).trans (div_le_div_of_nonneg_right hδ.2.le hμ.le)
      have hmul : |u δ t x| * (μ * |g δ t| * |φ x|) ≤ (1 + 1 / μ) * (μ * (1 / μ) * 1) :=
        mul_le_mul hdom_u (mul_le_mul (mul_le_mul_of_nonneg_left hg_bnd hμ.le) (hφ_abs_le x)
          (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      exact hmul⟩
  have hF_lim_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun R ↦ freeEnergyFunctional modelLinearRobin (u δ R)) atTop
        (𝓝 (freeEnergyFunctional modelLinearRobin rhoBar₁)) := fun δ hδ ↦ by
    have hh_lim : Tendsto (h δ) atTop (𝓝 1) := by
      have h_exp : Tendsto (fun R : ℝ ↦ (δ / μ) * (1 - Real.exp (-μ / δ)) *
          Real.exp (-μ * (R - 1 / δ))) atTop (𝓝 0) := by
        have hsub : Tendsto (fun R : ℝ ↦ -μ * (R - 1 / δ)) atTop atBot :=
          tendsto_atBot.mpr fun C ↦ by
            filter_upwards [eventually_ge_atTop (1 / δ + (-C) / μ)] with R hR
            have : -C ≤ μ * (R - 1 / δ) := by
              have := mul_le_mul_of_nonneg_left hR hμ.le
              field_simp [hμ.ne'] at this
              rw [mul_sub, mul_one_div]
              linarith
            linarith
        simpa using (Real.tendsto_exp_atBot.comp hsub).const_mul ((δ / μ) * (1 - Real.exp (-μ / δ)))
      have h_main : Tendsto (fun R ↦ 1 - (δ / μ) * (1 - Real.exp (-μ / δ)) *
          Real.exp (-μ * (R - 1 / δ))) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h_exp
      rw [sub_zero] at h_main
      refine h_main.congr' ?_
      filter_upwards [eventually_gt_atTop (1 / δ)] with R hR
      dsimp only [h]
      split_ifs with hif
      · exact False.elim (not_le.mpr hR hif)
      · rfl
    have hfe_eq : ∀ R : ℝ, freeEnergyFunctional modelLinearRobin (u δ R) =
        (h δ R) ^ 2 / 2 * ∫ x in modelLinearRobin.domain, (φ x) ^ 2 := fun R ↦ by
      rw [freeEnergyFunctional_def]
      dsimp only [modelLinearRobin, u]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_euclideanInterval 0 1).measurableSet fun x _ ↦ by ring
    have hfe1_eq : freeEnergyFunctional modelLinearRobin rhoBar₁ =
        (1 : ℝ) ^ 2 / 2 * ∫ x in modelLinearRobin.domain, (φ x) ^ 2 := by
      rw [freeEnergyFunctional_def]
      dsimp only [modelLinearRobin, rhoBar₁]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_euclideanInterval 0 1).measurableSet fun x _ ↦ by ring
    simp_rw [hfe_eq, hfe1_eq]
    exact ((hh_lim.pow 2).div_const 2).mul_const _
  have hp_int_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun t ↦ instantaneousPower modelLinearRobin (rescaleTime δ lam t)
        (rescaleTime δ E t) (u δ t)) (Set.Ici 0) := fun δ hδ ↦ by
    simp_rw [hpower_eq]
    set C_p : ℝ := (∫ y, φ y * ⟪gradφ y, outerUnitNormal modelLinearRobin.domain y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) -
      ∫ x in modelLinearRobin.domain, ‖gradφ x‖ ^ 2
    have hcont : ContinuousOn (fun t ↦ (c (δ * t) * g δ t) * C_p) (Set.Icc 0 (1 / δ)) :=
      (((hc_cont.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hg_cont δ hδ).mono Icc_subset_Ici_self)).mul continuousOn_const)
    have htail : IntegrableOn (fun t ↦ (c (δ * t) * g δ t) * C_p) (Set.Ioi (1 / δ)) := by
      have hconst_exp : IntegrableOn (fun t : ℝ ↦ |C_p| * ((δ / μ) * Real.exp (μ / δ)) *
          Real.exp (-μ * t)) (Set.Ioi (1 / δ)) :=
        (exp_neg_integrableOn_Ioi (1 / δ) hμ).const_mul _
      have hcont_tail : ContinuousOn (fun t ↦ (c (δ * t) * g δ t) * C_p) (Set.Ioi (1 / δ)) :=
        (((hc_cont.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hg_cont δ hδ)).mul continuousOn_const).mono
            (Ioi_subset_Ici (div_nonneg zero_le_one hδ.1.le))
      refine hconst_exp.mono' (hcont_tail.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hdt : 1 ≤ δ * t := (by rw [mul_one_div_cancel hδ.1.ne'] : 1 = δ * (1 / δ)).le.trans
        (mul_le_mul_of_nonneg_left ht.le hδ.1.le)
      rw [hc_ge_one (δ * t) hdt, one_mul, Real.norm_eq_abs, abs_mul]
      have hle := mul_le_mul_of_nonneg_right (hg_exp_tail δ hδ t ht.le) (abs_nonneg C_p)
      linarith
    rw [← Icc_union_Ioi_eq_Ici (div_nonneg zero_le_one hδ.1.le)]
    exact hcont.integrableOn_Icc.union htail
  have hb_int_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, IntegrableOn (fun t ↦ ∫ x in modelLinearRobin.domain,
      ⟪current modelLinearRobin (rescaleTime δ E t) (u δ t) x,
        Matrix.toEuclideanLin (modelLinearRobin.mobility (u δ t x))⁻¹
          (current modelLinearRobin (rescaleTime δ E t) (u δ t) x)⟫_ℝ) (Set.Ici 0) :=
    fun δ hδ ↦ by
      simp_rw [hbulk_int_eq]
      set C_b : ℝ := ∫ x in modelLinearRobin.domain, ‖gradφ x‖ ^ 2
      have hcont : ContinuousOn (fun t ↦ (g δ t) ^ 2 * C_b) (Set.Icc 0 (1 / δ)) :=
        (((hg_cont δ hδ).mono Icc_subset_Ici_self).pow 2).mul continuousOn_const
      have htail : IntegrableOn (fun t ↦ (g δ t) ^ 2 * C_b) (Set.Ioi (1 / δ)) := by
        have hconst_exp : IntegrableOn (fun t : ℝ ↦ |C_b| * ((δ / μ) * Real.exp (μ / δ)) ^ 2 *
            Real.exp (-(2 * μ) * t)) (Set.Ioi (1 / δ)) :=
          (exp_neg_integrableOn_Ioi (1 / δ) (by positivity : 0 < 2 * μ)).const_mul _
        have hcont_tail : ContinuousOn (fun t ↦ (g δ t) ^ 2 * C_b) (Set.Ioi (1 / δ)) :=
          (((hg_cont δ hδ).pow 2).mul continuousOn_const).mono
            (Ioi_subset_Ici (div_nonneg zero_le_one hδ.1.le))
        refine hconst_exp.mono' (hcont_tail.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hsq : |g δ t| ^ 2 ≤ ((δ / μ) * Real.exp (μ / δ)) ^ 2 * Real.exp (-(2 * μ) * t) := by
          calc |g δ t| ^ 2 ≤ (((δ / μ) * Real.exp (μ / δ)) * Real.exp (-μ * t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hg_exp_tail δ hδ t ht.le) 2
            _ = ((δ / μ) * Real.exp (μ / δ)) ^ 2 * Real.exp (-(2 * μ) * t) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        have hle := mul_le_mul_of_nonneg_right hsq (abs_nonneg C_b)
        linarith
      rw [← Icc_union_Ioi_eq_Ici (div_nonneg zero_le_one hδ.1.le)]
      exact hcont.integrableOn_Icc.union htail
  have hbd_int_s : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, IntegrableOn (fun t ↦ ∫ y,
      bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y) (u δ t y)
        (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
      ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) (Set.Ici 0) :=
    fun δ hδ ↦ by
      have hcont : ContinuousOn (fun t ↦ ∫ y, bdTaylorFunctional modelLinearRobin y
          (rescaleTime δ lam t y) (u δ t y)
          (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) (Set.Icc 0 (1 / δ)) :=
        (hbd_cont_eval δ hδ).mono Icc_subset_Ici_self
      have htail : IntegrableOn (fun t ↦ ∫ y, bdTaylorFunctional modelLinearRobin y
          (rescaleTime δ lam t y) (u δ t y)
          (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) (Set.Ioi (1 / δ)) := by
        let R : ℝ := 1 + 1 / μ
        let B : ℝ := 1 / μ
        have hB : 0 ≤ B := by positivity
        let C_bd : ℝ := (Real.pi / 2) * (1 + 2 * R) * (Real.exp (2 * R) + 1) * Real.exp B
        have hC_bd : 0 ≤ C_bd := by positivity
        have hconst_exp : IntegrableOn (fun t : ℝ ↦ (2 * C_bd) * ((δ / μ) * Real.exp (μ / δ)) ^ 2 *
            Real.exp (-(2 * μ) * t)) (Set.Ioi (1 / δ)) :=
          (exp_neg_integrableOn_Ioi (1 / δ) (by positivity : 0 < 2 * μ)).const_mul _
        refine hconst_exp.mono'
          (((hbd_cont_eval δ hδ).mono
            (Ioi_subset_Ici (div_nonneg zero_le_one hδ.1.le))).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hsurf : (∫ y, bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y)
            (u δ t y) (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
            ∂TauCeti.PDE.euclideanSurfaceMeasure modelLinearRobin.domain) =
            bdTaylorFunctional modelLinearRobin (EuclideanSpace.single 0 0)
              (rescaleTime δ lam t (EuclideanSpace.single 0 0))
              (u δ t (EuclideanSpace.single 0 0))
              (freeEnergyDeriv modelLinearRobin (u δ t (EuclideanSpace.single 0 0)) -
                rescaleTime δ lam t (EuclideanSpace.single 0 0)) +
            bdTaylorFunctional modelLinearRobin (EuclideanSpace.single 0 1)
              (rescaleTime δ lam t (EuclideanSpace.single 0 1))
              (u δ t (EuclideanSpace.single 0 1))
              (freeEnergyDeriv modelLinearRobin (u δ t (EuclideanSpace.single 0 1)) -
                rescaleTime δ lam t (EuclideanSpace.single 0 1)) := by
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
          exact setIntegral_frontier_euclideanInterval zero_lt_one _
        rw [hsurf]
        have hpt_bd : ∀ y : EuclideanSpace ℝ (Fin 1),
            0 ≤ bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y) (u δ t y)
              (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y) ∧
            bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y) (u δ t y)
              (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y) ≤
              C_bd * (g δ t) ^ 2 := fun y ↦ by
          have ht0 : 0 ≤ t := (div_pos zero_lt_one hδ.1).le.trans ht.le
          have hnn : 0 ≤ bdTaylorFunctional modelLinearRobin y (rescaleTime δ lam t y) (u δ t y)
              (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y) :=
            (hasQuadraticBoundaryTaylor_iff.mp modelLinearRobin_hasQuadraticBoundaryTaylor).1 y
              (rescaleTime δ lam t y) (u δ t y)
              (freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y)
              (mem_univ _) (mem_univ _) (modelLinearRobin_integrable_exp _ _ _)
          have hlam_bd : |rescaleTime δ lam t y| ≤ R := by
            rw [rescaleTime_apply]
            dsimp only [lam]
            rw [abs_mul, abs_of_nonneg (hc_bounds (δ * t)).1]
            exact ((mul_le_of_le_one_right (hc_bounds (δ * t)).1 (hφ_abs_le y)).trans
              (hc_bounds (δ * t)).2).trans (by dsimp only [R]; linarith [div_pos zero_lt_one hμ])
          have hh_bnd : |h δ t| ≤ R := by
            have hg_bnd : |g δ t| ≤ B := (hg_abs_all δ hδ t ht0).trans
              (div_le_div_of_nonneg_right hδ.2.le hμ.le)
            have hh_eq : h δ t = c (δ * t) + g δ t := by dsimp only [g]; ring
            rw [hh_eq]
            exact (abs_add_le _ _).trans (add_le_add
              (by rw [abs_of_nonneg (hc_bounds (δ * t)).1]; exact (hc_bounds (δ * t)).2) hg_bnd)
          have hu_bd : |u δ t y| ≤ R := by
            dsimp only [u]; rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hφ_abs_le y)).trans hh_bnd
          have hp_eq : freeEnergyDeriv modelLinearRobin (u δ t y) - rescaleTime δ lam t y =
              g δ t * φ y := by
            rw [modelLinearRobin_freeEnergyDeriv, rescaleTime_apply]
            dsimp only [lam, u, g]; ring
          have hp_bd : |g δ t * φ y| ≤ B := by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hφ_abs_le y)).trans
              ((hg_abs_all δ hδ t ht0).trans (div_le_div_of_nonneg_right hδ.2.le hμ.le))
          have hsq_le : (g δ t * φ y) ^ 2 ≤ (g δ t) ^ 2 := by
            rw [mul_pow]
            have hφ2 : (φ y) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hφ_abs_le y)
            exact mul_le_of_le_one_right (sq_nonneg _) hφ2
          refine ⟨hnn, ?_⟩
          rw [hp_eq]
          exact (modelLinearRobin_bdTaylor_le_sq y hB hlam_bd hu_bd hp_bd).trans
            (mul_le_mul_of_nonneg_left hsq_le hC_bd)
        have h0 := hpt_bd (EuclideanSpace.single 0 0)
        have h1 := hpt_bd (EuclideanSpace.single 0 1)
        have hsq : (g δ t) ^ 2 ≤ ((δ / μ) * Real.exp (μ / δ)) ^ 2 * Real.exp (-(2 * μ) * t) := by
          rw [← sq_abs (g δ t)]
          calc |g δ t| ^ 2 ≤ (((δ / μ) * Real.exp (μ / δ)) * Real.exp (-μ * t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hg_exp_tail δ hδ t ht.le) 2
            _ = ((δ / μ) * Real.exp (μ / δ)) ^ 2 * Real.exp (-(2 * μ) * t) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        rw [Real.norm_of_nonneg (add_nonneg h0.1 h1.1)]
        have hsum_bd : bdTaylorFunctional modelLinearRobin (EuclideanSpace.single 0 0)
              (rescaleTime δ lam t (EuclideanSpace.single 0 0)) (u δ t (EuclideanSpace.single 0 0))
              (freeEnergyDeriv modelLinearRobin (u δ t (EuclideanSpace.single 0 0)) -
                rescaleTime δ lam t (EuclideanSpace.single 0 0)) +
            bdTaylorFunctional modelLinearRobin (EuclideanSpace.single 0 1)
              (rescaleTime δ lam t (EuclideanSpace.single 0 1)) (u δ t (EuclideanSpace.single 0 1))
              (freeEnergyDeriv modelLinearRobin (u δ t (EuclideanSpace.single 0 1)) -
                rescaleTime δ lam t (EuclideanSpace.single 0 1)) ≤ 2 * (C_bd * (g δ t) ^ 2) := by
          linarith [h0.2, h1.2]
        exact hsum_bd.trans (by
          have h := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_bd)
          linarith)
      rw [← Icc_union_Ioi_eq_Ici (div_nonneg zero_le_one hδ.1.le)]
      exact hcont.integrableOn_Icc.union htail
  have htrack_s : ∃ C_tr > 0, ∃ γ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / δ),
        (∀ x ∈ modelLinearRobin.domain, ‖∇ (fun z ↦ freeEnergyDeriv modelLinearRobin (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv modelLinearRobin (rhoBar (δ * t) z)) x‖ ≤ C_tr * δ) ∧
        (∀ y ∈ frontier modelLinearRobin.domain,
          |freeEnergyDeriv modelLinearRobin (u δ t y) -
            freeEnergyDeriv modelLinearRobin (rhoBar (δ * t) y)| ≤ C_tr * δ)) ∧
      (∀ t ≥ 1 / δ,
        (∀ x ∈ modelLinearRobin.domain, ‖∇ (fun z ↦ freeEnergyDeriv modelLinearRobin (u δ t z)) x -
          ∇ (fun z ↦ freeEnergyDeriv modelLinearRobin (rhoBar₁ z)) x‖ ≤
            C_tr * δ * Real.exp (-γ * (t - 1 / δ))) ∧
        (∀ y ∈ frontier modelLinearRobin.domain,
          |freeEnergyDeriv modelLinearRobin (u δ t y) -
            freeEnergyDeriv modelLinearRobin (rhoBar₁ y)| ≤
            C_tr * δ * Real.exp (-γ * (t - 1 / δ)))) := by
    refine ⟨(om + 1) / μ, by positivity, μ, hμ, fun δ hδ ↦ ⟨fun t ht ↦ ⟨fun x _ ↦ ?_,
        fun y _ ↦ ?_⟩, fun t ht ↦ ⟨fun x _ ↦ ?_, fun y _ ↦ ?_⟩⟩⟩
    · have hfe_eq : (fun z ↦ freeEnergyDeriv modelLinearRobin (u δ t z)) = u δ t :=
        funext fun z ↦ modelLinearRobin_freeEnergyDeriv _
      have hfe_bar : (fun z ↦ freeEnergyDeriv modelLinearRobin (rhoBar (δ * t) z)) =
          rhoBar (δ * t) := funext fun z ↦ modelLinearRobin_freeEnergyDeriv _
      rw [hfe_eq, hfe_bar, hφ_cmul (h δ t) x, hφ_cmul (c (δ * t)) x, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      change |g δ t| * ‖gradφ x‖ ≤ ((om + 1) / μ) * δ
      calc |g δ t| * ‖gradφ x‖ ≤ (δ / μ) * om :=
            mul_le_mul (hg_le_part1 δ hδ t ht).2 (hgradφ_norm_le x) (norm_nonneg _)
              (div_pos hδ.1 hμ).le
        _ ≤ ((om + 1) / μ) * δ := by
            rw [show (δ / μ) * om = (om / μ) * δ by ring]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hμ.le) hδ.1.le
    · rw [modelLinearRobin_freeEnergyDeriv, modelLinearRobin_freeEnergyDeriv]
      have heq_pt : u δ t y - rhoBar (δ * t) y = g δ t * φ y := by
        dsimp only [u, rhoBar, g]; ring
      rw [heq_pt, abs_mul]
      calc |g δ t| * |φ y| ≤ (δ / μ) * 1 :=
            mul_le_mul (hg_le_part1 δ hδ t ht).2 (hφ_abs_le y) (abs_nonneg _)
              (div_pos hδ.1 hμ).le
        _ ≤ ((om + 1) / μ) * δ := by
            rw [mul_one, show δ / μ = (1 / μ) * δ by ring]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hμ.le) hδ.1.le
    · have hfe_eq : (fun z ↦ freeEnergyDeriv modelLinearRobin (u δ t z)) = u δ t :=
        funext fun z ↦ modelLinearRobin_freeEnergyDeriv _
      have hfe_bar : (fun z ↦ freeEnergyDeriv modelLinearRobin (rhoBar₁ z)) = rhoBar₁ :=
        funext fun z ↦ modelLinearRobin_freeEnergyDeriv _
      have hdt : 1 ≤ δ * t := (by rw [mul_one_div_cancel hδ.1.ne'] : 1 = δ * (1 / δ)).le.trans
        (mul_le_mul_of_nonneg_left ht hδ.1.le)
      have hc1 : c (δ * t) = 1 := hc_ge_one (δ * t) hdt
      rw [hfe_eq, hfe_bar, hφ_cmul (h δ t) x, hφ_grad x,
        show h δ t • gradφ x - gradφ x = (g δ t) • gradφ x by
          dsimp only [g]; rw [hc1, sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      calc |g δ t| * ‖gradφ x‖ ≤ ((δ / μ) * Real.exp (-μ * (t - 1 / δ))) * om :=
            mul_le_mul (hg_le_part2 δ hδ t ht).2 (hgradφ_norm_le x) (norm_nonneg _)
              (mul_nonneg (div_pos hδ.1 hμ).le (Real.exp_pos _).le)
        _ ≤ ((om + 1) / μ) * δ * Real.exp (-μ * (t - 1 / δ)) := by
            rw [show (δ / μ) * Real.exp (-μ * (t - 1 / δ)) * om =
              (om / μ) * δ * Real.exp (-μ * (t - 1 / δ)) by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hμ.le)
                hδ.1.le)
              (Real.exp_pos _).le
    · rw [modelLinearRobin_freeEnergyDeriv, modelLinearRobin_freeEnergyDeriv]
      have hdt : 1 ≤ δ * t := (by rw [mul_one_div_cancel hδ.1.ne'] : 1 = δ * (1 / δ)).le.trans
        (mul_le_mul_of_nonneg_left ht hδ.1.le)
      have hc1 : c (δ * t) = 1 := hc_ge_one (δ * t) hdt
      have heq_pt : u δ t y - rhoBar₁ y = g δ t * φ y := by
        dsimp only [u, rhoBar₁, g]; rw [hc1]; ring
      rw [heq_pt, abs_mul]
      calc |g δ t| * |φ y| ≤ ((δ / μ) * Real.exp (-μ * (t - 1 / δ))) * 1 :=
            mul_le_mul (hg_le_part2 δ hδ t ht).2 (hφ_abs_le y) (abs_nonneg _)
              (mul_nonneg (div_pos hδ.1 hμ).le (Real.exp_pos _).le)
        _ ≤ ((om + 1) / μ) * δ * Real.exp (-μ * (t - 1 / δ)) := by
            rw [mul_one, show (δ / μ) * Real.exp (-μ * (t - 1 / δ)) =
              (1 / μ) * δ * Real.exp (-μ * (t - 1 / δ)) by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hμ.le)
                hδ.1.le)
              (Real.exp_pos _).le
  have hlim_all := tendsto_totalWork_quasiStatic_equilibrium modelLinearRobin_isDiffusiveMedium
    modelLinearRobin_isEquilibriumBoundary modelLinearRobin_hasQuadraticBoundaryTaylor
    (isOpen_euclideanInterval (-1 / 4) (5 / 4)) hdom_cl one_pos one_pos
    hK_pot isCompact_Icc hK_den isCompact_Icc heq_s' hpost_s hrho_reg_s hE_reg_s hlam_reg_s
    hu_init_s hsol hu_reg_s hdom_s hF_lim_s hp_int_s hb_int_s hbd_int_s htrack_s
  exact ⟨modelLinearRobin, U1D, 1, 1, K, K, E, lam, rhoBar, rhoBar₀, rhoBar₁, u,
    modelLinearRobin_isDiffusiveMedium, modelLinearRobin_isEquilibriumBoundary,
    modelLinearRobin_hasQuadraticBoundaryTaylor, isOpen_euclideanInterval (-1 / 4) (5 / 4),
    hdom_cl, one_pos, one_pos, hK_pot, isCompact_Icc, hK_den, isCompact_Icc,
    hrho_ne, heq_s', hpost_s, hrho_reg_s, hE_reg_s, hlam_reg_s, hu_init_s, hsol, hu_reg_s,
    hdom_s, hF_lim_s, hp_int_s, hb_int_s, hbd_int_s, htrack_s, hlim_all⟩

end LinearRobinWitness

end Papers.arxiv_2112_01091

end
