module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Dynamics.Hamiltonian.StandardMapTorus
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2101_10387.DynamicalExamples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Double-Gyre Nonautonomous Flow Map and Chirikov Doubly-Periodic Lift

Smooth compactly supported cutoff `doubleGyreVelocityCut` of the nonautonomous double-gyre
velocity field `doubleGyreVelocity`, nonautonomous flow map `doubleGyreFlowMap` and classical
time-`2` map `doubleGyreClassicalFlowMap` via `ODE.nonautFlow`, $C^2$-smoothness, boundedness of
`doubleGyreDomain` and `fderiv`, invariance of `doubleGyreDomain` under the flow via wall
Grönwall uniqueness, exact ODE satisfaction on `doubleGyreDomain`, and `(2π, 2π)` torus
equivariance, quotient projection (`chirikovTorusProj`, `chirikovTorusSection`,
`chirikovTorusMod`) bridging to `Dynamics.standardMapTorus`, and non-degeneracy of the Chirikov
standard map lift `chirikovMap` and `chirikovIter`. Corresponds to
`optimize_stretching_012531.tex` (`arXiv:2101.10387v1`), Hypothesis
`` and Sections 7.2--7.3 (``,
``, ``).

## Main declarations

* `Papers.arxiv_2101_10387.doubleGyreBump`, `Papers.arxiv_2101_10387.doubleGyreVelocityCut`,
  `Papers.arxiv_2101_10387.contDiff_joint_doubleGyreVelocityCut`,
  `Papers.arxiv_2101_10387.exists_bound_fderiv_doubleGyreVelocityCut`.
* `Papers.arxiv_2101_10387.doubleGyreFlowMap`,
  `Papers.arxiv_2101_10387.doubleGyreClassicalFlowMap`,
  `Papers.arxiv_2101_10387.contDiff_doubleGyreClassicalFlowMap`,
  `Papers.arxiv_2101_10387.contDiffOn_doubleGyreClassicalFlowMap`,
  `Papers.arxiv_2101_10387.isBounded_doubleGyreDomain`,
  `Papers.arxiv_2101_10387.exists_bound_fderiv_doubleGyreClassicalFlowMap`,
  `Papers.arxiv_2101_10387.doubleGyreFlowMap_mem_doubleGyreDomain`,
  `Papers.arxiv_2101_10387.hasDerivWithinAt_doubleGyreFlowMap`,
  `Papers.arxiv_2101_10387.hasDerivAt_doubleGyreFlowMap`,
  `Papers.arxiv_2101_10387.doubleGyreFlowMap_comp`,
  `Papers.arxiv_2101_10387.doubleGyreFlowMap_inv`,
  `Papers.arxiv_2101_10387.doubleGyreVelocity_classical_ne_zero`,
  `Papers.arxiv_2101_10387.doubleGyreClassicalFlowMap_not_const`,
  `Papers.arxiv_2101_10387.nonempty_remainingSet_doubleGyreClassicalFlowMap`.
* `Papers.arxiv_2101_10387.chirikovTorusProj`, `Papers.arxiv_2101_10387.chirikovTorusSection`,
  `Papers.arxiv_2101_10387.chirikovTorusMod`,
  `Papers.arxiv_2101_10387.chirikovTorusProj_chirikovMap`,
  `Papers.arxiv_2101_10387.chirikovTorusProj_chirikovIter`,
  `Papers.arxiv_2101_10387.chirikovMap_add_two_pi_int`,
  `Papers.arxiv_2101_10387.chirikovIter_add_two_pi_int`,
  `Papers.arxiv_2101_10387.periodic_stretchingPhi_chirikovMap`,
  `Papers.arxiv_2101_10387.periodic_stretchingPsi_chirikovMap`,
  `Papers.arxiv_2101_10387.periodic_localStretching_chirikovMap`,
  `Papers.arxiv_2101_10387.isBounded_chirikovDomain`,
  `Papers.arxiv_2101_10387.nonempty_remainingSet_chirikovClassical`.

## Source correspondence

Corresponds to `optimize_stretching_012531.tex`
(`arXiv:2101.10387v1`): Hypothesis `` (lines 203--206) and Sections
7.2--7.3 (``, ``, ``, lines
1013--1208).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2101_10387

open EuclideanGeometry (planarPoint planarPoint_apply_zero planarPoint_apply_one dist_sq_eq)

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private lemma planar_ext {u v : P2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma contDiff_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} (f : X → P2) (hf : ContDiff ℝ n f) (i : Fin 2) :
    ContDiff ℝ n (fun x ↦ f x i) :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : P2 →L[ℝ] ℝ).contDiff.comp hf

private lemma contDiff_planarPoint_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {u v : X → ℝ} (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x ↦ planarPoint (u x) (v x)) := by
  have heq : (fun x ↦ planarPoint (u x) (v x)) =
      fun x ↦ u x • planarPoint 1 0 + v x • planarPoint 0 1 := by
    ext x i; fin_cases i <;> simp
  exact heq ▸ (hu.smul contDiff_const).add (hv.smul contDiff_const)

private lemma abs_coord_sub_le_dist (p q : P2) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using
    PiLp.norm_apply_le (p - q) i

private lemma fderiv_comp_partials {G F : P2 → P2} {p : P2} (hG : DifferentiableAt ℝ G (F p))
    (hF : DifferentiableAt ℝ F p) :
    partialUx (G ∘ F) p = partialUx G (F p) * partialUx F p + partialUy G (F p) * partialVx F p ∧
      partialUy (G ∘ F) p =
        partialUx G (F p) * partialUy F p + partialUy G (F p) * partialVy F p ∧
      partialVx (G ∘ F) p =
        partialVx G (F p) * partialUx F p + partialVy G (F p) * partialVx F p ∧
      partialVy (G ∘ F) p =
        partialVx G (F p) * partialUy F p + partialVy G (F p) * partialVy F p := by
  have hd : ∀ w : P2, fderiv ℝ F p w =
      (fderiv ℝ F p w 0) • planarPoint 1 0 + (fderiv ℝ F p w 1) • planarPoint 0 1 := fun w ↦ by
    apply planar_ext <;> simp
  simp only [partialUx_def, partialUy_def, partialVx_def, partialVy_def, fderiv_comp p hG hF,
    ContinuousLinearMap.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    conv_lhs => rw [hd]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring }

/-! ### Section 1: Smooth Cutoff Double-Gyre Velocity Field -/

section DoubleGyreCutoff

/-- Smooth radial cutoff function centered at `(1, 1/2)` with inner radius `3` (covering
`closure doubleGyreDomain`) and outer radius `4`. -/
def doubleGyreBump : ContDiffBump (planarPoint 1 (1 / 2)) where
  rIn := 3
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Definitional unfolding of `doubleGyreBump`. -/
theorem doubleGyreBump_def :
    doubleGyreBump = ⟨3, 4, by norm_num, by norm_num⟩ := by rfl

/-- Inner radius of `doubleGyreBump` equals `3`. -/
@[simp]
theorem doubleGyreBump_rIn : doubleGyreBump.rIn = 3 := by rfl

/-- Outer radius of `doubleGyreBump` equals `4`. -/
@[simp]
theorem doubleGyreBump_rOut : doubleGyreBump.rOut = 4 := by rfl

private lemma mem_Icc_of_mem_closure_doubleGyreDomain {p : P2}
    (hp : p ∈ closure (doubleGyreDomain : Set P2)) :
    p 0 ∈ Set.Icc 0 2 ∧ p 1 ∈ Set.Icc 0 1 := by
  have hclosed : IsClosed {q : P2 | q 0 ∈ Set.Icc 0 2 ∧ q 1 ∈ Set.Icc 0 1} :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hsub : (doubleGyreDomain : Set P2) ⊆ {q : P2 | q 0 ∈ Set.Icc 0 2 ∧ q 1 ∈ Set.Icc 0 1} :=
    fun q hq ↦ by
      rcases (mem_doubleGyreDomain_iff q).mp hq with ⟨hq0, hq1⟩
      exact ⟨Ioo_subset_Icc_self hq0, Ioo_subset_Icc_self hq1⟩
  exact closure_minimal hsub hclosed hp

/-- Every point in `closure doubleGyreDomain` lies inside the closed ball of radius `3` around
`(1, 1/2)`. -/
theorem closure_doubleGyreDomain_subset_closedBall :
    closure (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (planarPoint 1 (1 / 2)) 3 := by
  intro p hp
  rcases mem_Icc_of_mem_closure_doubleGyreDomain hp with ⟨⟨hx0, hx2⟩, ⟨hy0, hy1⟩⟩
  rw [Metric.mem_closedBall]
  have hsq : dist p (planarPoint 1 (1 / 2)) ^ 2 ≤ 3 ^ 2 := by
    rw [dist_sq_eq, planarPoint_apply_zero, planarPoint_apply_one]
    have hxabs : (p 0 - 1) ^ 2 ≤ 1 := by nlinarith
    have hyabs : (p 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  nlinarith [dist_nonneg (x := p) (y := planarPoint 1 (1 / 2))]

/-- `doubleGyreDomain` is contained in the closed ball of radius `3` around `(1, 1/2)`. -/
theorem doubleGyreDomain_subset_closedBall :
    (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (planarPoint 1 (1 / 2)) 3 :=
  subset_closure.trans closure_doubleGyreDomain_subset_closedBall

/-- On `closure doubleGyreDomain`, `doubleGyreBump` evaluates identically to `1`. -/
@[simp]
theorem doubleGyreBump_eq_one_of_mem_closure {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closure (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    doubleGyreBump p = 1 :=
  doubleGyreBump.one_of_mem_closedBall (closure_doubleGyreDomain_subset_closedBall hp)

/-- On `doubleGyreDomain`, `doubleGyreBump` evaluates identically to `1`. -/
@[simp]
theorem doubleGyreBump_eq_one_of_mem_domain {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ doubleGyreDomain) : doubleGyreBump p = 1 :=
  doubleGyreBump_eq_one_of_mem_closure (subset_closure hp)

/-- Outside `Metric.ball (planarPoint 1 (1 / 2)) 4`, `doubleGyreBump` vanishes. -/
theorem doubleGyreBump_eq_zero_of_notMem_ball {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ Metric.ball (planarPoint 1 (1 / 2)) 4) : doubleGyreBump p = 0 :=
  doubleGyreBump.zero_of_le_dist (by simpa [Metric.mem_ball] using hp)

/-- Smooth compactly supported modification `doubleGyreBump p • doubleGyreVelocity A ε ω t p`
of the double-gyre velocity field. -/
noncomputable def doubleGyreVelocityCut (A ε ω t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  doubleGyreBump p • doubleGyreVelocity A ε ω t p

/-- Definitional unfolding of `doubleGyreVelocityCut`. -/
theorem doubleGyreVelocityCut_def (A ε ω t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocityCut A ε ω t p = doubleGyreBump p • doubleGyreVelocity A ε ω t p := by rfl

/-- First coordinate of `doubleGyreVelocityCut`. -/
@[simp, grind =]
theorem doubleGyreVelocityCut_apply_zero (A ε ω t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocityCut A ε ω t p 0 =
      doubleGyreBump p * doubleGyreVelocity A ε ω t p 0 := by
  simp [doubleGyreVelocityCut_def]

/-- Second coordinate of `doubleGyreVelocityCut`. -/
@[simp, grind =]
theorem doubleGyreVelocityCut_apply_one (A ε ω t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocityCut A ε ω t p 1 =
      doubleGyreBump p * doubleGyreVelocity A ε ω t p 1 := by
  simp [doubleGyreVelocityCut_def]

/-- On `closure doubleGyreDomain`, `doubleGyreVelocityCut` equals `doubleGyreVelocity`. -/
theorem doubleGyreVelocityCut_eq_of_mem_closure (A ε ω t : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closure (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    doubleGyreVelocityCut A ε ω t p = doubleGyreVelocity A ε ω t p := by
  rw [doubleGyreVelocityCut_def, doubleGyreBump_eq_one_of_mem_closure hp, one_smul]

/-- On `doubleGyreDomain`, `doubleGyreVelocityCut` equals `doubleGyreVelocity`. -/
theorem doubleGyreVelocityCut_eq_of_mem_domain (A ε ω t : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ doubleGyreDomain) :
    doubleGyreVelocityCut A ε ω t p = doubleGyreVelocity A ε ω t p :=
  doubleGyreVelocityCut_eq_of_mem_closure A ε ω t (subset_closure hp)

/-- Outside `Metric.ball (planarPoint 1 (1 / 2)) 4`, `doubleGyreVelocityCut` vanishes. -/
theorem doubleGyreVelocityCut_eq_zero_of_notMem_ball (A ε ω t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Metric.ball (planarPoint 1 (1 / 2)) 4) :
    doubleGyreVelocityCut A ε ω t p = 0 := by
  rw [doubleGyreVelocityCut_def, doubleGyreBump_eq_zero_of_notMem_ball hp, zero_smul]

/-- Joint `C^∞` smoothness of `(t, p) ↦ doubleGyreVelocityCut A ε ω t p` on `ℝ × ℝ²`. -/
theorem contDiff_joint_doubleGyreVelocityCut (A ε ω : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      doubleGyreVelocityCut A ε ω q.1 q.2) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ q.2 0) := contDiff_coord _ contDiff_snd 0
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ q.2 1) := contDiff_coord _ contDiff_snd 1
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ Real.sin (ω * q.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ doubleGyreG ε ω q.1 (q.2 0)) := by
    simp only [doubleGyreG_def]
    exact ((contDiff_const.mul hsin).mul (hx.pow 2)).add
      ((contDiff_const.sub ((contDiff_const.mul contDiff_const).mul hsin)).mul hx)
  have hgx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ doubleGyreGx ε ω q.1 (q.2 0)) := by
    simp only [doubleGyreGx_def]
    exact (((contDiff_const.mul contDiff_const).mul hsin).mul hx).add
      (contDiff_const.sub ((contDiff_const.mul contDiff_const).mul hsin))
  have hvel : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ doubleGyreVelocity A ε ω q.1 q.2) := by
    simp only [doubleGyreVelocity_def]
    exact contDiff_planarPoint_mk
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hg))).mul
        (Real.contDiff_cos.comp (contDiff_const.mul hy)))
      (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hg))).mul
        (Real.contDiff_sin.comp (contDiff_const.mul hy))).mul hgx)
  have hbump : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × P2 ↦ doubleGyreBump q.2) :=
    doubleGyreBump.contDiff.comp contDiff_snd
  have hcut : (fun q : ℝ × P2 ↦ doubleGyreVelocityCut A ε ω q.1 q.2) =
      (fun q : ℝ × P2 ↦ doubleGyreBump q.2) •
        (fun q : ℝ × P2 ↦ doubleGyreVelocity A ε ω q.1 q.2) := by
    ext q; simp [doubleGyreVelocityCut_def]
  exact hcut ▸ hbump.smul hvel

/-- For every fixed `t : ℝ`, `doubleGyreVelocityCut A ε ω t` is `C^∞` on `ℝ²`. -/
theorem contDiff_doubleGyreVelocityCut (A ε ω t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (doubleGyreVelocityCut A ε ω t) :=
  (contDiff_joint_doubleGyreVelocityCut A ε ω).comp (contDiff_const.prodMk contDiff_id)

/-- Joint continuity of every `k`-th spatial iterated derivative of `doubleGyreVelocityCut`. -/
theorem continuous_iteratedFDeriv_doubleGyreVelocityCut (A ε ω : ℝ) (k : ℕ) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      iteratedFDeriv ℝ k (doubleGyreVelocityCut A ε ω z.1) z.2) := by
  exact _root_.ContDiff.continuous_iteratedFDeriv_prod_right
    (contDiff_joint_doubleGyreVelocityCut A ε ω) k (by simp)

/-- Uniform spatial derivative bound for `doubleGyreVelocityCut A ε ω τ` across `τ ∈ [0, 2]` and
all `p ∈ ℝ²`. -/
theorem exists_bound_fderiv_doubleGyreVelocityCut (A ε ω : ℝ) :
    ∃ K : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (doubleGyreVelocityCut A ε ω τ) p‖ ≤ K := by
  have hfcont : Continuous (fun z : ℝ × P2 ↦ fderiv ℝ (doubleGyreVelocityCut A ε ω z.1) z.2) := by
    have hfun : (fun z : ℝ × P2 ↦ fderiv ℝ (doubleGyreVelocityCut A ε ω z.1) z.2) =
        (continuousMultilinearCurryFin1 ℝ P2 P2) ∘
          (fun z : ℝ × P2 ↦ iteratedFDeriv ℝ 1 (doubleGyreVelocityCut A ε ω z.1) z.2) := by
      ext z v; simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ P2 P2).continuous.comp
      (continuous_iteratedFDeriv_doubleGyreVelocityCut A ε ω 1)
  obtain ⟨K, hK⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc.prod (isCompact_closedBall (planarPoint 1 (1 / 2)) 5)) hfcont.continuousOn
  refine ⟨max K 0, fun τ hτ p ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall (planarPoint 1 (1 / 2)) 5
  · exact (hK (τ, p) ⟨hτ, hp⟩).trans (le_max_left _ _)
  · have hnhds : (Metric.closedBall (planarPoint 1 (1 / 2)) 4)ᶜ ∈ 𝓝 p := by
      refine IsOpen.mem_nhds isClosed_closedBall.isOpen_compl ?_
      rw [Metric.mem_closedBall] at hp
      rw [Set.mem_compl_iff, Metric.mem_closedBall]
      linarith
    have hev : doubleGyreVelocityCut A ε ω τ =ᶠ[𝓝 p] fun _ ↦ 0 :=
      Filter.mem_of_superset hnhds fun q hq ↦ by
        apply doubleGyreVelocityCut_eq_zero_of_notMem_ball
        intro hball
        exact hq (Metric.ball_subset_closedBall hball)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _

/-- Uniform global Lipschitz constant in space for `doubleGyreVelocityCut A ε ω τ` on `[0, 2]`. -/
theorem exists_lipschitz_doubleGyreVelocityCut (A ε ω : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ p q : EuclideanSpace ℝ (Fin 2),
      ‖doubleGyreVelocityCut A ε ω τ p - doubleGyreVelocityCut A ε ω τ q‖ ≤ K * ‖p - q‖ := by
  obtain ⟨K, hK⟩ := exists_bound_fderiv_doubleGyreVelocityCut A ε ω
  refine ⟨max K 0, le_max_right _ _, fun τ hτ p q ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_doubleGyreVelocityCut A ε ω τ).differentiable (by simp) z)
    (fun z _ ↦ (hK τ hτ z).trans (le_max_left _ _)) (Set.mem_univ q) (Set.mem_univ p)

end DoubleGyreCutoff

/-! ### Section 2: Double-Gyre Flow Map, Smoothness, and Domain Invariance -/

section DoubleGyreFlowMap

/-- Nonautonomous flow map of the cutoff double-gyre vector field on `[0, 2]`. -/
noncomputable def doubleGyreFlowMap (A ε ω t₀ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ODE.nonautFlow (doubleGyreVelocityCut A ε ω) 0 2 t₀ x₀ t

/-- Definitional unfolding of `doubleGyreFlowMap`. -/
theorem doubleGyreFlowMap_def (A ε ω t₀ t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlowMap A ε ω t₀ t x₀ =
      ODE.nonautFlow (doubleGyreVelocityCut A ε ω) 0 2 t₀ x₀ t := by rfl

/-- At `t = t₀ ∈ [0, 2]`, `doubleGyreFlowMap` fixes the initial state `x₀`. -/
@[simp, grind =]
theorem doubleGyreFlowMap_init (A ε ω : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlowMap A ε ω t₀ t₀ x₀ = x₀ :=
  ODE.nonautFlow_init (doubleGyreVelocityCut A ε ω) ht₀ x₀

/-- Classical double-gyre time-`2` flow map ($A = 1$, $\varepsilon = 0.1$, $\omega = 2\pi$,
from $t = 0$ to $t = 2$). -/
noncomputable def doubleGyreClassicalFlowMap (x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 0 2 x₀

/-- Definitional unfolding of `doubleGyreClassicalFlowMap`. -/
theorem doubleGyreClassicalFlowMap_def (x₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreClassicalFlowMap x₀ =
      doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 0 2 x₀ := by rfl

/-- `C^∞` smoothness of `doubleGyreFlowMap A ε ω t₀ t` for `t₀, t ∈ [0, 2]`. -/
theorem contDiff_infty_doubleGyreFlowMap (A ε ω : ℝ) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 2) : ContDiff ℝ (⊤ : ℕ∞) (doubleGyreFlowMap A ε ω t₀ t) := by
  obtain ⟨K, hK⟩ := exists_bound_fderiv_doubleGyreVelocityCut A ε ω
  exact ODE.contDiff_infty_nonautFlow ht₀ ht (fun τ _ ↦ contDiff_doubleGyreVelocityCut A ε ω τ)
    (fun k ↦ (continuous_iteratedFDeriv_doubleGyreVelocityCut A ε ω k).continuousOn)
    (fun τ hτ x ↦ hK τ hτ x)

/-- `C^2` smoothness of `doubleGyreFlowMap A ε ω t₀ t` for `t₀, t ∈ [0, 2]` (Hypothesis
``). -/
theorem contDiff_doubleGyreFlowMap (A ε ω : ℝ) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 2) : ContDiff ℝ 2 (doubleGyreFlowMap A ε ω t₀ t) :=
  (contDiff_infty_doubleGyreFlowMap A ε ω ht₀ ht).of_le (by simp)

/-- Global `C^2` smoothness of `doubleGyreClassicalFlowMap` on `ℝ²`. -/
theorem contDiff_doubleGyreClassicalFlowMap : ContDiff ℝ 2 doubleGyreClassicalFlowMap :=
  contDiff_doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩

/-- `C^2` smoothness of `doubleGyreClassicalFlowMap` on `doubleGyreDomain`. -/
theorem contDiffOn_doubleGyreClassicalFlowMap :
    ContDiffOn ℝ 2 doubleGyreClassicalFlowMap doubleGyreDomain :=
  contDiff_doubleGyreClassicalFlowMap.contDiffOn

/-- `doubleGyreDomain` is bounded in `ℝ²`. -/
theorem isBounded_doubleGyreDomain :
    Bornology.IsBounded (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  (Metric.isBounded_iff_subset_closedBall (planarPoint 1 (1 / 2))).2
    ⟨3, doubleGyreDomain_subset_closedBall⟩

/-- Uniform bound on `‖fderiv ℝ doubleGyreClassicalFlowMap p‖` across `p ∈ ℝ²`. -/
theorem exists_bound_fderiv_doubleGyreClassicalFlowMap :
    ∃ K : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ doubleGyreClassicalFlowMap p‖ ≤ K := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)
  have hcont : ContinuousOn (uncurry (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)))
      (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)).continuous.continuousOn
  refine ⟨Real.exp (K * |2 - (0 : ℝ)|), fun p ↦ ?_⟩
  exact ODE.norm_fderiv_nonautFlow_le ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hcont hlip p

private lemma abs_coord0_le_five_of_mem_ball {p : P2}
    (hp : p ∈ Metric.ball (planarPoint 1 (1 / 2)) 4) : |p 0| ≤ 5 := by
  rw [Metric.mem_ball] at hp
  have hxdist : |p 0 - 1| ≤ 4 := by
    simpa only [planarPoint_apply_zero] using
      (abs_coord_sub_le_dist p (planarPoint 1 (1 / 2)) 0).trans hp.le
  rw [abs_le] at hxdist ⊢
  constructor <;> linarith

private lemma doubleGyreVelocityCut_wall_x0 (A ε ω τ : ℝ) (p : P2) :
    |doubleGyreVelocityCut A ε ω τ p 0| ≤
      (Real.pi ^ 2 * |A| * (7 * |ε| + 1)) * |p 0| := by
  set C : ℝ := Real.pi ^ 2 * |A| * (7 * |ε| + 1)
  have hC : 0 ≤ C := by positivity
  by_cases hp : p ∈ Metric.ball (planarPoint 1 (1 / 2)) 4
  · have hx5 : |p 0| ≤ 5 := abs_coord0_le_five_of_mem_ball hp
    have hsin_wt : |Real.sin (ω * τ)| ≤ 1 := Real.abs_sin_le_one _
    have hcos_y : |Real.cos (Real.pi * p 1)| ≤ 1 := Real.abs_cos_le_one _
    have hg_factor : |ε * Real.sin (ω * τ) * p 0 + (1 - 2 * ε * Real.sin (ω * τ))| ≤
        7 * |ε| + 1 := by
      calc |ε * Real.sin (ω * τ) * p 0 + (1 - 2 * ε * Real.sin (ω * τ))|
        _ ≤ |ε * Real.sin (ω * τ) * p 0| + (1 + |2 * ε * Real.sin (ω * τ)|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl
              (by simpa only [sub_zero, abs_one, zero_sub, abs_neg] using
                abs_sub_le (1 : ℝ) 0 (2 * ε * Real.sin (ω * τ))))
        _ = |ε| * |Real.sin (ω * τ)| * |p 0| + (1 + 2 * |ε| * |Real.sin (ω * τ)|) := by
            simp [abs_mul]
        _ ≤ |ε| * 1 * 5 + (1 + 2 * |ε| * 1) := by gcongr
        _ = 7 * |ε| + 1 := by ring
    have hg_eq : doubleGyreG ε ω τ (p 0) =
        p 0 * (ε * Real.sin (ω * τ) * p 0 + (1 - 2 * ε * Real.sin (ω * τ))) := by
      rw [doubleGyreG_def]; ring
    have hg_bound : |doubleGyreG ε ω τ (p 0)| ≤ |p 0| * (7 * |ε| + 1) := by
      rw [hg_eq, abs_mul]
      exact mul_le_mul_of_nonneg_left hg_factor (abs_nonneg _)
    have hvel : |doubleGyreVelocity A ε ω τ p 0| ≤ C * |p 0| := by
      rw [doubleGyreVelocity_apply_zero, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos Real.pi_pos]
      have hsin_g : |Real.sin (Real.pi * doubleGyreG ε ω τ (p 0))| ≤
          Real.pi * (|p 0| * (7 * |ε| + 1)) :=
        Real.abs_sin_le_abs.trans <| by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left hg_bound Real.pi_pos.le
      calc Real.pi * |A| * |Real.sin (Real.pi * doubleGyreG ε ω τ (p 0))| *
            |Real.cos (Real.pi * p 1)|
        _ ≤ Real.pi * |A| * (Real.pi * (|p 0| * (7 * |ε| + 1))) * 1 := by gcongr
        _ = C * |p 0| := by simp only [C]; ring
    rw [doubleGyreVelocityCut_apply_zero, abs_mul]
    calc |doubleGyreBump p| * |doubleGyreVelocity A ε ω τ p 0|
      _ ≤ 1 * |doubleGyreVelocity A ε ω τ p 0| := by
          gcongr; rw [abs_of_nonneg doubleGyreBump.nonneg]; exact doubleGyreBump.le_one
      _ ≤ C * |p 0| := by simpa only [one_mul] using hvel
  · rw [doubleGyreVelocityCut_eq_zero_of_notMem_ball A ε ω τ hp, PiLp.zero_apply, abs_zero]
    positivity

private lemma doubleGyreVelocityCut_wall_x2 (A ε ω τ : ℝ) (p : P2) :
    |doubleGyreVelocityCut A ε ω τ p 0| ≤
      (Real.pi ^ 2 * |A| * (5 * |ε| + 1)) * |2 - p 0| := by
  set C : ℝ := Real.pi ^ 2 * |A| * (5 * |ε| + 1)
  have hC : 0 ≤ C := by positivity
  by_cases hp : p ∈ Metric.ball (planarPoint 1 (1 / 2)) 4
  · have hx5 : |p 0| ≤ 5 := abs_coord0_le_five_of_mem_ball hp
    have hsin_wt : |Real.sin (ω * τ)| ≤ 1 := Real.abs_sin_le_one _
    have hcos_y : |Real.cos (Real.pi * p 1)| ≤ 1 := Real.abs_cos_le_one _
    have hfactor : |ε * Real.sin (ω * τ) * p 0 + 1| ≤ 5 * |ε| + 1 :=
      (abs_add_le _ _).trans <| by
        simp only [abs_mul, abs_one]
        calc |ε| * |Real.sin (ω * τ)| * |p 0| + 1 ≤ |ε| * 1 * 5 + 1 := by gcongr
          _ = 5 * |ε| + 1 := by ring
    have hg_sub : doubleGyreG ε ω τ (p 0) - 2 =
        (p 0 - 2) * (ε * Real.sin (ω * τ) * p 0 + 1) := by
      rw [doubleGyreG_def]; ring
    have hsin_eq : Real.sin (Real.pi * doubleGyreG ε ω τ (p 0)) =
        Real.sin (Real.pi * (doubleGyreG ε ω τ (p 0) - 2)) := by
      rw [← Real.sin_add_int_mul_two_pi (Real.pi * (doubleGyreG ε ω τ (p 0) - 2)) 1]
      congr 1; push_cast; ring
    have hsin_bound : |Real.sin (Real.pi * doubleGyreG ε ω τ (p 0))| ≤
        Real.pi * ((5 * |ε| + 1) * |2 - p 0|) := by
      rw [hsin_eq]
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos Real.pi_pos, hg_sub, abs_mul, abs_sub_comm (p 0) 2]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)).trans_eq (mul_comm _ _))
        Real.pi_pos.le
    have hvel : |doubleGyreVelocity A ε ω τ p 0| ≤ C * |2 - p 0| := by
      rw [doubleGyreVelocity_apply_zero, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos Real.pi_pos]
      calc Real.pi * |A| * |Real.sin (Real.pi * doubleGyreG ε ω τ (p 0))| *
            |Real.cos (Real.pi * p 1)|
        _ ≤ Real.pi * |A| * (Real.pi * ((5 * |ε| + 1) * |2 - p 0|)) * 1 := by gcongr
        _ = C * |2 - p 0| := by simp only [C]; ring
    rw [doubleGyreVelocityCut_apply_zero, abs_mul]
    calc |doubleGyreBump p| * |doubleGyreVelocity A ε ω τ p 0|
      _ ≤ 1 * |doubleGyreVelocity A ε ω τ p 0| := by
          gcongr; rw [abs_of_nonneg doubleGyreBump.nonneg]; exact doubleGyreBump.le_one
      _ ≤ C * |2 - p 0| := by simpa only [one_mul] using hvel
  · rw [doubleGyreVelocityCut_eq_zero_of_notMem_ball A ε ω τ hp, PiLp.zero_apply, abs_zero]
    positivity

private lemma abs_doubleGyreGx_le_of_mem_ball {ε ω τ : ℝ} {p : P2}
    (hp : p ∈ Metric.ball (planarPoint 1 (1 / 2)) 4) :
    |doubleGyreGx ε ω τ (p 0)| ≤ 12 * |ε| + 1 := by
  have hx5 : |p 0| ≤ 5 := abs_coord0_le_five_of_mem_ball hp
  have hsin_wt : |Real.sin (ω * τ)| ≤ 1 := Real.abs_sin_le_one _
  rw [doubleGyreGx_def]
  calc |2 * ε * Real.sin (ω * τ) * p 0 + (1 - 2 * ε * Real.sin (ω * τ))|
    _ ≤ |2 * ε * Real.sin (ω * τ) * p 0| + (1 + |2 * ε * Real.sin (ω * τ)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl
          (by simpa only [sub_zero, abs_one, zero_sub, abs_neg] using
            abs_sub_le (1 : ℝ) 0 (2 * ε * Real.sin (ω * τ))))
    _ = 2 * |ε| * |Real.sin (ω * τ)| * |p 0| + (1 + 2 * |ε| * |Real.sin (ω * τ)|) := by
        simp [abs_mul]
    _ ≤ 2 * |ε| * 1 * 5 + (1 + 2 * |ε| * 1) := by gcongr
    _ = 12 * |ε| + 1 := by ring

private lemma doubleGyreVelocityCut_wall_y0 (A ε ω τ : ℝ) (p : P2) :
    |doubleGyreVelocityCut A ε ω τ p 1| ≤
      (Real.pi ^ 2 * |A| * (12 * |ε| + 1)) * |p 1| := by
  set C : ℝ := Real.pi ^ 2 * |A| * (12 * |ε| + 1)
  have hC : 0 ≤ C := by positivity
  by_cases hp : p ∈ Metric.ball (planarPoint 1 (1 / 2)) 4
  · have hgx := abs_doubleGyreGx_le_of_mem_ball (ε := ε) (ω := ω) (τ := τ) hp
    have hcos_g : |Real.cos (Real.pi * doubleGyreG ε ω τ (p 0))| ≤ 1 := Real.abs_cos_le_one _
    have hsin_y : |Real.sin (Real.pi * p 1)| ≤ Real.pi * |p 1| :=
      Real.abs_sin_le_abs.trans <| by rw [abs_mul, abs_of_pos Real.pi_pos]
    have hvel : |doubleGyreVelocity A ε ω τ p 1| ≤ C * |p 1| := by
      rw [doubleGyreVelocity_apply_one, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos Real.pi_pos]
      calc Real.pi * |A| * |Real.cos (Real.pi * doubleGyreG ε ω τ (p 0))| *
            |Real.sin (Real.pi * p 1)| * |doubleGyreGx ε ω τ (p 0)|
        _ ≤ Real.pi * |A| * 1 * (Real.pi * |p 1|) * (12 * |ε| + 1) := by gcongr
        _ = C * |p 1| := by simp only [C]; ring
    rw [doubleGyreVelocityCut_apply_one, abs_mul]
    calc |doubleGyreBump p| * |doubleGyreVelocity A ε ω τ p 1|
      _ ≤ 1 * |doubleGyreVelocity A ε ω τ p 1| := by
          gcongr; rw [abs_of_nonneg doubleGyreBump.nonneg]; exact doubleGyreBump.le_one
      _ ≤ C * |p 1| := by simpa only [one_mul] using hvel
  · rw [doubleGyreVelocityCut_eq_zero_of_notMem_ball A ε ω τ hp, PiLp.zero_apply, abs_zero]
    positivity

private lemma doubleGyreVelocityCut_wall_y1 (A ε ω τ : ℝ) (p : P2) :
    |doubleGyreVelocityCut A ε ω τ p 1| ≤
      (Real.pi ^ 2 * |A| * (12 * |ε| + 1)) * |1 - p 1| := by
  set C : ℝ := Real.pi ^ 2 * |A| * (12 * |ε| + 1)
  have hC : 0 ≤ C := by positivity
  by_cases hp : p ∈ Metric.ball (planarPoint 1 (1 / 2)) 4
  · have hgx := abs_doubleGyreGx_le_of_mem_ball (ε := ε) (ω := ω) (τ := τ) hp
    have hcos_g : |Real.cos (Real.pi * doubleGyreG ε ω τ (p 0))| ≤ 1 := Real.abs_cos_le_one _
    have hsin_eq : Real.sin (Real.pi * p 1) = Real.sin (Real.pi * (1 - p 1)) := by
      rw [← Real.sin_pi_sub (Real.pi * p 1)]; congr 1; ring
    have hsin_y : |Real.sin (Real.pi * p 1)| ≤ Real.pi * |1 - p 1| := by
      rw [hsin_eq]
      exact Real.abs_sin_le_abs.trans <| by rw [abs_mul, abs_of_pos Real.pi_pos]
    have hvel : |doubleGyreVelocity A ε ω τ p 1| ≤ C * |1 - p 1| := by
      rw [doubleGyreVelocity_apply_one, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos Real.pi_pos]
      calc Real.pi * |A| * |Real.cos (Real.pi * doubleGyreG ε ω τ (p 0))| *
            |Real.sin (Real.pi * p 1)| * |doubleGyreGx ε ω τ (p 0)|
        _ ≤ Real.pi * |A| * 1 * (Real.pi * |1 - p 1|) * (12 * |ε| + 1) := by gcongr
        _ = C * |1 - p 1| := by simp only [C]; ring
    rw [doubleGyreVelocityCut_apply_one, abs_mul]
    calc |doubleGyreBump p| * |doubleGyreVelocity A ε ω τ p 1|
      _ ≤ 1 * |doubleGyreVelocity A ε ω τ p 1| := by
          gcongr; rw [abs_of_nonneg doubleGyreBump.nonneg]; exact doubleGyreBump.le_one
      _ ≤ C * |1 - p 1| := by simpa only [one_mul] using hvel
  · rw [doubleGyreVelocityCut_eq_zero_of_notMem_ball A ε ω τ hp, PiLp.zero_apply, abs_zero]
    positivity

private lemma pos_of_abs_derivWithinAt_le {w w' : ℝ → ℝ} {C t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hw_cont : ContinuousOn w (Set.Icc 0 2))
    (hw_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt w (w' τ) (Set.Icc 0 2) τ)
    (hw_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 2, |w' τ| ≤ C * |w τ|)
    (hw₀ : 0 < w t₀) : 0 < w t := by
  by_contra hle
  push Not at hle
  obtain ⟨t_star, ht_star_uIcc, hw_star⟩ : ∃ t_star ∈ Set.uIcc t₀ t, w t_star = 0 := by
    rcases le_total t₀ t with hle_t | hle_t
    · rcases intermediate_value_Icc' hle_t (hw_cont.mono (Set.Icc_subset_Icc ht₀.1 ht.2))
        ⟨hle, hw₀.le⟩ with ⟨s, hs, hws⟩
      exact ⟨s, by rwa [Set.uIcc_of_le hle_t], hws⟩
    · have hu := intermediate_value_Icc hle_t (hw_cont.mono (Set.Icc_subset_Icc ht.1 ht₀.2))
        ⟨hle, hw₀.le⟩
      rcases hu with ⟨s, hs, hws⟩
      exact ⟨s, by rwa [Set.uIcc_of_ge hle_t], hws⟩
  have ht_star_mem : t_star ∈ Set.Icc (0 : ℝ) 2 := Set.uIcc_subset_Icc ht₀ ht ht_star_uIcc
  have hw₀_zero : w t₀ = 0 := by
    rcases le_total t_star t₀ with hdir | hdir
    · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (hw_cont.mono (Set.Icc_subset_Icc ht_star_mem.1 ht₀.2))
        (fun x hx ↦ ?_) hw_star
        (fun x hx ↦ hw_bound x ⟨ht_star_mem.1.trans hx.1, hx.2.le.trans ht₀.2⟩)
        t₀ ⟨hdir, le_rfl⟩
      have hx2 : x < 2 := lt_of_lt_of_le hx.2 ht₀.2
      have hmem : Set.Icc (0 : ℝ) 2 ∈ 𝓝[Set.Ici x] x := by
        refine Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx2))) ?_
        rintro r ⟨hr1, hr2⟩
        exact ⟨ht_star_mem.1.trans (hx.1.trans hr1), hr2.le⟩
      exact (hw_deriv x ⟨ht_star_mem.1.trans hx.1, hx2.le⟩).mono_of_mem_nhdsWithin hmem
    · let u : ℝ → ℝ := fun s ↦ w (t_star - s)
      let u' : ℝ → ℝ := fun s ↦ -w' (t_star - s)
      have hu_cont : ContinuousOn u (Set.Icc 0 (t_star - t₀)) := by
        refine hw_cont.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro s hs
        exact ⟨by linarith [hs.2, ht₀.1], by linarith [hs.1, ht_star_mem.2]⟩
      have hu_deriv : ∀ s ∈ Set.Ico 0 (t_star - t₀), HasDerivWithinAt u (u' s) (Set.Ici s) s := by
        intro s hs
        have hts_mem : t_star - s ∈ Set.Icc (0 : ℝ) 2 :=
          ⟨by linarith [hs.2, ht₀.1], by linarith [hs.1, ht_star_mem.2]⟩
        have hlin : HasDerivWithinAt (fun r : ℝ ↦ t_star - r) (-1) (Set.Ici s) s :=
          ((hasDerivAt_const s t_star).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv
            (by ring)
        have hlt : s < t_star - t₀ := hs.2
        have hnhds : Set.Iio (t_star - t₀) ∩ Set.Ici s ∈ 𝓝[Set.Ici s] s :=
          Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) self_mem_nhdsWithin
        have hcomp := (hw_deriv (t_star - s) hts_mem).comp s
          (hlin.mono
            (Set.inter_subset_right : Set.Iio (t_star - t₀) ∩ Set.Ici s ⊆ Set.Ici s))
          (fun r hr ↦ by
            rw [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici] at hr
            exact ⟨by linarith [hr.1, ht₀.1], by linarith [hr.2, hs.1, ht_star_mem.2]⟩)
        refine (hcomp.mono_of_mem_nhdsWithin hnhds).congr_deriv (by simp [u'])
      have hu_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hu_cont hu_deriv
        (by simp [u, hw_star])
        (fun s hs ↦ by
          have hts_mem : t_star - s ∈ Set.Icc (0 : ℝ) 2 :=
            ⟨by linarith [hs.2, ht₀.1], by linarith [hs.1, ht_star_mem.2]⟩
          simpa only [u, u', Real.norm_eq_abs, abs_neg] using hw_bound (t_star - s) hts_mem)
        (t_star - t₀) ⟨sub_nonneg.mpr hdir, le_rfl⟩
      simpa only [u, sub_sub_cancel] using hu_zero
  linarith

/-- **Domain invariance**: every trajectory of `doubleGyreFlowMap` starting in `doubleGyreDomain`
at `t₀ ∈ [0, 2]` stays in `doubleGyreDomain` for all `t ∈ [0, 2]`. -/
theorem doubleGyreFlowMap_mem_doubleGyreDomain (A ε ω : ℝ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    doubleGyreFlowMap A ε ω t₀ t x₀ ∈ doubleGyreDomain := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut A ε ω
  have hcont_F : ContinuousOn (uncurry (doubleGyreVelocityCut A ε ω))
      (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut A ε ω).continuous.continuousOn
  let γ : ℝ → P2 := fun τ ↦ doubleGyreFlowMap A ε ω t₀ τ x₀
  have hγ_cont : ContinuousOn γ (Set.Icc 0 2) :=
    ODE.continuousOn_nonautFlow ht₀ hcont_F hlip x₀
  have hγ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      HasDerivWithinAt γ (doubleGyreVelocityCut A ε ω τ (γ τ)) (Set.Icc 0 2) τ :=
    fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hcont_F hlip x₀ hτ
  have hγ_coord_cont (i : Fin 2) : ContinuousOn (fun τ ↦ γ τ i) (Set.Icc 0 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).continuousOn.comp hγ_cont
      (fun _ _ ↦ Set.mem_univ _)
  have hγ_coord_deriv (i : Fin 2) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 2) :
      HasDerivWithinAt (fun r ↦ γ r i) (doubleGyreVelocityCut A ε ω τ (γ τ) i)
        (Set.Icc 0 2) τ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : P2 →L[ℝ] ℝ).hasFDerivWithinAt.comp_hasDerivWithinAt
      τ (hγ_deriv τ hτ) (fun _ _ ↦ Set.mem_univ _)
  rcases (mem_doubleGyreDomain_iff x₀).mp hx₀ with ⟨⟨hx₀_gt, hx₀_lt⟩, ⟨hy₀_gt, hy₀_lt⟩⟩
  have hinit : γ t₀ = x₀ := doubleGyreFlowMap_init A ε ω ht₀ x₀
  have hx_pos : 0 < γ t 0 :=
    pos_of_abs_derivWithinAt_le ht₀ ht (hγ_coord_cont 0) (hγ_coord_deriv 0)
      (fun τ _ ↦ doubleGyreVelocityCut_wall_x0 A ε ω τ (γ τ))
      (by simpa [hinit] using hx₀_gt)
  have hx_lt2 : 0 < 2 - γ t 0 :=
    pos_of_abs_derivWithinAt_le (w := fun τ ↦ 2 - γ τ 0) ht₀ ht
      (continuousOn_const.sub (hγ_coord_cont 0))
      (fun τ hτ ↦ (hasDerivWithinAt_const τ _ 2).sub (hγ_coord_deriv 0 τ hτ))
      (fun τ _ ↦ by simpa [abs_neg] using doubleGyreVelocityCut_wall_x2 A ε ω τ (γ τ))
      (by simpa [hinit] using sub_pos.mpr hx₀_lt)
  have hy_pos : 0 < γ t 1 :=
    pos_of_abs_derivWithinAt_le ht₀ ht (hγ_coord_cont 1) (hγ_coord_deriv 1)
      (fun τ _ ↦ doubleGyreVelocityCut_wall_y0 A ε ω τ (γ τ))
      (by simpa [hinit] using hy₀_gt)
  have hy_lt1 : 0 < 1 - γ t 1 :=
    pos_of_abs_derivWithinAt_le (w := fun τ ↦ 1 - γ τ 1) ht₀ ht
      (continuousOn_const.sub (hγ_coord_cont 1))
      (fun τ hτ ↦ (hasDerivWithinAt_const τ _ 1).sub (hγ_coord_deriv 1 τ hτ))
      (fun τ _ ↦ by simpa [abs_neg] using doubleGyreVelocityCut_wall_y1 A ε ω τ (γ τ))
      (by simpa [hinit] using sub_pos.mpr hy₀_lt)
  exact (mem_doubleGyreDomain_iff (γ t)).mpr
    ⟨⟨hx_pos, sub_pos.mp hx_lt2⟩, ⟨hy_pos, sub_pos.mp hy_lt1⟩⟩

/-- `doubleGyreClassicalFlowMap` maps `doubleGyreDomain` into `doubleGyreDomain`. -/
theorem doubleGyreClassicalFlowMap_mem_doubleGyreDomain {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ doubleGyreDomain) :
    doubleGyreClassicalFlowMap x₀ ∈ doubleGyreDomain :=
  doubleGyreFlowMap_mem_doubleGyreDomain 1 (1 / 10) (2 * Real.pi)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hx₀

/-- Exact within-interval ODE satisfaction (``) for trajectories in
`doubleGyreDomain` on `[0, 2]`. -/
theorem hasDerivWithinAt_doubleGyreFlowMap (A ε ω : ℝ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    HasDerivWithinAt (fun τ ↦ doubleGyreFlowMap A ε ω t₀ τ x₀)
      (doubleGyreVelocity A ε ω t (doubleGyreFlowMap A ε ω t₀ t x₀)) (Set.Icc 0 2) t := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut A ε ω
  have hcont : ContinuousOn (uncurry (doubleGyreVelocityCut A ε ω)) (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut A ε ω).continuous.continuousOn
  have hd := ODE.hasDerivWithinAt_nonautFlow ht₀ hcont hlip x₀ ht
  rw [← doubleGyreFlowMap_def] at hd
  rwa [doubleGyreVelocityCut_eq_of_mem_domain A ε ω t
    (doubleGyreFlowMap_mem_doubleGyreDomain A ε ω ht₀ ht hx₀)] at hd

/-- Exact interior ODE satisfaction (``) for trajectories in
`doubleGyreDomain` on `(0, 2)`. -/
theorem hasDerivAt_doubleGyreFlowMap (A ε ω : ℝ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2) (ht : t ∈ Set.Ioo (0 : ℝ) 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ doubleGyreDomain) :
    HasDerivAt (fun τ ↦ doubleGyreFlowMap A ε ω t₀ τ x₀)
      (doubleGyreVelocity A ε ω t (doubleGyreFlowMap A ε ω t₀ t x₀)) t :=
  (hasDerivWithinAt_doubleGyreFlowMap A ε ω ht₀ (Ioo_subset_Icc_self ht) hx₀).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Semigroup composition law for `doubleGyreFlowMap` on `[0, 2]`. -/
theorem doubleGyreFlowMap_comp (A ε ω : ℝ) {t₀ s t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 2)
    (hs : s ∈ Set.Icc (0 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlowMap A ε ω s t (doubleGyreFlowMap A ε ω t₀ s x₀) =
      doubleGyreFlowMap A ε ω t₀ t x₀ := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut A ε ω
  have hcont : ContinuousOn (uncurry (doubleGyreVelocityCut A ε ω)) (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut A ε ω).continuous.continuousOn
  exact ODE.nonautFlow_comp ht₀ hs ht hcont hlip x₀

/-- Time-reversal invertibility of `doubleGyreFlowMap` on `[0, 2]`. -/
theorem doubleGyreFlowMap_inv (A ε ω : ℝ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 2) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreFlowMap A ε ω t s (doubleGyreFlowMap A ε ω s t x₀) = x₀ := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut A ε ω
  have hcont : ContinuousOn (uncurry (doubleGyreVelocityCut A ε ω)) (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut A ε ω).continuous.continuousOn
  exact ODE.nonautFlow_inv hs ht hcont hlip x₀

/-- The center `(1, 1/2)` lies in `doubleGyreDomain`. -/
theorem planarPoint_one_half_mem_doubleGyreDomain :
    planarPoint 1 (1 / 2) ∈ doubleGyreDomain := by
  rw [mem_doubleGyreDomain_iff, planarPoint_apply_zero, planarPoint_apply_one]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Non-triviality check: the classical double-gyre velocity is nonzero at `(1/2, 1/4)` when
`t = 0`. -/
theorem doubleGyreVelocity_classical_ne_zero :
    doubleGyreVelocity 1 (1 / 10) (2 * Real.pi) 0 (planarPoint (1 / 2) (1 / 4)) ≠ 0 := by
  intro h0
  have hcomp := congrArg (fun p : P2 ↦ p 0) h0
  rw [doubleGyreVelocity_apply_zero, planarPoint_apply_zero, planarPoint_apply_one,
    PiLp.zero_apply, doubleGyreG_def] at hcomp
  simp only [mul_zero, Real.sin_zero, mul_one, zero_mul, sub_zero, zero_add, one_mul] at hcomp
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
    show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hcomp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact mul_ne_zero (neg_ne_zero.mpr hpi) (div_ne_zero hsqrt (by norm_num)) hcomp

/-- `doubleGyreClassicalFlowMap` is globally injective on `ℝ²`. -/
theorem doubleGyreClassicalFlowMap_injective : Function.Injective doubleGyreClassicalFlowMap :=
  fun x y hxy ↦ by
    have hinv := congrArg (doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 2 0) hxy
    simpa only [doubleGyreClassicalFlowMap_def,
      doubleGyreFlowMap_inv 1 (1 / 10) (2 * Real.pi) ⟨le_rfl, by norm_num⟩
        ⟨by norm_num, le_rfl⟩] using hinv

/-- `doubleGyreClassicalFlowMap` is non-constant on `doubleGyreDomain`. -/
theorem doubleGyreClassicalFlowMap_not_const :
    ∃ p₁ ∈ doubleGyreDomain, ∃ p₂ ∈ doubleGyreDomain,
      doubleGyreClassicalFlowMap p₁ ≠ doubleGyreClassicalFlowMap p₂ := by
  refine ⟨planarPoint (1 / 2) (1 / 4), ?_, planarPoint 1 (1 / 2),
    planarPoint_one_half_mem_doubleGyreDomain, fun heq ↦ ?_⟩
  · rw [mem_doubleGyreDomain_iff, planarPoint_apply_zero, planarPoint_apply_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · have h := congrArg (fun p : P2 ↦ p 0) (doubleGyreClassicalFlowMap_injective heq)
    simp at h

private lemma classical_flow_cont_deriv (x₀ : P2) :
    let γ : ℝ → P2 := fun τ ↦ doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 0 τ x₀
    ContinuousOn γ (Set.Icc 0 2) ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      HasDerivWithinAt γ (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi) τ (γ τ))
        (Set.Icc 0 2) τ := by
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)
  have hcont : ContinuousOn (uncurry (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)))
      (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)).continuous.continuousOn
  exact ⟨ODE.continuousOn_nonautFlow ⟨le_rfl, by norm_num⟩ hcont hlip x₀,
    fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, by norm_num⟩ hcont hlip x₀ hτ⟩

private lemma sin_two_mul_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]

private lemma doubleGyreClassicalFlowMap_left_wall {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    doubleGyreClassicalFlowMap (planarPoint 0 y₀) =
      planarPoint 0 ((2 / Real.pi) *
        Real.arctan (Real.exp (2 * Real.pi ^ 2) * Real.tan (Real.pi * y₀ / 2))) := by
  let H : ℝ → ℝ := fun t ↦
    Real.pi ^ 2 * (t - (1 / (10 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t)))
  let u : ℝ → ℝ := fun t ↦ Real.exp (H t) * Real.tan (Real.pi * y₀ / 2)
  let y : ℝ → ℝ := fun t ↦ (2 / Real.pi) * Real.arctan (u t)
  let γ : ℝ → P2 := fun t ↦ planarPoint 0 (y t)
  have hH_deriv : ∀ t : ℝ,
      HasDerivAt H (Real.pi ^ 2 * (1 - (1 / 5) * Real.sin (2 * Real.pi * t))) t := fun t ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
      convert (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi)) using 1 <;> [(ext s; simp); ring]
    convert ((hasDerivAt_id t).sub ((hcos.const_sub 1).const_mul (1 / (10 * Real.pi)))).const_mul
      (Real.pi ^ 2) using 1 <;> [(ext s; simp [H]); (field_simp [Real.pi_ne_zero]; ring)]
  have hu_deriv : ∀ t : ℝ,
      HasDerivAt u (Real.pi ^ 2 * (1 - (1 / 5) * Real.sin (2 * Real.pi * t)) * u t) t := fun t ↦ by
    convert ((Real.hasDerivAt_exp (H t)).comp t (hH_deriv t)).mul_const
      (Real.tan (Real.pi * y₀ / 2)) using 1 <;> [(ext s; simp [u]); (dsimp only [u]; ring)]
  have hy_deriv : ∀ t : ℝ,
      HasDerivAt y (Real.pi * (1 - (1 / 5) * Real.sin (2 * Real.pi * t)) *
        Real.sin (Real.pi * y t)) t := fun t ↦ by
    have hpiy : Real.pi * y t = 2 * Real.arctan (u t) := by
      dsimp only [y]; field_simp [Real.pi_ne_zero]
    rw [hpiy, sin_two_mul_arctan]
    convert ((Real.hasDerivAt_arctan (u t)).comp t (hu_deriv t)).const_mul (2 / Real.pi) using 1
    · ext s; simp [y]
    · have hpos : (0 : ℝ) < 1 + u t ^ 2 := by positivity
      field_simp [Real.pi_ne_zero, hpos.ne']
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      HasDerivAt γ (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi) t (γ t)) t := fun t _ ↦ by
    have hy_abs : |y t| < 1 := by
      rw [abs_lt]; have hlo := Real.neg_pi_div_two_lt_arctan (u t)
      have hhi := Real.arctan_lt_pi_div_two (u t); have hpi := Real.pi_pos
      dsimp only [y]; constructor
      · rw [show (2 / Real.pi) * Real.arctan (u t) = (2 * Real.arctan (u t)) / Real.pi by ring]
        exact (lt_div_iff₀ hpi).mpr (by linarith)
      · rw [show (2 / Real.pi) * Real.arctan (u t) = (2 * Real.arctan (u t)) / Real.pi by ring]
        exact (div_lt_iff₀ hpi).mpr (by linarith)
    have hball : γ t ∈ Metric.closedBall (planarPoint 1 (1 / 2)) 3 := by
      rw [Metric.mem_closedBall]; have hsq : dist (γ t) (planarPoint 1 (1 / 2)) ^ 2 ≤ 3 ^ 2 := by
        rw [dist_sq_eq]; simp only [γ, planarPoint_apply_zero, planarPoint_apply_one]
        rcases abs_lt.mp hy_abs with ⟨h1, h2⟩; nlinarith
      nlinarith [dist_nonneg (x := γ t) (y := planarPoint 1 (1 / 2))]
    have hbump : doubleGyreBump (γ t) = 1 := doubleGyreBump.one_of_mem_closedBall hball
    have hvel : doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi) t (γ t) =
        (Real.pi * (1 - (1 / 5) * Real.sin (2 * Real.pi * t)) * Real.sin (Real.pi * y t)) •
          planarPoint 0 1 := by
      apply planar_ext
      · simp [γ]
      · simp only [doubleGyreVelocityCut_apply_one, hbump, one_mul, doubleGyreVelocity_apply_one,
          γ, planarPoint_apply_zero, planarPoint_apply_one, doubleGyreG_zero, mul_zero,
          Real.cos_zero, mul_one, doubleGyreGx_def, zero_add, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hvel]
    convert (hy_deriv t).smul_const (planarPoint 0 1) using 1
    ext s i; fin_cases i <;> simp [γ]
  have hγ_init : γ 0 = planarPoint 0 y₀ := by
    have hH0 : H 0 = 0 := by simp [H]
    have hpi := Real.pi_pos
    apply planar_ext
    · simp [γ]
    · simp only [γ, y, u, hH0, Real.exp_zero, one_mul, planarPoint_apply_one,
        Real.arctan_tan (x := Real.pi * y₀ / 2) (by nlinarith [hy₀.1]) (by nlinarith [hy₀.2])]
      field_simp [Real.pi_ne_zero]
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)
  have hcont : ContinuousOn (uncurry (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)))
      (Set.Icc 0 2 ×ˢ Set.univ) :=
    (contDiff_joint_doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi)).continuous.continuousOn
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (t₀ := (0 : ℝ)) ⟨le_rfl, by norm_num⟩ hcont hlip
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt) hγ_init
    (fun t ht ↦ hγ_deriv t (Ioo_subset_Icc_self ht)) (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc 0 2)
  rw [doubleGyreClassicalFlowMap_def, doubleGyreFlowMap_def, ← heq]
  have hH2 : H 2 = 2 * Real.pi ^ 2 := by
    have hcos4 : Real.cos (2 * Real.pi * 2) = 1 := by
      rw [show 2 * Real.pi * 2 = ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_nat_mul_two_pi]
    simp only [H, hcos4, sub_self, mul_zero, sub_zero]; ring
  simp only [γ, y, u, hH2]

private lemma partialUy_partialVy_doubleGyreClassicalFlowMap_zero :
    partialUy doubleGyreClassicalFlowMap 0 = 0 ∧
      partialVy doubleGyreClassicalFlowMap 0 = Real.exp (2 * Real.pi ^ 2) := by
  have hf0 : HasFDerivAt doubleGyreClassicalFlowMap
      (fderiv ℝ doubleGyreClassicalFlowMap 0) (planarPoint 0 0) := by
    convert (contDiff_doubleGyreClassicalFlowMap.differentiable (by decide)).differentiableAt
      |>.hasFDerivAt; exact planar_ext (by simp) (by simp)
  have hev : (fun y : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint 0 y)) =ᶠ[𝓝 (0 : ℝ)]
      fun y : ℝ ↦ planarPoint 0 ((2 / Real.pi) *
        Real.arctan (Real.exp (2 * Real.pi ^ 2) * Real.tan (Real.pi * y / 2))) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun y hy ↦ doubleGyreClassicalFlowMap_left_wall hy
  have hcurve : HasDerivAt (fun y : ℝ ↦ planarPoint 0 y) (planarPoint 0 1) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).smul_const (planarPoint 0 1) using 1 <;>
      [(ext y i; fin_cases i <;> simp); simp]
  have hf_comp : HasDerivAt (fun y : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint 0 y))
      (fderiv ℝ doubleGyreClassicalFlowMap 0 (planarPoint 0 1)) 0 :=
    hf0.comp_hasDerivAt 0 hcurve
  have hd0 : HasDerivAt (fun y : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint 0 y) 0) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <|
      hev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, planarPoint_apply_zero]
  have hd1 : HasDerivAt (fun y : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint 0 y) 1)
      (Real.exp (2 * Real.pi ^ 2)) 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi / 2) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).div_const 2 using 1 <;>
        [(ext y; simp); ring]
    have htan : HasDerivAt (fun y : ℝ ↦ Real.tan (Real.pi * y / 2)) (Real.pi / 2) 0 := by
      convert (Real.hasDerivAt_tan (by simp : Real.cos (Real.pi * 0 / 2) ≠ 0)).comp 0 hlin
        using 1 <;> [(ext y; rfl); simp]
    have harctan : HasDerivAt (fun y : ℝ ↦
        (2 / Real.pi) * Real.arctan (Real.exp (2 * Real.pi ^ 2) * Real.tan (Real.pi * y / 2)))
        (Real.exp (2 * Real.pi ^ 2)) 0 := by
      convert ((Real.hasDerivAt_arctan _).comp 0
        (htan.const_mul (Real.exp (2 * Real.pi ^ 2)))).const_mul (2 / Real.pi) using 1
      · ext y; rfl
      · simp only [mul_zero, zero_div, Real.tan_zero, zero_pow two_ne_zero, add_zero, div_one,
          one_mul]; field_simp [Real.pi_ne_zero]
    exact harctan.congr_of_eventuallyEq <|
      hev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, planarPoint_apply_one]
  exact ⟨by simpa [partialUy_def] using ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 :
      P2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hf_comp).unique hd0,
    by simpa [partialVy_def] using ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 :
      P2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hf_comp).unique hd1⟩

private lemma doubleGyreFlowMap_bottom_wall_y (x₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 0 t (planarPoint x₀ 0) 1 = 0 := by
  rcases classical_flow_cont_deriv (planarPoint x₀ 0) with ⟨hγ_cont, hγ_deriv⟩
  let γ : ℝ → P2 := fun τ ↦ doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 0 τ (planarPoint x₀ 0)
  have hw_cont : ContinuousOn (fun τ ↦ γ τ 1) (Set.Icc 0 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn.comp hγ_cont
      (fun _ _ ↦ Set.mem_univ _)
  have hw_deriv : ∀ τ ∈ Set.Ico (0 : ℝ) 2,
      HasDerivWithinAt (fun r ↦ γ r 1) (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi) τ (γ τ) 1)
        (Set.Ici τ) τ := fun τ hτ ↦ by
    have hd := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : P2 →L[ℝ] ℝ).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt τ (hγ_deriv τ ⟨hτ.1, hτ.2.le⟩) (fun _ _ ↦ Set.mem_univ _)
    exact hd.mono_of_mem_nhdsWithin <| Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hτ.2)))
      fun r ⟨hr1, hr2⟩ ↦ ⟨hτ.1.trans hr1, hr2.le⟩
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont hw_deriv (by simp [γ])
    (fun τ _ ↦ doubleGyreVelocityCut_wall_y0 1 (1 / 10) (2 * Real.pi) τ (γ τ)) t ht

private lemma doubleGyreClassicalFlowMap_bottom_wall_x_bounds {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < doubleGyreClassicalFlowMap (planarPoint x₀ 0) 0 ∧
      doubleGyreClassicalFlowMap (planarPoint x₀ 0) 0 ≤ x₀ := by
  rcases classical_flow_cont_deriv (planarPoint x₀ 0) with ⟨hγ_cont, hγ_deriv⟩
  let γ : ℝ → P2 := fun τ ↦ doubleGyreFlowMap 1 (1 / 10) (2 * Real.pi) 0 τ (planarPoint x₀ 0)
  have hx_cont : ContinuousOn (fun τ ↦ γ τ 0) (Set.Icc 0 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn.comp hγ_cont
      (fun _ _ ↦ Set.mem_univ _)
  have hx_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      HasDerivWithinAt (fun r ↦ γ r 0) (doubleGyreVelocityCut 1 (1 / 10) (2 * Real.pi) τ (γ τ) 0)
        (Set.Icc 0 2) τ := fun τ hτ ↦
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : P2 →L[ℝ] ℝ).hasFDerivWithinAt.comp_hasDerivWithinAt
      τ (hγ_deriv τ hτ) (fun _ _ ↦ Set.mem_univ _)
  have hγ0 : γ 0 0 = x₀ := by simp [γ]
  have hx_pos : ∀ τ ∈ Set.Icc (0 : ℝ) 2, 0 < γ τ 0 := fun τ hτ ↦
    pos_of_abs_derivWithinAt_le ⟨le_rfl, by norm_num⟩ hτ hx_cont hx_deriv
      (fun s _ ↦ doubleGyreVelocityCut_wall_x0 1 (1 / 10) (2 * Real.pi) s (γ s))
      (by simpa [hγ0] using hx₀.1)
  refine ⟨hx_pos 2 ⟨by norm_num, le_rfl⟩, ?_⟩
  by_contra hgt; push Not at hgt
  set m : ℝ := min (γ 2 0) (3 / 4)
  have hm_gt : x₀ < m := lt_min hgt (by linarith [hx₀.2])
  have hm_le : m ≤ 3 / 4 := min_le_right _ _
  have hE_closed : IsClosed (Set.Icc (0 : ℝ) 2 ∩ (fun τ ↦ γ τ 0) ⁻¹' Set.Ici m) :=
    hx_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := m))
  obtain ⟨s₁, hs₁E, hs₁_min⟩ :=
    (isCompact_Icc.of_isClosed_subset hE_closed Set.inter_subset_left).exists_isMinOn
      ⟨2, ⟨by norm_num, le_rfl⟩, min_le_left _ _⟩ continuousOn_id
  have hm_s₁ : m ≤ γ s₁ 0 := hs₁E.2
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁E.1.1 fun h0 ↦ by rw [← h0, hγ0] at hm_s₁; linarith
  have hanti : AntitoneOn (fun r ↦ γ r 0) (Set.Icc 0 s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₁)
      (hx_cont.mono (Set.Icc_subset_Icc le_rfl hs₁E.1.2)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      have hs02 : s ∈ Set.Ioo (0 : ℝ) 2 := ⟨hs.1, lt_of_lt_of_le hs.2 hs₁E.1.2⟩
      exact ((hx_deriv s (Ioo_subset_Icc_self hs02)).hasDerivAt
        (Icc_mem_nhds hs02.1 hs02.2)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hs02 : s ∈ Set.Ioo (0 : ℝ) 2 := ⟨hs.1, lt_of_lt_of_le hs.2 hs₁E.1.2⟩
      rw [((hx_deriv s (Ioo_subset_Icc_self hs02)).hasDerivAt (Icc_mem_nhds hs02.1 hs02.2)).deriv]
      have hxs_lt : γ s 0 < m := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2 (hs₁_min ⟨Ioo_subset_Icc_self hs02, hge⟩)
      have hxs_pos := hx_pos s (Ioo_subset_Icc_self hs02)
      have hys_zero := doubleGyreFlowMap_bottom_wall_y x₀ (Ioo_subset_Icc_self hs02)
      rcases abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * s)) with ⟨h1, h2⟩
      have hg_nonneg : 0 ≤ doubleGyreG (1 / 10) (2 * Real.pi) s (γ s 0) := by
        rw [doubleGyreG_def]
        have : 0 ≤ (1 / 10) * Real.sin (2 * Real.pi * s) * γ s 0 +
            (1 - 2 * (1 / 10) * Real.sin (2 * Real.pi * s)) := by nlinarith
        nlinarith
      have hg_le_one : doubleGyreG (1 / 10) (2 * Real.pi) s (γ s 0) ≤ 1 := by
        rw [doubleGyreG_def]
        have : (1 / 10) * Real.sin (2 * Real.pi * s) * γ s 0 +
            (1 - 2 * (1 / 10) * Real.sin (2 * Real.pi * s)) ≤ 6 / 5 := by nlinarith
        nlinarith
      have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hg_nonneg)
        (by nlinarith [Real.pi_pos])
      rw [doubleGyreVelocityCut_apply_zero, doubleGyreVelocity_apply_zero, hys_zero, mul_zero,
        Real.cos_zero, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos doubleGyreBump.nonneg (by nlinarith [Real.pi_pos])
  have hle0 := hanti ⟨le_rfl, hs₁_pos.le⟩ ⟨hs₁_pos.le, le_rfl⟩ hs₁_pos.le
  dsimp only at hle0; rw [hγ0] at hle0; linarith

private lemma partialUx_partialVx_doubleGyreClassicalFlowMap_zero :
    0 ≤ partialUx doubleGyreClassicalFlowMap 0 ∧ partialUx doubleGyreClassicalFlowMap 0 ≤ 1 ∧
      partialVx doubleGyreClassicalFlowMap 0 = 0 := by
  have hf0 : HasFDerivAt doubleGyreClassicalFlowMap
      (fderiv ℝ doubleGyreClassicalFlowMap 0) ((fun x : ℝ ↦ planarPoint x 0) 0) := by
    convert (contDiff_doubleGyreClassicalFlowMap.differentiable (by decide)).differentiableAt
      |>.hasFDerivAt; exact planar_ext (by simp) (by simp)
  have hcurve : HasDerivAt (fun x : ℝ ↦ planarPoint x 0) (planarPoint 1 0) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).smul_const (planarPoint 1 0) using 1 <;>
      [(ext x i; fin_cases i <;> simp); simp]
  have hf_comp : HasDerivAt (fun x : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint x 0))
      (fderiv ℝ doubleGyreClassicalFlowMap 0 (planarPoint 1 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ planarPoint x 0) 0 hf0 hcurve
  have hvx : partialVx doubleGyreClassicalFlowMap 0 = 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint x 0) 1) 0 0 := by
      rw [show (fun x : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint x 0) 1) = fun _ ↦ 0 from
        funext fun x ↦ doubleGyreFlowMap_bottom_wall_y x ⟨by norm_num, le_rfl⟩]
      exact hasDerivAt_const 0 0
    simpa [partialVx_def] using ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 :
      P2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hf_comp).unique hd
  have hux_d : HasDerivAt (fun x : ℝ ↦ doubleGyreClassicalFlowMap (planarPoint x 0) 0)
      (partialUx doubleGyreClassicalFlowMap 0) 0 := by
    rw [partialUx_def]
    exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : P2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hf_comp
  have htend : Tendsto (fun x : ℝ ↦
      (doubleGyreClassicalFlowMap (planarPoint x 0) 0 -
        doubleGyreClassicalFlowMap (planarPoint 0 0) 0) / x)
      (𝓝[Set.Ioi 0] 0) (𝓝 (partialUx doubleGyreClassicalFlowMap 0)) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hux_d).mono_left (nhdsWithin_mono (0 : ℝ)
      (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [smul_eq_mul, div_eq_inv_mul]
  have h0val : doubleGyreClassicalFlowMap (planarPoint 0 0) 0 = 0 := by
    rw [doubleGyreClassicalFlowMap_left_wall ⟨by norm_num, by norm_num⟩]; simp
  have hev : ∀ᶠ x in 𝓝[Set.Ioi 0] (0 : ℝ),
      0 ≤ (doubleGyreClassicalFlowMap (planarPoint x 0) 0 -
        doubleGyreClassicalFlowMap (planarPoint 0 0) 0) / x ∧
      (doubleGyreClassicalFlowMap (planarPoint x 0) 0 -
        doubleGyreClassicalFlowMap (planarPoint 0 0) 0) / x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx_pos hx_lt
    rcases doubleGyreClassicalFlowMap_bottom_wall_x_bounds ⟨hx_pos, hx_lt⟩ with ⟨hlo, hhi⟩
    rw [h0val, sub_zero]; exact ⟨div_nonneg hlo.le hx_pos.le, (div_le_one hx_pos).mpr hhi⟩
  exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
    le_of_tendsto htend (hev.mono fun _ h ↦ h.2), hvx⟩

/-- **Non-emptiness of `remainingSet doubleGyreDomain doubleGyreClassicalFlowMap`**: exact
left-wall integration yields $\partial_y v(0) = e^{2\pi^2} > 1$ while bottom-wall invariance and
monotonicity yield $\partial_y u(0) = \partial_x v(0) = 0$ and $\partial_x u(0) \in [0, 1]$,
so $\phi(0) < 0$ and continuity of $\phi$ produces an interior witness in `doubleGyreDomain`. -/
theorem nonempty_remainingSet_doubleGyreClassicalFlowMap :
    (remainingSet doubleGyreDomain doubleGyreClassicalFlowMap).Nonempty := by
  rcases partialUy_partialVy_doubleGyreClassicalFlowMap_zero with ⟨huy, hvy⟩
  rcases partialUx_partialVx_doubleGyreClassicalFlowMap_zero with ⟨hux0, hux1, hvx⟩
  have hphi0 : stretchingPhi doubleGyreClassicalFlowMap 0 < 0 := by
    rw [stretchingPhi_def, huy, hvy, hvx]
    have hexp : 1 < Real.exp (2 * Real.pi ^ 2) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hcont : ContinuousAt (stretchingPhi doubleGyreClassicalFlowMap) 0 :=
    ((continuousOn_stretchingPhi (Ω := ⊤)
      (contDiff_doubleGyreClassicalFlowMap.of_le one_le_two).contDiffOn).continuousWithinAt
      trivial).continuousAt Filter.univ_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hphi0))
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_le_r : δ ≤ r / 2 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hball : planarPoint δ δ ∈ Metric.ball (0 : P2) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hdist : dist (planarPoint δ δ) (0 : P2) ^ 2 = 2 * δ ^ 2 := by
      rw [dist_sq_eq, planarPoint_apply_zero, planarPoint_apply_one, PiLp.zero_apply,
        PiLp.zero_apply]; ring
    rw [dist_zero_right] at hdist
    nlinarith [norm_nonneg (planarPoint δ δ)]
  refine ⟨planarPoint δ δ, (mem_remainingSet_iff _ _ _).mpr ⟨?_, Or.inl (ne_of_lt (hr_sub hball))⟩⟩
  rw [mem_doubleGyreDomain_iff, planarPoint_apply_zero, planarPoint_apply_one]
  exact ⟨⟨hδ_pos, by linarith⟩, ⟨hδ_pos, by linarith⟩⟩

end DoubleGyreFlowMap

/-! ### Section 3: Chirikov Standard Map Doubly-Periodic Lift and Joint Summary -/

section ChirikovPeriodicLift

/-- Canonical `2π`-torus projection `p ↦ (p₀/(2π), p₁/(2π)) mod ℤ²` from `ℝ²` onto
`UnitAddCircle × UnitAddCircle`. -/
noncomputable def chirikovTorusProj (p : EuclideanSpace ℝ (Fin 2)) :
    UnitAddCircle × UnitAddCircle :=
  (((p 0 / (2 * Real.pi) : ℝ) : UnitAddCircle),
    ((p 1 / (2 * Real.pi) : ℝ) : UnitAddCircle))

/-- Definitional unfolding of `chirikovTorusProj`. -/
theorem chirikovTorusProj_def (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusProj p =
      (((p 0 / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((p 1 / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by rfl

/-- Canonical fundamental-domain section `[0, 2π) × [0, 2π)` of `UnitAddCircle × UnitAddCircle`
via `Dynamics.unitCoord`. -/
noncomputable def chirikovTorusSection (x : UnitAddCircle × UnitAddCircle) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (2 * Real.pi * Dynamics.unitCoord x.1) (2 * Real.pi * Dynamics.unitCoord x.2)

/-- Definitional unfolding of `chirikovTorusSection`. -/
theorem chirikovTorusSection_def (x : UnitAddCircle × UnitAddCircle) :
    chirikovTorusSection x =
      planarPoint (2 * Real.pi * Dynamics.unitCoord x.1)
        (2 * Real.pi * Dynamics.unitCoord x.2) := by
  rfl

/-- One-step Chirikov standard map reduced modulo `(2π, 2π)` into `[0, 2π) × [0, 2π)`. -/
noncomputable def chirikovTorusMod (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  chirikovTorusSection (chirikovTorusProj (chirikovMap k p))

/-- Definitional unfolding of `chirikovTorusMod`. -/
theorem chirikovTorusMod_def (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusMod k p = chirikovTorusSection (chirikovTorusProj (chirikovMap k p)) := by rfl

private lemma coe_add_int_unitAddCircle (r : ℝ) (m : ℤ) :
    ((r + m : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  rw [QuotientAddGroup.mk_add, show (m : ℝ) = m • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

/-- Periodicity of `chirikovTorusProj` under `(2π m, 2π n)` translations. -/
theorem chirikovTorusProj_add_two_pi_int (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusProj (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      chirikovTorusProj p := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [chirikovTorusProj_def, chirikovTorusProj_def]
  refine Prod.ext ?_ ?_
  · have h0 : (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) 0 / (2 * Real.pi) =
        p 0 / (2 * Real.pi) + (m : ℤ) := by
      simp only [PiLp.add_apply, planarPoint_apply_zero]
      field_simp [h2pi]
    rw [h0, coe_add_int_unitAddCircle]
  · have h1 : (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) 1 / (2 * Real.pi) =
        p 1 / (2 * Real.pi) + (n : ℤ) := by
      simp only [PiLp.add_apply, planarPoint_apply_one]
      field_simp [h2pi]
    rw [h1, coe_add_int_unitAddCircle]

/-- Values of `chirikovTorusSection` lie in the `[0, 2π) × [0, 2π)` fundamental square. -/
theorem chirikovTorusSection_mem_Ico (x : UnitAddCircle × UnitAddCircle) :
    chirikovTorusSection x 0 ∈ Set.Ico 0 (2 * Real.pi) ∧
      chirikovTorusSection x 1 ∈ Set.Ico 0 (2 * Real.pi) := by
  have hx1 := Dynamics.unitCoord_mem_Ico x.1
  have hx2 := Dynamics.unitCoord_mem_Ico x.2
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [chirikovTorusSection_def]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Ico]
  exact ⟨⟨mul_nonneg h2pi.le hx1.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hx1.2 h2pi⟩,
    ⟨mul_nonneg h2pi.le hx2.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hx2.2 h2pi⟩⟩

/-- `chirikovTorusSection` is a right inverse to `chirikovTorusProj`. -/
@[simp] theorem chirikovTorusProj_chirikovTorusSection (x : UnitAddCircle × UnitAddCircle) :
    chirikovTorusProj (chirikovTorusSection x) = x := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [chirikovTorusProj_def, chirikovTorusSection_def]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, mul_div_cancel_left₀ _ h2pi,
    Dynamics.coe_unitCoord]

/-- On `[0, 2π) × [0, 2π)`, `chirikovTorusSection ∘ chirikovTorusProj` is the identity. -/
theorem chirikovTorusSection_chirikovTorusProj_of_mem_Ico {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ Set.Ico 0 (2 * Real.pi)) (hp1 : p 1 ∈ Set.Ico 0 (2 * Real.pi)) :
    chirikovTorusSection (chirikovTorusProj p) = p := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [chirikovTorusSection_def, chirikovTorusProj_def]
  have hu0 : p 0 / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hp0.1 h2pi.le, (div_lt_one h2pi).mpr hp0.2⟩
  have hu1 : p 1 / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hp1.1 h2pi.le, (div_lt_one h2pi).mpr hp1.2⟩
  rw [Dynamics.unitCoord_coe_of_mem_Ico hu0, Dynamics.unitCoord_coe_of_mem_Ico hu1,
    mul_div_cancel₀ _ h2pi.ne', mul_div_cancel₀ _ h2pi.ne']
  exact planar_ext (by simp) (by simp)

/-- **Semiconjugacy bridge**: `chirikovTorusProj` intertwines `chirikovMap k` with canonical
`Dynamics.standardMapTorus k` on `UnitAddCircle × UnitAddCircle`. -/
theorem chirikovTorusProj_chirikovMap (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusProj (chirikovMap k p) = Dynamics.standardMapTorus k (chirikovTorusProj p) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [chirikovTorusProj_def, chirikovTorusProj_def,
    Dynamics.standardMapTorus_coe_eq_chirikovStandardMap]
  have hp0 : 2 * Real.pi * (p 0 / (2 * Real.pi)) = p 0 := mul_div_cancel₀ _ h2pi
  have hp1 : 2 * Real.pi * (p 1 / (2 * Real.pi)) = p 1 := mul_div_cancel₀ _ h2pi
  rw [hp0, hp1, ← EuclideanGeometry.planarMeasurableEquiv_apply p,
    ← planarMeasurableEquiv_chirikovMap, EuclideanGeometry.planarMeasurableEquiv_apply]

/-- Iterated semiconjugacy between `chirikovIter k n` and `Dynamics.standardMapTorus k`. -/
theorem chirikovTorusProj_chirikovIter (k : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusProj (chirikovIter k n p) =
      (Dynamics.standardMapTorus k)^[n] (chirikovTorusProj p) := by
  induction n generalizing p with
  | zero => simp [chirikovIter_def]
  | succ m ih =>
    rw [chirikovIter_def, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← chirikovIter_def, ih, chirikovTorusProj_chirikovMap]

/-- Conjugacy on the torus: lifting `x : UnitAddCircle × UnitAddCircle` via `chirikovTorusSection`,
applying `chirikovMap k`, and projecting recovers `Dynamics.standardMapTorus k x`. -/
theorem chirikovTorusProj_chirikovTorusSection_map (k : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    chirikovTorusProj (chirikovMap k (chirikovTorusSection x)) =
      Dynamics.standardMapTorus k x := by
  rw [chirikovTorusProj_chirikovMap, chirikovTorusProj_chirikovTorusSection]

/-- `chirikovTorusProj` semiconjugates the `(mod 2π)` map `chirikovTorusMod k` with
`Dynamics.standardMapTorus k`. -/
theorem chirikovTorusProj_chirikovTorusMod (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusProj (chirikovTorusMod k p) =
      Dynamics.standardMapTorus k (chirikovTorusProj p) := by
  rw [chirikovTorusMod_def, chirikovTorusProj_chirikovTorusSection, chirikovTorusProj_chirikovMap]

/-- Under the fundamental-domain section `chirikovTorusSection`, `Dynamics.standardMapTorus k`
equals `chirikovTorusMod k`. -/
theorem chirikovTorusSection_standardMapTorus (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovTorusSection (Dynamics.standardMapTorus k (chirikovTorusProj p)) =
      chirikovTorusMod k p := by
  rw [← chirikovTorusProj_chirikovMap, ← chirikovTorusMod_def]

/-- Torus Haar/Lebesgue measure preservation of `Dynamics.standardMapTorus k` on
`UnitAddCircle × UnitAddCircle`. -/
theorem measurePreserving_standardMapTorus_chirikov (k : ℝ) :
    MeasureTheory.MeasurePreserving (Dynamics.standardMapTorus k)
      MeasureTheory.volume MeasureTheory.volume :=
  Dynamics.measurePreserving_standardMapTorus k

/-- Torus `(2π, 2π)`-equivariance of one step of the Chirikov standard map lift. -/
theorem chirikovMap_add_two_pi_int (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovMap k (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      chirikovMap k p + planarPoint (2 * Real.pi * (m + n)) (2 * Real.pi * n) := by
  have hsin : Real.sin (p 0 + 2 * Real.pi * m) = Real.sin (p 0) := by
    rw [show p 0 + 2 * Real.pi * m = p 0 + m * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  apply planar_ext
  · simp [hsin]; ring
  · simp [hsin]; ring

/-- Torus `(2π, 2π)`-equivariance of the `j`-fold iterate `chirikovIter k j`. -/
theorem chirikovIter_add_two_pi_int (k : ℝ) (j : ℕ) (m n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    chirikovIter k j (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      chirikovIter k j p + planarPoint (2 * Real.pi * (m + j * n)) (2 * Real.pi * n) := by
  induction j with
  | zero => simp [chirikovIter_def]
  | succ r ih =>
    rw [chirikovIter_def, Function.iterate_succ_apply', ← chirikovIter_def, ih]
    have hstep := chirikovMap_add_two_pi_int k (m + (r : ℤ) * n) n (chirikovIter k r p)
    have hrw : planarPoint (2 * Real.pi * (m + (r : ℤ) * n : ℤ)) (2 * Real.pi * n) =
        planarPoint (2 * Real.pi * (m + (r : ℕ) * n)) (2 * Real.pi * n) := by
      push_cast; rfl
    rw [hrw] at hstep
    rw [hstep, chirikovIter_def, Function.iterate_succ_apply', ← chirikovIter_def]
    congr 1; apply planar_ext
    · simp; ring
    · simp

/-- `(2π, 2π)`-periodicity of `fderiv ℝ (chirikovIter k j)` on `ℝ²`. -/
theorem periodic_fderiv_chirikovIter (k : ℝ) (j : ℕ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (chirikovIter k j) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      fderiv ℝ (chirikovIter k j) p := by
  let a : P2 := planarPoint (2 * Real.pi * m) (2 * Real.pi * n)
  let b : P2 := planarPoint (2 * Real.pi * (m + j * n)) (2 * Real.pi * n)
  have hdiff1 : DifferentiableAt ℝ (chirikovIter k j) (p + a) :=
    ((contDiff_chirikovIter k j).differentiable (by decide)).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (chirikovIter k j) p :=
    ((contDiff_chirikovIter k j).differentiable (by decide)).differentiableAt
  have hL : HasFDerivAt (fun q : P2 ↦ chirikovIter k j (q + a))
      (fderiv ℝ (chirikovIter k j) (p + a)) p := by
    have hcomp := hdiff1.hasFDerivAt.comp p ((hasFDerivAt_id p).add_const a)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hcomp
  have hR : HasFDerivAt (fun q : P2 ↦ chirikovIter k j q + b)
      (fderiv ℝ (chirikovIter k j) p) p :=
    hdiff2.hasFDerivAt.add_const b
  have heq : (fun q : P2 ↦ chirikovIter k j (q + a)) = (fun q : P2 ↦ chirikovIter k j q + b) :=
    funext (chirikovIter_add_two_pi_int k j m n)
  rw [heq] at hL
  exact hL.unique hR

/-- `(2π, 2π)`-periodicity of `fderiv ℝ (chirikovMap k)` on `ℝ²`. -/
theorem periodic_fderiv_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      fderiv ℝ (chirikovMap k) p := by
  simpa only [chirikovIter_def, Function.iterate_one] using periodic_fderiv_chirikovIter k 1 m n p
/-- `(2π, 2π)`-periodicity of `partialUx (chirikovMap k)` on `ℝ²`. -/
theorem periodic_partialUx_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUx (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      partialUx (chirikovMap k) p := by simp only [partialUx_def, periodic_fderiv_chirikovMap]
/-- `(2π, 2π)`-periodicity of `partialUy (chirikovMap k)` on `ℝ²`. -/
theorem periodic_partialUy_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialUy (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      partialUy (chirikovMap k) p := by simp only [partialUy_def, periodic_fderiv_chirikovMap]
/-- `(2π, 2π)`-periodicity of `partialVx (chirikovMap k)` on `ℝ²`. -/
theorem periodic_partialVx_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialVx (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      partialVx (chirikovMap k) p := by simp only [partialVx_def, periodic_fderiv_chirikovMap]
/-- `(2π, 2π)`-periodicity of `partialVy (chirikovMap k)` on `ℝ²`. -/
theorem periodic_partialVy_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialVy (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      partialVy (chirikovMap k) p := by simp only [partialVy_def, periodic_fderiv_chirikovMap]
/-- `(2π, 2π)`-periodicity of `stretchingPhi (chirikovMap k)` on `ℝ²`. -/
theorem periodic_stretchingPhi_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPhi (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      stretchingPhi (chirikovMap k) p := by
  simp only [stretchingPhi_def, periodic_partialUx_chirikovMap, periodic_partialUy_chirikovMap,
    periodic_partialVx_chirikovMap, periodic_partialVy_chirikovMap]
/-- `(2π, 2π)`-periodicity of `stretchingPsi (chirikovMap k)` on `ℝ²`. -/
theorem periodic_stretchingPsi_chirikovMap (k : ℝ) (m n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPsi (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      stretchingPsi (chirikovMap k) p := by
  simp only [stretchingPsi_def, periodic_partialUx_chirikovMap, periodic_partialUy_chirikovMap,
    periodic_partialVx_chirikovMap, periodic_partialVy_chirikovMap]
/-- `(2π, 2π)`-periodicity of `stretchingTraceHalf (chirikovMap k)` on `ℝ²`. -/
theorem periodic_stretchingTraceHalf_chirikovMap (k : ℝ) (m n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingTraceHalf (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      stretchingTraceHalf (chirikovMap k) p := by
  simp only [stretchingTraceHalf_def, periodic_partialUx_chirikovMap,
    periodic_partialUy_chirikovMap, periodic_partialVx_chirikovMap, periodic_partialVy_chirikovMap]
/-- `(2π, 2π)`-periodicity of `localStretching (chirikovMap k)` on `ℝ²`. -/
theorem periodic_localStretching_chirikovMap (k : ℝ) (m n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    localStretching (chirikovMap k) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) θ =
      localStretching (chirikovMap k) p θ := by
  simp only [localStretching_def, periodic_fderiv_chirikovMap]
/-- `(2π, 2π)`-periodicity of `stretchingPhi (chirikovIter k j)` on `ℝ²`. -/
theorem periodic_stretchingPhi_chirikovIter (k : ℝ) (j : ℕ) (m n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPhi (chirikovIter k j) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      stretchingPhi (chirikovIter k j) p := by
  simp only [stretchingPhi_def, partialUx_def, partialUy_def, partialVx_def, partialVy_def,
    periodic_fderiv_chirikovIter]
/-- `(2π, 2π)`-periodicity of `stretchingPsi (chirikovIter k j)` on `ℝ²`. -/
theorem periodic_stretchingPsi_chirikovIter (k : ℝ) (j : ℕ) (m n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPsi (chirikovIter k j) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) =
      stretchingPsi (chirikovIter k j) p := by
  simp only [stretchingPsi_def, partialUx_def, partialUy_def, partialVx_def, partialVy_def,
    periodic_fderiv_chirikovIter]
/-- `(2π, 2π)`-periodicity of `localStretching (chirikovIter k j)` on `ℝ²`. -/
theorem periodic_localStretching_chirikovIter (k : ℝ) (j : ℕ) (m n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    localStretching (chirikovIter k j) (p + planarPoint (2 * Real.pi * m) (2 * Real.pi * n)) θ =
      localStretching (chirikovIter k j) p θ := by
  simp only [localStretching_def, periodic_fderiv_chirikovIter]

/-- `chirikovDomain` is bounded in `ℝ²`. -/
theorem isBounded_chirikovDomain :
    Bornology.IsBounded (chirikovDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : P2)).2 ⟨4 * Real.pi, fun p hp ↦ ?_⟩
  rcases (mem_chirikovDomain_iff p).mp hp with ⟨⟨hx0, hx2⟩, ⟨hy0, hy2⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]; have hpi := Real.pi_pos
  have hsq : ‖p‖ ^ 2 ≤ (4 * Real.pi) ^ 2 := by
    rw [← dist_zero_right, dist_sq_eq]; simp only [PiLp.zero_apply, sub_zero]; nlinarith
  nlinarith [norm_nonneg p]
/-- The midpoint `(π, π)` lies in `chirikovDomain`. -/
theorem planarPoint_pi_pi_mem_chirikovDomain :
    planarPoint Real.pi Real.pi ∈ chirikovDomain := by
  rw [mem_chirikovDomain_iff, planarPoint_apply_zero, planarPoint_apply_one]
  exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩
private lemma chirikovMap_two_pi_pi :
    chirikovMap 2 (planarPoint Real.pi Real.pi) = planarPoint (2 * Real.pi) Real.pi := by
  apply planar_ext <;> simp [Real.sin_pi]; ring
private lemma chirikovIter_two_two_pi_pi :
    chirikovIter 2 2 (planarPoint Real.pi Real.pi) = planarPoint (3 * Real.pi) Real.pi := by
  rw [chirikovIter_def, Function.iterate_succ_apply', Function.iterate_one, chirikovMap_two_pi_pi]
  apply planar_ext <;> simp [Real.sin_two_pi]; ring
private lemma partials_chirikovIter_two_two_pi_pi :
    partialUx (chirikovIter 2 2) (planarPoint Real.pi Real.pi) = -5 ∧
      partialUy (chirikovIter 2 2) (planarPoint Real.pi Real.pi) = 4 ∧
      partialVx (chirikovIter 2 2) (planarPoint Real.pi Real.pi) = -4 ∧
      partialVy (chirikovIter 2 2) (planarPoint Real.pi Real.pi) = 3 := by
  rw [show chirikovIter 2 2 = chirikovMap 2 ∘ chirikovMap 2 by
    ext q i; simp [chirikovIter_def, Function.iterate_succ_apply']]
  have hdiff : ∀ q : P2, DifferentiableAt ℝ (chirikovMap 2) q :=
    fun q ↦ ((contDiff_chirikovMap 2).differentiable (by decide)).differentiableAt
  rcases fderiv_comp_partials (hdiff (chirikovMap 2 (planarPoint Real.pi Real.pi)))
    (hdiff (planarPoint Real.pi Real.pi)) with ⟨hux, huy, hvx, hvy⟩
  simp only [chirikovMap_two_pi_pi, partialUx_chirikovMap, partialUy_chirikovMap,
    partialVx_chirikovMap, partialVy_chirikovMap, planarPoint_apply_zero, Real.cos_pi,
    Real.cos_two_pi] at hux huy hvx hvy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma partials_chirikovIter_two_four_pi_pi :
    partialUx (chirikovIter 2 4) (planarPoint Real.pi Real.pi) = 9 ∧
      partialUy (chirikovIter 2 4) (planarPoint Real.pi Real.pi) = -8 ∧
      partialVx (chirikovIter 2 4) (planarPoint Real.pi Real.pi) = 8 ∧
      partialVy (chirikovIter 2 4) (planarPoint Real.pi Real.pi) = -7 := by
  rw [show chirikovIter 2 4 = chirikovIter 2 2 ∘ chirikovIter 2 2 by
    ext q i; simp [chirikovIter_def, Function.iterate_succ_apply']]
  have hdiff : ∀ q : P2, DifferentiableAt ℝ (chirikovIter 2 2) q :=
    fun q ↦ ((contDiff_chirikovIter 2 2).differentiable (by decide)).differentiableAt
  rcases fderiv_comp_partials (hdiff (chirikovIter 2 2 (planarPoint Real.pi Real.pi)))
    (hdiff (planarPoint Real.pi Real.pi)) with ⟨hux, huy, hvx, hvy⟩
  have hper : fderiv ℝ (chirikovIter 2 2) (planarPoint (3 * Real.pi) Real.pi) =
      fderiv ℝ (chirikovIter 2 2) (planarPoint Real.pi Real.pi) := by
    rw [show planarPoint (3 * Real.pi) Real.pi = planarPoint Real.pi Real.pi +
        planarPoint (2 * Real.pi * (1 : ℤ)) (2 * Real.pi * (0 : ℤ)) by
      apply planar_ext <;> [ (simp; ring); simp ]]
    exact periodic_fderiv_chirikovIter 2 2 1 0 (planarPoint Real.pi Real.pi)
  have hp2 : partialUx (chirikovIter 2 2) (chirikovIter 2 2 (planarPoint Real.pi Real.pi)) = -5 ∧
      partialUy (chirikovIter 2 2) (chirikovIter 2 2 (planarPoint Real.pi Real.pi)) = 4 ∧
      partialVx (chirikovIter 2 2) (chirikovIter 2 2 (planarPoint Real.pi Real.pi)) = -4 ∧
      partialVy (chirikovIter 2 2) (chirikovIter 2 2 (planarPoint Real.pi Real.pi)) = 3 := by
    rw [chirikovIter_two_two_pi_pi]
    simp only [partialUx_def, partialUy_def, partialVx_def, partialVy_def, hper]
    simpa only [partialUx_def, partialUy_def, partialVx_def, partialVy_def] using
      partials_chirikovIter_two_two_pi_pi
  rcases partials_chirikovIter_two_two_pi_pi with ⟨a, b, c, d⟩
  rcases hp2 with ⟨a', b', c', d'⟩
  rw [a', b', a, c] at hux; rw [a', b', b, d] at huy
  rw [c', d', a, c] at hvx; rw [c', d', b, d] at hvy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Non-emptiness of `remainingSet chirikovDomain (chirikovMap 2)`. -/
theorem nonempty_remainingSet_chirikovMap_two :
    (remainingSet chirikovDomain (chirikovMap 2)).Nonempty := by
  refine ⟨planarPoint Real.pi Real.pi, (mem_remainingSet_iff _ _ _).mpr
    ⟨planarPoint_pi_pi_mem_chirikovDomain, Or.inr ?_⟩⟩
  simp [stretchingPsi_def, Real.cos_pi]; norm_num
/-- Non-emptiness of `remainingSet chirikovDomain (chirikovIter 2 2)`. -/
theorem nonempty_remainingSet_chirikovIter_two_two :
    (remainingSet chirikovDomain (chirikovIter 2 2)).Nonempty := by
  rcases partials_chirikovIter_two_two_pi_pi with ⟨hux, huy, hvx, hvy⟩
  refine ⟨planarPoint Real.pi Real.pi, (mem_remainingSet_iff _ _ _).mpr
    ⟨planarPoint_pi_pi_mem_chirikovDomain, Or.inr ?_⟩⟩
  rw [stretchingPsi_def, hux, huy, hvx, hvy]; norm_num
/-- Non-emptiness of `remainingSet chirikovDomain (chirikovIter 2 4)` (Section 7.3 classical
parameters `k = 2`, `n = 4`). -/
theorem nonempty_remainingSet_chirikovClassical :
    (remainingSet chirikovDomain (chirikovIter 2 4)).Nonempty := by
  rcases partials_chirikovIter_two_four_pi_pi with ⟨hux, huy, hvx, hvy⟩
  refine ⟨planarPoint Real.pi Real.pi, (mem_remainingSet_iff _ _ _).mpr
    ⟨planarPoint_pi_pi_mem_chirikovDomain, Or.inr ?_⟩⟩
  rw [stretchingPsi_def, hux, huy, hvx, hvy]; norm_num

/-- Joint summary of non-degeneracy (`k = 2, n = 4` and `k = 2, n = 2`) and degenerate triple-point
singularity (`k = 1, n = 2`) for the Chirikov standard map together with smoothness, domain
invariance, and ODE satisfaction for the classical double-gyre flow. -/
theorem chirikov_and_doubleGyre_joint_summary :
    Bornology.IsBounded (chirikovDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiffOn ℝ 2 (chirikovIter 2 4) chirikovDomain ∧
      (remainingSet chirikovDomain (chirikovIter 2 4)).Nonempty ∧
      ContDiffOn ℝ 2 (chirikovIter 2 2) chirikovDomain ∧
      (remainingSet chirikovDomain (chirikovIter 2 2)).Nonempty ∧
      (remainingSet chirikovDomain (chirikovIter 1 2)).Nonempty ∧
      chirikovTriplePoint ∈ isotropicSet chirikovDomain (chirikovIter 1 2) ∧
      fderiv ℝ (stretchingPhi (chirikovIter 1 2)) chirikovTriplePoint = 0 ∧
      fderiv ℝ (stretchingPsi (chirikovIter 1 2)) chirikovTriplePoint ≠ 0 ∧
      Bornology.IsBounded (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiffOn ℝ 2 doubleGyreClassicalFlowMap doubleGyreDomain ∧
      (remainingSet doubleGyreDomain doubleGyreClassicalFlowMap).Nonempty ∧
      (∀ x₀ ∈ doubleGyreDomain, doubleGyreClassicalFlowMap x₀ ∈ doubleGyreDomain) :=
  ⟨isBounded_chirikovDomain,
    (contDiff_chirikovIter 2 4).contDiffOn,
    nonempty_remainingSet_chirikovClassical,
    (contDiff_chirikovIter 2 2).contDiffOn,
    nonempty_remainingSet_chirikovIter_two_two,
    nonempty_remainingSet_chirikovIter_one_two,
    chirikovTriplePoint_mem_isotropicSet,
    fderiv_stretchingPhi_chirikovTriplePoint,
    fderiv_stretchingPsi_chirikovTriplePoint_ne_zero,
    isBounded_doubleGyreDomain,
    contDiffOn_doubleGyreClassicalFlowMap,
    nonempty_remainingSet_doubleGyreClassicalFlowMap,
    fun _ hx₀ ↦ doubleGyreClassicalFlowMap_mem_doubleGyreDomain hx₀⟩

end ChirikovPeriodicLift

end Papers.arxiv_2101_10387

end
