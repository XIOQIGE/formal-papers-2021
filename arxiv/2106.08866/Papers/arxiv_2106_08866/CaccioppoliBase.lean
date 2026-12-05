module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.Solutions
public import Papers.arxiv_2106_08866.Capacity
public import Papers.arxiv_2106_08866.AlgebraicLemmas

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Global Weighted Gradients and Core Lipschitz Caccioppoli Estimates

This module constructs the global weighted gradient of `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`
functions and establishes the smooth-ramp regularization, mollification, and core Lipschitz
Caccioppoli testing step used to prove the capacity-based Caccioppoli inequalities of
`arXiv:2106.08866v1`.

## Main declarations

* `Papers.arxiv_2106_08866.wLqLocWeightedGrad`,
  `Papers.arxiv_2106_08866.wLqLocEnergyDensity`: global weighted gradient `a^{1/2} \nabla w`
  and energy density `\sum_{i,j} a_{ij} w_{x_i} w_{x_j}` for `w \in W^{L,q}_{\mathrm{loc}}`.
* `Papers.arxiv_2106_08866.wLqLocWeightedGrad_ae_eq`: almost-everywhere agreement of
  `wLqLocWeightedGrad` with local representatives on bounded preconnected nonempty open sets.
* `Papers.arxiv_2106_08866.integrableOn_wLqLocEnergyDensity`: local integrability of the
  weighted energy density on Euclidean balls.
* `Papers.arxiv_2106_08866.lipschitz_caccioppoli_step`: Caccioppoli energy-testing inequality
  for concentric locally Lipschitz capacity-admissible cutoffs.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 3 (Proofs of
  Theorems 1, 3, 5, 7, and 8).
-/

public section
noncomputable section
open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal InnerProductSpace MatrixOrder NNReal Topology
namespace Papers.arxiv_2106_08866

/-! ### Global weighted gradient and energy density -/

private abbrev B0 {n : ℕ} (r : ℝ) : Set (E n) := ball (0 : E n) r
private abbrev C0 {n : ℕ} (r : ℝ) : Set (E n) := closedBall (0 : E n) r
private abbrev Ann {n : ℕ} (r R : ℝ) : Set (E n) := ball (0 : E n) R \ ball (0 : E n) r
private abbrev eS (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
private abbrev wgf := @weightedGradFun
private abbrev srp := @signedRpow
private abbrev rC := @Real.continuous_rpow_const
private abbrev r0 := @Real.rpow_nonneg
private abbrev nA := @Real.norm_of_nonneg
private abbrev eF := @Eventually.of_forall
private abbrev aW := @aestronglyMeasurable_weightedGradFun
private abbrev tC := @tendsto_const_nhds
private abbrev rM := @Real.rpow_mul
private abbrev m0 := @mul_nonneg
private abbrev mV {n : ℕ} (S : Set (E n)) : Measure (E n) := volume.restrict S
private abbrev rZ := @Real.rpow_zero
private abbrev rO := @Real.rpow_one
private abbrev rT := @Real.rpow_two
private abbrev asm := @AEStronglyMeasurable
private abbrev cA := @IsCapAdmissible
private abbrev wG := @WLq.weightedGrad
private abbrev mrr := @mul_le_mul_of_nonneg_right
private abbrev mrl := @mul_le_mul_of_nonneg_left
private abbrev rpLE := @Real.rpow_le_rpow
private abbrev rpNP := @Real.rpow_le_rpow_of_nonpos
private abbrev sIe := @setIntegral_eq_integral_of_forall_compl_eq_zero
private abbrev tId := @tendsto_integral_of_dominated_convergence
private abbrev rnA := @Real.norm_eq_abs
private abbrev rmR := @Real.mul_rpow
private abbrev rzR := @Real.zero_rpow
private abbrev iCa := @integral_congr_ae
private abbrev sT := @Real.smoothTransition
private abbrev eSi {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℝ)
private abbrev cAM := @Continuous.comp_aestronglyMeasurable
private abbrev rLE1 := @Real.rpow_le_one
private abbrev rA := @Real.rpow_add
private abbrev inLe := @abs_real_inner_le_norm

private theorem rCt {s x : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ ↦ t ^ s) (𝓝 x) (𝓝 (x ^ s)) :=
  (rC hs).continuousAt.tendsto

private theorem nMt {α β : Type*} [TopologicalSpace α] [Zero β] {f : α → β} {x : α}
    (h : x ∉ tsupport f) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 h

private theorem eP (m : ℕ) : 0 < eS m := by positivity

private theorem eT : Tendsto eS atTop (𝓝 0) :=
  tC.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tC)

private theorem aM {n : ℕ} (r R : ℝ) : MeasurableSet (Ann (n := n) r R) :=
  measurableSet_ball.diff measurableSet_ball

private theorem cp0 {n : ℕ} {D G : Set (E n)} {φ : E n → ℝ} (hφ : cA D G φ) (x : E n)
    (s : ℝ) : 0 ≤ (φ x) ^ s :=
  r0 (hφ.nonneg x) _

private theorem nr0 {E F : Type*} [NormedAddCommGroup F] (f : E → F) (p : ℝ) (x : E) :
    0 ≤ ‖f x‖ ^ p :=
  r0 (norm_nonneg _) _

private def ballOpen {n : ℕ} (k : ℕ) : Opens (E n) := ⟨B0 (k + 1 : ℝ), isOpen_ball⟩

private theorem bOP {n : ℕ} (k : ℕ) :
    IsPreconnected ((ballOpen (n := n) k : Opens (E n)) : Set (E n)) ∧
    Bornology.IsBounded ((ballOpen (n := n) k : Opens (E n)) : Set (E n)) ∧
    ((ballOpen (n := n) k : Opens (E n)) : Set (E n)).Nonempty :=
  ⟨(convex_ball 0 _).isPreconnected, isBounded_ball, ⟨0, mem_ball_self (by positivity)⟩⟩

private def lRB {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) (k : ℕ) :
    WLq a ha q (ballOpen k) :=
  w.localRep (ballOpen k) (bOP k).1 (bOP k).2.1 (bOP k).2.2

/-- Global almost-everywhere representative of the weighted gradient `a(x)^{1/2} \nabla w(x)` for
`w \in W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
def wLqLocWeightedGrad {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) (x : E n) : E n :=
  (wG (lRB w (Nat.floor ‖x‖)) : E n → E n) x

private abbrev wgd := @wLqLocWeightedGrad

/-- On any bounded preconnected nonempty open set `Q`, `wLqLocWeightedGrad w` agrees almost
everywhere with the weighted gradient of the local representative `w.localRep Q`. -/
theorem wLqLocWeightedGrad_ae_eq {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) {Q : Opens (E n)}
    (hc : IsPreconnected (Q : Set (E n))) (hb : Bornology.IsBounded (Q : Set (E n)))
    (hn : (Q : Set (E n)).Nonempty) :
    wLqLocWeightedGrad w =ᵐ[volume.restrict (Q : Set (E n))]
      (WLq.weightedGrad (w.localRep Q hc hb hn) : E n → E n) := by
  obtain ⟨R, hQR⟩ := hb.subset_ball (0 : E n); let M : ℕ := Nat.ceil (max R 0)
  have hQM : Q ≤ ballOpen M := fun x hx ↦ show dist x 0 < (M : ℝ) + 1 by
    linarith [show dist x 0 < R from hQR hx, (le_max_left R 0).trans (Nat.le_ceil (max R 0))]
  have hmono {k m : ℕ} (hkm : k ≤ m) : ballOpen (n := n) k ≤ ballOpen m :=
    ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hkm 1)
  rw [EventuallyEq, ae_restrict_iff' Q.isOpen.measurableSet]
  refine measure_mono_null (t := ⋃ k : ℕ, {x : E n | x ∈ (Q : Set (E n)) ∧
      Nat.floor ‖x‖ = k ∧ wgd w x ≠ (wG (w.localRep Q hc hb hn) : E n → E n) x})
    (fun x hx ↦ mem_iUnion.2 ⟨Nat.floor ‖x‖,
      by change ¬(x ∈ (Q : Set (E n)) → _) at hx; rw [not_imp] at hx; exact ⟨hx.1, rfl, hx.2⟩⟩)
    (measure_iUnion_null fun k ↦ ?_)
  have hkB := hmono (le_max_left k M); have hQB := hQM.trans (hmono (le_max_right k M))
  have h1 := WLq.weightedGrad_restrict_ae hkB (lRB w (max k M))
  have h2 := WLq.weightedGrad_restrict_ae hQB (lRB w (max k M))
  rw [lRB, w.restrict_eq hkB (bOP k).1 (bOP k).2.1 (bOP k).2.2 _ _ _, ← lRB, EventuallyEq,
    ae_restrict_iff' (ballOpen (n := n) k).isOpen.measurableSet] at h1
  rw [lRB, w.restrict_eq hQB hc hb hn _ _ _, ← lRB, EventuallyEq,
    ae_restrict_iff' Q.isOpen.measurableSet] at h2
  refine measure_mono_null (t := {x : E n | ¬(x ∈ (ballOpen (n := n) k : Set (E n)) →
      (wG (lRB w k) : E n → E n) x = (wG (lRB w (max k M)) : E n → E n) x)} ∪ {x : E n |
      ¬(x ∈ (Q : Set (E n)) → (wG (w.localRep Q hc hb hn) : E n → E n) x =
      (wG (lRB w (max k M)) : E n → E n) x)}) (fun x ⟨hxQ, hfk, hne⟩ ↦ ?_)
    (measure_union_null (ae_iff.1 h1) (ae_iff.1 h2))
  by_cases h1x : (wG (lRB w k) : E n → E n) x = (wG (lRB w (max k M)) : E n → E n) x
  · exact Or.inr fun h2x ↦ hne (by
      rw [show wgd w x = (wG (lRB w k) : E n → E n) x from hfk ▸ rfl, h1x, h2x hxQ])
  · exact Or.inl fun h1x' ↦ h1x (h1x' (hfk ▸ (by
      change dist x 0 < (Nat.floor ‖x‖ : ℝ) + 1; rw [dist_zero_right]
      exact Nat.lt_floor_add_one _ : x ∈ ((ballOpen (Nat.floor ‖x‖) : Opens (E n)) : Set (E n)))))

/-- Global energy density `\|a(x)^{1/2} \nabla w(x)\|^2` of `w \in W^{L,q}_{\mathrm{loc}}`. -/
@[expose] def wLqLocEnergyDensity {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) (x : E n) : ℝ :=
  ‖wLqLocWeightedGrad w x‖ ^ 2

private abbrev wed := @wLqLocEnergyDensity

/-- Definitional equality unfolding `wLqLocEnergyDensity`. -/
theorem wLqLocEnergyDensity_def {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) (x : E n) :
    wLqLocEnergyDensity w x = ‖wLqLocWeightedGrad w x‖ ^ 2 := rfl

private abbrev wedD := @wLqLocEnergyDensity_def

/-- Nonnegativity of `wLqLocEnergyDensity`. -/
theorem wLqLocEnergyDensity_nonneg {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) (x : E n) :
    0 ≤ wLqLocEnergyDensity w x := sq_nonneg _

private abbrev wed0 := @wLqLocEnergyDensity_nonneg

private theorem asm_piecewise {n : ℕ} {F : Type*} [NormedAddCommGroup F] {f : E n → F}
    {g : ℕ → E n → F} (hg_sm : ∀ k : ℕ, StronglyMeasurable (g k))
    (hf_ae : f =ᵐ[volume] fun x ↦ g (Nat.floor ‖x‖) x) : asm f volume :=
  (stronglyMeasurable_of_tendsto atTop (fun N ↦ Finset.stronglyMeasurable_sum (Finset.range N)
    fun k _ ↦ (hg_sm k).indicator ((measurableSet_Ico :
      MeasurableSet (Ico (k : ℝ) ((k : ℝ) + 1))).preimage continuous_norm.measurable))
    (tendsto_pi_nhds.2 fun x ↦ tC.congr' (eventually_atTop.2 ⟨Nat.floor ‖x‖ + 1, fun N _ ↦ by
      simp only [Finset.sum_apply]; rw [Finset.sum_eq_single (Nat.floor ‖x‖)]
      · exact (indicator_of_mem (show x ∈ norm ⁻¹' Ico (Nat.floor ‖x‖ : ℝ)
          ((Nat.floor ‖x‖ : ℝ) + 1)
          from ⟨Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one ‖x‖⟩) (g _)).symm
      · exact fun k _ hk ↦ indicator_of_notMem
          (fun hxk ↦ hk ((Nat.floor_eq_iff (norm_nonneg x)).2 hxk).symm) _
      · exact fun hnot ↦ absurd (Finset.mem_range.2 (by omega)) hnot⟩))
    ).aestronglyMeasurable.congr hf_ae.symm

/-- Strong measurability of `wLqLocWeightedGrad w`. -/
theorem aestronglyMeasurable_wLqLocWeightedGrad {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) :
    AEStronglyMeasurable (wLqLocWeightedGrad w) volume :=
  asm_piecewise (g := fun k ↦ (wG (lRB w k))) (fun _ ↦ Lp.stronglyMeasurable _) (eF fun _ ↦ rfl)

private abbrev asmW := @aestronglyMeasurable_wLqLocWeightedGrad

/-- `wLqLocEnergyDensity w` is integrable on every Euclidean ball `B(0, r)`. -/
theorem integrableOn_wLqLocEnergyDensity {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (w : WLqLoc a ha q) (r : ℝ) :
    IntegrableOn (wLqLocEnergyDensity w) (ball (0 : E n) r) volume := let k := Nat.ceil (max r 0)
  (by exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (wG (lRB w k))).aestronglyMeasurable).1
    (Lp.memLp _)).congr ((wLqLocWeightedGrad_ae_eq w (bOP k).1 (bOP k).2.1
      (bOP k).2.2).symm.mono fun x hx ↦ by dsimp only [wed]; rw [wedD, ← hx]; rfl) :
    IntegrableOn (wed w) (ballOpen (n := n) k : Set (E n)) volume).mono_set
    (ball_subset_ball (by linarith [le_max_left r 0, Nat.le_ceil (max r 0)]))

private abbrev intED := @integrableOn_wLqLocEnergyDensity

/-! ### Smooth 1D regularization ramp `smoothPosShift` -/

private def sps (ε t : ℝ) : ℝ := ε + ∫ s in (0 : ℝ)..t, sT (1 + 2 * s / ε)

private theorem sT_cont (ε : ℝ) : Continuous (fun s : ℝ ↦ sT (1 + 2 * s / ε)) :=
  Real.smoothTransition.continuous.comp
    (continuous_const.add ((continuous_const.mul continuous_id).div_const ε))

private theorem sps_hd (ε t : ℝ) : HasDerivAt (sps ε) (sT (1 + 2 * t / ε)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ε + ∫ s in (0 : ℝ)..x, sT (1 + 2 * s / ε))
      (0 + sT (1 + 2 * t / ε)) t :=
    (hasDerivAt_const t ε).add ((sT_cont ε).integral_hasStrictDerivAt 0 t).hasDerivAt
  rwa [zero_add] at h1

private theorem sps_deriv (ε t : ℝ) : deriv (sps ε) t = sT (1 + 2 * t / ε) := (sps_hd ε t).deriv

private theorem sps_cd (ε : ℝ) : ContDiff ℝ ∞ (sps ε) :=
  contDiff_infty_iff_deriv.2 ⟨fun t ↦ (sps_hd ε t).differentiableAt, by
    rw [funext (sps_deriv ε)]; exact Real.smoothTransition.contDiff.comp (contDiff_const.add
      ((contDiff_const.mul contDiff_id).div_const ε))⟩

private theorem sps_nn {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : sps ε t = t + ε := by
  rw [sps, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦
      Real.smoothTransition.one_of_one_le
        (by rw [uIcc_of_le ht] at hs; linarith [div_nonneg (m0 zero_le_two hs.1) hε.le]),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

private theorem le_sps {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ε / 2 ≤ sps ε t := by
  have hn : ε / 2 ≤ sps ε (-(ε / 2)) := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      ((sT_cont ε).intervalIntegrable (-(ε / 2)) 0) intervalIntegrable_const
      fun _ _ ↦ Real.smoothTransition.le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, zero_add] at hi
    rw [sps, intervalIntegral.integral_symm]; linarith
  rcases le_or_gt (-(ε / 2)) t with ht | ht
  · exact hn.trans (monotone_of_deriv_nonneg (fun s ↦ (sps_hd ε s).differentiableAt)
      (fun s ↦ by rw [sps_deriv]; exact Real.smoothTransition.nonneg _) ht)
  · have hz : ∫ s in (-(ε / 2))..t, sT (1 + 2 * s / ε) = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_ge ht.le] at hs
        have hd := div_le_div_of_nonneg_right (by linarith [hs.2] : 2 * s ≤ -ε) hε.le
        rw [neg_div, div_self hε.ne'] at hd
        exact Real.smoothTransition.zero_of_nonpos (by linarith)).trans
        intervalIntegral.integral_zero
    have ha := intervalIntegral.integral_add_adjacent_intervals ((sT_cont ε).intervalIntegrable
      (μ := volume) 0 (-(ε / 2))) ((sT_cont ε).intervalIntegrable (μ := volume) (-(ε / 2)) t)
    rw [hz, add_zero] at ha; simpa only [sps, ha] using hn

private theorem sps_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < sps ε t :=
  (half_pos hε).trans_le (le_sps hε t)

private theorem sps_rp_le {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : α ≤ 0) (t : ℝ) :
    (sps ε t) ^ α ≤ (ε / 2) ^ α := rpNP (half_pos hε) (le_sps hε t) hα

private theorem sps_rp_cont {ε : ℝ} (hε : 0 < ε) (α : ℝ) : Continuous (fun t ↦ (sps ε t) ^ α) :=
  (sps_cd ε).continuous.rpow_const fun t ↦ Or.inl (sps_pos hε t).ne'

private theorem sps_deriv_cont (ε : ℝ) : Continuous (deriv (sps ε)) := by
  rw [funext (sps_deriv ε)]; exact sT_cont ε

/-! ### Local measurability and integrability helpers -/

private abbrev Wpos {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) (x : E n) : ℝ :=
  max (u x - v x) 0

section
variable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ} {ha : IsNonnegEllipticCoeff a} {q : ℝ}

/-- Strong measurability of an element `u : WLqLoc a ha q` with respect to `volume`. -/
theorem aestronglyMeasurable_wLqLoc (u : WLqLoc a ha q) :
    AEStronglyMeasurable (u : E n → ℝ) volume := by
  let g : ℕ → E n → ℝ := fun k ↦ (WLq.val (lRB u k) : E n → ℝ)
  refine asm_piecewise (g := g) (fun _ ↦ Lp.stronglyMeasurable _) ?_; rw [EventuallyEq, ae_iff]
  refine measure_mono_null (t := ⋃ k : ℕ, {x : E n | x ∈ (ballOpen (n := n) k : Set (E n)) ∧
      (u : E n → ℝ) x ≠ g k x}) (fun x hx ↦ mem_iUnion.2 ⟨Nat.floor ‖x‖,
      by change dist x 0 < (Nat.floor ‖x‖ : ℝ) + 1
         rw [dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖, hx⟩) (measure_iUnion_null fun k ↦
    measure_mono_null (t := {x : E n | ¬(x ∈ (ballOpen (n := n) k : Set (E n)) →
      (u : E n → ℝ) x = g k x)}) (fun _ hx hm ↦ hx.2 (hm hx.1)) (ae_iff.1 ((ae_restrict_iff'
      (ballOpen (n := n) k).isOpen.measurableSet).1 (u.val_ae _ (bOP k).1 (bOP k).2.1
        (bOP k).2.2).symm)))

private abbrev asm_wLq := @aestronglyMeasurable_wLqLoc

private theorem wp0 (u v : WLqLoc a ha q) (x : E n) (α : ℝ) : 0 ≤ (Wpos u v x) ^ α :=
  r0 (le_max_right _ _) _

/-- Strong measurability of `x ↦ max (u x - v x) 0`. -/
theorem aestronglyMeasurable_posDiff (u v : WLqLoc a ha q) :
    AEStronglyMeasurable (fun x : E n ↦ max (u x - v x) 0) volume :=
  ((asm_wLq u).sub (asm_wLq v)).sup aestronglyMeasurable_const

private abbrev asm_Wpos := @aestronglyMeasurable_posDiff

/-- Strong measurability of `x ↦ (max (u x - v x) 0 + ε) ^ α`. -/
theorem aestronglyMeasurable_posDiff_add_rpow (u v : WLqLoc a ha q) (ε α : ℝ) :
    AEStronglyMeasurable (fun x : E n ↦ (max (u x - v x) 0 + ε) ^ α) volume :=
  ((asm_Wpos u v).add aestronglyMeasurable_const).aemeasurable.pow_const α |>.aestronglyMeasurable

private abbrev asm_ps := @aestronglyMeasurable_posDiff_add_rpow

/-- Strong measurability of `x ↦ signedRpow q (u x) - signedRpow q (v x)`. -/
theorem aestronglyMeasurable_signedRpow_sub (hq : 0 < q) (u v : WLqLoc a ha q) :
    AEStronglyMeasurable (fun x : E n ↦ signedRpow q (u x) - signedRpow q (v x)) volume :=
  (cAM (continuous_signedRpow hq) (asm_wLq u)).sub (cAM (continuous_signedRpow hq) (asm_wLq v))

private abbrev asm_sr := @aestronglyMeasurable_signedRpow_sub

private theorem ps_pos (u v : WLqLoc a ha q) {ε : ℝ} (hε : 0 < ε) (x : E n) :
    0 < Wpos u v x + ε := by linarith [le_max_right (u x - v x) 0]

private theorem ps0 (u v : WLqLoc a ha q) {ε : ℝ} (hε : 0 < ε) (x : E n) (α : ℝ) :
    0 ≤ (Wpos u v x + ε) ^ α := r0 (ps_pos u v hε x).le _

private theorem ps_rpow_le (u v : WLqLoc a ha q) {ε α : ℝ} (hε : 0 < ε) (hα : α ≤ 0) (x : E n) :
    (Wpos u v x + ε) ^ α ≤ ε ^ α := rpNP hε (by linarith [le_max_right (u x - v x) 0]) hα

private theorem int_abs_rpow_le_qHat (u : WLqLoc a ha q) {α : ℝ} (hα0 : 0 ≤ α)
    (hαq : α ≤ max 1 q) (r : ℝ) : IntegrableOn (fun x ↦ |u x| ^ α) (B0 r) volume := by
  let k : ℕ := Nat.ceil (max r 0); let B := ballOpen (n := n) k
  have hu_mem : MemLp (u : E n → ℝ) (qHatENN q) (mV (B : Set (E n))) :=
    (Lp.memLp (WLq.val (lRB u k))).ae_eq (u.val_ae B (bOP k).1 (bOP k).2.1 (bOP k).2.2)
  have hqhat_int : Integrable (fun x ↦ |u x| ^ max 1 q) (mV (B : Set (E n))) := by
    simpa only [rnA, toReal_qHatENN, qHat_def] using
      hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 (qHat_pos q)).ne' (qHatENN_ne_top q)
  have hfin : Fact (volume (B : Set (E n)) < ⊤) := ⟨(bOP k).2.1.measure_lt_top⟩
  exact IntegrableOn.mono_set ((Integrable.add (integrable_const (1 : ℝ)) hqhat_int).mono'
    (cAM (continuous_abs.rpow_const fun _ ↦ Or.inr hα0) hu_mem.aestronglyMeasurable)
    (eF fun x ↦ by
      rw [nA (r0 (abs_nonneg _) _), Pi.add_apply]; rcases le_or_gt |u x| 1 with hx1 | hx1
      · exact (rLE1 (abs_nonneg _) hx1 hα0).trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hαq).trans (le_add_of_nonneg_left
          zero_le_one))) (ball_subset_ball (by linarith [le_max_left r 0, Nat.le_ceil (max r 0)]))

private theorem int_srp_sub (hq : 0 < q) (u v : WLqLoc a ha q) (r : ℝ) :
    IntegrableOn (fun x ↦ srp q (u x) - srp q (v x)) (B0 r) volume :=
  let hint (w : WLqLoc a ha q) : IntegrableOn (fun x ↦ srp q (w x)) (B0 r) volume :=
    (int_abs_rpow_le_qHat w hq.le (le_max_right 1 q) r).mono' (cAM (continuous_signedRpow hq)
      (asm_wLq w).restrict) (eF fun x ↦ by rw [rnA, abs_signedRpow hq.ne'])
  (hint u).sub (hint v)
end

section
variable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}

private theorem norm_wgf_le_of_coord {ψ : E n → ℝ} {x : E n} {M D : ℝ}
    (hM : ∀ i j : Fin n, |sqrtCoeff a x i j| ≤ M)
    (hD : ∀ j : Fin n, |fderiv ℝ ψ x (eSi j)| ≤ D) :
    ‖wgf a ψ x‖ ≤ (Fintype.card (Fin n) : ℝ) ^ 2 * max M 0 * max D 0 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [weightedGradFun_def, EuclideanSpace.norm_sq_eq, Matrix.toEuclideanCLM_apply_apply,
    rnA, sq_abs]
  have hrow (i : Fin n) : (∑ j : Fin n, sqrtCoeff a x i j * gradVec ψ x j) ^ 2 ≤
      ((Fintype.card (Fin n) : ℝ) * max M 0 * max D 0) ^ 2 := by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |∑ j : Fin n, sqrtCoeff a x i j * gradVec ψ x j|
        ≤ ∑ j : Fin n, |sqrtCoeff a x i j * gradVec ψ x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, max M 0 * max D 0 := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, gradVec_apply]; exact mul_le_mul ((hM i j).trans (le_max_left _ _))
            ((hD j).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      _ = (Fintype.card (Fin n) : ℝ) * max M 0 * max D 0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hc : (Fintype.card (Fin n) : ℝ) ≤ (Fintype.card (Fin n) : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) (Fintype.card (Fin n))
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith [sq_nonneg ((Fintype.card (Fin n) : ℝ) * max M 0 * max D 0)]

/-- Hölder inequality for nonnegative real functions in `L^p` and `L^q`. -/
theorem holder_pair_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hfp : Integrable (fun x ↦ f x ^ p) μ)
    (hgq : Integrable (fun x ↦ g x ^ q) μ) : Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) := by
  have hconj := Real.holderConjugate_iff.2 ⟨hp, by simpa [one_div] using hpq⟩
  have hmk {h : α → ℝ} {r : ℝ} (hr : 0 < r) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
      (hhr : Integrable (fun x ↦ h x ^ r) μ) : MemLp h (ENNReal.ofReal r) μ :=
    (integrable_norm_rpow_iff ((cAM (rC (by positivity : 0 ≤ 1 / r))
        hhr.aestronglyMeasurable).congr (hh0.mono fun x hx ↦ by
          dsimp only; rw [← rM hx, mul_one_div_cancel hr.ne', rO]))
        (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top).1 (by
      simpa only [ENNReal.toReal_ofReal hr.le] using
        hhr.congr (hh0.mono fun x hx ↦ by rw [nA hx]))
  have hfp' := hmk hconj.pos hf0 hfp; have hgq' := hmk hconj.symm.pos hg0 hgq
  have _ : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hconj.pos, ← ENNReal.ofReal_inv_of_pos hconj.symm.pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hconj.inv_add_inv_eq_one,
      ENNReal.ofReal_one, inv_one]⟩
  exact ⟨hfp'.integrable_mul hgq', integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf0 hg0 hfp' hgq'⟩

/-- Local integrability on balls of `wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ α`
when `α ≤ 0`. -/
theorem integrableOn_energyDensity_mul_shift {ha : IsNonnegEllipticCoeff a} {q : ℝ}
    (u v : WLqLoc a ha q) {ε α : ℝ} (hε : 0 < ε) (hα : α ≤ 0) (r : ℝ) :
    IntegrableOn
      (fun x ↦ wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ α)
      (ball (0 : E n) r) volume :=
  ((intED (u - v) r).const_mul (ε ^ α)).mono' (((asmW (u - v)).norm.pow 2).mul
    (asm_ps u v ε α)).restrict (eF fun x ↦ by
      rw [norm_mul, nA (ps0 u v hε x _), mul_comm, wedD, nA (sq_nonneg _)]
      exact mrr (ps_rpow_le u v hε hα x) (sq_nonneg _))

private abbrev int_wed_ps := @integrableOn_energyDensity_mul_shift

/-- Local integrability on balls of `(signedRpow q (u x) - signedRpow q (v x)) * (w + ε) ^ α`
when `q > 0` and `α ≤ 0`. -/
theorem integrableOn_signedRpow_sub_mul_shift {ha : IsNonnegEllipticCoeff a} {q : ℝ} (hq : 0 < q)
    (u v : WLqLoc a ha q) {ε α : ℝ} (hε : 0 < ε) (hα : α ≤ 0) (r : ℝ) :
    IntegrableOn
      (fun x ↦ (signedRpow q (u x) - signedRpow q (v x)) * (max (u x - v x) 0 + ε) ^ α)
      (ball (0 : E n) r) volume :=
  ((int_srp_sub hq u v r).norm.const_mul (ε ^ α)).mono' ((asm_sr hq u v).mul
    (asm_ps u v ε α)).restrict (eF fun x ↦ by
      rw [norm_mul, nA (ps0 u v hε x _), mul_comm]
      exact mrr (ps_rpow_le u v hε hα x) (norm_nonneg _))

private abbrev int_srp_ps := @integrableOn_signedRpow_sub_mul_shift

private theorem cap_lip {r R : ℝ} {φ : E n → ℝ} (hφ : cA (C0 r) (B0 R)ᶜ φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ ∧ tsupport φ ⊆ C0 (max R 0) := by
  let R' : ℝ := max R 0
  obtain ⟨K, hK⟩ := hφ.locLipschitz (C0 (R' + 1)) (isCompact_closedBall 0 (R' + 1))
  have hz (x : E n) (hx : x ∉ C0 R') : φ x = 0 := hφ.eq_zero_on_G x fun hxb ↦
    hx (ball_subset_closedBall (ball_subset_ball (le_max_left R 0) hxb))
  refine ⟨max K 1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    closure_minimal (fun x hx ↦ by by_contra h; exact hx (hz x h)) isClosed_closedBall⟩
  rcases lt_or_ge (dist x y) 1 with hxy1 | hxy1
  · by_cases hxR : x ∈ C0 R'
    · exact (hK.dist_le_mul x (closedBall_subset_closedBall (by linarith) hxR) y
        (by rw [mem_closedBall] at hxR ⊢; linarith [dist_triangle y x 0, dist_comm y x])).trans
        (mrr (by exact_mod_cast le_max_left K 1) dist_nonneg)
    · by_cases hyR : y ∈ C0 R'
      · exact (hK.dist_le_mul x (by rw [mem_closedBall] at hyR ⊢; linarith [dist_triangle x y 0])
          y (closedBall_subset_closedBall (by linarith) hyR)).trans
          (mrr (by exact_mod_cast le_max_left K 1) dist_nonneg)
      · simp [hz x hxR, hz y hyR]
  · exact (by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hφ.nonneg x, hφ.le_one y],
      by linarith [hφ.le_one x, hφ.nonneg y]⟩ : dist (φ x) (φ y) ≤ 1).trans ((one_mul
      _).symm.le.trans (mul_le_mul (by exact_mod_cast le_max_right K 1) hxy1 zero_le_one
        (by positivity)))

private theorem wgf_zero_ev (a : E n → Matrix (Fin n) (Fin n) ℝ) {f : E n → ℝ} {x : E n} {c : ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ c) : wgf a f x = 0 := by
  have hg : gradVec f x = 0 := by ext i; simp [gradVec_apply, hf.fderiv_eq]
  simp [weightedGradFun_def, hg]

/-- Smooth compactly supported mollification sequence for a concentric admissible cutoff. -/
theorem mollify_concentric_props (ha : IsNonnegEllipticCoeff a) {r R : ℝ} {φ : E n → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ φ) :
    ∃ (φseq : ℕ → E n → ℝ) (Cgrad : ℝ), 0 ≤ Cgrad ∧ (∀ m, ContDiff ℝ ∞ (φseq m)) ∧
      (∀ m, HasCompactSupport (φseq m)) ∧
      (∀ m, tsupport (φseq m) ⊆ ball (0 : E n) (max R 0 + 2)) ∧
      (∀ m x, 0 ≤ φseq m x ∧ φseq m x ≤ 1) ∧ TendstoUniformly φseq φ atTop ∧
      (∀ m x, ‖weightedGradFun a (φseq m) x‖ ≤ Cgrad) ∧
      (∀ᵐ x ∂volume, Tendsto (fun m ↦ weightedGradFun a (φseq m) x) atTop
        (𝓝 (weightedGradFun a φ x))) := by
  obtain ⟨K, hK, hts⟩ := cap_lip hφ; let R' : ℝ := max R 0
  let ρ : ℕ → ContDiffBump (0 : E n) := ContDiffBump.shrinking (c := (0 : E n)) one_pos
  let φseq : ℕ → E n → ℝ := fun m ↦ (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hρ0 := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E n)) one_pos
  have hts_seq (m : ℕ) : tsupport (φseq m) ⊆ B0 (R' + 2) := fun x hx ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ((ρ m).tsupport_normed_convolution_subset hx)
    rw [mem_closedBall_zero_iff, ContDiffBump.rOut_shrinking] at hu
    have hu1 : ‖u‖ ≤ 1 := hu.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    rw [mem_ball_zero_iff]; linarith [norm_add_le u v, mem_closedBall_zero_iff.1 (hts hv)]
  obtain ⟨Ma, hMa⟩ := locallyBounded_sqrtCoeff ha (C0 (R' + 2)) (isCompact_closedBall 0 (R' + 2))
  let Cgrad := (Fintype.card (Fin n) : ℝ) ^ 2 * max Ma 0 * max (K : ℝ) 0
  refine ⟨φseq, Cgrad, by positivity,
    fun m ↦ (ρ m).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ m).contDiff_normed hK.continuous.locallyIntegrable,
    fun m ↦ HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R' + 2))
      ((subset_tsupport _).trans ((hts_seq m).trans ball_subset_closedBall)),
    hts_seq, fun m x ↦ (ρ m).normed_convolution_mem_Icc hK.continuous.locallyIntegrable
      (fun y ↦ ⟨hφ.nonneg y, hφ.le_one y⟩) x,
    ContDiffBump.tendstoUniformly_normed_convolution hρ0 hK.uniformContinuous, fun m x ↦ by
      by_cases hx : x ∈ B0 (R' + 2)
      · refine norm_wgf_le_of_coord (hMa x (ball_subset_closedBall hx)) fun j ↦ ?_
        have hfd : |fderiv ℝ (φseq m) x (eSi j)| ≤ (K : ℝ) * ‖eSi j‖ := by
          simpa [rnA, φseq] using
            hK.norm_fderiv_normed_convolution_apply_le (μ := volume) (ρ m) x (eSi j)
        exact hfd.trans (mul_le_of_le_one_right (by positivity) (by simp [PiLp.norm_single]))
      · rw [show weightedGradFun a (φseq m) x = 0 from
            wgf_zero_ev a (nMt fun hm ↦ hx (hts_seq m hm)), norm_zero]; positivity, ?_⟩
  have hae_coord : ∀ᵐ x ∂volume, ∀ j : Fin n, Tendsto (fun m ↦ fderiv ℝ (φseq m) x (eSi j))
      atTop (𝓝 (fderiv ℝ φ x (eSi j))) := by
    rw [ae_all_iff]; intro j
    filter_upwards [hK.ae_tendsto_fderiv_normed_convolution_apply (μ := volume) hρ0
      (eF fun m ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos m).le) (eSi j),
      (by simpa using (hK.locallyLipschitz.locallyLipschitzOn (s := univ)
        ).ae_differentiableAt_of_mem (μ := volume) isOpen_univ :
        ∀ᵐ x ∂volume, DifferentiableAt ℝ φ x)] with x htx hdx
    rwa [hdx.lineDeriv_eq_fderiv] at htx
  filter_upwards [hae_coord] with x hx
  have h1 := ((PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).tendsto
    (WithLp.ofLp (gradVec φ x))).comp (tendsto_pi_nhds.2 hx); rw [WithLp.toLp_ofLp] at h1
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x)).continuous.tendsto _).comp h1

private theorem tendsto_sps_mul {Q : Set (E n)} {ε α C₂ : ℝ} (hε : 0 < ε) (hα : α ≤ 0)
    {g : ℕ → E n → ℝ} {w h M₁ : E n → ℝ} (hg : ∀ m, asm (g m) (mV Q))
    (h_ae : ∀ᵐ x ∂mV Q, Tendsto (fun m ↦ g m x) atTop (𝓝 (w x))) (hw0 : ∀ᵐ x ∂mV Q, 0 ≤ w x)
    (hM₁_int : Integrable M₁ (mV Q)) (hh_meas : asm h (mV Q)) (h_bd : ∀ x, 0 ≤ h x ∧ h x ≤ C₂) :
    Tendsto (fun m ↦ ∫ x in Q, M₁ x * (sps ε (g m x)) ^ α * h x) atTop
      (𝓝 (∫ x in Q, M₁ x * (max (w x) 0 + ε) ^ α * h x)) :=
  tId (fun x ↦ ((ε / 2) ^ α * C₂) * ‖M₁ x‖) (fun m ↦ (hM₁_int.aestronglyMeasurable.mul
      (cAM (sps_rp_cont hε α) (hg m))).mul hh_meas) (hM₁_int.norm.const_mul _)
    (fun m ↦ eF fun x ↦ by
      rw [mul_assoc, norm_mul, norm_mul, nA (r0 (sps_pos hε _).le _), nA (h_bd x).1,
        mul_comm ‖M₁ x‖]
      exact mrr (mul_le_mul (sps_rp_le hε hα _) (h_bd x).2 (h_bd x).1 (r0 (half_pos hε).le _))
        (norm_nonneg _)) (by
      filter_upwards [h_ae, hw0] with x hfx hx0; rw [max_eq_left hx0, ← sps_nn hε hx0]
      exact (tC.mul ((sps_rp_cont hε α).continuousAt.tendsto.comp hfx)).mul tC)

private theorem cacc_smooth_tau {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q : ℝ} (hq : 0 < q) {u v : WLqLoc a ha q}
    (hsol : IsEntireSolution a ha q u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u)
    {ν s ε τ : ℝ} (hν : 0 ≤ ν) (hs : 2 ≤ s) (hε : 0 < ε) (hτ : 0 < τ) {ψ : E n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcptψ : HasCompactSupport ψ) (hψb : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    ν * (∫ x, wed (u - v) x * (Wpos u v x + ε) ^ (-ν - 1) * ((ψ x + τ) ^ s - τ ^ s)) +
      ∫ x, (srp q (u x) - srp q (v x)) * (Wpos u v x + ε) ^ (-ν) * ((ψ x + τ) ^ s - τ ^ s) ≤
      s * ∫ x, ⟪wgd (u - v) x, wgf a ψ x⟫_ℝ * (Wpos u v x + ε) ^ (-ν) * (ψ x + τ) ^ (s - 1) := by
  obtain ⟨R₀, hR₀⟩ := hcptψ.isCompact.isBounded.subset_ball (0 : E n)
  let K : ℕ := Nat.ceil (max R₀ 1); let Q := ballOpen (n := n) K; let μQ := mV (Q : Set (E n))
  let w := Wpos u v; let g0 := wgd (u - v); let E0 := wed (u - v); obtain ⟨hcQ, hbQ, hnQ⟩ := bOP K
  have hts_Q : tsupport ψ ⊆ (Q : Set (E n)) := hR₀.trans (ball_subset_ball
    ((le_max_left R₀ 1).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))))
  obtain ⟨χ, hχ_sm, _, hχ1, _, hχ_ts⟩ :=
    hcptψ.isCompact.exists_contDiff_cutoff_eventuallyEq_one Q.isOpen hts_Q
  let wQ := (u - v).localRep Q hcQ hbQ hnQ
  obtain ⟨f, hf_sm, hf_lp, hf_en, htend⟩ := WLq.exists_contDiffOn_tendsto wQ
  let F := fun k ↦ WLq.ofContDiffOn ha q (f k) (hf_sm k) (hf_lp k) (hf_en k)
  obtain ⟨ns, hns_mono, hf_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.2
    (qHat_pos q)).ne' (show Tendsto (fun k ↦ eLpNorm (f k - (fun x ↦ u x - v x)) (qHatENN q) μQ)
      atTop (𝓝 0) from by
      have hvl := (WLq.val.continuous.tendsto wQ).comp htend
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hvl; refine hvl.congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [WLq.val_ofContDiffOn_ae ha q (f k) (hf_sm k) (hf_lp k) (hf_en k),
        (u - v).val_ae Q hcQ hbQ hnQ] with x h1 h2
      simp only [Function.comp_apply, Pi.sub_apply]
      change (WLq.val (WLq.ofContDiffOn ha q (f k) (hf_sm k) (hf_lp k) (hf_en k)) : E n → ℝ) x =
        f k x at h1
      change (WLq.val wQ : E n → ℝ) x = (u - v : WLqLoc a ha q) x at h2
      rw [h1, h2, WLqLoc.coe_sub]; rfl)).exists_seq_tendsto_ae
  let B := fun x ↦ (ψ x + τ) ^ s - τ ^ s
  have hB_diff : ContDiff ℝ ∞ B := ((hψ.add contDiff_const).rpow contDiff_const
    fun x ↦ by linarith [(hψb x).1]).sub contDiff_const
  have hB_bd (x : E n) : 0 ≤ B x ∧ B x ≤ (1 + τ) ^ s := ⟨sub_nonneg.2 (rpLE hτ.le
    (by linarith [(hψb x).1]) (by linarith)), (sub_le_self _ (r0 hτ.le s)).trans
    (rpLE (by linarith [(hψb x).1]) (by linarith [(hψb x).2]) (by linarith))⟩
  have hgrad_ae := wLqLocWeightedGrad_ae_eq (u - v) hcQ hbQ hnQ
  obtain ⟨D, hD⟩ := hbQ.isCompact_closure.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨Ma, hMa⟩ := locallyBounded_sqrtCoeff ha (C0 ((K : ℝ) + 1)) (isCompact_closedBall 0 _)
  let Cψ := (Fintype.card (Fin n) : ℝ) ^ 2 * max Ma 0 * max D 0
  have hint_base : Integrable (fun x ↦ ⟪g0 x, wgf a ψ x⟫_ℝ) μQ := (((intED (u - v) ((K : ℝ) + 1)
    ).add (by have : Fact (volume (B0 ((K : ℝ) + 1) : Set (E n)) < ⊤) := ⟨measure_ball_lt_top⟩
              exact integrable_const (Cψ ^ 2))).div_const 2).mono'
    ((asmW (u - v)).restrict.inner (aW ha ψ).restrict)
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hbd : ‖wgf a ψ x‖ ≤ Cψ := norm_wgf_le_of_coord (hMa x (ball_subset_closedBall hx))
          fun j ↦ ((ContinuousLinearMap.le_opNorm (fderiv ℝ ψ x) (eSi j)).trans_eq (by
            rw [PiLp.norm_single, norm_one, mul_one])).trans (hD x (subset_closure hx))
        rw [rnA, Pi.add_apply, wedD]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hbd 2,
          inLe (g0 x) (wgf a ψ x), sq_nonneg (‖g0 x‖ - ‖wgf a ψ x‖)])
  have hf_meas (m : ℕ) : asm (f (ns m)) μQ :=
    (hf_sm (ns m)).continuousOn.aestronglyMeasurable Q.isOpen.measurableSet
  have hψp_meas : asm (fun x ↦ (ψ x + τ) ^ (s - 1)) μQ := ((hψ.continuous.add
    continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (hψb x).1 hτ).ne').aestronglyMeasurable.restrict
  have hψp_le (x : E n) : (ψ x + τ) ^ (s - 1) ≤ (1 + τ) ^ (s - 1) :=
    rpLE (by linarith [(hψb x).1]) (by linarith [(hψb x).2]) (by linarith)
  let H := fun m x ↦ sps ε (f (ns m) x) ^ (-ν - 1) * deriv (sps ε) (f (ns m) x) * B x
  let M₁ := (ε / 2) ^ (-ν - 1) * (1 + τ) ^ s
  have hH_bd (m : ℕ) (x : E n) : 0 ≤ H m x ∧ H m x ≤ M₁ := by
    dsimp only [H]; rw [sps_deriv ε]
    have h0 := Real.smoothTransition.nonneg (1 + 2 * f (ns m) x / ε)
    exact ⟨m0 (m0 (r0 (sps_pos hε _).le _) h0) (hB_bd x).1, (mul_le_mul (mul_le_mul
      (sps_rp_le hε (by linarith) _) (Real.smoothTransition.le_one _) h0 (r0 (half_pos hε).le _))
      (hB_bd x).2 (hB_bd x).1 (by positivity)).trans_eq (by dsimp only [M₁]; ring)⟩
  have hH_meas (m : ℕ) : asm (H m) μQ := ((cAM (sps_rp_cont hε (-ν - 1)) (hf_meas m)).mul
    (cAM (sps_deriv_cont ε) (hf_meas m))).mul hB_diff.continuous.aestronglyMeasurable.restrict
  let D_lp := fun m ↦ wG (F (ns m)) - wG wQ
  have hF_ae (m : ℕ) : (wG (F (ns m)) : E n → E n) =ᵐ[μQ] wgf a (f (ns m)) :=
    WLq.weightedGrad_ofContDiffOn_ae ha q _ (hf_sm _) (hf_lp _) (hf_en _)
  let W := (Lp.memLp (wG wQ)).norm.toLp (fun x ↦ ‖(wG wQ : E n → E n) x‖)
  have hWG_eq (m : ℕ) : (fun x ↦ ‖g0 x‖ * ‖wgf a (f (ns m)) x - g0 x‖) =ᵐ[μQ] fun x ↦
      ⟪(W : E n → ℝ) x, ((Lp.memLp (D_lp m)).norm.toLp
        (fun y ↦ ‖(D_lp m : E n → E n) y‖) : E n → ℝ) x⟫_ℝ := by
    filter_upwards [(Lp.memLp (wG wQ)).norm.coeFn_toLp, (Lp.memLp (D_lp m)).norm.coeFn_toLp,
      hgrad_ae, hF_ae m, Lp.coeFn_sub (wG (F (ns m))) (wG wQ)] with x hw hg h1 h2 h3
    change (wG (F (ns m)) : E n → E n) x = wgf a (f (ns m)) x at h2
    change (W : E n → ℝ) x = _ at hw; change g0 x = (wG wQ : E n → E n) x at h1
    rw [hw, hg, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, h3,
      Pi.sub_apply, h2, h1, mul_comm]
  have hG_int (m : ℕ) :=
    (L2.integrable_inner W ((Lp.memLp (D_lp m)).norm.toLp _)).congr (hWG_eq m).symm
  have hG_tend : Tendsto (fun m ↦ M₁ * ∫ x in (Q : Set (E n)),
      ‖g0 x‖ * ‖wgf a (f (ns m)) x - g0 x‖) atTop (𝓝 0) := by
    have h0 := (tC (x := M₁)).mul ((tC (x := ‖W‖)).mul (tendsto_iff_norm_sub_tendsto_zero.1
      ((WLq.weightedGrad.continuous.tendsto wQ).comp (htend.comp hns_mono.tendsto_atTop))))
    rw [mul_zero, mul_zero] at h0
    refine squeeze_zero (fun _ ↦ m0 (by positivity) (setIntegral_nonneg Q.isOpen.measurableSet
      fun _ _ ↦ m0 (norm_nonneg _) (norm_nonneg _))) (fun m ↦ mrl (by
        let G := (Lp.memLp (D_lp m)).norm.toLp (fun x ↦ ‖(D_lp m : E n → E n) x‖)
        have h := Lp.norm_toLp (fun x ↦ ‖(D_lp m : E n → E n) x‖) (Lp.memLp (D_lp m)).norm
        change ‖G‖ = _ at h; rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def] at h
        rw [show ∫ x in (Q : Set (E n)), ‖g0 x‖ * ‖wgf a (f (ns m)) x - g0 x‖ = ⟪W, G⟫_ℝ from by
          rw [L2.inner_def]; exact iCa (hWG_eq m)]
        exact (real_inner_le_norm W G).trans_eq (by rw [h]; rfl)) (by positivity)) h0
  have hE_int : Integrable E0 μQ := intED (u - v) ((K : ℝ) + 1)
  have hi1 (m : ℕ) : Integrable (fun x ↦ H m x * E0 x) μQ := (hE_int.const_mul M₁).mono'
    ((hH_meas m).mul hE_int.aestronglyMeasurable) (eF fun x ↦ by
      rw [norm_mul, nA (hH_bd m x).1]; dsimp only [E0, wed]
      rw [wedD, nA (sq_nonneg _)]; exact mrr (hH_bd m x).2 (sq_nonneg _))
  have hbd_in (m : ℕ) {w1 : E n → E n} (x : E n) :
      ‖H m x * ⟪g0 x, w1 x⟫_ℝ‖ ≤ M₁ * (‖g0 x‖ * ‖w1 x‖) := by
    rw [rnA, abs_mul, abs_of_nonneg (hH_bd m x).1]
    exact mul_le_mul (hH_bd m x).2 (inLe _ _) (abs_nonneg _) (by positivity)
  have hT1_all (m : ℕ) : Integrable (fun x ↦ H m x * ⟪g0 x, wgf a (f (ns m)) x⟫_ℝ) μQ :=
    ((L2.integrable_inner (𝕜 := ℝ) (wG wQ) (wG (F (ns m)))).norm.const_mul M₁).mono'
      ((hH_meas m).mul ((asmW (u - v)).restrict.inner (aW ha (f (ns m))).restrict)) (by
      filter_upwards [hgrad_ae, hF_ae m] with x hxg hxf
      rw [rnA, abs_mul, abs_of_nonneg (hH_bd m x).1]
      change H m x * |⟪g0 x, wgf a (f (ns m)) x⟫_ℝ| ≤ M₁ * ‖⟪(wG wQ : E n → E n) x,
        (wG (F (ns m)) : E n → E n) x⟫_ℝ‖
      rw [← hxg, hxf]; exact mrr (hH_bd m x).2 (abs_nonneg _))
  have hpart2 : Tendsto (fun m ↦ ∫ x in (Q : Set (E n)), H m x *
      ⟪g0 x, wgf a (f (ns m)) x - g0 x⟫_ℝ) atTop (𝓝 0) := squeeze_zero_norm (fun m ↦
    ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (eF fun _ ↦ norm_nonneg _)
      ((hG_int m).const_mul M₁) (eF (hbd_in m)))).trans_eq (integral_const_mul M₁ _)) hG_tend
  have hsplit (m : ℕ) : ∫ x in (Q : Set (E n)), H m x * ⟪g0 x, wgf a (f (ns m)) x⟫_ℝ =
      (∫ x in (Q : Set (E n)), H m x * E0 x) + ∫ x in (Q : Set (E n)),
        H m x * ⟪g0 x, wgf a (f (ns m)) x - g0 x⟫_ℝ := by
    have hi2 : Integrable (fun x ↦ H m x * ⟪g0 x, wgf a (f (ns m)) x - g0 x⟫_ℝ) μQ :=
      ((hG_int m).const_mul M₁).mono' ((hH_meas m).mul ((asmW (u - v)).restrict.inner
        ((aW ha (f (ns m))).restrict.sub (asmW (u - v)).restrict))) (eF (hbd_in m))
    rw [← integral_add (hi1 m) hi2]; exact iCa (eF fun x ↦ by
      dsimp only [E0, wed]; rw [inner_sub_right, real_inner_self_eq_norm_sq, ← wedD]; ring)
  have h_ineq_m (m : ℕ) : ∫ x in (Q : Set (E n)), (srp q (u x) - srp q (v x)) *
        (sps ε (f (ns m) x)) ^ (-ν) * B x ≤
      -ν * (∫ x in (Q : Set (E n)), H m x * ⟪g0 x, wgf a (f (ns m)) x⟫_ℝ) + s *
        (∫ x in (Q : Set (E n)), ⟪g0 x, wgf a ψ x⟫_ℝ * (sps ε (f (ns m) x)) ^ (-ν) *
          (ψ x + τ) ^ (s - 1)) := by
    let g := fun x ↦ χ x * f (ns m) x; let A := fun x ↦ (sps ε (g x)) ^ (-ν)
    let ζ := fun x ↦ A x * B x
    have hg_cd := (hf_sm (ns m)).contDiff_smul_of_tsupport_subset Q.isOpen hχ_sm.contDiffOn hχ_ts
    have hζ_sub : Function.support ζ ⊆ tsupport ψ := fun x hx ↦ by
      by_contra hnot; exact hx (by simp [ζ, B, image_eq_zero_of_notMem_tsupport hnot])
    have hT2 : Integrable (fun x ↦ ⟪g0 x, wgf a ψ x⟫_ℝ *
        (sps ε (f (ns m) x)) ^ (-ν) * (ψ x + τ) ^ (s - 1)) μQ :=
      (hint_base.norm.const_mul ((ε / 2) ^ (-ν) * (1 + τ) ^ (s - 1))).mono'
        ((hint_base.aestronglyMeasurable.mul (cAM (sps_rp_cont hε (-ν)) (hf_meas m))).mul
          hψp_meas) (eF fun x ↦ by
          rw [mul_assoc, rnA, abs_mul, abs_of_nonneg (m0 (r0 (sps_pos hε _).le _) (r0 (by
            linarith [(hψb x).1]) _)), mul_comm |⟪_, _⟫_ℝ|]
          exact mrr (mul_le_mul (sps_rp_le hε (by linarith) _) (hψp_le x)
            (r0 (by linarith [(hψb x).1]) _) (r0 (half_pos hε).le _)) (abs_nonneg _))
    have hgrad_zeta (x : E n) : Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x) =
        (-ν * H m x) • wgf a (f (ns m)) x +
          (s * (sps ε (f (ns m) x)) ^ (-ν) * (ψ x + τ) ^ (s - 1)) • wgf a ψ x := by
      have hA_d : HasFDerivAt A
          ((-ν * sps ε (g x) ^ (-ν - 1) * deriv (sps ε) (g x)) • fderiv ℝ g x) x :=
        ((Real.hasDerivAt_rpow_const (p := -ν) (Or.inl (sps_pos hε (g x)).ne')).comp
          (g x) ((sps_hd ε (g x)).congr_deriv (sps_deriv ε (g x)).symm)).comp_hasFDerivAt x
          (hg_cd.differentiable (by simp) x).hasFDerivAt
      have hB_d : HasFDerivAt B ((s * (ψ x + τ) ^ (s - 1)) • fderiv ℝ ψ x) x :=
        (show HasDerivAt (fun t : ℝ ↦ (t + τ) ^ s - τ ^ s) (s * (ψ x + τ) ^ (s - 1)) (ψ x) by
          simpa only [id_eq, one_mul, sub_zero] using (((hasDerivAt_id (ψ x)).add_const τ
            ).rpow_const (p := s) (Or.inl (add_pos_of_nonneg_of_pos (hψb x).1 hτ).ne')).sub_const
              (τ ^ s)).comp_hasFDerivAt x (hψ.differentiable (by simp) x).hasFDerivAt
      rw [show gradVec ζ x = (B x * (-ν * (sps ε (g x)) ^ (-ν - 1) * deriv (sps ε) (g x))) •
          gradVec g x + (A x * (s * (ψ x + τ) ^ (s - 1))) • gradVec ψ x from by
        ext i; rw [gradVec_apply, show ζ = A * B from rfl, (hA_d.mul hB_d).fderiv]
        simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          gradVec_apply]; ring, map_add, map_smul, map_smul]
      by_cases hxψ : x ∈ tsupport ψ
      · have hgev : g =ᶠ[𝓝 x] f (ns m) := (hχ1 x hxψ).mono fun y hy ↦ by simp [g, hy]
        have hgeq : gradVec g x = gradVec (f (ns m)) x := by
          ext i; simp [gradVec_apply, hgev.fderiv_eq]
        simp only [A, H, hgev.eq_of_nhds, hgeq, weightedGradFun_def]; congr 1 <;> congr 1 <;> ring
      · have hψev : ψ =ᶠ[𝓝 x] 0 := nMt hxψ
        have hg0 : gradVec ψ x = 0 := by ext i; simp [gradVec_apply, hψev.fderiv_eq]
        simp [B, H, hψev.eq_of_nhds, wgf_zero_ev a hψev, hg0]
    have hζ_ts := (closure_minimal hζ_sub (isClosed_tsupport ψ)).trans hts_Q
    have hζ_cpt := HasCompactSupport.of_support_subset_isCompact hcptψ.isCompact hζ_sub
    have hsol_m := isEntireSolution_sub hq hsol ζ ((((sps_cd ε).comp hg_cd).rpow contDiff_const
      fun x ↦ (sps_pos hε (g x)).ne').mul hB_diff) hζ_cpt
      fun x ↦ m0 (r0 (sps_pos hε (g x)).le _) (hB_bd x).1
    rw [← sIe fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hζ_ts hm))],
      energyPairing_eq_integral (u - v) _ hζ_cpt Q hcQ hbQ hnQ hζ_ts] at hsol_m
    refine (le_trans (le_of_eq (setIntegral_congr_fun Q.isOpen.measurableSet fun x _ ↦ ?_))
      (hsol_m.trans_eq ?_))
    · change _ = (srp q (u x) - srp q (v x)) * (A x * B x)
      by_cases hxψ : x ∈ tsupport ψ
      · simp only [A, g, (hχ1 x hxψ).self_of_nhds, one_mul]; ring
      · simp [B, image_eq_zero_of_notMem_tsupport hxψ]
    · rw [← integral_const_mul (-ν), ← integral_const_mul s,
        ← integral_add ((hT1_all m).const_mul (-ν)) (hT2.const_mul s)]
      exact iCa (hgrad_ae.mono fun x hxg ↦ by
        dsimp only; rw [← hxg, hgrad_zeta x, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]; ring)
  have hu_sub_v := ae_restrict_of_ae (s := (Q : Set (E n))) (huv.mono fun _ hx ↦ sub_nonneg.2 hx)
  have hpart1 : Tendsto (fun m ↦ ∫ x in (Q : Set (E n)), H m x * E0 x) atTop
      (𝓝 (∫ x in (Q : Set (E n)), E0 x * (w x + ε) ^ (-ν - 1) * B x)) := by
    rw [iCa (eF fun x ↦ (by ring : E0 x * (w x + ε) ^ (-ν - 1) * B x =
      ((w x + ε) ^ (-ν - 1) * B x) * E0 x))]
    refine tId (fun x ↦ M₁ * E0 x) (fun m ↦ (hH_meas m).mul hE_int.aestronglyMeasurable)
      (hE_int.const_mul M₁) (fun m ↦ eF fun x ↦ by
        rw [norm_mul, nA (hH_bd m x).1, nA (wed0 _ _)]; exact mrr (hH_bd m x).2 (wed0 _ _)) ?_
    filter_upwards [hf_ae, hu_sub_v] with x hfx hx0
    have hd1 : deriv (sps ε) (u x - v x) = 1 := by
      rw [sps_deriv ε]; exact Real.smoothTransition.one_of_one_le
        (by linarith [div_nonneg (m0 zero_le_two hx0) hε.le])
    rw [show w x = u x - v x from max_eq_left hx0, ← sps_nn hε hx0,
      show (sps ε (u x - v x)) ^ (-ν - 1) * B x =
        (sps ε (u x - v x)) ^ (-ν - 1) * deriv (sps ε) (u x - v x) * B x by rw [hd1, mul_one]]
    dsimp only [H, B]; simpa only [Function.comp_def] using ((((sps_rp_cont hε (-ν - 1)
      ).continuousAt.tendsto.comp hfx).mul ((sps_deriv_cont ε).continuousAt.tendsto.comp
      hfx)).mul tC).mul tC
  have hQ := le_of_tendsto_of_tendsto (tendsto_sps_mul hε (by linarith : -ν ≤ 0)
    (C₂ := (1 + τ) ^ s) hf_meas hf_ae hu_sub_v (int_srp_sub hq u v ((K : ℝ) + 1))
    hB_diff.continuous.aestronglyMeasurable.restrict hB_bd) (((tC (x := -ν)).mul (by
      simp_rw [hsplit]; simpa only [add_zero] using hpart1.add hpart2)).add ((tC (x := s)).mul
      (tendsto_sps_mul hε (by linarith : -ν ≤ 0) (C₂ := (1 + τ) ^ (s - 1)) hf_meas hf_ae hu_sub_v
        hint_base hψp_meas fun x ↦ ⟨r0 (by linarith [(hψb x).1]) _, hψp_le x⟩))) (eF h_ineq_m)
  have hextB (g : E n → ℝ) : ∫ x in (Q : Set (E n)), g x * B x = ∫ x, g x * B x :=
    sIe fun x hx ↦ by simp [B, image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hts_Q hm))]
  rw [hextB, hextB, sIe (s := (Q : Set (E n))) fun x hx ↦ by
    simp [wgf_zero_ev a (nMt fun hm ↦ hx (hts_Q hm))], neg_mul] at hQ; linarith

/-- Core Lipschitz Caccioppoli test-function inequality for concentric capacity-admissible cutoffs
`\varphi \in \mathrm{IsCapAdmissible}(\overline{B}_r, \mathbb{R}^n \setminus B_R)`. -/
theorem lipschitz_caccioppoli_step (ha : IsNonnegEllipticCoeff a) {q : ℝ} (hq : 0 < q)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v) (huv : (v : E n → ℝ) ≤ᵐ[volume] u)
    {ν s ε r R : ℝ} (hν : 0 ≤ ν) (hs : 2 ≤ s) (hε : 0 < ε) {φ : E n → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ φ) :
    ν * (∫ x, wLqLocEnergyDensity (u - v) x * (max (u x - v x) 0 + ε) ^ (-ν - 1) * (φ x) ^ s) +
      (∫ x, (signedRpow q (u x) - signedRpow q (v x)) *
        (max (u x - v x) 0 + ε) ^ (-ν) * (φ x) ^ s) ≤
      s * (∫ x, ⟪wLqLocWeightedGrad (u - v) x, weightedGradFun a φ x⟫_ℝ *
        (max (u x - v x) 0 + ε) ^ (-ν) * (φ x) ^ (s - 1)) := by
  obtain ⟨φseq, Cg, hCg0, hcd, hcpt, hts, hbd, hunif, hbd_s, hgrad⟩ :=
    mollify_concentric_props ha hφ; let R₂ := max R 0 + 2
  have hcut {g : E n → ℝ} (hg_m : asm g volume) (hg_i : IntegrableOn g (B0 R₂) volume) :
      Tendsto (fun m ↦ ∫ x, g x * ((φseq m x + eS m) ^ s - (eS m) ^ s)) atTop
        (𝓝 (∫ x, g x * (φ x) ^ s)) :=
    tId (fun x ↦ 2 ^ s * (B0 R₂).indicator (fun y ↦ ‖g y‖) x) (fun m ↦ hg_m.mul
        (((((hcd m).continuous.add continuous_const).rpow_const fun x ↦ Or.inl
          (add_pos_of_nonneg_of_pos (hbd m x).1 (eP m)).ne').sub
          continuous_const).aestronglyMeasurable))
      (((integrable_indicator_iff measurableSet_ball).2 hg_i.norm).const_mul _)
      (fun m ↦ eF fun x ↦
      by have he1 : eS m ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
         by_cases hx : x ∈ B0 R₂
         · rw [indicator_of_mem hx, norm_mul, nA (sub_nonneg.2 (rpLE (eP m).le
             (by linarith [(hbd m x).1]) (by linarith))), mul_comm]
           have ha' : (φseq m x + eS m) ^ s ≤ 2 ^ s := rpLE (by linarith [(hbd m x).1, eP m])
             (by linarith [(hbd m x).2, he1]) (by linarith)
           exact mul_le_mul (by linarith [r0 (eP m).le s]) le_rfl (norm_nonneg _) (by positivity)
         · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hts m hm)),
           indicator_of_notMem hx])
      (eF fun x ↦ by
        have ht1 := (rCt (by linarith : 0 ≤ s)).comp ((hunif.tendsto_at x).add eT)
        have ht2 := (rCt (by linarith : 0 ≤ s)).comp eT; rw [add_zero] at ht1
        rw [rzR (by linarith)] at ht2
        simpa only [Function.comp_apply, sub_zero] using tC.mul (ht1.sub ht2))
  have hint_norm : IntegrableOn (fun x ↦ ‖wgd (u - v) x‖) (B0 R₂) volume :=
    ((intED (u - v) R₂).add (by
      have : Fact (volume (B0 R₂ : Set (E n)) < ⊤) := ⟨measure_ball_lt_top⟩
      exact integrable_const 1)).mono' (asmW (u - v)).norm.restrict (eF fun x ↦ by
        rw [nA (norm_nonneg _), Pi.add_apply, wedD]; nlinarith [sq_nonneg (‖wgd (u - v) x‖ - 1)])
  refine le_of_tendsto_of_tendsto (((tC (x := ν)).mul (hcut (((asmW (u - v)).norm.pow 2).mul
    (asm_ps u v ε (-ν - 1))) (int_wed_ps u v hε (by linarith) R₂))).add (hcut ((asm_sr hq u v).mul
    (asm_ps u v ε (-ν))) (int_srp_ps hq u v hε (by linarith) R₂))) ((tC (x := s)).mul (tId
      (fun x ↦ Cg * ε ^ (-ν) * 2 ^ (s - 1) * (B0 R₂).indicator (fun y ↦ ‖wgd (u - v) y‖) x)
      (fun m ↦ (((asmW (u - v)).inner (aW ha (φseq m))).mul (asm_ps u v ε (-ν))).mul
        ((((hcd m).continuous.add continuous_const).rpow_const fun x ↦ Or.inl
          (add_pos_of_nonneg_of_pos (hbd m x).1 (eP m)).ne').aestronglyMeasurable))
      (((integrable_indicator_iff measurableSet_ball).2 hint_norm).const_mul _)
      (fun m ↦ eF fun x ↦ by
        have he1 : eS m ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        change ‖⟪wgd (u - v) x, wgf a (φseq m) x⟫_ℝ * (Wpos u v x + ε) ^ (-ν) *
          (φseq m x + eS m) ^ (s - 1)‖ ≤ _
        by_cases hx : x ∈ B0 R₂
        · have hp1 : (φseq m x + eS m) ^ (s - 1) ≤ 2 ^ (s - 1) :=
            rpLE (by linarith [(hbd m x).1, eP m]) (by linarith [(hbd m x).2, he1]) (by linarith)
          have hp0 : 0 ≤ (φseq m x + eS m) ^ (s - 1) := r0 (by linarith [(hbd m x).1, eP m]) _
          rw [indicator_of_mem hx, mul_assoc, norm_mul, rnA, nA (m0 (ps0 u v hε x _) hp0)]
          exact (mul_le_mul ((inLe _ _).trans (mrl (hbd_s m x) (norm_nonneg _)))
            (mul_le_mul (ps_rpow_le u v hε (by linarith) x) hp1 hp0 (r0 hε.le _))
            (m0 (ps0 u v hε x _) hp0) (m0 (norm_nonneg _) hCg0)).trans_eq (by ring)
        · simp [wgf_zero_ev a (nMt fun hm ↦ hx (hts m hm)), indicator_of_notMem hx])
      (hgrad.mono fun x hx ↦ ((tC.inner hx).mul tC).mul (by
        simpa only [Function.comp_def, Pi.add_apply, add_zero] using
          (rCt (by linarith : 0 ≤ s - 1)).comp ((hunif.tendsto_at x).add eT))))) (eF fun m ↦
    cacc_smooth_tau ha hq hsol huv hν hs hε (eP m) (hcd m) (hcpt m) (hbd m))

/-- Continuity of a concentric capacity-admissible function. -/
theorem continuous_of_isCapAdmissible_concentric {r R : ℝ} {φ : E n → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ φ) : Continuous φ :=
  (cap_lip hφ).choose_spec.1.continuous

private abbrev cap_cont := @continuous_of_isCapAdmissible_concentric

/-- A concentric capacity-admissible cutoff has vanishing weighted gradient almost everywhere
outside the annulus `B_R \ B_r`. -/
theorem weightedGradFun_zero_ae_compl_annulus (a : E n → Matrix (Fin n) (Fin n) ℝ)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {φ : E n → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ φ) :
    ∀ᵐ x ∂volume, x ∉ ball (0 : E n) R \ ball (0 : E n) r → weightedGradFun a φ x = 0 := by
  filter_upwards [compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) hr.ne'),
    compl_mem_ae_iff.2 (volume.addHaar_sphere_of_ne_zero (0 : E n) (hr.trans hrR).ne')] with
    x hx_sr hx_sR hx_not
  rcases lt_trichotomy ‖x‖ r with hlt | heq | hgt
  · exact wgf_zero_ev a (eventuallyEq_iff_exists_mem.2 ⟨B0 r, isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hlt), fun y hy ↦ hφ.eq_one_on_D y (ball_subset_closedBall hy)⟩)
  · exact absurd (mem_sphere_zero_iff_norm.2 heq) hx_sr
  · have hge : R ≤ ‖x‖ := le_of_not_gt fun hlt ↦
      hx_not ⟨mem_ball_zero_iff.2 hlt, fun hy ↦ not_lt.2 hgt.le (mem_ball_zero_iff.1 hy)⟩
    have hgt' : R < ‖x‖ := lt_of_le_of_ne hge fun h ↦ hx_sR (mem_sphere_zero_iff_norm.2 h.symm)
    exact wgf_zero_ev a (eventuallyEq_iff_exists_mem.2 ⟨(C0 R)ᶜ,
      isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [mem_closedBall_zero_iff] using hgt'),
      fun y hy ↦ hφ.eq_zero_on_G y fun hy' ↦ hy (ball_subset_closedBall hy')⟩)

/-- Local integrability on balls of `max (u x - v x) 0 ^ α` for `0 ≤ α ≤ max 1 q`. -/
theorem integrableOn_posDiff_rpow {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q)
    {α : ℝ} (hα0 : 0 ≤ α) (hαq : α ≤ max 1 q) (r : ℝ) :
    IntegrableOn (fun x ↦ (max (u x - v x) 0) ^ α) (ball (0 : E n) r) volume :=
  (int_abs_rpow_le_qHat (u - v) hα0 hαq r).mono' ((cAM (rC hα0) (asm_Wpos u v)).restrict)
    (eF fun x ↦ by rw [nA (wp0 u v x _), WLqLoc.coe_sub]
                   exact rpLE (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hα0)

/-- Global integrability of `g * φ ^ s` for locally integrable `g` and concentric admissible
`φ`. -/
theorem integrable_mul_cap_rpow {g φ : E n → ℝ} {r R s : ℝ} (hs : 0 < s)
    (hφ : IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ φ)
    (hg_int : IntegrableOn g (ball (0 : E n) R) volume) :
    Integrable (fun x ↦ g x * (φ x) ^ s) volume :=
  (integrableOn_iff_integrable_of_support_subset (s := B0 R) fun x hx ↦ by
    by_contra h; exact hx (by simp [hφ.eq_zero_on_G x h, rzR hs.ne'])).1
    (hg_int.norm.mono' (hg_int.aestronglyMeasurable.mul ((rC hs.le).comp
      (cap_cont hφ)).aestronglyMeasurable.restrict) (eF fun x ↦ by
        rw [norm_mul, nA (cp0 hφ x s)]
        exact mul_le_of_le_one_right (norm_nonneg _) (rLE1 (hφ.nonneg x) (hφ.le_one x) hs.le)))

/-- Ball integral dominance by weighted cutoff integral for nonnegative functions. -/
theorem setIntegral_ball_le_mul_cap {g φ : E n → ℝ} {r R s : ℝ} (hs : 0 < s)
    (hφ : IsCapAdmissible (closedBall (0 : E n) r) (ball (0 : E n) R)ᶜ φ)
    (hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hg_int : IntegrableOn g (ball (0 : E n) R) volume) :
    ∫ x in ball (0 : E n) r, g x ≤ ∫ x, g x * (φ x) ^ s := by
  have hsub : B0 r ⊆ B0 R := fun x hx ↦ by
    by_contra hn; linarith [hφ.eq_one_on_D x (ball_subset_closedBall hx), hφ.eq_zero_on_G x hn]
  calc ∫ x in B0 r, g x
      = ∫ x in B0 r, g x * (φ x) ^ s := setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          rw [hφ.eq_one_on_D x (ball_subset_closedBall hx), Real.one_rpow, mul_one]
    _ ≤ ∫ x in B0 R, g x * (φ x) ^ s := setIntegral_mono_set ((integrable_mul_cap_rpow hs hφ
          hg_int).restrict (s := B0 R)) (ae_restrict_of_ae (hg_nonneg.mono fun x hx ↦
          m0 hx (cp0 hφ x _))) hsub.eventuallySubset
    _ = ∫ x, g x * (φ x) ^ s := sIe fun x hx ↦ by rw [hφ.eq_zero_on_G x hx, rzR hs.ne', mul_zero]

/-- An annular integral equals the global integral when the integrand vanishes a.e. outside the
annulus `B_R \ B_r`. -/
theorem setIntegral_annulus_eq_integral {f : E n → ℝ} {r R : ℝ}
    (hf : ∀ᵐ x ∂volume, x ∉ ball (0 : E n) R \ ball (0 : E n) r → f x = 0) :
    ∫ x in ball (0 : E n) R \ ball (0 : E n) r, f x = ∫ x, f x :=
  (integral_indicator (aM r R)).symm.trans (iCa (hf.mono fun x hx ↦ by
    by_cases hm : x ∈ Ann r R; · exact indicator_of_mem hm f
    · rw [indicator_of_notMem hm, hx hm]))

end
end Papers.arxiv_2106_08866
