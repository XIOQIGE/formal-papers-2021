module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2105_13063.DiskOperators
public import Papers.arxiv_2105_13063.EllipticPDE
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Carathéodory Extension, Conformal Operator Pullback, and Perturbation Series Recursion

This module formalizes the Carathéodory boundary homeomorphism $\overline{\mathbb{D}} \simeq
\overline{\varOmega}$ for Jordan domains, the boundary Hölder pullback for conformal maps with
bounded or continuously extendable derivative, the conformal phase $\overline{\omega'} / \omega'$,
the perturbation recursion constructing the unit-disk sequence $F_n$, domain terms
$f_n = F_n \circ \omega^{-1}$, partial sums $S_m, s_m$, and infinite power series $F, f$, the
conformally pulled-back elliptic operator $\mathcal{M} F$, and the $C_c^2$ test-function pullback
from $\varOmega$ to the unit disk.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `caratheodoryExt`, `caratheodoryHomeomorph`: canonical Carathéodory extension and homeomorphism
  `closedBall 0 1 ≃ₜ closure Ω` for Jordan domains.
* `lipschitzOnWith_caratheodoryExt_closedBall`, `holderOnWith_comp_caratheodoryExt_sphere`,
  `norm_comp_caratheodoryExt_sub_le`,
  `exists_holderOnWith_comp_caratheodoryExt_of_continuousOn_deriv`: Lipschitz extension of `ω` and
  boundary Hölder pullback `h ∘ caratheodoryExt Ω ω` on `sphere 0 1`.
* `conformalPhase`: conformal phase $\overline{\omega'(\zeta)} / \omega'(\zeta)$ of unit modulus.
* `diskPerturbSeq`, `diskPerturbTerm`, `diskPerturbPartialSum`, `diskPerturbSeries`: disk
  perturbation sequence $F_n$, partial sums $S_m$, and series $F = \sum_{n=0}^\infty F_n \tau^n$.
* `domainPerturbTerm`, `domainPerturbPartialSum`, `domainPerturbSeries`: domain perturbation terms
  $f_n = F_n \circ \omega^{-1}$, partial sums $s_m$, and series $f = \sum_{n=0}^\infty f_n \tau^n$.
* `diskPulledBackNumOp`, `diskPulledBackOp`,
  `norm_deriv_sq_mul_perturbationEllipticOp_eq_diskPulledBackNumOp`,
  `perturbationEllipticOp_comp_eq_diskPulledBackOp`: conformally pulled-back elliptic operator
  $\mathcal{M} F$ and classical conformal change-of-variables identities.
* `pullbackTestFun`, `contDiff_pullbackTestFun`, `hasCompactSupport_pullbackTestFun`,
  `tsupport_pullbackTestFun_subset_ball`,
  `contDiff_conformalPhase_mul_wirtingerDeriv_pullbackTestFun`,
  `setIntegral_mul_perturbationEllipticOp_eq_unitDisk`: $C_c^2$ test-function pullback from `Ω` to
  `unitDisk` and distributional pairing change of variables.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): Section 1 boundary Hölder
pullback (lines 158--166), Section 2 Carathéodory reduction and `\eqref{oper-change}`,
`\eqref{series}`, `\eqref{series-disk}`, `\eqref{induct-oper}`, `\eqref{part-sum}` (lines
187--255), and Section 3 distributional test-function pullback (lines 414--432).

## Formalization Notes

None.
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Real Topology

noncomputable section

public section

namespace Papers.arxiv_2105_13063

private lemma exists_caratheodoryExt_total (Ω : Set ℂ) (ω : ℂ → ℂ) :
    ∃ F : ℂ → ℂ,
      TauCeti.IsJordanDomain Ω → DifferentiableOn ℂ ω (Metric.ball 0 1) →
        Set.BijOn ω (Metric.ball 0 1) Ω →
          ContinuousOn F (Metric.closedBall 0 1) ∧ Set.EqOn F ω (Metric.ball 0 1) := by
  classical
  by_cases h : TauCeti.IsJordanDomain Ω ∧
      DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ Set.BijOn ω (Metric.ball 0 1) Ω
  · have himg : ω '' Metric.ball 0 1 = Ω := h.2.2.image_eq
    let _ : LocallyConnectedSpace (frontier (ω '' Metric.ball 0 1)) := by
      rw [himg]; exact h.1.locallyConnectedSpace_frontier
    obtain ⟨F, hFc, hFeq⟩ :=
      TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
        h.2.1 h.2.2.injOn (himg ▸ h.1.isBounded)
    exact ⟨F, fun _ _ _ ↦ ⟨hFc, hFeq⟩⟩
  · exact ⟨ω, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ h⟩

/-- Canonical Carathéodory continuous extension of a conformal map `ω : 𝔻 → Ω` onto a Jordan
domain `Ω`. -/
def caratheodoryExt (Ω : Set ℂ) (ω : ℂ → ℂ) : ℂ → ℂ := (exists_caratheodoryExt_total Ω ω).choose

/-- `caratheodoryExt Ω ω` is continuous on `closedBall 0 1`. -/
theorem caratheodoryExt_continuousOn {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    ContinuousOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) :=
  ((exists_caratheodoryExt_total Ω ω).choose_spec hΩ hωd hωb).1

/-- `caratheodoryExt Ω ω` agrees with `ω` on `ball 0 1`. -/
theorem caratheodoryExt_eqOn_ball {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    Set.EqOn (caratheodoryExt Ω ω) ω (Metric.ball 0 1) :=
  ((exists_caratheodoryExt_total Ω ω).choose_spec hΩ hωd hωb).2

/-- `caratheodoryExt Ω ω` is injective on `closedBall 0 1`. -/
theorem caratheodoryExt_injOn {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    Set.InjOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) :=
  TauCeti.injOn_closedBall_of_isJordanCurve_frontier hωd hωb.injOn
    (hωb.image_eq.symm ▸ hΩ.isBounded) (hωb.image_eq.symm ▸ hΩ.isJordanCurve_frontier)
    (caratheodoryExt_continuousOn hΩ hωd hωb) (caratheodoryExt_eqOn_ball hΩ hωd hωb)

/-- `caratheodoryExt Ω ω` maps `closedBall 0 1` bijectively onto `closure Ω`. -/
theorem caratheodoryExt_bijOn_closure {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    Set.BijOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) (closure Ω) := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hbij := TauCeti.bijOn_closure_closure_image (isBounded_ball (x := (0 : ℂ)) (r := 1))
    (hcl ▸ caratheodoryExt_continuousOn hΩ hωd hωb) (caratheodoryExt_eqOn_ball hΩ hωd hωb)
    (hcl ▸ caratheodoryExt_injOn hΩ hωd hωb)
  rwa [hcl, hωb.image_eq] at hbij

/-- `caratheodoryExt Ω ω` maps `sphere 0 1` bijectively onto `frontier Ω`. -/
theorem caratheodoryExt_bijOn_sphere {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    Set.BijOn (caratheodoryExt Ω ω) (Metric.sphere 0 1) (frontier Ω) := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  have himg := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hωd hωb.injOn
    (hcl ▸ caratheodoryExt_continuousOn hΩ hωd hωb) (caratheodoryExt_eqOn_ball hΩ hωd hωb)
  rw [hfr, hωb.image_eq] at himg
  exact himg ▸ ((caratheodoryExt_injOn hΩ hωd hωb).mono sphere_subset_closedBall).bijOn_image

/-- Any continuous extension `F` on `closedBall 0 1` agreeing with `ω` on `ball 0 1` equals
`caratheodoryExt Ω ω` on `closedBall 0 1`. -/
theorem caratheodoryExt_eqOn_of_eqOn_ball {Ω : Set ℂ} {ω F : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hFc : ContinuousOn F (Metric.closedBall 0 1)) (hFeq : Set.EqOn F ω (Metric.ball 0 1)) :
    Set.EqOn (caratheodoryExt Ω ω) F (Metric.closedBall 0 1) :=
  ((caratheodoryExt_eqOn_ball hΩ hωd hωb).trans hFeq.symm).of_subset_closure
    (caratheodoryExt_continuousOn hΩ hωd hωb) hFc ball_subset_closedBall
    (closure_ball 0 one_ne_zero).ge

/-- If `ω` is continuous on `closedBall 0 1`, `caratheodoryExt Ω ω` agrees with `ω` there. -/
theorem caratheodoryExt_eqOn_of_continuousOn {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hωc : ContinuousOn ω (Metric.closedBall 0 1)) :
    Set.EqOn (caratheodoryExt Ω ω) ω (Metric.closedBall 0 1) :=
  caratheodoryExt_eqOn_of_eqOn_ball hΩ hωd hωb hωc (fun _ _ ↦ rfl)

/-- The Carathéodory homeomorphism `closedBall 0 1 ≃ₜ closure Ω` induced by `caratheodoryExt`. -/
def caratheodoryHomeomorph {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ closure Ω :=
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  (Homeomorph.setCongr hcl.symm).trans
    ((TauCeti.closureHomeomorph isBounded_ball (hcl ▸ caratheodoryExt_continuousOn hΩ hωd hωb)
      (caratheodoryExt_eqOn_ball hΩ hωd hωb) (hcl ▸ caratheodoryExt_injOn hΩ hωd hωb)).trans
      (Homeomorph.setCongr (congrArg closure hωb.image_eq)))

/-- The underlying map of `caratheodoryHomeomorph` is `caratheodoryExt Ω ω`. -/
@[simp]
theorem caratheodoryHomeomorph_apply {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (z : Metric.closedBall (0 : ℂ) 1) :
    (caratheodoryHomeomorph hΩ hωd hωb z : ℂ) = caratheodoryExt Ω ω z := by
  simp [caratheodoryHomeomorph]

/-- Inverse of `caratheodoryHomeomorph` is `Function.invFunOn (caratheodoryExt Ω ω)
(closedBall 0 1)`. -/
@[simp]
theorem caratheodoryHomeomorph_symm_apply {Ω : Set ℂ} {ω : ℂ → ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (w : closure Ω) :
    ((caratheodoryHomeomorph hΩ hωd hωb).symm w : ℂ) =
      Function.invFunOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) w := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  simp only [caratheodoryHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.setCongr_symm_apply, TauCeti.coe_closureHomeomorph_symm_apply]
  rw [hcl]

end Papers.arxiv_2105_13063
end

@[expose] public section
namespace Papers.arxiv_2105_13063

/-- Conformal phase $\overline{\omega'(\zeta)} / \omega'(\zeta)$ in the pulled-back operator. -/
noncomputable def conformalPhase (ω : ℂ → ℂ) (ζ : ℂ) : ℂ := starRingEnd ℂ (deriv ω ζ) / deriv ω ζ

/-- Defining formula for `conformalPhase`. -/
theorem conformalPhase_def (ω : ℂ → ℂ) (ζ : ℂ) :
    conformalPhase ω ζ = starRingEnd ℂ (deriv ω ζ) / deriv ω ζ := rfl

/-- For a conformal map `ω` on `ball 0 1`, `‖conformalPhase ω ζ‖ = 1` on `ball 0 1`. -/
theorem norm_conformalPhase_eq_one {ω : ℂ → ℂ} (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωi : Set.InjOn ω (Metric.ball 0 1)) {ζ : ℂ} (hζ : ζ ∈ Metric.ball 0 1) :
    ‖conformalPhase ω ζ‖ = 1 := by
  have hd : deriv ω ζ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hωd isOpen_ball hωi hζ
  rw [conformalPhase_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hd)]

/-- Everywhere on `ℂ`, `‖conformalPhase ω ζ‖ ≤ 1`. -/
theorem norm_conformalPhase_le_one (ω : ℂ → ℂ) (ζ : ℂ) : ‖conformalPhase ω ζ‖ ≤ 1 := by
  by_cases hd : deriv ω ζ = 0
  · simp [conformalPhase_def, hd]
  · rw [conformalPhase_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hd)]

/-- Disk perturbation sequence `\eqref{induct-oper}`:
`F_0 = \mathcal{P}[H]` and `F_n = \mathcal{K}[(\overline{\omega'}/\omega') \partial F_{n-1}]`. -/
noncomputable def diskPerturbSeq (H ω : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => diskPoissonOp H
  | n + 1 => diskGreenDerivOp
      (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv (diskPerturbSeq H ω n) ζ 1)

/-- Defining recursion for `diskPerturbSeq`. -/
theorem diskPerturbSeq_def (H ω : ℂ → ℂ) (n : ℕ) :
    diskPerturbSeq H ω n = Nat.rec (diskPoissonOp H)
      (fun _ F ↦ diskGreenDerivOp (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv F ζ 1))
      n := by induction n with | zero => rfl | succ n ih => simp [diskPerturbSeq, ih]

/-- Base value `diskPerturbSeq H ω 0 = diskPoissonOp H`. -/
@[simp] theorem diskPerturbSeq_zero (H ω : ℂ → ℂ) : diskPerturbSeq H ω 0 = diskPoissonOp H := rfl

/-- Recursive step `diskPerturbSeq H ω (n + 1)` via `diskGreenDerivOp` and `conformalPhase`. -/
@[simp] theorem diskPerturbSeq_succ (H ω : ℂ → ℂ) (n : ℕ) :
    diskPerturbSeq H ω (n + 1) = diskGreenDerivOp
      (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv (diskPerturbSeq H ω n) ζ 1) := rfl

/-- The `n`-th disk perturbation term $F_n$ associated to `(Ω, ω, h)`. -/
noncomputable def diskPerturbTerm (Ω : Set ℂ) (ω h : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  diskPerturbSeq (h ∘ caratheodoryExt Ω ω) ω n

/-- Defining formula for `diskPerturbTerm`. -/
theorem diskPerturbTerm_def (Ω : Set ℂ) (ω h : ℂ → ℂ) (n : ℕ) :
    diskPerturbTerm Ω ω h n = diskPerturbSeq (h ∘ caratheodoryExt Ω ω) ω n := rfl

/-- Base term `diskPerturbTerm Ω ω h 0 = diskPoissonOp (h ∘ caratheodoryExt Ω ω)`. -/
@[simp] theorem diskPerturbTerm_zero (Ω : Set ℂ) (ω h : ℂ → ℂ) :
    diskPerturbTerm Ω ω h 0 = diskPoissonOp (h ∘ caratheodoryExt Ω ω) := rfl

/-- Inductive step for `diskPerturbTerm`. -/
@[simp] theorem diskPerturbTerm_succ (Ω : Set ℂ) (ω h : ℂ → ℂ) (n : ℕ) :
    diskPerturbTerm Ω ω h (n + 1) = diskGreenDerivOp
      (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) ζ 1) := rfl

/-- Partial sum $S_m(z) = \sum_{n=0}^m F_n(z) \tau^n$ on the unit disk (`\eqref{part-sum}`). -/
noncomputable def diskPerturbPartialSum (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (m + 1), diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n

/-- Defining formula for `diskPerturbPartialSum`. -/
theorem diskPerturbPartialSum_def (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) (z : ℂ) :
    diskPerturbPartialSum Ω ω h τ m z =
      ∑ n ∈ Finset.range (m + 1), diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n := rfl

/-- Zeroth partial sum `diskPerturbPartialSum Ω ω h τ 0 z = diskPerturbTerm Ω ω h 0 z`. -/
@[simp] theorem diskPerturbPartialSum_zero (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (z : ℂ) :
    diskPerturbPartialSum Ω ω h τ 0 z = diskPerturbTerm Ω ω h 0 z := by
  simp [diskPerturbPartialSum_def]

/-- Inductive step for `diskPerturbPartialSum`. -/
theorem diskPerturbPartialSum_succ (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) (z : ℂ) :
    diskPerturbPartialSum Ω ω h τ (m + 1) z = diskPerturbPartialSum Ω ω h τ m z +
      diskPerturbTerm Ω ω h (m + 1) z * (τ : ℂ) ^ (m + 1) := by
  simp [diskPerturbPartialSum_def, Finset.sum_range_succ]

/-- Sum of the disk perturbation power series $F(z) = \sum_{n=0}^\infty F_n(z) \tau^n$
(`\eqref{series-disk}`). -/
noncomputable def diskPerturbSeries (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n

/-- Defining formula for `diskPerturbSeries`. -/
theorem diskPerturbSeries_def (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (z : ℂ) :
    diskPerturbSeries Ω ω h τ z = ∑' n : ℕ, diskPerturbTerm Ω ω h n z * (τ : ℂ) ^ n := rfl

/-- The `n`-th perturbation term $f_n = F_n \circ \omega^{-1}$ on `closure Ω`. -/
noncomputable def domainPerturbTerm (Ω : Set ℂ) (ω h : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  diskPerturbTerm Ω ω h n ∘ Function.invFunOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1)

/-- Defining formula for `domainPerturbTerm`. -/
theorem domainPerturbTerm_def (Ω : Set ℂ) (ω h : ℂ → ℂ) (n : ℕ) :
    domainPerturbTerm Ω ω h n = diskPerturbTerm Ω ω h n ∘
      Function.invFunOn (caratheodoryExt Ω ω) (Metric.closedBall 0 1) := rfl

/-- Composing `domainPerturbTerm` with `caratheodoryExt Ω ω` recovers `diskPerturbTerm`. -/
theorem domainPerturbTerm_comp_caratheodoryExt {Ω : Set ℂ} {ω h : ℂ → ℂ} (n : ℕ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    domainPerturbTerm Ω ω h n (caratheodoryExt Ω ω z) = diskPerturbTerm Ω ω h n z := by
  rw [domainPerturbTerm_def, Function.comp_apply,
    (caratheodoryExt_injOn hΩ hωd hωb).leftInvOn_invFunOn hz]

/-- On `Ω`, `domainPerturbTerm` agrees with `diskPerturbTerm Ω ω h n ∘ ω⁻¹`. -/
theorem domainPerturbTerm_eq_invFunOn_ball {Ω : Set ℂ} {ω h : ℂ → ℂ} (n : ℕ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) {w : ℂ} (hw : w ∈ Ω) :
    domainPerturbTerm Ω ω h n w =
      diskPerturbTerm Ω ω h n (Function.invFunOn ω (Metric.ball 0 1) w) := by
  let z : ℂ := Function.invFunOn ω (Metric.ball 0 1) w
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hωb.surjOn.mapsTo_invFunOn hw
  have hzw : caratheodoryExt Ω ω z = w :=
    (caratheodoryExt_eqOn_ball hΩ hωd hωb hz_ball).trans (hωb.surjOn.rightInvOn_invFunOn hw)
  nth_rw 1 [← hzw]
  exact domainPerturbTerm_comp_caratheodoryExt n hΩ hωd hωb (ball_subset_closedBall hz_ball)

/-- Partial sum $s_m(w) = \sum_{n=0}^m f_n(w) \tau^n$ on the domain (`\eqref{part-sum}`). -/
noncomputable def domainPerturbPartialSum (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (m + 1), domainPerturbTerm Ω ω h n w * (τ : ℂ) ^ n

/-- Defining formula for `domainPerturbPartialSum`. -/
theorem domainPerturbPartialSum_def (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) (w : ℂ) :
    domainPerturbPartialSum Ω ω h τ m w =
      ∑ n ∈ Finset.range (m + 1), domainPerturbTerm Ω ω h n w * (τ : ℂ) ^ n := rfl

/-- Zeroth partial sum `domainPerturbPartialSum Ω ω h τ 0 w = domainPerturbTerm Ω ω h 0 w`. -/
@[simp] theorem domainPerturbPartialSum_zero (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (w : ℂ) :
    domainPerturbPartialSum Ω ω h τ 0 w = domainPerturbTerm Ω ω h 0 w := by
  simp [domainPerturbPartialSum_def]

/-- Inductive step for `domainPerturbPartialSum`. -/
theorem domainPerturbPartialSum_succ (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (m : ℕ) (w : ℂ) :
    domainPerturbPartialSum Ω ω h τ (m + 1) w = domainPerturbPartialSum Ω ω h τ m w +
      domainPerturbTerm Ω ω h (m + 1) w * (τ : ℂ) ^ (m + 1) := by
  simp [domainPerturbPartialSum_def, Finset.sum_range_succ]

/-- Pulling back `domainPerturbPartialSum` by `caratheodoryExt Ω ω` recovers
`diskPerturbPartialSum`. -/
theorem domainPerturbPartialSum_comp_caratheodoryExt {Ω : Set ℂ} {ω h : ℂ → ℂ} (τ : ℝ) (m : ℕ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    domainPerturbPartialSum Ω ω h τ m (caratheodoryExt Ω ω z) =
      diskPerturbPartialSum Ω ω h τ m z := by
  simp only [domainPerturbPartialSum_def, diskPerturbPartialSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [domainPerturbTerm_comp_caratheodoryExt n hΩ hωd hωb hz]

/-- Sum of the domain perturbation power series $f(w) = \sum_{n=0}^\infty f_n(w) \tau^n$
(`\eqref{series}`). -/
noncomputable def domainPerturbSeries (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, domainPerturbTerm Ω ω h n w * (τ : ℂ) ^ n

/-- Defining formula for `domainPerturbSeries`. -/
theorem domainPerturbSeries_def (Ω : Set ℂ) (ω h : ℂ → ℂ) (τ : ℝ) (w : ℂ) :
    domainPerturbSeries Ω ω h τ w = ∑' n : ℕ, domainPerturbTerm Ω ω h n w * (τ : ℂ) ^ n := rfl

/-- Pulling back `domainPerturbSeries` by `caratheodoryExt Ω ω` recovers `diskPerturbSeries`. -/
theorem domainPerturbSeries_comp_caratheodoryExt {Ω : Set ℂ} {ω h : ℂ → ℂ} (τ : ℝ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    domainPerturbSeries Ω ω h τ (caratheodoryExt Ω ω z) = diskPerturbSeries Ω ω h τ z := by
  simp only [domainPerturbSeries_def, diskPerturbSeries_def]
  exact tsum_congr fun n ↦ by rw [domainPerturbTerm_comp_caratheodoryExt n hΩ hωd hωb hz]

/-! ### Boundary Hölder pullback along Carathéodory extension -/

/-- If `ω : 𝔻 → Ω` is conformal onto a Jordan domain `Ω` with `‖deriv ω z‖ ≤ M` on `ball 0 1`,
then `caratheodoryExt Ω ω` is `M`-Lipschitz on `closedBall 0 1`. -/
theorem lipschitzOnWith_caratheodoryExt_closedBall {Ω : Set ℂ} {ω : ℂ → ℂ} {M : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hM : ∀ z ∈ Metric.ball 0 1, ‖deriv ω z‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (caratheodoryExt Ω ω) (Metric.closedBall 0 1) := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hlip_ω : LipschitzOnWith M ω (Metric.ball 0 1) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z hz ↦ (hωd z hz).differentiableAt (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ NNReal.coe_le_coe.mp (by simpa [coe_nnNorm] using hM z hz))
      (convex_ball 0 1)
  have heq := caratheodoryExt_eqOn_ball hΩ hωd hωb
  have hlip_ext : LipschitzOnWith M (caratheodoryExt Ω ω) (Metric.ball 0 1) :=
    fun z₁ hz₁ z₂ hz₂ ↦ by rw [heq hz₁, heq hz₂]; exact hlip_ω hz₁ hz₂
  rw [← hcl]
  exact hlip_ext.closure (hcl ▸ caratheodoryExt_continuousOn hΩ hωd hωb)

/-- If `h` is `(C_h, α)`-Hölder on `frontier Ω` and `‖deriv ω z‖ ≤ M` on `ball 0 1`, then
`h ∘ caratheodoryExt Ω ω` is `(C_h * M ^ (α : ℝ), α)`-Hölder on `sphere 0 1`. -/
theorem holderOnWith_comp_caratheodoryExt_sphere {Ω : Set ℂ} {ω h : ℂ → ℂ} {C_h α M : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh : HolderOnWith C_h α h (frontier Ω))
    (hM : ∀ z ∈ Metric.ball 0 1, ‖deriv ω z‖ ≤ (M : ℝ)) :
    HolderOnWith (C_h * M ^ (α : ℝ)) α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1) := by
  have hlip := (lipschitzOnWith_caratheodoryExt_closedBall hΩ hωd hωb hM).mono
    sphere_subset_closedBall
  simpa only [mul_one] using
    hh.comp hlip.holderOnWith (caratheodoryExt_bijOn_sphere hΩ hωd hωb).mapsTo

/-- Pointwise boundary Hölder inequality for `h ∘ caratheodoryExt Ω ω` on `sphere 0 1`. -/
theorem norm_comp_caratheodoryExt_sub_le {Ω : Set ℂ} {ω h : ℂ → ℂ} {C_h α M : ℝ≥0}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh : HolderOnWith C_h α h (frontier Ω))
    (hM : ∀ z ∈ Metric.ball 0 1, ‖deriv ω z‖ ≤ (M : ℝ)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.sphere 0 1) (hz₂ : z₂ ∈ Metric.sphere 0 1) :
    ‖h (caratheodoryExt Ω ω z₁) - h (caratheodoryExt Ω ω z₂)‖ ≤
      (C_h : ℝ) * (M : ℝ) ^ (α : ℝ) * ‖z₁ - z₂‖ ^ (α : ℝ) := by
  simpa only [Function.comp_apply, dist_eq_norm, NNReal.coe_mul, NNReal.coe_rpow] using
    (holderOnWith_comp_caratheodoryExt_sphere hΩ hωd hωb hh hM).dist_le hz₁ hz₂

/-- If `h` is `α`-Hölder on `frontier Ω` and `deriv ω` admits a continuous extension from
`ball 0 1` to `closedBall 0 1`, then `h ∘ caratheodoryExt Ω ω` is `α`-Hölder on `sphere 0 1`. -/
theorem exists_holderOnWith_comp_caratheodoryExt_of_continuousOn_deriv {Ω : Set ℂ}
    {ω h : ℂ → ℂ} {C_h α : ℝ≥0} (hΩ : TauCeti.IsJordanDomain Ω)
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hh : HolderOnWith C_h α h (frontier Ω))
    (hg : ∃ g : ℂ → ℂ, ContinuousOn g (Metric.closedBall 0 1) ∧
      Set.EqOn g (deriv ω) (Metric.ball 0 1)) :
    ∃ C : ℝ≥0, HolderOnWith C α (h ∘ caratheodoryExt Ω ω) (Metric.sphere 0 1) := by
  obtain ⟨g, hgc, hgeq⟩ := hg
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgc
  let M : ℝ≥0 := ⟨max B 0, le_max_right B 0⟩
  refine ⟨C_h * M ^ (α : ℝ), holderOnWith_comp_caratheodoryExt_sphere hΩ hωd hωb hh fun z hz ↦ ?_⟩
  calc ‖deriv ω z‖ = ‖g z‖ := by rw [← hgeq hz]
    _ ≤ B := hB z (ball_subset_closedBall hz)
    _ ≤ max B 0 := le_max_left B 0

/-! ### Conformal change-of-variables elliptic operator -/

/-- Numerator `∂ ∂̄ F + τ ∂((conj ω' / ω') ∂ F)` of the conformally pulled-back elliptic
operator. -/
noncomputable def diskPulledBackNumOp (ω : ℂ → ℂ) (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv F ζ 1) z 1 +
    (τ : ℂ) * TauCeti.wirtingerDeriv
      (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv F ζ 1) z 1

/-- Defining formula for `diskPulledBackNumOp`. -/
theorem diskPulledBackNumOp_def (ω : ℂ → ℂ) (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    diskPulledBackNumOp ω τ F z =
      TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv F ζ 1) z 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv
          (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv F ζ 1) z 1 := rfl

/-- Conformally pulled-back elliptic operator
`‖deriv ω z‖⁻² * [∂ ∂̄ F + τ ∂((conj ω' / ω') ∂ F)]`. -/
noncomputable def diskPulledBackOp (ω : ℂ → ℂ) (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ)⁻¹ * diskPulledBackNumOp ω τ F z

/-- Defining formula for `diskPulledBackOp`. -/
theorem diskPulledBackOp_def (ω : ℂ → ℂ) (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    diskPulledBackOp ω τ F z =
      ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ)⁻¹ * diskPulledBackNumOp ω τ F z := rfl

private lemma fderiv_comp_holomorphic_apply {f ω : ℂ → ℂ} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f (ω ζ)) (hω : DifferentiableAt ℂ ω ζ) (v : ℂ) :
    fderiv ℝ (f ∘ ω) ζ v = (deriv ω ζ * v) * TauCeti.wirtingerDeriv f (ω ζ) 1 +
      starRingEnd ℂ (deriv ω ζ * v) * TauCeti.conjWirtingerDeriv f (ω ζ) 1 := by
  have hd : HasFDerivAt ω
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv ω ζ) |>.restrictScalars ℝ) ζ :=
    hω.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [fderiv_comp ζ hf (hω.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hd.fderiv,
    TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
  simp [smul_eq_mul, mul_comm (deriv ω ζ)]

/-- Holomorphic chain rule for `TauCeti.wirtingerDeriv`:
`∂(f ∘ ω)(ζ) = ∂f(ω ζ) * ω'(ζ)`. -/
theorem wirtingerDeriv_comp_holomorphic_apply_one {f ω : ℂ → ℂ} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f (ω ζ)) (hω : DifferentiableAt ℂ ω ζ) :
    TauCeti.wirtingerDeriv (f ∘ ω) ζ 1 = TauCeti.wirtingerDeriv f (ω ζ) 1 * deriv ω ζ := by
  rw [TauCeti.wirtingerDeriv_apply, show Complex.I • (1 : ℂ) = Complex.I by simp,
    fderiv_comp_holomorphic_apply hf hω 1, fderiv_comp_holomorphic_apply hf hω Complex.I]
  simp only [mul_one, map_mul, Complex.conj_I, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Holomorphic chain rule for `TauCeti.conjWirtingerDeriv`:
`∂̄(f ∘ ω)(ζ) = ∂̄f(ω ζ) * conj(ω'(ζ))`. -/
theorem conjWirtingerDeriv_comp_holomorphic_apply_one {f ω : ℂ → ℂ} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f (ω ζ)) (hω : DifferentiableAt ℂ ω ζ) :
    TauCeti.conjWirtingerDeriv (f ∘ ω) ζ 1 =
      TauCeti.conjWirtingerDeriv f (ω ζ) 1 * starRingEnd ℂ (deriv ω ζ) := by
  rw [TauCeti.conjWirtingerDeriv_apply, show Complex.I • (1 : ℂ) = Complex.I by simp,
    fderiv_comp_holomorphic_apply hf hω 1, fderiv_comp_holomorphic_apply hf hω Complex.I]
  simp only [mul_one, map_mul, Complex.conj_I, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma wirtingerDeriv_conj_comp_holomorphic_apply_one {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    TauCeti.wirtingerDeriv (fun ζ ↦ starRingEnd ℂ (g ζ)) z 1 = 0 := by
  change TauCeti.wirtingerDeriv (Complex.conjCLE ∘ g) z 1 = 0
  rw [wirtingerDeriv_comp_holomorphic_apply_one Complex.conjCLE.differentiableAt hg,
    TauCeti.wirtingerDeriv_apply, Complex.conjCLE.fderiv]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one, map_one,
    Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma contDiffAt_wirtingerDeriv_apply_one {f : ℂ → ℂ} {m n : WithTop ℕ∞} {w : ℂ}
    (hf : ContDiffAt ℝ n f w) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun u ↦ TauCeti.wirtingerDeriv f u 1) w := by
  have hD : ContDiffAt ℝ m (fderiv ℝ f) w := hf.fderiv_right hmn
  have heq : (fun u ↦ TauCeti.wirtingerDeriv f u 1) =
      fun u ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f u 1 - Complex.I • fderiv ℝ f u (Complex.I • 1)) := by
    ext u; rw [TauCeti.wirtingerDeriv_apply]
  rw [heq]
  exact ((hD.clm_apply contDiffAt_const).sub
    ((hD.clm_apply contDiffAt_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

private lemma wirtingerDeriv_conj_deriv_mul_comp {U : Set ℂ} {G ω : ℂ → ℂ} {z : ℂ}
    (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hz : z ∈ U)
    (hG : DifferentiableAt ℝ G (ω z)) :
    TauCeti.wirtingerDeriv (fun ζ ↦ starRingEnd ℂ (deriv ω ζ) * G (ω ζ)) z 1 =
      ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ) * TauCeti.wirtingerDeriv G (ω z) 1 := by
  have hdω : DifferentiableAt ℂ ω z := (hω z hz).differentiableAt (hU.mem_nhds hz)
  have hdω' : DifferentiableAt ℂ (deriv ω) z :=
    ((hω.deriv hU) z hz).differentiableAt (hU.mem_nhds hz)
  have hc : DifferentiableAt ℝ (fun ζ ↦ starRingEnd ℂ (deriv ω ζ)) z :=
    Complex.conjCLE.differentiableAt.comp z (hdω'.restrictScalars ℝ)
  have hsmul := TauCeti.wirtingerDeriv_smul_apply hc (hG.comp z (hdω.restrictScalars ℝ)) 1
  simp only [Function.comp_apply, smul_eq_mul] at hsmul
  rw [hsmul, wirtingerDeriv_conj_comp_holomorphic_apply_one hdω', zero_mul, add_zero,
    wirtingerDeriv_comp_holomorphic_apply_one hG hdω,
    show starRingEnd ℂ (deriv ω z) * (TauCeti.wirtingerDeriv G (ω z) 1 * deriv ω z) =
      (deriv ω z * starRingEnd ℂ (deriv ω z)) * TauCeti.wirtingerDeriv G (ω z) 1 by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Conformal transformation of the mixed Wirtinger Laplacian `∂ ∂̄ (f ∘ ω)`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_comp_eq {U : Set ℂ} {f ω : ℂ → ℂ} {z : ℂ}
    (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hz : z ∈ U) (hf : ContDiffAt ℝ 2 f (ω z)) :
    TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv (f ∘ ω) ζ 1) z 1 =
      ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ) *
        TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) (ω z) 1 := by
  have hdω : DifferentiableAt ℂ ω z := (hω z hz).differentiableAt (hU.mem_nhds hz)
  have hev_f : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ f (ω ζ) :=
    hdω.continuousAt.eventually
      ((hf.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt two_ne_zero)
  have hev : (fun ζ ↦ TauCeti.conjWirtingerDeriv (f ∘ ω) ζ 1) =ᶠ[𝓝 z]
      fun ζ ↦ starRingEnd ℂ (deriv ω ζ) * TauCeti.conjWirtingerDeriv f (ω ζ) 1 := by
    filter_upwards [hU.mem_nhds hz, hev_f] with ζ hζU hζf
    rw [conjWirtingerDeriv_comp_holomorphic_apply_one hζf
      ((hω ζ hζU).differentiableAt (hU.mem_nhds hζU)), mul_comm]
  rw [hev.wirtingerDeriv_eq]
  exact wirtingerDeriv_conj_deriv_mul_comp hU hω hz
    ((hf.conjWirtingerDeriv_apply (m := 1) (by norm_num) 1).differentiableAt one_ne_zero)

/-- Conformal transformation of `∂((conj ω' / ω') ∂(f ∘ ω))` where `deriv ω z ≠ 0`. -/
theorem wirtingerDeriv_conformalPhase_mul_wirtingerDeriv_comp_eq {U : Set ℂ} {f ω : ℂ → ℂ}
    {z : ℂ} (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hz : z ∈ U)
    (hdz : deriv ω z ≠ 0) (hf : ContDiffAt ℝ 2 f (ω z)) :
    TauCeti.wirtingerDeriv
        (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv (f ∘ ω) ζ 1) z 1 =
      ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ) *
        TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv f w 1) (ω z) 1 := by
  have hdω : DifferentiableAt ℂ ω z := (hω z hz).differentiableAt (hU.mem_nhds hz)
  have hdω' : DifferentiableAt ℂ (deriv ω) z :=
    ((hω.deriv hU) z hz).differentiableAt (hU.mem_nhds hz)
  have hev_f : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ f (ω ζ) :=
    hdω.continuousAt.eventually
      ((hf.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt two_ne_zero)
  have hev : (fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv (f ∘ ω) ζ 1) =ᶠ[𝓝 z]
      fun ζ ↦ starRingEnd ℂ (deriv ω ζ) * TauCeti.wirtingerDeriv f (ω ζ) 1 := by
    filter_upwards [hU.mem_nhds hz, hev_f, hdω'.continuousAt.eventually_ne hdz]
      with ζ hζU hζf hζd
    rw [conformalPhase_def, wirtingerDeriv_comp_holomorphic_apply_one hζf
      ((hω ζ hζU).differentiableAt (hU.mem_nhds hζU))]
    field_simp [hζd]
  rw [hev.wirtingerDeriv_eq]
  exact wirtingerDeriv_conj_deriv_mul_comp hU hω hz
    ((contDiffAt_wirtingerDeriv_apply_one hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- Unweighted conformal change-of-variables identity
`‖deriv ω z‖² * perturbationEllipticOp τ f (ω z) = diskPulledBackNumOp ω τ (f ∘ ω) z`. -/
theorem norm_deriv_sq_mul_perturbationEllipticOp_eq_diskPulledBackNumOp {U : Set ℂ}
    {f ω : ℂ → ℂ} {z : ℂ} (τ : ℝ) (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hz : z ∈ U)
    (hdz : deriv ω z ≠ 0) (hf : ContDiffAt ℝ 2 f (ω z)) :
    ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ) * perturbationEllipticOp τ f (ω z) =
      diskPulledBackNumOp ω τ (f ∘ ω) z := by
  rw [diskPulledBackNumOp_def, perturbationEllipticOp_def,
    wirtingerDeriv_conjWirtingerDeriv_comp_eq hU hω hz hf,
    wirtingerDeriv_conformalPhase_mul_wirtingerDeriv_comp_eq hU hω hz hdz hf]
  ring

/-- Classical conformal change-of-variables identity
`perturbationEllipticOp τ f (ω z) = diskPulledBackOp ω τ (f ∘ ω) z` where `deriv ω z ≠ 0`. -/
theorem perturbationEllipticOp_comp_eq_diskPulledBackOp {U : Set ℂ} {f ω : ℂ → ℂ} {z : ℂ}
    (τ : ℝ) (hU : IsOpen U) (hω : DifferentiableOn ℂ ω U) (hz : z ∈ U)
    (hdz : deriv ω z ≠ 0) (hf : ContDiffAt ℝ 2 f (ω z)) :
    perturbationEllipticOp τ f (ω z) = diskPulledBackOp ω τ (f ∘ ω) z := by
  have hne : ((‖deriv ω z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdz))
  rw [diskPulledBackOp_def,
    ← norm_deriv_sq_mul_perturbationEllipticOp_eq_diskPulledBackNumOp τ hU hω hz hdz hf,
    inv_mul_cancel_left₀ hne]

/-! ### Compactly supported test-function pullback to the unit disk -/

/-- Pullback of a test function `φ : ℂ → ℂ` along `ω : ℂ → ℂ` to `ball 0 1`, extended by zero. -/
noncomputable def pullbackTestFun (ω φ : ℂ → ℂ) : ℂ → ℂ :=
  (Metric.ball (0 : ℂ) 1).indicator (φ ∘ ω)

/-- Defining formula for `pullbackTestFun`. -/
theorem pullbackTestFun_def (ω φ : ℂ → ℂ) :
    pullbackTestFun ω φ = (Metric.ball (0 : ℂ) 1).indicator (φ ∘ ω) := rfl

/-- On `ball 0 1`, `pullbackTestFun ω φ z = φ (ω z)`. -/
theorem pullbackTestFun_of_mem_ball {ω φ : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    pullbackTestFun ω φ z = φ (ω z) := Set.indicator_of_mem hz _

/-- For `‖z‖ < 1`, `pullbackTestFun ω φ z = φ (ω z)`. -/
@[simp] theorem pullbackTestFun_of_norm_lt_one {ω φ : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ < 1) :
    pullbackTestFun ω φ z = φ (ω z) := Set.indicator_of_mem (mem_ball_zero_iff.mpr hz) _

/-- Outside `ball 0 1`, `pullbackTestFun ω φ z = 0`. -/
theorem pullbackTestFun_of_notMem_ball {ω φ : ℂ → ℂ} {z : ℂ} (hz : z ∉ Metric.ball 0 1) :
    pullbackTestFun ω φ z = 0 := Set.indicator_of_notMem hz _

private lemma exists_compact_ball_superset_support_pullbackTestFun {Ω : Set ℂ} {ω φ : ℂ → ℂ}
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧ tsupport (pullbackTestFun ω φ) ⊆ K := by
  let K : Set ℂ := Function.invFunOn ω (Metric.ball 0 1) '' tsupport φ
  have hinv : DifferentiableOn ℂ (Function.invFunOn ω (Metric.ball 0 1)) Ω :=
    hωb.image_eq ▸ hωd.invFunOn isOpen_ball hωb.injOn
  have hKc : IsCompact K := hφ_supp.image_of_continuousOn (hinv.continuousOn.mono hφ_sub)
  have hKb : K ⊆ Metric.ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩; exact hωb.surjOn.mapsTo_invFunOn (hφ_sub hw)
  have hsupp : Function.support (pullbackTestFun ω φ) ⊆ K := fun z hz ↦ by
    rw [Function.mem_support, pullbackTestFun_def, Set.indicator_apply_ne_zero] at hz
    exact ⟨ω z, subset_tsupport φ hz.2, hωb.injOn.leftInvOn_invFunOn hz.1⟩
  exact ⟨K, hKc, hKb, closure_minimal hsupp hKc.isClosed⟩

/-- If `φ` has compact support in `Ω`, `tsupport (pullbackTestFun ω φ) ⊆ ball 0 1`. -/
theorem tsupport_pullbackTestFun_subset_ball {Ω : Set ℂ} {ω φ : ℂ → ℂ}
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    tsupport (pullbackTestFun ω φ) ⊆ Metric.ball 0 1 :=
  let ⟨_, _, hKb, hsub⟩ := exists_compact_ball_superset_support_pullbackTestFun hωd hωb hφ_supp
    hφ_sub
  hsub.trans hKb

/-- If `φ` has compact support in `Ω`, `pullbackTestFun ω φ` has compact support. -/
theorem hasCompactSupport_pullbackTestFun {Ω : Set ℂ} {ω φ : ℂ → ℂ}
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    HasCompactSupport (pullbackTestFun ω φ) :=
  let ⟨_, hKc, _, hsub⟩ := exists_compact_ball_superset_support_pullbackTestFun hωd hωb hφ_supp
    hφ_sub
  hKc.of_isClosed_subset (isClosed_tsupport _) hsub

/-- If `φ` is `C^n` with compact support in `Ω`, `pullbackTestFun ω φ` is globally `C^n` on `ℂ`. -/
theorem contDiff_pullbackTestFun {Ω : Set ℂ} {ω φ : ℂ → ℂ} {n : WithTop ℕ∞}
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hφ : ContDiff ℝ n φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ContDiff ℝ n (pullbackTestFun ω φ) := by
  have htsupp := tsupport_pullbackTestFun_subset_ball hωd hωb hφ_supp hφ_sub
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · have hωs : ContDiffAt ℝ n ω z :=
      ((hωd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    have hev : pullbackTestFun ω φ =ᶠ[𝓝 z] φ ∘ ω := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ using pullbackTestFun_of_mem_ball hζ
    exact (hφ.contDiffAt.comp z hωs).congr_of_eventuallyEq hev
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (htsupp h))

private lemma tsupport_conformalPhase_mul_wirtingerDeriv_subset {ω g : ℂ → ℂ} :
    tsupport (fun z ↦ conformalPhase ω z * TauCeti.wirtingerDeriv g z 1) ⊆ tsupport g := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport g)
  by_contra hnot; apply hz; dsimp only
  rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]
  simp

/-- The weighted derivative `z ↦ conformalPhase ω z * ∂(pullbackTestFun ω φ)(z)` has `tsupport`
contained in `ball 0 1`. -/
theorem tsupport_conformalPhase_mul_wirtingerDeriv_pullbackTestFun_subset_ball {Ω : Set ℂ}
    {ω φ : ℂ → ℂ} (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω) :
    tsupport (fun z ↦ conformalPhase ω z *
      TauCeti.wirtingerDeriv (pullbackTestFun ω φ) z 1) ⊆ Metric.ball 0 1 :=
  tsupport_conformalPhase_mul_wirtingerDeriv_subset.trans
    (tsupport_pullbackTestFun_subset_ball hωd hωb hφ_supp hφ_sub)

/-- The weighted derivative `z ↦ conformalPhase ω z * ∂(pullbackTestFun ω φ)(z)` has compact
support. -/
theorem hasCompactSupport_conformalPhase_mul_wirtingerDeriv_pullbackTestFun {Ω : Set ℂ}
    {ω φ : ℂ → ℂ} (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ω) :
    HasCompactSupport (fun z ↦ conformalPhase ω z *
      TauCeti.wirtingerDeriv (pullbackTestFun ω φ) z 1) :=
  (hasCompactSupport_pullbackTestFun hωd hωb hφ_supp hφ_sub).of_isClosed_subset
    (isClosed_tsupport _) tsupport_conformalPhase_mul_wirtingerDeriv_subset

/-- For `φ ∈ C_c^2(Ω)`, `z ↦ conformalPhase ω z * ∂(pullbackTestFun ω φ)(z)` is globally `C^1` on
`ℂ`. -/
theorem contDiff_conformalPhase_mul_wirtingerDeriv_pullbackTestFun {Ω : Set ℂ} {ω φ : ℂ → ℂ}
    (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ContDiff ℝ 1 (fun z ↦ conformalPhase ω z *
      TauCeti.wirtingerDeriv (pullbackTestFun ω φ) z 1) := by
  let ϕ := pullbackTestFun ω φ
  have hϕ : ContDiff ℝ 2 ϕ := contDiff_pullbackTestFun hωd hωb hφ hφ_supp hφ_sub
  have htsupp :=
    tsupport_conformalPhase_mul_wirtingerDeriv_pullbackTestFun_subset_ball hωd hωb hφ_supp hφ_sub
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · have hd_holo : DifferentiableOn ℂ (deriv ω) (Metric.ball 0 1) := hωd.deriv isOpen_ball
    have hd_smooth : ContDiffAt ℝ 1 (deriv ω) z :=
      ((hd_holo.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    have hinv_holo : DifferentiableOn ℂ (fun ζ ↦ (deriv ω ζ)⁻¹) (Metric.ball 0 1) :=
      hd_holo.inv fun ζ hζ ↦ TauCeti.deriv_ne_zero_of_injOn hωd isOpen_ball hωb.injOn hζ
    have hinv_smooth : ContDiffAt ℝ 1 (fun ζ ↦ (deriv ω ζ)⁻¹) z :=
      ((hinv_holo.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    have hconj := Complex.conjCLE.contDiff.contDiffAt.comp z hd_smooth
    have hphase : ContDiffAt ℝ 1 (conformalPhase ω) z :=
      (hconj.smul hinv_smooth).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ζ ↦ by simp [conformalPhase_def, div_eq_mul_inv])
    exact hphase.smul (contDiffAt_wirtingerDeriv_apply_one hϕ.contDiffAt (m := 1) (by norm_num))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (htsupp h))

/-- On `ball 0 1`, `diskPulledBackNumOp ω τ (pullbackTestFun ω φ)` agrees with
`diskPulledBackNumOp ω τ (φ ∘ ω)`. -/
theorem diskPulledBackNumOp_pullbackTestFun_eqOn_ball (ω : ℂ → ℂ) (τ : ℝ) (φ : ℂ → ℂ) :
    Set.EqOn (diskPulledBackNumOp ω τ (pullbackTestFun ω φ))
      (diskPulledBackNumOp ω τ (φ ∘ ω)) (Metric.ball 0 1) := by
  intro z hz
  have hev_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, pullbackTestFun ω φ =ᶠ[𝓝 ζ] φ ∘ ω := fun ζ hζ ↦ by
    filter_upwards [isOpen_ball.mem_nhds hζ] with u hu using pullbackTestFun_of_mem_ball hu
  have h1 : (fun ζ ↦ TauCeti.conjWirtingerDeriv (pullbackTestFun ω φ) ζ 1) =ᶠ[𝓝 z]
      fun ζ ↦ TauCeti.conjWirtingerDeriv (φ ∘ ω) ζ 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    exact (hev_eq ζ hζ).conjWirtingerDeriv_eq ▸ rfl
  have h2 : (fun ζ ↦ conformalPhase ω ζ *
        TauCeti.wirtingerDeriv (pullbackTestFun ω φ) ζ 1) =ᶠ[𝓝 z]
      fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv (φ ∘ ω) ζ 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    exact (hev_eq ζ hζ).wirtingerDeriv_eq ▸ rfl
  rw [diskPulledBackNumOp_def, diskPulledBackNumOp_def, h1.wirtingerDeriv_eq, h2.wirtingerDeriv_eq]

/-- For `φ ∈ C_c^2(Ω)`, `diskPulledBackNumOp ω τ (pullbackTestFun ω φ)` is continuous on `ℂ`,
has compact support, and has topological support inside `ball 0 1`. -/
theorem continuous_and_hasCompactSupport_diskPulledBackNumOp_pullbackTestFun {Ω : Set ℂ}
    {ω φ : ℂ → ℂ} (τ : ℝ) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Continuous (diskPulledBackNumOp ω τ (pullbackTestFun ω φ)) ∧
      HasCompactSupport (diskPulledBackNumOp ω τ (pullbackTestFun ω φ)) ∧
      tsupport (diskPulledBackNumOp ω τ (pullbackTestFun ω φ)) ⊆ Metric.ball 0 1 := by
  let ϕ := pullbackTestFun ω φ
  let ψ := fun ζ ↦ conformalPhase ω ζ * TauCeti.wirtingerDeriv ϕ ζ 1
  have hϕ : ContDiff ℝ 2 ϕ := contDiff_pullbackTestFun hωd hωb hφ hφ_supp hφ_sub
  have hψ : ContDiff ℝ 1 ψ :=
    contDiff_conformalPhase_mul_wirtingerDeriv_pullbackTestFun hωd hωb hφ hφ_supp hφ_sub
  have hc1 : Continuous (fun z ↦ TauCeti.wirtingerDeriv
      (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1) :=
    continuous_iff_continuousAt.mpr fun z ↦ (contDiffAt_wirtingerDeriv_apply_one
      (hϕ.contDiffAt.conjWirtingerDeriv_apply (m := 1) (by norm_num) 1)
      (m := 0) (by norm_num)).continuousAt
  have hc2 : Continuous (fun z ↦ TauCeti.wirtingerDeriv ψ z 1) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (contDiffAt_wirtingerDeriv_apply_one hψ.contDiffAt (m := 0) (by norm_num)).continuousAt
  have hcont : Continuous fun z ↦ diskPulledBackNumOp ω τ ϕ z := by
    simp_rw [diskPulledBackNumOp_def]; exact hc1.add (continuous_const.mul hc2)
  have hsub_ϕ : tsupport (diskPulledBackNumOp ω τ ϕ) ⊆ tsupport ϕ := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport ϕ)
    by_contra hnot; apply hz
    have hev1 : (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport ϕ).isOpen_compl.mem_nhds hnot] with ζ hζ
      rw [(notMem_tsupport_iff_eventuallyEq.mp hζ).conjWirtingerDeriv_eq,
        TauCeti.conjWirtingerDeriv_apply]; simp
    have hev2 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp
      fun h ↦ hnot (tsupport_conformalPhase_mul_wirtingerDeriv_subset h)
    rw [diskPulledBackNumOp_def, hev1.wirtingerDeriv_eq, hev2.wirtingerDeriv_eq,
      TauCeti.wirtingerDeriv_apply]; simp
  exact ⟨hcont,
    (hasCompactSupport_pullbackTestFun hωd hωb hφ_supp hφ_sub).of_isClosed_subset
      (isClosed_tsupport _) hsub_ϕ,
    hsub_ϕ.trans (tsupport_pullbackTestFun_subset_ball hωd hωb hφ_supp hφ_sub)⟩

/-- Conformal pullback of the distributional elliptic pairing from `Ω` to `unitDisk`:
`∫ w in Ω, f w * perturbationEllipticOp τ φ w =
  ∫ z in unitDisk, f (ω z) * diskPulledBackNumOp ω τ (pullbackTestFun ω φ) z`. -/
theorem setIntegral_mul_perturbationEllipticOp_eq_unitDisk {Ω : Set ℂ} {ω φ : ℂ → ℂ} (τ : ℝ)
    (f : ℂ → ℂ) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hφ : ContDiff ℝ 2 φ) :
    ∫ w in Ω, f w * perturbationEllipticOp τ φ w =
      ∫ z in (unitDisk : Set ℂ), f (ω z) * diskPulledBackNumOp ω τ (pullbackTestFun ω φ) z := by
  rw [← hωb.image_eq, unitDisk_def, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ (hωd z hz).differentiableAt (isOpen_ball.mem_nhds hz)) measurableSet_ball
    hωb.injOn]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hd : deriv ω z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hωd isOpen_ball hωb.injOn hz
  rw [Complex.real_smul, ← mul_left_comm (f (ω z)),
    norm_deriv_sq_mul_perturbationEllipticOp_eq_diskPulledBackNumOp τ isOpen_ball hωd hz hd
      hφ.contDiffAt,
    ← diskPulledBackNumOp_pullbackTestFun_eqOn_ball ω τ φ hz]

end Papers.arxiv_2105_13063
end
