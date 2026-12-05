module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez, Sabrina Francesca
   Pellegrino, "Computation of Eigenvalues for Nonlocal Models by Spectral Methods",
   arXiv:2105.14483v2, https://arxiv.org/abs/2105.14483. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.PDE.Nonlocal
public import PaperLib.Analysis.PDE.NonlocalDispersal
public import PaperLib.Analysis.Spectral.HilbertInertia
public import PaperLib.Analysis.Spectral.VariationalInertia
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Order.Northcott.Enumeration

/-!
# Variational Theory and Spectral Formulation of One-Dimensional Nonlocal Peridynamics

Formalization of Sections 1 and 2 of L. Lopez and S. F. Pellegrino, *Computation of Eigenvalues
for Nonlocal Models by Spectral Methods* (`arXiv:2105.14483v2`), under standard Lean axioms.

## Source correspondence & errata

* Corresponds to `arXiv:2105.14483v2`, Sections 1 and 2 (`\eqref{eq:Lf}`, `\eqref{eq:f}`,
  `\eqref{eq:LC}`, `\eqref{eq:eigpb}`, Lemma 1 `\eqref{eq:pp}`, Theorem 1, `\eqref{eq:variat}`,
  Remark 1, Definition 1 `\eqref{eq:RQ}`, Theorem 2 `\label{th:minmax}`).
* Definition 1 (`\eqref{eq:RQ}`) and Theorem 2 (`\label{th:minmax}`) omit the minus sign between
  `\eqref{eq:eigpb}` ($-\mathcal{L}w = \lambda w$) and `\eqref{eq:RQ}`: the un-negated pairing
  $(\mathcal{L}w, w) / \|w\|_{L^2(\Omega)}^2$ evaluates to $-\lambda \le 0$ rather than
  $+\lambda \ge 0$ (`witness_periodicTrig_eigenpair_and_raw_sign_discrepancy`).
* On bounded $\Omega$ with constant-horizon micromodulus, $-\mathcal{L} = M_b - K$ is bounded.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2105_14483
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology
private lemma ae_prod_pair {Ω : Set ℝ} {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict Ω] g) :
    ∀ᵐ z : ℝ × ℝ ∂((volume.restrict Ω).prod (volume.restrict Ω)), f z.1 = g z.1 ∧ f z.2 = g z.2 :=
  ((Measure.quasiMeasurePreserving_fst (β := ℝ) (ν := volume.restrict Ω)).tendsto_ae.eventually
    h).and ((Measure.quasiMeasurePreserving_snd (α := ℝ)
      (μ := volume.restrict Ω)).tendsto_ae.eventually h)

/-! ### Section 1: Horizon Ball, Micromodulus, and Nonlocal Peridynamic Operators -/
section MicromodulusAndOperators
/-- Domain-restricted horizon ball `\Omega \cap B_\delta(x)`. -/
def peridynamicBall (Ω : Set ℝ) (δ x : ℝ) : Set ℝ := Ω ∩ Metric.closedBall x δ
@[simp, grind =] theorem mem_peridynamicBall_iff {Ω : Set ℝ} {δ x x' : ℝ} :
    x' ∈ peridynamicBall Ω δ x ↔ x' ∈ Ω ∧ |x' - x| ≤ δ := by
  simp [peridynamicBall, Metric.mem_closedBall, Real.dist_eq]
theorem peridynamicBall_subset (Ω : Set ℝ) (δ x : ℝ) : peridynamicBall Ω δ x ⊆ Ω :=
  Set.inter_subset_left
/-- General nonlinear peridynamic operator `\mathcal{L}_f` and separable force `C(ξ) η`. -/
def generalPeridynamicOp (Ω : Set ℝ) (δ : ℝ) (f : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in peridynamicBall Ω δ x, f (x' - x) (w x' - w x)
@[simp, grind =] theorem generalPeridynamicOp_apply (Ω : Set ℝ) (δ : ℝ) (f : ℝ → ℝ → ℝ)
    (w : ℝ → ℝ) (x : ℝ) :
    generalPeridynamicOp Ω δ f w x = ∫ x' in peridynamicBall Ω δ x, f (x' - x) (w x' - w x) := rfl
/-- Separable pairwise force `f(ξ, η) = C(ξ) η`. -/
def separablePairwiseForce (C : ℝ → ℝ) (ξ η : ℝ) : ℝ := C ξ * η
@[simp, grind =] theorem separablePairwiseForce_apply (C : ℝ → ℝ) (ξ η : ℝ) :
    separablePairwiseForce C ξ η = C ξ * η := rfl
/-- Bounded measurable even nonnegative kernel `C : ℝ → ℝ`. -/
def IsBoundedEvenNonnegKernel (C : ℝ → ℝ) : Prop :=
  Measurable C ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, 0 ≤ C ξ) ∧ ∃ M, ∀ ξ, C ξ ≤ M
@[grind =] theorem isBoundedEvenNonnegKernel_iff {C : ℝ → ℝ} : IsBoundedEvenNonnegKernel C ↔
    Measurable C ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, 0 ≤ C ξ) ∧ ∃ M, ∀ ξ, C ξ ≤ M := Iff.rfl
theorem IsBoundedEvenNonnegKernel.measurable {C : ℝ → ℝ} (h : IsBoundedEvenNonnegKernel C) :
    Measurable C := h.1
theorem IsBoundedEvenNonnegKernel.even {C : ℝ → ℝ} (h : IsBoundedEvenNonnegKernel C) (ξ : ℝ) :
    C (-ξ) = C ξ := h.2.1 ξ
theorem IsBoundedEvenNonnegKernel.nonneg {C : ℝ → ℝ} (h : IsBoundedEvenNonnegKernel C) (ξ : ℝ) :
    0 ≤ C ξ := h.2.2.1 ξ
theorem IsBoundedEvenNonnegKernel.exists_bound {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) :
    ∃ M, 0 ≤ M ∧ ∀ ξ, |C ξ| ≤ M :=
  let ⟨M, hM⟩ := hC.2.2.2; ⟨max M 0, le_max_right M 0, fun ξ ↦ by
    rw [abs_of_nonneg (hC.nonneg ξ)]; exact (hM ξ).trans (le_max_left M 0)⟩
/-- Micromodulus hypothesis: `δ > 0`, `C ∈ C¹(ℝ)`, even, nonnegative, supported in `[-δ, δ]`,
and strictly positive somewhere in `(-δ, δ)`. -/
def IsMicromodulus (δ : ℝ) (C : ℝ → ℝ) : Prop :=
  0 < δ ∧ ContDiff ℝ 1 C ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, 0 ≤ C ξ) ∧
    (∀ ξ, δ < |ξ| → C ξ = 0) ∧ (∃ ξ, |ξ| < δ ∧ 0 < C ξ)
@[grind =] theorem isMicromodulus_iff {δ : ℝ} {C : ℝ → ℝ} : IsMicromodulus δ C ↔
    0 < δ ∧ ContDiff ℝ 1 C ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, 0 ≤ C ξ) ∧
      (∀ ξ, δ < |ξ| → C ξ = 0) ∧ (∃ ξ, |ξ| < δ ∧ 0 < C ξ) := Iff.rfl
theorem IsMicromodulus.exists_pos_bound {δ : ℝ} {C : ℝ → ℝ} (hC : IsMicromodulus δ C) :
    ∃ M, 0 < M ∧ ∀ ξ, |C ξ| ≤ M := by
  have hδ := hC.1
  obtain ⟨ξm, _, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc (-δ) δ)).exists_isMaxOn
    ⟨0, by linarith, by linarith⟩ hC.2.1.continuous.continuousOn
  obtain ⟨ξ₀, hξ₀_lt, hξ₀_pos⟩ := hC.2.2.2.2.2
  refine ⟨C ξm, hξ₀_pos.trans_le (hmax (abs_lt.mp hξ₀_lt |>.imp le_of_lt le_of_lt)), fun ξ ↦ ?_⟩
  rw [abs_of_nonneg (hC.2.2.2.1 ξ)]; by_cases hle : |ξ| ≤ δ
  · exact hmax (abs_le.mp hle)
  · rw [hC.2.2.2.2.1 ξ (lt_of_not_ge hle)]; exact hC.2.2.2.1 ξm
theorem IsMicromodulus.isBoundedEvenNonnegKernel {δ : ℝ} {C : ℝ → ℝ} (hC : IsMicromodulus δ C) :
    IsBoundedEvenNonnegKernel C :=
  let ⟨M, _, hM⟩ := hC.exists_pos_bound
  ⟨hC.2.1.continuous.measurable, hC.2.2.1, hC.2.2.2.1, M, fun ξ ↦ (le_abs_self _).trans (hM ξ)⟩
theorem IsMicromodulus.horizonIntegral_pos {δ : ℝ} {C : ℝ → ℝ} (hC : IsMicromodulus δ C) :
    0 < ∫ y in Metric.closedBall (0 : ℝ) δ, C y := by
  have hδ := hC.1; obtain ⟨ξ₀, hξ₀_lt, hξ₀_pos⟩ := hC.2.2.2.2.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const hC.2.1.continuous)) ξ₀
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hξ₀_lt, hξ₀_pos⟩
  have hsub := hr_sub.trans (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
  have hI : IntegrableOn C (Metric.closedBall (0 : ℝ) δ) volume :=
    hC.2.1.continuous.continuousOn.integrableOn_Icc.mono_set fun x hx ↦
      abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hI (ae_of_all _ hC.2.2.2.1) (ae_of_all _ hsub))
  have hpos : 0 < volume (Metric.ball ξ₀ r) := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by positivity)
  exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_ball
    fun y hy ↦ (hr_sub hy).2.le) (hI.mono_set hsub)).mpr
      (by rwa [Set.inter_eq_right.mpr fun y hy ↦ (hr_sub hy).2.ne'])
/-- Truncated symmetric kernel `C(x' - x)` on `|x - x'| ≤ δ` and linear operator `𝓛`. -/
def peridynamicKernel (δ : ℝ) (C : ℝ → ℝ) (x x' : ℝ) : ℝ := if |x - x'| ≤ δ then C (x' - x) else 0
@[simp, grind =] theorem peridynamicKernel_apply (δ : ℝ) (C : ℝ → ℝ) (x x' : ℝ) :
    peridynamicKernel δ C x x' = if |x - x'| ≤ δ then C (x' - x) else 0 := rfl
theorem peridynamicKernel_eq_of_supp {δ : ℝ} {C : ℝ → ℝ} (hsupp : ∀ ξ, δ < |ξ| → C ξ = 0)
    (x x' : ℝ) : peridynamicKernel δ C x x' = C (x' - x) := by
  rw [peridynamicKernel_apply]; split_ifs
  exacts [rfl, (hsupp (x' - x) (by rwa [abs_sub_comm, ← not_le])).symm]
theorem isSymmetricNonnegKernel_peridynamicKernel (δ : ℝ) {C : ℝ → ℝ} (heven : ∀ ξ, C (-ξ) = C ξ)
    (hnonneg : ∀ ξ, 0 ≤ C ξ) : TauCeti.PDE.IsSymmetricNonnegKernel (peridynamicKernel δ C) :=
  ⟨fun x y ↦ by simp only [peridynamicKernel_apply, abs_sub_comm x y]; split_ifs
    <;> [rw [← neg_sub x y, heven]; rfl],
   fun x y ↦ by simp only [peridynamicKernel_apply]; split_ifs <;> [exact hnonneg _; exact le_rfl]⟩
theorem measurable_uncurry_peridynamicKernel (δ : ℝ) {C : ℝ → ℝ} (hC : Measurable C) :
    Measurable (Function.uncurry (peridynamicKernel δ C)) :=
  Measurable.ite (measurableSet_le (continuous_fst.sub continuous_snd).abs.measurable
    measurable_const) (hC.comp (measurable_snd.sub measurable_fst)) measurable_const
/-- Linear nonlocal peridynamic integral operator `𝓛 w(x)`. -/
def peridynamicOp (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in peridynamicBall Ω δ x, C (x' - x) * (w x' - w x)
@[simp, grind =] theorem peridynamicOp_apply (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) :
    peridynamicOp Ω δ C w x = ∫ x' in peridynamicBall Ω δ x, C (x' - x) * (w x' - w x) := rfl
theorem generalPeridynamicOp_separablePairwiseForce (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x
    : ℝ) : generalPeridynamicOp Ω δ (separablePairwiseForce C) w x = peridynamicOp Ω δ C w x := rfl
theorem peridynamicOp_eq_neg_nonlocalOperator (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) :
    peridynamicOp Ω δ C w x =
      -TauCeti.PDE.nonlocalOperator (volume.restrict Ω) (peridynamicKernel δ C) w x := by
  rw [peridynamicOp_apply, TauCeti.PDE.nonlocalOperator_apply, ← integral_neg, peridynamicBall,
    Set.inter_comm, ← Measure.restrict_restrict measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_); dsimp only
  by_cases hx' : x' ∈ Metric.closedBall x δ
  · have hle : |x - x'| ≤ δ := by
      rw [abs_sub_comm]; simpa [Metric.mem_closedBall, Real.dist_eq] using hx'
    simp only [Set.indicator_of_mem hx', peridynamicKernel_apply, hle, ↓reduceIte]; ring
  · have hnot : ¬ |x - x'| ≤ δ := by
      rw [abs_sub_comm]; simpa [Metric.mem_closedBall, Real.dist_eq] using hx'
    simp only [Set.indicator_of_notMem hx', peridynamicKernel_apply, hnot, ↓reduceIte]; ring
theorem peridynamicOp_const (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (c x : ℝ) :
    peridynamicOp Ω δ C (fun _ ↦ c) x = 0 := by simp [peridynamicOp_apply]
theorem peridynamicOp_smul (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    peridynamicOp Ω δ C (c • w) x = c * peridynamicOp Ω δ C w x := by
  rw [peridynamicOp_apply, peridynamicOp_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x' ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
theorem peridynamicOp_add {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {w₁ w₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : IntegrableOn (fun x' ↦ C (x' - x) * (w₁ x' - w₁ x)) (peridynamicBall Ω δ x) volume)
    (h₂ : IntegrableOn (fun x' ↦ C (x' - x) * (w₂ x' - w₂ x)) (peridynamicBall Ω δ x) volume) :
    peridynamicOp Ω δ C (w₁ + w₂) x = peridynamicOp Ω δ C w₁ x + peridynamicOp Ω δ C w₂ x := by
  rw [peridynamicOp_apply, peridynamicOp_apply, peridynamicOp_apply, ← integral_add h₁ h₂]
  exact integral_congr_ae (ae_of_all _ fun x' ↦ by simp only [Pi.add_apply]; ring)
/-- Classical eigenvalue problem `-𝓛 w(x) = λ w(x)` on `Ω` with `w` nontrivial on `Ω`. -/
def IsClassicalEigenpair (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (lam : ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, -peridynamicOp Ω δ C w x = lam * w x) ∧ ∃ x ∈ Ω, w x ≠ 0
@[grind =] theorem isClassicalEigenpair_iff {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {lam : ℝ} {w : ℝ → ℝ} :
    IsClassicalEigenpair Ω δ C lam w ↔
      (∀ x ∈ Ω, -peridynamicOp Ω δ C w x = lam * w x) ∧ ∃ x ∈ Ω, w x ≠ 0 := Iff.rfl
private lemma contDiff_one_ite_abs_le {δ : ℝ} (hδ : 0 < δ) {g g' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt
    g (g' t) t) (hg' : Continuous g') (hg_pos : g δ = 0) (hg_neg : g (-δ) = 0) (hg'_pos : g' δ = 0)
    (hg'_neg : g' (-δ) = 0) : ContDiff ℝ 1 (fun ξ ↦ if |ξ| ≤ δ then g ξ else 0) := by
  let f : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ δ then g ξ else 0
  let f' : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ δ then g' ξ else 0
  have hderiv_f (ξ : ℝ) : HasDerivAt f (f' ξ) ξ := by
    rcases lt_trichotomy |ξ| δ with hlt | heq | hgt
    · exact ((hderiv ξ).congr_of_eventuallyEq (by filter_upwards
        [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy; simp [f, hy.le])
        |>.congr_deriv (by simp [f', hlt.le]))
    · have hg0 : g ξ = 0 := by rcases abs_eq hδ.le |>.mp heq with rfl | rfl <;> assumption
      have hg'0 : g' ξ = 0 := by rcases abs_eq hδ.le |>.mp heq with rfl | rfl <;> assumption
      rw [show f' ξ = 0 by simp [f', heq, hg'0], hasDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hg'.continuousAt c hc
      filter_upwards [Metric.ball_mem_nhds ξ hr] with y hy
      rw [show f ξ = 0 by simp [f, heq, hg0], sub_zero, smul_zero, sub_zero]
      by_cases hy_le : |y| ≤ δ
      · rw [show f y = g y by simp [f, hy_le], ← sub_zero (g y), ← hg0]
        exact (convex_ball ξ r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (hderiv t).hasDerivWithinAt)
          (fun t ht ↦ by simpa [hg'0] using (hball ht).le) (Metric.mem_ball_self hr) hy
      · rw [show f y = 0 by simp [f, hy_le], norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)
    · exact ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
        simp [f, not_le.mpr hy]) |>.congr_deriv (by simp [f', not_le.mpr hgt]))
  have hcont_f' : Continuous f' := by
    have hunion : {ξ : ℝ | |ξ| ≤ δ} ∪ {ξ : ℝ | δ ≤ |ξ|} = Set.univ := by ext ξ; simp [le_total]
    refine continuousOn_univ.mp (hunion ▸ (hg'.continuousOn.congr fun ξ hξ ↦ by
      simp [f', mem_ofPred_eq.mp hξ]).union_of_isClosed ((continuousOn_const (c := (0 : ℝ))).congr
      fun ξ hξ ↦ ?_) (isClosed_le continuous_abs continuous_const)
      (isClosed_le continuous_const continuous_abs))
    rcases eq_or_lt_of_le (mem_ofPred_eq.mp hξ) with heq | hlt
    · rcases abs_eq hδ.le |>.mp heq.symm with rfl | rfl <;> simp [f', hg'_pos, hg'_neg]
    · simp [f', not_le.mpr hlt]
  exact contDiff_one_iff_deriv.mpr ⟨fun ξ ↦ (hderiv_f ξ).differentiableAt,
    by convert hcont_f' using 1; ext ξ; exact (hderiv_f ξ).deriv⟩
/-- Concrete $C^1$ quartic bump micromodulus `if |ξ| ≤ δ then (δ^2 - ξ^2)^2 else 0`. -/
def quarticBumpMicromodulus (δ ξ : ℝ) : ℝ := if |ξ| ≤ δ then (δ ^ 2 - ξ ^ 2) ^ 2 else 0
@[simp, grind =] theorem quarticBumpMicromodulus_apply (δ ξ : ℝ) :
    quarticBumpMicromodulus δ ξ = if |ξ| ≤ δ then (δ ^ 2 - ξ ^ 2) ^ 2 else 0 := rfl
theorem isMicromodulus_quarticBumpMicromodulus {δ : ℝ} (hδ : 0 < δ) :
    IsMicromodulus δ (quarticBumpMicromodulus δ) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (δ ^ 2 - s ^ 2) ^ 2)
      (-4 * t * (δ ^ 2 - t ^ 2)) t := fun t ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ δ ^ 2 - s ^ 2) (-2 * t) t := by
      simpa using (hasDerivAt_const t (δ ^ 2)).fun_sub (hasDerivAt_pow 2 t)
    have hd_eq : ((2 : ℕ) : ℝ) * (δ ^ 2 - t ^ 2) ^ (2 - 1) * (-2 * t) =
        -4 * t * (δ ^ 2 - t ^ 2) := by norm_num; ring
    exact ((hasDerivAt_pow 2 (δ ^ 2 - t ^ 2)).comp t hinner).congr_deriv hd_eq
  have hcd := contDiff_one_ite_abs_le hδ hderiv ((continuous_const.mul continuous_id).mul
    (continuous_const.sub (continuous_pow 2))) (by ring) (by ring) (by ring) (by ring)
  refine ⟨hδ, hcd, fun ξ ↦ by simp [abs_neg], fun ξ ↦ ?_, fun ξ hξ ↦ ?_, 0, by simpa using hδ, ?_⟩
  · rw [quarticBumpMicromodulus_apply]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  · rw [quarticBumpMicromodulus_apply]; split_ifs with h <;> [linarith; rfl]
  · rw [quarticBumpMicromodulus_apply]; split_ifs with h
    exacts [sq_pos_of_pos (by nlinarith), (h (by simpa using hδ.le)).elim]
end MicromodulusAndOperators

/-! ### Section 2: Nonlocal Integration by Parts and Unbundled Pairings -/
section NonlocalIntegrationByParts
/-- Unbundled nonlocal Dirichlet pairing `(-𝓛 w, v)` and energetic pairing `(𝓛 w, v)`. -/
def peridynamicDirichletPairing (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  TauCeti.PDE.nonlocalDirichletForm (volume.restrict Ω) (peridynamicKernel δ C) w v
/-- Unbundled nonlocal energetic pairing `(𝓛 w, v) = -a_C(w, v)`. -/
def peridynamicEnergeticPairing (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  -peridynamicDirichletPairing Ω δ C w v
theorem peridynamicDirichletPairing_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w v : ℝ → ℝ) :
    peridynamicDirichletPairing Ω δ C w v =
      TauCeti.PDE.nonlocalDirichletForm (volume.restrict Ω) (peridynamicKernel δ C) w v := rfl
theorem peridynamicEnergeticPairing_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w v : ℝ → ℝ) :
    peridynamicEnergeticPairing Ω δ C w v = -peridynamicDirichletPairing Ω δ C w v := rfl
theorem peridynamicDirichletPairing_comm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w v : ℝ → ℝ) :
    peridynamicDirichletPairing Ω δ C w v = peridynamicDirichletPairing Ω δ C v w :=
  TauCeti.PDE.nonlocalDirichletForm_comm (volume.restrict Ω) (peridynamicKernel δ C) w v
theorem integrable_peridynamic_ibp_prod {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC_meas : Measurable C) (hC_bdd : ∃ M, ∀ ξ, |C ξ| ≤ M) {w v : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    Integrable (fun z : ℝ × ℝ ↦ (w z.1 - w z.2) * v z.1 * peridynamicKernel δ C z.1 z.2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  change MemLp w 2 μ at hw; change MemLp v 2 μ at hv
  obtain ⟨M, hM⟩ := hC_bdd; have hM0 : 0 ≤ M := (abs_nonneg (C 0)).trans (hM 0)
  have hp1 : Integrable (fun z : ℝ × ℝ ↦ w z.1 * v z.1) (μ.prod μ) :=
    ((memLp_one_iff_integrable.mp (hw.mul hv)).mul_prod (integrable_const (μ := μ) (1 : ℝ))).congr
      (ae_of_all _ fun z ↦ by dsimp only; simp)
  have hp2 := (hv.integrable one_le_two).mul_prod (hw.integrable one_le_two)
  exact ((hp1.sub hp2).congr (ae_of_all _ fun z ↦ by
      change w z.1 * v z.1 - v z.1 * w z.2 = _; ring)).mul_bdd (c := M)
    (measurable_uncurry_peridynamicKernel δ hC_meas).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, peridynamicKernel_apply]; split_ifs <;> [exact hM _; simpa using hM0])
theorem integrable_peridynamic_dirichlet_prod {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {w v : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict Ω)) (hv :
    MemLp v 2 (volume.restrict Ω)) : Integrable (fun z : ℝ × ℝ ↦ peridynamicKernel δ C z.1 z.2 * (w
    z.2 - w z.1) * (v z.2 - v z.1)) ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  obtain ⟨M, _, hM⟩ := hC.exists_bound
  exact (((isSymmetricNonnegKernel_peridynamicKernel δ hC.even
    hC.nonneg).integrable_bilin_and_integral_nonlocalOperator_mul_eq
      (integrable_peridynamic_ibp_prod (δ := δ) hΩ hC.measurable ⟨M, hM⟩ hw hv)).1).congr
    (ae_of_all _ fun z ↦ by dsimp only; ring)
/-- **Nonlocal integration by parts** (kernel form and `\eqref{eq:pp}`). -/
theorem integral_peridynamicOp_mul_eq_kernel {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {w v : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    ∫ x in Ω, peridynamicOp Ω δ C w x * v x = peridynamicEnergeticPairing Ω δ C w v := by
  obtain ⟨M, _, hM⟩ := hC.exists_bound
  have hF := integrable_peridynamic_ibp_prod (δ := δ) hΩ hC.measurable ⟨M, hM⟩ hw hv
  rw [show (fun x ↦ peridynamicOp Ω δ C w x * v x) = fun x ↦ -(TauCeti.PDE.nonlocalOperator
      (volume.restrict Ω) (peridynamicKernel δ C) w x * v x) from funext fun x ↦ by
      rw [peridynamicOp_eq_neg_nonlocalOperator]; ring,
    integral_neg, (isSymmetricNonnegKernel_peridynamicKernel δ hC.even
      hC.nonneg).integral_nonlocalOperator_mul_eq hF,
    peridynamicEnergeticPairing_def, peridynamicDirichletPairing_def]
theorem integral_peridynamicOp_mul_eq {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ} (hC :
    IsBoundedEvenNonnegKernel C) (hsupp : ∀ ξ, δ < |ξ| → C ξ = 0) {w v : ℝ → ℝ} (hw : MemLp w 2
    (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) : ∫ x in Ω, peridynamicOp Ω δ C w x *
    v x = -(1 / 2 : ℝ) * ∫ x in Ω, ∫ x' in Ω, C (x' - x) * (w x' - w x) * (v x' - v x) := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hint' : Integrable (fun z : ℝ × ℝ ↦ C (z.2 - z.1) * (w z.2 - w z.1) * (v z.2 - v z.1))
      (μ.prod μ) := (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC hw hv).congr
    (ae_of_all _ fun z ↦ by dsimp only; rw [peridynamicKernel_eq_of_supp hsupp z.1 z.2])
  rw [integral_peridynamicOp_mul_eq_kernel hΩ hC hw hv, peridynamicEnergeticPairing_def,
    peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply,
    show ∫ z : ℝ × ℝ, (w z.1 - w z.2) * (v z.1 - v z.2) * peridynamicKernel δ C z.1 z.2
        ∂(μ.prod μ) =
      ∫ x in Ω, ∫ x' in Ω, C (x' - x) * (w x' - w x) * (v x' - v x) from by
      rw [← integral_prod _ hint']; exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [peridynamicKernel_eq_of_supp hsupp]; ring)]; ring
theorem integral_neg_peridynamicOp_mul_eq {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {w v : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    ∫ x in Ω, (-peridynamicOp Ω δ C w x) * v x = peridynamicDirichletPairing Ω δ C w v := by
  rw [show (fun x ↦ (-peridynamicOp Ω δ C w x) * v x) =
      fun x ↦ -(peridynamicOp Ω δ C w x * v x) from funext fun x ↦ by ring,
    integral_neg, integral_peridynamicOp_mul_eq_kernel hΩ hC hw hv,
    peridynamicEnergeticPairing_def, neg_neg]
end NonlocalIntegrationByParts

/-! ### Section 3: Energy Space `V`, Seminorm, Norm Equivalence, and Continuous Embedding -/
section EnergySpace
/-- Ambient Hilbert space `L^2(Ω; ℝ)` and its inner-product bilinear form. -/
abbrev L2Domain (Ω : Set ℝ) : Type := MeasureTheory.Lp ℝ 2 (volume.restrict Ω)
/-- Inner-product bilinear form on `L^2(Ω; ℝ)`. -/
def l2InnerBilinForm (Ω : Set ℝ) : LinearMap.BilinForm ℝ (L2Domain Ω) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, v⟫_ℝ) inner_add_left (fun c u v ↦ inner_smul_left u v c)
    inner_add_right (fun c u v ↦ inner_smul_right u v c)
@[simp, grind =] theorem l2InnerBilinForm_apply (Ω : Set ℝ) (u v : L2Domain Ω) :
    l2InnerBilinForm Ω u v = ⟪u, v⟫_ℝ := rfl
theorem isPosDefOn_l2InnerBilinForm (Ω : Set ℝ) : (l2InnerBilinForm Ω).IsPosDefOn ⊤ :=
  (LinearMap.BilinForm.isPosDefOn_iff _ _).mpr fun u _ hu ↦ by
    rw [l2InnerBilinForm_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
/-- Squared energy seminorm `|v|_V^2 = 2 a_C(v, v)`. -/
def peridynamicSeminormSq (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (v : L2Domain Ω) : ℝ :=
  2 * peridynamicDirichletPairing Ω δ C v v
/-- Peridynamic energy seminorm `|v|_V = √(2 a_C(v, v))`. -/
def peridynamicSeminorm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (v : L2Domain Ω) : ℝ :=
  Real.sqrt (peridynamicSeminormSq Ω δ C v)
/-- Full peridynamic energy norm `‖v‖_V = ‖v‖_{L^2(Ω)} + |v|_V`. -/
def peridynamicVNorm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (v : L2Domain Ω) : ℝ :=
  ‖v‖ + peridynamicSeminorm Ω δ C v
theorem peridynamicSeminormSq_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (v : L2Domain Ω) :
    peridynamicSeminormSq Ω δ C v = 2 * peridynamicDirichletPairing Ω δ C v v := rfl
theorem peridynamicSeminorm_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (v : L2Domain Ω) :
    peridynamicSeminorm Ω δ C v = Real.sqrt (peridynamicSeminormSq Ω δ C v) := rfl
theorem peridynamicVNorm_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (v : L2Domain Ω) :
    peridynamicVNorm Ω δ C v = ‖v‖ + peridynamicSeminorm Ω δ C v := rfl
theorem peridynamicSeminormSq_eq_double_integral {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ →
    ℝ} (hC : IsBoundedEvenNonnegKernel C) (hsupp : ∀ ξ, δ < |ξ| → C ξ = 0) (v : L2Domain Ω) :
    peridynamicSeminormSq Ω δ C v = ∫ x in Ω, ∫ x' in Ω, C (x' - x) * (v x' - v x) ^ 2 := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hint' : Integrable (fun z : ℝ × ℝ ↦ C (z.2 - z.1) * (v z.2 - v z.1) ^ 2) (μ.prod μ) :=
    (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp v) (Lp.memLp v)).congr
      (ae_of_all _ fun z ↦ by dsimp only; rw [peridynamicKernel_eq_of_supp hsupp z.1 z.2]; ring)
  rw [peridynamicSeminormSq_def, peridynamicDirichletPairing_def,
    TauCeti.PDE.nonlocalDirichletForm_apply, ← integral_prod _ hint',
    show ∫ z : ℝ × ℝ, (v z.1 - v z.2) * (v z.1 - v z.2) *
        peridynamicKernel δ C z.1 z.2 ∂(μ.prod μ) =
      ∫ z : ℝ × ℝ, C (z.2 - z.1) * (v z.2 - v z.1) ^ 2 ∂(μ.prod μ) from
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [peridynamicKernel_eq_of_supp hsupp]; ring)]; ring
private lemma aemeasurable_extEnergy {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} (hC_meas : Measurable C) (u :
    L2Domain Ω) : AEMeasurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((u z.1 - u z.2) ^ 2 *
    peridynamicKernel δ C z.1 z.2)) ((volume.restrict Ω).prod (volume.restrict Ω)) :=
  ((((Lp.aestronglyMeasurable u).comp_fst.sub ((Lp.aestronglyMeasurable u).comp_snd)).pow 2).mul
    (measurable_uncurry_peridynamicKernel δ
      hC_meas).aestronglyMeasurable).aemeasurable.ennreal_ofReal
private lemma lintegral_extEnergy_lt_top_iff {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} (hC_meas : Measurable
    C) (u : L2Domain Ω) : TauCeti.PDE.nonlocalExtEnergy (volume.restrict Ω) (peridynamicKernel δ C)
    u < ⊤ ↔ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((u z.1 - u z.2) ^ 2 * peridynamicKernel δ C z.1 z.2)
    ∂((volume.restrict Ω).prod (volume.restrict Ω)) < ⊤ := by
  rw [TauCeti.PDE.nonlocalExtEnergy_apply, ← lintegral_prod _ (aemeasurable_extEnergy hC_meas u)]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top (by norm_num) h⟩
  have h2 := ENNReal.mul_lt_top (a := (2 : ℝ≥0∞)) (by norm_num) h
  rwa [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 from by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul] at h2
/-- The energy space `V = {v ∈ L^2(Ω) : |v|_V^2 < ∞}` as a submodule of `L^2(Ω; ℝ)`. -/
def peridynamicEnergySubspace (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (hC_meas : Measurable C) (hnonneg : ∀ ξ, 0 ≤ C ξ) : Submodule ℝ (L2Domain Ω) where
  carrier := {v : L2Domain Ω |
    TauCeti.PDE.nonlocalExtEnergy (volume.restrict Ω) (peridynamicKernel δ C) v < ⊤}
  add_mem' {u v} hu hv := by
    let μ := volume.restrict Ω; let K := peridynamicKernel δ C
    have hK_nn : ∀ x y, 0 ≤ K x y := fun x y ↦ by
      simp only [K, peridynamicKernel_apply]; split_ifs <;> [exact hnonneg _; exact le_rfl]
    have h_ae : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (((u + v) z.1 - (u + v) z.2) ^ 2 * K z.1 z.2))
        ≤ᵐ[μ.prod μ] fun z ↦ (2 : ℝ≥0∞) * ENNReal.ofReal ((u z.1 - u z.2) ^ 2 * K z.1 z.2) +
          (2 : ℝ≥0∞) * ENNReal.ofReal ((v z.1 - v z.2) ^ 2 * K z.1 z.2) := by
      filter_upwards [ae_prod_pair (Lp.coeFn_add u v)] with z ⟨hz1, hz2⟩
      rw [hz1, hz2, Pi.add_apply, Pi.add_apply]
      have hsq : ((u z.1 + v z.1) - (u z.2 + v z.2)) ^ 2 ≤
          2 * (u z.1 - u z.2) ^ 2 + 2 * (v z.1 - v z.2) ^ 2 := by
        nlinarith [sq_nonneg ((u z.1 - u z.2) - (v z.1 - v z.2))]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq (hK_nn z.1 z.2))).trans ?_
      rw [add_mul, mul_assoc, mul_assoc]
      exact ENNReal.ofReal_add_le.trans (by simp [ENNReal.ofReal_mul zero_le_two])
    rw [mem_ofPred_eq, lintegral_extEnergy_lt_top_iff hC_meas] at hu hv ⊢
    refine (lintegral_mono_ae h_ae).trans_lt ?_
    rw [lintegral_add_left' ((aemeasurable_extEnergy (δ := δ) hC_meas u).const_mul 2),
      lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num),
      lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hu, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hv⟩
  zero_mem' := by
    rw [mem_ofPred_eq, lintegral_extEnergy_lt_top_iff hC_meas,
      (lintegral_eq_zero_iff' (aemeasurable_extEnergy hC_meas 0)).mpr <|
        (ae_prod_pair (Lp.coeFn_zero ℝ 2 (volume.restrict Ω))).mono fun z ⟨h1, h2⟩ ↦ by
          change ENNReal.ofReal (((0 : L2Domain Ω) z.1 - (0 : L2Domain Ω) z.2) ^ 2 * _) = 0
          rw [h1, h2]; simp]; exact ENNReal.zero_lt_top
  smul_mem' c {v} hv := by
    have h_ae : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (((c • v) z.1 - (c • v) z.2) ^ 2 *
        peridynamicKernel δ C z.1 z.2)) =ᵐ[(volume.restrict Ω).prod (volume.restrict Ω)] fun z ↦
        ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((v z.1 - v z.2) ^ 2 *
          peridynamicKernel δ C z.1 z.2) := by
      filter_upwards [ae_prod_pair (Lp.coeFn_smul c v)] with z ⟨hz1, hz2⟩
      rw [hz1, hz2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        show (c * v z.1 - c * v z.2) ^ 2 * peridynamicKernel δ C z.1 z.2 =
          c ^ 2 * ((v z.1 - v z.2) ^ 2 * peridynamicKernel δ C z.1 z.2) by ring,
        ENNReal.ofReal_mul (sq_nonneg c)]
    rw [mem_ofPred_eq, lintegral_extEnergy_lt_top_iff hC_meas] at hv ⊢
    rw [lintegral_congr_ae h_ae,
      lintegral_const_mul' (ENNReal.ofReal (c ^ 2)) _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv
@[simp, grind =] theorem mem_peridynamicEnergySubspace_iff {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    (hC_meas : Measurable C) (hnonneg : ∀ ξ, 0 ≤ C ξ) (v : L2Domain Ω) :
    v ∈ peridynamicEnergySubspace Ω δ C hC_meas hnonneg ↔
      TauCeti.PDE.nonlocalExtEnergy (volume.restrict Ω) (peridynamicKernel δ C) v < ⊤ := Iff.rfl
theorem peridynamicEnergySubspace_eq_top {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) :
    peridynamicEnergySubspace Ω δ C hC.measurable hC.nonneg = ⊤ := by
  rw [eq_top_iff]; intro v _
  rw [mem_peridynamicEnergySubspace_iff, lintegral_extEnergy_lt_top_iff hC.measurable]
  have hint := (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp v)
    (Lp.memLp v)).congr (ae_of_all _ fun z ↦ show peridynamicKernel δ C z.1 z.2 *
      (v z.2 - v z.1) * (v z.2 - v z.1) = (v z.1 - v z.2) ^ 2 * peridynamicKernel δ C z.1 z.2
      by ring)
  have hK_nn := (isSymmetricNonnegKernel_peridynamicKernel δ hC.even hC.nonneg).nonneg
  rw [show (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((v z.1 - v z.2) ^ 2 * peridynamicKernel δ C z.1 z.2)) =
      fun z ↦ ‖(v z.1 - v z.2) ^ 2 * peridynamicKernel δ C z.1 z.2‖ₑ from funext fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hK_nn _ _))]]
  exact hint.2
theorem peridynamicDirichletPairing_add_left {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) (u₁ u₂ v : L2Domain Ω) :
    peridynamicDirichletPairing Ω δ C (⇑(u₁ + u₂)) v =
      peridynamicDirichletPairing Ω δ C u₁ v + peridynamicDirichletPairing Ω δ C u₂ v := by
  let K := peridynamicKernel δ C
  have h1' := (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp u₁)
    (Lp.memLp v)).congr (ae_of_all _ fun z ↦ show K z.1 z.2 * (u₁ z.2 - u₁ z.1) *
      (v z.2 - v z.1) = (u₁ z.1 - u₁ z.2) * (v z.1 - v z.2) * K z.1 z.2 by ring)
  have h2' := (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp u₂)
    (Lp.memLp v)).congr (ae_of_all _ fun z ↦ show K z.1 z.2 * (u₂ z.2 - u₂ z.1) *
      (v z.2 - v z.1) = (u₂ z.1 - u₂ z.2) * (v z.1 - v z.2) * K z.1 z.2 by ring)
  simp only [peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply]
  rw [← mul_add, ← integral_add h1' h2']; congr 1
  exact integral_congr_ae ((ae_prod_pair (Lp.coeFn_add u₁ u₂)).mono fun z ⟨hz1, hz2⟩ ↦ by
    dsimp only; rw [hz1, hz2, Pi.add_apply, Pi.add_apply]; ring)
theorem peridynamicDirichletPairing_smul_left {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    (c : ℝ) (u v : L2Domain Ω) : peridynamicDirichletPairing Ω δ C (⇑(c • u)) v =
      c * peridynamicDirichletPairing Ω δ C u v := by
  simp only [peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply]
  rw [mul_left_comm]; congr 1; rw [← integral_const_mul]
  exact integral_congr_ae ((ae_prod_pair (Lp.coeFn_smul c u)).mono fun z ⟨hz1, hz2⟩ ↦ by
    dsimp only; rw [hz1, hz2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
theorem peridynamicDirichletPairing_add_right {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) (u v₁ v₂ : L2Domain Ω) :
    peridynamicDirichletPairing Ω δ C u (⇑(v₁ + v₂)) =
      peridynamicDirichletPairing Ω δ C u v₁ + peridynamicDirichletPairing Ω δ C u v₂ := by
  rw [peridynamicDirichletPairing_comm, peridynamicDirichletPairing_add_left hΩ hC,
    peridynamicDirichletPairing_comm Ω δ C v₁, peridynamicDirichletPairing_comm Ω δ C v₂]
theorem peridynamicDirichletPairing_smul_right {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    (c : ℝ) (u v : L2Domain Ω) : peridynamicDirichletPairing Ω δ C u (⇑(c • v)) =
      c * peridynamicDirichletPairing Ω δ C u v := by
  rw [peridynamicDirichletPairing_comm, peridynamicDirichletPairing_smul_left,
    peridynamicDirichletPairing_comm]
private lemma integral_sq_lp_eq_norm_sq {Ω : Set ℝ} (v : L2Domain Ω) :
    ∫ x in Ω, v x ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
private lemma integral_prod_sub_sq {Ω : Set ℝ} (hΩ : volume Ω < ⊤) (w : L2Domain Ω) : Integrable
    (fun z : ℝ × ℝ ↦ (w z.2 - w z.1) ^ 2) ((volume.restrict Ω).prod (volume.restrict Ω)) ∧ ∫ z : ℝ
    × ℝ, (w z.2 - w z.1) ^ 2 ∂((volume.restrict Ω).prod (volume.restrict Ω)) = 2 * (volume
    Ω).toReal * ‖w‖ ^ 2 - 2 * (∫ x in Ω, w x) ^ 2 := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hw_int := (Lp.memLp w).integrable one_le_two
  have hw_sq : Integrable (fun x ↦ w x ^ 2) μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp w).mul (Lp.memLp w))).congr
      (ae_of_all _ fun x ↦ by simp [sq])
  have hz1 : Integrable (fun z : ℝ × ℝ ↦ w z.1 ^ 2) (μ.prod μ) := by
    simpa only [mul_one] using hw_sq.mul_prod (integrable_const (1 : ℝ))
  have hz2 : Integrable (fun z : ℝ × ℝ ↦ w z.2 ^ 2) (μ.prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hw_sq
  have hzw := (hw_int.mul_prod hw_int).const_mul 2
  have h12 : Integrable (fun z : ℝ × ℝ ↦ w z.2 ^ 2 - 2 * (w z.1 * w z.2)) (μ.prod μ) := hz2.sub hzw
  have hvol : μ.real Set.univ = (volume Ω).toReal := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hI1 : ∫ z : ℝ × ℝ, w z.1 ^ 2 ∂(μ.prod μ) = (volume Ω).toReal * ‖w‖ ^ 2 := by
    rw [integral_prod _ hz1]; simp only [integral_const, smul_eq_mul, hvol]
    rw [integral_const_mul, integral_sq_lp_eq_norm_sq]
  have hI2 : ∫ z : ℝ × ℝ, w z.2 ^ 2 ∂(μ.prod μ) = (volume Ω).toReal * ‖w‖ ^ 2 := by
    rw [integral_prod_symm _ hz2]; simp only [integral_const, smul_eq_mul, hvol]
    rw [integral_const_mul, integral_sq_lp_eq_norm_sq]
  have hImix : ∫ z : ℝ × ℝ, 2 * (w z.1 * w z.2) ∂(μ.prod μ) = 2 * (∫ x in Ω, w x) ^ 2 := by
    rw [integral_const_mul, integral_prod _ (hw_int.mul_prod hw_int)]
    simp_rw [integral_const_mul, integral_mul_const]; ring
  refine ⟨(h12.add hz1).congr (ae_of_all _ fun z ↦ by
    change (w z.2 ^ 2 - 2 * (w z.1 * w z.2)) + w z.1 ^ 2 = (w z.2 - w z.1) ^ 2; ring), ?_⟩
  rw [show ∫ z : ℝ × ℝ, (w z.2 - w z.1) ^ 2 ∂(μ.prod μ) =
      ∫ z : ℝ × ℝ, (w z.2 ^ 2 - 2 * (w z.1 * w z.2)) + w z.1 ^ 2 ∂(μ.prod μ) from
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring),
    integral_add h12 hz1, integral_sub hz2 hzw, hI2, hI1, hImix]; ring
theorem peridynamicSeminormSq_le {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ξ, |C ξ| ≤ M)
    (v : L2Domain Ω) : peridynamicSeminormSq Ω δ C v ≤ 4 * M * (volume Ω).toReal * ‖v‖ ^ 2 := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ peridynamicKernel δ C z.1 z.2 * (v z.2 - v z.1) ^ 2)
      (μ.prod μ) := (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp v)
    (Lp.memLp v)).congr (ae_of_all _ fun z ↦ by dsimp only; ring)
  obtain ⟨hdiff, hI⟩ := integral_prod_sub_sq hΩ v
  have hmono := integral_mono hint1 (hdiff.const_mul M) fun z ↦ mul_le_mul_of_nonneg_right
    (by rw [peridynamicKernel_apply]; split_ifs <;> [exact (le_abs_self _).trans (hM _); exact hM0])
    (sq_nonneg _)
  have hL : peridynamicSeminormSq Ω δ C v =
      ∫ z : ℝ × ℝ, peridynamicKernel δ C z.1 z.2 * (v z.2 - v z.1) ^ 2 ∂(μ.prod μ) := by
    rw [peridynamicSeminormSq_def, peridynamicDirichletPairing_def,
      TauCeti.PDE.nonlocalDirichletForm_apply,
      show ∫ z : ℝ × ℝ, (v z.1 - v z.2) * (v z.1 - v z.2) *
        peridynamicKernel δ C z.1 z.2 ∂(μ.prod μ) =
        ∫ z : ℝ × ℝ, peridynamicKernel δ C z.1 z.2 * (v z.2 - v z.1) ^ 2 ∂(μ.prod μ) from
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)]; ring
  have hsub : 2 * (volume Ω).toReal * ‖v‖ ^ 2 - 2 * (∫ x in Ω, v x) ^ 2 ≤
      4 * (volume Ω).toReal * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (∫ x in Ω, v x), ENNReal.toReal_nonneg (a := volume Ω), sq_nonneg ‖v‖]
  calc peridynamicSeminormSq Ω δ C v ≤ ∫ z : ℝ × ℝ, M * (v z.2 - v z.1) ^ 2 ∂(μ.prod μ) :=
        hL ▸ hmono
    _ = M * (2 * (volume Ω).toReal * ‖v‖ ^ 2 - 2 * (∫ x in Ω, v x) ^ 2) := by
        rw [integral_const_mul, hI]
    _ ≤ M * (4 * (volume Ω).toReal * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsub hM0
    _ = _ := by ring
theorem sq_peridynamicDirichletPairing_le {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ} (hC :
    IsBoundedEvenNonnegKernel C) (u v : L2Domain Ω) : peridynamicDirichletPairing Ω δ C u v ^ 2 ≤
    peridynamicDirichletPairing Ω δ C u u * peridynamicDirichletPairing Ω δ C v v :=
  (isSymmetricNonnegKernel_peridynamicKernel δ hC.even hC.nonneg).sq_nonlocalDirichletForm_le
    ((integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp u) (Lp.memLp u)).congr
      (ae_of_all _ fun z ↦ by dsimp only; ring))
    ((integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp v) (Lp.memLp v)).congr
      (ae_of_all _ fun z ↦ by dsimp only; ring))
    ((integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp u)
      (Lp.memLp v)).aestronglyMeasurable.congr (ae_of_all _ fun z ↦ by dsimp only; ring))
theorem abs_peridynamicDirichletPairing_le {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ξ, |C ξ| ≤ M)
    (u v : L2Domain Ω) :
    |peridynamicDirichletPairing Ω δ C u v| ≤ 2 * M * (volume Ω).toReal * ‖u‖ * ‖v‖ := by
  have hbu : peridynamicDirichletPairing Ω δ C u u ≤ 2 * M * (volume Ω).toReal * ‖u‖ ^ 2 := by
    have h := peridynamicSeminormSq_le (δ := δ) hΩ hC hM0 hM u; rw [peridynamicSeminormSq_def] at h
    linarith
  have hbv : peridynamicDirichletPairing Ω δ C v v ≤ 2 * M * (volume Ω).toReal * ‖v‖ ^ 2 := by
    have h := peridynamicSeminormSq_le (δ := δ) hΩ hC hM0 hM v; rw [peridynamicSeminormSq_def] at h
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq'
    ((sq_peridynamicDirichletPairing_le (δ := δ) hΩ hC u v).trans
      ((mul_le_mul hbu hbv ((isSymmetricNonnegKernel_peridynamicKernel δ hC.even
        hC.nonneg).nonlocalDirichletForm_self_nonneg v) (by positivity)).trans_eq (by ring)))
    (by positivity))
/-- Algebraic `LinearMap.BilinForm` and `ContinuousLinearMap` for `(-𝓛 w, v)` on `L^2(Ω)`. -/
def peridynamicDirichletForm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) : LinearMap.BilinForm ℝ (L2Domain Ω) :=
  LinearMap.mk₂ ℝ (fun u v ↦ peridynamicDirichletPairing Ω δ C u v)
    (fun u₁ u₂ v ↦ peridynamicDirichletPairing_add_left hΩ hC u₁ u₂ v)
    (fun c u v ↦ peridynamicDirichletPairing_smul_left c u v)
    (fun u v₁ v₂ ↦ peridynamicDirichletPairing_add_right hΩ hC u v₁ v₂)
    (fun c u v ↦ peridynamicDirichletPairing_smul_right c u v)
@[simp, grind =] theorem peridynamicDirichletForm_apply (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (hΩ : volume Ω < ⊤) (hC : IsBoundedEvenNonnegKernel C) (u v : L2Domain Ω) :
    peridynamicDirichletForm Ω δ C hΩ hC u v = peridynamicDirichletPairing Ω δ C u v := rfl
/-- Continuous bilinear form for `a_C(u, v)` on `L^2(Ω)`. -/
def peridynamicDirichletCLM (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) : L2Domain Ω →L[ℝ] L2Domain Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (peridynamicDirichletForm Ω δ C hΩ hC)
    (2 * hC.exists_bound.choose * (volume Ω).toReal) fun u v ↦ by
      rw [peridynamicDirichletForm_apply, Real.norm_eq_abs]
      exact abs_peridynamicDirichletPairing_le hΩ hC hC.exists_bound.choose_spec.1
        hC.exists_bound.choose_spec.2 u v
@[simp, grind =] theorem peridynamicDirichletCLM_apply (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (hΩ : volume Ω < ⊤) (hC : IsBoundedEvenNonnegKernel C) (u v : L2Domain Ω) :
    peridynamicDirichletCLM Ω δ C hΩ hC u v = peridynamicDirichletPairing Ω δ C u v := rfl
theorem isSymm_peridynamicDirichletForm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) : (peridynamicDirichletForm Ω δ C hΩ hC).IsSymm :=
  ⟨fun x y ↦ peridynamicDirichletPairing_comm Ω δ C x y⟩
theorem peridynamicDirichletForm_self_nonneg (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) (u : L2Domain Ω) :
    0 ≤ peridynamicDirichletForm Ω δ C hΩ hC u u :=
  (isSymmetricNonnegKernel_peridynamicKernel δ hC.even
    hC.nonneg).nonlocalDirichletForm_self_nonneg u
theorem peridynamicSeminorm_le_mul_norm {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ} (hC :
    IsBoundedEvenNonnegKernel C) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ξ, |C ξ| ≤ M) (v : L2Domain Ω) :
    peridynamicSeminorm Ω δ C v ≤ (2 * Real.sqrt (M * (volume Ω).toReal)) * ‖v‖ := by
  rw [peridynamicSeminorm_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, (peridynamicSeminormSq_le hΩ hC hM0 hM v).trans_eq <|
    by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring⟩
/-- **Two-sided norm equivalence**: `∃ M > 0, ∀ v, ‖v‖ ≤ ‖v‖_V ≤ (1 + M) ‖v‖`. -/
theorem exists_pos_norm_equiv_peridynamicVNorm {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) : ∃ M > 0, ∀ v : L2Domain Ω, ‖v‖ ≤ peridynamicVNorm Ω δ C v
    ∧ peridynamicVNorm Ω δ C v ≤ (1 + M) * ‖v‖ := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := hC.exists_bound
  refine ⟨2 * Real.sqrt (M₀ * (volume Ω).toReal) + 1, by positivity, fun v ↦
    ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _), ?_⟩⟩
  have hsemi := peridynamicSeminorm_le_mul_norm (δ := δ) hΩ hC hM₀0 hM₀ v
  rw [peridynamicVNorm_def]; linarith [norm_nonneg v]
theorem peridynamicSeminorm_add_le {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ} (hC :
    IsBoundedEvenNonnegKernel C) (u v : L2Domain Ω) : peridynamicSeminorm Ω δ C (u + v) ≤
    peridynamicSeminorm Ω δ C u + peridynamicSeminorm Ω δ C v := by
  rw [peridynamicSeminorm_def, peridynamicSeminorm_def, peridynamicSeminorm_def]
  have hau := peridynamicDirichletForm_self_nonneg (δ := δ) Ω C hΩ hC u
  have hav := peridynamicDirichletForm_self_nonneg (δ := δ) Ω C hΩ hC v
  rw [peridynamicDirichletForm_apply] at hau hav
  have hcs := sq_peridynamicDirichletPairing_le (δ := δ) hΩ hC u v
  have hcross : 2 * peridynamicDirichletPairing Ω δ C u v ≤
      Real.sqrt (2 * peridynamicDirichletPairing Ω δ C u u) *
        Real.sqrt (2 * peridynamicDirichletPairing Ω δ C v v) := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hquad : peridynamicSeminormSq Ω δ C (u + v) = peridynamicSeminormSq Ω δ C u +
      4 * peridynamicDirichletPairing Ω δ C u v + peridynamicSeminormSq Ω δ C v := by
    have h1 := peridynamicDirichletPairing_add_left (δ := δ) hΩ hC u v (u + v)
    have h2 := peridynamicDirichletPairing_add_right (δ := δ) hΩ hC u u v
    have h3 := peridynamicDirichletPairing_add_right (δ := δ) hΩ hC v u v
    have h4 := peridynamicDirichletPairing_comm Ω δ C v u
    rw [peridynamicSeminormSq_def, peridynamicSeminormSq_def, peridynamicSeminormSq_def]; linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [hquad, peridynamicSeminormSq_def, peridynamicSeminormSq_def,
      add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; nlinarith⟩
theorem peridynamicSeminorm_smul (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (c : ℝ) (v : L2Domain Ω) :
    peridynamicSeminorm Ω δ C (c • v) = |c| * peridynamicSeminorm Ω δ C v := by
  rw [peridynamicSeminorm_def, peridynamicSeminorm_def, peridynamicSeminormSq_def,
    peridynamicSeminormSq_def, peridynamicDirichletPairing_smul_left,
    peridynamicDirichletPairing_smul_right,
    show 2 * (c * (c * peridynamicDirichletPairing Ω δ C v v)) =
      c ^ 2 * (2 * peridynamicDirichletPairing Ω δ C v v) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- The peridynamic energy space `V` equipped with `‖v‖_V = ‖v‖_{L^2(Ω)} + |v|_V`. -/
@[ext] structure PeridynamicEnergySpace (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (hΩ : volume Ω < ⊤) (hC : IsBoundedEvenNonnegKernel C) where
  /-- Underlying `L^2(Ω; ℝ)` function. -/
  toLp : L2Domain Ω
section EnergySpaceInstances
variable {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {hΩ : volume Ω < ⊤} {hC : IsBoundedEvenNonnegKernel C}
instance instZeroPES : Zero (PeridynamicEnergySpace Ω δ C hΩ hC) := ⟨⟨0⟩⟩
instance instAddPES : Add (PeridynamicEnergySpace Ω δ C hΩ hC) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩
instance instNegPES : Neg (PeridynamicEnergySpace Ω δ C hΩ hC) := ⟨fun x ↦ ⟨-x.toLp⟩⟩
instance instSubPES : Sub (PeridynamicEnergySpace Ω δ C hΩ hC) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩
instance instSMulPES : SMul ℝ (PeridynamicEnergySpace Ω δ C hΩ hC) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩
@[simp] theorem toLp_zero : (0 : PeridynamicEnergySpace Ω δ C hΩ hC).toLp = 0 := rfl
@[simp] theorem toLp_add (x y : PeridynamicEnergySpace Ω δ C hΩ hC) :
    (x + y).toLp = x.toLp + y.toLp := rfl
@[simp] theorem toLp_neg (x : PeridynamicEnergySpace Ω δ C hΩ hC) : (-x).toLp = -x.toLp := rfl
@[simp] theorem toLp_sub (x y : PeridynamicEnergySpace Ω δ C hΩ hC) :
    (x - y).toLp = x.toLp - y.toLp := rfl
@[simp] theorem toLp_smul (c : ℝ) (x : PeridynamicEnergySpace Ω δ C hΩ hC) :
    (c • x).toLp = c • x.toLp := rfl
instance instAddCommGroupPeridynamicEnergySpace :
    AddCommGroup (PeridynamicEnergySpace Ω δ C hΩ hC) :=
  { add_assoc := fun a b c ↦ by ext; simp [add_assoc], zero_add := fun a ↦ by ext; simp
    add_zero := fun a ↦ by ext; simp, nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun a ↦ by ext; simp, add_comm := fun a b ↦ by ext; simp [add_comm]
    sub_eq_add_neg := fun a b ↦ by ext; simp [sub_eq_add_neg] }
instance instModuleRealPeridynamicEnergySpace : Module ℝ (PeridynamicEnergySpace Ω δ C hΩ hC) :=
  { one_smul := fun a ↦ by ext; simp, mul_smul := fun r s a ↦ by ext; simp [mul_smul]
    smul_zero := fun r ↦ by ext; simp, smul_add := fun r a b ↦ by ext; simp [smul_add]
    add_smul := fun r s a ↦ by ext; simp [add_smul], zero_smul := fun a ↦ by ext; simp }
/-- `AddGroupNorm` packaging `peridynamicVNorm` on `PeridynamicEnergySpace`. -/
def peridynamicEnergyNorm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) : AddGroupNorm (PeridynamicEnergySpace Ω δ C hΩ hC) where
  toFun x := peridynamicVNorm Ω δ C x.toLp
  map_zero' := by
    have h0 := peridynamicDirichletPairing_smul_left (Ω := Ω) (δ := δ) (C := C) 0 0 0
    rw [zero_smul, zero_mul] at h0; rw [peridynamicVNorm_def, toLp_zero, norm_zero, zero_add,
      peridynamicSeminorm_def, peridynamicSeminormSq_def, h0, mul_zero, Real.sqrt_zero]
  add_le' x y := by
    rw [peridynamicVNorm_def, peridynamicVNorm_def, peridynamicVNorm_def, toLp_add]
    linarith [norm_add_le x.toLp y.toLp, peridynamicSeminorm_add_le (δ := δ) hΩ hC x.toLp y.toLp]
  neg' x := by
    rw [peridynamicVNorm_def, peridynamicVNorm_def, toLp_neg, norm_neg, ← neg_one_smul ℝ x.toLp,
      peridynamicSeminorm_smul Ω δ C (-1) x.toLp]; simp
  eq_zero_of_map_eq_zero' x h := by
    rw [peridynamicVNorm_def] at h; exact PeridynamicEnergySpace.ext (norm_eq_zero.mp (le_antisymm
      (by linarith [Real.sqrt_nonneg (peridynamicSeminormSq Ω δ C x.toLp),
        peridynamicSeminorm_def Ω δ C x.toLp]) (norm_nonneg _)))
instance instNormedAddCommGroupPeridynamicEnergySpace :
    NormedAddCommGroup (PeridynamicEnergySpace Ω δ C hΩ hC) :=
  AddGroupNorm.toNormedAddCommGroup (peridynamicEnergyNorm Ω δ C hΩ hC)
@[simp] theorem norm_peridynamicEnergySpace_eq (x : PeridynamicEnergySpace Ω δ C hΩ hC) :
    ‖x‖ = peridynamicVNorm Ω δ C x.toLp := rfl
instance instNormedSpaceRealPeridynamicEnergySpace :
    NormedSpace ℝ (PeridynamicEnergySpace Ω δ C hΩ hC) where
  norm_smul_le c x := by
    rw [norm_peridynamicEnergySpace_eq, norm_peridynamicEnergySpace_eq, toLp_smul,
      peridynamicVNorm_def, peridynamicVNorm_def, norm_smul,
      peridynamicSeminorm_smul Ω δ C c x.toLp, Real.norm_eq_abs]; linarith
instance instCompleteSpacePeridynamicEnergySpace :
    CompleteSpace (PeridynamicEnergySpace Ω δ C hΩ hC) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨M, _, hM⟩ := exists_pos_norm_equiv_peridynamicVNorm (δ := δ) hΩ hC
  have huL2 : CauchySeq (fun n ↦ (u n).toLp) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← toLp_sub, norm_peridynamicEnergySpace_eq]
    exact (hM (u m - u n).toLp).1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete huL2; have h1M : 0 < 1 + M := by linarith
  refine ⟨⟨y⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / (1 + M)) (div_pos hε h1M)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_peridynamicEnergySpace_eq, toLp_sub]
  exact ((hM _).2.trans_lt (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN n hn)
    h1M)).trans_eq (mul_div_cancel₀ ε h1M.ne')
/-- **Theorem 1**: Continuous embedding `V ↪ L^2(Ω)` and isomorphism `V ≃L[ℝ] L^2(Ω)`. -/
def peridynamicEmbedding (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) : PeridynamicEnergySpace Ω δ C hΩ hC →L[ℝ] L2Domain Ω :=
  LinearMap.mkContinuous
    { toFun := PeridynamicEnergySpace.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun x ↦ by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_peridynamicEnergySpace_eq,
      peridynamicVNorm_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
@[simp, grind =] theorem peridynamicEmbedding_apply {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    {hΩ : volume Ω < ⊤} {hC : IsBoundedEvenNonnegKernel C}
    (x : PeridynamicEnergySpace Ω δ C hΩ hC) : peridynamicEmbedding Ω δ C hΩ hC x = x.toLp := rfl
theorem norm_peridynamicEmbedding_le {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {hΩ : volume Ω < ⊤}
    {hC : IsBoundedEvenNonnegKernel C} : ‖peridynamicEmbedding Ω δ C hΩ hC‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Topological isomorphism `V ≃L[ℝ] L^2(Ω; ℝ)` from two-sided norm equivalence. -/
def peridynamicEnergyEquivL (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) : PeridynamicEnergySpace Ω δ C hΩ hC ≃L[ℝ] L2Domain Ω :=
  let hM := (exists_pos_norm_equiv_peridynamicVNorm (δ := δ) hΩ hC).choose_spec.2
  ContinuousLinearEquiv.equivOfInverse (peridynamicEmbedding Ω δ C hΩ hC) (LinearMap.mkContinuous
    { toFun := fun v ↦ (⟨v⟩ : PeridynamicEnergySpace Ω δ C hΩ hC)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (1 + (exists_pos_norm_equiv_peridynamicVNorm (δ := δ) hΩ hC).choose) fun v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_peridynamicEnergySpace_eq]; exact (hM v).2)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
end EnergySpaceInstances
end EnergySpace
/-! ### Section 4: Variational Problem, Lax–Milgram, Hilbert–Schmidt Structure, and Min-Max -/
section VariationalAndSpectral
/-- Weak eigenvalue problem (`\eqref{eq:variat}`): `w ≠ 0` and `a_C(w, v) = λ ⟪w, v⟫`. -/
def IsWeakEigenpair (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (lam : ℝ) (w : L2Domain Ω) : Prop :=
  w ≠ 0 ∧ ∀ v : L2Domain Ω, peridynamicDirichletPairing Ω δ C w v = lam * ⟪w, v⟫_ℝ
@[grind =] theorem isWeakEigenpair_iff {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {lam : ℝ}
    {w : L2Domain Ω} : IsWeakEigenpair Ω δ C lam w ↔
      w ≠ 0 ∧ ∀ v : L2Domain Ω, peridynamicDirichletPairing Ω δ C w v = lam * ⟪w, v⟫_ℝ := Iff.rfl
theorem IsWeakEigenpair.nonneg {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {lam : ℝ} {w : L2Domain Ω}
    (hw : IsWeakEigenpair Ω δ C lam w) : 0 ≤ lam := by
  have h1 := hw.2 w; rw [real_inner_self_eq_norm_sq] at h1
  have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC w
  rw [peridynamicDirichletForm_apply] at hnn; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw.1)]
theorem IsWeakEigenpair.le_bound {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ} (hC :
    IsBoundedEvenNonnegKernel C) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ξ, |C ξ| ≤ M) {lam : ℝ} {w :
    L2Domain Ω} (hw : IsWeakEigenpair Ω δ C lam w) : lam ≤ 2 * M * (volume Ω).toReal := by
  have h1 := hw.2 w; rw [real_inner_self_eq_norm_sq] at h1
  have hbdd : peridynamicDirichletPairing Ω δ C w w ≤ 2 * M * (volume Ω).toReal * ‖w‖ ^ 2 := by
    have h := peridynamicSeminormSq_le (δ := δ) hΩ hC hM0 hM w
    rw [peridynamicSeminormSq_def] at h; linarith
  exact le_of_mul_le_mul_right (h1 ▸ hbdd) (sq_pos_of_pos (norm_pos_iff.mpr hw.1))
/-- **Remark 1**: classical eigenpairs in `L^2(Ω)` are weak eigenpairs. -/
theorem classical_to_weak_eigenpair {Ω : Set ℝ} (hΩ_meas : MeasurableSet Ω) (hΩ : volume Ω < ⊤) {δ
    : ℝ} {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {lam : ℝ} {w : ℝ → ℝ} (hclass :
    IsClassicalEigenpair Ω δ C lam w) (hw_mem : MemLp w 2 (volume.restrict Ω)) (hw_ne : hw_mem.toLp
    w ≠ 0) : IsWeakEigenpair Ω δ C lam (hw_mem.toLp w) := by
  refine ⟨hw_ne, fun v ↦ ?_⟩
  let wL : L2Domain Ω := hw_mem.toLp w
  have hw_ae : (⇑wL : ℝ → ℝ) =ᵐ[volume.restrict Ω] w := MemLp.coeFn_toLp hw_mem
  have hpair_eq :
      peridynamicDirichletPairing Ω δ C wL v = peridynamicDirichletPairing Ω δ C w v := by
    rw [peridynamicDirichletPairing_def, peridynamicDirichletPairing_def,
      TauCeti.PDE.nonlocalDirichletForm_apply, TauCeti.PDE.nonlocalDirichletForm_apply]
    congr 1; exact integral_congr_ae
      ((ae_prod_pair hw_ae).mono fun z ⟨hz1, hz2⟩ ↦ by dsimp only; rw [hz1, hz2])
  have hinner_eq : ⟪wL, v⟫_ℝ = ∫ x in Ω, w x * v x := by
    rw [L2.inner_def]; exact integral_congr_ae (hw_ae.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  have hlhs : ∫ x in Ω, (-peridynamicOp Ω δ C w x) * v x = ∫ x in Ω, lam * (w x * v x) :=
    integral_congr_ae ((ae_restrict_mem hΩ_meas).mono fun x hx ↦ by
      dsimp only; rw [hclass.1 x hx, mul_assoc])
  rw [hpair_eq, ← integral_neg_peridynamicOp_mul_eq (δ := δ) hΩ hC hw_mem (Lp.memLp v), hlhs,
    integral_const_mul, hinner_eq]
/-- Shifted continuous coercive bilinear form `a_C(u, v) + α ⟪u, v⟫` (`α > 0`). -/
def shiftedPeridynamicForm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) (α : ℝ) : L2Domain Ω →L[ℝ] L2Domain Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ peridynamicDirichletPairing Ω δ C u v + α * ⟪u, v⟫_ℝ)
      (fun u₁ u₂ v ↦ by rw [peridynamicDirichletPairing_add_left hΩ hC, inner_add_left]; ring)
      (fun c u v ↦ by rw [peridynamicDirichletPairing_smul_left, inner_smul_left]; simp; ring)
      (fun u v₁ v₂ ↦ by rw [peridynamicDirichletPairing_add_right hΩ hC, inner_add_right]; ring)
      (fun c u v ↦ by rw [peridynamicDirichletPairing_smul_right, inner_smul_right]; simp; ring))
    (2 * hC.exists_bound.choose * (volume Ω).toReal + |α|) fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 := abs_peridynamicDirichletPairing_le (δ := δ) hΩ hC hC.exists_bound.choose_spec.1
        hC.exists_bound.choose_spec.2 u v
      have h2 : |α * ⟪u, v⟫_ℝ| ≤ |α| * ‖u‖ * ‖v‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg α)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
@[simp, grind =] theorem shiftedPeridynamicForm_apply {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {hΩ : volume
    Ω < ⊤} {hC : IsBoundedEvenNonnegKernel C} (α : ℝ) (u v : L2Domain Ω) : shiftedPeridynamicForm Ω
    δ C hΩ hC α u v = peridynamicDirichletPairing Ω δ C u v + α * ⟪u, v⟫_ℝ := rfl
theorem isCoercive_shiftedPeridynamicForm {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {α : ℝ} (hα : 0 < α) :
    IsCoercive (shiftedPeridynamicForm Ω δ C hΩ hC α) := ⟨α, hα, fun u ↦ by
  rw [shiftedPeridynamicForm_apply, mul_assoc, ← sq, ← real_inner_self_eq_norm_sq u]
  have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC u
  rw [peridynamicDirichletForm_apply] at hnn; linarith⟩
/-- **Lax–Milgram weak solvability (shifted problem)**. -/
theorem existsUnique_shiftedPeridynamic_solve {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {α : ℝ} (hα : 0 < α) (f : L2Domain Ω) : ∃! u : L2Domain Ω, ∀
    v : L2Domain Ω, peridynamicDirichletPairing Ω δ C u v + α * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ := by
  simpa only [shiftedPeridynamicForm_apply] using
    (isCoercive_shiftedPeridynamicForm hΩ hC hα).existsUnique_forall_eq_inner f
/-- Closed zero-mean subspace `{w ∈ L^2(Ω) : ∫_Ω w = 0}` when `volume Ω < ⊤`. -/
def meanZeroSubspace (Ω : Set ℝ) (hΩ : volume Ω < ⊤) : Submodule ℝ (L2Domain Ω) :=
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  LinearMap.ker (innerSL ℝ (Lp.const 2 (volume.restrict Ω) (1 : ℝ))).toLinearMap
@[simp, grind =] theorem mem_meanZeroSubspace_iff {Ω : Set ℝ} (hΩ : volume Ω < ⊤)
    (w : L2Domain Ω) : w ∈ meanZeroSubspace Ω hΩ ↔ ∫ x in Ω, w x = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  rw [meanZeroSubspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    L2.inner_def, show ∫ x in Ω, inner ℝ ((Lp.const 2 (volume.restrict Ω) (1 : ℝ)) x) (w x) =
      ∫ x in Ω, w x from integral_congr_ae ((Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)).mono
        fun x hx ↦ by
          dsimp only; rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one])]
theorem isClosed_meanZeroSubspace {Ω : Set ℝ} (hΩ : volume Ω < ⊤) :
    IsClosed (meanZeroSubspace Ω hΩ : Set (L2Domain Ω)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  exact (innerSL ℝ (Lp.const 2 (volume.restrict Ω) (1 : ℝ))).isClosed_ker
/-- Coercive restriction of `peridynamicDirichletCLM` to `meanZeroSubspace`. -/
def meanZeroPeridynamicForm (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) : meanZeroSubspace Ω hΩ →L[ℝ] meanZeroSubspace Ω hΩ →L[ℝ] ℝ :=
  (peridynamicDirichletCLM Ω δ C hΩ hC).bilinearComp
    (meanZeroSubspace Ω hΩ).subtypeL (meanZeroSubspace Ω hΩ).subtypeL
@[simp, grind =] theorem meanZeroPeridynamicForm_apply {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    {hΩ : volume Ω < ⊤} {hC : IsBoundedEvenNonnegKernel C} (u v : meanZeroSubspace Ω hΩ) :
    meanZeroPeridynamicForm Ω δ C hΩ hC u v =
      peridynamicDirichletPairing Ω δ C (u : L2Domain Ω) (v : L2Domain Ω) := rfl
/-- **Lax–Milgram solvability on `meanZeroSubspace`** under Poincaré coercivity. -/
theorem existsUnique_meanZero_solve_of_coercive {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {cP : ℝ} (hcP : 0 < cP) (hpoincare : ∀ w ∈ meanZeroSubspace
    Ω hΩ, cP * ‖w‖ ^ 2 ≤ peridynamicDirichletPairing Ω δ C w w) (f : L2Domain Ω) : ∃! u :
    meanZeroSubspace Ω hΩ, ∀ v : meanZeroSubspace Ω hΩ, peridynamicDirichletPairing Ω δ C (u :
    L2Domain Ω) (v : L2Domain Ω) = ⟪f, (v : L2Domain Ω)⟫_ℝ := by
  have : CompleteSpace (meanZeroSubspace Ω hΩ) := (isClosed_meanZeroSubspace hΩ).completeSpace_coe
  have hcoerc : IsCoercive (meanZeroPeridynamicForm Ω δ C hΩ hC) := ⟨cP, hcP, fun u ↦ by
    rw [meanZeroPeridynamicForm_apply, mul_assoc, ← sq]; exact hpoincare (u : L2Domain Ω) u.2⟩
  let ℓ : StrongDual ℝ (meanZeroSubspace Ω hΩ) :=
    (innerSL ℝ f).comp (meanZeroSubspace Ω hΩ).subtypeL
  simpa only [meanZeroPeridynamicForm_apply, ℓ, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype] using
    hcoerc.existsUnique_forall_eq ℓ
/-- Uniform kernel lower bound yields Poincaré coercivity on `meanZeroSubspace`. -/
theorem peridynamicDirichletPairing_ge_of_kernel_ge {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {c₀ : ℝ}
    (hc₀ : ∀ x ∈ Ω, ∀ y ∈ Ω, c₀ ≤ peridynamicKernel δ C x y) (hΩ_meas : MeasurableSet Ω)
    {w : L2Domain Ω} (hw : w ∈ meanZeroSubspace Ω hΩ) :
    c₀ * (volume Ω).toReal * ‖w‖ ^ 2 ≤ peridynamicDirichletPairing Ω δ C w w := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hint_dir := (integrable_peridynamic_dirichlet_prod (δ := δ) hΩ hC (Lp.memLp w)
    (Lp.memLp w)).congr (ae_of_all _ fun z ↦ show peridynamicKernel δ C z.1 z.2 *
      (w z.2 - w z.1) * (w z.2 - w z.1) =
      (w z.1 - w z.2) * (w z.1 - w z.2) * peridynamicKernel δ C z.1 z.2 by ring)
  obtain ⟨hdiff, hI_diff⟩ := integral_prod_sub_sq hΩ w
  have hae1 : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), z.1 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst (β := ℝ) (ν := μ)).tendsto_ae.eventually
      (ae_restrict_mem hΩ_meas)
  have hae2 : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), z.2 ∈ Ω :=
    (Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := μ)).tendsto_ae.eventually
      (ae_restrict_mem hΩ_meas)
  have hmono := integral_mono_ae (hdiff.const_mul c₀) hint_dir (by
    filter_upwards [hae1, hae2] with z hz1 hz2
    rw [show (w z.1 - w z.2) * (w z.1 - w z.2) = (w z.2 - w z.1) ^ 2 by ring,
      mul_comm ((w z.2 - w z.1) ^ 2)]
    exact mul_le_mul_of_nonneg_right (hc₀ z.1 hz1 z.2 hz2) (sq_nonneg _))
  rw [(mem_meanZeroSubspace_iff hΩ w).mp hw, zero_pow two_ne_zero, mul_zero, sub_zero] at hI_diff
  rw [peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply]
  rw [integral_const_mul, hI_diff] at hmono; linarith
lemma memLp_peridynamicKernelL2 {Ω : Set ℝ} (hΩ : volume Ω < ⊤) (δ : ℝ) {C : ℝ → ℝ} (hC :
    IsBoundedEvenNonnegKernel C) : MemLp (Function.uncurry (peridynamicKernel δ C)) 2
    ((volume.restrict Ω).prod (volume.restrict Ω)) :=
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  MemLp.of_bound (measurable_uncurry_peridynamicKernel δ hC.measurable).aestronglyMeasurable
    hC.exists_bound.choose (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair, peridynamicKernel_apply]
      split_ifs
      exacts [hC.exists_bound.choose_spec.2 _, by simpa using hC.exists_bound.choose_spec.1])
/-- Hilbert–Schmidt kernel in `L^2(μ ⊗ μ)` representing `w ↦ ∫_{Ω ∩ B_δ(x)} C(x'-x) w(x')`. -/
def peridynamicIntegralKernelL2 (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) : Lp ℝ 2 ((volume.restrict Ω).prod (volume.restrict Ω)) :=
  (memLp_peridynamicKernelL2 hΩ δ hC).toLp (Function.uncurry (peridynamicKernel δ C))
theorem coeFn_peridynamicIntegralKernelL2 {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) : ⇑(peridynamicIntegralKernelL2 Ω δ C hΩ hC) =ᵐ[(volume.restrict
    Ω).prod (volume.restrict Ω)] Function.uncurry (peridynamicKernel δ C) :=
  MemLp.coeFn_toLp (memLp_peridynamicKernelL2 hΩ δ hC)
theorem adjointKernelL2_peridynamicIntegralKernelL2 {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ
    → ℝ} (hC : IsBoundedEvenNonnegKernel C) : MeasureTheory.adjointKernelL2
    (peridynamicIntegralKernelL2 Ω δ C hΩ hC) = peridynamicIntegralKernelL2 Ω δ C hΩ hC := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  refine MeasureTheory.adjointKernelL2_eq_iff.2 ?_
  have h1 := coeFn_peridynamicIntegralKernelL2 (δ := δ) hΩ hC
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h1, h2] with q hq1 hq2
  have hq2' : peridynamicIntegralKernelL2 Ω δ C hΩ hC q.swap = peridynamicKernel δ C q.2 q.1 := hq2
  rw [hq1, hq2', conj_trivial, Function.uncurry_apply_pair,
    (isSymmetricNonnegKernel_peridynamicKernel δ hC.even hC.nonneg).symm q.2 q.1]
/-- Compact self-adjoint Hilbert–Schmidt integral operator on `L^2(Ω)`. -/
def peridynamicIntegralCLM (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (hΩ : volume Ω < ⊤) (hC : IsBoundedEvenNonnegKernel C) : L2Domain Ω →L[ℝ] L2Domain Ω :=
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  MeasureTheory.hilbertSchmidtIntegralCLM (peridynamicIntegralKernelL2 Ω δ C hΩ hC)
theorem isCompactOperator_peridynamicIntegralCLM {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) :
    IsCompactOperator (peridynamicIntegralCLM Ω δ C hΩ hC) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  exact TauCeti.PDE.isCompactOperator_hilbertSchmidtIntegralCLM _
theorem isSelfAdjoint_peridynamicIntegralCLM {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) : IsSelfAdjoint (peridynamicIntegralCLM Ω δ C hΩ hC) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  exact MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_peridynamicIntegralKernelL2 hΩ hC)
/-- Horizon degree weight `b(x) = ∫_{Ω ∩ B_δ(x)} C(x' - x) dx'`. -/
def peridynamicHorizonWeight (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in peridynamicBall Ω δ x, C (x' - x)
theorem peridynamicHorizonWeight_eq_integral (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (x : ℝ) :
    peridynamicHorizonWeight Ω δ C x = ∫ y in Ω, peridynamicKernel δ C x y := by
  rw [peridynamicHorizonWeight, peridynamicBall, Set.inter_comm,
    ← Measure.restrict_restrict measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall x δ
  · have hle : |x - y| ≤ δ := by
      rw [abs_sub_comm]; simpa [Metric.mem_closedBall, Real.dist_eq] using hy
    simp only [Set.indicator_of_mem hy, peridynamicKernel_apply, hle, ↓reduceIte]
  · have hnot : ¬ |x - y| ≤ δ := by
      rw [abs_sub_comm]; simpa [Metric.mem_closedBall, Real.dist_eq] using hy
    simp only [Set.indicator_of_notMem hy, peridynamicKernel_apply, hnot, ↓reduceIte]
theorem peridynamicHorizonWeight_aestronglyMeasurable {Ω : Set ℝ} (hΩ : volume Ω < ⊤)
    {δ : ℝ} {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) :
    AEStronglyMeasurable (peridynamicHorizonWeight Ω δ C) (volume.restrict Ω) := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ peridynamicKernel δ C z.1 z.2) (μ.prod μ) :=
    ((Lp.memLp (peridynamicIntegralKernelL2 Ω δ C hΩ hC)).integrable one_le_two).congr
      (coeFn_peridynamicIntegralKernelL2 hΩ hC)
  exact hint_prod.integral_prod_left.aestronglyMeasurable.congr
    (ae_of_all _ fun x ↦ (peridynamicHorizonWeight_eq_integral Ω δ C x).symm)
theorem abs_peridynamicHorizonWeight_le {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) (x : ℝ) :
    |peridynamicHorizonWeight Ω δ C x| ≤ hC.exists_bound.choose * (volume Ω).toReal := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  let M := hC.exists_bound.choose
  have hM0 := hC.exists_bound.choose_spec.1; have hM := hC.exists_bound.choose_spec.2
  have hK_nn : ∀ y, 0 ≤ peridynamicKernel δ C x y :=
    (isSymmetricNonnegKernel_peridynamicKernel δ hC.even hC.nonneg).nonneg x
  rw [peridynamicHorizonWeight_eq_integral, abs_of_nonneg (integral_nonneg hK_nn)]
  have hK_int : Integrable (fun y ↦ peridynamicKernel δ C x y) μ := (integrable_const M).mono'
    ((measurable_uncurry_peridynamicKernel δ hC.measurable).of_uncurry_left.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y),
      peridynamicKernel_apply]; split_ifs <;> [exact (le_abs_self _).trans (hM _); exact hM0])
  have hvol : μ.real Set.univ = (volume Ω).toReal := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  simpa only [integral_const, smul_eq_mul, hvol, mul_comm] using
    integral_mono hK_int (integrable_const M) fun y ↦ by
      rw [peridynamicKernel_apply]; split_ifs <;> [exact (le_abs_self _).trans (hM _); exact hM0]
/-- Bounded self-adjoint operators `-𝓛 = M_b - K` and `𝓛 = -(-𝓛)` on `L^2(Ω)`. -/
def negPeridynamicL2CLM (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (hΩ : volume Ω < ⊤) (hC : IsBoundedEvenNonnegKernel C) : L2Domain Ω →L[ℝ] L2Domain Ω :=
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  TauCeti.PDE.nonlocalDispersalCLM
    (TauCeti.PDE.mulFunCLM (volume.restrict Ω) (peridynamicHorizonWeight Ω δ C)
      (peridynamicHorizonWeight_aestronglyMeasurable hΩ hC)
      (hC.exists_bound.choose * (volume Ω).toReal)
      (ae_of_all _ (abs_peridynamicHorizonWeight_le hΩ hC)))
    (peridynamicIntegralKernelL2 Ω δ C hΩ hC)
/-- Bounded peridynamic operator `𝓛 : L^2(Ω) →L[ℝ] L^2(Ω)`. -/
def peridynamicL2CLM (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) : L2Domain Ω →L[ℝ] L2Domain Ω :=
  -negPeridynamicL2CLM Ω δ C hΩ hC
theorem isSelfAdjoint_negPeridynamicL2CLM {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) : IsSelfAdjoint (negPeridynamicL2CLM Ω δ C hΩ hC) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  exact TauCeti.PDE.isSelfAdjoint_nonlocalDispersalCLM (TauCeti.PDE.isSelfAdjoint_mulFunCLM _ _)
    (adjointKernelL2_peridynamicIntegralKernelL2 hΩ hC)
theorem isSelfAdjoint_peridynamicL2CLM {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) : IsSelfAdjoint (peridynamicL2CLM Ω δ C hΩ hC) :=
  (isSelfAdjoint_negPeridynamicL2CLM hΩ hC).neg
theorem coeFn_peridynamicL2CLM {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) (w : L2Domain Ω) :
    peridynamicL2CLM Ω δ C hΩ hC w =ᵐ[volume.restrict Ω] peridynamicOp Ω δ C w := by
  let μ := volume.restrict Ω; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hM0 := hC.exists_bound.choose_spec.1; have hM := hC.exists_bound.choose_spec.2
  have hK_int (x : ℝ) : Integrable (fun y ↦ peridynamicKernel δ C x y) μ :=
    (integrable_const hC.exists_bound.choose).mono'
      ((measurable_uncurry_peridynamicKernel δ hC.measurable).of_uncurry_left.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, peridynamicKernel_apply]; split_ifs <;> [exact hM _; simpa using hM0])
  have hKw_int (x : ℝ) : Integrable (fun y ↦ peridynamicKernel δ C x y * w y) μ :=
    (((Lp.memLp w).integrable one_le_two).abs.const_mul hC.exists_bound.choose).mono'
      (((measurable_uncurry_peridynamicKernel δ
        hC.measurable).of_uncurry_left.aestronglyMeasurable).mul (Lp.aestronglyMeasurable w))
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [peridynamicKernel_apply]; split_ifs <;> [exact hM _; simpa using hM0])
  let mulOp := TauCeti.PDE.mulFunCLM μ (peridynamicHorizonWeight Ω δ C)
    (peridynamicHorizonWeight_aestronglyMeasurable hΩ hC)
    (hC.exists_bound.choose * (volume Ω).toReal)
    (ae_of_all _ (abs_peridynamicHorizonWeight_le hΩ hC))
  filter_upwards [Lp.coeFn_neg (negPeridynamicL2CLM Ω δ C hΩ hC w),
    Lp.coeFn_sub (mulOp w) (peridynamicIntegralCLM Ω δ C hΩ hC w),
    TauCeti.PDE.coeFn_mulFunCLM (peridynamicHorizonWeight_aestronglyMeasurable (δ := δ) hΩ hC)
      (ae_of_all _ (abs_peridynamicHorizonWeight_le (δ := δ) hΩ hC)) w,
    MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (peridynamicIntegralKernelL2 Ω δ C hΩ hC) w,
    Measure.ae_ae_of_ae_prod (coeFn_peridynamicIntegralKernelL2 (δ := δ) hΩ hC)]
    with x hx_neg hx_sub hx_mul hx_int hx_K
  have h1 : (peridynamicL2CLM Ω δ C hΩ hC w : ℝ → ℝ) x =
      (peridynamicIntegralCLM Ω δ C hΩ hC w : ℝ → ℝ) x - (mulOp w : ℝ → ℝ) x := by
    change ((-negPeridynamicL2CLM Ω δ C hΩ hC w : L2Domain Ω) : ℝ → ℝ) x = _
    rw [hx_neg, Pi.neg_apply]
    change -(mulOp w - peridynamicIntegralCLM Ω δ C hΩ hC w : L2Domain Ω) x = _
    rw [hx_sub, Pi.sub_apply]; ring
  have hK_eq : ∫ y, peridynamicIntegralKernelL2 Ω δ C hΩ hC (x, y) * w y ∂μ =
      ∫ y, peridynamicKernel δ C x y * w y ∂μ :=
    integral_congr_ae (hx_K.mono fun y hy ↦ by dsimp only; rw [hy, Function.uncurry_apply_pair])
  rw [h1, show (peridynamicIntegralCLM Ω δ C hΩ hC w : ℝ → ℝ) x = _ from hx_int,
    show (mulOp w : ℝ → ℝ) x = _ from hx_mul, peridynamicHorizonWeight_eq_integral,
    peridynamicOp_eq_neg_nonlocalOperator, TauCeti.PDE.nonlocalOperator_apply, hK_eq,
    ← integral_mul_const, ← integral_sub (hKw_int x) ((hK_int x).mul_const (w x)), ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
theorem inner_negPeridynamicL2CLM_eq {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) (w v : L2Domain Ω) :
    ⟪negPeridynamicL2CLM Ω δ C hΩ hC w, v⟫_ℝ = peridynamicDirichletPairing Ω δ C w v := by
  rw [← integral_neg_peridynamicOp_mul_eq (δ := δ) hΩ hC (Lp.memLp w) (Lp.memLp v), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (negPeridynamicL2CLM Ω δ C hΩ hC w),
    coeFn_peridynamicL2CLM hΩ hC w] with x hnx hx
  have heq : (peridynamicL2CLM Ω δ C hΩ hC w : L2Domain Ω) x =
      -((negPeridynamicL2CLM Ω δ C hΩ hC w : L2Domain Ω) x) := hnx
  have hval : (negPeridynamicL2CLM Ω δ C hΩ hC w : L2Domain Ω) x = -peridynamicOp Ω δ C w x := by
    linarith [hx, heq]
  change inner ℝ ((negPeridynamicL2CLM Ω δ C hΩ hC w : L2Domain Ω) x) (v x) = _
  rw [hval, RCLike.inner_apply, conj_trivial, mul_comm]
theorem isWeakEigenpair_iff_negPeridynamicL2CLM {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {lam : ℝ} {w : L2Domain Ω} :
    IsWeakEigenpair Ω δ C lam w ↔ w ≠ 0 ∧ negPeridynamicL2CLM Ω δ C hΩ hC w = lam • w := by
  rw [isWeakEigenpair_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ext_inner_right ℝ fun v ↦ ?_, fun h v ↦ ?_⟩
  · rw [inner_negPeridynamicL2CLM_eq, inner_smul_left, conj_trivial]; exact h v
  · rw [← inner_negPeridynamicL2CLM_eq hΩ hC w v, h, inner_smul_left, conj_trivial]
/-- Infinite-dimensionality of `L^2([a, b])` whenever `a < b`. -/
theorem not_finiteDimensional_lp_Icc {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ (L2Domain (Set.Icc a b)) := by
  change ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Set.Icc a b)))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo
    ⟨(a + b) / 2, by linarith, by linarith⟩
/-- Positive-semidefinite Rayleigh quotient `2 a_C(w, w) / ‖w‖^2` for `-𝓛` (Definition 1). -/
def rayleighQuotientNegL (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : L2Domain Ω) : ℝ :=
  peridynamicDirichletPairing Ω δ C w w / ‖w‖ ^ 2
/-- Raw sign Rayleigh quotient `(𝓛 w, w) / ‖w‖^2` from `\eqref{eq:RQ}`. -/
def rayleighQuotientRawL (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : L2Domain Ω) : ℝ :=
  peridynamicEnergeticPairing Ω δ C w w / ‖w‖ ^ 2
theorem rayleighQuotientNegL_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : L2Domain Ω) :
    rayleighQuotientNegL Ω δ C w = peridynamicDirichletPairing Ω δ C w w / ‖w‖ ^ 2 := rfl
theorem rayleighQuotientRawL_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : L2Domain Ω) :
    rayleighQuotientRawL Ω δ C w = peridynamicEnergeticPairing Ω δ C w w / ‖w‖ ^ 2 := rfl
theorem rayleighQuotientRawL_eq_neg_rayleighQuotientNegL (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (w : L2Domain Ω) : rayleighQuotientRawL Ω δ C w = -rayleighQuotientNegL Ω δ C w := by
  rw [rayleighQuotientRawL_def, rayleighQuotientNegL_def, peridynamicEnergeticPairing_def, neg_div]
theorem rayleighQuotientNegL_eq_rayleighQuotient {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} (hΩ : volume Ω <
    ⊤) (hC : IsBoundedEvenNonnegKernel C) (w : L2Domain Ω) : rayleighQuotientNegL Ω δ C w =
    (peridynamicDirichletForm Ω δ C hΩ hC).rayleighQuotient (l2InnerBilinForm Ω) w := by
  rw [rayleighQuotientNegL_def, LinearMap.BilinForm.rayleighQuotient_def,
    peridynamicDirichletForm_apply, l2InnerBilinForm_apply, real_inner_self_eq_norm_sq]
theorem rayleighQuotientNegL_nonneg {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) (w : L2Domain Ω) : 0 ≤ rayleighQuotientNegL Ω δ C w := by
  have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC w
  rw [peridynamicDirichletForm_apply] at hnn; exact div_nonneg hnn (sq_nonneg _)
theorem IsWeakEigenpair.rayleighQuotientNegL_eq {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {lam : ℝ} {w :
    L2Domain Ω} (hw : IsWeakEigenpair Ω δ C lam w) : rayleighQuotientNegL Ω δ C w = lam := by
  rw [rayleighQuotientNegL_def, hw.2 w, real_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ lam (sq_pos_of_pos (norm_pos_iff.mpr hw.1)).ne'
theorem IsWeakEigenpair.rayleighQuotientRawL_eq {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {lam : ℝ} {w :
    L2Domain Ω} (hw : IsWeakEigenpair Ω δ C lam w) : rayleighQuotientRawL Ω δ C w = -lam := by
  rw [rayleighQuotientRawL_eq_neg_rayleighQuotientNegL, hw.rayleighQuotientNegL_eq]
/-- **0-indexed Courant–Fischer variational min-max value** `λ_k` (`k : ℕ`). -/
def peridynamicMinMaxEigenvalue (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) (k : ℕ) : ℝ :=
  (peridynamicDirichletForm Ω δ C hΩ hC).courantFischer (l2InnerBilinForm Ω) ⊤ k
theorem peridynamicMinMaxEigenvalue_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤) (hC :
    IsBoundedEvenNonnegKernel C) (k : ℕ) : peridynamicMinMaxEigenvalue Ω δ C hΩ hC k =
    (peridynamicDirichletForm Ω δ C hΩ hC).courantFischer (l2InnerBilinForm Ω) ⊤ k := rfl
private lemma exists_finrank_eq_of_not_finiteDimensional {X : Type*} [AddCommGroup X]
    [Module ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ∀ n : ℕ, ∃ W : Submodule ℝ X, Module.Finite ℝ W ∧ Module.finrank ℝ W = n
  | 0 => ⟨⊥, inferInstance, finrank_bot ℝ X⟩
  | n + 1 => by
    obtain ⟨W, hWfin, hWdim⟩ := exists_finrank_eq_of_not_finiteDimensional hinf n
    obtain ⟨x, hx⟩ : ∃ x : X, x ∉ W := by
      by_contra hall; push Not at hall; have htop : W = ⊤ := Submodule.eq_top_iff'.mpr hall
      subst htop; exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := X)))
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ W.zero_mem)
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {x})
    rw [(Submodule.disjoint_span_singleton.mpr fun hmem ↦ False.elim (hx hmem)).eq_bot,
      finrank_bot, add_zero, finrank_span_singleton hx0, hWdim] at hdim_sum
    have := Module.Finite.span_of_finite ℝ (Set.finite_singleton x)
    exact ⟨W ⊔ Submodule.span ℝ {x}, inferInstance, hdim_sum⟩
private lemma zero_le_courantFischerSet_peridynamic {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) (k : ℕ) : ∀ r ∈
      (peridynamicDirichletForm Ω δ C hΩ hC).courantFischerSet (l2InnerBilinForm Ω) ⊤ k, 0 ≤ r := by
  rintro r ⟨W, ⟨_, hFin, hdim⟩, rfl⟩
  obtain ⟨u, huW, hune⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hnn : 0 ≤ (peridynamicDirichletForm Ω δ C hΩ hC).rayleighQuotient (l2InnerBilinForm Ω) u :=
    (rayleighQuotientNegL_eq_rayleighQuotient hΩ hC u).symm ▸ rayleighQuotientNegL_nonneg hΩ hC u
  exact hnn.trans (le_csSup (LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
    (isPosDefOn_l2InnerBilinForm Ω |>.mono le_top)) ⟨u, ⟨huW, hune⟩, rfl⟩)
theorem peridynamicMinMaxEigenvalue_nonneg {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) (k : ℕ) : 0 ≤ peridynamicMinMaxEigenvalue Ω δ C hΩ hC k := by
  rw [peridynamicMinMaxEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  by_cases hne : ((peridynamicDirichletForm Ω δ C hΩ hC).courantFischerSet
      (l2InnerBilinForm Ω) ⊤ k).Nonempty
  · exact le_csInf hne (zero_le_courantFischerSet_peridynamic hΩ hC k)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
theorem peridynamicMinMaxEigenvalue_mono {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) (hinf : ¬ FiniteDimensional ℝ (L2Domain Ω)) :
    Monotone (peridynamicMinMaxEigenvalue Ω δ C hΩ hC) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨W, hFin, hdim⟩ := exists_finrank_eq_of_not_finiteDimensional hinf (k + 2)
  exact LinearMap.BilinForm.courantFischer_le_succ ⟨_, ⟨W, ⟨le_top, hFin, hdim⟩, rfl⟩⟩
    ⟨0, zero_le_courantFischerSet_peridynamic hΩ hC k⟩ fun W' _ hFin' _ ↦
    LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
      (isPosDefOn_l2InnerBilinForm Ω |>.mono le_top)
/-- **Theorem 2 (`\label{th:minmax}`, finite orthonormal family version)**. -/
theorem peridynamicMinMaxEigenvalue_eq_of_orthonormal_eigenpairs {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ
    : ℝ} {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {k : ℕ} {e : Fin (k + 1) → L2Domain Ω} {μ :
    Fin (k + 1) → ℝ} (hμ : Monotone μ) (he : ∀ i, IsWeakEigenpair Ω δ C (μ i) (e i)) (hortho : ∀ i
    j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) (hcomp : ∀ v : L2Domain Ω, (∀ i : Fin k, ⟪e
    i.castSucc, v⟫_ℝ = 0) → μ (Fin.last k) * ‖v‖ ^ 2 ≤ peridynamicDirichletPairing Ω δ C v v) :
    peridynamicMinMaxEigenvalue Ω δ C hΩ hC k = μ (Fin.last k) := by
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    (isPosDefOn_l2InnerBilinForm Ω) hμ
    (fun i ↦ ⟨Submodule.mem_top, fun v _ ↦ by
      change peridynamicDirichletPairing Ω δ C (e i) v = μ i * ⟪e i, v⟫_ℝ; exact (he i).2 v⟩)
    hortho (fun v _ hvo ↦ ?_)
  rw [peridynamicDirichletForm_apply, l2InnerBilinForm_apply, real_inner_self_eq_norm_sq]
  exact hcomp v hvo
private lemma hasSum_parseval_sq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (v : H) : HasSum (fun x : ι ↦ (b.repr v x) ^ 2) (‖v‖ ^ 2) := by
  have h0 : HasSum (fun x : ι ↦ (b.repr v x) ^ 2) ⟪v, v⟫_ℝ :=
    ((innerSL ℝ v).hasSum (b.hasSum_repr v)).congr_fun fun x ↦ by
      simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply v x,
        real_inner_comm v (b x)]; ring
  simpa only [real_inner_self_eq_norm_sq] using h0
private lemma hasSum_inner_clm_hilbertBasis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace
    ℝ H] (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hTb : ∀ x, T (b x) = μ x • b x)
    (v : H) : HasSum (fun x : ι ↦ μ x * (b.repr v x) ^ 2) ⟪v, T v⟫_ℝ :=
  ((innerSL ℝ v).hasSum (T.hasSum_smul_repr_of_apply_eq_smul b μ hTb v)).congr_fun fun x ↦ by
    simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply v x,
      real_inner_comm v (b x)]; ring
/-- **Theorem 2 (`\label{th:minmax}`, complete Hilbert-basis eigenbasis version)**. -/
theorem peridynamicMinMaxEigenvalue_eq_of_hilbertBasis {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) (b : HilbertBasis ℕ ℝ (L2Domain Ω))
    {μ : ℕ → ℝ} (hμ : Monotone μ) (hb : ∀ n, IsWeakEigenpair Ω δ C (μ n) (b n)) (k : ℕ) :
    peridynamicMinMaxEigenvalue Ω δ C hΩ hC k = μ k := by
  let T := negPeridynamicL2CLM Ω δ C hΩ hC
  have hTb (n : ℕ) : T (b n) = μ n • b n :=
    ((isWeakEigenpair_iff_negPeridynamicL2CLM hΩ hC).mp (hb n)).2
  refine peridynamicMinMaxEigenvalue_eq_of_orthonormal_eigenpairs hΩ hC
    (e := fun i : Fin (k + 1) ↦ b i.1) (μ := fun i : Fin (k + 1) ↦ μ i.1)
    (fun i j hij ↦ hμ hij) (fun i ↦ hb i.1) (fun i j ↦ by
      by_cases hij : i = j <;> [subst hij; skip]
      exacts [by simp [b.orthonormal.1], by simp [hij, b.orthonormal.2 (Fin.val_ne_of_ne hij)]])
    (fun v hvo ↦ ?_)
  have hsumN : HasSum (fun n : ℕ ↦ μ k * (b.repr v n) ^ 2) (μ k * ‖v‖ ^ 2) := by
    simpa only [mul_comm] using HasSum.mul_left (μ k) (hasSum_parseval_sq b v)
  have hle (n : ℕ) : μ k * (b.repr v n) ^ 2 ≤ μ n * (b.repr v n) ^ 2 := by
    by_cases hn : n < k
    · rw [show b.repr v n = 0 by rw [b.repr_apply_apply]; exact hvo ⟨n, hn⟩]; simp
    · exact mul_le_mul_of_nonneg_right (hμ (not_lt.mp hn)) (sq_nonneg _)
  have hinner_eq : ⟪v, T v⟫_ℝ = peridynamicDirichletPairing Ω δ C v v := by
    rw [real_inner_comm, inner_negPeridynamicL2CLM_eq]
  rw [← hinner_eq]; simp only [Fin.val_last]
  exact hasSum_le hle hsumN (hasSum_inner_clm_hilbertBasis T b μ hTb v)

section CompactSpectralSequence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma exists_equiv_monotone_shift_sub {ι : Type*} [Infinite ι] (β : ℝ) (ν : ι → ℝ)
    (hν_pos : ∀ x, 0 < ν x) (hfin_norm : ∀ ε > 0, {x : ι | ε ≤ ‖ν x‖}.Finite) :
    ∃ e : ℕ ≃ ι, Monotone (fun n ↦ β - ν (e n)) ∧ Tendsto (fun n ↦ β - ν (e n)) atTop (𝓝 β) := by
  have hfin (R : ℝ) : {x : ι | (ν x)⁻¹ ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact Set.finite_empty.subset fun x hx ↦ (inv_pos.mpr (hν_pos x)).not_ge (hx.trans hR)
    · refine (hfin_norm R⁻¹ (inv_pos.mpr hR)).subset fun x hx ↦ ?_
      change R⁻¹ ≤ ‖ν x‖; rw [Real.norm_eq_abs, abs_of_pos (hν_pos x)]
      exact inv_le_of_inv_le₀ (hν_pos x) (by simpa using hx)
  obtain ⟨e, he_mono⟩ :=
    TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le (fun x ↦ (ν x)⁻¹) hfin
  refine ⟨e, fun m n hmn ↦ by
    linarith [(inv_le_inv₀ (hν_pos (e m)) (hν_pos (e n))).mp (he_mono hmn)], ?_⟩
  simpa [sub_zero, inv_inv] using (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
    (TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective)) :
      Tendsto (fun n ↦ β - ((ν (e n))⁻¹)⁻¹) atTop (𝓝 (β - 0)))
/-- Complete orthonormal eigenbasis of `β • 1 - K` for compact self-adjoint `K : H →L[ℝ] H`. -/
theorem exists_hilbertBasis_shift_sub_compact (β : ℝ) {K : H →L[ℝ] H} (hK : IsCompactOperator K)
    (hSA : IsSelfAdjoint K) : ∃ (s : Set H) (b : HilbertBasis s ℝ H) (lam : s → ℝ), (∀ x : s, (β •
    (1 : H →L[ℝ] H) - K) (b x) = lam x • b x) ∧ Tendsto (fun x : s ↦ β - lam x) cofinite (𝓝 0) :=
    by
  obtain ⟨s, b, ν, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hK
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA)
  have hKb (x : s) : K (b x) = ν x • b x := by rw [hb_coe]; exact (hev x).apply_eq_smul
  refine ⟨s, b, fun x ↦ β - ν x, fun x ↦ by
    simp only [sub_apply, smul_apply, one_apply_eq_self, hKb, sub_smul], ?_⟩
  simpa only [sub_sub_cancel] using
    IsCompactOperator.tendsto_cofinite_of_orthonormal hK b.orthonormal hKb
/-- Eigenvalue sequence of `β • 1 - K` strictly below `β` when `posInertia K = ⊤`. -/
theorem exists_orthonormal_seq_shift_sub_of_posInertia_top (β : ℝ) {K : H →L[ℝ] H} (hK :
    IsCompactOperator K) (hSA : IsSelfAdjoint K) (hpos_inf : K.posInertia = ⊤) : ∃ (w : ℕ → H) (lam
    : ℕ → ℝ), Orthonormal ℝ w ∧ Monotone lam ∧ (∀ n, lam n < β) ∧ Tendsto lam atTop (𝓝 β) ∧ (∀ n,
    (β • (1 : H →L[ℝ] H) - K) (w n) = lam n • w n) ∧ ∀ k : ℕ, ((β • (1 : H →L[ℝ] H) -
    K).innerBilinForm).courantFischer (LinearMap.mk₂ ℝ (fun u v : H ↦ ⟪u, v⟫_ℝ) inner_add_left (fun
    c u v ↦ inner_smul_left u v c) inner_add_right (fun c u v ↦ inner_smul_right u v c)) ⊤ k = lam
    k := by
  obtain ⟨s, b, ν, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hK
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA)
  have hKb (x : s) : K (b x) = ν x • b x := by rw [hb_coe]; exact (hev x).apply_eq_smul
  let sPos := {x : s // 0 < ν x}
  have hcard : ENat.card sPos = ⊤ := by
    rw [← ContinuousLinearMap.posInertia_eq_enatCard_of_hilbertBasis K b ν hKb, hpos_inf]
  have : Infinite sPos := by
    rw [← not_finite_iff_infinite]; intro hfin; let _ := Fintype.ofFinite sPos
    rw [ENat.card_eq_coe_fintype_card] at hcard; exact ENat.natCast_ne_top (Fintype.card sPos) hcard
  obtain ⟨e, hlam_mono, hlam_tend⟩ := exists_equiv_monotone_shift_sub β (fun x : sPos ↦ ν x.1)
    (fun x ↦ x.2) fun ε hε ↦ (IsCompactOperator.finite_setOf_le_norm_of_orthonormal
      hK b.orthonormal hKb hε).preimage Subtype.coe_injective.injOn
  let w : ℕ → H := fun n ↦ b (e n).1; let lam : ℕ → ℝ := fun n ↦ β - ν (e n).1
  have hw_orth : Orthonormal ℝ w :=
    b.orthonormal.comp (fun n ↦ (e n).1) (Subtype.coe_injective.comp e.injective)
  have heig (n : ℕ) : (β • (1 : H →L[ℝ] H) - K) (w n) = lam n • w n := by
    simp only [w, lam, sub_apply, smul_apply, one_apply_eq_self, hKb, sub_smul]
  refine ⟨w, lam, hw_orth, hlam_mono, fun n ↦ by dsimp only [lam]; linarith [(e n).2],
    hlam_tend, heig, fun k ↦ ?_⟩
  let innerB : LinearMap.BilinForm ℝ H := LinearMap.mk₂ ℝ (fun u v : H ↦ ⟪u, v⟫_ℝ)
    inner_add_left (fun c u v ↦ inner_smul_left u v c) inner_add_right
    (fun c u v ↦ inner_smul_right u v c)
  have hb_pos : LinearMap.BilinForm.IsPosDefOn innerB ⊤ :=
    (LinearMap.BilinForm.isPosDefOn_iff _ _).mpr fun u _ hu ↦ by
      dsimp only [innerB]; simp only [LinearMap.mk₂_apply]
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hT_sa : IsSelfAdjoint (β • (1 : H →L[ℝ] H) - K) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
      simp [inner_smul_left, inner_smul_right]).sub hSA
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal hb_pos
    (e := fun i : Fin (k + 1) ↦ w i.1) (μ := fun i : Fin (k + 1) ↦ lam i.1)
    (fun i j hij ↦ hlam_mono hij)
    (fun i ↦ ⟨Submodule.mem_top, fun v _ ↦ by
      dsimp only [innerB]; simp only [ContinuousLinearMap.innerBilinForm_apply, LinearMap.mk₂_apply]
      rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa).apply_clm (w i.1) v,
        heig i.1, inner_smul_left, conj_trivial]⟩)
    (fun i j ↦ by
      dsimp only [innerB]; simp only [LinearMap.mk₂_apply]
      by_cases hij : i = j <;> [subst hij; skip]
      exacts [by simp [hw_orth.1], by simp [hij, hw_orth.2 (Fin.val_ne_of_ne hij)]])
    (fun v _ hvo ↦ ?_)
  dsimp only [innerB]; simp only [ContinuousLinearMap.innerBilinForm_apply, LinearMap.mk₂_apply]
  have hsumN : HasSum (fun x : s ↦ ν (e k).1 * (b.repr v x) ^ 2) (ν (e k).1 * ‖v‖ ^ 2) := by
    simpa only [mul_comm] using HasSum.mul_left (ν (e k).1) (hasSum_parseval_sq b v)
  have hle_K (x : s) : ν x * (b.repr v x) ^ 2 ≤ ν (e k).1 * (b.repr v x) ^ 2 := by
    by_cases hx_mem : ∃ j : Fin k, x = (e j.1).1
    · obtain ⟨j, rfl⟩ := hx_mem
      rw [show b.repr v (e j.1).1 = 0 by rw [b.repr_apply_apply]; exact hvo j]; simp
    · by_cases hx_pos : 0 < ν x
      · obtain ⟨m, hm⟩ := e.surjective ⟨x, hx_pos⟩
        have hkm : k ≤ m := by
          by_contra hmk; push Not at hmk; exact hx_mem ⟨⟨m, hmk⟩, by rw [hm]⟩
        rw [show x = (e m).1 by rw [hm]]
        exact mul_le_mul_of_nonneg_right (by linarith [hlam_mono hkm]) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right ((not_lt.mp hx_pos).trans (e k).2.le) (sq_nonneg _)
  have hKv_le := hasSum_le hle_K (hasSum_inner_clm_hilbertBasis K b ν hKb v) hsumN
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, Fin.val_last]; dsimp only [lam]; linarith
/-- Complete `ℕ`-indexed `HilbertBasis` of eigenfunctions of `β • 1 - K` when `K` is positive
definite, compact, and self-adjoint on infinite-dimensional `H`. -/
theorem exists_hilbertBasis_nat_shift_sub_posDef_compact (hinf : ¬ FiniteDimensional ℝ H) (β : ℝ)
    {K : H →L[ℝ] H} (hK : IsCompactOperator K) (hSA : IsSelfAdjoint K) (hpos : ∀ w : H, w ≠ 0 → 0 <
    ⟪w, K w⟫_ℝ) : ∃ (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ), Monotone lam ∧ (∀ n, lam n < β) ∧
    Tendsto lam atTop (𝓝 β) ∧ (∀ n, (β • (1 : H →L[ℝ] H) - K) (b n) = lam n • b n) := by
  obtain ⟨s, bs, ν, hbs_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    hK (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA)
  have hKb (x : s) : K (bs x) = ν x • bs x := by rw [hbs_coe]; exact (hev x).apply_eq_smul
  have hν_pos (x : s) : 0 < ν x := by
    have hpx := hpos (bs x) fun h0 ↦ by
      have h1 := bs.orthonormal.1 x; rw [h0, norm_zero] at h1; norm_num at h1
    rwa [hKb, inner_smul_right, real_inner_self_eq_norm_sq, bs.orthonormal.1 x, one_pow,
      mul_one] at hpx
  have : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hfin; let _ := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis bs.toOrthonormalBasis.toBasis)
  obtain ⟨e, hlam_mono, hlam_tend⟩ := exists_equiv_monotone_shift_sub β ν hν_pos fun ε hε ↦
    IsCompactOperator.finite_setOf_le_norm_of_orthonormal hK bs.orthonormal hKb hε
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.mk (bs.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, bs.dense_span])
  refine ⟨b, fun n ↦ β - ν (e n), hlam_mono, fun n ↦ by linarith [hν_pos (e n)],
    hlam_tend, fun n ↦ ?_⟩
  simp only [show b n = bs (e n) by simp [b, HilbertBasis.coe_mk], sub_apply, smul_apply,
    one_apply_eq_self, hKb, sub_smul]
end CompactSpectralSequence
end VariationalAndSpectral

/-! ### Section 5: Non-Vacuity Witnesses and `\eqref{eq:RQ}` Sign Discrepancy Counterexample -/
section Witnesses
/-- Smooth compactly supported trigonometric micromodulus on `[-3π, 3π]`. -/
def periodicTrigMicromodulus (ξ : ℝ) : ℝ := if |ξ| ≤ 3 * Real.pi then 1 + Real.cos ξ else 0
@[simp, grind =] theorem periodicTrigMicromodulus_apply (ξ : ℝ) :
    periodicTrigMicromodulus ξ = if |ξ| ≤ 3 * Real.pi then 1 + Real.cos ξ else 0 := rfl
theorem isMicromodulus_periodicTrigMicromodulus :
    IsMicromodulus (3 * Real.pi) periodicTrigMicromodulus := by
  have hcos3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hsin3 : Real.sin (3 * Real.pi) = 0 := by
    rw [show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 + Real.cos s) (-Real.sin t) t :=
    fun t ↦ by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_cos t)
  refine ⟨by positivity, contDiff_one_ite_abs_le (by positivity : 0 < 3 * Real.pi) hderiv
      Real.continuous_sin.neg (by linarith) (by rw [Real.cos_neg]; linarith)
      (by simp [hsin3]) (by simp [hsin3]),
    fun ξ ↦ by simp [abs_neg, Real.cos_neg], fun ξ ↦ ?_, fun ξ hξ ↦ ?_,
    0, by simpa using Real.pi_pos, ?_⟩
  · rw [periodicTrigMicromodulus_apply]; split_ifs
    exacts [by linarith [Real.neg_one_le_cos ξ], le_rfl]
  · rw [periodicTrigMicromodulus_apply]; split_ifs with h <;> [linarith; rfl]
  · rw [periodicTrigMicromodulus_apply]; split_ifs with h
    exacts [by rw [Real.cos_zero]; norm_num, (h (by simpa using Real.pi_pos.le)).elim]
private lemma setIntegral_Icc_zero_two_pi {f : ℝ → ℝ} :
    ∫ x in Set.Icc (0 : ℝ) (2 * Real.pi), f x = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
private lemma integral_cos_sq_zero_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
  simp_rw [show ∀ x : ℝ, Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 from
    fun x ↦ by linarith [Real.cos_two_mul x]]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (2 : ℝ) ≠ 0), integral_cos,
    show Real.sin (2 * (2 * Real.pi)) = 0 from by
      rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.sin_int_mul_pi]]
  simp
private lemma integral_sin_mul_cos_zero_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x * Real.cos x = 0 := by
  simp_rw [show ∀ x : ℝ, Real.sin x * Real.cos x = Real.sin (2 * x) / 2 from
    fun x ↦ by rw [Real.sin_two_mul]; ring]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left Real.sin
      (by norm_num : (2 : ℝ) ≠ 0), integral_sin, show Real.cos (2 * (2 * Real.pi)) = 1 from by
      rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℤ) : ℝ) * Real.pi by ring, Real.cos_int_mul_pi]
      norm_num]; simp
/-- **Non-vacuity classical eigenpair witness on `[0, 2π]`**: `(Real.pi, Real.cos)`. -/
theorem isClassicalEigenpair_periodicTrig_cos : IsClassicalEigenpair (Set.Icc 0 (2 * Real.pi)) (3 *
    Real.pi) periodicTrigMicromodulus Real.pi Real.cos := by
  refine ⟨fun x hx ↦ ?_, 0, ⟨le_rfl, by positivity⟩, by simp⟩
  have hball : peridynamicBall (Set.Icc 0 (2 * Real.pi)) (3 * Real.pi) x =
      Set.Icc 0 (2 * Real.pi) := by
    ext y; simp only [mem_peridynamicBall_iff, Set.mem_Icc, and_iff_left_iff_imp]; intro hy
    exact abs_le.mpr ⟨by linarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos],
      by linarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos]⟩
  rw [peridynamicOp_apply, hball, setIntegral_Icc_zero_two_pi, show
    ∫ y in (0 : ℝ)..(2 * Real.pi), periodicTrigMicromodulus (y - x) * (Real.cos y - Real.cos x) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        (Real.cos y - Real.cos x + Real.cos x * Real.cos y ^ 2 - Real.cos x ^ 2 * Real.cos y +
          Real.sin x * (Real.sin y * Real.cos y) - Real.cos x * Real.sin x * Real.sin y) from
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le (by positivity)] at hy
        have hle : |y - x| ≤ 3 * Real.pi := abs_le.mpr
          ⟨by linarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos],
           by linarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos]⟩
        simp only [periodicTrigMicromodulus_apply, hle, ↓reduceIte]; rw [Real.cos_sub]; ring]
  have hii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * Real.pi) :=
    fun f hf ↦ hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hii _ (by fun_prop)) (hii _ (by fun_prop)),
    intervalIntegral.integral_add (hii _ (by fun_prop)) (hii _ (by fun_prop)),
    intervalIntegral.integral_sub (hii _ (by fun_prop)) (hii _ (by fun_prop)),
    intervalIntegral.integral_add (hii _ (by fun_prop)) (hii _ (by fun_prop)),
    intervalIntegral.integral_sub (hii _ Real.continuous_cos) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, integral_cos, integral_sin, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi,
    Real.cos_zero, sub_self, mul_zero, add_zero, zero_sub, integral_cos_sq_zero_two_pi,
    integral_sin_mul_cos_zero_two_pi]; ring
/-- **Weak eigenpair & sign discrepancy witness on `[0, 2π]`**. -/
theorem witness_periodicTrig_eigenpair_and_raw_sign_discrepancy :
    let Ω := Set.Icc (0 : ℝ) (2 * Real.pi); let δ := 3 * Real.pi; let C := periodicTrigMicromodulus
    let hΩ : volume Ω < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    let hC := isMicromodulus_periodicTrigMicromodulus.isBoundedEvenNonnegKernel
    let cosLp : L2Domain Ω := (MemLp.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)).toLp Real.cos
    IsWeakEigenpair Ω δ C Real.pi cosLp ∧ rayleighQuotientNegL Ω δ C cosLp = Real.pi ∧
      rayleighQuotientRawL Ω δ C cosLp = -Real.pi ∧ peridynamicMinMaxEigenvalue Ω δ C hΩ hC 0 = 0 ∧
      (-peridynamicDirichletForm Ω δ C hΩ hC).courantFischer (l2InnerBilinForm Ω) ⊤ 0 ≤
        -Real.pi := by
  intro Ω δ C hΩ hC
  have hmem : MemLp Real.cos 2 (volume.restrict Ω) := MemLp.of_bound
    Real.continuous_cos.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
  let cosLp : L2Domain Ω := hmem.toLp Real.cos
  have hcos_sq : ‖cosLp‖ ^ 2 = Real.pi := by
    rw [← integral_sq_lp_eq_norm_sq, show ∫ x in Ω, cosLp x ^ 2 = ∫ x in Ω, Real.cos x ^ 2 from
      integral_congr_ae ((MemLp.coeFn_toLp hmem).mono fun x hx ↦ by dsimp only; rw [hx]),
      setIntegral_Icc_zero_two_pi, integral_cos_sq_zero_two_pi]
  have hcos_ne : cosLp ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hcos_sq; exact Real.pi_pos.ne' hcos_sq.symm
  have hweak := classical_to_weak_eigenpair measurableSet_Icc hΩ hC
    isClassicalEigenpair_periodicTrig_cos hmem hcos_ne
  have hmin0 : peridynamicMinMaxEigenvalue Ω δ C hΩ hC 0 = 0 := by
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
    let c1 : L2Domain Ω := Lp.const 2 (volume.restrict Ω) (1 : ℝ)
    have hc1_ne : c1 ≠ 0 := fun h0 ↦ (by linarith [Real.pi_pos] : (2 * Real.pi : ℝ) ≠ 0) (by
      rw [← show ∫ x in Ω, c1 x ^ 2 = 2 * Real.pi from by
        rw [show ∫ x in Ω, c1 x ^ 2 = ∫ _ in Ω, (1 : ℝ) from integral_congr_ae
          ((Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)).mono fun x hx ↦ by
            dsimp only; rw [hx, Function.const_apply, one_pow]), setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring,
        integral_sq_lp_eq_norm_sq, h0, norm_zero, zero_pow two_ne_zero])
    have hweak0 : IsWeakEigenpair Ω δ C 0 c1 := ⟨hc1_ne, fun v ↦ by
      rw [zero_mul, peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply,
        integral_eq_zero_of_ae ((ae_prod_pair (Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ))).mono
          fun z ⟨hz1, hz2⟩ ↦ by change ((c1 z.1 - c1 z.2) * _ * _ = 0); rw [hz1, hz2]; simp),
        mul_zero]⟩
    refine le_antisymm ?_ (peridynamicMinMaxEigenvalue_nonneg hΩ hC 0)
    rw [peridynamicMinMaxEigenvalue_def, ← hweak0.rayleighQuotientNegL_eq,
      rayleighQuotientNegL_eq_rayleighQuotient hΩ hC c1]
    exact LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient Submodule.mem_top hc1_ne
      ⟨0, zero_le_courantFischerSet_peridynamic hΩ hC 0⟩
  have hraw0 : (-peridynamicDirichletForm Ω δ C hΩ hC).courantFischer (l2InnerBilinForm Ω) ⊤ 0 ≤
      -Real.pi := by
    let M := hC.exists_bound.choose
    have hbdd_raw : BddBelow ((-peridynamicDirichletForm Ω δ C hΩ hC).courantFischerSet
        (l2InnerBilinForm Ω) ⊤ 0) := ⟨-(2 * M * (volume Ω).toReal), by
      rintro r ⟨W, ⟨_, hFin, hdim⟩, rfl⟩
      obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 <
        Module.finrank ℝ W)
      refine (?_ : -(2 * M * (volume Ω).toReal) ≤ _).trans (le_csSup
        (LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
          (isPosDefOn_l2InnerBilinForm Ω |>.mono le_top)) ⟨u, ⟨huW, hune⟩, rfl⟩)
      rw [LinearMap.BilinForm.rayleighQuotient_def, LinearMap.BilinForm.neg_apply, neg_div,
        l2InnerBilinForm_apply, real_inner_self_eq_norm_sq, peridynamicDirichletForm_apply]
      have hb := peridynamicSeminormSq_le (δ := δ) hΩ hC hC.exists_bound.choose_spec.1
        hC.exists_bound.choose_spec.2 u; rw [peridynamicSeminormSq_def] at hb
      linarith [(div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hune))).mpr (by linarith :
        peridynamicDirichletPairing Ω δ C u u ≤ 2 * M * (volume Ω).toReal * ‖u‖ ^ 2)]⟩
    refine (LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient Submodule.mem_top
      hcos_ne hbdd_raw).trans_eq ?_
    rw [LinearMap.BilinForm.rayleighQuotient_def, LinearMap.BilinForm.neg_apply, neg_div,
      l2InnerBilinForm_apply, real_inner_self_eq_norm_sq, peridynamicDirichletForm_apply,
      ← rayleighQuotientNegL_def, hweak.rayleighQuotientNegL_eq]
  exact ⟨hweak, hweak.rayleighQuotientNegL_eq, hweak.rayleighQuotientRawL_eq, hmin0, hraw0⟩
/-- **Concrete Poincaré Lax–Milgram witness on `[0, 2π]`** with `quarticBumpMicromodulus (3π)`. -/
theorem witness_quarticBump_poincare_laxMilgram :
    let Ω := Set.Icc (0 : ℝ) (2 * Real.pi); let δ := 3 * Real.pi; let C := quarticBumpMicromodulus δ
    let hΩ : volume Ω < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    let c₀ := (5 * Real.pi ^ 2) ^ 2
    0 < c₀ * (volume Ω).toReal ∧ (∀ w ∈ meanZeroSubspace Ω hΩ,
      c₀ * (volume Ω).toReal * ‖w‖ ^ 2 ≤ peridynamicDirichletPairing Ω δ C w w) ∧
      (∀ f : L2Domain Ω, ∃! u : meanZeroSubspace Ω hΩ, ∀ v : meanZeroSubspace Ω hΩ,
        peridynamicDirichletPairing Ω δ C (u : L2Domain Ω) (v : L2Domain Ω) =
          ⟪f, (v : L2Domain Ω)⟫_ℝ) := by
  intro Ω δ C hΩ c₀
  have hC := (isMicromodulus_quarticBumpMicromodulus
    (by positivity : 0 < 3 * Real.pi)).isBoundedEvenNonnegKernel
  have hcP : 0 < c₀ * (volume Ω).toReal := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    exact mul_pos (by dsimp only [c₀]; positivity) (by linarith [Real.pi_pos])
  have hker : ∀ x ∈ Ω, ∀ y ∈ Ω, c₀ ≤ peridynamicKernel δ C x y := fun x hx y hy ↦ by
    have hle : |x - y| ≤ 2 * Real.pi :=
      abs_le.mpr ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
    have hle' : |y - x| ≤ δ := by rw [abs_sub_comm]; linarith [Real.pi_pos]
    have hle3 : |x - y| ≤ δ := by linarith [Real.pi_pos]
    simp only [peridynamicKernel_apply, hle3, ↓reduceIte, C, quarticBumpMicromodulus_apply, hle']
    have hsq : (y - x) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact pow_le_pow_left₀ (by positivity) (by dsimp only [δ]; linarith [Real.pi_pos]) 2
  have hpoinc (w : L2Domain Ω) (hw : w ∈ meanZeroSubspace Ω hΩ) :=
    peridynamicDirichletPairing_ge_of_kernel_ge hΩ hC hker measurableSet_Icc hw
  exact ⟨hcP, hpoinc, fun f ↦ existsUnique_meanZero_solve_of_coercive hΩ hC hcP hpoinc f⟩
end Witnesses
end Papers.arxiv_2105_14483
end
