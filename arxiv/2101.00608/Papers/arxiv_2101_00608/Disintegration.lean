module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
public import Papers.arxiv_2101_00608.BackwardLumpability
public import Papers.arxiv_2101_00608.GMeasure
public import Papers.arxiv_2101_00608.Lumpability

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

/-!
# Fibre Disintegrations, Continuous Measure Disintegrations, and Relative $g$-Functions

This module formalizes Section 3 (`main.tex`, lines 373–568) and the Section 6 characterization
(`main.tex`, lines 1071–1075) of S. Berghout and E. Verbitskiy, *On regularity of functions of
Markov chains* (`main.tex`).

## Main declarations

- **Fibre disintegrations (`§3`, Def 3.1 & von Neumann existence/uniqueness)**:
  `Dynamics.IsFiberDisintegration`, `Dynamics.IsFiberDisintegration.kernel`,
  `Dynamics.IsFiberDisintegration.toIsFiberwiseDisintegration`,
  `Dynamics.exists_isFiberDisintegration`, `Dynamics.IsFiberDisintegration.ae_eq`.
- **Continuous measure disintegrations (`§3`, CMD & support uniqueness)**:
  `Dynamics.IsContinuousDisintegration`, `Dynamics.IsContinuousDisintegration.eqOn_support`,
  `Dynamics.IsContinuousDisintegration.eq_of_support_eq_univ`,
  `Dynamics.IsContinuousDisintegration.eq_of_sftMarkovMeasure`, and
  `Dynamics.exists_two_isContinuousDisintegration_of_support_ne_univ`.
- **Relative $g$-functions (`§3`, Theorem 3.2 `thm:decomp`)**: `Dynamics.fiberBackwardWeight`,
  `Dynamics.relativeGFunction`, `Dynamics.relativeGFunction_eq_sum_measureReal`,
  `Dynamics.sftBranchTransferOp_relativeGFunction_one`, `Dynamics.measurable_relativeGFunction`,
  `Dynamics.integral_sftMarkovMeasure_factor_eq_sftBranchTransferOp_relativeGFunction`,
  `Dynamics.branchCondProb_ae_eq_branchWeight_relativeGFunction`,
  `Dynamics.condExp_eq_sftBranchTransferOp_relativeGFunction`, `Dynamics.ae_pos_relativeGFunction`,
  `Dynamics.exists_pos_le_relativeGFunction_of_forall_pos_backward`.

Sufficient regularity conditions (`§3`, Corollary 3.3), the 4-state primitive CMD
counterexample, and the `§6` necessary-and-sufficient characterization follow in
`Papers.«arxiv-2101.00608».RelativeGMeasures`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Fibre Disintegrations, Existence, and Almost-Everywhere Uniqueness -/

section FiberDisintegration
section DefAndBridge
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}
variable [MeasurableSpace A] [MeasurableSpace B]

/-- A family `μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)` is a **fibre
disintegration** of `μ` along `oneSidedFactorMap π hπ` (`main.tex`, lines 379–392) if each `μy y`
is a probability measure on `oneSidedFactorFiber π hπ y`, `y ↦ μy y s` is measurable for measurable
`s`, and Bochner integrals decompose against `μ.map (oneSidedFactorMap π hπ)`. -/
@[expose] def IsFiberDisintegration (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T))
    (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)) : Prop :=
  (∀ y, IsProbabilityMeasure (μy y)) ∧
    (∀ y, μy y (oneSidedFactorFiber π hπ y)ᶜ = 0) ∧
    (∀ s : Set (OneSidedMarkovSpace T), MeasurableSet s → Measurable fun y ↦ μy y s) ∧
    ∀ f : OneSidedMarkovSpace T → ℝ, Integrable f μ →
      ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(μy y) ∂(μ.map (oneSidedFactorMap π hπ))

lemma isFiberDisintegration_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T))
    (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)) :
    IsFiberDisintegration π hπ μ μy =
      ((∀ y, IsProbabilityMeasure (μy y)) ∧
        (∀ y, μy y (oneSidedFactorFiber π hπ y)ᶜ = 0) ∧
        (∀ s : Set (OneSidedMarkovSpace T), MeasurableSet s → Measurable fun y ↦ μy y s) ∧
        ∀ f : OneSidedMarkovSpace T → ℝ, Integrable f μ →
          ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(μy y) ∂(μ.map (oneSidedFactorMap π hπ))) := rfl

@[simp, grind =] lemma isFiberDisintegration_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)} :
    IsFiberDisintegration π hπ μ μy ↔
      (∀ y, IsProbabilityMeasure (μy y)) ∧
        (∀ y, μy y (oneSidedFactorFiber π hπ y)ᶜ = 0) ∧
        (∀ s : Set (OneSidedMarkovSpace T), MeasurableSet s → Measurable fun y ↦ μy y s) ∧
        ∀ f : OneSidedMarkovSpace T → ℝ, Integrable f μ →
          ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(μy y) ∂(μ.map (oneSidedFactorMap π hπ)) := Iff.rfl

variable {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
variable {μ : Measure (OneSidedMarkovSpace T)}
variable {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}

lemma IsFiberDisintegration.isProbabilityMeasure (h : IsFiberDisintegration π hπ μ μy)
    (y : OneSidedMarkovSpace T') : IsProbabilityMeasure (μy y) := h.1 y
lemma IsFiberDisintegration.fiber_compl_eq_zero (h : IsFiberDisintegration π hπ μ μy)
    (y : OneSidedMarkovSpace T') : μy y (oneSidedFactorFiber π hπ y)ᶜ = 0 := h.2.1 y

lemma IsFiberDisintegration.fiber_eq_one [Countable A] [MeasurableSingletonClass A]
    (h : IsFiberDisintegration π hπ μ μy) (y : OneSidedMarkovSpace T') :
    μy y (oneSidedFactorFiber π hπ y) = 1 := by
  have _ := h.isProbabilityMeasure y
  have hcompl := h.fiber_compl_eq_zero y
  rw [measure_compl (measurableSet_oneSidedFactorFiber π hπ y) (measure_ne_top _ _), measure_univ,
    tsub_eq_zero_iff_le] at hcompl
  exact le_antisymm prob_le_one hcompl

lemma IsFiberDisintegration.measurableSet_apply (h : IsFiberDisintegration π hπ μ μy)
    {s : Set (OneSidedMarkovSpace T)} (hs : MeasurableSet s) : Measurable fun y ↦ μy y s :=
  h.2.2.1 s hs
lemma IsFiberDisintegration.integral_eq (h : IsFiberDisintegration π hπ μ μy)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(μy y) ∂(μ.map (oneSidedFactorMap π hπ)) := h.2.2.2 f hf

/-- Package a fibre disintegration `μy` as a Markov kernel. -/
@[expose] def IsFiberDisintegration.kernel (h : IsFiberDisintegration π hπ μ μy) :
    Kernel (OneSidedMarkovSpace T') (OneSidedMarkovSpace T) where
  toFun := μy
  measurable' := Measure.measurable_of_measurable_coe μy h.2.2.1

@[simp, grind =] lemma IsFiberDisintegration.kernel_apply (h : IsFiberDisintegration π hπ μ μy)
    (y : OneSidedMarkovSpace T') : h.kernel y = μy y := rfl
lemma IsFiberDisintegration.isMarkovKernel (h : IsFiberDisintegration π hπ μ μy) :
    IsMarkovKernel h.kernel := ⟨h.isProbabilityMeasure⟩
lemma IsFiberDisintegration.stronglyMeasurable_integral (h : IsFiberDisintegration π hπ μ μy)
    {f : OneSidedMarkovSpace T → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun y ↦ ∫ x, f x ∂(μy y) := hf.integral_kernel (κ := h.kernel)

/-- Bridge from `Dynamics.IsFiberDisintegration` to `MeasureTheory.IsFiberwiseDisintegration`. -/
theorem IsFiberDisintegration.toIsFiberwiseDisintegration [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] [IsFiniteMeasure μ]
    (h : IsFiberDisintegration π hπ μ μy) :
    MeasureTheory.IsFiberwiseDisintegration (oneSidedFactorMap π hπ) μ ∅ h.kernel := by
  have _ : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  refine MeasureTheory.isFiberwiseDisintegration_iff.mpr
    ⟨MeasurableSet.empty, measure_empty, fun _ hy ↦ absurd hy (notMem_empty _), fun y _ ↦ ?_,
      fun s hs ↦ ?_⟩
  · have _ : IsProbabilityMeasure (h.kernel y) := h.isProbabilityMeasure y
    exact ⟨inferInstance, inferInstance, inferInstance, h.fiber_compl_eq_zero y⟩
  · let ν := μ.map (oneSidedFactorMap π hπ)
    have _ : IsFiniteMeasure ν := inferInstance
    have hμ_le : ∀ y, μy y s ≤ 1 := fun y ↦ by have _ := h.isProbabilityMeasure y; exact prob_le_one
    have hL_lt : ∫⁻ y, h.kernel y s ∂ν < ⊤ :=
      (lintegral_mono hμ_le).trans_lt (by rw [lintegral_const, one_mul]; exact measure_lt_top _ _)
    have hs_int : Integrable (s.indicator (1 : OneSidedMarkovSpace T → ℝ)) μ :=
      (integrableOn_const (hs := measure_ne_top μ s)).integrable_indicator hs
    have hind := h.integral_eq hs_int
    simp_rw [integral_indicator_one hs, measureReal_def] at hind
    have htoReal : ∫ y, (μy y s).toReal ∂ν = (∫⁻ y, μy y s ∂ν).toReal :=
      integral_toReal (h.measurableSet_apply hs).aemeasurable
        (Eventually.of_forall fun y ↦ lt_of_le_of_lt (hμ_le y) ENNReal.one_lt_top)
    rw [← ENNReal.toReal_eq_toReal_iff' hL_lt.ne (measure_ne_top μ s)]
    simpa only [h.kernel_apply, ← htoReal] using hind.symm

/-- **Almost-everywhere uniqueness (`main.tex`, line 395)**: any two fibre disintegrations of a
finite Borel measure `μ` agree `(μ.map (oneSidedFactorMap π hπ))`-almost everywhere. -/
theorem IsFiberDisintegration.ae_eq [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [BorelSpace A] [Countable B] [TopologicalSpace B] [DiscreteTopology B]
    [IsFiniteMeasure μ] {μy₁ μy₂ : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (h₁ : IsFiberDisintegration π hπ μ μy₁) (h₂ : IsFiberDisintegration π hπ μ μy₂) :
    μy₁ =ᵐ[μ.map (oneSidedFactorMap π hπ)] μy₂ :=
  have _ : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  h₁.toIsFiberwiseDisintegration.ae_eq (measurable_oneSidedFactorMap π hπ)
    h₂.toIsFiberwiseDisintegration

end DefAndBridge

section Existence
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

private noncomputable def minFiberNext {m : ℕ} (e : A ≃ Fin m) (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') {n : ℕ}
    (prev : { p : Fin n → A // (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T p).Nonempty }) :
    { a : A // (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T (Fin.snoc prev.1 a)).Nonempty ∧
      ∀ b, (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T (Fin.snoc prev.1 b)).Nonempty →
        e a ≤ e b } := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T (Fin.snoc prev.1 (e.symm k))).Nonempty
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxf, hxc⟩ := prev.2
    exact ⟨e (x.1 n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxf,
      Fin.lastCases (by simp [Fin.snoc_last]) (fun i ↦ by simpa [Fin.snoc_castSucc] using hxc i)⟩⟩
  refine ⟨e.symm (S.min' hS_ne), (Finset.mem_filter.mp (S.min'_mem hS_ne)).2, fun b hb ↦ ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le S (e b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩)

private noncomputable def minFiberPrefix [Fintype A] {m : ℕ} (e : A ≃ Fin m) (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T') :
    (n : ℕ) → { p : Fin n → A // (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T p).Nonempty }
  | 0 => ⟨Fin.elim0, by obtain ⟨x, hx⟩ := hsurj y; exact ⟨x, hx, fun i ↦ i.elim0⟩⟩
  | n + 1 =>
    ⟨Fin.snoc (minFiberPrefix e π hπ hsurj y n).1
      (minFiberNext e π hπ y (minFiberPrefix e π hπ hsurj y n)).1,
      (minFiberNext e π hπ y (minFiberPrefix e π hπ hsurj y n)).2.1⟩

private lemma minFiberPrefix_init [Fintype A] {m : ℕ} (e : A ≃ Fin m) (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T')
    (n : ℕ) :
    Fin.init (minFiberPrefix e π hπ hsurj y (n + 1)).1 =
      (minFiberPrefix e π hπ hsurj y n).1 := by
  dsimp [minFiberPrefix]; rw [Fin.init_snoc]

private lemma minFiberPrefix_val_eq [Fintype A] {m : ℕ} (e : A ≃ Fin m) (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T')
    {k n : ℕ} (hkn : k ≤ n) (i : Fin k) :
    (minFiberPrefix e π hπ hsurj y n).1 ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ =
      (minFiberPrefix e π hπ hsurj y k).1 i := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkn; rfl
  | succ r ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hr : k ≤ r := Nat.lt_succ_iff.mp hlt
      have hstep := congrFun (minFiberPrefix_init e π hπ hsurj y r) ⟨i.1, lt_of_lt_of_le i.2 hr⟩
      rw [Fin.init_def] at hstep; exact hstep.trans (ih hr)

private lemma isClosed_image_oneSidedCylinder [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [T2Space B] (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    {n : ℕ} (q : Fin n → A) :
    IsClosed {y : OneSidedMarkovSpace T' |
      (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T q).Nonempty} := by
  rw [show {y : OneSidedMarkovSpace T' |
      (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T q).Nonempty} =
      oneSidedFactorMap π hπ '' oneSidedCylinder T q from by
    ext y; exact ⟨fun ⟨x, hxf, hxc⟩ ↦ ⟨x, hxc, by simpa [oneSidedFactorFiber_def] using hxf⟩,
      fun ⟨x, hxc, hxy⟩ ↦ ⟨x, by simpa [oneSidedFactorFiber_def] using hxy, hxc⟩⟩]
  exact ((isClopen_oneSidedCylinder T q).isClosed.isCompact.image
    (continuous_oneSidedFactorMap π hπ)).isClosed

private lemma measurableSet_minFiberPrefix_eq [Fintype A] {m : ℕ} (e : A ≃ Fin m)
    [TopologicalSpace A] [DiscreteTopology A] [Countable B] [TopologicalSpace B]
    [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) :
    ∀ (n : ℕ) (p : Fin n → A),
      MeasurableSet {y : OneSidedMarkovSpace T' | (minFiberPrefix e π hπ hsurj y n).1 = p}
  | 0, p => by
    have : {y : OneSidedMarkovSpace T' | (minFiberPrefix e π hπ hsurj y 0).1 = p} = Set.univ := by
      ext y; simp [Subsingleton.elim _ p]
    rw [this]; exact MeasurableSet.univ
  | n + 1, p => by
    classical
    have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
    let p0 : Fin n → A := Fin.init p; let a0 : A := p (Fin.last n)
    have hsnoc : Fin.snoc p0 a0 = p := Fin.snoc_init_self p
    have heq : {y : OneSidedMarkovSpace T' | (minFiberPrefix e π hπ hsurj y (n + 1)).1 = p} =
        {y | (minFiberPrefix e π hπ hsurj y n).1 = p0} ∩
          {y | (oneSidedFactorFiber π hπ y ∩ oneSidedCylinder T p).Nonempty} ∩
          ⋂ a ∈ Finset.univ.filter (fun a : A ↦ e a < e a0),
            ({y | (oneSidedFactorFiber π hπ y ∩
              oneSidedCylinder T (Fin.snoc p0 a)).Nonempty})ᶜ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine ⟨fun hp ↦ ?_, fun ⟨⟨hy_init, hne_p⟩, hmin⟩ ↦ ?_⟩
      · have hy_init : (minFiberPrefix e π hπ hsurj y n).1 = p0 := by
          rw [← minFiberPrefix_init, hp]
        refine ⟨⟨hy_init, by simpa [hp] using (minFiberPrefix e π hπ hsurj y (n + 1)).2⟩,
          fun a ha hne_a ↦ ?_⟩
        have hy_last : (minFiberNext e π hπ y (minFiberPrefix e π hπ hsurj y n)).1 = a0 := by
          simpa [minFiberPrefix, Fin.snoc_last] using congrFun hp (Fin.last n)
        exact absurd (hy_last ▸ (minFiberNext e π hπ y _).2.2 a (by simpa [hy_init] using hne_a))
          (not_le_of_gt ha)
      · have hy_last : (minFiberNext e π hπ y (minFiberPrefix e π hπ hsurj y n)).1 = a0 := by
          refine e.injective (le_antisymm
            ((minFiberNext e π hπ y _).2.2 a0 (by simpa [hy_init, hsnoc] using hne_p)) ?_)
          by_contra! hlt
          exact hmin _ hlt (by
            simpa [hy_init] using
              (minFiberNext e π hπ y (minFiberPrefix e π hπ hsurj y n)).2.1)
        exact show Fin.snoc (minFiberPrefix e π hπ hsurj y n).1
          (minFiberNext e π hπ y _).1 = p by rw [hy_last, hy_init, hsnoc]
    rw [heq]
    exact ((measurableSet_minFiberPrefix_eq e π hπ hsurj n p0).inter
      (isClosed_image_oneSidedCylinder π hπ p).measurableSet).inter
      (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
        (isClosed_image_oneSidedCylinder π hπ (Fin.snoc p0 a)).measurableSet.compl)

private noncomputable def fiberSelector [Fintype A] {m : ℕ} (e : A ≃ Fin m)
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T') :
    OneSidedMarkovSpace T :=
  ⟨fun n ↦ (minFiberPrefix e π hπ hsurj y (n + 1)).1 (Fin.last n), fun n ↦ by
    obtain ⟨x, _, hxc⟩ := (minFiberPrefix e π hπ hsurj y (n + 2)).2
    have h0 : x.1 n = (minFiberPrefix e π hπ hsurj y (n + 1)).1 (Fin.last n) := by
      simpa using (hxc ⟨n, by omega⟩).trans
        (minFiberPrefix_val_eq e π hπ hsurj y (by omega : n + 1 ≤ n + 2) (Fin.last n))
    have h1 := hxc (Fin.last (n + 1))
    dsimp only; rw [← h0, ← h1]; exact x.2 n⟩

private lemma measurable_fiberSelector [Fintype A] {m : ℕ} (e : A ≃ Fin m) [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [Countable B]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) :
    Measurable (fiberSelector e π hπ hsurj) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun n s _ ↦ ?_)
  have hpre : (fun y ↦ (fiberSelector e π hπ hsurj y).1 n) ⁻¹' s =
      ⋃ p ∈ {p : Fin (n + 1) → A | p (Fin.last n) ∈ s},
        {y : OneSidedMarkovSpace T' | (minFiberPrefix e π hπ hsurj y (n + 1)).1 = p} := by
    ext y; simp [fiberSelector]
  change MeasurableSet ((fun y ↦ (fiberSelector e π hπ hsurj y).1 n) ⁻¹' s)
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦
    measurableSet_minFiberPrefix_eq e π hπ hsurj (n + 1) p

/-- **Von Neumann existence (`main.tex`, line 395)**: for finite discrete Borel alphabets `A, B`,
any surjective `1`-block factor map `oneSidedFactorMap π hπ`, and any Borel probability measure `μ`
on `OneSidedMarkovSpace T`, there exists a fibre disintegration `μy` of `μ` on all fibres. -/
theorem exists_isFiberDisintegration [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Finite B] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ] :
    ∃ μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T),
      IsFiberDisintegration π hπ μ μy := by
  classical
  let _ := Fintype.ofFinite A; let e := Fintype.equivFin A
  have _ : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  obtain ⟨N, κ₀, hκ⟩ :=
    MeasureTheory.exists_isFiberwiseDisintegration (measurable_oneSidedFactorMap π hπ) μ
  let sel := fiberSelector e π hπ hsurj
  let μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T) :=
    fun y ↦ if y ∈ N then Measure.dirac (sel y) else κ₀ y
  refine ⟨μy, isFiberDisintegration_iff.mpr ⟨fun y ↦ ?_, fun y ↦ ?_, fun s hs ↦ ?_,
    fun f hf ↦ ?_⟩⟩
  · dsimp only [μy]; split_ifs with hy
    · infer_instance
    · exact hκ.isProbabilityMeasure_of_notMem hy
  · dsimp only [μy]; split_ifs with hy
    · have hmem : sel y ∈ oneSidedFactorFiber π hπ y := mem_oneSidedFactorFiber_iff.mpr fun n ↦ by
        obtain ⟨x, hxf, hxc⟩ := (minFiberPrefix e π hπ hsurj y (n + 1)).2
        rw [show (sel y).1 n = x.1 n from (hxc (Fin.last n)).symm]
        exact mem_oneSidedFactorFiber_iff.mp hxf n
      rw [Measure.dirac_apply' _ (measurableSet_oneSidedFactorFiber π hπ y).compl,
        Set.indicator_of_notMem (not_not.mpr hmem)]
    · exact hκ.fiber_compl_null_of_notMem hy
  · rw [show (fun y ↦ μy y s) = fun y ↦
        if y ∈ N then s.indicator (1 : OneSidedMarkovSpace T → ℝ≥0∞) (sel y) else κ₀ y s from
      funext fun y ↦ by dsimp only [μy]; split_ifs <;> simp [Measure.dirac_apply' _ hs]]
    exact Measurable.ite hκ.measurableSet
      ((measurable_const.indicator hs).comp (measurable_fiberSelector e π hπ hsurj))
      (Kernel.measurable_coe κ₀ hs)
  · rw [hκ.integral_eq hf]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hκ.map_null] with y hyN; simp [μy, hyN]

end Existence
end FiberDisintegration

/-! ### 2. Continuous Measure Disintegrations, Support Uniqueness, and Non-Uniqueness Witness -/

section ContinuousDisintegration
section DefAndUniqueness
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}
variable [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]

/-- A fibre disintegration `μy` is a **Continuous Measure Disintegration (CMD)** (`main.tex`,
lines 396–400) if `y ↦ ∫ x, f x ∂(μy y)` is continuous for every `f ∈ C(OneSidedMarkovSpace T, ℝ)`.
-/
@[expose] def IsContinuousDisintegration (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T))
    (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)) : Prop :=
  IsFiberDisintegration π hπ μ μy ∧
    ∀ f : C(OneSidedMarkovSpace T, ℝ), Continuous fun y ↦ ∫ x, f x ∂(μy y)

lemma isContinuousDisintegration_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T))
    (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)) :
    IsContinuousDisintegration π hπ μ μy =
      (IsFiberDisintegration π hπ μ μy ∧
        ∀ f : C(OneSidedMarkovSpace T, ℝ), Continuous fun y ↦ ∫ x, f x ∂(μy y)) := rfl

@[simp, grind =] lemma isContinuousDisintegration_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)} :
    IsContinuousDisintegration π hπ μ μy ↔
      IsFiberDisintegration π hπ μ μy ∧
        ∀ f : C(OneSidedMarkovSpace T, ℝ), Continuous fun y ↦ ∫ x, f x ∂(μy y) := Iff.rfl

variable {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
variable {μ : Measure (OneSidedMarkovSpace T)}
variable {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}

lemma IsContinuousDisintegration.isFiberDisintegration
    (h : IsContinuousDisintegration π hπ μ μy) : IsFiberDisintegration π hπ μ μy := h.1
lemma IsContinuousDisintegration.continuous_integral
    (h : IsContinuousDisintegration π hπ μ μy) (f : C(OneSidedMarkovSpace T, ℝ)) :
    Continuous fun y ↦ ∫ x, f x ∂(μy y) := h.2 f

/-- **Support uniqueness of CMDs**: any two CMDs of a finite Borel measure `μ` agree pointwise on
`(μ.map (oneSidedFactorMap π hπ)).support`. -/
theorem IsContinuousDisintegration.eqOn_support [Finite A] [DiscreteTopology A] [BorelSpace A]
    [Countable B] [DiscreteTopology B] [IsFiniteMeasure μ]
    {μy₁ μy₂ : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (h₁ : IsContinuousDisintegration π hπ μ μy₁)
    (h₂ : IsContinuousDisintegration π hπ μ μy₂) :
    Set.EqOn μy₁ μy₂ (μ.map (oneSidedFactorMap π hπ)).support := by
  have _ : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  have hae := h₁.isFiberDisintegration.ae_eq h₂.isFiberDisintegration
  intro y hy; rw [Measure.support_eq_forall_isOpen] at hy
  have _ := h₁.isFiberDisintegration.isProbabilityMeasure y
  have _ := h₂.isFiberDisintegration.isProbabilityMeasure y
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_; by_contra hne
  exact (hy _ hne (isOpen_ne_fun (h₁.continuous_integral f.toContinuousMap)
    (h₂.continuous_integral f.toContinuousMap))).ne'
    (ae_iff.mp (hae.mono fun z hz ↦ by simp [hz]))

/-- When `μ.map (oneSidedFactorMap π hπ)` has full support `Set.univ`, a CMD is globally unique. -/
theorem IsContinuousDisintegration.eq_of_support_eq_univ [Finite A] [DiscreteTopology A]
    [BorelSpace A] [Countable B] [DiscreteTopology B] [IsFiniteMeasure μ]
    (hsupp : (μ.map (oneSidedFactorMap π hπ)).support = Set.univ)
    {μy₁ μy₂ : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (h₁ : IsContinuousDisintegration π hπ μ μy₁)
    (h₂ : IsContinuousDisintegration π hπ μ μy₂) : μy₁ = μy₂ :=
  funext fun y ↦ h₁.eqOn_support h₂ (hsupp ▸ Set.mem_univ y)

/-- For the stationary SFT Markov measure of an irreducible stochastic matrix and a surjective
`1`-block factor map, continuous measure disintegrations are globally unique (`main.tex`,
line 400 under full support). -/
theorem IsContinuousDisintegration.eq_of_sftMarkovMeasure [Fintype A] [DecidableEq A] [Nonempty A]
    [DiscreteTopology A] [BorelSpace A] [Countable B] [DiscreteTopology B] [BorelSpace B]
    {P : Matrix.rowStochastic ℝ≥0 A} (hP : Matrix.rowStochastic.IsIrreducible P)
    {π : A → B} (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ))
    {μy₁ μy₂ : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h₁ : IsContinuousDisintegration π hπ
      (sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure) μy₁)
    (h₂ : IsContinuousDisintegration π hπ
      (sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure) μy₂) :
    μy₁ = μy₂ := by
  let μ := sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure
  refine h₁.eq_of_support_eq_univ (by
    rw [Measure.support_eq_forall_isOpen]; ext y
    simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    intro U hyU hU_open; obtain ⟨x, rfl⟩ := hsurj y
    rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) hU_open.measurableSet]
    have hx_supp := support_sftMarkovMeasure_stationaryPMF hP ▸ Set.mem_univ x
    rw [Measure.support_eq_forall_isOpen] at hx_supp
    exact hx_supp _ hyU (hU_open.preimage (continuous_oneSidedFactorMap π hπ))) h₂

/-- **Non-uniqueness of CMDs when `supp(ν) ≠ Set.univ` (`main.tex`, line 400)**: on the surjective
`1`-block factor `FullRel (Fin 2 × Fin 2) → FullRel (Fin 2)` given by `Prod.fst`, the Dirac
probability measure at `(0, 0)^∞` admits two distinct CMDs differing outside `{(0)^∞}`. -/
theorem exists_two_isContinuousDisintegration_of_support_ne_univ :
    ∃ (μ : Measure (OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2))))
      (μy₁ μy₂ : OneSidedMarkovSpace (FullRel (Fin 2)) →
        Measure (OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2)))),
      IsProbabilityMeasure μ ∧
      (μ.map (oneSidedFactorMap (T := FullRel (Fin 2 × Fin 2)) (T' := FullRel (Fin 2))
        Prod.fst (fun _ _ _ ↦ trivial))).support ≠ Set.univ ∧
      IsContinuousDisintegration Prod.fst (fun _ _ _ ↦ trivial) μ μy₁ ∧
      IsContinuousDisintegration Prod.fst (fun _ _ _ ↦ trivial) μ μy₂ ∧
      μy₁ ≠ μy₂ := by
  let hπ : ∀ a a' : Fin 2 × Fin 2, FullRel (Fin 2 × Fin 2) a a' →
      FullRel (Fin 2) a.1 a'.1 := fun _ _ _ ↦ trivial
  let x₀ : OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2)) := constOneSidedFull (0, 0)
  let y₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := constOneSidedFull 0
  let y₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := constOneSidedFull 1
  let μ : Measure (OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2))) := Measure.dirac x₀
  let lift0 : OneSidedMarkovSpace (FullRel (Fin 2)) →
      OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2)) :=
    fun y ↦ ⟨fun n ↦ (y.1 n, 0), fun _ ↦ trivial⟩
  let lift1 : OneSidedMarkovSpace (FullRel (Fin 2)) →
      OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2)) :=
    fun y ↦ ⟨fun n ↦ (y.1 n, if y.1 0 = 0 then 0 else 1), fun _ ↦ trivial⟩
  have hcont0 : Continuous lift0 := continuous_induced_rng.mpr (continuous_pi fun n ↦
    ((continuous_apply n).comp continuous_subtype_val).prodMk continuous_const)
  have hcont1 : Continuous lift1 := continuous_induced_rng.mpr (continuous_pi fun n ↦
    ((continuous_apply n).comp continuous_subtype_val).prodMk
      ((continuous_of_discreteTopology (f := fun b : Fin 2 ↦
        if b = 0 then (0 : Fin 2) else 1)).comp ((continuous_apply 0).comp continuous_subtype_val)))
  have hmap : μ.map (oneSidedFactorMap Prod.fst hπ) = Measure.dirac y₀ := by
    rw [Measure.map_dirac' (measurable_oneSidedFactorMap Prod.fst hπ) x₀]; rfl
  have hsupp_ne : (μ.map (oneSidedFactorMap Prod.fst hπ)).support ≠ Set.univ := by
    rw [hmap]; intro h
    have hsub : (Measure.dirac y₀).support ⊆ ({y₀} : Set _) :=
      Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun z ↦ z.1 0) (Set.mem_singleton_iff.mp
      (hsub (h ▸ Set.mem_univ y₁))))
  have hmk : ∀ lift : OneSidedMarkovSpace (FullRel (Fin 2)) →
        OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2)),
      Continuous lift → (∀ y, lift y ∈ oneSidedFactorFiber Prod.fst hπ y) → lift y₀ = x₀ →
      IsContinuousDisintegration Prod.fst hπ μ (fun y ↦ Measure.dirac (lift y)) :=
    fun lift hcont hmem hy0 ↦ ⟨⟨fun _ ↦ inferInstance, fun y ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_oneSidedFactorFiber Prod.fst hπ y).compl,
        Set.indicator_of_notMem (not_not.mpr (hmem y))],
      fun s hs ↦ by
        rw [show (fun y ↦ Measure.dirac (lift y) s) =
            s.indicator (1 : OneSidedMarkovSpace (FullRel (Fin 2 × Fin 2)) → ℝ≥0∞) ∘ lift from
          funext fun y ↦ by rw [Function.comp_apply, Measure.dirac_apply' _ hs]]
        exact (measurable_const.indicator hs).comp hcont.measurable,
      fun f _ ↦ by rw [hmap, integral_dirac]; dsimp only; rw [integral_dirac, integral_dirac, hy0]⟩,
    fun f ↦ by simp_rw [integral_dirac]; exact f.continuous.comp hcont⟩
  refine ⟨μ, fun y ↦ Measure.dirac (lift0 y), fun y ↦ Measure.dirac (lift1 y), inferInstance,
    hsupp_ne, hmk lift0 hcont0 (fun y ↦ mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl) rfl,
    hmk lift1 hcont1 (fun y ↦ mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl)
      (Subtype.ext (funext fun _ ↦ rfl)), fun h ↦ ?_⟩
  have h1 := congrArg (fun m ↦ m y₁ {lift0 y₁}) h
  have hne_pt : lift0 y₁ ≠ lift1 y₁ :=
    fun heq ↦ Fin.zero_ne_one (congrArg (fun x ↦ (x.1 0).2) heq)
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
  rw [Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne_pt.symm)] at h1
  exact one_ne_zero h1

end DefAndUniqueness
end ContinuousDisintegration

/-! ### 3. Relative $g$-Functions and Consistency of Factor Measures (`main.tex`, Theorem 3.2) -/

section RelativeGFunction

private lemma iUnion_oneSidedAtomSet {A : Type*} [Fintype A] (T : A → A → Prop) :
    (Set.univ : Set (OneSidedMarkovSpace T)) =
      ⋃ a' ∈ (Finset.univ : Finset A), oneSidedAtomSet T a' := by
  ext x; simp [oneSidedAtomSet_def]

private lemma pairwiseDisjoint_oneSidedAtomSet {A : Type*} [Fintype A] (T : A → A → Prop) :
    ((Finset.univ : Finset A) : Set A).PairwiseDisjoint (oneSidedAtomSet T) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_oneSidedAtomSet_iff.mp hx₁).symm.trans (mem_oneSidedAtomSet_iff.mp hx₂))

section DefAndBasic
variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Backward Markov transition flux sum `G^b(x) = ∑_{a ∈ π⁻¹(b)} p_a P_{a, x₀} / p_{x₀}` on
`OneSidedMarkovSpace P.val.supportRel` (`main.tex`, lines 531 & 551). -/
@[expose] noncomputable def fiberBackwardWeight (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (b : B) (x : OneSidedMarkovSpace P.val.supportRel) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), markovBackwardRatio P p a (x.1 0)

lemma fiberBackwardWeight_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (b : B) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberBackwardWeight P p π b x =
      ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), markovBackwardRatio P p a (x.1 0) := rfl

@[simp, grind =] lemma fiberBackwardWeight_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (b : B) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberBackwardWeight P p π b x =
      ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), markovBackwardRatio P p a (x.1 0) := rfl

lemma fiberBackwardWeight_nonneg (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (b : B) (x : OneSidedMarkovSpace P.val.supportRel) :
    0 ≤ fiberBackwardWeight P p π b x :=
  Finset.sum_nonneg fun a _ ↦ by rw [markovBackwardRatio_apply]; positivity

private lemma sum_markovBackwardRatio_eq_one_at [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (x : OneSidedMarkovSpace P.val.supportRel) :
    ∑ a : A, markovBackwardRatio P p a (x.1 0) = 1 := by
  simpa only [sftBranchTransferOp_def, mul_one, branchWeight_markovGFunction] using
    sftBranchTransferOp_markovGFunction_one hp_inv hp_pos x

lemma fiberBackwardWeight_le_one [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B) (b : B) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberBackwardWeight P p π b x ≤ 1 := by
  rw [fiberBackwardWeight_apply, ← sum_markovBackwardRatio_eq_one_at hp_inv hp_pos x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
    rw [markovBackwardRatio_apply]; positivity

lemma continuous_fiberBackwardWeight [TopologicalSpace A] [DiscreteTopology A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B) (b : B) :
    Continuous (fiberBackwardWeight P p π b) := by
  change Continuous ((fun a' : A ↦
      ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), markovBackwardRatio P p a a') ∘
    fun x : OneSidedMarkovSpace P.val.supportRel ↦ x.1 0)
  exact continuous_of_discreteTopology.comp ((continuous_apply 0).comp continuous_subtype_val)

lemma measurable_fiberBackwardWeight [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B) (b : B) :
    Measurable (fiberBackwardWeight P p π b) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact (continuous_fiberBackwardWeight P p π b).measurable

private lemma fiberBackwardWeight_abs_le (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (b : B) (x : OneSidedMarkovSpace P.val.supportRel) :
    |fiberBackwardWeight P p π b x| ≤ ∑ q : A × A, |markovBackwardRatio P p q.1 q.2| := by
  rw [abs_of_nonneg (fiberBackwardWeight_nonneg P p π b x), fiberBackwardWeight_apply]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
    rw [markovBackwardRatio_apply]; positivity).trans ?_
  calc ∑ a : A, markovBackwardRatio P p a (x.1 0)
      ≤ ∑ a : A, |markovBackwardRatio P p a (x.1 0)| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ = ∑ q ∈ Finset.univ.image (fun a ↦ (a, x.1 0)), |markovBackwardRatio P p q.1 q.2| :=
        (Finset.sum_image (f := fun q : A × A ↦ |markovBackwardRatio P p q.1 q.2|)
          (g := fun a ↦ (a, x.1 0)) fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

section RelativeGFunctionDefs
variable [MeasurableSpace A]

/-- **Relative $g$-function** (`main.tex`, Theorem 3.2 `\eqref{tildeg}`):
`g̃(y) = ∫ x, fiberBackwardWeight P p π (y.1 0) x ∂(μy (oneSidedMarkovShift T' y))`. -/
@[expose] noncomputable def relativeGFunction {T' : B → B → Prop} (P : Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (π : A → B)
    (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel))
    (y : OneSidedMarkovSpace T') : ℝ :=
  ∫ x, fiberBackwardWeight P p π (y.1 0) x ∂(μy (oneSidedMarkovShift T' y))

lemma relativeGFunction_def {T' : B → B → Prop} (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel))
    (y : OneSidedMarkovSpace T') :
    relativeGFunction P p π μy y =
      ∫ x, fiberBackwardWeight P p π (y.1 0) x ∂(μy (oneSidedMarkovShift T' y)) := rfl

@[simp, grind =] lemma relativeGFunction_apply {T' : B → B → Prop} (P : Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (π : A → B)
    (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel))
    (y : OneSidedMarkovSpace T') :
    relativeGFunction P p π μy y =
      ∫ x, fiberBackwardWeight P p π (y.1 0) x ∂(μy (oneSidedMarkovShift T' y)) := rfl

lemma relativeGFunction_nonneg {T' : B → B → Prop} (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel))
    (y : OneSidedMarkovSpace T') : 0 ≤ relativeGFunction P p π μy y :=
  integral_nonneg fun x ↦ fiberBackwardWeight_nonneg P p π (y.1 0) x

lemma relativeGFunction_le_one [MeasurableSingletonClass A] {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hprob : ∀ z, IsProbabilityMeasure (μy z)) (y : OneSidedMarkovSpace T') :
    relativeGFunction P p π μy y ≤ 1 := by
  have _ := hprob (oneSidedMarkovShift T' y)
  have hle : ∫ x, fiberBackwardWeight P p π (y.1 0) x ∂(μy (oneSidedMarkovShift T' y)) ≤
      ∫ _ : OneSidedMarkovSpace P.val.supportRel, (1 : ℝ) ∂(μy (oneSidedMarkovShift T' y)) :=
    integral_mono_of_nonneg (Eventually.of_forall fun x ↦ fiberBackwardWeight_nonneg P p π _ x)
      (integrable_const 1)
      (Eventually.of_forall fun x ↦ fiberBackwardWeight_le_one hp_inv hp_pos π _ x)
  simpa using hle

/-- Atom-measure expansion matching the right-hand side of `\eqref{tildeg}` (`main.tex`, line 427):
`g̃(y) = ∑_{a' ∈ π⁻¹ y₁} (∑_{a ∈ π⁻¹ y₀} p_a P_{a,a'} / p_{a'}) μ_{Ty}(₀[a'])`. -/
theorem relativeGFunction_eq_sum_measureReal [MeasurableSingletonClass A] [MeasurableSpace B]
    {T' : B → B → Prop} (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) (y : OneSidedMarkovSpace T') :
    relativeGFunction P p π μy y =
      ∑ a' ∈ Finset.univ.filter (fun a' ↦ π a' = y.1 1),
        (∑ a ∈ Finset.univ.filter (fun a ↦ π a = y.1 0), markovBackwardRatio P p a a') *
          (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') := by
  let z := oneSidedMarkovShift T' y
  have _ := hμy.isProbabilityMeasure z
  have hf_int : Integrable (fiberBackwardWeight P p π (y.1 0)) (μy z) :=
    Integrable.of_bound (measurable_fiberBackwardWeight P p π (y.1 0)).aestronglyMeasurable _
      (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ fiberBackwardWeight_abs_le P p π _ x)
  rw [relativeGFunction_apply, ← setIntegral_univ, iUnion_oneSidedAtomSet P.val.supportRel,
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun a' _ ↦ measurableSet_oneSidedAtomSet _ a')
      (pairwiseDisjoint_oneSidedAtomSet P.val.supportRel) (fun _ _ ↦ hf_int.integrableOn)]
  have hterm : ∀ a' : A, ∫ x in oneSidedAtomSet P.val.supportRel a',
      fiberBackwardWeight P p π (y.1 0) x ∂(μy z) =
      (∑ a ∈ Finset.univ.filter (fun a ↦ π a = y.1 0), markovBackwardRatio P p a a') *
        (μy z).real (oneSidedAtomSet P.val.supportRel a') := fun a' ↦ by
    rw [setIntegral_congr_fun (measurableSet_oneSidedAtomSet _ a') (fun x hx ↦ by
      rw [fiberBackwardWeight_apply, mem_oneSidedAtomSet_iff.mp hx]), setIntegral_const,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun a' _ ↦ hterm a'), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  split_ifs with hpi
  · rfl
  · have hsub : oneSidedAtomSet P.val.supportRel a' ⊆ (oneSidedFactorFiber π hπ z)ᶜ :=
      fun _ hx hmem ↦ hpi ((mem_oneSidedAtomSet_iff.mp hx) ▸ mem_oneSidedFactorFiber_iff.mp hmem 0)
    simp [Measure.real, measure_mono_null hsub (hμy.fiber_compl_eq_zero z)]

end RelativeGFunctionDefs
end DefAndBasic

section Theorem3_2
variable {A B : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B]

omit [MeasurableSingletonClass B] in
private lemma sum_measureReal_oneSidedAtomSet_filter_eq_one {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) (z : OneSidedMarkovSpace T') :
    ∑ a' ∈ Finset.univ.filter (fun a' ↦ π a' = z.1 0),
      (μy z).real (oneSidedAtomSet P.val.supportRel a') = 1 := by
  have _ := hμy.isProbabilityMeasure z
  have hsum_all : ∑ a' : A, (μy z).real (oneSidedAtomSet P.val.supportRel a') = 1 := by
    rw [← measureReal_biUnion_finset (s := Finset.univ)
        (pairwiseDisjoint_oneSidedAtomSet P.val.supportRel)
        (fun a' _ ↦ measurableSet_oneSidedAtomSet _ a'),
      ← iUnion_oneSidedAtomSet P.val.supportRel, probReal_univ]
  rw [← hsum_all, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  split_ifs with hpi
  · rfl
  · have hsub : oneSidedAtomSet P.val.supportRel a' ⊆ (oneSidedFactorFiber π hπ z)ᶜ :=
      fun _ hx hmem ↦ hpi ((mem_oneSidedAtomSet_iff.mp hx) ▸ mem_oneSidedFactorFiber_iff.mp hmem 0)
    simp [Measure.real, measure_mono_null hsub (hμy.fiber_compl_eq_zero z)]

omit [MeasurableSingletonClass B] in
/-- **Normalization (`main.tex`, lines 448–457)**: `sftBranchTransferOp T' g̃ 1 z = 1` everywhere.
-/
theorem sftBranchTransferOp_relativeGFunction_one [Fintype B] {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) (z : OneSidedMarkovSpace T') :
    sftBranchTransferOp T' (relativeGFunction P p π μy) (fun _ ↦ 1) z = 1 := by
  classical
  have _ := hμy.isProbabilityMeasure z
  rw [sftBranchTransferOp_one_eq_sum_filter, Finset.sum_congr rfl fun b hb ↦ by
    have hzb : z ∈ oneSidedBranchDomain T' b := (Finset.mem_filter.mp hb).2
    rw [relativeGFunction_apply, oneSidedMarkovShift_oneSidedInverseBranch hzb,
      oneSidedInverseBranch_of_mem hzb, oneSidedMarkovCons_val_zero]]
  rw [← integral_finsetSum _ (fun b _ ↦ Integrable.of_bound
    (measurable_fiberBackwardWeight P p π b).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (fiberBackwardWeight_nonneg P p π b x)]
      exact fiberBackwardWeight_le_one hp_inv hp_pos π b x))]
  have hae_one : (fun x ↦ ∑ b ∈ Finset.univ.filter (fun b ↦ T' b (z.1 0)),
      fiberBackwardWeight P p π b x) =ᵐ[μy z] fun _ ↦ (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hμy.fiber_compl_eq_zero z)] with x hx
    have hx0 : π (x.1 0) = z.1 0 := mem_oneSidedFactorFiber_iff.mp (not_not.mp hx) 0
    simp only [fiberBackwardWeight_apply]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦
      hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)),
      show (Finset.univ.filter (fun b ↦ T' b (z.1 0))).biUnion
        (fun b ↦ Finset.univ.filter (fun a ↦ π a = b)) =
        Finset.univ.filter (fun a : A ↦ T' (π a) (z.1 0)) from by ext a; simp,
      ← sum_markovBackwardRatio_eq_one_at hp_inv hp_pos x]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not ↦ ?_
    have hP0 : P.val a (x.1 0) = 0 := by
      by_contra hne
      exact ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hx0 ▸ hπ a _ (Matrix.supportRel_iff.mpr hne)⟩)
    simp [markovBackwardRatio_apply, hP0]
  rw [integral_congr_ae hae_one]; simp

/-- **Measurability (`main.tex`, line 459)**: `relativeGFunction` is Borel measurable. -/
theorem measurable_relativeGFunction [Finite B] [TopologicalSpace A] [DiscreteTopology A]
    {T' : B → B → Prop}
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) :
    Measurable (relativeGFunction P p π μy) := by
  let _ := Fintype.ofFinite B
  rw [show relativeGFunction P p π μy = fun y ↦ ∑ b : B, (if y.1 0 = b then (1 : ℝ) else 0) *
      ∫ x, fiberBackwardWeight P p π b x ∂(μy (oneSidedMarkovShift T' y)) from funext fun y ↦ by
    rw [Finset.sum_eq_single (y.1 0) (fun b _ hb ↦ by simp [hb.symm]) (by simp), ite_eq_left rfl,
      one_mul, relativeGFunction_apply]]
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    ((measurable_of_countable (fun c : B ↦ if c = b then (1 : ℝ) else 0)).comp
      (measurable_val_apply_oneSided T' 0)).mul
      ((hμy.stronglyMeasurable_integral
        (continuous_fiberBackwardWeight P p π b).stronglyMeasurable).measurable.comp
        (measurable_oneSidedMarkovShift T'))

omit [DecidableEq B] [MeasurableSingletonClass B] in
private lemma measurePreserving_oneSidedMarkovShift_factor {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    {π : A → B} (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) :
    MeasurePreserving (oneSidedMarkovShift T')
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ))
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  have hπm := measurable_oneSidedFactorMap π hπ
  refine ⟨measurable_oneSidedMarkovShift T', ?_⟩
  rw [Measure.map_map (measurable_oneSidedMarkovShift T') hπm,
    show oneSidedMarkovShift T' ∘ oneSidedFactorMap π hπ =
      oneSidedFactorMap π hπ ∘ oneSidedMarkovShift P.val.supportRel from
      funext (oneSidedMarkovShift_oneSidedFactorMap π hπ),
    ← Measure.map_map hπm (measurable_oneSidedMarkovShift _),
    (measurePreserving_oneSidedMarkovShift_sftMarkovMeasure hp_inv).map_eq]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
  [MeasurableSingletonClass B] in
private lemma sftBranchTransferOp_markovGFunction_factor_eq [Fintype B] {T' : B → B → Prop}
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (h : OneSidedMarkovSpace T' → ℝ) (x : OneSidedMarkovSpace P.val.supportRel) :
    sftBranchTransferOp P.val.supportRel (markovGFunction P p)
        (h ∘ oneSidedFactorMap π hπ) x =
      ∑ b : B, fiberBackwardWeight P p π b x *
        h (oneSidedInverseBranch T' b (oneSidedFactorMap π hπ x)) := by
  rw [sftBranchTransferOp_def]
  have hsum : ∀ a : A,
      branchWeight P.val.supportRel (markovGFunction P p) a x *
          (h ∘ oneSidedFactorMap π hπ) (oneSidedInverseBranch P.val.supportRel a x) =
        markovBackwardRatio P p a (x.1 0) *
          h (oneSidedInverseBranch T' (π a) (oneSidedFactorMap π hπ x)) := fun a ↦ by
    rw [branchWeight_markovGFunction]
    by_cases hax : x ∈ oneSidedBranchDomain P.val.supportRel a
    · rw [Function.comp_apply, oneSidedInverseBranch_of_mem hax,
        oneSidedFactorMap_oneSidedMarkovCons, oneSidedInverseBranch_of_mem (hπ a (x.1 0) hax)]
    · have hP0 : P.val a (x.1 0) = 0 := by
        simpa [mem_oneSidedBranchDomain_iff, Matrix.supportRel_iff] using hax
      simp [markovBackwardRatio_apply, hP0]
  simp_rw [hsum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fiberBackwardWeight_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- **`ν`-consistency (`main.tex`, Theorem 3.2 lines 472–495)**: for `ν = μ ∘ π⁻¹`,
`∫ h ∂ν = ∫ sftBranchTransferOp T' (relativeGFunction P p π μy) h ∂ν` for every bounded
measurable observable `h`. -/
theorem integral_sftMarkovMeasure_factor_eq_sftBranchTransferOp_relativeGFunction [Fintype B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy)
    {h : OneSidedMarkovSpace T' → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ y, |h y| ≤ M) :
    ∫ y, h y ∂((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) =
      ∫ z, sftBranchTransferOp T' (relativeGFunction P p π μy) h z
        ∂((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  let μ := sftMarkovMeasure P p.toMeasure; obtain ⟨M, hM⟩ := hh_bdd
  have hπm := measurable_oneSidedFactorMap π hπ
  let F : OneSidedMarkovSpace P.val.supportRel → ℝ := fun x ↦
    ∑ b : B, fiberBackwardWeight P p π b x *
      h (oneSidedInverseBranch T' b (oneSidedFactorMap π hπ x))
  let S : ℝ := ∑ q : A × A, |markovBackwardRatio P p q.1 q.2|
  have hterm_meas : ∀ b : B, Measurable fun x ↦
      fiberBackwardWeight P p π b x * h (oneSidedInverseBranch T' b (oneSidedFactorMap π hπ x)) :=
    fun b ↦ (measurable_fiberBackwardWeight P p π b).mul
      (hh_meas.comp ((measurable_oneSidedInverseBranch T' b).comp hπm))
  have hterm_bdd : ∀ b x, |fiberBackwardWeight P p π b x *
      h (oneSidedInverseBranch T' b (oneSidedFactorMap π hπ x))| ≤ S * max M 0 := fun b x ↦ by
    rw [abs_mul]
    exact mul_le_mul (fiberBackwardWeight_abs_le P p π b x) ((hM _).trans (le_max_left M 0))
      (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hF_int : Integrable F μ := Integrable.of_bound
    (Finset.measurable_sum Finset.univ fun b _ ↦ hterm_meas b).aestronglyMeasurable
    (∑ _ : B, S * max M 0) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ hterm_bdd b x))
  have hinner : ∀ z, ∫ x, F x ∂(μy z) = sftBranchTransferOp T' (relativeGFunction P p π μy) h z :=
    fun z ↦ by
      have _ := hμy.isProbabilityMeasure z
      rw [show F = fun x ↦ ∑ b : B, fiberBackwardWeight P p π b x *
          h (oneSidedInverseBranch T' b (oneSidedFactorMap π hπ x)) from rfl,
        integral_finsetSum _ (fun b _ ↦ Integrable.of_bound (hterm_meas b).aestronglyMeasurable
          (S * max M 0) (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hterm_bdd b x)),
        sftBranchTransferOp_def]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcongr : (fun x ↦ fiberBackwardWeight P p π b x *
          h (oneSidedInverseBranch T' b (oneSidedFactorMap π hπ x))) =ᵐ[μy z]
          fun x ↦ fiberBackwardWeight P p π b x * h (oneSidedInverseBranch T' b z) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hμy.fiber_compl_eq_zero z)] with x hx
        rw [show oneSidedFactorMap π hπ x = z by simpa [oneSidedFactorFiber_def] using hx]
      rw [integral_congr_ae hcongr, integral_mul_const]; congr 1
      by_cases hzb : z ∈ oneSidedBranchDomain T' b
      · rw [branchWeight_of_mem hzb, relativeGFunction_apply,
          oneSidedMarkovShift_oneSidedInverseBranch hzb, oneSidedInverseBranch_of_mem hzb,
          oneSidedMarkovCons_val_zero]
      · rw [branchWeight_of_notMem hzb]
        have hae0 : fiberBackwardWeight P p π b =ᵐ[μy z] 0 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hμy.fiber_compl_eq_zero z)] with x hx
          have hx0 : π (x.1 0) = z.1 0 := mem_oneSidedFactorFiber_iff.mp (not_not.mp hx) 0
          rw [fiberBackwardWeight_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hP0 : P.val a (x.1 0) = 0 := by
            by_contra hne; apply hzb
            rw [mem_oneSidedBranchDomain_iff, ← (Finset.mem_filter.mp ha).2, ← hx0]
            exact hπ a (x.1 0) (Matrix.supportRel_iff.mpr hne)
          simp [markovBackwardRatio_apply, hP0]
        rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero]
  have h1 : ∫ y, h y ∂(μ.map (oneSidedFactorMap π hπ)) =
      ∫ x, (h ∘ oneSidedFactorMap π hπ) x ∂μ :=
    integral_map hπm.aemeasurable hh_meas.aestronglyMeasurable
  rw [h1,
    integral_sftMarkovMeasure_eq_sftBranchTransferOp hp_pos (hh_meas.comp hπm) ⟨M, fun _ ↦ hM _⟩,
    show (fun x ↦ sftBranchTransferOp P.val.supportRel (markovGFunction P p)
      (h ∘ oneSidedFactorMap π hπ) x) = F from
      funext (sftBranchTransferOp_markovGFunction_factor_eq P p π hπ h), hμy.integral_eq hF_int]
  exact integral_congr_ae (Eventually.of_forall hinner)

omit [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B] in
private lemma sftBranchTransferOp_indicator_cons [Fintype B] (T' : B → B → Prop)
    (g : OneSidedMarkovSpace T' → ℝ) (b : B) {n : ℕ} (w : Fin n → B)
    (z : OneSidedMarkovSpace T') :
    sftBranchTransferOp T' g ((oneSidedCylinder T' (Fin.cons b w)).indicator 1) z =
      (oneSidedCylinder T' w).indicator (branchWeight T' g b) z := by
  classical
  rw [sftBranchTransferOp_def, Finset.sum_eq_single b]
  · by_cases hz : z ∈ oneSidedBranchDomain T' b
    · have hiff : oneSidedInverseBranch T' b z ∈ oneSidedCylinder T' (Fin.cons b w) ↔
          z ∈ oneSidedCylinder T' w := by
        rw [oneSidedInverseBranch_of_mem hz, mem_oneSidedCylinder_iff, mem_oneSidedCylinder_iff]
        exact ⟨fun h j ↦ by simpa using h j.succ, fun h ↦ Fin.cases rfl fun j ↦ by simpa using h j⟩
      by_cases hzw : z ∈ oneSidedCylinder T' w
      · rw [Set.indicator_of_mem (hiff.mpr hzw), Pi.one_apply, Set.indicator_of_mem hzw, mul_one]
      · rw [Set.indicator_of_notMem (mt hiff.mp hzw), Set.indicator_of_notMem hzw, mul_zero]
    · by_cases hzw : z ∈ oneSidedCylinder T' w <;>
        simp [branchWeight_of_notMem hz, hzw]
  · intro a _ hab; by_cases hz : z ∈ oneSidedBranchDomain T' a
    · have hnot : oneSidedInverseBranch T' a z ∉ oneSidedCylinder T' (Fin.cons b w) := fun h ↦ by
        have h0 := h 0; simp only [oneSidedInverseBranch_of_mem hz, Fin.val_zero,
          oneSidedMarkovCons_val_zero, Fin.cons_zero] at h0; exact hab h0
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · rw [branchWeight_of_notMem hz, zero_mul]
  · exact fun hb ↦ absurd (Finset.mem_univ b) hb

omit [DecidableEq B] in
private lemma branchCondProb_ae_eq_branchWeight_of_integral_eq [Fintype B] {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (hg_m : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ 1)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (hint : ∀ h : OneSidedMarkovSpace T' → ℝ, Measurable h → (∃ M : ℝ, ∀ y, |h y| ≤ M) →
      ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν) (b : B) :
    branchCondProb T' ν b =ᵐ[ν] branchWeight T' g b := by
  have hq_int : Integrable (branchCondProb T' ν b) ν := integrable_branchCondProb hmp b
  have hp_int : Integrable (branchWeight T' g b) ν :=
    Integrable.of_bound (measurable_branchWeight hg_m b).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (branchWeight_nonneg hg_nn b z)]
        by_cases hz : z ∈ oneSidedBranchDomain T' b
        · rw [branchWeight_of_mem hz]; exact hg_le _
        · rw [branchWeight_of_notMem hz]; exact zero_le_one)
  let μ₁ := ν.withDensity fun z ↦ ENNReal.ofReal (branchCondProb T' ν b z)
  let μ₂ := ν.withDensity fun z ↦ ENNReal.ofReal (branchWeight T' g b z)
  have hm1 s (hs : MeasurableSet s) :
      μ₁ s = ENNReal.ofReal (∫ z in s, branchCondProb T' ν b z ∂ν) := by
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
      (Eventually.of_forall fun z ↦ branchCondProb_nonneg T' ν b z)]
  have hm2 s (hs : MeasurableSet s) :
      μ₂ s = ENNReal.ofReal (∫ z in s, branchWeight T' g b z ∂ν) := by
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
      (Eventually.of_forall fun z ↦ branchWeight_nonneg hg_nn b z)]
  have : IsFiniteMeasure μ₁ := ⟨by rw [hm1 Set.univ .univ]; exact ENNReal.ofReal_lt_top⟩
  have hcyl_eq : ∀ s ∈ oneSidedCylinders T', μ₁ s = μ₂ s := by
    rintro _ ⟨n, w, rfl⟩; have hw_m := measurableSet_oneSidedCylinder T' w
    have heq := hint ((oneSidedCylinder T' (Fin.cons b w)).indicator 1)
      (measurable_const.indicator (measurableSet_oneSidedCylinder T' _))
      ⟨1, fun y ↦ by
        classical by_cases hy : y ∈ oneSidedCylinder T' (Fin.cons b w) <;> simp [hy]⟩
    rw [integral_indicator_one (measurableSet_oneSidedCylinder T' _),
      show sftBranchTransferOp T' g ((oneSidedCylinder T' (Fin.cons b w)).indicator 1) =
        (oneSidedCylinder T' w).indicator (branchWeight T' g b) from
        funext (sftBranchTransferOp_indicator_cons T' g b w), integral_indicator hw_m] at heq
    rw [hm1 _ hw_m, hm2 _ hw_m, setIntegral_branchCondProb hmp b hw_m,
      oneSidedAtomSet_inter_preimage_oneSidedCylinder, heq]
  have hμ_eq : μ₁ = μ₂ :=
    ext_of_generate_finite (oneSidedCylinders T') generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders T') hcyl_eq (hcyl_eq Set.univ ⟨0, Fin.elim0, by ext x; simp⟩)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := ν)
    (fun _ _ _ ↦ hq_int.integrableOn) (fun _ _ _ ↦ hp_int.integrableOn) fun s hs _ ↦ ?_
  have hs_eq := congrArg (fun μ : Measure (OneSidedMarkovSpace T') ↦ (μ s).toReal) hμ_eq
  rwa [hm1 s hs, hm2 s hs,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ branchCondProb_nonneg T' ν b z),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ branchWeight_nonneg hg_nn b z)]
    at hs_eq

/-- **`branchCondProb` identification (`main.tex`, lines 420–421)**: for any fibre disintegration
`μy` of `μ = sftMarkovMeasure P p.toMeasure`, `branchCondProb T' ν b =ᵐ[ν] branchWeight T' g̃ b`. -/
theorem branchCondProb_ae_eq_branchWeight_relativeGFunction [Finite B] [TopologicalSpace A]
    [DiscreteTopology A]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy) (b : B) :
    branchCondProb T' ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) b =ᵐ[
      (sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)]
      branchWeight T' (relativeGFunction P p π μy) b :=
  let _ := Fintype.ofFinite B
  branchCondProb_ae_eq_branchWeight_of_integral_eq
    (measurable_relativeGFunction P p π hπ hμy) (relativeGFunction_nonneg P p π μy)
    (relativeGFunction_le_one hp_inv hp_pos π hμy.isProbabilityMeasure)
    (measurePreserving_oneSidedMarkovShift_factor hp_inv hπ)
    (fun _ hh_m hh_bdd ↦
      integral_sftMarkovMeasure_factor_eq_sftBranchTransferOp_relativeGFunction hp_pos hπ hμy
        hh_m hh_bdd) b

/-- **Conditional expectation formula (`main.tex`, line 420)**: for any continuous observable `h`,
`ν[h | comap σ _] =ᵐ[ν] fun y ↦ sftBranchTransferOp T' (relativeGFunction P p π μy) h (σ y)`. -/
theorem condExp_eq_sftBranchTransferOp_relativeGFunction [Fintype B] [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy)
    (h : C(OneSidedMarkovSpace T', ℝ)) :
    let ν := (sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)
    ν[h | MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance] =ᵐ[ν]
      fun y ↦ sftBranchTransferOp T' (relativeGFunction P p π μy) h
        (oneSidedMarkovShift T' y) := by
  intro ν
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) .univ, Set.preimage_univ,
      measure_univ]⟩
  have hmp := measurePreserving_oneSidedMarkovShift_factor hp_inv hπ
  have hmσ : MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance ≤
      (inferInstance : MeasurableSpace (OneSidedMarkovSpace T')) :=
    (measurable_oneSidedMarkovShift T').comap_le
  let hf : OneSidedMarkovSpace T' → ℝ := h
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have hM_abs : ∀ y, |hf y| ≤ max M 0 := fun y ↦
    (Real.norm_eq_abs (h y) ▸ hM y (mem_univ y)).trans (le_max_left M 0)
  have hh_int : Integrable hf ν := Integrable.of_bound h.continuous.measurable.aestronglyMeasurable
    (max M 0) (Eventually.of_forall fun y ↦ Real.norm_eq_abs (hf y) ▸ hM_abs y)
  let gRel := relativeGFunction P p π μy
  have hg_m : Measurable gRel := measurable_relativeGFunction P p π hπ hμy
  let L := sftBranchTransferOp T' gRel hf
  have hL_m : Measurable L := measurable_sftBranchTransferOp hg_m h.continuous.measurable
  let F : OneSidedMarkovSpace T' → ℝ := fun y ↦ L (oneSidedMarkovShift T' y)
  have hF_sm : StronglyMeasurable[MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance] F :=
    (hL_m.comp (comap_measurable (oneSidedMarkovShift T'))).stronglyMeasurable
  have hL_le : ∀ z, |L z| ≤ ∑ _ : B, max M 0 := fun z ↦ by
    dsimp only [L]; rw [sftBranchTransferOp_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [abs_mul]; have hbw_le : |branchWeight T' gRel b z| ≤ 1 := by
      rw [abs_of_nonneg (branchWeight_nonneg (relativeGFunction_nonneg P p π μy) b z)]
      by_cases hz : z ∈ oneSidedBranchDomain T' b
      · rw [branchWeight_of_mem hz]
        exact relativeGFunction_le_one hp_inv hp_pos π hμy.isProbabilityMeasure _
      · rw [branchWeight_of_notMem hz]; exact zero_le_one
    simpa only [one_mul] using mul_le_mul hbw_le (hM_abs _) (abs_nonneg _) zero_le_one
  have hF_int : Integrable F ν := Integrable.of_bound (hF_sm.mono hmσ).aestronglyMeasurable
    (∑ _ : B, max M 0) (Eventually.of_forall fun y ↦ Real.norm_eq_abs (F y) ▸ hL_le _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmσ hh_int (fun _ _ _ ↦ hF_int.integrableOn)
    (fun s hs _ ↦ ?_) hF_sm.aestronglyMeasurable).symm
  rcases hs with ⟨t, ht, rfl⟩
  have hpre_t := measurable_oneSidedMarkovShift T' ht
  have heq :=
    integral_sftMarkovMeasure_factor_eq_sftBranchTransferOp_relativeGFunction hp_pos hπ hμy
      (h.continuous.measurable.indicator hpre_t) ⟨max M 0, fun y ↦ by
        by_cases hy : y ∈ oneSidedMarkovShift T' ⁻¹' t
        · rw [Set.indicator_of_mem hy]; exact hM_abs y
        · rw [Set.indicator_of_notMem hy, abs_zero]; exact le_max_right M 0⟩
  have hpre_op : sftBranchTransferOp T' gRel ((oneSidedMarkovShift T' ⁻¹' t).indicator hf) =
      t.indicator L := funext fun z ↦ by
    rw [sftBranchTransferOp_def]
    by_cases hzt : z ∈ t
    · rw [Set.indicator_of_mem hzt]; dsimp only [L]; rw [sftBranchTransferOp_def]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hz : z ∈ oneSidedBranchDomain T' a
      · rw [Set.indicator_of_mem
          (by simpa [oneSidedMarkovShift_oneSidedInverseBranch hz] using hzt)]
      · rw [branchWeight_of_notMem hz, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hzt]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hz : z ∈ oneSidedBranchDomain T' a
      · rw [Set.indicator_of_notMem
          (by simpa [oneSidedMarkovShift_oneSidedInverseBranch hz] using hzt), mul_zero]
      · rw [branchWeight_of_notMem hz, zero_mul]
  rw [integral_indicator hpre_t, hpre_op] at heq
  have hcomp_map : ∫ z, t.indicator L z ∂ν =
      ∫ y, t.indicator L (oneSidedMarkovShift T' y) ∂ν := by
    have hmap := integral_map (μ := ν) hmp.measurable.aemeasurable
      (hL_m.indicator ht).aestronglyMeasurable
    dsimp only [ν] at hmap ⊢; rwa [hmp.map_eq] at hmap
  have hcomp_ind : (fun y ↦ t.indicator L (oneSidedMarkovShift T' y)) =
      (oneSidedMarkovShift T' ⁻¹' t).indicator F := funext fun y ↦ by
    by_cases hy : oneSidedMarkovShift T' y ∈ t <;> simp [F, hy]
  rw [hcomp_map, hcomp_ind, integral_indicator hpre_t] at heq; exact heq.symm

/-- **`ν`-almost-everywhere strict positivity**: for any fibre disintegration `μy` of
`μ = sftMarkovMeasure P p.toMeasure`, `relativeGFunction P p π μy y > 0` holds `ν`-a.e. -/
theorem ae_pos_relativeGFunction [Finite B] [TopologicalSpace A] [DiscreteTopology A]
    {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy) :
    ∀ᵐ y ∂((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)),
      0 < relativeGFunction P p π μy y := by
  let _ := Fintype.ofFinite B
  let ν := (sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) .univ, Set.preimage_univ,
      measure_univ]⟩
  let gRel := relativeGFunction P p π μy
  let E : Set (OneSidedMarkovSpace T') := {y | gRel y = 0}
  have hE_m : MeasurableSet E :=
    (measurable_relativeGFunction P p π hπ hμy) (measurableSet_singleton 0)
  have heq := integral_sftMarkovMeasure_factor_eq_sftBranchTransferOp_relativeGFunction hp_pos hπ
    hμy (measurable_const.indicator hE_m) ⟨1, fun y ↦ by
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy, abs_one]
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact zero_le_one⟩
  have hzero : sftBranchTransferOp T' gRel (E.indicator (1 : OneSidedMarkovSpace T' → ℝ)) = 0 :=
    funext fun z ↦ by
      rw [sftBranchTransferOp_def, Pi.zero_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hzb : z ∈ oneSidedBranchDomain T' b
      · rw [branchWeight_of_mem hzb]
        by_cases hmem : oneSidedInverseBranch T' b z ∈ E
        · rw [show gRel (oneSidedInverseBranch T' b z) = 0 from hmem, zero_mul]
        · rw [Set.indicator_of_notMem hmem, mul_zero]
      · rw [branchWeight_of_notMem hzb, zero_mul]
  change ∫ y, E.indicator (1 : OneSidedMarkovSpace T' → ℝ) y ∂ν =
    ∫ z, sftBranchTransferOp T' gRel (E.indicator (1 : OneSidedMarkovSpace T' → ℝ)) z ∂ν at heq
  rw [integral_indicator_one hE_m, hzero, Pi.zero_def, integral_zero, Measure.real,
    ENNReal.toReal_eq_zero_iff] at heq
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (heq.resolve_right (measure_ne_top ν E))] with y
    hy
  exact lt_of_le_of_ne (relativeGFunction_nonneg P p π μy y) (Ne.symm hy)

omit [MeasurableSingletonClass B] in
/-- **Uniform pointwise positivity under full backward-flux reachability**: if every admissible
transition `T' b₀ b₁` and every preimage `a' ∈ π⁻¹(b₁)` admits a `P`-predecessor `a ∈ π⁻¹(b₀)`
with `0 < P.val a a'`, then `∃ κ > 0, ∀ y, κ ≤ relativeGFunction P p π μy y`. -/
theorem exists_pos_le_relativeGFunction_of_forall_pos_backward {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hback : ∀ b₀ b₁ : B, T' b₀ b₁ → ∀ a' : A, π a' = b₁ → ∃ a : A, π a = b₀ ∧ 0 < P.val a a')
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) :
    ∃ κ > 0, ∀ y : OneSidedMarkovSpace T', κ ≤ relativeGFunction P p π μy y := by
  let pairs : Finset (A × A) := Finset.univ.filter fun q : A × A ↦ 0 < P.val q.1 q.2
  by_cases hne : pairs.Nonempty
  · let κ : ℝ := pairs.inf' hne fun q ↦ markovBackwardRatio P p q.1 q.2
    have hκ_pos : 0 < κ := (Finset.lt_inf'_iff hne).mpr fun q hq ↦ by
      rw [markovBackwardRatio_apply]
      exact div_pos (mul_pos (ENNReal.toReal_pos (hp_pos _).ne' (p.apply_ne_top _))
        (NNReal.coe_pos.mpr (Finset.mem_filter.mp hq).2))
        (ENNReal.toReal_pos (hp_pos _).ne' (p.apply_ne_top _))
    refine ⟨κ, hκ_pos, fun y ↦ ?_⟩
    rw [relativeGFunction_eq_sum_measureReal P p π hπ hμy]
    have hterm : ∀ a' ∈ Finset.univ.filter (fun a' ↦ π a' = y.1 1),
        κ * (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') ≤
          (∑ a ∈ Finset.univ.filter (fun a ↦ π a = y.1 0), markovBackwardRatio P p a a') *
            (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') :=
      fun a' ha' ↦ mul_le_mul_of_nonneg_right (by
        obtain ⟨a, ha0, hPa⟩ := hback (y.1 0) (y.1 1) (y.2 0) a' (Finset.mem_filter.mp ha').2
        calc κ ≤ markovBackwardRatio P p a a' :=
              Finset.inf'_le (fun q : A × A ↦ markovBackwardRatio P p q.1 q.2)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, a'), hPa⟩)
          _ ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ π c = y.1 0), markovBackwardRatio P p c a' :=
              Finset.single_le_sum (f := fun c ↦ markovBackwardRatio P p c a')
                (fun c _ ↦ by rw [markovBackwardRatio_apply]; positivity)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩)) measureReal_nonneg
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum]
    have hsum1 : ∑ a' ∈ Finset.univ.filter (fun a' ↦ π a' = y.1 1),
        (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') = 1 :=
      sum_measureReal_oneSidedAtomSet_filter_eq_one hμy (oneSidedMarkovShift T' y)
    rw [hsum1, mul_one]
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩; exfalso
    have _ := hμy.isProbabilityMeasure (oneSidedMarkovShift T' y)
    have hne_fib : (oneSidedFactorFiber π hπ (oneSidedMarkovShift T' y)).Nonempty := by
      by_contra hemp
      have h1 := hμy.fiber_eq_one (oneSidedMarkovShift T' y)
      simp [Set.not_nonempty_iff_eq_empty.mp hemp] at h1
    obtain ⟨x, hx⟩ := hne_fib
    obtain ⟨a, _, hPa⟩ := hback (y.1 0) (y.1 1) (y.2 0) (x.1 0)
      (mem_oneSidedFactorFiber_iff.mp hx 0)
    exact hne ⟨(a, x.1 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPa⟩⟩

end Theorem3_2
end RelativeGFunction

end Dynamics
end Papers.arxiv_2101_00608
