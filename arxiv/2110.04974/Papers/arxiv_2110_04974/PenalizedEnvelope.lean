/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.BilevelProblem
public import PaperLib.Optimization.Bilevel.SmoothEnvelope

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Regularity of BVFSM Auxiliary Functions and Penalized Envelope Derivatives

This module establishes the shared regularity predicate `IsRegularAuxFn` for extended-real penalty
and barrier functions (Section 3.1 & Eq. `\eqref{eq:\PP}` of Liu, Liu, Zeng, Zhang, and Zhang,
`arXiv:2110.04974v1`) and proves the general strict Fréchet differentiability theorem
`hasStrictFDerivAt_iInf_penalized_comp` for finitely constrained, quadratically regularized,
value-function-penalized inner subproblems used in Propositions 1–3:

1. **`IsRegularAuxFn` and penalty/barrier instances**:
   open effective domain `{ω | P ω < ⊤}`, nonnegativity, `C^1` smoothness on the effective domain,
   and lower semicontinuity for `IsStdPenalty`, `IsStdBarrier`, `modifiedBarrier`, and `0`.
2. **Penalized Danskin composition (`hasStrictFDerivAt_iInf_penalized_comp`)**:
   strict Fréchet differentiability of `x ↦ (⨅ y : Y, F(x, y) + ∑ k, Q_k(g_k(x, y)) +
   P_f(f(x, y) - r x) + (θ/2)‖y‖^2).toReal` at a unique inner minimizer `y₀`, given a strictly
   differentiable inner value map `r : E → ℝ`.
3. **Inner value finiteness helpers**:
   finiteness of `regLowerVal`, `bvfsmApproxVal`, and `modifiedBarrier` evaluations at regularized
   inner solutions.

## Main declarations

- `Papers.arxiv_2110_04974.IsRegularAuxFn`,
  `Papers.arxiv_2110_04974.isRegularAuxFn_def`,
  `Papers.arxiv_2110_04974.isRegularAuxFn_iff`,
  `Papers.arxiv_2110_04974.IsStdPenalty.isRegularAuxFn`,
  `Papers.arxiv_2110_04974.IsStdBarrier.isRegularAuxFn`,
  `Papers.arxiv_2110_04974.IsStdBarrier.modifiedBarrier_isRegularAuxFn`,
  `Papers.arxiv_2110_04974.isRegularAuxFn_zero`.
- `Papers.arxiv_2110_04974.hasStrictFDerivAt_iInf_penalized_comp`.
- `Papers.arxiv_2110_04974.regLowerVal_finite`,
  `Papers.arxiv_2110_04974.regLowerVal_coe_toReal`,
  `Papers.arxiv_2110_04974.bvfsmApproxVal_lt_top_of_coe`,
  `Papers.arxiv_2110_04974.modifiedBarrier_coe_at_regSol`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 3.1 & Eq. `\eqref{eq:\PP}`: `IsRegularAuxFn` and penalty/barrier instances.
- Sections 3.2–3.4 (Propositions 1–3):
  `hasStrictFDerivAt_iInf_penalized_comp` and finiteness APIs.

## Formalization Notes

None in this section.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel
open scoped BigOperators

namespace Papers.arxiv_2110_04974

section AuxiliaryRegularity

/-- Regularity and nonnegativity properties of an extended-real penalty or barrier function
`P : ℝ → EReal`: open effective domain `{ω | P ω < ⊤}`, nonnegativity on `ℝ`, `C^1` regularity
of `(P ·).toReal` on the effective domain, and lower semicontinuity on `ℝ`. -/
def IsRegularAuxFn (P : ℝ → EReal) : Prop :=
  IsOpen {ω : ℝ | P ω < ⊤} ∧
    (∀ ω : ℝ, 0 ≤ P ω) ∧
    ContDiffOn ℝ 1 (fun ω ↦ (P ω).toReal) {ω : ℝ | P ω < ⊤} ∧
    LowerSemicontinuous P

/-- Definitional unfolding of `IsRegularAuxFn`. -/
theorem isRegularAuxFn_def (P : ℝ → EReal) :
    IsRegularAuxFn P =
      (IsOpen {ω : ℝ | P ω < ⊤} ∧
        (∀ ω : ℝ, 0 ≤ P ω) ∧
        ContDiffOn ℝ 1 (fun ω ↦ (P ω).toReal) {ω : ℝ | P ω < ⊤} ∧
        LowerSemicontinuous P) := rfl

/-- Logical characterization of `IsRegularAuxFn`. -/
@[simp, grind =]
theorem isRegularAuxFn_iff (P : ℝ → EReal) :
    IsRegularAuxFn P ↔
      IsOpen {ω : ℝ | P ω < ⊤} ∧
        (∀ ω : ℝ, 0 ≤ P ω) ∧
        ContDiffOn ℝ 1 (fun ω ↦ (P ω).toReal) {ω : ℝ | P ω < ⊤} ∧
        LowerSemicontinuous P := Iff.rfl

/-- Every standard penalty function at parameter `σ > 0` satisfies `IsRegularAuxFn`. -/
theorem IsStdPenalty.isRegularAuxFn {ρ : ℝ → ℝ → EReal} (hρ : IsStdPenalty ρ)
    {σ : ℝ} (hσ : 0 < σ) : IsRegularAuxFn (fun ω ↦ ρ ω σ) := by
  have hdom : {ω : ℝ | ρ ω σ < ⊤} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_top_iff_ne_top.2 ((hρ σ hσ).1 ω).1
  refine ⟨?_, hρ.nonneg hσ, ?_, hρ.lowerSemicontinuous hσ⟩
  · rw [hdom]
    exact isOpen_univ
  · rw [hdom]
    exact (hρ σ hσ).2.1.contDiffOn

/-- Every standard barrier function at parameter `σ > 0` satisfies `IsRegularAuxFn`. -/
theorem IsStdBarrier.isRegularAuxFn {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    {σ : ℝ} (hσ : 0 < σ) : IsRegularAuxFn (fun ω ↦ ρ ω σ) := by
  have hdom : {ω : ℝ | ρ ω σ < ⊤} = Set.Iio 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    refine ⟨fun hlt ↦ ?_, fun hneg ↦ lt_top_iff_ne_top.2 ((hρ σ hσ).1 ω hneg).1⟩
    by_contra hge
    rw [(hρ σ hσ).2.2.1 ω (not_lt.1 hge)] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨?_, hρ.nonneg hσ, ?_, hρ.lowerSemicontinuous hσ⟩
  · rw [hdom]
    exact isOpen_Iio
  · rw [hdom]
    exact (hρ σ hσ).2.1

/-- Every modified barrier function `ω ↦ ρ (ω - η) σ₁` (`σ₁ > 0`) satisfies `IsRegularAuxFn`. -/
theorem IsStdBarrier.modifiedBarrier_isRegularAuxFn {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    (η : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) : IsRegularAuxFn (modifiedBarrier ρ η σ₁) := by
  have hdom : {ω : ℝ | modifiedBarrier ρ η σ₁ ω < ⊤} = Set.Iio η := by
    ext ω
    simp only [Set.mem_ofPred_eq, modifiedBarrier_apply, Set.mem_Iio]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦
      lt_top_iff_ne_top.2 ((hρ σ₁ hσ₁).1 (ω - η) (sub_neg.2 hlt)).1⟩
    by_contra hge
    rw [(hρ σ₁ hσ₁).2.2.1 (ω - η) (sub_nonneg.2 (not_lt.1 hge))] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨?_, fun ω ↦ hρ.nonneg hσ₁ (ω - η), ?_, hρ.modifiedBarrier_lowerSemicontinuous η hσ₁⟩
  · rw [hdom]
    exact isOpen_Iio
  · rw [hdom]
    have hcomp : ContDiffOn ℝ 1 (fun ω : ℝ ↦ (ρ (ω - η) σ₁).toReal) (Set.Iio η) :=
      (hρ σ₁ hσ₁).2.1.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun ω hω ↦ sub_neg.2 hω
    simpa [modifiedBarrier_apply] using hcomp

/-- The identically zero function satisfies `IsRegularAuxFn`. -/
theorem isRegularAuxFn_zero : IsRegularAuxFn (fun _ : ℝ ↦ (0 : EReal)) := by
  have hdom : {ω : ℝ | (0 : EReal) < ⊤} = Set.univ := by simp
  refine ⟨?_, fun _ ↦ le_rfl, ?_, continuous_const.lowerSemicontinuous⟩
  · rw [hdom]
    exact isOpen_univ
  · rw [hdom]
    simpa using (contDiffOn_const (c := (0 : ℝ)))

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma coe_sum_toReal_ereal {K : ℕ} {g : Fin K → ℝ} {Q : Fin K → ℝ → EReal}
    (hQ : ∀ k, ((Q k (g k)).toReal : EReal) = Q k (g k)) :
    (∑ k : Fin K, Q k (g k)) = ((∑ k : Fin K, (Q k (g k)).toReal : ℝ) : EReal) := by
  rw [← coe_finset_sum_ereal]
  exact Finset.sum_congr rfl fun k _ ↦ (hQ k).symm

private lemma lowerSemicontinuous_coe_real_add {α : Type*} [TopologicalSpace α]
    {a : α → ℝ} (ha : Continuous a) {b : α → EReal} (hb : LowerSemicontinuous b)
    (hb_nn : ∀ z : α, 0 ≤ b z) :
    LowerSemicontinuous (fun z ↦ (a z : EReal) + b z) := by
  intro z₀ c hc
  dsimp only at hc ⊢
  induction c with
  | bot =>
    refine Eventually.of_forall fun z ↦ (EReal.bot_lt_coe (a z)).trans_le ?_
    exact le_add_of_nonneg_right (hb_nn z)
  | top =>
    exact False.elim (not_top_lt hc)
  | coe r =>
    obtain ⟨m, hm_gt, hm_lt⟩ : ∃ m : ℝ, r - a z₀ < m ∧ (m : EReal) < b z₀ := by
      induction hbz : b z₀ with
      | bot => exact False.elim (not_lt_of_ge (hb_nn z₀) (hbz ▸ EReal.bot_lt_coe 0))
      | top => exact ⟨r - a z₀ + 1, by linarith, EReal.coe_lt_top _⟩
      | coe q =>
        rw [hbz, ← EReal.coe_add] at hc
        have hlt : r < a z₀ + q := EReal.coe_lt_coe_iff.1 hc
        exact ⟨(r - a z₀ + q) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    set δ : ℝ := m - (r - a z₀)
    have hδ : 0 < δ := sub_pos.2 hm_gt
    have ha_ev : ∀ᶠ z in 𝓝 z₀, a z₀ - δ < a z :=
      ha.continuousAt.tendsto.eventually (Ioi_mem_nhds (sub_lt_self (a z₀) hδ))
    have hb_ev : ∀ᶠ z in 𝓝 z₀, (m : EReal) < b z := hb z₀ (m : EReal) hm_lt
    filter_upwards [ha_ev, hb_ev] with z haz hbz
    have hrm : (r : EReal) < ((a z + m : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      dsimp only [δ] at haz
      linarith
    have hadd : ((a z + m : ℝ) : EReal) ≤ (a z : EReal) + b z := by
      rw [EReal.coe_add]
      exact add_le_add le_rfl hbz.le
    exact hrm.trans_le hadd

private lemma lowerSemicontinuous_add_nonneg_ereal {α : Type*} [TopologicalSpace α]
    {f g : α → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_nn : ∀ z : α, 0 ≤ f z) (hg_nn : ∀ z : α, 0 ≤ g z) :
    LowerSemicontinuous (fun z ↦ f z + g z) := by
  intro z₀ c hc
  dsimp only at hc ⊢
  induction c with
  | bot =>
    exact Eventually.of_forall fun z ↦
      (EReal.bot_lt_coe 0).trans_le (add_nonneg (hf_nn z) (hg_nn z))
  | top =>
    exact False.elim (not_top_lt hc)
  | coe r =>
    induction hfz : f z₀ with
    | bot => exact False.elim (not_lt_of_ge (hf_nn z₀) (hfz ▸ EReal.bot_lt_coe 0))
    | top =>
      have htop_f : ((r + 1 : ℝ) : EReal) < f z₀ := hfz ▸ EReal.coe_lt_top (r + 1)
      filter_upwards [hf z₀ ((r + 1 : ℝ) : EReal) htop_f] with z hz
      have h1 : (r : EReal) < ((r + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
      exact h1.trans_le (hz.le.trans (le_add_of_nonneg_right (hg_nn z)))
    | coe a =>
      induction hgz : g z₀ with
      | bot => exact False.elim (not_lt_of_ge (hg_nn z₀) (hgz ▸ EReal.bot_lt_coe 0))
      | top =>
        have htop_g : ((r + 1 : ℝ) : EReal) < g z₀ := hgz ▸ EReal.coe_lt_top (r + 1)
        filter_upwards [hg z₀ ((r + 1 : ℝ) : EReal) htop_g] with z hz
        have h1 : (r : EReal) < ((r + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
        exact h1.trans_le (hz.le.trans (le_add_of_nonneg_left (hf_nn z)))
      | coe b =>
        rw [hfz, hgz, ← EReal.coe_add] at hc
        have hlt : r < a + b := EReal.coe_lt_coe_iff.1 hc
        set δ : ℝ := (a + b - r) / 3
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        have hlt_a : ((a - δ : ℝ) : EReal) < f z₀ :=
          hfz ▸ EReal.coe_lt_coe_iff.2 (by linarith)
        have hlt_b : ((b - δ : ℝ) : EReal) < g z₀ :=
          hgz ▸ EReal.coe_lt_coe_iff.2 (by linarith)
        filter_upwards [hf z₀ ((a - δ : ℝ) : EReal) hlt_a,
          hg z₀ ((b - δ : ℝ) : EReal) hlt_b] with z hfz_lt hgz_lt
        have hr_lt : (r : EReal) < (((a - δ) + (b - δ) : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]
          dsimp only [δ]
          linarith
        have hsum_le : (((a - δ) + (b - δ) : ℝ) : EReal) ≤ f z + g z := by
          rw [EReal.coe_add]
          exact add_le_add hfz_lt.le hgz_lt.le
        exact hr_lt.trans_le hsum_le

private lemma ereal_sum_eq_top_of_exists_eq_top {ι : Type*} (s : Finset ι)
    {f : ι → EReal} (hf : ∀ i ∈ s, 0 ≤ f i) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ :=
  top_le_iff.1 (htop.symm.trans_le (Finset.single_le_sum hf hi₀))

private lemma contDiff_half_mul_norm_sq {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (c : ℝ) : ContDiff ℝ 1 (fun y : Y ↦ (c / 2) * ‖y‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma lowerSemicontinuous_sum_ereal {α : Type*} [TopologicalSpace α]
    {N : ℕ} {g : Fin N → α → ℝ} (hg : ∀ j, Continuous (g j))
    {Q : Fin N → ℝ → EReal} (hQ : ∀ j, LowerSemicontinuous (Q j))
    (hQ_nn : ∀ j ω, 0 ≤ Q j ω) :
    LowerSemicontinuous (fun p : α ↦ ∑ j : Fin N, Q j (g j p)) := by
  induction N with
  | zero =>
    simpa using (continuous_const (y := (0 : EReal))).lowerSemicontinuous
  | succ n ih =>
    have heq : (fun p : α ↦ ∑ j : Fin (n + 1), Q j (g j p)) =
        fun p : α ↦ (∑ j : Fin n, Q j.castSucc (g j.castSucc p)) +
          Q (Fin.last n) (g (Fin.last n) p) := by
      ext p
      exact Fin.sum_univ_castSucc (fun j ↦ Q j (g j p))
    rw [heq]
    exact lowerSemicontinuous_add_nonneg_ereal
      (ih (fun j ↦ hg j.castSucc) (fun j ↦ hQ j.castSucc) (fun j ↦ hQ_nn j.castSucc))
      ((hQ (Fin.last n)).comp (hg (Fin.last n)))
      (fun p ↦ Finset.sum_nonneg fun j _ ↦ hQ_nn j.castSucc _)
      (fun p ↦ hQ_nn (Fin.last n) _)

/-- **Penalized Danskin envelope differentiability engine**: for `C^1` and bounded-below `F`, `C^1`
`g k` and `f`, regular auxiliary functions `Q k` and `P_f` (`IsRegularAuxFn`), `0 < θ`, and a
strictly differentiable inner value map `r : E → ℝ`, the regularized parametric inf-marginal
`x ↦ (⨅ y : Y, F(x, y) + ∑ k, Q k (g k (x, y)) + P_f(f(x, y) - r x) + (θ/2)‖y‖^2).toReal`
is strictly Fréchet differentiable at `x₀` when `y₀` is its unique global minimizer at `x₀` and the
infimum at `x₀` is finite. -/
theorem hasStrictFDerivAt_iInf_penalized_comp {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : E × Y → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hF_bdd : ∃ M_F : ℝ, ∀ p : E × Y, M_F ≤ F p)
    {K : ℕ} {g : Fin K → E × Y → ℝ} (hg_c1 : ∀ k, ContDiff ℝ 1 (g k))
    {Q : Fin K → ℝ → EReal} (hQ : ∀ k, IsRegularAuxFn (Q k))
    {f : E × Y → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    {P_f : ℝ → EReal} (hPf : IsRegularAuxFn P_f) {θ : ℝ} (hθ : 0 < θ)
    {r : E → ℝ} {Lr : E →L[ℝ] ℝ} {x₀ : E} {r₀ : ℝ}
    (hr₀ : r x₀ = r₀) (hr : HasStrictFDerivAt r Lr x₀)
    (y₀ : Y)
    (hy₀ : ∀ y : Y,
      (F (x₀, y₀) : EReal) + (∑ k : Fin K, Q k (g k (x₀, y₀))) +
        P_f (f (x₀, y₀) - r₀) + (((θ / 2) * ‖y₀‖ ^ 2 : ℝ) : EReal) ≤
      (F (x₀, y) : EReal) + (∑ k : Fin K, Q k (g k (x₀, y))) +
        P_f (f (x₀, y) - r₀) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))
    (huniq : ∀ y : Y,
      (∀ z : Y,
        (F (x₀, y) : EReal) + (∑ k : Fin K, Q k (g k (x₀, y))) +
          P_f (f (x₀, y) - r₀) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
        (F (x₀, z) : EReal) + (∑ k : Fin K, Q k (g k (x₀, z))) +
          P_f (f (x₀, z) - r₀) + (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) → y = y₀)
    (hfin : (⨅ y : Y,
      ((F (x₀, y) : EReal) + (∑ k : Fin K, Q k (g k (x₀, y))) +
        P_f (f (x₀, y) - r₀) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))) < ⊤) :
    HasStrictFDerivAt
      (fun x : E ↦ (⨅ y : Y,
        ((F (x, y) : EReal) + (∑ k : Fin K, Q k (g k (x, y))) +
          P_f (f (x, y) - r x) + (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))).toReal)
      ((fderiv ℝ F (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) +
        (∑ k : Fin K, deriv (fun ω ↦ (Q k ω).toReal) (g k (x₀, y₀)) •
          ((fderiv ℝ (g k) (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y))) +
        deriv (fun ω ↦ (P_f ω).toReal) (f (x₀, y₀) - r₀) •
          ((fderiv ℝ f (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ E Y) - Lr)) x₀ := by
  rcases hPf with ⟨hPf_dom, hPf_nn, hPf_c1, hPf_lsc⟩
  let Φ : (E × ℝ) × Y → EReal := fun q ↦
    (F (q.1.1, q.2) : EReal) + (∑ k : Fin K, Q k (g k (q.1.1, q.2))) +
      P_f (f (q.1.1, q.2) - q.1.2) + (((θ / 2) * ‖q.2‖ ^ 2 : ℝ) : EReal)
  let φ : (E × ℝ) × Y → ℝ := fun q ↦
    F (q.1.1, q.2) + (∑ k : Fin K, (Q k (g k (q.1.1, q.2))).toReal) +
      (P_f (f (q.1.1, q.2) - q.1.2)).toReal + (θ / 2) * ‖q.2‖ ^ 2
  let D : Set ((E × ℝ) × Y) :=
    {q | (∀ k, g k (q.1.1, q.2) ∈ {ω | Q k ω < ⊤}) ∧
      f (q.1.1, q.2) - q.1.2 ∈ {ω | P_f ω < ⊤}}
  have hD_open : IsOpen D := by
    have h1 : IsOpen (⋂ k : Fin K,
        (fun q : (E × ℝ) × Y ↦ g k (q.1.1, q.2)) ⁻¹' {ω | Q k ω < ⊤}) :=
      isOpen_iInter_of_finite fun k ↦
        (hQ k).1.preimage ((hg_c1 k).continuous.comp (continuous_fst.fst.prodMk continuous_snd))
    have h2 : IsOpen ((fun q : (E × ℝ) × Y ↦ f (q.1.1, q.2) - q.1.2) ⁻¹' {ω | P_f ω < ⊤}) :=
      hPf_dom.preimage
        ((hf_c1.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).sub continuous_fst.snd)
    simpa [D, Set.ofPred_and, Set.ofPred_forall] using h1.inter h2
  have hΦ_eq : ∀ q ∈ D, Φ q = (φ q : EReal) := by
    intro q hq
    have hQ_coe : ∀ k, ((Q k (g k (q.1.1, q.2))).toReal : EReal) = Q k (g k (q.1.1, q.2)) :=
      fun k ↦ EReal.coe_toReal (hq.1 k).ne
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le ((hQ k).2.1 _)))
    have hPf_coe : ((P_f (f (q.1.1, q.2) - q.1.2)).toReal : EReal) =
        P_f (f (q.1.1, q.2) - q.1.2) :=
      EReal.coe_toReal hq.2.ne (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hPf_nn _)))
    have hsum_coe : (∑ k : Fin K, Q k (g k (q.1.1, q.2))) =
        ((∑ k : Fin K, (Q k (g k (q.1.1, q.2))).toReal : ℝ) : EReal) :=
      coe_sum_toReal_ereal hQ_coe
    simp only [Φ, φ, EReal.coe_add, hsum_coe, hPf_coe]
  have hsum_nn : ∀ q : (E × ℝ) × Y, 0 ≤ ∑ k : Fin K, Q k (g k (q.1.1, q.2)) := fun q ↦
    Finset.sum_nonneg fun k _ ↦ (hQ k).2.1 _
  have hΦ_top : ∀ q ∉ D, Φ q = ⊤ := by
    intro q hq
    have hF_nb : (F (q.1.1, q.2) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    have hS_nb : (∑ k : Fin K, Q k (g k (q.1.1, q.2))) ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hsum_nn q))
    have hP_nb : P_f (f (q.1.1, q.2) - q.1.2) ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hPf_nn _))
    rcases not_and_or.1 hq with hQ_not | hPf_not
    · push Not at hQ_not
      obtain ⟨k₀, hk₀⟩ := hQ_not
      rw [Set.mem_ofPred_eq, not_lt, top_le_iff] at hk₀
      have hsum_top : (∑ k : Fin K, Q k (g k (q.1.1, q.2))) = ⊤ :=
        ereal_sum_eq_top_of_exists_eq_top Finset.univ (fun k _ ↦ (hQ k).2.1 _)
          (Finset.mem_univ k₀) hk₀
      have h1 : (F (q.1.1, q.2) : EReal) + (∑ k : Fin K, Q k (g k (q.1.1, q.2))) = ⊤ := by
        rw [hsum_top]
        exact EReal.coe_add_top _
      have h2 : (F (q.1.1, q.2) : EReal) + (∑ k : Fin K, Q k (g k (q.1.1, q.2))) +
          P_f (f (q.1.1, q.2) - q.1.2) = ⊤ := by
        rw [h1]
        exact EReal.top_add_of_ne_bot hP_nb
      change _ + (((θ / 2) * ‖q.2‖ ^ 2 : ℝ) : EReal) = ⊤
      rw [h2]
      exact EReal.top_add_coe _
    · have hPf_top : P_f (f (q.1.1, q.2) - q.1.2) = ⊤ := top_le_iff.1 (not_lt.1 hPf_not)
      have hFS_nb : (F (q.1.1, q.2) : EReal) + (∑ k : Fin K, Q k (g k (q.1.1, q.2))) ≠ ⊥ :=
        EReal.add_ne_bot_iff.2 ⟨hF_nb, hS_nb⟩
      have h2 : (F (q.1.1, q.2) : EReal) + (∑ k : Fin K, Q k (g k (q.1.1, q.2))) +
          P_f (f (q.1.1, q.2) - q.1.2) = ⊤ := by
        rw [hPf_top]
        exact EReal.add_top_of_ne_bot hFS_nb
      change _ + (((θ / 2) * ‖q.2‖ ^ 2 : ℝ) : EReal) = ⊤
      rw [h2]
      exact EReal.top_add_coe _
  have hp₀ : ((x₀, r₀), y₀) ∈ D := by
    by_contra hnot
    have htop : Φ ((x₀, r₀), y₀) = ⊤ := hΦ_top _ hnot
    have hall : ∀ y : Y, Φ ((x₀, r₀), y) = ⊤ := fun y ↦ by
      have hle : Φ ((x₀, r₀), y₀) ≤ Φ ((x₀, r₀), y) := hy₀ y
      rw [htop] at hle
      exact top_le_iff.1 hle
    have hinf_top : (⨅ y : Y, Φ ((x₀, r₀), y)) = ⊤ := by
      simp_rw [hall, iInf_const]
    exact lt_irrefl ⊤ (hinf_top ▸ hfin)
  have hφ_c1 : ContDiffOn ℝ 1 φ D := by
    have hF_on : ContDiffOn ℝ 1 (fun q : (E × ℝ) × Y ↦ F (q.1.1, q.2)) D :=
      (hF_c1.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
    have hQ_on : ContDiffOn ℝ 1
        (fun q : (E × ℝ) × Y ↦ ∑ k : Fin K, (Q k (g k (q.1.1, q.2))).toReal) D := by
      refine ContDiffOn.sum fun k _ ↦ ?_
      exact (hQ k).2.2.1.comp
        ((hg_c1 k).comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
        fun q hq ↦ hq.1 k
    have hPf_on : ContDiffOn ℝ 1
        (fun q : (E × ℝ) × Y ↦ (P_f (f (q.1.1, q.2) - q.1.2)).toReal) D :=
      hPf_c1.comp
        (((hf_c1.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd).contDiffOn)
        fun q hq ↦ hq.2
    have hq_on : ContDiffOn ℝ 1 (fun q : (E × ℝ) × Y ↦ (θ / 2) * ‖q.2‖ ^ 2) D :=
      ((contDiff_half_mul_norm_sq θ).comp contDiff_snd).contDiffOn
    exact ((hF_on.add hQ_on).add hPf_on).add hq_on
  obtain ⟨M_F, hM_F⟩ := hF_bdd
  have hΦ_lb : ∀ α : ℝ, ∃ V ∈ 𝓝 (x₀, r₀), ∃ R : ℝ,
      ∀ p ∈ V, ∀ y : Y, Φ (p, y) ≤ (α : EReal) → ‖y‖ ≤ R := by
    intro α
    refine ⟨Set.univ, univ_mem, Real.sqrt (2 * max (α - M_F) 0 / θ), fun p _ y hy ↦ ?_⟩
    have hq_le : ((M_F + (θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤ Φ (p, y) := by
      have h1 : (M_F : EReal) ≤ (F (p.1, y) : EReal) +
          ((∑ k : Fin K, Q k (g k (p.1, y))) + P_f (f (p.1, y) - p.2)) := by
        calc (M_F : EReal) ≤ (F (p.1, y) : EReal) := EReal.coe_le_coe_iff.2 (hM_F (p.1, y))
          _ = (F (p.1, y) : EReal) + 0 := (add_zero _).symm
          _ ≤ (F (p.1, y) : EReal) +
              ((∑ k : Fin K, Q k (g k (p.1, y))) + P_f (f (p.1, y) - p.2)) :=
            add_le_add le_rfl (add_nonneg (hsum_nn (p, y)) (hPf_nn _))
      have h2 := add_le_add h1 (le_rfl : (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤ _)
      rw [← EReal.coe_add] at h2
      refine h2.trans_eq ?_
      simp only [Φ, add_assoc]
    have hreal : M_F + (θ / 2) * ‖y‖ ^ 2 ≤ α := EReal.coe_le_coe_iff.1 (hq_le.trans hy)
    have hsq : ‖y‖ ^ 2 ≤ 2 * max (α - M_F) 0 / θ := by
      rw [le_div_iff₀ hθ]
      linarith [le_max_left (α - M_F) 0]
    calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ ≤ Real.sqrt (2 * max (α - M_F) 0 / θ) := Real.sqrt_le_sqrt hsq
  have hΦ_lsc : LowerSemicontinuous Φ := by
    have ha : Continuous (fun q : (E × ℝ) × Y ↦ F (q.1.1, q.2) + (θ / 2) * ‖q.2‖ ^ 2) :=
      (hF_c1.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).add
        ((contDiff_half_mul_norm_sq θ).continuous.comp continuous_snd)
    have hb : LowerSemicontinuous (fun q : (E × ℝ) × Y ↦
        (∑ k : Fin K, Q k (g k (q.1.1, q.2))) + P_f (f (q.1.1, q.2) - q.1.2)) := by
      refine lowerSemicontinuous_add_nonneg_ereal
        (lowerSemicontinuous_sum_ereal
          (fun k ↦ (hg_c1 k).continuous.comp (continuous_fst.fst.prodMk continuous_snd))
          (fun k ↦ (hQ k).2.2.2) (fun k ↦ (hQ k).2.1))
        (hPf_lsc.comp
          ((hf_c1.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).sub
            continuous_fst.snd))
        hsum_nn (fun _ ↦ hPf_nn _)
    have hb_nn : ∀ q : (E × ℝ) × Y, 0 ≤
        (∑ k : Fin K, Q k (g k (q.1.1, q.2))) + P_f (f (q.1.1, q.2) - q.1.2) := fun q ↦
      add_nonneg (hsum_nn q) (hPf_nn _)
    have heq : Φ = fun q : (E × ℝ) × Y ↦
        ((F (q.1.1, q.2) + (θ / 2) * ‖q.2‖ ^ 2 : ℝ) : EReal) +
          ((∑ k : Fin K, Q k (g k (q.1.1, q.2))) + P_f (f (q.1.1, q.2) - q.1.2)) := by
      ext q
      simp only [Φ, EReal.coe_add]
      ac_rfl
    rw [heq]
    exact lowerSemicontinuous_coe_real_add ha hb hb_nn
  have hΦ_uniq : ∀ y : Y, y ≠ y₀ → Φ ((x₀, r₀), y₀) < Φ ((x₀, r₀), y) := fun y hy ↦
    lt_of_le_of_ne (hy₀ y) fun heq ↦ hy (huniq y fun z ↦ (heq.symm.le).trans (hy₀ z))
  have hcomp := hasStrictFDerivAt_iInf_comp hD_open hp₀ hφ_c1 hΦ_eq hΦ_top hΦ_lb hΦ_lsc hΦ_uniq
    hr₀ hr
  refine hcomp.congr_fderiv ?_
  let πx : E × ℝ →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  let πs : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  let ι : E × ℝ →L[ℝ] (E × ℝ) × Y := ContinuousLinearMap.inl ℝ (E × ℝ) Y
  let L_slice : E × ℝ →L[ℝ] ℝ :=
    (fderiv ℝ F (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx) +
      (∑ k : Fin K, deriv (fun ω ↦ (Q k ω).toReal) (g k (x₀, y₀)) •
        ((fderiv ℝ (g k) (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx))) +
      deriv (fun ω ↦ (P_f ω).toReal) (f (x₀, y₀) - r₀) •
        ((fderiv ℝ f (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx) - πs)
  have hι : HasFDerivAt (fun p : E × ℝ ↦ (p, y₀)) ι (x₀, r₀) :=
    ((hasFDerivAt_id (x₀, r₀)).prodMk (hasFDerivAt_const y₀ (x₀, r₀))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hφ_fderiv : HasFDerivAt φ (fderiv ℝ φ ((x₀, r₀), y₀)) ((x₀, r₀), y₀) :=
    ((hφ_c1.differentiableOn one_ne_zero).differentiableAt
      (hD_open.mem_nhds hp₀)).hasFDerivAt
  have h1 : HasFDerivAt (fun p : E × ℝ ↦ φ (p, y₀))
      ((fderiv ℝ φ ((x₀, r₀), y₀)).comp ι) (x₀, r₀) :=
    HasFDerivAt.comp (x₀, r₀) (g := φ) hφ_fderiv hι
  have h2 : HasFDerivAt (fun p : E × ℝ ↦ φ (p, y₀)) L_slice (x₀, r₀) := by
    have hpx : HasFDerivAt (fun p : E × ℝ ↦ (p.1, y₀))
        ((ContinuousLinearMap.inl ℝ E Y).comp πx) (x₀, r₀) :=
      ((hasFDerivAt_fst (p := (x₀, r₀))).prodMk
        (hasFDerivAt_const y₀ (x₀, r₀))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hF_s : HasFDerivAt (fun p : E × ℝ ↦ F (p.1, y₀))
        ((fderiv ℝ F (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx)) (x₀, r₀) :=
      (hF_c1.differentiable one_ne_zero (x₀, y₀)).hasFDerivAt.comp (x₀, r₀) hpx
    have hQ_s : HasFDerivAt
        (fun p : E × ℝ ↦ ∑ k : Fin K, (Q k (g k (p.1, y₀))).toReal)
        (∑ k : Fin K, deriv (fun ω ↦ (Q k ω).toReal) (g k (x₀, y₀)) •
          ((fderiv ℝ (g k) (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx)))
        (x₀, r₀) := by
      have hterm : ∀ k : Fin K, HasFDerivAt (fun p : E × ℝ ↦ (Q k (g k (p.1, y₀))).toReal)
          (deriv (fun ω ↦ (Q k ω).toReal) (g k (x₀, y₀)) •
            ((fderiv ℝ (g k) (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx)))
          (x₀, r₀) := fun k ↦ by
        have hQk_diff : DifferentiableAt ℝ (fun ω ↦ (Q k ω).toReal) (g k (x₀, y₀)) :=
          ((hQ k).2.2.1.differentiableOn one_ne_zero).differentiableAt
            ((hQ k).1.mem_nhds (hp₀.1 k))
        have hgk_s : HasFDerivAt (fun p : E × ℝ ↦ g k (p.1, y₀))
            ((fderiv ℝ (g k) (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx))
            (x₀, r₀) :=
          ((hg_c1 k).differentiable one_ne_zero (x₀, y₀)).hasFDerivAt.comp (x₀, r₀) hpx
        exact hQk_diff.hasDerivAt.comp_hasFDerivAt (x₀, r₀) hgk_s
      have hsum := HasFDerivAt.sum (u := Finset.univ)
        (A := fun (k : Fin K) (p : E × ℝ) ↦ (Q k (g k (p.1, y₀))).toReal) fun k _ ↦ hterm k
      exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun p ↦
        (Finset.sum_apply p Finset.univ
          (fun (k : Fin K) (q : E × ℝ) ↦ (Q k (g k (q.1, y₀))).toReal)).symm)
    have hPf_s : HasFDerivAt (fun p : E × ℝ ↦ (P_f (f (p.1, y₀) - p.2)).toReal)
        (deriv (fun ω ↦ (P_f ω).toReal) (f (x₀, y₀) - r₀) •
          ((fderiv ℝ f (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx) - πs))
        (x₀, r₀) := by
      have hPf_diff : DifferentiableAt ℝ (fun ω ↦ (P_f ω).toReal) (f (x₀, y₀) - r₀) :=
        (hPf_c1.differentiableOn one_ne_zero).differentiableAt (hPf_dom.mem_nhds hp₀.2)
      have hf_s : HasFDerivAt (fun p : E × ℝ ↦ f (p.1, y₀) - p.2)
          ((fderiv ℝ f (x₀, y₀)).comp ((ContinuousLinearMap.inl ℝ E Y).comp πx) - πs)
          (x₀, r₀) :=
        ((hf_c1.differentiable one_ne_zero (x₀, y₀)).hasFDerivAt.comp (x₀, r₀) hpx).sub
          (hasFDerivAt_snd (p := (x₀, r₀)))
      exact hPf_diff.hasDerivAt.comp_hasFDerivAt (x₀, r₀) hf_s
    exact ((hF_s.add hQ_s).add hPf_s).add_const ((θ / 2) * ‖y₀‖ ^ 2)
  have heq_L : (fderiv ℝ φ ((x₀, r₀), y₀)).comp ι = L_slice := h1.unique h2
  ext dx
  have hdx0 : fderiv ℝ φ ((x₀, r₀), y₀) ((dx, (0 : ℝ)), (0 : Y)) = L_slice (dx, 0) :=
    DFunLike.congr_fun heq_L (dx, 0)
  have h01 : fderiv ℝ φ ((x₀, r₀), y₀) (((0 : E), (1 : ℝ)), (0 : Y)) = L_slice (0, 1) :=
    DFunLike.congr_fun heq_L (0, 1)
  have hfst_dx : ((πx (dx, (0 : ℝ)), (0 : Y)) = (dx, 0)) := rfl
  have hfst_01 : ((πx ((0 : E), (1 : ℝ)), (0 : Y)) = 0) := rfl
  have hsnd_dx : πs (dx, (0 : ℝ)) = 0 := rfl
  have hsnd_01 : πs ((0 : E), (1 : ℝ)) = 1 := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, sub_apply, sum_apply, smul_eq_mul]
  rw [hdx0, h01]
  simp only [L_slice, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, sub_apply, sum_apply, smul_eq_mul, hfst_dx, hfst_01, hsnd_dx, hsnd_01, map_zero,
    mul_zero, Finset.sum_const_zero]
  ring

/-- Finiteness of the unconstrained regularized lower-level value function `regLowerVal f μ x`
whenever `f` is bounded below and `0 < μ`. -/
theorem regLowerVal_finite {E Y : Type*} [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    regLowerVal f μ x ≠ ⊤ ∧ regLowerVal f μ x ≠ ⊥ := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine ⟨?_, ?_⟩
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top (f (x, 0))) ?_
    have hle := iInf_le (fun y : Y ↦ ((f (x, y) + (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) 0
    rw [← regLowerVal_def] at hle
    simpa using hle
  · refine ne_of_gt ((EReal.bot_lt_coe (M - 1)).trans_le (le_iInf fun y ↦ ?_))
    rw [EReal.coe_le_coe_iff]
    have hq : 0 ≤ (μ / 2) * ‖y‖ ^ 2 := by positivity
    linarith [hM (x, y)]

/-- Real-coercion identity `((regLowerVal f μ x).toReal : EReal) = regLowerVal f μ x` when `f`
is bounded below and `0 < μ`. -/
theorem regLowerVal_coe_toReal {E Y : Type*} [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} (hf_bdd : ∃ M : ℝ, ∀ p : E × Y, M ≤ f p)
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ((regLowerVal f μ x).toReal : EReal) = regLowerVal f μ x :=
  EReal.coe_toReal (regLowerVal_finite hf_bdd hμ x).1 (regLowerVal_finite hf_bdd hμ x).2

/-- Upper finiteness of `bvfsmApproxVal F f P θ μ x₀` whenever `P` is finite at
`f (x₀, z₀) - (regLowerVal f μ x₀).toReal`. -/
theorem bvfsmApproxVal_lt_top_of_coe {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) {P : ℝ → EReal} (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {θ μ : ℝ} (hμ : 0 < μ) (x₀ : E) (z₀ : Y) {p₀ : ℝ}
    (hp₀ : (p₀ : EReal) = P (f (x₀, z₀) - (regLowerVal f μ x₀).toReal)) :
    bvfsmApproxVal F f P θ μ x₀ < ⊤ := by
  have hrcoe := regLowerVal_coe_toReal hf_bdd hμ x₀
  have hle := iInf_le (fun y : Y ↦ (F (x₀, y) : EReal) +
    erealLift P ((f (x₀, y) : EReal) - regLowerVal f μ x₀) +
    (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) z₀
  rw [← bvfsmApproxVal_def] at hle
  refine hle.trans_lt ?_
  rw [← hrcoe, erealLift_coe_sub_coe, ← hp₀, ← EReal.coe_add, ← EReal.coe_add]
  exact EReal.coe_lt_top _

/-- Finiteness of `modifiedBarrier ρ η σ₁` evaluated at `f (x₀, z₀) - (regLowerVal f μ x₀).toReal`
when `z₀ ∈ regLowerSolSet f μ x₀` and `0 < η`. -/
theorem modifiedBarrier_coe_at_regSol {E Y : Type*} [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} (hf_bdd : ∃ M_f : ℝ, ∀ p : E × Y, M_f ≤ f p)
    {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ) {η σ₁ μ : ℝ}
    (hη : 0 < η) (hσ₁ : 0 < σ₁) (hμ : 0 < μ) {x₀ : E} {z₀ : Y}
    (hz₀ : z₀ ∈ regLowerSolSet f μ x₀) :
    (((modifiedBarrier ρ η σ₁ (f (x₀, z₀) - (regLowerVal f μ x₀).toReal)).toReal : ℝ) : EReal) =
      modifiedBarrier ρ η σ₁ (f (x₀, z₀) - (regLowerVal f μ x₀).toReal) := by
  have hrcoe := regLowerVal_coe_toReal hf_bdd hμ x₀
  have hreq : (regLowerVal f μ x₀).toReal = f (x₀, z₀) + (μ / 2) * ‖z₀‖ ^ 2 := by
    rw [← EReal.coe_eq_coe_iff, hrcoe, regLowerVal_eq_of_mem_regLowerSolSet hz₀]
  have hlt_η : f (x₀, z₀) - (regLowerVal f μ x₀).toReal < η := by
    rw [hreq]
    have hq : 0 ≤ (μ / 2) * ‖z₀‖ ^ 2 := by positivity
    linarith
  have hne := (hρ σ₁ hσ₁).1 (f (x₀, z₀) - (regLowerVal f μ x₀).toReal - η) (sub_neg.2 hlt_η)
  simpa [modifiedBarrier_apply] using EReal.coe_toReal hne.1 hne.2

end AuxiliaryRegularity

end Papers.arxiv_2110_04974
