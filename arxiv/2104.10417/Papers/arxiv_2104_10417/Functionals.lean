module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2104_10417.Compactness

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Properness, Convexity, and Lower Semicontinuity of `V_α`, `W_β`, `Φ_{α,β}^ε`, and `Φ_{α,β}`

This module establishes the foundational convex-analytic properties of the energy functionals
`V_α`, `W_β`, `Φ_{α,β}^ε`, and `Φ_{α,β}` on `H = L²(-L, L)` from Section 2 (`Remarks
\ref{Rem.V_alp}`, `\ref{Rem.W_bt}`, and `\ref{Rem.Phi_eps}`) of Shodai Kubota,
*Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
(`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.zero_mem_admissibleTestSet`, `vAlpha_nonneg`, `vAlpha_ne_bot`,
  `vAlpha_zero`, `vAlpha_convex`, `isWeakSeqLowerSemicontinuous_vAlpha`,
  `lowerSemicontinuous_vAlpha`: properness, convexity, weak sequential lower semicontinuity,
  and norm lower semicontinuity of `V_α` (`Remark \ref{Rem.V_alp}`, Fact 3).
* `Papers.arxiv_2104_10417.wBeta_nonneg`, `wBeta_ne_bot`, `wBeta_zero`, `wBeta_convex`,
  `isWeakSeqLowerSemicontinuous_wBeta`, `lowerSemicontinuous_wBeta`: properness, convexity,
  weak sequential lower semicontinuity, and norm lower semicontinuity of `W_β`
  (`Remark \ref{Rem.W_bt}`).
* `Papers.arxiv_2104_10417.phiEps_nonneg`, `phiEps_ne_bot`, `phiEps_zero_pt`,
  `phiEps_zero_ne_top`, `phiAlphaBeta_nonneg`, `phiAlphaBeta_ne_bot`, `phiAlphaBeta_zero`,
  `phiAlphaBeta_convex`, `isWeakSeqLowerSemicontinuous_phiAlphaBeta`,
  `lowerSemicontinuous_phiAlphaBeta`: properness, convexity, and lower semicontinuity of
  `Φ_{α,β}^ε` and `Φ_{α,β}` (`Remark \ref{Rem.Phi_eps}`).

## Source correspondence

* `main.tex`:
  * `Remark \ref{Rem.V_alp}` (Fact 3): `zero_mem_admissibleTestSet`, `vAlpha_nonneg`,
    `vAlpha_ne_bot`, `vAlpha_zero`, `vAlpha_convex`, `isWeakSeqLowerSemicontinuous_vAlpha`,
    `lowerSemicontinuous_vAlpha`.
  * `Remark \ref{Rem.W_bt}`: `wBeta_nonneg`, `wBeta_ne_bot`, `wBeta_zero`, `wBeta_convex`,
    `isWeakSeqLowerSemicontinuous_wBeta`, `lowerSemicontinuous_wBeta`.
  * `Remark \ref{Rem.Phi_eps}`: `phiEps_nonneg`, `phiEps_ne_bot`, `phiEps_zero_pt`,
    `phiEps_zero_ne_top`, `phiAlphaBeta_nonneg`, `phiAlphaBeta_ne_bot`, `phiAlphaBeta_zero`,
    `phiAlphaBeta_convex`, `isWeakSeqLowerSemicontinuous_phiAlphaBeta`,
    `lowerSemicontinuous_phiAlphaBeta`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Generalized Weighted Total Variation `V_α` (`Remark \ref{Rem.V_alp}`, Fact 3) -/

section VAlphaTheory

/-- `0` belongs to `admissibleTestSet hL α` when `0 ≤ α` on `[-L, L]`. -/
theorem zero_mem_admissibleTestSet {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    (0 : VSpace L) ∈ admissibleTestSet hL α := by
  refine ⟨Submodule.zero_mem _, fun x ↦ ?_⟩
  have h0 : contRep hL (0 : VSpace L) x = 0 := by
    change TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL) (0 : VSpace L) x = 0
    have hmap : TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL) (0 : VSpace L) = 0 :=
      map_zero _
    rw [hmap]
    rfl
  rw [h0, abs_zero]
  exact hcoeff.alpha_nonneg x

/-- Nonnegativity `0 ≤ vAlpha hL α θ` under `CoeffHypothesis`. -/
theorem vAlpha_nonneg {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    0 ≤ vAlpha hL α θ := by
  rw [vAlpha_def]
  refine le_sSup (α := EReal) ?_
  refine ⟨0, zero_mem_admissibleTestSet hcoeff, ?_⟩
  have hg : TauCeti.W1p.gradient (0 : VSpace L) =ᵐ[volume.restrict (Ioo (-L) L)] 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hint : ∫ x in Ioo (-L) L, θ x * TauCeti.W1p.gradient (0 : VSpace L) x = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [hg] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [hint, EReal.coe_zero]

/-- `vAlpha hL α θ ≠ ⊥` under `CoeffHypothesis`. -/
theorem vAlpha_ne_bot {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    vAlpha hL α θ ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (vAlpha_nonneg hcoeff θ))

/-- `vAlpha hL α 0 = 0` under `CoeffHypothesis`. -/
theorem vAlpha_zero {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    vAlpha hL α 0 = 0 := by
  refine le_antisymm ?_ (vAlpha_nonneg hcoeff 0)
  rw [vAlpha_def]
  refine sSup_le ?_
  rintro _ ⟨φ, _, rfl⟩
  have hint : ∫ x in Ioo (-L) L, (0 : HSpace L) x * TauCeti.W1p.gradient φ x = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [hint, EReal.coe_zero]

/-- Epigraph convexity of `vAlpha hL α` on `HSpace L`. -/
theorem vAlpha_convex {L : ℝ} (hL : 0 < L) (α : VSpace L) :
    Convex ℝ {p : HSpace L × ℝ | vAlpha hL α p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, vAlpha_def] at hp₁ hp₂ ⊢
  refine sSup_le ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have h1 : ((∫ x in Ioo (-L) L, p₁.1 x * TauCeti.W1p.gradient φ x : ℝ) : EReal) ≤ p₁.2 :=
    le_trans (le_sSup (α := EReal) (by exact ⟨φ, hφ, rfl⟩)) hp₁
  have h2 : ((∫ x in Ioo (-L) L, p₂.1 x * TauCeti.W1p.gradient φ x : ℝ) : EReal) ≤ p₂.2 :=
    le_trans (le_sSup (α := EReal) (by exact ⟨φ, hφ, rfl⟩)) hp₂
  rw [EReal.coe_le_coe_iff] at h1 h2 ⊢
  have hint1 : Integrable (fun x ↦ p₁.1 x * TauCeti.W1p.gradient φ x)
      (volume.restrict (Ioo (-L) L)) :=
    (Lp.memLp p₁.1).integrable_mul (Lp.memLp _)
  have hint2 : Integrable (fun x ↦ p₂.1 x * TauCeti.W1p.gradient φ x)
      (volume.restrict (Ioo (-L) L)) :=
    (Lp.memLp p₂.1).integrable_mul (Lp.memLp _)
  have hlin : ∫ x in Ioo (-L) L, (a • p₁ + b • p₂).1 x * TauCeti.W1p.gradient φ x =
      a * (∫ x in Ioo (-L) L, p₁.1 x * TauCeti.W1p.gradient φ x) +
      b * (∫ x in Ioo (-L) L, p₂.1 x * TauCeti.W1p.gradient φ x) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (a • p₁.1) (b • p₂.1), Lp.coeFn_smul a p₁.1,
      Lp.coeFn_smul b p₂.1] with x hadd hsm1 hsm2
    change (a • p₁.1 + b • p₂.1) x * TauCeti.W1p.gradient φ x = _
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  nlinarith

/-- Weak sequential lower semicontinuity (and hence norm lower semicontinuity) of `vAlpha hL α`
on `HSpace L` (`Remark \ref{Rem.V_alp}`, Fact 3). -/
theorem isWeakSeqLowerSemicontinuous_vAlpha {L : ℝ} (hL : 0 < L) (α : VSpace L) :
    TauCeti.IsWeakSeqLowerSemicontinuous (vAlpha hL α) := by
  have heq : vAlpha hL α = fun θ : HSpace L ↦
      ⨆ φ : admissibleTestSet hL α,
        ((InnerProductSpace.toDual ℝ (HSpace L) (TauCeti.W1p.gradient φ.1) θ : ℝ) : EReal) := by
    funext θ
    rw [vAlpha_def, sSup_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun r ↦ iSup_le fun ⟨φ, hφ, hr⟩ ↦ ?_
      subst hr
      refine le_iSup_of_le ⟨φ, hφ⟩ ?_
      rw [EReal.coe_le_coe_iff]
      let gφ : HSpace L := TauCeti.W1p.gradient φ
      change ∫ x in Ioo (-L) L, θ x * gφ x ≤
        (InnerProductSpace.toDual ℝ (HSpace L) gφ) θ
      rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards with x
      ring
    · refine iSup_le fun ⟨φ, hφ⟩ ↦ ?_
      let gφ : HSpace L := TauCeti.W1p.gradient φ
      refine le_iSup₂ (f := fun r (_ : r ∈ _) ↦ r)
        ((InnerProductSpace.toDual ℝ (HSpace L) gφ) θ : EReal) ⟨φ, hφ, ?_⟩
      rw [EReal.coe_eq_coe_iff]
      change (InnerProductSpace.toDual ℝ (HSpace L) gφ) θ =
        ∫ x in Ioo (-L) L, θ x * gφ x
      rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards with x
      ring
  rw [heq]
  exact TauCeti.isWeakSeqLowerSemicontinuous_iSup fun φ ↦
    TauCeti.isWeakSeqLowerSemicontinuous_coe_strongDual _

/-- Norm lower semicontinuity of `vAlpha hL α` on `HSpace L`. -/
theorem lowerSemicontinuous_vAlpha {L : ℝ} (hL : 0 < L) (α : VSpace L) :
    LowerSemicontinuous (vAlpha hL α) :=
  (isWeakSeqLowerSemicontinuous_vAlpha hL α).lowerSemicontinuous

end VAlphaTheory

/-! ### Properness, Convexity, and Lower Semicontinuity of `W_β`, `Φ_{α,β}^ε`, and `Φ_{α,β}` -/

section WBetaAndPhiProperties

private lemma liminf_le_of_eventually_le {u : ℕ → EReal} {a : EReal}
    (h : ∀ᶠ n in atTop, u n ≤ a) : liminf u atTop ≤ a :=
  liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
    obtain ⟨n, hn1, hn2⟩ := (hb.and h).exists
    exact hn1.trans hn2

private lemma isWeakSeqLowerSemicontinuous_of_eventually_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} (hbot : ∀ y : E, φ y ≠ ⊥)
    (h : ∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      ∀ r : ℝ, (∀ᶠ n in atTop, φ (u n) ≤ (r : EReal)) → φ x ≤ (r : EReal)) :
    TauCeti.IsWeakSeqLowerSemicontinuous φ := by
  refine TauCeti.isWeakSeqLowerSemicontinuous_iff.2 fun x u hu ↦ ?_
  refine (le_liminf_iff (h₁ := by isBoundedDefault) (h₂ := by isBoundedDefault)).2 fun b hb ↦ ?_
  cases b with
  | top => exact absurd hb not_top_lt
  | bot => exact Eventually.of_forall fun n ↦ lt_of_le_of_ne bot_le (Ne.symm (hbot (u n)))
  | coe r =>
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex : ∀ m : ℕ, ∃ n ≥ m, ¬ ((r : EReal) < φ (u n)) :=
      Filter.frequently_atTop.1 hnot
    choose ψ hψ_ge hψ_lt using hex
    let seq : ℕ → ℕ := Nat.rec (ψ 0) (fun m prev ↦ ψ (prev + 1))
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hψ_ge (seq m + 1))
    have hseq_le : ∀ᶠ m in atTop, φ (u (seq m)) ≤ (r : EReal) :=
      Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
        cases m with
        | zero => omega
        | succ m => exact le_of_not_gt (hψ_lt (seq m + 1))⟩
    have hx_le := h (hu.comp hseq_mono.tendsto_atTop) r hseq_le
    exact not_lt_of_ge hx_le hb

/-- `0 ≤ wBeta β θ` for every `θ : HSpace L` under `CoeffHypothesis`. -/
theorem wBeta_nonneg {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    0 ≤ wBeta β θ := by
  by_cases h : ∃ u : VSpace L, TauCeti.W1p.value u = θ
  · obtain ⟨u, hu⟩ := h
    rw [wBeta_eq_of_value_eq β hu, EReal.coe_nonneg]
    obtain ⟨βmin, _, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
    refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
    filter_upwards [hβ_ae] with x hx
    exact mul_nonneg (le_trans hβmin_pos.le hx.1) (sq_nonneg _)
  · rw [wBeta_eq_top_of_not_exists β h]
    exact le_top

/-- `wBeta β θ ≠ ⊥` under `CoeffHypothesis`. -/
theorem wBeta_ne_bot {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    wBeta β θ ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (wBeta_nonneg hcoeff θ))

/-- `wBeta β 0 = 0`. -/
theorem wBeta_zero {L : ℝ} (β : VSpace L) :
    wBeta β 0 = 0 := by
  have hval0 : TauCeti.W1p.value (0 : VSpace L) = (0 : HSpace L) := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    rfl
  rw [wBeta_eq_of_value_eq β hval0]
  have hg0 : (TauCeti.W1p.gradient (0 : VSpace L) : HSpace L) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hint : ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
      (TauCeti.W1p.gradient (0 : VSpace L) x) ^ 2 = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
    have hgx : TauCeti.W1p.gradient (0 : VSpace L) x = 0 := by
      rw [hg0]
      exact hx
    rw [hgx]
    ring
  rw [hint, mul_zero, EReal.coe_zero]

/-- Epigraph convexity of `wBeta β` on `HSpace L` under `CoeffHypothesis`. -/
theorem wBeta_convex {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    Convex ℝ {p : HSpace L × ℝ | wBeta β p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hne1 : wBeta β p₁.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁
  have hne2 : wBeta β p₂.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂
  have hex1 : ∃ u₁ : VSpace L, TauCeti.W1p.value u₁ = p₁.1 := by
    by_contra h
    exact hne1 (wBeta_eq_top_of_not_exists β h)
  have hex2 : ∃ u₂ : VSpace L, TauCeti.W1p.value u₂ = p₂.1 := by
    by_contra h
    exact hne2 (wBeta_eq_top_of_not_exists β h)
  obtain ⟨u₁, hu₁⟩ := hex1
  obtain ⟨u₂, hu₂⟩ := hex2
  rw [wBeta_eq_of_value_eq β hu₁, EReal.coe_le_coe_iff] at hp₁
  rw [wBeta_eq_of_value_eq β hu₂, EReal.coe_le_coe_iff] at hp₂
  have hval_comb : TauCeti.W1p.value (a • u₁ + b • u₂) = (a • p₁ + b • p₂).1 := by
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hu₁, hu₂]
    rfl
  rw [wBeta_eq_of_value_eq β hval_comb, EReal.coe_le_coe_iff]
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  have hint_fn : ∀ w : VSpace L,
      Integrable (fun x ↦ TauCeti.W1p.value β x * (TauCeti.W1p.gradient w x) ^ 2)
        (volume.restrict (Ioo (-L) L)) := fun w ↦
    ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
      (Lp.memLp (TauCeti.W1p.gradient w))).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient w))).congr
      (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
  have hint_le : ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient (a • u₁ + b • u₂) x) ^ 2 ≤
      a * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₁ x) ^ 2) +
      b * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₂ x) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add ((hint_fn u₁).const_mul a) ((hint_fn u₂).const_mul b)]
    refine integral_mono_ae (hint_fn _)
      (((hint_fn u₁).const_mul a).add ((hint_fn u₂).const_mul b)) ?_
    have hgrad_comb : (TauCeti.W1p.gradient (a • u₁ + b • u₂) : HSpace L) =
        a • (TauCeti.W1p.gradient u₁ : HSpace L) + b • (TauCeti.W1p.gradient u₂ : HSpace L) := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
    filter_upwards [hβ_ae, Lp.coeFn_add (a • (TauCeti.W1p.gradient u₁ : HSpace L))
        (b • (TauCeti.W1p.gradient u₂ : HSpace L)),
      Lp.coeFn_smul a (TauCeti.W1p.gradient u₁ : HSpace L),
      Lp.coeFn_smul b (TauCeti.W1p.gradient u₂ : HSpace L)] with x hx hadd hsm1 hsm2
    have hgx : TauCeti.W1p.gradient (a • u₁ + b • u₂) x =
        a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x := by
      rw [hgrad_comb, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hgx]
    have hconv : (a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x) ^ 2 ≤
        a * (TauCeti.W1p.gradient u₁ x) ^ 2 + b * (TauCeti.W1p.gradient u₂ x) ^ 2 := by
      have hsq : 0 ≤ a * b * (TauCeti.W1p.gradient u₁ x - TauCeti.W1p.gradient u₂ x) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hab1 : a + b = 1 := hab
      nlinarith
    have hβ_nonneg : 0 ≤ TauCeti.W1p.value β x := le_trans hβmin_pos.le hx.1
    nlinarith
  have hprod : (a • p₁ + b • p₂).2 = a * p₁.2 + b * p₂.2 := rfl
  rw [hprod]
  have ha_le : a * ((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₁ x) ^ 2) ≤ a * p₁.2 :=
    mul_le_mul_of_nonneg_left hp₁ ha
  have hb_le : b * ((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient u₂ x) ^ 2) ≤ b * p₂.2 :=
    mul_le_mul_of_nonneg_left hp₂ hb
  linarith

/-- Weak sequential lower semicontinuity of `wBeta β` on `HSpace L` (`Remark \ref{Rem.W_bt}`). -/
theorem isWeakSeqLowerSemicontinuous_wBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    TauCeti.IsWeakSeqLowerSemicontinuous (wBeta β) := by
  refine isWeakSeqLowerSemicontinuous_of_eventually_le (wBeta_ne_bot hcoeff)
    fun θ₀ θ hθ r hc ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hc
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  have hex_u : ∀ k : ℕ, ∃ u : VSpace L,
      TauCeti.W1p.value u = θ (N + k) ∧
      (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient u x) ^ 2 ≤ r := by
    intro k
    have hk := hN (N + k) (Nat.le_add_right N k)
    have hne : wBeta β (θ (N + k)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hk
    have hex : ∃ u : VSpace L, TauCeti.W1p.value u = θ (N + k) := by
      by_contra h
      exact hne (wBeta_eq_top_of_not_exists β h)
    obtain ⟨u, hu⟩ := hex
    rw [wBeta_eq_of_value_eq β hu, EReal.coe_le_coe_iff] at hk
    exact ⟨u, hu, hk⟩
  choose u hu_val hu_en using hex_u
  have hθ_shift : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (θ (N + k))) atTop
      (𝓝 (toWeakSpace ℝ (HSpace L) θ₀)) := by
    simpa only [Nat.add_comm N] using (tendsto_add_atTop_iff_nat N).2 hθ
  obtain ⟨Cθ, hCθ⟩ := isBounded_iff_forall_norm_le.1
    hθ_shift.isBounded_range_of_toWeakSpace
  have hu_bdd : Bornology.IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.2
      ⟨max Cθ 0 + Real.sqrt (max (2 * r / βmin) 0), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hnorm_u := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (u k)
    have hval_le : ‖TauCeti.W1p.value (u k)‖ ≤ max Cθ 0 := by
      rw [hu_val k]
      exact (hCθ _ (mem_range_self k)).trans (le_max_left Cθ 0)
    have hgrad_sq : ‖TauCeti.W1p.gradient (u k)‖ ^ 2 ≤ max (2 * r / βmin) 0 := by
      have hnorm_sq : ‖TauCeti.W1p.gradient (u k)‖ ^ 2 =
          ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (u k) x) ^ 2 := by
        let gk : HSpace L := TauCeti.W1p.gradient (u k)
        change ‖gk‖ ^ 2 = ∫ x in Ioo (-L) L, (gk x) ^ 2
        rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards with x
        ring
      have hdiff_mem := Lp.memLp (TauCeti.W1p.gradient (u k))
      have hint_lhs : Integrable (fun x ↦ (TauCeti.W1p.gradient (u k) x) ^ 2)
          (volume.restrict (Ioo (-L) L)) :=
        (hdiff_mem.integrable_mul hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq])
      have hint_rhs : Integrable (fun x ↦ βmin⁻¹ * (TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient (u k) x) ^ 2)) (volume.restrict (Ioo (-L) L)) :=
        (((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hdiff_mem).integrable_mul
          hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])).const_mul βmin⁻¹
      have hmono : ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (u k) x) ^ 2 ≤
          βmin⁻¹ * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
            (TauCeti.W1p.gradient (u k) x) ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [hβ_ae] with x hx
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv_mul₀ hβmin_pos).2 hx.1)
      have hdiv : ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (u k) x) ^ 2 ≤ 2 * r / βmin := by
        have h2r : ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
            (TauCeti.W1p.gradient (u k) x) ^ 2 ≤ 2 * r := by linarith [hu_en k]
        have hmul := mul_le_mul_of_nonneg_left h2r (inv_nonneg.2 hβmin_pos.le)
        rw [div_eq_inv_mul]
        linarith
      exact (hnorm_sq.trans_le hdiv).trans (le_max_left _ 0)
    have hgrad_le : ‖TauCeti.W1p.gradient (u k)‖ ≤ Real.sqrt (max (2 * r / βmin) 0) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hgrad_sq
    linarith
  obtain ⟨u₀, φ, hφ, _, hval_strong, hgrad_weak⟩ :=
    exists_subseq_weak_vSpace_and_strong_hSpace hL hu_bdd
  have hval_u₀ : TauCeti.W1p.value u₀ = θ₀ := by
    have h1 : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (TauCeti.W1p.value (u (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) (TauCeti.W1p.value u₀))) :=
      ((toWeakSpaceCLM ℝ (HSpace L)).continuous.tendsto _).comp hval_strong
    have h2 : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (TauCeti.W1p.value (u (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) θ₀)) := by
      have heq : (fun k ↦ toWeakSpace ℝ (HSpace L) (TauCeti.W1p.value (u (φ k)))) =
          fun k ↦ toWeakSpace ℝ (HSpace L) (θ (N + φ k)) := by
        funext k; rw [hu_val (φ k)]
      rw [heq]
      exact hθ_shift.comp hφ.tendsto_atTop
    exact (toWeakSpace ℝ (HSpace L)).injective (tendsto_nhds_unique h1 h2)
  rw [wBeta_eq_of_value_eq β hval_u₀, EReal.coe_le_coe_iff]
  let g₀ : HSpace L := TauCeti.W1p.gradient u₀
  have hβg₀_mem : MemLp (fun x ↦ TauCeti.W1p.value β x * g₀ x) 2
      (volume.restrict (Ioo (-L) L)) :=
    memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs (Lp.memLp g₀)
  let βg₀ : HSpace L := toHSpace hβg₀_mem
  have hcross_lim : Tendsto
      (fun k ↦ ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x *
        TauCeti.W1p.gradient (u (φ k)) x) atTop
      (𝓝 (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2)) := by
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hgrad_weak
      (InnerProductSpace.toDual ℝ (HSpace L) βg₀)
    have heq_k : ∀ k : ℕ,
        (InnerProductSpace.toDual ℝ (HSpace L) βg₀) (TauCeti.W1p.gradient (u (φ k))) =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x *
          TauCeti.W1p.gradient (u (φ k)) x := by
      intro k
      let gk : HSpace L := TauCeti.W1p.gradient (u (φ k))
      change ⟪βg₀, gk⟫_ℝ = _
      rw [inner_hSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [toHSpace_ae_eq hβg₀_mem] with x hx
      rw [hx]
      rfl
    have heq_0 : (InnerProductSpace.toDual ℝ (HSpace L) βg₀) g₀ =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2 := by
      rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [toHSpace_ae_eq hβg₀_mem] with x hx
      rw [hx]; ring
    have h1' : Tendsto
        (fun k ↦ (InnerProductSpace.toDual ℝ (HSpace L) βg₀) (TauCeti.W1p.gradient (u (φ k))))
        atTop (𝓝 ((InnerProductSpace.toDual ℝ (HSpace L) βg₀) g₀)) := h1
    simp_rw [heq_k, heq_0] at h1'
    exact h1'
  have hlim_rhs : Tendsto
      (fun k ↦ (2 * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x *
        TauCeti.W1p.gradient (u (φ k)) x) -
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) atTop
      (𝓝 (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2)) := by
    have h2 := (hcross_lim.const_mul 2).sub
      (tendsto_const_nhds (x := ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2))
    have heq_lim : (2 * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) -
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2 =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2 := by ring
    rwa [heq_lim] at h2
  have hle_2r : ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2 ≤ 2 * r := by
    refine le_of_tendsto hlim_rhs (Eventually.of_forall fun k ↦ ?_)
    have hint1 : Integrable (fun x ↦ TauCeti.W1p.value β x *
        (TauCeti.W1p.gradient (u (φ k)) x) ^ 2) (volume.restrict (Ioo (-L) L)) :=
      ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp (TauCeti.W1p.gradient (u (φ k))))).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient (u (φ k))))).congr
        (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
    have hint2 : Integrable (fun x ↦ TauCeti.W1p.value β x * g₀ x *
        TauCeti.W1p.gradient (u (φ k)) x) (volume.restrict (Ioo (-L) L)) :=
      hβg₀_mem.integrable_mul (Lp.memLp (TauCeti.W1p.gradient (u (φ k))))
    have hint3 : Integrable (fun x ↦ TauCeti.W1p.value β x * (g₀ x) ^ 2)
        (volume.restrict (Ioo (-L) L)) :=
      ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp g₀)).integrable_mul (Lp.memLp g₀)).congr
        (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
    have hquad : (2 * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x *
        TauCeti.W1p.gradient (u (φ k)) x) -
        (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) ≤
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient (u (φ k)) x) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul, ← integral_sub (hint2.const_mul 2) hint3]
      refine integral_mono_ae ((hint2.const_mul 2).sub hint3) hint1 ?_
      filter_upwards [hβ_ae] with x hx
      have hβ_nonneg : 0 ≤ TauCeti.W1p.value β x := le_trans hβmin_pos.le hx.1
      nlinarith [sq_nonneg (TauCeti.W1p.gradient (u (φ k)) x - g₀ x)]
    linarith [hu_en (φ k)]
  change (1 / 2 : ℝ) * ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2 ≤ r
  linarith

/-- Norm lower semicontinuity of `wBeta β` on `HSpace L`. -/
theorem lowerSemicontinuous_wBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    LowerSemicontinuous (wBeta β) :=
  (isWeakSeqLowerSemicontinuous_wBeta hcoeff).lowerSemicontinuous

/-- `0 ≤ phiEps α β ε θ` under `CoeffHypothesis`. -/
theorem phiEps_nonneg {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (ε : ℝ) (θ : HSpace L) :
    0 ≤ phiEps α β ε θ := by
  by_cases h : ∃ u : VSpace L, TauCeti.W1p.value u = θ
  · obtain ⟨u, hu⟩ := h
    rw [phiEps_eq_of_value_eq α β ε hu, EReal.coe_nonneg]
    obtain ⟨βmin, _, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
    have hint2 : 0 ≤ ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient u x) ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hβ_ae] with x hx
      exact mul_nonneg (le_trans hβmin_pos.le hx.1) (sq_nonneg _)
    have hint1 : 0 ≤ ∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hcoeff.ae_alpha_nonneg] with x hx
      exact mul_nonneg hx (fEps_nonneg ε _)
    exact add_nonneg hint1 (mul_nonneg (by norm_num) hint2)
  · rw [phiEps_eq_top_of_not_exists α β ε h]
    exact le_top

/-- `phiEps α β ε θ ≠ ⊥` under `CoeffHypothesis`. -/
theorem phiEps_ne_bot {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (ε : ℝ) (θ : HSpace L) :
    phiEps α β ε θ ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (phiEps_nonneg hcoeff ε θ))

/-- `phiEps α β 0 0 = 0`. -/
theorem phiEps_zero_pt {L : ℝ} (α β : VSpace L) :
    phiEps α β 0 0 = 0 := by
  have hval0 : TauCeti.W1p.value (0 : VSpace L) = (0 : HSpace L) := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    rfl
  rw [phiEps_eq_of_value_eq α β 0 hval0]
  have hg0 : (TauCeti.W1p.gradient (0 : VSpace L) : HSpace L) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have h1 : ∫ x in Ioo (-L) L,
      TauCeti.W1p.value α x * fEps 0 (TauCeti.W1p.gradient (0 : VSpace L) x) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
    have hgx : TauCeti.W1p.gradient (0 : VSpace L) x = 0 := by
      rw [hg0]
      exact hx
    rw [hgx, fEps_zero]
    simp
  have h2 : ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient (0 : VSpace L) x) ^ 2 = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
    have hgx : TauCeti.W1p.gradient (0 : VSpace L) x = 0 := by
      rw [hg0]
      exact hx
    rw [hgx]
    ring
  refine EReal.coe_eq_zero.2 ?_
  rw [h1, h2]
  ring

/-- `phiEps α β ε 0 ≠ ⊤` for all `ε : ℝ`, establishing properness of `Φ_{α,β}^ε`. -/
theorem phiEps_zero_ne_top {L : ℝ} (α β : VSpace L) (ε : ℝ) :
    phiEps α β ε 0 ≠ ⊤ := by
  have hval0 : TauCeti.W1p.value (0 : VSpace L) = (0 : HSpace L) := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    rfl
  rw [phiEps_eq_of_value_eq α β ε hval0]
  exact EReal.coe_ne_top _

/-- `0 ≤ phiAlphaBeta hL α β θ` under `CoeffHypothesis`. -/
theorem phiAlphaBeta_nonneg {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    0 ≤ phiAlphaBeta hL α β θ :=
  add_nonneg (vAlpha_nonneg hcoeff θ) (wBeta_nonneg hcoeff θ)

/-- `phiAlphaBeta hL α β θ ≠ ⊥` under `CoeffHypothesis`. -/
theorem phiAlphaBeta_ne_bot {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ : HSpace L) :
    phiAlphaBeta hL α β θ ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (phiAlphaBeta_nonneg hcoeff θ))

/-- `phiAlphaBeta hL α β 0 = 0` under `CoeffHypothesis`. -/
theorem phiAlphaBeta_zero {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    phiAlphaBeta hL α β 0 = 0 := by
  rw [phiAlphaBeta_def, vAlpha_zero hcoeff, wBeta_zero, zero_add]

/-- Epigraph convexity of `phiAlphaBeta hL α β` on `HSpace L` under `CoeffHypothesis`. -/
theorem phiAlphaBeta_convex {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    Convex ℝ {p : HSpace L × ℝ | phiAlphaBeta hL α β p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, phiAlphaBeta_def] at hp₁ hp₂ ⊢
  have hV1_ne_top : vAlpha hL α p₁.1 ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (wBeta_ne_bot hcoeff p₁.1)] at hp₁
    exact not_le_of_gt (EReal.coe_lt_top p₁.2) hp₁
  have hW1_ne_top : wBeta β p₁.1 ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (vAlpha_ne_bot hcoeff p₁.1)] at hp₁
    exact not_le_of_gt (EReal.coe_lt_top p₁.2) hp₁
  have hV2_ne_top : vAlpha hL α p₂.1 ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (wBeta_ne_bot hcoeff p₂.1)] at hp₂
    exact not_le_of_gt (EReal.coe_lt_top p₂.2) hp₂
  have hW2_ne_top : wBeta β p₂.1 ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (vAlpha_ne_bot hcoeff p₂.1)] at hp₂
    exact not_le_of_gt (EReal.coe_lt_top p₂.2) hp₂
  lift vAlpha hL α p₁.1 to ℝ using ⟨hV1_ne_top, vAlpha_ne_bot hcoeff p₁.1⟩ with v₁ hv₁
  lift wBeta β p₁.1 to ℝ using ⟨hW1_ne_top, wBeta_ne_bot hcoeff p₁.1⟩ with w₁ hw₁
  lift vAlpha hL α p₂.1 to ℝ using ⟨hV2_ne_top, vAlpha_ne_bot hcoeff p₂.1⟩ with v₂ hv₂
  lift wBeta β p₂.1 to ℝ using ⟨hW2_ne_top, wBeta_ne_bot hcoeff p₂.1⟩ with w₂ hw₂
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂
  have hVc := vAlpha_convex hL α (x := (p₁.1, v₁)) (y := (p₂.1, v₂))
    (by simp [hv₁]) (by simp [hv₂]) ha hb hab
  have hWc := wBeta_convex hcoeff (x := (p₁.1, w₁)) (y := (p₂.1, w₂))
    (by simp [hw₁]) (by simp [hw₂]) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hVc hWc ⊢
  refine (add_le_add hVc hWc).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have ha_le : a * (v₁ + w₁) ≤ a * p₁.2 := mul_le_mul_of_nonneg_left hp₁ ha
  have hb_le : b * (v₂ + w₂) ≤ b * p₂.2 := mul_le_mul_of_nonneg_left hp₂ hb
  linarith

/-- Weak sequential lower semicontinuity of `phiAlphaBeta hL α β` on `HSpace L`. -/
theorem isWeakSeqLowerSemicontinuous_phiAlphaBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    TauCeti.IsWeakSeqLowerSemicontinuous (phiAlphaBeta hL α β) := by
  refine isWeakSeqLowerSemicontinuous_of_eventually_le (phiAlphaBeta_ne_bot hcoeff)
    fun θ₀ θ hθ r hc ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hc
  have hW_le_r : ∀ᶠ n in atTop, wBeta β (θ n) ≤ (r : EReal) := by
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have h0 := vAlpha_nonneg hcoeff (θ n)
    have hsum : wBeta β (θ n) ≤ vAlpha hL α (θ n) + wBeta β (θ n) := le_add_of_nonneg_left h0
    exact hsum.trans h1
  have hW0_le : wBeta β θ₀ ≤ (r : EReal) :=
    (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
      (isWeakSeqLowerSemicontinuous_wBeta hcoeff) hθ).trans
      (liminf_le_of_eventually_le hW_le_r)
  have hW0_ne_top : wBeta β θ₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hW0_le
  lift wBeta β θ₀ to ℝ using ⟨hW0_ne_top, wBeta_ne_bot hcoeff θ₀⟩ with w₀ hw₀
  have hr_sub_w0 : ∀ ε > 0, vAlpha hL α θ₀ ≤ ((r - w₀ + ε : ℝ) : EReal) := by
    intro ε hε
    have hW_ev : ∀ᶠ n in atTop, ((w₀ - ε : ℝ) : EReal) ≤ wBeta β (θ n) := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hex : ∀ m : ℕ, ∃ n ≥ m, ¬ (((w₀ - ε : ℝ) : EReal) ≤ wBeta β (θ n)) :=
        Filter.frequently_atTop.1 hnot
      choose ψ hψ_ge hψ_lt using hex
      let φ : ℕ → ℕ := Nat.rec (ψ 0) (fun m prev ↦ ψ (prev + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hψ_ge (φ m + 1))
      have hφ_le : ∀ᶠ m in atTop, wBeta β (θ (φ m)) ≤ ((w₀ - ε : ℝ) : EReal) :=
        Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
          cases m with
          | zero => omega
          | succ m => exact le_of_not_ge (hψ_lt (φ m + 1))⟩
      have hsub_le := (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
        (isWeakSeqLowerSemicontinuous_wBeta hcoeff)
        (hθ.comp hφ_mono.tendsto_atTop)).trans (liminf_le_of_eventually_le hφ_le)
      rw [← hw₀, EReal.coe_le_coe_iff] at hsub_le
      linarith
    have hV_ev : ∀ᶠ n in atTop, vAlpha hL α (θ n) ≤ ((r - w₀ + ε : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, hN⟩, hW_ev] with n hn hw_n
      have hVn_ne_top : vAlpha hL α (θ n) ≠ ⊤ := by
        intro htop
        have hWn_ne_bot := wBeta_ne_bot hcoeff (θ n)
        rw [phiAlphaBeta_def, htop, EReal.top_add_of_ne_bot hWn_ne_bot] at hn
        exact not_le_of_gt (EReal.coe_lt_top r) hn
      have hWn_ne_top : wBeta β (θ n) ≠ ⊤ := by
        intro htop
        have hVn_ne_bot := vAlpha_ne_bot hcoeff (θ n)
        rw [phiAlphaBeta_def, htop, EReal.add_top_of_ne_bot hVn_ne_bot] at hn
        exact not_le_of_gt (EReal.coe_lt_top r) hn
      lift vAlpha hL α (θ n) to ℝ using ⟨hVn_ne_top, vAlpha_ne_bot hcoeff (θ n)⟩ with vn hvn
      lift wBeta β (θ n) to ℝ using ⟨hWn_ne_top, wBeta_ne_bot hcoeff (θ n)⟩ with wn hwn
      rw [phiAlphaBeta_def, ← hvn, ← hwn, ← EReal.coe_add, EReal.coe_le_coe_iff] at hn
      rw [EReal.coe_le_coe_iff] at hw_n ⊢
      linarith
    exact (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
      (isWeakSeqLowerSemicontinuous_vAlpha hL α) hθ).trans
      (liminf_le_of_eventually_le hV_ev)
  rw [phiAlphaBeta_def, ← hw₀]
  have hV0_ne_top : vAlpha hL α θ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hr_sub_w0 1 zero_lt_one)
  lift vAlpha hL α θ₀ to ℝ using ⟨hV0_ne_top, vAlpha_ne_bot hcoeff θ₀⟩ with v₀ hv₀
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := hr_sub_w0 ε hε
  rw [EReal.coe_le_coe_iff] at h1
  linarith

/-- Norm lower semicontinuity of `phiAlphaBeta hL α β` on `HSpace L`. -/
theorem lowerSemicontinuous_phiAlphaBeta {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    LowerSemicontinuous (phiAlphaBeta hL α β) :=
  (isWeakSeqLowerSemicontinuous_phiAlphaBeta hcoeff).lowerSemicontinuous

end WBetaAndPhiProperties

end Papers.arxiv_2104_10417

end
