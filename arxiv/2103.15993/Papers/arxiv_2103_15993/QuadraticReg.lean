module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Y. Aravkin, Robert Baraldi,
   Dominique Orban, "A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized
   Optimization", arXiv:2103.15993, https://arxiv.org/abs/2103.15993, DOI:
   https://doi.org/10.1137/21m1409536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15993.Defs
public import Papers.arxiv_2103_15993.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quadratic Regularization Variant for Nonsmooth Optimization

Formalization of Section 6 (`quadratic-reg.tex`) of Aravkin, Baraldi, and Orban, *A Proximal
Quasi-Newton Trust-Region Method for Nonsmooth Regularized Optimization* (`arXiv:2103.15993`):

- Model completion of the square, proximal representation, compactness/nonemptiness, monotonicity
  in $\sigma$, and the repaired first-step quadratic regularization decrease inequalities;
- `lem_qr_stationary`: Lemma 6.1 (`lem:qr-stationary`);
- `thm_sigmasucc_literal_counterexample`: counterexample to the literal factor-of-2 claims in
  `eq:qr-pg1-decrease-m`, `eq:qr-pg1-decrease`, and Theorem 6.2 (`thm:sigmasucc`);
- `thm_sigmasucc_of_s_ne_zero` and `thm_sigmasucc_repaired`: sharp repair of Theorem 6.2 with
  $\sigma_{\mathrm{succ}} = 2 \kappa_{\mathrm{m}} / (1 - \eta_2)$;
- `eq_sigmamax_literal_counterexample` and `sigma_le_sigmaMax_repaired`: counterexample and sharp
  repair for $\sigma_k \le \sigma_{\max} = \max(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$;
- `thm_qr_finite`: Theorem 6.3 (`thm:qr-finite`);
- `exists_qr_stopping_iter`, `qr_succ_card_le`, `qr_unsucc_card_le`, and
  `thm_qr_complexity_bound`: Theorem 6.4 (`thm:qr-complexity-bound`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

private theorem ereal_add_coe_neg_qr (a : EReal) (c : ℝ) :
    a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private theorem ereal_iInf_add_coe_qr {α : Type*} (g : α → EReal) (c : ℝ) :
    (⨅ a : α, (g a + (c : EReal))) = (⨅ a : α, g a) + (c : EReal) := by
  apply le_antisymm
  · have h1 : (⨅ a : α, (g a + (c : EReal))) + ((-c : ℝ) : EReal) ≤ ⨅ a : α, g a := by
      refine le_iInf fun a ↦ ?_
      calc (⨅ b : α, (g b + (c : EReal))) + ((-c : ℝ) : EReal)
          ≤ (g a + (c : EReal)) + ((-c : ℝ) : EReal) := add_le_add (iInf_le _ a) le_rfl
        _ = g a := ereal_add_coe_neg_qr (g a) c
    calc (⨅ a : α, (g a + (c : EReal)))
        = (⨅ a : α, (g a + (c : EReal))) + ((-c : ℝ) : EReal) + (c : EReal) := by
          simpa using (ereal_add_coe_neg_qr (⨅ a : α, (g a + (c : EReal))) (-c)).symm
      _ ≤ (⨅ a : α, g a) + (c : EReal) := add_le_add h1 le_rfl
  · refine le_iInf fun a ↦ add_le_add (iInf_le g a) le_rfl

private theorem ereal_add_coe_inj_qr {a b : EReal} (c : ℝ)
    (h : a + (c : EReal) = b + (c : EReal)) : a = b := by
  have h1 := congrArg (· + ((-c : ℝ) : EReal)) h
  rwa [ereal_add_coe_neg_qr, ereal_add_coe_neg_qr] at h1

public section

/-! ### Quadratic regularization model identities, proximal representation, and monotonicity -/

section QRModelProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Completion of the square for the quadratic regularization model (`eq:qr-model-pg`). -/
theorem qrModel_eq_complete_square (f : E → ℝ) (ψ : E → E → EReal) {σ : ℝ} (hσ : σ ≠ 0)
    (x s : E) :
    qrModel (linearModel f) ψ σ x s =
      ψ s x + (((1 / 2) * σ * ‖s + σ⁻¹ • gradient f x‖ ^ 2 + f x -
        (1 / 2) * σ⁻¹ * ‖gradient f x‖ ^ 2 : ℝ) : EReal) := by
  rw [qrModel_def, linearModel_def]
  have hreal :
      f x + ⟪gradient f x, s⟫ + (1 / 2) * σ * ‖s‖ ^ 2 =
        (1 / 2) * σ * ‖s + σ⁻¹ • gradient f x‖ ^ 2 + f x -
          (1 / 2) * σ⁻¹ * ‖gradient f x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm]
    field_simp [hσ]
    ring
  have hcoe : ((f x + ⟪gradient f x, s⟫ + (1 / 2) * σ * ‖s‖ ^ 2 : ℝ) : EReal) =
      ((f x + ⟪gradient f x, s⟫ : ℝ) : EReal) + (((1 / 2) * σ * ‖s‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_add _ _
  rw [← hreal, hcoe]
  abel

/-- Proximal representation of the quadratic regularization subproblem value
(`eq:qr-model-pg`, `quadratic-reg.tex:46`). -/
theorem qrVal_eq_moreauEnv_add (f : E → ℝ) (ψ : E → E → EReal) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    qrVal (linearModel f) ψ σ x =
      moreauEnv (fun s ↦ ψ s x) σ⁻¹ (-(σ⁻¹ • gradient f x)) +
        ((f x - (1 / 2) * σ⁻¹ * ‖gradient f x‖ ^ 2 : ℝ) : EReal) := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  rw [qrVal_def, moreauEnv_def, VariationalAnalysis.highOrderMoreauEnv_eq_iInf,
    ← ereal_iInf_add_coe_qr]
  refine iInf_congr fun s ↦ ?_
  rw [qrModel_eq_complete_square f ψ hσ_ne, VariationalAnalysis.highOrderProxObj_apply]
  have hnorm : ‖-(σ⁻¹ • gradient f x) - s‖ ^ (2 : ℝ) / (2 * σ⁻¹) =
      (1 / 2) * σ * ‖s + σ⁻¹ • gradient f x‖ ^ 2 := by
    have h1 : ‖-(σ⁻¹ • gradient f x) - s‖ = ‖s + σ⁻¹ • gradient f x‖ := by
      rw [← norm_neg]
      congr 1
      abel
    rw [h1, Real.rpow_two]
    field_simp [hσ_ne]
  rw [hnorm, add_assoc, ← EReal.coe_add]
  congr 2
  ring

/-- Proximal representation of the quadratic regularization solution set
(`eq:qr-model-pg`, `quadratic-reg.tex:46`). -/
theorem qrArgmin_eq_proxMap (f : E → ℝ) (ψ : E → E → EReal) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    qrArgmin (linearModel f) ψ σ x =
      proxMap (fun s ↦ ψ s x) σ⁻¹ (-(σ⁻¹ • gradient f x)) := by
  ext s
  set c : ℝ := f x - (1 / 2) * σ⁻¹ * ‖gradient f x‖ ^ 2
  have hval := qrVal_eq_moreauEnv_add f ψ hσ x
  have hobj : qrModel (linearModel f) ψ σ x s =
      ψ s x + ((‖-(σ⁻¹ • gradient f x) - s‖ ^ (2 : ℝ) / (2 * σ⁻¹) : ℝ) : EReal) +
        (c : EReal) := by
    rw [qrModel_eq_complete_square f ψ (ne_of_gt hσ)]
    have hnorm : ‖-(σ⁻¹ • gradient f x) - s‖ ^ (2 : ℝ) / (2 * σ⁻¹) =
        (1 / 2) * σ * ‖s + σ⁻¹ • gradient f x‖ ^ 2 := by
      have h1 : ‖-(σ⁻¹ • gradient f x) - s‖ = ‖s + σ⁻¹ • gradient f x‖ := by
        rw [← norm_neg]
        congr 1
        abel
      rw [h1, Real.rpow_two]
      field_simp [hσ.ne']
    rw [hnorm, add_assoc, ← EReal.coe_add]
    congr 2
    dsimp only [c]
    ring
  simp only [mem_qrArgmin_iff, mem_proxMap_iff, hval, hobj]
  constructor
  · rintro ⟨hbot, htop, heq⟩
    have hm_bot : moreauEnv (fun s ↦ ψ s x) σ⁻¹ (-(σ⁻¹ • gradient f x)) ≠ ⊥ := by
      intro h
      rw [h, EReal.bot_add (c : EReal)] at hbot
      exact hbot rfl
    have hm_top : moreauEnv (fun s ↦ ψ s x) σ⁻¹ (-(σ⁻¹ • gradient f x)) ≠ ⊤ := by
      intro h
      rw [h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)] at htop
      exact htop rfl
    exact ⟨hm_bot, hm_top, ereal_add_coe_inj_qr c heq⟩
  · rintro ⟨hm_bot, hm_top, heq⟩
    refine ⟨?_, ?_, by rw [heq]⟩
    · exact EReal.add_ne_bot_iff.mpr ⟨hm_bot, EReal.coe_ne_bot c⟩
    · intro h
      have h1 : moreauEnv (fun s ↦ ψ s x) σ⁻¹ (-(σ⁻¹ • gradient f x)) =
          ((moreauEnv (fun s ↦ ψ s x) σ⁻¹ (-(σ⁻¹ • gradient f x))).toReal : EReal) :=
        (EReal.coe_toReal hm_top hm_bot).symm
      rw [h1, ← EReal.coe_add] at h
      exact EReal.coe_ne_top _ h

/-- Nonemptiness, compactness, and finiteness of the quadratic regularization subproblem
(`quadratic-reg.tex:62-63`). -/
theorem qr_prop_prox [FiniteDimensional ℝ E] (f : E → ℝ) {ψ : E → E → EReal} {x : E} {σ : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential (fun s ↦ ψ s x))
    (hψ_lsc : LowerSemicontinuous (fun s ↦ ψ s x))
    (hpb : IsProxBounded (fun s ↦ ψ s x)) (hσ : 0 < σ)
    (hσ_lt : ENNReal.ofReal σ⁻¹ < proxThreshold (fun s ↦ ψ s x)) :
    (qrArgmin (linearModel f) ψ σ x).Nonempty ∧
      IsCompact (qrArgmin (linearModel f) ψ σ x) ∧
      qrVal (linearModel f) ψ σ x ≠ ⊥ ∧
      qrVal (linearModel f) ψ σ x ≠ ⊤ := by
  have hprox := (prop_prox hψ hψ_lsc hpb (inv_pos.mpr hσ) hσ_lt (-(σ⁻¹ • gradient f x))).1
  rw [← qrArgmin_eq_proxMap f ψ hσ x] at hprox
  obtain ⟨s, hs⟩ := hprox.1
  have hs' := mem_qrArgmin_iff.mp hs
  exact ⟨⟨s, hs⟩, hprox.2, hs'.1, hs'.2.1⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Monotonicity of the quadratic regularization value $p(\sigma; x)$ in $\sigma$
(`quadratic-reg.tex:177`). -/
theorem qrVal_mono_sigma (φ : E → E → ℝ) (ψ : E → E → EReal) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (x : E) :
    qrVal φ ψ σ₁ x ≤ qrVal φ ψ σ₂ x := by
  rw [qrVal_def, qrVal_def]
  refine le_iInf fun s ↦ (iInf_le _ s).trans ?_
  rw [qrModel_def, qrModel_def]
  refine add_le_add le_rfl ?_
  rw [EReal.coe_le_coe_iff]
  have hsq : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
  nlinarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Antitonicity of the quadratic regularization optimality measure $\xi(\sigma; x)$ in $\sigma$
(`eq:ximin-qr`). -/
theorem qrOptimMeasure_antitone_sigma (f : E → ℝ) (h : E → EReal) (φ : E → E → ℝ)
    (ψ : E → E → EReal) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (x : E)
    (hbot₁ : qrVal φ ψ σ₁ x ≠ ⊥) (htop₂ : qrVal φ ψ σ₂ x ≠ ⊤) :
    qrOptimMeasure f h φ ψ σ₂ x ≤ qrOptimMeasure f h φ ψ σ₁ x := by
  have hle : qrVal φ ψ σ₁ x ≤ qrVal φ ψ σ₂ x := qrVal_mono_sigma φ ψ hσ x
  have hreal : (qrVal φ ψ σ₁ x).toReal ≤ (qrVal φ ψ σ₂ x).toReal :=
    EReal.toReal_le_toReal hle hbot₁ htop₂
  rw [qrOptimMeasure_def, qrOptimMeasure_def]
  linarith

/-- Nonnegativity of the quadratic regularization optimality measure $\xi(\sigma; x) \ge 0$
(`eq:def-xi-qr`). -/
theorem qr_optimMeasure_nonneg {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {σ : ℝ} {x s : E} (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤)
    (hs : s ∈ qrArgmin (linearModel f) ψ σ x) :
    0 ≤ qrOptimMeasure f h (linearModel f) ψ σ x := by
  obtain ⟨hval_bot, hval_top, _⟩ := mem_qrArgmin_iff.mp hs
  have hle : qrVal (linearModel f) ψ σ x ≤ qrModel (linearModel f) ψ σ x 0 := by
    rw [qrVal_def]
    exact iInf_le _ 0
  have h0_obj : qrModel (linearModel f) ψ σ x 0 = (f x : EReal) + h x := by
    rw [qrModel_def, linearModel_def, hψ0]
    simp
  rw [h0_obj] at hle
  have hh_bot : h x ≠ ⊥ := by
    intro hb
    rw [hb, EReal.add_bot] at hle
    exact hval_bot (le_antisymm hle bot_le)
  rw [← EReal.coe_toReal hval_top hval_bot, ← EReal.coe_toReal hh_top hh_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [qrOptimMeasure_def]
  linarith

/-- Repaired first-step decrease identity and inequality for quadratic regularization (repairing
the factor-of-2 error in `eq:qr-pg1-decrease-m` and `eq:qr-pg1-decrease`). -/
theorem qr_decrease_repaired {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {σ : ℝ} {x s : E} (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤)
    (hs : s ∈ qrArgmin (linearModel f) ψ σ x) :
    ψ s x ≠ ⊥ ∧ ψ s x ≠ ⊤ ∧
      (linearModel f 0 x + (ψ 0 x).toReal) - (linearModel f s x + (ψ s x).toReal) =
        qrOptimMeasure f h (linearModel f) ψ σ x + (1 / 2) * σ * ‖s‖ ^ 2 ∧
      (1 / 2) * σ * ‖s‖ ^ 2 ≤
        (linearModel f 0 x + (ψ 0 x).toReal) - (linearModel f s x + (ψ s x).toReal) := by
  obtain ⟨hval_bot, hval_top, heq⟩ := mem_qrArgmin_iff.mp hs
  have hψ_bot : ψ s x ≠ ⊥ := by
    intro hb
    rw [qrModel_def, hb, EReal.add_bot, EReal.bot_add] at heq
    exact hval_bot heq.symm
  have hψ_top : ψ s x ≠ ⊤ := by
    intro ht
    rw [qrModel_def, ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at heq
    exact hval_top heq.symm
  have hval_real : (qrVal (linearModel f) ψ σ x).toReal =
      linearModel f s x + (ψ s x).toReal + (1 / 2) * σ * ‖s‖ ^ 2 := by
    rw [qrModel_def, ← EReal.coe_toReal hψ_top hψ_bot, ← EReal.coe_add, ← EReal.coe_add] at heq
    rw [← heq, EReal.toReal_coe]
  have hlin0 : linearModel f 0 x = f x := by
    simp [linearModel_def]
  have hid :
      (linearModel f 0 x + (ψ 0 x).toReal) - (linearModel f s x + (ψ s x).toReal) =
        qrOptimMeasure f h (linearModel f) ψ σ x + (1 / 2) * σ * ‖s‖ ^ 2 := by
    rw [qrOptimMeasure_def, hval_real, hlin0, hψ0]
    ring
  have hxi : 0 ≤ qrOptimMeasure f h (linearModel f) ψ σ x :=
    qr_optimMeasure_nonneg hψ0 hh_top hs
  exact ⟨hψ_bot, hψ_top, hid, by linarith⟩

end QRModelProps

/-! ### Lemma 6.1: First-order stationarity characterization -/

section QRStationary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If $0 \in P(\sigma; x)$, then $x$ is first-order stationary for $f + h$ (the implication in
Lemma 6.1 `lem:qr-stationary`, without requiring `FiniteDimensional` or `proxThreshold`). -/
theorem qr_zero_mem_argmin_imp_stationary {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {σ : ℝ} {x : E} (h0 : (0 : E) ∈ qrArgmin (linearModel f) ψ σ x)
    (hf : ContDiffAt ℝ 1 f x)
    (hsub : VariationalAnalysis.limitingSubdiff (fun s ↦ ψ s x) 0 =
      VariationalAnalysis.limitingSubdiff h x) :
    IsFirstOrderStationary f h x := by
  obtain ⟨hval_bot, hval_top, heq⟩ := mem_qrArgmin_iff.mp h0
  have hmin : IsLocalMin (fun s ↦ qrModel (linearModel f) ψ σ x s) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    dsimp only
    rw [heq, qrVal_def]
    exact iInf_le _ s
  have h0_bot : qrModel (linearModel f) ψ σ x 0 ≠ ⊥ := by rwa [heq]
  have h0_top : qrModel (linearModel f) ψ σ x 0 ≠ ⊤ := by rwa [heq]
  have hzero_lim :
      (0 : E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun s ↦ qrModel (linearModel f) ψ σ x s) 0 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin h0_bot h0_top hmin
  let g : E → ℝ := fun s ↦ linearModel f s x + (1 / 2) * σ * ‖s‖ ^ 2
  have hfun : (fun s ↦ qrModel (linearModel f) ψ σ x s) =
      (fun s ↦ ψ s x + (g s : EReal)) := by
    ext s
    rw [qrModel_def]
    dsimp only [g]
    rw [EReal.coe_add]
    abel
  rw [hfun] at hzero_lim
  have hg_cd : ContDiffAt ℝ 1 g 0 := by
    have hlin : ContDiff ℝ 1 (fun s : E ↦ linearModel f s x) := by
      have h1 : (fun s : E ↦ linearModel f s x) =
          fun s : E ↦ f x + (innerSL ℝ (gradient f x)) s := by
        ext s
        simp [linearModel_def, innerSL_apply_apply]
      rw [h1]
      exact contDiff_const.add (innerSL ℝ (gradient f x)).contDiff
    have hquad : ContDiff ℝ 1 (fun s : E ↦ (1 / 2) * σ * ‖s‖ ^ 2) :=
      contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top)
    exact (hlin.add hquad).contDiffAt
  have hg_fderiv : fderiv ℝ g 0 = fderiv ℝ f x := by
    have hlin_fd : HasFDerivAt (fun s : E ↦ linearModel f s x) (innerSL ℝ (gradient f x)) 0 := by
      have h1 : (fun s : E ↦ linearModel f s x) =
          fun s : E ↦ f x + (innerSL ℝ (gradient f x)) s := by
        ext s
        simp [linearModel_def, innerSL_apply_apply]
      rw [h1]
      simpa using (hasFDerivAt_const (f x) (0 : E)).fun_add
        (innerSL ℝ (gradient f x)).hasFDerivAt
    have hquad_fd : HasFDerivAt (fun s : E ↦ (1 / 2) * σ * ‖s‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
      have hsq : HasFDerivAt (fun s : E ↦ ‖s‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
        simpa using (hasFDerivAt_id (0 : E)).norm_sq
      simpa using hsq.const_mul ((1 / 2) * σ)
    have hsum_fd : HasFDerivAt g (innerSL ℝ (gradient f x)) 0 := by
      simpa [g] using hlin_fd.fun_add hquad_fd
    have hf_fd : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp (hf.differentiableAt one_ne_zero).hasGradientAt
    rw [hsum_fd.fderiv, hf_fd.fderiv]
  rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg_cd, zero_sub,
    hg_fderiv, hsub] at hzero_lim
  exact (isFirstOrderStationary_iff_neg_fderiv_mem hf).mpr hzero_lim

/-- Helper equivalence `ξ(σ; x) = 0 ↔ 0 ∈ P(σ; x)` whenever `p(σ; x)` and `h(x)` are finite. -/
theorem qrOptimMeasure_eq_zero_iff_of_finite {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {σ : ℝ} {x : E} (hψ0 : ψ 0 x = h x) (hh_bot : h x ≠ ⊥) (hh_top : h x ≠ ⊤)
    (hval_bot : qrVal (linearModel f) ψ σ x ≠ ⊥)
    (hval_top : qrVal (linearModel f) ψ σ x ≠ ⊤) :
    qrOptimMeasure f h (linearModel f) ψ σ x = 0 ↔
      (0 : E) ∈ qrArgmin (linearModel f) ψ σ x := by
  have h0_obj : qrModel (linearModel f) ψ σ x 0 = ((f x + (h x).toReal : ℝ) : EReal) := by
    rw [qrModel_def, linearModel_def, hψ0]
    simp only [inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero]
    rw [EReal.coe_add, EReal.coe_toReal hh_top hh_bot]
  rw [mem_qrArgmin_iff, qrOptimMeasure_def]
  constructor
  · intro hxi
    refine ⟨hval_bot, hval_top, ?_⟩
    rw [h0_obj, ← EReal.coe_toReal hval_top hval_bot, EReal.coe_eq_coe_iff]
    linarith
  · rintro ⟨_, _, heq⟩
    rw [h0_obj, ← EReal.coe_toReal hval_top hval_bot, EReal.coe_eq_coe_iff] at heq
    linarith

/-- Lemma 6.1 (`lem:qr-stationary`): equivalence between $\xi(\sigma; x) = 0$ and
$0 \in P(\sigma; x)$, and implication of first-order stationarity for $f + h$. -/
theorem lem_qr_stationary [FiniteDimensional ℝ E] {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {x : E} {σ : ℝ}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (hf : ContDiffAt ℝ 1 f x) (hpb : IsProxBounded (fun s ↦ ψ s x))
    (hσ : 0 < σ) (hσ_lt : ENNReal.ofReal σ⁻¹ < proxThreshold (fun s ↦ ψ s x))
    (hh_top : h x ≠ ⊤) :
    (qrOptimMeasure f h (linearModel f) ψ σ x = 0 ↔
        (0 : E) ∈ qrArgmin (linearModel f) ψ σ x) ∧
      ((0 : E) ∈ qrArgmin (linearModel f) ψ σ x → IsFirstOrderStationary f h x) := by
  have hprox := qr_prop_prox f (hm.ψ_proper x) (hm.ψ_lsc x) hpb hσ hσ_lt
  have hh_bot : h x ≠ ⊥ := by
    rw [← hm.ψ_zero x]
    exact (hm.ψ_proper x).ne_bot 0
  exact ⟨qrOptimMeasure_eq_zero_iff_of_finite (hm.ψ_zero x) hh_bot hh_top hprox.2.2.1 hprox.2.2.2,
    fun h0 ↦ qr_zero_mem_argmin_imp_stationary h0 hf (hm.subdiff_ψ_zero x)⟩

end QRStationary

/-! ### Counterexample to literal eqs. (6.6)–(6.7), Theorem 6.2, and eq. (6.10) -/

section CounterexampleHelpers

private def ceF (x : ℝ) : ℝ := x ^ 2

private noncomputable def ceHReal (y : ℝ) : ℝ :=
  (1 / 20 : ℝ) * (y - 1) ^ 2 + (1 / 20 : ℝ) * (y - 1) ^ 4 - 1 / 10 - y ^ 2

private noncomputable def ceH (y : ℝ) : EReal := (ceHReal y : EReal)

private noncomputable def cePsi (s x : ℝ) : EReal := ceH (x + s)

private noncomputable def ceParams : QRParams where
  η₁ := 1 / 4
  η₂ := 1 / 2
  γ₁ := 2
  γ₂ := 3
  γ₃ := 1 / 2
  κm := 1
  hη₁_pos := by norm_num
  hη₁_le := by norm_num
  hη₂_lt := by norm_num
  hγ₃_pos := by norm_num
  hγ₃_le := by norm_num
  hγ₁_gt := by norm_num
  hγ₁_le := by norm_num
  hκm_pos := by norm_num

private lemma ceH_toReal (y : ℝ) : (ceH y).toReal = ceHReal y := EReal.toReal_coe _

private lemma cePsi_toReal (s x : ℝ) : (cePsi s x).toReal = ceHReal (x + s) := EReal.toReal_coe _

private lemma ceF_hasDerivAt (x : ℝ) : HasDerivAt ceF (2 * x) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h2 : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by norm_num
  rw [h2] at h
  exact h

private lemma ceF_contDiff : ContDiff ℝ 1 ceF := by
  change ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2)
  exact contDiff_id.pow 2

private lemma ceF_gradient (x : ℝ) : gradient ceF x = 2 * x := by
  have h1 : HasGradientAt ceF (2 * x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasDerivAt ceF (2 * x) x := ceF_hasDerivAt x
    have hfd := hd.hasFDerivAt
    convert hfd using 1
    ext
    simp [mul_comm]
  exact h1.gradient

private lemma ceHReal_contDiff : ContDiff ℝ 1 ceHReal := by
  change ContDiff ℝ 1 (fun y : ℝ ↦
    (1 / 20 : ℝ) * (y - 1) ^ 2 + (1 / 20 : ℝ) * (y - 1) ^ 4 - 1 / 10 - y ^ 2)
  have hsub : ContDiff ℝ 1 (fun y : ℝ ↦ y - (1 : ℝ)) := contDiff_id.sub contDiff_const
  exact (((contDiff_const.mul (hsub.pow 2)).add (contDiff_const.mul (hsub.pow 4))).sub
    contDiff_const).sub (contDiff_id.pow 2)

private lemma ceHReal_ge (y : ℝ) : (-23 : ℝ) ≤ ceHReal y := by
  dsimp only [ceHReal]
  have h1 : 0 ≤ ((y - 1) ^ 2 - 20) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (21 * y - 41) ^ 2 := sq_nonneg _
  nlinarith

private lemma ce_prob_assumption : ProblemAssumption ceF ceH where
  f_contDiff := ceF_contDiff
  h_proper := ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  h_lsc := (continuous_coe_real_ereal.comp ceHReal_contDiff.continuous).lowerSemicontinuous

private lemma ce_model_assumption :
    ModelAssumptionAll ceF ceH (linearModel ceF) cePsi (fun _ ↦ 0) where
  φ_contDiff := fun x ↦ by
    have h1 : (fun s : ℝ ↦ linearModel ceF s x) =
        fun s : ℝ ↦ ceF x + (innerSL ℝ (gradient ceF x)) s := by
      ext s
      simp [linearModel_def, innerSL_apply_apply]
    rw [h1]
    exact contDiff_const.add (innerSL ℝ (gradient ceF x)).contDiff
  ψ_proper := fun _ ↦ ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  ψ_lsc := fun _ ↦
    (continuous_coe_real_ereal.comp
      (ceHReal_contDiff.continuous.comp (continuous_const.add continuous_id))).lowerSemicontinuous
  φ_zero := fun x ↦ by simp [linearModel_def]
  grad_φ_zero := fun x ↦ by
    have hlin_fd : HasFDerivAt (fun s : ℝ ↦ linearModel ceF s x)
        (innerSL ℝ (gradient ceF x)) 0 := by
      have h1 : (fun s : ℝ ↦ linearModel ceF s x) =
          fun s : ℝ ↦ ceF x + (innerSL ℝ (gradient ceF x)) s := by
        ext s
        simp [linearModel_def, innerSL_apply_apply]
      rw [h1]
      simpa using (hasFDerivAt_const (ceF x) (0 : ℝ)).fun_add
        (innerSL ℝ (gradient ceF x)).hasFDerivAt
    have hf_fd : HasFDerivAt ceF (innerSL ℝ (gradient ceF x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp
        (ceF_contDiff.differentiable one_ne_zero x).hasGradientAt
    rw [hlin_fd.fderiv, hf_fd.fderiv]
  L_nonneg := fun _ ↦ le_rfl
  grad_φ_lip := fun x _ _ ↦ by
    have hg : ∀ s : ℝ, gradient (fun t : ℝ ↦ linearModel ceF t x) s = gradient ceF x := by
      intro s
      have hfd : HasFDerivAt (fun t : ℝ ↦ linearModel ceF t x)
          (innerSL ℝ (gradient ceF x)) s := by
        have h1 : (fun t : ℝ ↦ linearModel ceF t x) =
            fun t : ℝ ↦ ceF x + (innerSL ℝ (gradient ceF x)) t := by
          ext t
          simp [linearModel_def, innerSL_apply_apply]
        rw [h1]
        simpa using (hasFDerivAt_const (ceF x) s).fun_add
          (innerSL ℝ (gradient ceF x)).hasFDerivAt
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    simp [hg]
  ψ_zero := fun x ↦ by simp [cePsi]
  subdiff_ψ_zero := fun x ↦ by
    have hcd1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ ceHReal (x + s)) 0 :=
      (ceHReal_contDiff.comp (contDiff_const.add contDiff_id)).contDiffAt
    have hcd2 : ContDiffAt ℝ 1 ceHReal x := ceHReal_contDiff.contDiffAt
    have h1 : VariationalAnalysis.limitingSubdiff (fun s ↦ cePsi s x) 0 =
        {fderiv ℝ (fun s : ℝ ↦ ceHReal (x + s)) 0} :=
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd1
    have h2 : VariationalAnalysis.limitingSubdiff ceH x = {fderiv ℝ ceHReal x} :=
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd2
    rw [h1, h2]
    congr 1
    have hfd_shift : HasFDerivAt (fun s : ℝ ↦ x + s) (ContinuousLinearMap.id ℝ ℝ) 0 := by
      simpa using (hasFDerivAt_const x (0 : ℝ)).fun_add (hasFDerivAt_id (0 : ℝ))
    have hfd_comp : HasFDerivAt (fun s : ℝ ↦ ceHReal (x + s))
        ((fderiv ℝ ceHReal x).comp (ContinuousLinearMap.id ℝ ℝ)) 0 := by
      have hfd_h : HasFDerivAt ceHReal (fderiv ℝ ceHReal x) (x + 0) := by
        simpa using (hcd2.differentiableAt one_ne_zero).hasFDerivAt
      exact hfd_h.comp (0 : ℝ) hfd_shift
    simpa using hfd_comp.fderiv

private lemma ce_proxThreshold_eq_top (x : ℝ) :
    proxThreshold (fun s ↦ cePsi s x) = ⊤ := by
  rw [proxThreshold_def]
  exact VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow (c := -23) (by norm_num)
    fun s ↦ EReal.coe_le_coe_iff.mpr (ceHReal_ge (x + s))

private lemma ce_isProxBounded (x : ℝ) : IsProxBounded (fun s ↦ cePsi s x) := by
  rw [isProxBounded_def, VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold,
    ← proxThreshold_def, ce_proxThreshold_eq_top x]
  exact WithTop.top_pos

private lemma ce_qrArgmin_nonempty (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (qrArgmin (linearModel ceF) cePsi σ x).Nonempty := by
  have hlt : ENNReal.ofReal σ⁻¹ < proxThreshold (fun s ↦ cePsi s x) := by
    rw [ce_proxThreshold_eq_top x]
    exact ENNReal.ofReal_lt_top
  exact (qr_prop_prox ceF (ce_model_assumption.ψ_proper x) (ce_model_assumption.ψ_lsc x)
    (ce_isProxBounded x) hσ hlt).1

private lemma ce_not_stationary_zero : ¬ IsFirstOrderStationary ceF ceH 0 := by
  intro hstat
  let F : ℝ → ℝ := fun y ↦ (1 / 20 : ℝ) * (y - 1) ^ 2 + (1 / 20 : ℝ) * (y - 1) ^ 4 - 1 / 10
  have hfun : (fun y : ℝ ↦ (ceF y : EReal) + ceH y) = (fun y : ℝ ↦ (F y : EReal)) := by
    ext y
    dsimp only [ceF, ceH, ceHReal, F]
    rw [← EReal.coe_add]
    congr 1
    ring
  rw [isFirstOrderStationary_iff, hfun] at hstat
  have hF_cd : ContDiffAt ℝ 1 F 0 := by
    have hsub : ContDiff ℝ 1 (fun y : ℝ ↦ y - (1 : ℝ)) := contDiff_id.sub contDiff_const
    exact (((contDiff_const.mul (hsub.pow 2)).add (contDiff_const.mul (hsub.pow 4))).sub
      contDiff_const).contDiffAt
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hF_cd,
    Set.mem_singleton_iff] at hstat
  have hF_deriv : HasDerivAt F (-3 / 10 : ℝ) 0 := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - (1 : ℝ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 20 : ℝ) * (y - 1) ^ 2) (-1 / 10 : ℝ) 0 := by
      have hp := (hsub.pow 2).const_mul (1 / 20 : ℝ)
      convert hp using 1
      norm_num
    have h4 : HasDerivAt (fun y : ℝ ↦ (1 / 20 : ℝ) * (y - 1) ^ 4) (-1 / 5 : ℝ) 0 := by
      have hp := (hsub.pow 4).const_mul (1 / 20 : ℝ)
      convert hp using 1
      norm_num
    have hsum := (h2.add h4).sub_const (1 / 10 : ℝ)
    convert hsum using 1
    norm_num
  have hfd_val : (fderiv ℝ F 0) 1 = (-3 / 10 : ℝ) := by
    rw [hF_deriv.hasFDerivAt.fderiv]
    simp
  have hzero_val : (fderiv ℝ F 0) 1 = 0 := by
    rw [← hstat]
    simp
  linarith

private noncomputable def ceStep (st : ℝ × {σ : ℝ // 0 < σ}) : ℝ :=
  (ce_qrArgmin_nonempty st.1 st.2.2).choose

private lemma ceStep_mem (st : ℝ × {σ : ℝ // 0 < σ}) :
    ceStep st ∈ qrArgmin (linearModel ceF) cePsi st.2.1 st.1 :=
  (ce_qrArgmin_nonempty st.1 st.2.2).choose_spec

private noncomputable def ceRhoOf (x s : ℝ) : ℝ :=
  (ceF x + (ceH x).toReal - (ceF (x + s) + (ceH (x + s)).toReal)) /
    (linearModel ceF 0 x + (cePsi 0 x).toReal -
      (linearModel ceF s x + (cePsi s x).toReal))

private noncomputable def ceNextState (st : ℝ × {σ : ℝ // 0 < σ}) :
    ℝ × {σ : ℝ // 0 < σ} :=
  let s := ceStep st
  let ρ := ceRhoOf st.1 s
  let x' := if ceParams.η₁ ≤ ρ then st.1 + s else st.1
  let σ' : {σ : ℝ // 0 < σ} :=
    if ceParams.η₂ ≤ ρ then st.2
    else if ceParams.η₁ ≤ ρ then st.2
    else ⟨ceParams.γ₁ * st.2.1, mul_pos (by linarith [ceParams.hγ₁_gt]) st.2.2⟩
  (x', σ')

private lemma ceNextState_sigma (st : ℝ × {σ : ℝ // 0 < σ}) :
    let ρ := ceRhoOf st.1 (ceStep st)
    (ceParams.η₂ ≤ ρ → ceParams.γ₃ * st.2.1 ≤ (ceNextState st).2.1 ∧
      (ceNextState st).2.1 ≤ st.2.1) ∧
    (ceParams.η₁ ≤ ρ ∧ ρ < ceParams.η₂ → st.2.1 ≤ (ceNextState st).2.1 ∧
      (ceNextState st).2.1 ≤ ceParams.γ₁ * st.2.1) ∧
    (ρ < ceParams.η₁ → ceParams.γ₁ * st.2.1 ≤ (ceNextState st).2.1 ∧
      (ceNextState st).2.1 ≤ ceParams.γ₂ * st.2.1) := by
  dsimp only [ceNextState]
  have hσ : 0 < st.2.1 := st.2.2
  set ρ := ceRhoOf st.1 (ceStep st)
  refine ⟨fun h2 ↦ ?_, fun h12 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
    exact ⟨by nlinarith [ceParams.hγ₃_le], le_rfl⟩
  · rw [ite_eq_right_iff.mpr (fun hge ↦ absurd hge (not_le.mpr h12.2)),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h12.1 hn)]
    exact ⟨le_rfl, by nlinarith [ceParams.hγ₁_gt]⟩
  · have hnot2 : ¬ ceParams.η₂ ≤ ρ := not_le.mpr (lt_of_lt_of_le h1 ceParams.hη₁_le)
    rw [ite_eq_right_iff.mpr (fun hge ↦ absurd hge hnot2),
      ite_eq_right_iff.mpr (fun hge ↦ absurd hge (not_le.mpr h1))]
    exact ⟨le_rfl, by nlinarith [ceParams.hγ₁_le]⟩

private noncomputable def ceMkRun (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    QRRun ceF ceH (linearModel ceF) cePsi ceParams :=
  let seq : ℕ → ℝ × {σ : ℝ // 0 < σ} := Nat.rec (0, ⟨σ₀, hσ₀⟩) (fun _ st ↦ ceNextState st)
  { x := fun k ↦ (seq k).1
    σ := fun k ↦ (seq k).2.1
    s := fun k ↦ ceStep (seq k)
    h_finite := fun _ ↦ EReal.coe_ne_top _
    h_finite_step := fun _ ↦ EReal.coe_ne_top _
    ψ_finite_step := fun _ ↦ EReal.coe_ne_top _
    σ_pos := fun k ↦ (seq k).2.2
    s_mem := fun k ↦ ceStep_mem (seq k)
    model_adeq := fun k ↦ by
      set xk := (seq k).1
      set sk := ceStep (seq k)
      have hlin : linearModel ceF sk xk = xk ^ 2 + 2 * xk * sk := by
        rw [linearModel_def, ceF_gradient]
        simp [ceF, mul_comm]
      have hpsi : (cePsi sk xk).toReal = ceHReal (xk + sk) := cePsi_toReal sk xk
      have hh : (ceH (xk + sk)).toReal = ceHReal (xk + sk) := ceH_toReal (xk + sk)
      rw [hlin, hpsi, hh]
      have hdiff : (ceF (xk + sk) + ceHReal (xk + sk)) -
          (xk ^ 2 + 2 * xk * sk + ceHReal (xk + sk)) = sk ^ 2 := by
        dsimp only [ceF]
        ring
      rw [hdiff, abs_of_nonneg (sq_nonneg sk), Real.norm_eq_abs, sq_abs]
      dsimp only [ceParams]
      linarith
    update_x := fun k ↦ rfl
    update_σ := fun k ↦ by
      simpa only [seq, ceRhoOf] using ceNextState_sigma (seq k) }

private lemma ce_qrModel_zero_two (s : ℝ) :
    qrModel (linearModel ceF) cePsi 2 0 s =
      (((1 / 20 : ℝ) * (s - 1) ^ 2 + (1 / 20 : ℝ) * (s - 1) ^ 4 - 1 / 10 : ℝ) : EReal) := by
  rw [qrModel_def, linearModel_def, ceF_gradient]
  simp only [ceF, cePsi, ceH, zero_add, mul_zero, inner_zero_left, add_zero, Real.norm_eq_abs,
    sq_abs]
  rw [← EReal.coe_add, ← EReal.coe_add]
  congr 1
  dsimp only [ceHReal]
  ring

private lemma ce_qrVal_zero_two :
    qrVal (linearModel ceF) cePsi 2 0 = ((-1 / 10 : ℝ) : EReal) := by
  rw [qrVal_def]
  apply le_antisymm
  · refine (iInf_le _ (1 : ℝ)).trans ?_
    rw [ce_qrModel_zero_two 1]
    norm_num
  · refine le_iInf fun s ↦ ?_
    rw [ce_qrModel_zero_two s, EReal.coe_le_coe_iff]
    have h1 : 0 ≤ (s - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (s - 1) ^ 4 := by positivity
    linarith

private lemma ce_qrArgmin_zero_two_eq (s : ℝ)
    (hs : s ∈ qrArgmin (linearModel ceF) cePsi 2 0) : s = 1 := by
  have heq := (mem_qrArgmin_iff.mp hs).2.2
  rw [ce_qrModel_zero_two s, ce_qrVal_zero_two, EReal.coe_eq_coe_iff] at heq
  have h1 : 0 ≤ (s - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (s - 1) ^ 4 := by positivity
  have hsq : (s - 1) ^ 2 = 0 := by nlinarith
  linarith [sq_eq_zero_iff.mp hsq]

private lemma ce_run2_step0 :
    let R := ceMkRun 2 (by norm_num)
    R.x 0 = 0 ∧ R.σ 0 = 2 ∧ R.s 0 = 1 ∧
      qrOptimMeasure ceF ceH (linearModel ceF) cePsi (R.σ 0) (R.x 0) = 1 / 10 ∧
      (linearModel ceF 0 (R.x 0) + (cePsi 0 (R.x 0)).toReal) -
        (linearModel ceF (R.s 0) (R.x 0) + (cePsi (R.s 0) (R.x 0)).toReal) = 11 / 10 ∧
      R.rho 0 = 1 / 11 ∧
      4 ≤ R.σ 1 := by
  let R := ceMkRun 2 (by norm_num)
  have hx0 : R.x 0 = 0 := rfl
  have hσ0 : R.σ 0 = 2 := rfl
  have hs0 : R.s 0 = 1 := ce_qrArgmin_zero_two_eq (R.s 0) (by simpa [hx0, hσ0] using R.s_mem 0)
  have hxi : qrOptimMeasure ceF ceH (linearModel ceF) cePsi (R.σ 0) (R.x 0) = 1 / 10 := by
    rw [qrOptimMeasure_def, hx0, hσ0, ce_qrVal_zero_two, ceH_toReal, EReal.toReal_coe]
    dsimp only [ceF, ceHReal]
    norm_num
  have hmod :
      (linearModel ceF 0 (R.x 0) + (cePsi 0 (R.x 0)).toReal) -
        (linearModel ceF (R.s 0) (R.x 0) + (cePsi (R.s 0) (R.x 0)).toReal) = 11 / 10 := by
    rw [hx0, hs0, linearModel_def, linearModel_def, ceF_gradient, cePsi_toReal, cePsi_toReal]
    simp only [mul_zero, inner_zero_left, add_zero, zero_add]
    dsimp only [ceF, ceHReal]
    norm_num
  have hrho : R.rho 0 = 1 / 11 := by
    rw [QRRun.rho_def, hmod, hx0, hs0, ceH_toReal, ceH_toReal]
    dsimp only [ceF, ceHReal]
    norm_num
  have hσ1 : 4 ≤ R.σ 1 := by
    have hlt1 : R.rho 0 < ceParams.η₁ := by
      rw [hrho]
      dsimp only [ceParams]
      norm_num
    have hupd := (R.update_σ 0).2.2 (by simpa [QRRun.rho_def] using hlt1)
    rw [hσ0] at hupd
    dsimp only [ceParams] at hupd
    linarith
  exact ⟨hx0, hσ0, hs0, hxi, hmod, hrho, hσ1⟩

end CounterexampleHelpers

/-- Counterexample to the literal inequalities `eq:qr-pg1-decrease-m`,
`eq:qr-pg1-decrease`, and Theorem 6.2 (`thm:sigmasucc`) with
$\sigma_{\mathrm{succ}}^{\mathrm{lit}} = \kappa_{\mathrm{m}} / (1 - \eta_2)$. -/
theorem thm_sigmasucc_literal_counterexample :
    ∃ (f : ℝ → ℝ) (h : ℝ → EReal) (ψ : ℝ → ℝ → EReal) (P : QRParams)
      (R : QRRun f h (linearModel f) ψ P),
      ProblemAssumption f h ∧
      ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0) ∧
      (∀ x : ℝ, IsProxBounded (fun s ↦ ψ s x)) ∧
      ¬ IsFirstOrderStationary f h (R.x 0) ∧
      sigmaSuccLiteral P ≤ R.σ 0 ∧
      qrOptimMeasure f h (linearModel f) ψ (R.σ 0) (R.x 0) <
        (1 / 2) * R.σ 0 * ‖R.s 0‖ ^ 2 ∧
      (linearModel f 0 (R.x 0) + (ψ 0 (R.x 0)).toReal) -
        (linearModel f (R.s 0) (R.x 0) + (ψ (R.s 0) (R.x 0)).toReal) <
        R.σ 0 * ‖R.s 0‖ ^ 2 ∧
      R.rho 0 < P.η₂ ∧
      R.σ 0 < R.σ 1 := by
  let R := ceMkRun 2 (by norm_num)
  obtain ⟨hx0, hσ0, hs0, hxi, hmod, hrho, hσ1⟩ := ce_run2_step0
  refine ⟨ceF, ceH, cePsi, ceParams, R, ce_prob_assumption, ce_model_assumption,
    ce_isProxBounded, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx0]
    exact ce_not_stationary_zero
  · rw [sigmaSuccLiteral_def, hσ0]
    dsimp only [ceParams]
    norm_num
  · rw [hxi, hσ0, hs0]
    norm_num
  · rw [hmod, hσ0, hs0]
    norm_num
  · rw [hrho]
    dsimp only [ceParams]
    norm_num
  · rw [hσ0]
    linarith

/-! ### Sharp repair of Theorem 6.2 (`thm:sigmasucc`) -/

section SigmaSuccRepaired

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sharp repair of Theorem 6.2 (`thm:sigmasucc`) assuming a nonzero step $s_k \neq 0$:
whenever $\sigma_k \ge \sigma_{\mathrm{succ}} = 2 \kappa_{\mathrm{m}} / (1 - \eta_2)$,
iteration $k$ is very successful ($\rho_k \ge \eta_2$) and $\sigma_{k+1} \le \sigma_k$. -/
theorem thm_sigmasucc_of_s_ne_zero {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) (k : ℕ) (hs : R.s k ≠ 0)
    (hσ : sigmaSucc P ≤ R.σ k) :
    P.η₂ ≤ R.rho k ∧ R.σ (k + 1) ≤ R.σ k := by
  have hdec := (qr_decrease_repaired (hm.ψ_zero (R.x k)) (R.h_finite k) (R.s_mem k)).2.2.2
  set Δm : ℝ := linearModel f 0 (R.x k) + (ψ 0 (R.x k)).toReal -
    (linearModel f (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
  set Δf : ℝ := f (R.x k) + (h (R.x k)).toReal -
    (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)
  have hsn_pos : 0 < ‖R.s k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hΔm_pos : 0 < Δm := lt_of_lt_of_le (by positivity [R.σ_pos k]) hdec
  have hadeq : Δm - Δf ≤ P.κm * ‖R.s k‖ ^ 2 := by
    have hdiff : Δm - Δf =
        (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal) -
          (linearModel f (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) := by
      dsimp only [Δm, Δf]
      rw [hm.φ_zero (R.x k), hm.ψ_zero (R.x k)]
      ring
    rw [hdiff]
    exact (le_abs_self _).trans (R.model_adeq k)
  have h1m : 0 < 1 - P.η₂ := sub_pos.mpr P.hη₂_lt
  rw [sigmaSucc_def, div_le_iff₀ h1m] at hσ
  have hbound : Δm - Δf ≤ (1 - P.η₂) * Δm := by
    calc Δm - Δf ≤ P.κm * ‖R.s k‖ ^ 2 := hadeq
      _ = (1 / 2) * (2 * P.κm) * ‖R.s k‖ ^ 2 := by ring
      _ ≤ (1 / 2) * (R.σ k * (1 - P.η₂)) * ‖R.s k‖ ^ 2 := by
          have : 0 ≤ (1 / 2 : ℝ) * ‖R.s k‖ ^ 2 := by positivity
          nlinarith
      _ = (1 - P.η₂) * ((1 / 2) * R.σ k * ‖R.s k‖ ^ 2) := by ring
      _ ≤ (1 - P.η₂) * Δm := mul_le_mul_of_nonneg_left hdec h1m.le
  have hrho : P.η₂ ≤ R.rho k := by
    rw [QRRun.rho_def]
    change P.η₂ ≤ Δf / Δm
    rw [le_div_iff₀ hΔm_pos]
    linarith
  have hσ_le : R.σ (k + 1) ≤ R.σ k := ((R.update_σ k).1 (by simpa [QRRun.rho_def] using hrho)).2
  exact ⟨hrho, hσ_le⟩

/-- Sharp repair of Theorem 6.2 (`thm:sigmasucc`): if $x_k$ is not first-order stationary and
$\sigma_k \ge \sigma_{\mathrm{succ}} = 2 \kappa_{\mathrm{m}} / (1 - \eta_2)$, then iteration $k$
is very successful ($\rho_k \ge \eta_2$) and $\sigma_{k+1} \le \sigma_k$. -/
theorem thm_sigmasucc_repaired {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) (k : ℕ) (hf : ContDiffAt ℝ 1 f (R.x k))
    (hns : ¬ IsFirstOrderStationary f h (R.x k)) (hσ : sigmaSucc P ≤ R.σ k) :
    P.η₂ ≤ R.rho k ∧ R.σ (k + 1) ≤ R.σ k := by
  have hs : R.s k ≠ 0 := by
    intro h0
    have hmem0 : (0 : E) ∈ qrArgmin (linearModel f) ψ (R.σ k) (R.x k) := h0 ▸ R.s_mem k
    exact hns (qr_zero_mem_argmin_imp_stationary hmem0 hf (hm.subdiff_ψ_zero (R.x k)))
  exact thm_sigmasucc_of_s_ne_zero hm R k hs hσ

end SigmaSuccRepaired

/-! ### Counterexample and sharp repair for `eq:sigmamax` -/

/-- Counterexample to the literal formula
$\sigma_k \le \min(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$ in `eq:sigmamax`
(`quadratic-reg.tex:164`), exhibiting violations both at $k = 0$ (when
$\sigma_0 > \gamma_2 \sigma_{\mathrm{succ}}$) and at $k = 1$ (when
$\sigma_0 < \gamma_2 \sigma_{\mathrm{succ}}$). -/
theorem eq_sigmamax_literal_counterexample :
    ∃ (f : ℝ → ℝ) (h : ℝ → EReal) (ψ : ℝ → ℝ → EReal) (P : QRParams)
      (R₁ R₂ : QRRun f h (linearModel f) ψ P),
      ProblemAssumption f h ∧
      ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0) ∧
      (∀ x : ℝ, IsProxBounded (fun s ↦ ψ s x)) ∧
      min (R₁.σ 0) (P.γ₂ * sigmaSucc P) < R₁.σ 0 ∧
      R₂.σ 0 < P.γ₂ * sigmaSucc P ∧
      min (R₂.σ 0) (P.γ₂ * sigmaSucc P) < R₂.σ 1 := by
  let R₁ := ceMkRun 20 (by norm_num)
  let R₂ := ceMkRun 2 (by norm_num)
  have hγσ : ceParams.γ₂ * sigmaSucc ceParams = 12 := by
    rw [sigmaSucc_def]
    dsimp only [ceParams]
    norm_num
  have hR₁0 : R₁.σ 0 = 20 := rfl
  obtain ⟨_, hR₂0, _, _, _, _, hR₂σ1⟩ := ce_run2_step0
  refine ⟨ceF, ceH, cePsi, ceParams, R₁, R₂, ce_prob_assumption, ce_model_assumption,
    ce_isProxBounded, ?_, ?_, ?_⟩
  · rw [hR₁0, hγσ]
    norm_num
  · rw [hR₂0, hγσ]
    norm_num
  · rw [hR₂0, hγσ]
    have hmin : min (2 : ℝ) 12 = 2 := by norm_num
    linarith

section SigmaMaxAndFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma qr_sigma_next_le_gamma2 {f : E → ℝ} {h : E → EReal} {φ : E → E → ℝ}
    {ψ : E → E → EReal} {P : QRParams} (R : QRRun f h φ ψ P) (k : ℕ) :
    R.σ (k + 1) ≤ P.γ₂ * R.σ k := by
  have hσk : 0 < R.σ k := R.σ_pos k
  have hγ₂_gt : 1 < P.γ₂ := lt_of_lt_of_le P.hγ₁_gt P.hγ₁_le
  by_cases h2 : P.η₂ ≤ R.rho k
  · have hle := ((R.update_σ k).1 (by simpa [QRRun.rho_def] using h2)).2
    nlinarith
  · push Not at h2
    by_cases h1 : P.η₁ ≤ R.rho k
    · have hle := ((R.update_σ k).2.1 ⟨by simpa [QRRun.rho_def] using h1,
        by simpa [QRRun.rho_def] using h2⟩).2
      nlinarith [P.hγ₁_le]
    · push Not at h1
      exact ((R.update_σ k).2.2 (by simpa [QRRun.rho_def] using h1)).2

/-- Sharp repair of `eq:sigmamax` over a finite horizon where steps are nonzero:
$\sigma_k \le \sigma_{\max} = \max(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$ for all $k \le N$. -/
theorem sigma_le_sigmaMax_repaired {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) {N : ℕ} (hs : ∀ j < N, R.s j ≠ 0) :
    ∀ k ≤ N, R.σ k ≤ sigmaMax P (R.σ 0) := by
  intro k hk
  induction k with
  | zero =>
    rw [sigmaMax_def]
    exact le_max_left _ _
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    have ihm : R.σ m ≤ sigmaMax P (R.σ 0) := ih (le_of_lt hm_lt)
    by_cases hge : sigmaSucc P ≤ R.σ m
    · exact ((thm_sigmasucc_of_s_ne_zero hm R m (hs m hm_lt) hge).2).trans ihm
    · push Not at hge
      have hstep : R.σ (m + 1) ≤ P.γ₂ * R.σ m := qr_sigma_next_le_gamma2 R m
      have hγ₂_pos : 0 < P.γ₂ := lt_trans zero_lt_one (lt_of_lt_of_le P.hγ₁_gt P.hγ₁_le)
      calc R.σ (m + 1) ≤ P.γ₂ * R.σ m := hstep
        _ ≤ P.γ₂ * sigmaSucc P := mul_le_mul_of_nonneg_left hge.le hγ₂_pos.le
        _ ≤ sigmaMax P (R.σ 0) := by rw [sigmaMax_def]; exact le_max_right _ _

/-- Global form of `sigma_le_sigmaMax_repaired`: if no iterate is first-order stationary, then
$\sigma_k \le \sigma_{\max}$ for all $k \in \mathbb{N}$. -/
theorem sigma_le_sigmaMax_of_not_stationary {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (hf : ContDiff ℝ 1 f) (R : QRRun f h (linearModel f) ψ P)
    (hns : ∀ k, ¬ IsFirstOrderStationary f h (R.x k)) :
    ∀ k, R.σ k ≤ sigmaMax P (R.σ 0) := by
  intro k
  refine sigma_le_sigmaMax_repaired hm R (N := k) (fun j _ ↦ ?_) k le_rfl
  intro h0
  have hmem0 : (0 : E) ∈ qrArgmin (linearModel f) ψ (R.σ j) (R.x j) := h0 ▸ R.s_mem j
  exact hns j (qr_zero_mem_argmin_imp_stationary hmem0 hf.contDiffAt (hm.subdiff_ψ_zero (R.x j)))

/-! ### Theorem 6.3: Finitely many successful iterations -/

/-- Theorem 6.3 (`thm:qr-finite`): if Algorithm 6.1 generates only finitely many successful
iterations, then $x_k$ is eventually constant at a first-order stationary point. -/
theorem thm_qr_finite {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (hf : ContDiff ℝ 1 f) (R : QRRun f h (linearModel f) ψ P)
    (hFin : R.succSet.Finite) :
    ∃ k₀ : ℕ, (∀ k ≥ k₀, R.x k = R.x k₀) ∧ IsFirstOrderStationary f h (R.x k₀) := by
  obtain ⟨M, hM⟩ := hFin.bddAbove
  let k₀ : ℕ := M + 1
  have hunsucc : ∀ k ≥ k₀, R.rho k < P.η₁ := by
    intro k hk
    by_contra hge
    push Not at hge
    have hle : k ≤ M := hM (QRRun.mem_succSet_iff.mpr hge)
    omega
  have hx_const : ∀ k ≥ k₀, R.x k = R.x k₀ := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => simp
    | succ m ih =>
      have hlt : R.rho (k₀ + m) < P.η₁ := hunsucc (k₀ + m) (Nat.le_add_right k₀ m)
      have hupd := R.update_x (k₀ + m)
      dsimp only at hupd
      have hnot : ¬ P.η₁ ≤ R.rho (k₀ + m) := not_le.mpr hlt
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, hupd,
        ite_eq_right_iff.mpr (fun hge ↦ absurd hge (by simpa [QRRun.rho_def] using hnot))]
      exact ih (Nat.le_add_right k₀ m)
  refine ⟨k₀, hx_const, ?_⟩
  by_contra hns
  have hσ_grow : ∀ n : ℕ, P.γ₁ ^ n * R.σ k₀ ≤ R.σ (k₀ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hlt : R.rho (k₀ + m) < P.η₁ := hunsucc (k₀ + m) (Nat.le_add_right k₀ m)
      have hstep := ((R.update_σ (k₀ + m)).2.2 (by simpa [QRRun.rho_def] using hlt)).1
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega]
      calc P.γ₁ ^ (m + 1) * R.σ k₀ = P.γ₁ * (P.γ₁ ^ m * R.σ k₀) := by ring
        _ ≤ P.γ₁ * R.σ (k₀ + m) := mul_le_mul_of_nonneg_left ih (by linarith [P.hγ₁_gt])
        _ ≤ R.σ (k₀ + m + 1) := hstep
  have hpow : Tendsto (fun n : ℕ ↦ P.γ₁ ^ n * R.σ k₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt P.hγ₁_gt).atTop_mul_const (R.σ_pos k₀)
  obtain ⟨n, hn⟩ := (hpow.eventually (Filter.eventually_ge_atTop (sigmaSucc P))).exists
  have hσ_ge : sigmaSucc P ≤ R.σ (k₀ + n) := le_trans hn (hσ_grow n)
  have hx_eq : R.x (k₀ + n) = R.x k₀ := hx_const (k₀ + n) (Nat.le_add_right k₀ n)
  have hns_n : ¬ IsFirstOrderStationary f h (R.x (k₀ + n)) := by rwa [hx_eq]
  have hrho_ge : P.η₂ ≤ R.rho (k₀ + n) :=
    (thm_sigmasucc_repaired hm R (k₀ + n) hf.contDiffAt hns_n hσ_ge).1
  have hlt_n : R.rho (k₀ + n) < P.η₁ := hunsucc (k₀ + n) (Nat.le_add_right k₀ n)
  linarith [P.hη₁_le]

end SigmaMaxAndFinite

/-! ### Theorem 6.4: Worst-case $O(\varepsilon^{-2})$ iteration complexity -/

section QRComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Stationarity measure $\xi(\sigma_{\max}; x_k)^{1/2}$ for Algorithm 6.1
(`quadratic-reg.tex:184`). -/
@[nolint defsWithUnderscore]
noncomputable def qrCritMeasure {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (R : QRRun f h (linearModel f) ψ P) (k : ℕ) : ℝ :=
  Real.sqrt (qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k))

theorem qrCritMeasure_def {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (R : QRRun f h (linearModel f) ψ P) (k : ℕ) :
    qrCritMeasure R k =
      Real.sqrt (qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k)) := by rfl

private lemma qr_sum_range_sub (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u k - u (k + 1)) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma qr_sum_range_succ_sub (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u (k + 1) - u k) = u N - u 0 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma qr_step_ne_zero_of_sigma_le_and_crit_pos {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) {k : ℕ}
    (hσk : R.σ k ≤ sigmaMax P (R.σ 0)) (hpos : 0 < qrCritMeasure R k) :
    R.s k ≠ 0 := by
  intro hsk
  have hmem0 : (0 : E) ∈ qrArgmin (linearModel f) ψ (R.σ k) (R.x k) := hsk ▸ R.s_mem k
  have hval0 : qrVal (linearModel f) ψ (R.σ k) (R.x k) =
      (f (R.x k) : EReal) + h (R.x k) := by
    have heq := (mem_qrArgmin_iff.mp hmem0).2.2
    rw [← heq, qrModel_def, linearModel_def, hm.ψ_zero (R.x k)]
    simp
  have hle1 : (f (R.x k) : EReal) + h (R.x k) ≤
      qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) := by
    rw [← hval0]
    exact qrVal_mono_sigma (linearModel f) ψ hσk (R.x k)
  have hle2 : qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) ≤
      (f (R.x k) : EReal) + h (R.x k) := by
    rw [qrVal_def]
    refine (iInf_le _ (0 : E)).trans ?_
    rw [qrModel_def, linearModel_def, hm.ψ_zero (R.x k)]
    simp
  have hval_max : qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) =
      (f (R.x k) : EReal) + h (R.x k) := le_antisymm hle2 hle1
  have hh_bot : h (R.x k) ≠ ⊥ := by
    rw [← hm.ψ_zero (R.x k)]
    exact (hm.ψ_proper (R.x k)).ne_bot 0
  have hval_toReal : (qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k)).toReal =
      f (R.x k) + (h (R.x k)).toReal := by
    have h1 : qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) =
        ((f (R.x k) + (h (R.x k)).toReal : ℝ) : EReal) := by
      rw [hval_max, EReal.coe_add, EReal.coe_toReal (R.h_finite k) hh_bot]
    rw [h1, EReal.toReal_coe]
  have hxi0 : qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) = 0 := by
    rw [qrOptimMeasure_def, hval_toReal]
    ring
  have hcrit0 : qrCritMeasure R k = 0 := by
    rw [qrCritMeasure_def, hxi0, Real.sqrt_zero]
  linarith

private lemma qr_sigma_le_and_step_ne_zero_of_crit_pos {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) {N : ℕ}
    (hpos : ∀ j < N, 0 < qrCritMeasure R j) :
    (∀ k ≤ N, R.σ k ≤ sigmaMax P (R.σ 0)) ∧ (∀ j < N, R.s j ≠ 0) := by
  have hmain : ∀ k ≤ N, R.σ k ≤ sigmaMax P (R.σ 0) ∧ (k < N → R.s k ≠ 0) := by
    intro k hk
    induction k with
    | zero =>
      have hσ0 : R.σ 0 ≤ sigmaMax P (R.σ 0) := by
        rw [sigmaMax_def]
        exact le_max_left _ _
      exact ⟨hσ0, fun h0N ↦
        qr_step_ne_zero_of_sigma_le_and_crit_pos hm R hσ0 (hpos 0 h0N)⟩
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hk
      obtain ⟨ihσ, ihs⟩ := ih (le_of_lt hm_lt)
      have hsm : R.s m ≠ 0 := ihs hm_lt
      have hσ_succ : R.σ (m + 1) ≤ sigmaMax P (R.σ 0) := by
        by_cases hge : sigmaSucc P ≤ R.σ m
        · exact ((thm_sigmasucc_of_s_ne_zero hm R m hsm hge).2).trans ihσ
        · push Not at hge
          have hstep : R.σ (m + 1) ≤ P.γ₂ * R.σ m := qr_sigma_next_le_gamma2 R m
          have hγ₂_pos : 0 < P.γ₂ := lt_trans zero_lt_one (lt_of_lt_of_le P.hγ₁_gt P.hγ₁_le)
          calc R.σ (m + 1) ≤ P.γ₂ * R.σ m := hstep
            _ ≤ P.γ₂ * sigmaSucc P := mul_le_mul_of_nonneg_left hge.le hγ₂_pos.le
            _ ≤ sigmaMax P (R.σ 0) := by rw [sigmaMax_def]; exact le_max_right _ _
      exact ⟨hσ_succ, fun hm1N ↦
        qr_step_ne_zero_of_sigma_le_and_crit_pos hm R hσ_succ (hpos (m + 1) hm1N)⟩
  exact ⟨fun k hk ↦ (hmain k hk).1, fun j hj ↦ (hmain j (le_of_lt hj)).2 hj⟩

private lemma qr_obj_step_nonneg {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal}
    {P : QRParams} (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) (k : ℕ) :
    0 ≤ (f (R.x k) + (h (R.x k)).toReal) - (f (R.x (k + 1)) + (h (R.x (k + 1))).toReal) := by
  by_cases hsucc : k ∈ R.succSet
  · have hρ : P.η₁ ≤ R.rho k := QRRun.mem_succSet_iff.mp hsucc
    have hx1 : R.x (k + 1) = R.x k + R.s k := by
      have hupd := R.update_x k
      dsimp only at hupd
      rw [hupd, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simpa [QRRun.rho_def] using hρ) hn)]
    rw [hx1]
    set Δm : ℝ := linearModel f 0 (R.x k) + (ψ 0 (R.x k)).toReal -
      (linearModel f (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
    have hdec := (qr_decrease_repaired (hm.ψ_zero (R.x k)) (R.h_finite k) (R.s_mem k)).2.2.2
    have hΔm_nonneg : 0 ≤ Δm := le_trans (by positivity [R.σ_pos k]) hdec
    have hΔm_pos : 0 < Δm := by
      rcases lt_or_eq_of_le hΔm_nonneg with hlt | heq
      · exact hlt
      · exfalso
        rw [QRRun.rho_def] at hρ
        change P.η₁ ≤ _ / Δm at hρ
        rw [← heq, div_zero] at hρ
        linarith [P.hη₁_pos]
    rw [QRRun.rho_def] at hρ
    change P.η₁ ≤ _ / Δm at hρ
    have hmul : P.η₁ * Δm ≤
        (f (R.x k) + (h (R.x k)).toReal) - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal) :=
      (le_div_iff₀ hΔm_pos).mp hρ
    exact le_trans (mul_nonneg P.hη₁_pos.le hΔm_pos.le) hmul
  · have hlt : R.rho k < P.η₁ := not_le.mp (fun hge ↦ hsucc (QRRun.mem_succSet_iff.mpr hge))
    have hx1 : R.x (k + 1) = R.x k := by
      have hupd := R.update_x k
      dsimp only at hupd
      rw [hupd, ite_eq_right_iff.mpr (fun hge ↦ absurd hge
        (not_le.mpr (by simpa [QRRun.rho_def] using hlt)))]
    rw [hx1, sub_self]

/-- Explicit bound on the number of successful iterations before reaching tolerance $\varepsilon$
(`quadratic-reg.tex:191-201`). -/
theorem qr_succ_card_le {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) [DecidablePred (· ∈ R.succSet)] {low ε : ℝ}
    (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal) (hε : 0 < ε)
    {N : ℕ} (hN : ∀ j < N, ε < qrCritMeasure R j) :
    (((Finset.range N).filter (· ∈ R.succSet)).card : ℝ) ≤
      (f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * ε ^ 2) := by
  have hpos : ∀ j < N, 0 < qrCritMeasure R j := fun j hj ↦ lt_trans hε (hN j hj)
  have hσ_le := (qr_sigma_le_and_step_ne_zero_of_crit_pos hm R hpos).1
  let obj : ℕ → ℝ := fun k ↦ f (R.x k) + (h (R.x k)).toReal
  have hsucc_dec : ∀ k ∈ (Finset.range N).filter (· ∈ R.succSet),
      P.η₁ * ε ^ 2 ≤ obj k - obj (k + 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkN, hkS⟩ := hk
    have hρ : P.η₁ ≤ R.rho k := QRRun.mem_succSet_iff.mp hkS
    have hx1 : R.x (k + 1) = R.x k + R.s k := by
      have hupd := R.update_x k
      dsimp only at hupd
      rw [hupd, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simpa [QRRun.rho_def] using hρ) hn)]
    have hσk_le : R.σ k ≤ sigmaMax P (R.σ 0) := hσ_le k (le_of_lt hkN)
    have hbot₁ : qrVal (linearModel f) ψ (R.σ k) (R.x k) ≠ ⊥ :=
      (mem_qrArgmin_iff.mp (R.s_mem k)).1
    have htop₂ : qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) ≠ ⊤ := by
      intro htop
      have hle : qrVal (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) ≤
          (f (R.x k) : EReal) + h (R.x k) := by
        rw [qrVal_def]
        refine (iInf_le _ (0 : E)).trans ?_
        rw [qrModel_def, linearModel_def, hm.ψ_zero (R.x k)]
        simp
      rw [htop] at hle
      have hh_bot : h (R.x k) ≠ ⊥ := by
        rw [← hm.ψ_zero (R.x k)]
        exact (hm.ψ_proper (R.x k)).ne_bot 0
      rw [← EReal.coe_toReal (R.h_finite k) hh_bot, ← EReal.coe_add] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    have hxi_anti :
        qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) ≤
          qrOptimMeasure f h (linearModel f) ψ (R.σ k) (R.x k) :=
      qrOptimMeasure_antitone_sigma f h (linearModel f) ψ hσk_le (R.x k) hbot₁ htop₂
    have hcrit_gt : ε < Real.sqrt (qrOptimMeasure f h (linearModel f) ψ
        (sigmaMax P (R.σ 0)) (R.x k)) := by
      simpa [qrCritMeasure_def] using hN k hkN
    have hε2_lt : ε ^ 2 < qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) := by
      have hsq : ε ^ 2 < (Real.sqrt (qrOptimMeasure f h (linearModel f) ψ
          (sigmaMax P (R.σ 0)) (R.x k))) ^ 2 := by
        nlinarith [Real.sqrt_nonneg
          (qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k))]
      have hnonneg : 0 ≤ qrOptimMeasure f h (linearModel f) ψ (sigmaMax P (R.σ 0)) (R.x k) := by
        by_contra hlt
        push Not at hlt
        rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hcrit_gt
        linarith
      rwa [Real.sq_sqrt hnonneg] at hsq
    have hdec := qr_decrease_repaired (hm.ψ_zero (R.x k)) (R.h_finite k) (R.s_mem k)
    set Δm : ℝ := linearModel f 0 (R.x k) + (ψ 0 (R.x k)).toReal -
      (linearModel f (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)
    have hΔm_ge : ε ^ 2 ≤ Δm := by
      have hquad : 0 ≤ (1 / 2) * R.σ k * ‖R.s k‖ ^ 2 := by positivity [R.σ_pos k]
      have hid := hdec.2.2.1
      dsimp only [Δm]
      linarith
    have hΔm_pos : 0 < Δm := lt_of_lt_of_le (sq_pos_of_pos hε) hΔm_ge
    rw [QRRun.rho_def] at hρ
    change P.η₁ ≤ (obj k - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)) / Δm at hρ
    have hmul := (le_div_iff₀ hΔm_pos).mp hρ
    dsimp only [obj]
    rw [hx1]
    calc P.η₁ * ε ^ 2 ≤ P.η₁ * Δm := mul_le_mul_of_nonneg_left hΔm_ge P.hη₁_pos.le
      _ ≤ obj k - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal) := hmul
  have hsum_le :
      (((Finset.range N).filter (· ∈ R.succSet)).card : ℝ) * (P.η₁ * ε ^ 2) ≤ obj 0 - low := by
    calc (((Finset.range N).filter (· ∈ R.succSet)).card : ℝ) * (P.η₁ * ε ^ 2)
        = ∑ _k ∈ (Finset.range N).filter (· ∈ R.succSet), (P.η₁ * ε ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Finset.range N).filter (· ∈ R.succSet), (obj k - obj (k + 1)) :=
            Finset.sum_le_sum hsucc_dec
      _ ≤ ∑ k ∈ Finset.range N, (obj k - obj (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun k _ _ ↦ qr_obj_step_nonneg hm R k
      _ = obj 0 - obj N := qr_sum_range_sub obj N
      _ ≤ obj 0 - low := by linarith [hLow N]
  have hden_pos : 0 < P.η₁ * ε ^ 2 := mul_pos P.hη₁_pos (sq_pos_of_pos hε)
  exact (le_div_iff₀ hden_pos).mpr hsum_le

/-- Existence of a finite stopping iteration reaching
$\xi(\sigma_{\max}; x_k)^{1/2} \le \varepsilon$ for every $\varepsilon > 0$. -/
theorem exists_qr_stopping_iter {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) (hInf : R.succSet.Infinite)
    {low : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, qrCritMeasure R k ≤ ε := by
  classical
  by_contra hno
  push Not at hno
  let B : ℝ := (f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * ε ^ 2)
  let M : ℕ := Nat.ceil B + 1
  obtain ⟨A, hA_sub, hA_card⟩ := hInf.exists_subset_card_eq M
  let N : ℕ := A.sup id + 1
  have hsub : A ⊆ (Finset.range N).filter (· ∈ R.succSet) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hA_sub hk⟩
    have hle : k ≤ A.sup id := Finset.le_sup (f := id) hk
    omega
  have hcard_ge : (M : ℝ) ≤ (((Finset.range N).filter (· ∈ R.succSet)).card : ℝ) := by
    have hnat : M ≤ ((Finset.range N).filter (· ∈ R.succSet)).card := by
      rw [← hA_card]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hcard_le : (((Finset.range N).filter (· ∈ R.succSet)).card : ℝ) ≤ B :=
    qr_succ_card_le hm R hLow hε (fun j _ ↦ hno j)
  have hM_gt : B < (M : ℝ) := by
    dsimp only [M]
    push_cast
    linarith [Nat.le_ceil B]
  linarith

/-- Explicit bound on the number of unsuccessful iterations before reaching tolerance $\varepsilon$
(`quadratic-reg.tex:224-240`). -/
theorem qr_unsucc_card_le {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) [DecidablePred (· ∈ R.succSet)] {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : ∀ j < N, ε < qrCritMeasure R j) :
    let S := (Finset.range N).filter (· ∈ R.succSet)
    let U := (Finset.range N).filter (· ∉ R.succSet)
    (U.card : ℝ) ≤
      Real.log (sigmaMax P (R.σ 0) / R.σ 0) / Real.log P.γ₁ +
        (S.card : ℝ) * (|Real.log P.γ₃| / Real.log P.γ₁) := by
  dsimp only
  set S := (Finset.range N).filter (· ∈ R.succSet)
  set U := (Finset.range N).filter (· ∉ R.succSet)
  have hpos : ∀ j < N, 0 < qrCritMeasure R j := fun j hj ↦ lt_trans hε (hN j hj)
  have hσN : R.σ N ≤ sigmaMax P (R.σ 0) :=
    (qr_sigma_le_and_step_ne_zero_of_crit_pos hm R hpos).1 N le_rfl
  have hlogγ₁_pos : 0 < Real.log P.γ₁ := Real.log_pos P.hγ₁_gt
  have hlogγ₃_nonpos : Real.log P.γ₃ ≤ 0 := Real.log_nonpos P.hγ₃_pos.le P.hγ₃_le
  have habs_γ₃ : |Real.log P.γ₃| = -Real.log P.γ₃ := abs_of_nonpos hlogγ₃_nonpos
  have htel :
      ∑ k ∈ Finset.range N, (Real.log (R.σ (k + 1)) - Real.log (R.σ k)) =
        Real.log (R.σ N) - Real.log (R.σ 0) :=
    qr_sum_range_succ_sub (fun k ↦ Real.log (R.σ k)) N
  have hsplit :
      ∑ k ∈ Finset.range N, (Real.log (R.σ (k + 1)) - Real.log (R.σ k)) =
        (∑ k ∈ S, (Real.log (R.σ (k + 1)) - Real.log (R.σ k))) +
          (∑ k ∈ U, (Real.log (R.σ (k + 1)) - Real.log (R.σ k))) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ∈ R.succSet) _
  have hS_bound :
      (S.card : ℝ) * (-|Real.log P.γ₃|) ≤
        ∑ k ∈ S, (Real.log (R.σ (k + 1)) - Real.log (R.σ k)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    have hρ : P.η₁ ≤ R.rho k := QRRun.mem_succSet_iff.mp hk.2
    have hσ_ge : P.γ₃ * R.σ k ≤ R.σ (k + 1) := by
      by_cases h2 : P.η₂ ≤ R.rho k
      · exact ((R.update_σ k).1 (by simpa [QRRun.rho_def] using h2)).1
      · push Not at h2
        have h1 := ((R.update_σ k).2.1 ⟨by simpa [QRRun.rho_def] using hρ,
          by simpa [QRRun.rho_def] using h2⟩).1
        have hmul : P.γ₃ * R.σ k ≤ 1 * R.σ k :=
          mul_le_mul_of_nonneg_right P.hγ₃_le (R.σ_pos k).le
        linarith
    have hlog_le : Real.log (P.γ₃ * R.σ k) ≤ Real.log (R.σ (k + 1)) :=
      Real.log_le_log (mul_pos P.hγ₃_pos (R.σ_pos k)) hσ_ge
    rw [Real.log_mul P.hγ₃_pos.ne' (R.σ_pos k).ne'] at hlog_le
    rw [habs_γ₃]
    linarith
  have hU_bound :
      (U.card : ℝ) * Real.log P.γ₁ ≤
        ∑ k ∈ U, (Real.log (R.σ (k + 1)) - Real.log (R.σ k)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    have hlt : R.rho k < P.η₁ := not_le.mp (fun hge ↦ hk.2 (QRRun.mem_succSet_iff.mpr hge))
    have hσ_ge : P.γ₁ * R.σ k ≤ R.σ (k + 1) :=
      ((R.update_σ k).2.2 (by simpa [QRRun.rho_def] using hlt)).1
    have hγ₁_pos : 0 < P.γ₁ := lt_trans zero_lt_one P.hγ₁_gt
    have hlog_le : Real.log (P.γ₁ * R.σ k) ≤ Real.log (R.σ (k + 1)) :=
      Real.log_le_log (mul_pos hγ₁_pos (R.σ_pos k)) hσ_ge
    rw [Real.log_mul hγ₁_pos.ne' (R.σ_pos k).ne'] at hlog_le
    linarith
  have htop_le :
      Real.log (R.σ N) - Real.log (R.σ 0) ≤ Real.log (sigmaMax P (R.σ 0) / R.σ 0) := by
    rw [Real.log_div (sigmaMax_pos P (R.σ_pos 0)).ne' (R.σ_pos 0).ne']
    have hlog_le : Real.log (R.σ N) ≤ Real.log (sigmaMax P (R.σ 0)) :=
      Real.log_le_log (R.σ_pos N) hσN
    linarith
  have hineq :
      (U.card : ℝ) * Real.log P.γ₁ ≤
        Real.log (sigmaMax P (R.σ 0) / R.σ 0) + (S.card : ℝ) * |Real.log P.γ₃| := by
    linarith [htel, hsplit, hS_bound, hU_bound, htop_le]
  have hdiv := (le_div_iff₀ hlogγ₁_pos).mpr hineq
  calc (U.card : ℝ)
      ≤ (Real.log (sigmaMax P (R.σ 0) / R.σ 0) + (S.card : ℝ) * |Real.log P.γ₃|) /
          Real.log P.γ₁ := hdiv
    _ = Real.log (sigmaMax P (R.σ 0) / R.σ 0) / Real.log P.γ₁ +
          (S.card : ℝ) * (|Real.log P.γ₃| / Real.log P.γ₁) := by
        ring

/-- Theorem 6.4 (`thm:qr-complexity-bound`): worst-case $O(\varepsilon^{-2})$ iteration
complexity for successful, unsuccessful, and total iterations of Algorithm 6.1 for all
$\varepsilon \in (0, 1)$. -/
theorem thm_qr_complexity_bound {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {P : QRParams}
    (hm : ModelAssumptionAll f h (linearModel f) ψ (fun _ ↦ 0))
    (R : QRRun f h (linearModel f) ψ P) [DecidablePred (· ∈ R.succSet)]
    (hInf : R.succSet.Infinite)
    {low : ℝ} (hLow : ∀ k, low ≤ f (R.x k) + (h (R.x k)).toReal) :
    ∃ C_S C_U C_tot : ℝ, 0 < C_S ∧ 0 < C_U ∧ 0 < C_tot ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∃ kε : ℕ, qrCritMeasure R kε ≤ ε ∧ (∀ j < kε, ε < qrCritMeasure R j) ∧
          let Sε := (Finset.range kε).filter (· ∈ R.succSet)
          let Uε := (Finset.range kε).filter (· ∉ R.succSet)
          (Sε.card : ℝ) ≤ C_S / ε ^ 2 ∧
          (Uε.card : ℝ) ≤ C_U / ε ^ 2 ∧
          ((Sε.card + Uε.card : ℕ) : ℝ) ≤ C_tot / ε ^ 2 := by
  classical
  let A_S : ℝ := (f (R.x 0) + (h (R.x 0)).toReal - low) / P.η₁
  let C_S : ℝ := max 1 A_S
  let A_U : ℝ := Real.log (sigmaMax P (R.σ 0) / R.σ 0) / Real.log P.γ₁
  let B_U : ℝ := |Real.log P.γ₃| / Real.log P.γ₁
  let C_U : ℝ := max 1 (A_U + C_S * B_U)
  let C_tot : ℝ := C_S + C_U
  have hCS_pos : 0 < C_S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCU_pos : 0 < C_U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCtot_pos : 0 < C_tot := add_pos hCS_pos hCU_pos
  have hlogγ₁_pos : 0 < Real.log P.γ₁ := Real.log_pos P.hγ₁_gt
  have hAU_nonneg : 0 ≤ A_U := by
    have hge1 : 1 ≤ sigmaMax P (R.σ 0) / R.σ 0 := by
      rw [one_le_div (R.σ_pos 0), sigmaMax_def]
      exact le_max_left _ _
    exact div_nonneg (Real.log_nonneg hge1) hlogγ₁_pos.le
  have hBU_nonneg : 0 ≤ B_U := div_nonneg (abs_nonneg _) hlogγ₁_pos.le
  refine ⟨C_S, C_U, C_tot, hCS_pos, hCU_pos, hCtot_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2
  have hex := exists_qr_stopping_iter hm R hInf hLow hε_pos
  let kε : ℕ := Nat.find hex
  have hkε_le : qrCritMeasure R kε ≤ ε := Nat.find_spec hex
  have hkε_min : ∀ j < kε, ε < qrCritMeasure R j := fun j hj ↦ not_le.mp (Nat.find_min hex hj)
  refine ⟨kε, hkε_le, hkε_min, ?_⟩
  dsimp only
  set Sε := (Finset.range kε).filter (· ∈ R.succSet)
  set Uε := (Finset.range kε).filter (· ∉ R.succSet)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have hS_le : (Sε.card : ℝ) ≤ C_S / ε ^ 2 := by
    have h1 := qr_succ_card_le hm R hLow hε_pos hkε_min
    have h2 : (f (R.x 0) + (h (R.x 0)).toReal - low) / (P.η₁ * ε ^ 2) = A_S / ε ^ 2 := by
      dsimp only [A_S]
      rw [div_div]
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hε2_pos.le)
  have hU_le : (Uε.card : ℝ) ≤ C_U / ε ^ 2 := by
    have h1 := qr_unsucc_card_le hm R hε_pos hkε_min
    dsimp only at h1
    have hAU_le : A_U ≤ A_U / ε ^ 2 := by
      rw [le_div_iff₀ hε2_pos]
      nlinarith
    calc (Uε.card : ℝ) ≤ A_U + (Sε.card : ℝ) * B_U := h1
      _ ≤ A_U / ε ^ 2 + (C_S / ε ^ 2) * B_U :=
          add_le_add hAU_le (mul_le_mul_of_nonneg_right hS_le hBU_nonneg)
      _ = (A_U + C_S * B_U) / ε ^ 2 := by ring
      _ ≤ C_U / ε ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) hε2_pos.le
  have htot_le : ((Sε.card + Uε.card : ℕ) : ℝ) ≤ C_tot / ε ^ 2 := by
    push_cast
    calc (Sε.card : ℝ) + (Uε.card : ℝ) ≤ C_S / ε ^ 2 + C_U / ε ^ 2 := add_le_add hS_le hU_le
      _ = C_tot / ε ^ 2 := by dsimp only [C_tot]; ring
  exact ⟨hS_le, hU_le, htot_le⟩

end QRComplexity

end

end Papers.arxiv_2103_15993
