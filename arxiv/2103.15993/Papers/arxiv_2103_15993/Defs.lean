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

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Shared Definitions for Nonsmooth Regularized Trust-Region Optimization

Core definitions, problem/model/step assumptions, trust-region subproblems, optimality measures,
and algorithmic trace structures for Aravkin, Baraldi, and Orban, *A Proximal Quasi-Newton
Trust-Region Method for Nonsmooth Regularized Optimization* (`arXiv:2103.15993`).

All extended-real variational notions reuse the canonical `PaperLib` carriers:
`VariationalAnalysis.IsProperPotential`, `VariationalAnalysis.charIndicator`,
`VariationalAnalysis.frechetSubdiff`, `VariationalAnalysis.limitingSubdiff`,
`VariationalAnalysis.highOrderMoreauEnv`, `VariationalAnalysis.highOrderProxOp`,
`VariationalAnalysis.IsHighOrderProxBounded`, and `VariationalAnalysis.highOrderProxThreshold`.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

private theorem ereal_add_coe_neg (a : EReal) (c : ℝ) :
    a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private theorem ereal_iInf_add_coe {α : Type*} (g : α → EReal) (c : ℝ) :
    (⨅ a : α, (g a + (c : EReal))) = (⨅ a : α, g a) + (c : EReal) := by
  apply le_antisymm
  · have h1 : (⨅ a : α, (g a + (c : EReal))) + ((-c : ℝ) : EReal) ≤ ⨅ a : α, g a := by
      refine le_iInf fun a ↦ ?_
      calc (⨅ b : α, (g b + (c : EReal))) + ((-c : ℝ) : EReal)
          ≤ (g a + (c : EReal)) + ((-c : ℝ) : EReal) := add_le_add (iInf_le _ a) le_rfl
        _ = g a := ereal_add_coe_neg (g a) c
    calc (⨅ a : α, (g a + (c : EReal)))
        = (⨅ a : α, (g a + (c : EReal))) + ((-c : ℝ) : EReal) + (c : EReal) := by
          simpa using (ereal_add_coe_neg (⨅ a : α, (g a + (c : EReal))) (-c)).symm
      _ ≤ (⨅ a : α, g a) + (c : EReal) := add_le_add h1 le_rfl
  · refine le_iInf fun a ↦ add_le_add (iInf_le g a) le_rfl

private theorem ereal_add_coe_inj {a b : EReal} (c : ℝ)
    (h : a + (c : EReal) = b + (c : EReal)) : a = b := by
  have h1 := congrArg (· + ((-c : ℝ) : EReal)) h
  rwa [ereal_add_coe_neg, ereal_add_coe_neg] at h1

public section

/-! ### Moreau envelope, proximal mapping, and stationarity (Section 2) -/

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The Moreau envelope $e_{\nu h}(x) = \inf_w \left(\frac{1}{2}\nu^{-1}\|w - x\|^2 + h(w)\right)$
(Definition 2.1, eq. `eq:def-moreau-env`), realized as the `p = 2` specialization of
`VariationalAnalysis.highOrderMoreauEnv`. -/
@[nolint defsWithUnderscore]
noncomputable def moreauEnv (h : E → EReal) (ν : ℝ) (x : E) : EReal :=
  VariationalAnalysis.highOrderMoreauEnv h 2 ν x

theorem moreauEnv_def (h : E → EReal) (ν : ℝ) (x : E) :
    moreauEnv h ν x = VariationalAnalysis.highOrderMoreauEnv h 2 ν x := by rfl

/-- The proximal mapping $\mathrm{prox}_{\nu h}(x) = \arg\min_w
\left(\frac{1}{2}\nu^{-1}\|w - x\|^2 + h(w)\right)$ (Definition 2.1, eq. `eq:def-prox-mapping`),
realized as the `p = 2` specialization of `VariationalAnalysis.highOrderProxOp`. -/
@[nolint defsWithUnderscore]
def proxMap (h : E → EReal) (ν : ℝ) (x : E) : Set E :=
  VariationalAnalysis.highOrderProxOp h 2 ν x

theorem proxMap_def (h : E → EReal) (ν : ℝ) (x : E) :
    proxMap h ν x = VariationalAnalysis.highOrderProxOp h 2 ν x := by rfl

@[simp]
theorem mem_proxMap_iff {h : E → EReal} {ν : ℝ} {x w : E} :
    w ∈ proxMap h ν x ↔
      moreauEnv h ν x ≠ ⊥ ∧ moreauEnv h ν x ≠ ⊤ ∧
        h w + ((‖x - w‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) = moreauEnv h ν x := by
  simp only [proxMap_def, moreauEnv_def, VariationalAnalysis.mem_highOrderProxOp_iff,
    VariationalAnalysis.highOrderProxObj_apply]

/-- Prox-boundedness of $h : E \to \overline{\mathbb{R}}$ (Definition 2.2), realized as
`VariationalAnalysis.IsHighOrderProxBounded h 2`. -/
@[nolint defsWithUnderscore]
def IsProxBounded (h : E → EReal) : Prop :=
  VariationalAnalysis.IsHighOrderProxBounded h 2

theorem isProxBounded_def (h : E → EReal) :
    IsProxBounded h = VariationalAnalysis.IsHighOrderProxBounded h 2 := by rfl

@[simp]
theorem isProxBounded_iff {h : E → EReal} :
    IsProxBounded h ↔ ∃ ν > (0 : ℝ), ∃ x : E, (⊥ : EReal) < moreauEnv h ν x := by
  simp [isProxBounded_def, moreauEnv_def]

/-- Threshold of prox-boundedness $\nu_h \in [0, \infty]$ (Definition 2.2), realized as
`VariationalAnalysis.highOrderProxThreshold h 2`. -/
@[nolint defsWithUnderscore]
noncomputable def proxThreshold (h : E → EReal) : ℝ≥0∞ :=
  VariationalAnalysis.highOrderProxThreshold h 2

theorem proxThreshold_def (h : E → EReal) :
    proxThreshold h = VariationalAnalysis.highOrderProxThreshold h 2 := by rfl

/-- Quadratic regularization model $m(s; x, \sigma) = \varphi(s; x) + \psi(s; x) +
\frac{1}{2}\sigma \|s\|^2$ (`eq:qr-model`). -/
@[nolint defsWithUnderscore]
noncomputable def qrModel (φ : E → E → ℝ) (ψ : E → E → EReal) (σ : ℝ) (x s : E) : EReal :=
  (φ s x : EReal) + ψ s x + (((1 / 2) * σ * ‖s‖ ^ 2 : ℝ) : EReal)

theorem qrModel_def (φ : E → E → ℝ) (ψ : E → E → EReal) (σ : ℝ) (x s : E) :
    qrModel φ ψ σ x s = (φ s x : EReal) + ψ s x + (((1 / 2) * σ * ‖s‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Quadratic regularization subproblem value $p(\sigma; x) = \inf_s m(s; x, \sigma)$
(`eq:qrsub`). -/
@[nolint defsWithUnderscore]
noncomputable def qrVal (φ : E → E → ℝ) (ψ : E → E → EReal) (σ : ℝ) (x : E) : EReal :=
  ⨅ s : E, qrModel φ ψ σ x s

theorem qrVal_def (φ : E → E → ℝ) (ψ : E → E → EReal) (σ : ℝ) (x : E) :
    qrVal φ ψ σ x = ⨅ s : E, qrModel φ ψ σ x s := by rfl

/-- Quadratic regularization optimal set $P(\sigma; x) = \arg\min_s m(s; x, \sigma)$
(`eq:qrsub`). -/
@[nolint defsWithUnderscore]
def qrArgmin (φ : E → E → ℝ) (ψ : E → E → EReal) (σ : ℝ) (x : E) : Set E :=
  {s : E | qrVal φ ψ σ x ≠ ⊥ ∧ qrVal φ ψ σ x ≠ ⊤ ∧ qrModel φ ψ σ x s = qrVal φ ψ σ x}

theorem qrArgmin_def (φ : E → E → ℝ) (ψ : E → E → EReal) (σ : ℝ) (x : E) :
    qrArgmin φ ψ σ x =
      {s : E | qrVal φ ψ σ x ≠ ⊥ ∧ qrVal φ ψ σ x ≠ ⊤ ∧ qrModel φ ψ σ x s = qrVal φ ψ σ x} := by
  rfl

@[simp]
theorem mem_qrArgmin_iff {φ : E → E → ℝ} {ψ : E → E → EReal} {σ : ℝ} {x s : E} :
    s ∈ qrArgmin φ ψ σ x ↔
      qrVal φ ψ σ x ≠ ⊥ ∧ qrVal φ ψ σ x ≠ ⊤ ∧ qrModel φ ψ σ x s = qrVal φ ψ σ x := by
  rfl

/-- Quadratic regularization optimality measure $\xi(\sigma; x) = f(x) + h(x) - p(\sigma; x)$
(`eq:def-xi-qr`). -/
@[nolint defsWithUnderscore]
noncomputable def qrOptimMeasure (f : E → ℝ) (h : E → EReal) (φ : E → E → ℝ)
    (ψ : E → E → EReal) (σ : ℝ) (x : E) : ℝ :=
  f x + (h x).toReal - (qrVal φ ψ σ x).toReal

theorem qrOptimMeasure_def (f : E → ℝ) (h : E → EReal) (φ : E → E → ℝ)
    (ψ : E → E → EReal) (σ : ℝ) (x : E) :
    qrOptimMeasure f h φ ψ σ x = f x + (h x).toReal - (qrVal φ ψ σ x).toReal := by rfl

end NormedDefs

section NormedSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order stationarity of $x$ for $\min_x (f(x) + h(x))$:
$0 \in \partial (f + h)(x)$ using the canonical limiting subdifferential. -/
@[nolint defsWithUnderscore]
def IsFirstOrderStationary (f : E → ℝ) (h : E → EReal) (x : E) : Prop :=
  (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + h y) x

theorem isFirstOrderStationary_def (f : E → ℝ) (h : E → EReal) (x : E) :
    IsFirstOrderStationary f h x =
      ((0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + h y) x) := by
  rfl

@[simp]
theorem isFirstOrderStationary_iff {f : E → ℝ} {h : E → EReal} {x : E} :
    IsFirstOrderStationary f h x ↔
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + h y) x := by
  rfl

theorem isFirstOrderStationary_iff_neg_fderiv_mem {f : E → ℝ} {h : E → EReal} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    IsFirstOrderStationary f h x ↔
      -(fderiv ℝ f x) ∈ VariationalAnalysis.limitingSubdiff h x := by
  have hcomm : (fun y ↦ (f y : EReal) + h y) = (fun y ↦ h y + (f y : EReal)) := by
    ext y; exact add_comm _ _
  rw [isFirstOrderStationary_iff, hcomm,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf, zero_sub]

/-- Generalized gradient $G_\nu(s_j) = \nu^{-1}(s_j - s_{j+1})$ associated with a proximal
gradient step (`eq:moreau_grad`). -/
@[nolint defsWithUnderscore]
noncomputable def genGradStep (ν : ℝ) (s_curr s_next : E) : E :=
  ν⁻¹ • (s_curr - s_next)

theorem genGradStep_def (ν : ℝ) (s_curr s_next : E) :
    genGradStep ν s_curr s_next = ν⁻¹ • (s_curr - s_next) := by rfl

/-! ### Trust-region balls, indicators, and subproblems (Section 3.1–3.2) -/

/-- A trust-region norm on $E$ is a positive-definite seminorm (`nTR s = 0 → s = 0`).
On finite-dimensional $E$, any such seminorm is equivalent to the Euclidean norm and defines
compact convex trust-region balls $\Delta \mathbb{B} = \{s \mid n_{\mathrm{TR}}(s) \le \Delta\}$. -/
@[nolint defsWithUnderscore]
def IsTrustRegionNorm (nTR : Seminorm ℝ E) : Prop :=
  ∀ s : E, nTR s = 0 → s = 0

theorem isTrustRegionNorm_def (nTR : Seminorm ℝ E) :
    IsTrustRegionNorm nTR = (∀ s : E, nTR s = 0 → s = 0) := by rfl

theorem isTrustRegionNorm_normSeminorm : IsTrustRegionNorm (normSeminorm ℝ E) := by
  intro s hs
  exact norm_eq_zero.mp hs

/-- The trust-region ball $\Delta \mathbb{B} = \{s \in E \mid n_{\mathrm{TR}}(s) \le \Delta\}$. -/
@[nolint defsWithUnderscore]
def trBall (nTR : Seminorm ℝ E) (Δ : ℝ) : Set E :=
  {s : E | nTR s ≤ Δ}

theorem trBall_def (nTR : Seminorm ℝ E) (Δ : ℝ) :
    trBall nTR Δ = {s : E | nTR s ≤ Δ} := by rfl

@[simp]
theorem mem_trBall_iff {nTR : Seminorm ℝ E} {Δ : ℝ} {s : E} :
    s ∈ trBall nTR Δ ↔ nTR s ≤ Δ := by rfl

theorem zero_mem_trBall {nTR : Seminorm ℝ E} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (0 : E) ∈ trBall nTR Δ := by
  simp [mem_trBall_iff, hΔ]

theorem trBall_mono {nTR : Seminorm ℝ E} {Δ₁ Δ₂ : ℝ} (h : Δ₁ ≤ Δ₂) :
    trBall nTR Δ₁ ⊆ trBall nTR Δ₂ := fun _ hs ↦ le_trans (mem_trBall_iff.mp hs) h

theorem convex_trBall (nTR : Seminorm ℝ E) (Δ : ℝ) : Convex ℝ (trBall nTR Δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_trBall_iff] at hx hy ⊢
  calc nTR (a • x + b • y) ≤ nTR (a • x) + nTR (b • y) := map_add_le_add nTR _ _
    _ = |a| * nTR x + |b| * nTR y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = a * nTR x + b * nTR y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * Δ + b * Δ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = Δ := by rw [← add_mul, hab, one_mul]

theorem trBall_zero_eq_singleton {nTR : Seminorm ℝ E} (hn : IsTrustRegionNorm nTR) :
    trBall nTR 0 = {0} := by
  ext s
  simp only [mem_trBall_iff, mem_singleton_iff]
  constructor
  · intro hs
    exact hn s (le_antisymm hs (apply_nonneg nTR s))
  · rintro rfl
    simp

theorem continuous_of_seminorm [FiniteDimensional ℝ E] (nTR : Seminorm ℝ E) :
    Continuous nTR := by
  obtain ⟨C, hC_pos, hC⟩ : ∃ C > 0, ∀ x : E, nTR x ≤ C * ‖x‖ := by
    let b := Module.finBasis ℝ E
    let M := ∑ i, nTR (b i)
    have hcont : Continuous (fun x : E ↦ b.equivFun x) :=
      b.equivFun.toLinearMap.continuous_of_finiteDimensional
    obtain ⟨C0, hC0_pos, hC0⟩ : ∃ C0 > 0, ∀ x : E, ∀ i, |b.equivFun x i| ≤ C0 * ‖x‖ := by
      let L : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
        ⟨b.equivFun.toLinearMap, hcont⟩
      refine ⟨‖L‖ + 1, by positivity, fun x i ↦ ?_⟩
      have h1 : |b.equivFun x i| ≤ ‖L x‖ := by
        simpa [L] using norm_le_pi_norm (L x) i
      exact h1.trans ((L.le_opNorm x).trans (by nlinarith [norm_nonneg x]))
    refine ⟨C0 * (M + 1), by
      have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ apply_nonneg nTR _
      positivity, fun x ↦ ?_⟩
    have hx : x = ∑ i, (b.equivFun x i) • b i := (b.sum_equivFun x).symm
    have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (v : Fin (Module.finrank ℝ E) → E),
        nTR (∑ i ∈ s, v i) ≤ ∑ i ∈ s, nTR (v i) := by
      classical
      intro s v
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (map_add_le_add nTR _ _).trans (add_le_add le_rfl ih)
    calc nTR x = nTR (∑ i, (b.equivFun x i) • b i) := by rw [← hx]
      _ ≤ ∑ i, nTR ((b.equivFun x i) • b i) := hsum _ _
      _ = ∑ i, |b.equivFun x i| * nTR (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ i, (C0 * ‖x‖) * nTR (b i) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hC0 x i) (apply_nonneg nTR _)
      _ = C0 * ‖x‖ * M := by rw [← Finset.mul_sum]
      _ ≤ C0 * (M + 1) * ‖x‖ := by
          have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ apply_nonneg nTR _
          nlinarith [norm_nonneg x]
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |nTR y - nTR x| ≤ nTR (y - x) := by
    rw [abs_le]
    constructor
    · have hadd : nTR x ≤ nTR y + nTR (x - y) := by
        simpa [add_sub_cancel] using map_add_le_add nTR y (x - y)
      have hsym : nTR (x - y) = nTR (y - x) := by rw [← neg_sub, map_neg_eq_map]
      linarith
    · have hadd : nTR y ≤ nTR x + nTR (y - x) := by
        simpa [add_sub_cancel] using map_add_le_add nTR x (y - x)
      linarith
  calc |nTR y - nTR x| ≤ nTR (y - x) := h1
    _ ≤ C * ‖y - x‖ := hC (y - x)
    _ = C * dist y x := by rw [dist_eq_norm]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)

theorem exists_pos_mul_norm_le [FiniteDimensional ℝ E] {nTR : Seminorm ℝ E}
    (hn : IsTrustRegionNorm nTR) :
    ∃ c > (0 : ℝ), ∀ x : E, c * ‖x‖ ≤ nTR x := by
  by_cases hnt : Nontrivial E
  · have hS_comp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    obtain ⟨u, huS, hu_min⟩ := hS_comp.exists_isMinOn hS_ne
      (continuous_of_seminorm nTR).continuousOn
    have hu_pos : 0 < nTR u := by
      refine lt_of_le_of_ne (apply_nonneg nTR u) (fun h ↦ ?_)
      have hu0 : u = 0 := hn u h.symm
      rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at huS
      norm_num at huS
    refine ⟨nTR u, hu_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hxn)]
      have hle : nTR u ≤ nTR (‖x‖⁻¹ • x) := hu_min hmem
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn)] at hle
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hxn)
      rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ (ne_of_gt hxn)] at this
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]

theorem isClosed_trBall [FiniteDimensional ℝ E] (nTR : Seminorm ℝ E) (Δ : ℝ) :
    IsClosed (trBall nTR Δ) :=
  isClosed_le (continuous_of_seminorm nTR) continuous_const

theorem isCompact_trBall [FiniteDimensional ℝ E] {nTR : Seminorm ℝ E}
    (hn : IsTrustRegionNorm nTR) (Δ : ℝ) :
    IsCompact (trBall nTR Δ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le hn
  have hsub : trBall nTR Δ ⊆ Metric.closedBall (0 : E) (max (Δ / c) 0) := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : c * ‖s‖ ≤ Δ := (hc s).trans (mem_trBall_iff.mp hs)
    have h2 : ‖s‖ ≤ Δ / c := (le_div_iff₀' hc_pos).mpr h1
    exact h2.trans (le_max_left _ _)
  exact (isCompact_closedBall (0 : E) (max (Δ / c) 0)).of_isClosed_subset
    (isClosed_trBall nTR Δ) hsub

theorem trBall_mem_nhds_zero [FiniteDimensional ℝ E] (nTR : Seminorm ℝ E) {Δ : ℝ} (hΔ : 0 < Δ) :
    trBall nTR Δ ∈ 𝓝 (0 : E) := by
  have hopen : IsOpen {s : E | nTR s < Δ} :=
    isOpen_lt (continuous_of_seminorm nTR) continuous_const
  have h0 : (0 : E) ∈ {s : E | nTR s < Δ} := by simp [hΔ]
  exact Filter.mem_of_superset (hopen.mem_nhds h0) (fun s hs ↦ mem_trBall_iff.mpr (le_of_lt hs))

/-- The trust-region indicator function $\chi(s; \Delta) = \chi(s; \Delta \mathbb{B})$. -/
@[nolint defsWithUnderscore]
noncomputable def trIndicator (nTR : Seminorm ℝ E) (Δ : ℝ) (s : E) : EReal :=
  VariationalAnalysis.charIndicator (trBall nTR Δ) s

theorem trIndicator_def (nTR : Seminorm ℝ E) (Δ : ℝ) (s : E) :
    trIndicator nTR Δ s = VariationalAnalysis.charIndicator (trBall nTR Δ) s := by rfl

@[simp]
theorem trIndicator_of_le {nTR : Seminorm ℝ E} {Δ : ℝ} {s : E} (hs : nTR s ≤ Δ) :
    trIndicator nTR Δ s = 0 :=
  VariationalAnalysis.charIndicator_of_mem (mem_trBall_iff.mpr hs)

@[simp]
theorem trIndicator_of_lt {nTR : Seminorm ℝ E} {Δ : ℝ} {s : E} (hs : Δ < nTR s) :
    trIndicator nTR Δ s = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem (by rw [mem_trBall_iff]; exact not_le.mpr hs)

/-- Problem Assumption 3.1 (`asm:prob`): $f \in C^1(E)$, and $h : E \to \overline{\mathbb{R}}$
is proper and lower semicontinuous. -/
structure ProblemAssumption (f : E → ℝ) (h : E → EReal) : Prop where
  f_contDiff : ContDiff ℝ 1 f
  h_proper : VariationalAnalysis.IsProperPotential h
  h_lsc : LowerSemicontinuous h

/-- Model Assumption 3.1 (`asm:parametric`): for every $x$, $\varphi(\cdot; x) \in C^1$
and $\psi(\cdot; x)$ is proper and lower semicontinuous. -/
structure ModelAssumptionParam (φ : E → E → ℝ) (ψ : E → E → EReal) : Prop where
  φ_contDiff : ∀ x : E, ContDiff ℝ 1 (fun s ↦ φ s x)
  ψ_proper : ∀ x : E, VariationalAnalysis.IsProperPotential (fun s ↦ ψ s x)
  ψ_lsc : ∀ x : E, LowerSemicontinuous (fun s ↦ ψ s x)

/-- Objective of the parametric trust-region subproblem (`eq:tr-parametric`):
$\varphi(s; x) + \psi(s; x) + \chi(s; \Delta)$. -/
@[nolint defsWithUnderscore]
noncomputable def trObj (nTR : Seminorm ℝ E) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (Δ : ℝ) (x s : E) : EReal :=
  (φ s x : EReal) + ψ s x + trIndicator nTR Δ s

theorem trObj_def (nTR : Seminorm ℝ E) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (Δ : ℝ) (x s : E) :
    trObj nTR φ ψ Δ x s = (φ s x : EReal) + ψ s x + trIndicator nTR Δ s := by rfl

/-- Value function $p(\Delta; x) = \inf_s (\varphi(s; x) + \psi(s; x) + \chi(s; \Delta))$
(`eq:tr-parametric-val`), extended by $+\infty$ for $\Delta < 0$. -/
@[nolint defsWithUnderscore]
noncomputable def trVal (nTR : Seminorm ℝ E) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (Δ : ℝ) (x : E) : EReal :=
  ⨅ s : E, trObj nTR φ ψ Δ x s

theorem trVal_def (nTR : Seminorm ℝ E) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (Δ : ℝ) (x : E) :
    trVal nTR φ ψ Δ x = ⨅ s : E, trObj nTR φ ψ Δ x s := by rfl

/-- Optimal solution set $P(\Delta; x) = \arg\min_s (\varphi(s; x) + \psi(s; x) + \chi(s; \Delta))$
(`eq:tr-parametric-opt`). -/
@[nolint defsWithUnderscore]
def trArgmin (nTR : Seminorm ℝ E) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (Δ : ℝ) (x : E) : Set E :=
  {s : E | trVal nTR φ ψ Δ x ≠ ⊥ ∧ trVal nTR φ ψ Δ x ≠ ⊤ ∧
    trObj nTR φ ψ Δ x s = trVal nTR φ ψ Δ x}

theorem trArgmin_def (nTR : Seminorm ℝ E) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (Δ : ℝ) (x : E) :
    trArgmin nTR φ ψ Δ x =
      {s : E | trVal nTR φ ψ Δ x ≠ ⊥ ∧ trVal nTR φ ψ Δ x ≠ ⊤ ∧
        trObj nTR φ ψ Δ x s = trVal nTR φ ψ Δ x} := by rfl

@[simp]
theorem mem_trArgmin_iff {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {Δ : ℝ} {x s : E} :
    s ∈ trArgmin nTR φ ψ Δ x ↔
      trVal nTR φ ψ Δ x ≠ ⊥ ∧ trVal nTR φ ψ Δ x ≠ ⊤ ∧
        trObj nTR φ ψ Δ x s = trVal nTR φ ψ Δ x := by rfl

end NormedSpaceDefs

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Proximal-gradient iteration sequence (`eq:pg`):
$s_{j+1} \in \mathrm{prox}_{\nu \psi}(s_j - \nu \nabla \varphi(s_j))$ for all $j \ge 0$. -/
@[nolint defsWithUnderscore]
def IsProxGradSeq (φ : E → ℝ) (ψ : E → EReal) (ν : ℝ) (s : ℕ → E) : Prop :=
  ∀ j : ℕ, s (j + 1) ∈ proxMap ψ ν (s j - ν • gradient φ (s j))

theorem isProxGradSeq_def (φ : E → ℝ) (ψ : E → EReal) (ν : ℝ) (s : ℕ → E) :
    IsProxGradSeq φ ψ ν s =
      (∀ j : ℕ, s (j + 1) ∈ proxMap ψ ν (s j - ν • gradient φ (s j))) := by rfl

/-- Model Assumption 3.2 (`asm:parametric-all`): for every $x$, $\varphi(\cdot; x) \in C^1$ with
$\varphi(0; x) = f(x)$, $\nabla_s \varphi(0; x) = \nabla f(x)$, $\nabla_s \varphi(\cdot; x)$
$L(x)$-Lipschitz, and $\psi(\cdot; x)$ proper, lsc, $\psi(0; x) = h(x)$,
$\partial \psi(0; x) = \partial h(x)$. -/
structure ModelAssumptionAll (f : E → ℝ) (h : E → EReal)
    (φ : E → E → ℝ) (ψ : E → E → EReal) (L : E → ℝ) : Prop extends
    ModelAssumptionParam φ ψ where
  φ_zero : ∀ x : E, φ 0 x = f x
  grad_φ_zero : ∀ x : E, fderiv ℝ (fun s ↦ φ s x) 0 = fderiv ℝ f x
  L_nonneg : ∀ x : E, 0 ≤ L x
  grad_φ_lip : ∀ x s₁ s₂ : E,
    ‖gradient (fun s ↦ φ s x) s₁ - gradient (fun s ↦ φ s x) s₂‖ ≤ L x * ‖s₁ - s₂‖
  ψ_zero : ∀ x : E, ψ 0 x = h x
  subdiff_ψ_zero : ∀ x : E,
    VariationalAnalysis.limitingSubdiff (fun s ↦ ψ s x) 0 =
      VariationalAnalysis.limitingSubdiff h x

/-- Proximal-gradient quadratic model (`eq:varphi-pg`):
$\varphi^\nu(s; x) = f(x) + \langle \nabla f(x), s \rangle + \frac{1}{2}\nu^{-1}\|s\|^2$. -/
@[nolint defsWithUnderscore]
noncomputable def pgQuadModel (f : E → ℝ) (ν : ℝ) (s x : E) : ℝ :=
  f x + ⟪gradient f x, s⟫ + (2 * ν)⁻¹ * ‖s‖ ^ 2

theorem pgQuadModel_def (f : E → ℝ) (ν : ℝ) (s x : E) :
    pgQuadModel f ν s x = f x + ⟪gradient f x, s⟫ + (2 * ν)⁻¹ * ‖s‖ ^ 2 := by rfl

theorem pgQuadModel_eq_complete_square (f : E → ℝ) {ν : ℝ} (hν : ν ≠ 0) (s x : E) :
    pgQuadModel f ν s x =
      (2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 + f x - (1 / 2) * ν * ‖gradient f x‖ ^ 2 := by
  rw [pgQuadModel_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, real_inner_comm]
  field_simp [hν]
  ring

/-- Value function $p(\Delta; x, \nu)$ for the proximal-gradient model (`eq:prox-delta-val`). -/
@[nolint defsWithUnderscore]
noncomputable def pgVal (nTR : Seminorm ℝ E) (f : E → ℝ)
    (ψ : E → E → EReal) (Δ : ℝ) (x : E) (ν : ℝ) : EReal :=
  trVal nTR (pgQuadModel f ν) ψ Δ x

theorem pgVal_def (nTR : Seminorm ℝ E) (f : E → ℝ)
    (ψ : E → E → EReal) (Δ : ℝ) (x : E) (ν : ℝ) :
    pgVal nTR f ψ Δ x ν = trVal nTR (pgQuadModel f ν) ψ Δ x := by rfl

/-- Optimal set $P(\Delta; x, \nu)$ for the proximal-gradient model (`eq:Prox-delta-opt`). -/
@[nolint defsWithUnderscore]
noncomputable def pgArgmin (nTR : Seminorm ℝ E) (f : E → ℝ)
    (ψ : E → E → EReal) (Δ : ℝ) (x : E) (ν : ℝ) : Set E :=
  trArgmin nTR (pgQuadModel f ν) ψ Δ x

theorem pgArgmin_def (nTR : Seminorm ℝ E) (f : E → ℝ)
    (ψ : E → E → EReal) (Δ : ℝ) (x : E) (ν : ℝ) :
    pgArgmin nTR f ψ Δ x ν = trArgmin nTR (pgQuadModel f ν) ψ Δ x := by rfl

/-- First-order optimality measure $\xi(\Delta; x, \nu) = f(x) + h(x) - p(\Delta; x, \nu)$
(`eq:optim-measure`), returned as a real value via `.toReal` (exact whenever $h(x)$ and
$p(\Delta; x, \nu)$ are finite). -/
@[nolint defsWithUnderscore]
noncomputable def optimMeasure (nTR : Seminorm ℝ E) (f : E → ℝ)
    (h : E → EReal) (ψ : E → E → EReal) (Δ : ℝ) (x : E) (ν : ℝ) : ℝ :=
  f x + (h x).toReal - (pgVal nTR f ψ Δ x ν).toReal

theorem optimMeasure_def (nTR : Seminorm ℝ E) (f : E → ℝ)
    (h : E → EReal) (ψ : E → E → EReal) (Δ : ℝ) (x : E) (ν : ℝ) :
    optimMeasure nTR f h ψ Δ x ν = f x + (h x).toReal - (pgVal nTR f ψ Δ x ν).toReal := by rfl

/-- Relation between `pgVal` and the Moreau envelope (`eq:prox-delta-val`). -/
theorem pgVal_eq_moreauEnv_add (nTR : Seminorm ℝ E) (f : E → ℝ)
    (ψ : E → E → EReal) (Δ : ℝ) (x : E) {ν : ℝ} (hν : 0 < ν) :
    pgVal nTR f ψ Δ x ν =
      moreauEnv (fun s ↦ ψ s x + trIndicator nTR Δ s) ν (-(ν • gradient f x)) +
        ((f x - (1 / 2) * ν * ‖gradient f x‖ ^ 2 : ℝ) : EReal) := by
  have hν_ne : ν ≠ 0 := ne_of_gt hν
  rw [pgVal_def, trVal_def, moreauEnv_def, VariationalAnalysis.highOrderMoreauEnv_eq_iInf,
    ← ereal_iInf_add_coe]
  refine iInf_congr fun s ↦ ?_
  rw [trObj_def, VariationalAnalysis.highOrderProxObj_apply, pgQuadModel_eq_complete_square f hν_ne]
  have hnorm : ‖-(ν • gradient f x) - s‖ ^ (2 : ℝ) / (2 * ν) =
      (2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 := by
    have h1 : ‖-(ν • gradient f x) - s‖ = ‖s + ν • gradient f x‖ := by
      rw [← norm_neg]
      congr 1
      abel
    rw [h1, Real.rpow_two, div_eq_inv_mul]
  rw [hnorm]
  rw [show (((2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 + f x - (1 / 2) * ν * ‖gradient f x‖ ^ 2 : ℝ) :
      EReal) =
      (((2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 : ℝ) : EReal) +
        ((f x - (1 / 2) * ν * ‖gradient f x‖ ^ 2 : ℝ) : EReal) by
      rw [← EReal.coe_add]; congr 1; ring]
  abel

/-- Relation between `pgArgmin` and `proxMap` (`eq:Prox-delta-opt`). -/
theorem pgArgmin_eq_proxMap (nTR : Seminorm ℝ E) (f : E → ℝ)
    (ψ : E → E → EReal) (Δ : ℝ) (x : E) {ν : ℝ} (hν : 0 < ν) :
    pgArgmin nTR f ψ Δ x ν =
      proxMap (fun s ↦ ψ s x + trIndicator nTR Δ s) ν (-(ν • gradient f x)) := by
  ext s
  set c : ℝ := f x - (1 / 2) * ν * ‖gradient f x‖ ^ 2
  have hval := pgVal_eq_moreauEnv_add nTR f ψ Δ x hν
  have hobj : trObj nTR (pgQuadModel f ν) ψ Δ x s =
      (ψ s x + trIndicator nTR Δ s) +
        ((‖-(ν • gradient f x) - s‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) + (c : EReal) := by
    rw [trObj_def, pgQuadModel_eq_complete_square f (ne_of_gt hν)]
    have hnorm : ‖-(ν • gradient f x) - s‖ ^ (2 : ℝ) / (2 * ν) =
        (2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 := by
      have h1 : ‖-(ν • gradient f x) - s‖ = ‖s + ν • gradient f x‖ := by
        rw [← norm_neg]; congr 1; abel
      rw [h1, Real.rpow_two, div_eq_inv_mul]
    rw [hnorm]
    have hsplit : (((2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 + f x -
        (1 / 2) * ν * ‖gradient f x‖ ^ 2 : ℝ) : EReal) =
        (((2 * ν)⁻¹ * ‖s + ν • gradient f x‖ ^ 2 : ℝ) : EReal) + (c : EReal) := by
      rw [← EReal.coe_add]; congr 1; simp [c]; ring
    rw [hsplit]
    abel
  simp only [pgArgmin_def, mem_trArgmin_iff, mem_proxMap_iff, ← pgVal_def, hval, hobj]
  constructor
  · rintro ⟨hbot, htop, heq⟩
    have hm_bot : moreauEnv (fun s ↦ ψ s x + trIndicator nTR Δ s) ν (-(ν • gradient f x)) ≠ ⊥ := by
      intro h
      rw [h, EReal.bot_add (c : EReal)] at hbot
      exact hbot rfl
    have hm_top : moreauEnv (fun s ↦ ψ s x + trIndicator nTR Δ s) ν (-(ν • gradient f x)) ≠ ⊤ := by
      intro h
      rw [h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)] at htop
      exact htop rfl
    exact ⟨hm_bot, hm_top, ereal_add_coe_inj c heq⟩
  · rintro ⟨hm_bot, hm_top, heq⟩
    refine ⟨?_, ?_, by rw [heq]⟩
    · exact EReal.add_ne_bot_iff.mpr ⟨hm_bot, EReal.coe_ne_bot c⟩
    · intro h
      have h1 : moreauEnv (fun s ↦ ψ s x + trIndicator nTR Δ s) ν (-(ν • gradient f x)) =
          ((moreauEnv (fun s ↦ ψ s x + trIndicator nTR Δ s) ν (-(ν • gradient f x))).toReal :
            EReal) :=
        (EReal.coe_toReal hm_top hm_bot).symm
      rw [h1, ← EReal.coe_add] at h
      exact EReal.coe_ne_top _ h

/-- Linear model $\varphi(s; x) = f(x) + \langle \nabla f(x), s \rangle$ (`eq:def-phi-quad-reg`). -/
@[nolint defsWithUnderscore]
noncomputable def linearModel (f : E → ℝ) (s x : E) : ℝ :=
  f x + ⟪gradient f x, s⟫

theorem linearModel_def (f : E → ℝ) (s x : E) :
    linearModel f s x = f x + ⟪gradient f x, s⟫ := by rfl

end InnerProductDefs

/-! ### Trust-region algorithm parameters, trace, and complexity sets (Section 3.3–3.4) -/

/-- Constants for Algorithm 3.1 (`alg:tr-nonsmooth`). -/
structure TRParams where
  /-- Acceptance threshold $\eta_1 \in (0, \eta_2]$ for successful steps. -/
  η₁ : ℝ
  /-- Acceptance threshold $\eta_2 \in [\eta_1, 1)$ for very successful steps. -/
  η₂ : ℝ
  /-- Lower trust-region contraction factor $\gamma_1 \in (0, \gamma_2]$. -/
  γ₁ : ℝ
  /-- Upper trust-region contraction factor $\gamma_2 \in [\gamma_1, 1)$. -/
  γ₂ : ℝ
  /-- Lower trust-region expansion factor $\gamma_3 \in (1, \gamma_4]$. -/
  γ₃ : ℝ
  /-- Upper trust-region expansion factor $\gamma_4 \ge \gamma_3$. -/
  γ₄ : ℝ
  /-- Steplength-radius coupling constant $\alpha > 0$. -/
  α : ℝ
  /-- Second-phase step-norm multiplier $\beta \ge 1$. -/
  β : ℝ
  /-- Quadratic model-adequacy constant $\kappa_{\mathrm{m}} > 0$. -/
  κm : ℝ
  /-- Model-decrease fraction $\kappa_{\mathrm{mdc}} \in (0, 1)$. -/
  κmdc : ℝ
  hη₁_pos : 0 < η₁
  hη₁_le : η₁ ≤ η₂
  hη₂_lt : η₂ < 1
  hγ₁_pos : 0 < γ₁
  hγ₁_le : γ₁ ≤ γ₂
  hγ₂_lt : γ₂ < 1
  hγ₃_gt : 1 < γ₃
  hγ₃_le : γ₃ ≤ γ₄
  hα_pos : 0 < α
  hβ_ge : 1 ≤ β
  hκm_pos : 0 < κm
  hκmdc_pos : 0 < κmdc
  hκmdc_lt : κmdc < 1

attribute [nolint defsWithUnderscore] TRParams.η₁ TRParams.η₂ TRParams.γ₁ TRParams.γ₂
  TRParams.γ₃ TRParams.γ₄ TRParams.α TRParams.β TRParams.κm TRParams.κmdc

/-- Threshold radius $\Delta_{\mathrm{succ}} = \frac{\kappa_{\mathrm{mdc}}(1 - \eta_2)}
{2 \kappa_{\mathrm{m}} \alpha \beta^2}$ (`eq:def-deltasucc`). -/
@[nolint defsWithUnderscore]
noncomputable def deltaSucc (P : TRParams) : ℝ :=
  P.κmdc * (1 - P.η₂) / (2 * P.κm * P.α * P.β ^ 2)

theorem deltaSucc_def (P : TRParams) :
    deltaSucc P = P.κmdc * (1 - P.η₂) / (2 * P.κm * P.α * P.β ^ 2) := by rfl

theorem deltaSucc_pos (P : TRParams) : 0 < deltaSucc P := by
  rw [deltaSucc_def]
  have h1 : 0 < 1 - P.η₂ := sub_pos.mpr P.hη₂_lt
  have h2 : 0 < P.β := lt_of_lt_of_le zero_lt_one P.hβ_ge
  have h3 : 0 < P.κm := P.hκm_pos
  have h4 : 0 < P.α := P.hα_pos
  exact div_pos (mul_pos P.hκmdc_pos h1) (by positivity)

/-- Lower bound radius $\Delta_{\min} = \min(\Delta_0, \gamma_1 \Delta_{\mathrm{succ}})$
(`eq:deltamin`). -/
@[nolint defsWithUnderscore]
noncomputable def deltaMin (P : TRParams) (Δ₀ : ℝ) : ℝ :=
  min Δ₀ (P.γ₁ * deltaSucc P)

theorem deltaMin_def (P : TRParams) (Δ₀ : ℝ) :
    deltaMin P Δ₀ = min Δ₀ (P.γ₁ * deltaSucc P) := by rfl

theorem deltaMin_pos (P : TRParams) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) : 0 < deltaMin P Δ₀ :=
  lt_min hΔ₀ (mul_pos P.hγ₁_pos (deltaSucc_pos P))

section TRRunDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An execution trace of Algorithm 3.1 (`alg:tr-nonsmooth`), separating the common algorithmic
mechanism from the literal vs. repaired sufficient-decrease condition (`asm:step_nonlip_xi`). -/
structure TRRun (nTR : Seminorm ℝ E) (f : E → ℝ) (h : E → EReal)
    (φ : E → E → ℝ) (ψ : E → E → EReal) (L : E → ℝ) (P : TRParams) where
  /-- Sequence of iterates $x_k$. -/
  x : ℕ → E
  /-- Sequence of trust-region radii $\Delta_k > 0$. -/
  Δ : ℕ → ℝ
  /-- Sequence of proximal-gradient steplengths $\nu_k > 0$. -/
  ν : ℕ → ℝ
  /-- First-phase proximal-gradient steps $s_{k,1}$. -/
  s₁ : ℕ → E
  /-- Trial steps $s_k$. -/
  s : ℕ → E
  h_finite_init : h (x 0) ≠ ⊤
  h_finite : ∀ k, h (x k) ≠ ⊤
  h_finite_step : ∀ k, h (x k + s k) ≠ ⊤
  ψ_finite_step : ∀ k, ψ (s k) (x k) ≠ ⊤
  Δ_pos : ∀ k, 0 < Δ k
  ν_pos : ∀ k, 0 < ν k
  ν_le : ∀ k, ν k ≤ 1 / (L (x k) + P.α⁻¹ * (Δ k)⁻¹)
  s₁_mem : ∀ k, s₁ k ∈ pgArgmin nTR f ψ (Δ k) (x k) (ν k)
  s_tr : ∀ k, nTR (s k) ≤ Δ k
  s_norm_le : ∀ k, ‖s k‖ ≤ P.β * ‖s₁ k‖
  model_adeq : ∀ k,
    |(f (x k + s k) + (h (x k + s k)).toReal) - (φ (s k) (x k) + (ψ (s k) (x k)).toReal)| ≤
      P.κm * ‖s k‖ ^ 2
  update_x : ∀ k,
    let ρ := (f (x k) + (h (x k)).toReal - (f (x k + s k) + (h (x k + s k)).toReal)) /
      (φ 0 (x k) + (ψ 0 (x k)).toReal - (φ (s k) (x k) + (ψ (s k) (x k)).toReal))
    x (k + 1) = if P.η₁ ≤ ρ then x k + s k else x k
  update_Δ : ∀ k,
    let ρ := (f (x k) + (h (x k)).toReal - (f (x k + s k) + (h (x k + s k)).toReal)) /
      (φ 0 (x k) + (ψ 0 (x k)).toReal - (φ (s k) (x k) + (ψ (s k) (x k)).toReal))
    (P.η₂ ≤ ρ → P.γ₃ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ P.γ₄ * Δ k) ∧
    (P.η₁ ≤ ρ ∧ ρ < P.η₂ → P.γ₂ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ Δ k) ∧
    (ρ < P.η₁ → P.γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ P.γ₂ * Δ k)

attribute [nolint defsWithUnderscore] TRRun.x TRRun.Δ TRRun.ν TRRun.s₁ TRRun.s

/-- Step ratio $\rho_k$ of a `TRRun` (Algorithm 3.1, line 9). -/
@[nolint defsWithUnderscore]
noncomputable def TRRun.rho {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) (k : ℕ) : ℝ :=
  (f (R.x k) + (h (R.x k)).toReal - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)) /
    (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal - (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal))

theorem TRRun.rho_def {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) (k : ℕ) :
    R.rho k =
      (f (R.x k) + (h (R.x k)).toReal - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)) /
        (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)) := by rfl

/-- Literal sufficient-decrease condition from Step Assumption 3.1 (`eq:decrease_nonlipschitz_xi`):
$m_k(0; x_k) - m_k(s_k; x_k) \ge \kappa_{\mathrm{mdc}} \xi(\Delta_k; x_k, \nu_k)$. -/
@[nolint defsWithUnderscore]
def TRRun.HasLiteralDecrease {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) : Prop :=
  ∀ k, φ 0 (R.x k) + (ψ 0 (R.x k)).toReal - (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) ≥
    P.κmdc * optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k)

theorem TRRun.hasLiteralDecrease_def {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) :
    R.HasLiteralDecrease =
      (∀ k, φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) ≥
        P.κmdc * optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k)) := by rfl

theorem TRRun.hasLiteralDecrease_iff {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    {R : TRRun nTR f h φ ψ L P} :
    R.HasLiteralDecrease ↔
      ∀ k, P.κmdc * optimMeasure nTR f h ψ (R.Δ k) (R.x k) (R.ν k) ≤
        φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) := by rfl

/-- Sharp repaired sufficient-decrease condition for Step Assumption 3.1:
$m_k(0; x_k) - m_k(s_k; x_k) \ge \kappa_{\mathrm{mdc}} (m_k(0; x_k) - m_k(s_{k,1}; x_k))$. -/
@[nolint defsWithUnderscore]
def TRRun.HasRepairedDecrease {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) : Prop :=
  ∀ k, φ 0 (R.x k) + (ψ 0 (R.x k)).toReal - (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) ≥
    P.κmdc * (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
      (φ (R.s₁ k) (R.x k) + (ψ (R.s₁ k) (R.x k)).toReal))

theorem TRRun.hasRepairedDecrease_def {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) :
    R.HasRepairedDecrease =
      (∀ k, φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) ≥
        P.κmdc * (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s₁ k) (R.x k) + (ψ (R.s₁ k) (R.x k)).toReal))) := by rfl

theorem TRRun.hasRepairedDecrease_iff {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    {R : TRRun nTR f h φ ψ L P} :
    R.HasRepairedDecrease ↔
      ∀ k, P.κmdc * (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s₁ k) (R.x k) + (ψ (R.s₁ k) (R.x k)).toReal)) ≤
        φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal) := by rfl

/-- Model Assumption 3.3 (`asm:lipschitz-bounded`): $0 < L(x_k) \le L_{\max}$ and
$\nu_k \ge \nu_{\min} > 0$ for all $k$. -/
structure LipschitzBounded {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) where
  /-- Uniform upper bound $L_{\max} > 0$ on the model gradient Lipschitz constants $L(x_k)$. -/
  LMax : ℝ
  /-- Uniform lower bound $\nu_{\min} > 0$ on the proximal steplengths $\nu_k$. -/
  νMin : ℝ
  L_max_pos : 0 < LMax
  ν_min_pos : 0 < νMin
  L_pos : ∀ k, 0 < L (R.x k)
  L_le : ∀ k, L (R.x k) ≤ LMax
  ν_ge : ∀ k, νMin ≤ R.ν k

attribute [nolint defsWithUnderscore] LipschitzBounded.LMax LipschitzBounded.νMin

/-- Set of successful iterations $\mathcal{S} = \{k \in \mathbb{N} \mid \rho_k \ge \eta_1\}$
(`eq:S-U-sets`). -/
@[nolint defsWithUnderscore]
def TRRun.succSet {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) : Set ℕ :=
  {k : ℕ | P.η₁ ≤ R.rho k}

theorem TRRun.succSet_def {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) :
    R.succSet = {k : ℕ | P.η₁ ≤ R.rho k} := by rfl

@[simp]
theorem TRRun.mem_succSet_iff {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    {R : TRRun nTR f h φ ψ L P} {k : ℕ} :
    k ∈ R.succSet ↔ P.η₁ ≤ R.rho k := by rfl

/-- Criticality measure $\nu_k^{-1} \xi(\Delta_{\min}; x_k, \nu_k)^{1/2}$ (`eq:tr-stop`). -/
@[nolint defsWithUnderscore]
noncomputable def TRRun.critMeasure {nTR : Seminorm ℝ E} {f : E → ℝ}
    {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) (k : ℕ) : ℝ :=
  (R.ν k)⁻¹ * Real.sqrt (optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k))

theorem TRRun.critMeasure_def {nTR : Seminorm ℝ E} {f : E → ℝ}
    {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ} {P : TRParams}
    (R : TRRun nTR f h φ ψ L P) (k : ℕ) :
    R.critMeasure k =
      (R.ν k)⁻¹ * Real.sqrt (optimMeasure nTR f h ψ (deltaMin P (R.Δ 0)) (R.x k) (R.ν k)) :=
  by rfl

end TRRunDefs

/-! ### Quadratic regularization parameters and trace (Section 6) -/

/-- Constants for Algorithm 6.1 (`alg:qr-nonsmooth`). -/
structure QRParams where
  /-- Acceptance threshold $\eta_1 \in (0, \eta_2]$ for successful steps. -/
  η₁ : ℝ
  /-- Acceptance threshold $\eta_2 \in [\eta_1, 1)$ for very successful steps. -/
  η₂ : ℝ
  /-- Lower regularization increase factor $\gamma_1 \in (1, \gamma_2]$. -/
  γ₁ : ℝ
  /-- Upper regularization increase factor $\gamma_2 \ge \gamma_1$. -/
  γ₂ : ℝ
  /-- Regularization decrease factor $\gamma_3 \in (0, 1]$. -/
  γ₃ : ℝ
  /-- Quadratic model-adequacy constant $\kappa_{\mathrm{m}} > 0$. -/
  κm : ℝ
  hη₁_pos : 0 < η₁
  hη₁_le : η₁ ≤ η₂
  hη₂_lt : η₂ < 1
  hγ₃_pos : 0 < γ₃
  hγ₃_le : γ₃ ≤ 1
  hγ₁_gt : 1 < γ₁
  hγ₁_le : γ₁ ≤ γ₂
  hκm_pos : 0 < κm

attribute [nolint defsWithUnderscore] QRParams.η₁ QRParams.η₂ QRParams.γ₁ QRParams.γ₂
  QRParams.γ₃ QRParams.κm

/-- Literal threshold $\sigma_{\mathrm{succ}}^{\mathrm{lit}} = \kappa_{\mathrm{m}} / (1 - \eta_2)$
from `eq:def-sigmasucc` (off by a factor of 2; see `README.md#formalization-notes`). -/
@[nolint defsWithUnderscore]
noncomputable def sigmaSuccLiteral (P : QRParams) : ℝ :=
  P.κm / (1 - P.η₂)

theorem sigmaSuccLiteral_def (P : QRParams) :
    sigmaSuccLiteral P = P.κm / (1 - P.η₂) := by rfl

/-- Repaired threshold $\sigma_{\mathrm{succ}} = 2 \kappa_{\mathrm{m}} / (1 - \eta_2)$
for Theorem 6.2 (`thm:sigmasucc`). -/
@[nolint defsWithUnderscore]
noncomputable def sigmaSucc (P : QRParams) : ℝ :=
  2 * P.κm / (1 - P.η₂)

theorem sigmaSucc_def (P : QRParams) : sigmaSucc P = 2 * P.κm / (1 - P.η₂) := by rfl

theorem sigmaSucc_pos (P : QRParams) : 0 < sigmaSucc P :=
  div_pos (by linarith [P.hκm_pos]) (sub_pos.mpr P.hη₂_lt)

/-- Repaired upper bound $\sigma_{\max} = \max(\sigma_0, \gamma_2 \sigma_{\mathrm{succ}})$
for `eq:sigmamax` (repairing the $\min$ typo in `quadratic-reg.tex:164`). -/
@[nolint defsWithUnderscore]
noncomputable def sigmaMax (P : QRParams) (σ₀ : ℝ) : ℝ :=
  max σ₀ (P.γ₂ * sigmaSucc P)

theorem sigmaMax_def (P : QRParams) (σ₀ : ℝ) :
    sigmaMax P σ₀ = max σ₀ (P.γ₂ * sigmaSucc P) := by rfl

theorem sigmaMax_pos (P : QRParams) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) : 0 < sigmaMax P σ₀ :=
  lt_of_lt_of_le hσ₀ (le_max_left _ _)

section QRRunDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- An execution trace of Algorithm 6.1 (`alg:qr-nonsmooth`). -/
structure QRRun (f : E → ℝ) (h : E → EReal) (φ : E → E → ℝ) (ψ : E → E → EReal)
    (P : QRParams) where
  /-- Sequence of iterates $x_k$. -/
  x : ℕ → E
  /-- Sequence of quadratic regularization parameters $\sigma_k > 0$. -/
  σ : ℕ → ℝ
  /-- Sequence of trial steps $s_k$. -/
  s : ℕ → E
  h_finite : ∀ k, h (x k) ≠ ⊤
  h_finite_step : ∀ k, h (x k + s k) ≠ ⊤
  ψ_finite_step : ∀ k, ψ (s k) (x k) ≠ ⊤
  σ_pos : ∀ k, 0 < σ k
  s_mem : ∀ k, s k ∈ qrArgmin φ ψ (σ k) (x k)
  model_adeq : ∀ k,
    |(f (x k + s k) + (h (x k + s k)).toReal) - (φ (s k) (x k) + (ψ (s k) (x k)).toReal)| ≤
      P.κm * ‖s k‖ ^ 2
  update_x : ∀ k,
    let ρ := (f (x k) + (h (x k)).toReal - (f (x k + s k) + (h (x k + s k)).toReal)) /
      (φ 0 (x k) + (ψ 0 (x k)).toReal - (φ (s k) (x k) + (ψ (s k) (x k)).toReal))
    x (k + 1) = if P.η₁ ≤ ρ then x k + s k else x k
  update_σ : ∀ k,
    let ρ := (f (x k) + (h (x k)).toReal - (f (x k + s k) + (h (x k + s k)).toReal)) /
      (φ 0 (x k) + (ψ 0 (x k)).toReal - (φ (s k) (x k) + (ψ (s k) (x k)).toReal))
    (P.η₂ ≤ ρ → P.γ₃ * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
    (P.η₁ ≤ ρ ∧ ρ < P.η₂ → σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ P.γ₁ * σ k) ∧
    (ρ < P.η₁ → P.γ₁ * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ P.γ₂ * σ k)

attribute [nolint defsWithUnderscore] QRRun.x QRRun.σ QRRun.s

/-- Step ratio $\rho_k$ of a `QRRun` (Algorithm 6.1, line 6). -/
@[nolint defsWithUnderscore]
noncomputable def QRRun.rho {f : E → ℝ} {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {P : QRParams} (R : QRRun f h φ ψ P) (k : ℕ) : ℝ :=
  (f (R.x k) + (h (R.x k)).toReal - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)) /
    (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal - (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal))

theorem QRRun.rho_def {f : E → ℝ} {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {P : QRParams} (R : QRRun f h φ ψ P) (k : ℕ) :
    R.rho k =
      (f (R.x k) + (h (R.x k)).toReal - (f (R.x k + R.s k) + (h (R.x k + R.s k)).toReal)) /
        (φ 0 (R.x k) + (ψ 0 (R.x k)).toReal -
          (φ (R.s k) (R.x k) + (ψ (R.s k) (R.x k)).toReal)) := by rfl

/-- Set of successful iterations $\mathcal{S} = \{k \in \mathbb{N} \mid \rho_k \ge \eta_1\}$
for Algorithm 6.1. -/
@[nolint defsWithUnderscore]
def QRRun.succSet {f : E → ℝ} {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {P : QRParams} (R : QRRun f h φ ψ P) : Set ℕ :=
  {k : ℕ | P.η₁ ≤ R.rho k}

theorem QRRun.succSet_def {f : E → ℝ} {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {P : QRParams} (R : QRRun f h φ ψ P) :
    R.succSet = {k : ℕ | P.η₁ ≤ R.rho k} := by rfl

@[simp]
theorem QRRun.mem_succSet_iff {f : E → ℝ} {h : E → EReal} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {P : QRParams} {R : QRRun f h φ ψ P} {k : ℕ} :
    k ∈ R.succSet ↔ P.η₁ ≤ R.rho k := by rfl

end QRRunDefs

end

end Papers.arxiv_2103_15993
