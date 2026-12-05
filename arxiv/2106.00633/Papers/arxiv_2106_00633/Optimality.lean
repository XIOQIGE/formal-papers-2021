module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_00633.Problem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.Prod
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Adjoint of Reconstruction, First-Order Optimality, Support Sparsity, and Uniqueness

Formalizes the characterization of the adjoint operator $B^*$ via the auxiliary Neumann boundary
value problem, the necessary and sufficient first-order optimality conditions in terms of the dual
curve $\bar{p} \in C_0((0,T);\mathbb{R}^d)$, finite-maximizer Dirac support sparsity and piecewise
constant structure of optimal controls, and uniqueness of the optimal observation and dual curve.

## Main declarations

- `Papers.arxiv_2106_00633.auxOdeSolDeriv`, `Papers.arxiv_2106_00633.auxOdeSol`,
  `Papers.arxiv_2106_00633.hasDerivAt_auxOdeSol`,
  `Papers.arxiv_2106_00633.auxOdeSolDeriv_zero`,
  `Papers.arxiv_2106_00633.auxOdeSolDeriv_T`,
  `Papers.arxiv_2106_00633.integral_auxOdeSol_eq_zero`,
  `Papers.arxiv_2106_00633.auxOdeSolDeriv_eq_neg_integral`:
  explicit solution $\omega$ and derivative $\omega' \in C_0((0,T);\mathbb{R}^d)$ of the
  auxiliary boundary value problem $-\omega'' = \varphi - a_\varphi$ with $\omega'(0) = \omega'(T)
  = 0$ and $\int_0^T \omega(t)\,\mathrm{d}t = 0$.
- `Papers.arxiv_2106_00633.adjointB`,
  `Papers.arxiv_2106_00633.inner_toLp2_operatorB_eq_adjointB`:
  the Banach-space adjoint $B^* : L^2((0,T);\mathbb{R}^d) \to C_0((0,T);\mathbb{R}^d) \times
  \mathbb{R}^d$ and the pairing identity $\langle \varphi, B(q, c) \rangle_{L^2} =
  \langle B^*\varphi, (q, c) \rangle$.
- `Papers.arxiv_2106_00633.dualCurve`, `Papers.arxiv_2106_00633.dualCurveC0`,
  `Papers.arxiv_2106_00633.norm_dualCurveC0_eq_sSup`,
  `Papers.arxiv_2106_00633.inner_gradF_calK_zero_eq_neg_toC0Dual`:
  the dual curve $t \mapsto \int_0^t K^* \nabla F(Ku)(s)\,\mathrm{d}s$ and its $C_0$ packaging
  when the terminal value at $T$ vanishes.
- `Papers.arxiv_2106_00633.isBVMinimizer_iff_firstOrder`: necessary and sufficient first-order
  optimality conditions for primal BV minimizers.
- `Papers.arxiv_2106_00633.derivMeasure_eq_sum_bvDirac_of_finite_maximizers`,
  `Papers.arxiv_2106_00633.eq_constBV_add_sum_jumpIndicator_of_finite_maximizers`:
  Dirac decomposition of $\bar{u}'$ and piecewise constant decomposition of $\bar{u}$ when the
  dual maximizer set $\{t \in (0,T) : \lVert \bar{p}(t) \rVert = \beta\}$ is finite.
- `Papers.arxiv_2106_00633.obsOp_eq_of_isBVMinimizer`,
  `Papers.arxiv_2106_00633.obsOp_eq_and_dualCurve_eq_of_isBVMinimizer`:
  uniqueness of the optimal observation $K\bar{u}$ and dual curve $\bar{p}$ under strict convexity
  of $F$.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 3.1):

- eq. (3.3), Lemma 3 — `auxOdeSolDeriv`, `auxOdeSol`,
  `hasDerivAt_auxOdeSol`, `auxOdeSolDeriv_zero`, `auxOdeSolDeriv_T`,
  `integral_auxOdeSol_eq_zero`, `auxOdeSolDeriv_eq_neg_integral`, `adjointB`,
  `inner_toLp2_operatorB_eq_adjointB`.
- Theorem 4 — `dualCurve`, `dualCurveC0`, `norm_dualCurveC0_eq_sSup`,
  `inner_gradF_calK_zero_eq_neg_toC0Dual`, `isBVMinimizer_iff_firstOrder`.
- Corollary 5 — `derivMeasure_eq_sum_bvDirac_of_finite_maximizers`,
  `eq_constBV_add_sum_jumpIndicator_of_finite_maximizers`.
- Corollary 6 (lines 468–473 of `SuperfastBV.tex`) —
  `obsOp_eq_of_isBVMinimizer`, `obsOp_eq_and_dualCurve_eq_of_isBVMinimizer`.

Notation note: line 305 prints the distributional derivative pairing with a `+` sign while
Lemma 3 and Theorem 4 use the standard `-` sign; lines
429 and 433 print `L^2`/`\mathbb{R}` for `Y`/`\mathbb{R}^d`, and line 446 omits `1/T` before a
vanishing integral. All formalized statements use the consistent inner-product spaces and signs.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Continuous vanishing-at-endpoints helper and `Lp` integrability -/

section Helpers

private lemma integrableOn_lp2_Ioo {T : ℝ} {d : ℕ}
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioo 0 T) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (Lp.memLp φ).integrable one_le_two

private lemma integrableOn_lp2_Ioc {T : ℝ} {d : ℕ}
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ≤ T) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 t) volume :=
  ((integrableOn_lp2_Ioo φ).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht)

private lemma setIntegral_Ioc_eq_intervalIntegral_indicator {T : ℝ} {d : ℕ}
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in Ioc 0 t, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s =
      ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator (φ : ℝ → EuclideanSpace ℝ (Fin d)) s := by
  rw [intervalIntegral.integral_of_le ht₀, setIntegral_indicator measurableSet_Ioo]
  rcases eq_or_lt_of_le htT with ht_eq | hlt
  · rw [ht_eq, show Ioc 0 T ∩ Ioo 0 T = Ioo 0 T from
      inter_eq_right.mpr (fun _ hs ↦ ⟨hs.1, hs.2.le⟩),
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  · rw [show Ioc 0 t ∩ Ioo 0 T = Ioc 0 t from
      inter_eq_left.mpr fun s hs ↦ ⟨hs.1, hs.2.trans_lt hlt⟩]

private lemma integral_norm_lp2_Ioo_le {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    ∫ s in Ioo 0 T, ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤ Real.sqrt T * ‖φ‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have h_eLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := (φ : ℝ → EuclideanSpace ℝ (Fin d))) (μ := μ) one_le_two (Lp.aestronglyMeasurable φ)
  have h1 : eLpNorm (φ : ℝ → EuclideanSpace ℝ (Fin d)) 1 μ =
      ENNReal.ofReal (∫ s in Ioo 0 T, ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ),
      ← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_lp2_Ioo φ)]
  have h2 : eLpNorm (φ : ℝ → EuclideanSpace ℝ (Fin d)) 2 μ = ENNReal.ofReal ‖φ‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top φ)]
  have hμ : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt T) := by
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity)]
  rw [h1, h2, hμ, ← ENNReal.ofReal_mul (norm_nonneg φ),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg φ) (Real.sqrt_nonneg T))] at h_eLp
  simpa only [mul_comm] using h_eLp

private def c0OfContinuousOnIcc {T : ℝ} {d : ℕ} (hT : 0 < T)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f (Icc 0 T))
    (hf0 : f 0 = 0) (hfT : f T = 0) :
    C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) where
  toFun t := f t
  continuous_toFun := (hf.mono Ioo_subset_Icc_self).domRestrict
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h0⟩ := Metric.continuousWithinAt_iff.mp
      (hf 0 (left_mem_Icc.mpr hT.le)) ε hε
    obtain ⟨δ₂, hδ₂, hT_ball⟩ := Metric.continuousWithinAt_iff.mp
      (hf T (right_mem_Icc.mpr hT.le)) ε hε
    let δ : ℝ := min (min δ₁ δ₂) (T / 3)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
    let K : Set (Ioo (0 : ℝ) T) := {t : Ioo (0 : ℝ) T | (t : ℝ) ∈ Icc δ (T - δ)}
    have hK_sub : Icc δ (T - δ) ⊆ Ioo 0 T := fun x hx ↦
      ⟨hδ.trans_le hx.1, hx.2.trans_lt (sub_lt_self T hδ)⟩
    have hK_img : Subtype.val '' K = Icc δ (T - δ) := by
      ext x
      simp only [K, mem_image, Subtype.exists, mem_Ioo, mem_ofPred_eq, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hK_sub hx, hx⟩⟩
    have hK_comp : IsCompact K :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hK_img ▸ isCompact_Icc)
    refine mem_cocompact.mpr ⟨K, hK_comp, fun t ht ↦ ?_⟩
    have ht_not : ¬ (δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ T - δ) := by simpa [K, mem_Icc] using ht
    change dist (f t) 0 < ε
    rcases lt_or_ge (t : ℝ) δ with hlt | hge
    · have ht_icc : (t : ℝ) ∈ Icc 0 T := Ioo_subset_Icc_self t.2
      have hdist : dist (t : ℝ) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_icc.1]
        exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      simpa only [hf0] using h0 ht_icc hdist
    · have hgt : T - δ < (t : ℝ) := by
        by_contra hle
        exact ht_not ⟨hge, not_lt.mp hle⟩
      have ht_icc : (t : ℝ) ∈ Icc 0 T := Ioo_subset_Icc_self t.2
      have hdist : dist (t : ℝ) T < δ₂ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_icc.2)]
        exact (by linarith : T - (t : ℝ) < δ).trans_le
          ((min_le_left _ _).trans (min_le_right _ _))
      simpa only [hfT] using hT_ball ht_icc hdist

private lemma c0OfContinuousOnIcc_apply {T : ℝ} {d : ℕ} (hT : 0 < T)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f (Icc 0 T))
    (hf0 : f 0 = 0) (hfT : f T = 0) (t : Ioo (0 : ℝ) T) :
    c0OfContinuousOnIcc hT hf hf0 hfT t = f t := by rfl

private lemma norm_c0OfContinuousOnIcc_eq_sSup {T : ℝ} {d : ℕ} (hT : 0 < T)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f (Icc 0 T))
    (hf0 : f 0 = 0) (hfT : f T = 0) :
    ‖c0OfContinuousOnIcc hT hf hf0 hfT‖ = sSup ((fun t ↦ ‖f t‖) '' Icc 0 T) := by
  let g := c0OfContinuousOnIcc hT hf hf0 hfT
  let S : Set ℝ := (fun t ↦ ‖f t‖) '' Icc 0 T
  have hS_ne : S.Nonempty := ⟨‖f 0‖, 0, left_mem_Icc.mpr hT.le, rfl⟩
  have hS_comp : IsCompact S := isCompact_Icc.image_of_continuousOn hf.norm
  have hS_bdd : BddAbove S := hS_comp.bddAbove
  have hS_nn : 0 ≤ sSup S :=
    (norm_nonneg (f 0)).trans (le_csSup hS_bdd ⟨0, left_mem_Icc.mpr hT.le, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le hS_nn).mpr fun t ↦ ?_
    rw [c0OfContinuousOnIcc_apply]
    exact le_csSup hS_bdd ⟨t, Ioo_subset_Icc_self t.2, rfl⟩
  · obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hf.norm
    refine csSup_le hS_ne ?_
    rintro _ ⟨t, ht_mem, rfl⟩
    refine (ht₀_max ht_mem).trans ?_
    change ‖f t₀‖ ≤ ‖g‖
    rcases eq_or_lt_of_le ht₀_mem.1 with ht₀_0 | h0
    · rw [← ht₀_0, hf0, norm_zero]; exact norm_nonneg g
    · rcases eq_or_lt_of_le ht₀_mem.2 with ht₀_T | hT_lt
      · rw [ht₀_T, hfT, norm_zero]; exact norm_nonneg g
      · rw [← c0OfContinuousOnIcc_apply hT hf hf0 hfT ⟨t₀, h0, hT_lt⟩]
        exact g.norm_coe_le_norm ⟨t₀, h0, hT_lt⟩

private lemma norm_le_norm_c0OfContinuousOnIcc {T : ℝ} {d : ℕ} (hT : 0 < T)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f (Icc 0 T))
    (hf0 : f 0 = 0) (hfT : f T = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ ‖c0OfContinuousOnIcc hT hf hf0 hfT‖ := by
  rw [norm_c0OfContinuousOnIcc_eq_sSup hT hf hf0 hfT]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨t, ht, rfl⟩

end Helpers

/-! ### 2. Auxiliary ODE solution and characterization of `B*` -/

section AdjointB

private def auxOdeDerivFun {T : ℝ} {d : ℕ}
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (t / T) • (∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s) -
    ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator (φ : ℝ → EuclideanSpace ℝ (Fin d)) s

private lemma continuous_auxOdeDerivFun {T : ℝ} {d : ℕ}
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    Continuous (auxOdeDerivFun φ) := by
  have hint : Integrable ((Ioo 0 T).indicator (φ : ℝ → EuclideanSpace ℝ (Fin d))) volume :=
    (integrableOn_lp2_Ioo φ).integrable_indicator measurableSet_Ioo
  exact ((continuous_id.div_const T).smul continuous_const).sub (hint.continuous_primitive 0)

private lemma auxOdeDerivFun_zero {T : ℝ} {d : ℕ}
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    auxOdeDerivFun φ 0 = 0 := by
  simp [auxOdeDerivFun]

private lemma auxOdeDerivFun_T {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    auxOdeDerivFun φ T = 0 := by
  simp only [auxOdeDerivFun, div_self hT.ne', one_smul]
  rw [← setIntegral_Ioc_eq_intervalIntegral_indicator φ hT.le le_rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, sub_self]

/-- Continuous vanishing-at-endpoints derivative $\omega' \in C_0((0,T); \mathbb{R}^d)$ solving
the auxiliary problem $-\omega'' = \varphi - a_\varphi$ with $\omega'(0) = \omega'(T) = 0$. -/
def auxOdeSolDeriv {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  c0OfContinuousOnIcc hT (continuous_auxOdeDerivFun φ).continuousOn
    (auxOdeDerivFun_zero φ) (auxOdeDerivFun_T hT φ)

theorem auxOdeSolDeriv_apply {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    (t : Ioo (0 : ℝ) T) :
    auxOdeSolDeriv hT φ t =
      ((t : ℝ) / T) • (∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s) -
        ∫ s in Ioc 0 (t : ℝ), (φ : ℝ → EuclideanSpace ℝ (Fin d)) s := by
  rw [auxOdeSolDeriv, c0OfContinuousOnIcc_apply, auxOdeDerivFun,
    ← setIntegral_Ioc_eq_intervalIntegral_indicator φ t.2.1.le t.2.2.le]

/-- Integrated auxiliary ODE formula $\omega'(t) = -\int_0^t (\varphi(s) - a_\varphi)\,ds$. -/
theorem auxOdeSolDeriv_eq_neg_integral {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    (t : Ioo (0 : ℝ) T) :
    auxOdeSolDeriv hT φ t =
      -∫ s in Ioc 0 (t : ℝ),
        ((φ : ℝ → EuclideanSpace ℝ (Fin d)) s -
          T⁻¹ • ∫ r in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) r) := by
  rw [auxOdeSolDeriv_apply]
  let aφ : EuclideanSpace ℝ (Fin d) :=
    T⁻¹ • ∫ r in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) r
  have hlt : volume (Ioc 0 (t : ℝ)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  rw [integral_sub (integrableOn_lp2_Ioc φ t.2.2.le) (integrableOn_const hlt), setIntegral_const,
    Real.volume_real_Ioc_of_le t.2.1.le, sub_zero, neg_sub, smul_smul, div_eq_mul_inv]

/-- Solution $\omega : \mathbb{R} \to \mathbb{R}^d$ of the mean-zero Neumann auxiliary ODE
$-\omega'' = \varphi - a_\varphi$ with $\omega'(0) = \omega'(T) = 0$ and $\int_0^T \omega = 0$. -/
def auxOdeSol {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (∫ s in (0 : ℝ)..t,
    ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ) s) -
    T⁻¹ • ∫ r in Ioo 0 T,
      ∫ s in (0 : ℝ)..r,
        ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ) s

theorem auxOdeSol_def {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    auxOdeSol hT φ t =
      (∫ s in (0 : ℝ)..t,
        ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ) s) -
        T⁻¹ • ∫ r in Ioo 0 T,
          ∫ s in (0 : ℝ)..r,
            ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ) s := by rfl

private lemma hasDerivAt_auxOdeSol_extendZero {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    HasDerivAt (auxOdeSol hT φ)
      (ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ) t) t := by
  let g := ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ)
  have hg_cont : Continuous g := map_continuous g
  have h_eq : auxOdeSol hT φ = fun x ↦ (∫ s in (0 : ℝ)..x, g s) -
      T⁻¹ • ∫ r in Ioo 0 T, ∫ s in (0 : ℝ)..r, g s := by
    funext x; exact auxOdeSol_def hT φ x
  rw [h_eq]
  exact (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.sub_const _

/-- At every interior point `t ∈ Ioo 0 T`, `auxOdeSol hT φ` has derivative
`auxOdeSolDeriv hT φ ⟨t, ht⟩`. -/
theorem hasDerivAt_auxOdeSol {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (auxOdeSol hT φ) (auxOdeSolDeriv hT φ ⟨t, ht⟩) t := by
  simpa only [ZeroAtInftyContinuousMap.extendZero_apply_of_mem isOpen_Ioo _ ht] using
    hasDerivAt_auxOdeSol_extendZero hT φ t

/-- Left Neumann boundary condition $\omega'(0) = 0$. -/
theorem auxOdeSolDeriv_zero {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    deriv (auxOdeSol hT φ) 0 = 0 := by
  have hd := hasDerivAt_auxOdeSol_extendZero hT φ 0
  rw [ZeroAtInftyContinuousMap.extendZero_apply_of_notMem isOpen_Ioo _ (by simp)] at hd
  exact hd.deriv

/-- Right Neumann boundary condition $\omega'(T) = 0$. -/
theorem auxOdeSolDeriv_T {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    deriv (auxOdeSol hT φ) T = 0 := by
  have hd := hasDerivAt_auxOdeSol_extendZero hT φ T
  rw [ZeroAtInftyContinuousMap.extendZero_apply_of_notMem isOpen_Ioo _ (by simp)] at hd
  exact hd.deriv

/-- The mean value of `auxOdeSol hT φ` over `(0, T)` vanishes:
`∫ t in Ioo 0 T, auxOdeSol hT φ t = 0`. -/
theorem integral_auxOdeSol_eq_zero {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, auxOdeSol hT φ t = 0 := by
  let g := ZeroAtInftyContinuousMap.extendZero isOpen_Ioo (auxOdeSolDeriv hT φ)
  let Fprim : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hF_cont : Continuous Fprim :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((map_continuous g).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  have hF_int : IntegrableOn Fprim (Ioo 0 T) volume :=
    hF_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h_eq : auxOdeSol hT φ = fun t ↦ Fprim t - T⁻¹ • ∫ r in Ioo 0 T, Fprim r := by
    funext t; exact auxOdeSol_def hT φ t
  rw [h_eq, integral_sub hF_int (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
    Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_smul, mul_inv_cancel₀ hT.ne', one_smul,
    sub_self]

private lemma norm_auxOdeSolDeriv_le {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    ‖auxOdeSolDeriv hT φ‖ ≤ (2 * Real.sqrt T) * ‖φ‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le
    (mul_nonneg (by positivity) (norm_nonneg φ))).mpr fun t ↦ ?_
  rw [auxOdeSolDeriv_apply]
  have h1 : ‖((t : ℝ) / T) • (∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s)‖ ≤
      Real.sqrt T * ‖φ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg t.2.1.le hT.le)]
    calc ((t : ℝ) / T) * ‖∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖
        ≤ 1 * ∫ s in Ioo 0 T, ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
          mul_le_mul ((div_le_one hT).mpr t.2.2.le) (norm_integral_le_integral_norm _)
            (norm_nonneg _) zero_le_one
      _ ≤ Real.sqrt T * ‖φ‖ := by rw [one_mul]; exact integral_norm_lp2_Ioo_le hT φ
  have h2 : ‖∫ s in Ioc 0 (t : ℝ), (φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤
      Real.sqrt T * ‖φ‖ := by
    calc ‖∫ s in Ioc 0 (t : ℝ), (φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖
        ≤ ∫ s in Ioc 0 (t : ℝ), ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 T, ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
          setIntegral_mono_set
            ((integrableOn_lp2_Ioo φ).congr_set_ae Ioo_ae_eq_Ioc.symm).norm
            (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right t.2.2.le hx)
      _ = ∫ s in Ioo 0 T, ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm
      _ ≤ Real.sqrt T * ‖φ‖ := integral_norm_lp2_Ioo_le hT φ
  calc ‖((t : ℝ) / T) • (∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s) -
        ∫ s in Ioc 0 (t : ℝ), (φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖
      ≤ ‖((t : ℝ) / T) • (∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s)‖ +
          ‖∫ s in Ioc 0 (t : ℝ), (φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := norm_sub_le _ _
    _ ≤ Real.sqrt T * ‖φ‖ + Real.sqrt T * ‖φ‖ := add_le_add h1 h2
    _ = (2 * Real.sqrt T) * ‖φ‖ := by ring

/-- Banach-space adjoint operator
$B^* : L^2((0,T); \mathbb{R}^d) \to C_0((0,T); \mathbb{R}^d) \times \mathbb{R}^d$
given by $B^* \varphi = (\omega', \int_0^T \varphi(s)\,\mathrm{d}s)$. -/
def adjointB {T : ℝ} {d : ℕ} (hT : 0 < T) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ]
      C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  ({ toFun := fun φ ↦
        (auxOdeSolDeriv hT φ, ∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s)
     map_add' := fun φ₁ φ₂ ↦ by
       refine Prod.ext (ZeroAtInftyContinuousMap.ext fun t ↦ ?_) ?_
       · simp only [Prod.fst_add, auxOdeSolDeriv_apply, FunLike.coe_add, Pi.add_apply]
         have h1 : ∫ s in Ioo 0 T, ((φ₁ + φ₂ : Lp _ 2 _) : ℝ → _) s =
             (∫ s in Ioo 0 T, (φ₁ : ℝ → _) s) + ∫ s in Ioo 0 T, (φ₂ : ℝ → _) s := by
           rw [integral_congr_ae (Lp.coeFn_add φ₁ φ₂)]
           exact integral_add (integrableOn_lp2_Ioo φ₁) (integrableOn_lp2_Ioo φ₂)
         have h2 : ∫ s in Ioc 0 (t : ℝ), ((φ₁ + φ₂ : Lp _ 2 _) : ℝ → _) s =
             (∫ s in Ioc 0 (t : ℝ), (φ₁ : ℝ → _) s) + ∫ s in Ioc 0 (t : ℝ), (φ₂ : ℝ → _) s := by
           have hsub : volume.restrict (Ioc 0 (t : ℝ)) ≤ volume.restrict (Ioo 0 T) :=
             Measure.restrict_mono (s := Ioc 0 (t : ℝ)) (s' := Ioo 0 T)
               (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt t.2.2⟩) le_rfl
           rw [integral_congr_ae ((Lp.coeFn_add φ₁ φ₂).filter_mono (ae_mono hsub))]
           exact integral_add (integrableOn_lp2_Ioc φ₁ t.2.2.le)
             (integrableOn_lp2_Ioc φ₂ t.2.2.le)
         rw [h1, h2, smul_add]
         abel
       · rw [Prod.snd_add, integral_congr_ae (Lp.coeFn_add φ₁ φ₂)]
         exact integral_add (integrableOn_lp2_Ioo φ₁) (integrableOn_lp2_Ioo φ₂)
     map_smul' := fun r φ ↦ by
       refine Prod.ext (ZeroAtInftyContinuousMap.ext fun t ↦ ?_) ?_
       · simp only [Prod.smul_fst, auxOdeSolDeriv_apply, FunLike.coe_smul, Pi.smul_apply,
           RingHom.id_apply]
         have h1 : ∫ s in Ioo 0 T, ((r • φ : Lp _ 2 _) : ℝ → _) s =
             r • ∫ s in Ioo 0 T, (φ : ℝ → _) s := by
           rw [integral_congr_ae (Lp.coeFn_smul r φ)]
           simpa only [Pi.smul_apply] using integral_smul r (φ : ℝ → EuclideanSpace ℝ (Fin d))
         have h2 : ∫ s in Ioc 0 (t : ℝ), ((r • φ : Lp _ 2 _) : ℝ → _) s =
             r • ∫ s in Ioc 0 (t : ℝ), (φ : ℝ → _) s := by
           have hsub : volume.restrict (Ioc 0 (t : ℝ)) ≤ volume.restrict (Ioo 0 T) :=
             Measure.restrict_mono (s := Ioc 0 (t : ℝ)) (s' := Ioo 0 T)
               (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt t.2.2⟩) le_rfl
           rw [integral_congr_ae ((Lp.coeFn_smul r φ).filter_mono (ae_mono hsub))]
           simpa only [Pi.smul_apply] using integral_smul r (φ : ℝ → EuclideanSpace ℝ (Fin d))
         rw [h1, h2, smul_comm, smul_sub]
       · rw [Prod.smul_snd, RingHom.id_apply, integral_congr_ae (Lp.coeFn_smul r φ)]
         simpa only [Pi.smul_apply] using
           integral_smul r (φ : ℝ → EuclideanSpace ℝ (Fin d)) } :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →ₗ[ℝ]
      C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)).mkContinuous
    (2 * Real.sqrt T) fun φ ↦ by
      change max ‖auxOdeSolDeriv hT φ‖ ‖∫ s in Ioo 0 T, (φ : ℝ → _) s‖ ≤
        (2 * Real.sqrt T) * ‖φ‖
      refine max_le (norm_auxOdeSolDeriv_le hT φ) ?_
      calc ‖∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖
          ≤ ∫ s in Ioo 0 T, ‖(φ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ Real.sqrt T * ‖φ‖ := integral_norm_lp2_Ioo_le hT φ
        _ ≤ (2 * Real.sqrt T) * ‖φ‖ := by
            nlinarith [Real.sqrt_nonneg T, norm_nonneg φ]

theorem adjointB_def {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    adjointB hT φ =
      (auxOdeSolDeriv hT φ, ∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s) := by rfl

@[simp]
theorem adjointB_apply {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    adjointB hT φ =
      (auxOdeSolDeriv hT φ, ∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s) := by rfl

private lemma integral_inner_cumulativeMeasure_sub_meanValue_eq {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) (q : BVMeas T d) :
    (∫ t in Ioo 0 T, ⟪(φ : ℝ → EuclideanSpace ℝ (Fin d)) t -
        T⁻¹ • ∫ s in Ioo 0 T, (φ : ℝ → EuclideanSpace ℝ (Fin d)) s,
      cumulativeMeasure 0 T q t⟫_ℝ) =
      VectorMeasure.toC0Dual q (adjointB hT φ).1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let qm : VectorMeasure (Ioo (0 : ℝ) T) E := (q : VectorMeasure (Ioo (0 : ℝ) T) E)
  let aφ : E := T⁻¹ • ∫ s in Ioo 0 T, (φ : ℝ → E) s
  have hφ_int : Integrable (φ : ℝ → E) μ := integrableOn_lp2_Ioo φ
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ_signed_fin : IsFiniteMeasure μ.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]; exact hμ_fin
  let g : ℝ → E := fun t ↦ (φ : ℝ → E) t - aφ
  let f : ℝ → Ioo (0 : ℝ) T → E := fun t s ↦ if (s : ℝ) < t then g t else 0
  have hg_int : Integrable g μ := hφ_int.sub (integrableOn_const measure_Ioo_lt_top.ne)
  have hf_meas : MeasurableSet {p : ℝ × Ioo (0 : ℝ) T | (p.2 : ℝ) < p.1} :=
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet
  have hf_int :
      Integrable (Function.uncurry f) (μ.toSignedMeasure.variation.prod qm.variation) := by
    rw [Measure.variation_toSignedMeasure]
    have h_prod : Integrable (fun p : ℝ × Ioo (0 : ℝ) T ↦ g p.1) (μ.prod qm.variation) :=
      hg_int.comp_fst qm.variation
    exact (h_prod.indicator hf_meas).congr (ae_of_all _ fun ⟨t, s⟩ ↦ by
      simp [Function.uncurry, f, indicator])
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let C_bil : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let A_bil : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have h_compat : ∀ (x y : E) (z : ℝ), C_bil (B x y) z = B (A_bil x z) y := fun x y z ↦ by
    dsimp only [C_bil, B, A_bil]
    rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, mul_comm]
  have hswap := VectorMeasure.integral_integral_swap (μ := μ.toSignedMeasure) (ν := qm)
    (B := B) (C := C_bil) (A := A_bil) (D := B) hf_int h_compat
  have h_lhs : ∫ᵛ t, ∫ᵛ s, f t s ∂[B; qm] ∂[C_bil; μ.toSignedMeasure] =
      ∫ t in Ioo 0 T, ⟪g t, cumulativeMeasure 0 T q t⟫_ℝ := by
    rw [VectorMeasure.integral_mul_toSignedMeasure]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have h_ind : f t = ({s : Ioo (0 : ℝ) T | (s : ℝ) < t}).indicator (fun _ ↦ g t) := by
      ext s; simp [f, indicator]
    have hm_set : MeasurableSet {s : Ioo (0 : ℝ) T | (s : ℝ) < t} :=
      measurableSet_Iio.preimage measurable_subtype_coe
    rw [h_ind, VectorMeasure.integral_indicator_const _ hm_set]
    dsimp only [B]
    rw [innerSL_apply_apply, ← cumulativeMeasure_def 0 T q t]
  have h_rhs : ∫ᵛ s, ∫ᵛ t, f t s ∂[A_bil; μ.toSignedMeasure] ∂[B; qm] =
      VectorMeasure.toC0Dual q (adjointB hT φ).1 := by
    have hg_tot : ∫ t in Ioo 0 T, g t = 0 := by
      dsimp only [g, aφ]
      rw [integral_sub hφ_int (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
        Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_smul, mul_inv_cancel₀ hT.ne',
        one_smul, sub_self]
    have h_inner : ∀ s : Ioo (0 : ℝ) T,
        ∫ᵛ t, f t s ∂[A_bil; μ.toSignedMeasure] = (adjointB hT φ).1 s := fun s ↦ by
      rw [show A_bil = (ContinuousLinearMap.lsmul ℝ ℝ).flip from rfl,
        VectorMeasure.integral_toSignedMeasure]
      have h_ind : (fun t ↦ f t s) = (Ioi (s : ℝ)).indicator g := by
        ext t; simp [f, indicator]
      have h_inter : Ioo 0 T ∩ Ioi (s : ℝ) = Ioo (s : ℝ) T := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, htb⟩, hst⟩ ↦ ⟨hst, htb⟩,
          fun ⟨hst, htb⟩ ↦ ⟨⟨s.2.1.trans hst, htb⟩, hst⟩⟩
      rw [h_ind, setIntegral_indicator measurableSet_Ioi, h_inter]
      have hg_ioc : IntegrableOn g (Ioc 0 T) volume :=
        (show IntegrableOn g (Ioo 0 T) volume from hg_int).congr_set_ae Ioo_ae_eq_Ioc.symm
      have h_union : Ioc 0 (s : ℝ) ∪ Ioc (s : ℝ) T = Ioc 0 T := by
        ext t; simp only [mem_union, mem_Ioc]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans s.2.2.le⟩)
            (fun h2 ↦ ⟨s.2.1.trans h2.1, h2.2⟩),
          fun ⟨h0, hT'⟩ ↦ (le_or_gt t s).imp (fun hs ↦ ⟨h0, hs⟩) (fun hs ↦ ⟨hs, hT'⟩)⟩
      have h_part : (∫ t in Ioc 0 (s : ℝ), g t) + ∫ t in Ioo (s : ℝ) T, g t =
          ∫ t in Ioo 0 T, g t := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc, ← h_union]
        exact (setIntegral_union
          (Set.disjoint_left.mpr fun t h1 h2 ↦ not_le.mpr (mem_Ioc.mp h2).1 (mem_Ioc.mp h1).2)
          measurableSet_Ioc (hg_ioc.mono_set (Ioc_subset_Ioc_right s.2.2.le))
          (hg_ioc.mono_set (Ioc_subset_Ioc_left s.2.1.le))).symm
      have h_neg : ∫ t in Ioo (s : ℝ) T, g t = -∫ t in Ioc 0 (s : ℝ), g t := by
        rw [hg_tot] at h_part
        exact eq_neg_of_add_eq_zero_right h_part
      rw [h_neg, adjointB_apply]
      exact (auxOdeSolDeriv_eq_neg_integral hT φ s).symm
    simp_rw [h_inner]
    rw [VectorMeasure.toC0Dual_apply]
  rw [← h_lhs, hswap, h_rhs]

/-- Pairing identity characterizing the Banach-space adjoint `adjointB hT` of
`VectorIntervalBV.operatorB hT`. -/
theorem inner_toLp2_operatorB_eq_adjointB {T : ℝ} {d : ℕ} (hT : 0 < T)
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    (q : BVMeas T d) (c : EuclideanSpace ℝ (Fin d)) :
    ⟪φ, VectorIntervalBV.toLp2 hT (VectorIntervalBV.operatorB hT (q, c))⟫_ℝ =
      VectorMeasure.toC0Dual q (adjointB hT φ).1 + ⟪c, (adjointB hT φ).2⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let m₀ : E := (VectorIntervalBV.cumulativeBV 0 T q).meanValue
  let aφ : E := T⁻¹ • ∫ s in Ioo 0 T, (φ : ℝ → E) s
  have hφ_int : Integrable (φ : ℝ → E) μ := integrableOn_lp2_Ioo φ
  have hcum_int : Integrable (cumulativeMeasure 0 T q) μ :=
    (hasVectorDistributionalDeriv_cumulativeMeasure 0 T q).integrableOn
  have hae : (fun t ↦ ⟪(φ : ℝ → E) t,
        (VectorIntervalBV.toLp2 hT (VectorIntervalBV.operatorB hT (q, c)) : ℝ → E) t⟫_ℝ) =ᵐ[μ]
      fun t ↦ ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t - m₀ + c⟫_ℝ := by
    filter_upwards [VectorIntervalBV.coeFn_toLp2 hT (VectorIntervalBV.operatorB hT (q, c)),
      VectorIntervalBV.coeFn_operatorB hT q c] with t h1 h2
    rw [h1, h2]
  have hi_cum : Integrable (fun t ↦ ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t⟫_ℝ) μ := by
    refine Integrable.mono' (hφ_int.norm.const_mul ‖q‖)
      (hφ_int.aestronglyMeasurable.inner hcum_int.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_cumulativeMeasure_le 0 T q t) (norm_nonneg _))
  have hi_m₀ : Integrable (fun t ↦ ⟪(φ : ℝ → E) t, m₀⟫_ℝ) μ := hφ_int.inner_const m₀
  have hi_c : Integrable (fun t ↦ ⟪(φ : ℝ → E) t, c⟫_ℝ) μ := hφ_int.inner_const c
  have h_split :
      ⟪φ, VectorIntervalBV.toLp2 hT (VectorIntervalBV.operatorB hT (q, c))⟫_ℝ =
        (∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t⟫_ℝ) -
          (∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, m₀⟫_ℝ) +
          ∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, c⟫_ℝ := by
    rw [L2.inner_def, integral_congr_ae hae]
    have h_fn : (fun t ↦ ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t - m₀ + c⟫_ℝ) =
        fun t ↦ (⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t⟫_ℝ -
          ⟪(φ : ℝ → E) t, m₀⟫_ℝ) + ⟪(φ : ℝ → E) t, c⟫_ℝ := by
      ext t; simp only [inner_add_right, inner_sub_right]
    have h_sub_int : Integrable (fun t ↦ ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t⟫_ℝ -
        ⟪(φ : ℝ → E) t, m₀⟫_ℝ) μ := hi_cum.sub hi_m₀
    rw [h_fn, integral_add h_sub_int hi_c, integral_sub hi_cum hi_m₀]
  have h_c_term : ∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, c⟫_ℝ = ⟪c, (adjointB hT φ).2⟫_ℝ := by
    have hcomm : (fun t ↦ ⟪(φ : ℝ → E) t, c⟫_ℝ) = fun t ↦ ⟪c, (φ : ℝ → E) t⟫_ℝ := by
      ext t; exact real_inner_comm _ _
    rw [hcomm, integral_inner hφ_int c, adjointB_apply]
  have h_m₀_term : ∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, m₀⟫_ℝ =
      ∫ t in Ioo 0 T, ⟪aφ, cumulativeMeasure 0 T q t⟫_ℝ := by
    have hm₀_eq : m₀ = T⁻¹ • ∫ t in Ioo 0 T, cumulativeMeasure 0 T q t := by
      dsimp only [m₀]
      rw [VectorIntervalBV.meanValue_def, sub_zero]
      exact congrArg (T⁻¹ • ·)
        (integral_congr_ae (VectorIntervalBV.coeFn_cumulativeBV 0 T q))
    have hcomm : (fun t ↦ ⟪(φ : ℝ → E) t, m₀⟫_ℝ) = fun t ↦ ⟪m₀, (φ : ℝ → E) t⟫_ℝ := by
      ext t; exact real_inner_comm _ _
    rw [hcomm, integral_inner hφ_int m₀, hm₀_eq, real_inner_smul_left, ← real_inner_smul_right,
      real_inner_comm, ← integral_inner hcum_int aφ]
  have h_first :
      (∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t⟫_ℝ) -
        (∫ t in Ioo 0 T, ⟪(φ : ℝ → E) t, m₀⟫_ℝ) =
      VectorMeasure.toC0Dual q (adjointB hT φ).1 := by
    rw [h_m₀_term, ← integral_sub hi_cum (hcum_int.const_inner aφ)]
    have h_sub_eq : (fun t ↦ ⟪(φ : ℝ → E) t, cumulativeMeasure 0 T q t⟫_ℝ -
          ⟪aφ, cumulativeMeasure 0 T q t⟫_ℝ) =
        fun t ↦ ⟪(φ : ℝ → E) t - aφ, cumulativeMeasure 0 T q t⟫_ℝ := by
      ext t; rw [inner_sub_left]
    rw [h_sub_eq]
    exact integral_inner_cumulativeMeasure_sub_meanValue_eq hT φ q
  rw [h_split, h_first, h_c_term]

end AdjointB

/-! ### 3. Dual curve `dualCurve`, `dualCurveC0`, and adjoint pairings -/

section DualCurve

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Dual curve $\bar{p}(t) = \int_0^t K^* \nabla F(K u)(s)\,ds$ associated with `u : BVSpace T d`.
-/
def dualCurve (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ s in Ioc 0 t,
    (K.adjoint (gradF F (obsOp hT K u)) : ℝ → EuclideanSpace ℝ (Fin d)) s

theorem dualCurve_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (t : ℝ) :
    dualCurve hT K F u t =
      ∫ s in Ioc 0 t,
        (K.adjoint (gradF F (obsOp hT K u)) : ℝ → EuclideanSpace ℝ (Fin d)) s := by rfl

/-- At `t = 0`, `dualCurve hT K F u 0 = 0`. -/
@[simp]
theorem dualCurve_zero (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) :
    dualCurve hT K F u 0 = 0 := by
  rw [dualCurve_def, Ioc_self, setIntegral_empty]

/-- At `t = T`, `dualCurve hT K F u T = ∫ s in Ioo 0 T, K^* ∇F(Ku)(s) ds`. -/
theorem dualCurve_T_eq_integral (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) :
    dualCurve hT K F u T =
      ∫ s in Ioo 0 T,
        (K.adjoint (gradF F (obsOp hT K u)) : ℝ → EuclideanSpace ℝ (Fin d)) s := by
  rw [dualCurve_def, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

/-- Continuity of `dualCurve hT K F u` on `[0, T]`. -/
theorem continuousOn_dualCurve (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) :
    ContinuousOn (dualCurve hT K F u) (Icc 0 T) := by
  let ψ := K.adjoint (gradF F (obsOp hT K u))
  have hint : Integrable ((Ioo 0 T).indicator (ψ : ℝ → EuclideanSpace ℝ (Fin d))) volume :=
    (integrableOn_lp2_Ioo ψ).integrable_indicator measurableSet_Ioo
  refine (hint.continuous_primitive 0).continuousOn.congr fun t ht ↦ ?_
  rw [dualCurve_def]
  exact setIntegral_Ioc_eq_intervalIntegral_indicator ψ ht.1 ht.2

/-- When `dualCurve hT K F u T = 0`, package `dualCurve hT K F u` on `(0, T)` as an element of
`C₀(Ioo 0 T, EuclideanSpace ℝ (Fin d))`. -/
def dualCurveC0 (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (hT0 : dualCurve hT K F u T = 0) :
    C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  c0OfContinuousOnIcc hT (continuousOn_dualCurve hT K F u) (dualCurve_zero hT K F u) hT0

@[simp]
theorem dualCurveC0_apply (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (hT0 : dualCurve hT K F u T = 0) (t : Ioo (0 : ℝ) T) :
    dualCurveC0 hT K F u hT0 t = dualCurve hT K F u (t : ℝ) := by rfl

/-- The $C_0$ supremum norm of `dualCurveC0` equals `sSup ((fun t ↦ ‖dualCurve ... t‖) '' Icc 0 T)`.
-/
theorem norm_dualCurveC0_eq_sSup (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (hT0 : dualCurve hT K F u T = 0) :
    ‖dualCurveC0 hT K F u hT0‖ = sSup ((fun t ↦ ‖dualCurve hT K F u t‖) '' Icc 0 T) :=
  norm_c0OfContinuousOnIcc_eq_sSup hT (continuousOn_dualCurve hT K F u)
    (dualCurve_zero hT K F u) hT0

/-- Pointwise bound `‖dualCurve hT K F u t‖ ≤ ‖dualCurveC0 hT K F u hT0‖` on `[0, T]`. -/
theorem norm_dualCurve_le_norm_dualCurveC0 (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (hT0 : dualCurve hT K F u T = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖dualCurve hT K F u t‖ ≤ ‖dualCurveC0 hT K F u hT0‖ :=
  norm_le_norm_c0OfContinuousOnIcc hT (continuousOn_dualCurve hT K F u)
    (dualCurve_zero hT K F u) hT0 ht

/-- Pairing `⟪gradF F (obsOp hT K u), calK hT K (0, c)⟫_ℝ` with a constant offset equals
`⟪c, dualCurve hT K F u T⟫_ℝ`. -/
theorem inner_gradF_calK_zero_left (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (c : EuclideanSpace ℝ (Fin d)) :
    ⟪gradF F (obsOp hT K u), calK hT K (0, c)⟫_ℝ = ⟪c, dualCurve hT K F u T⟫_ℝ := by
  let ψ := K.adjoint (gradF F (obsOp hT K u))
  rw [calK_apply]
  nth_rw 2 [obsOp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left K,
    inner_toLp2_operatorB_eq_adjointB hT ψ 0 c, VectorMeasure.toC0Dual_zero,
    zero_apply, zero_add, adjointB_apply, dualCurve_T_eq_integral]

/-- When `dualCurve hT K F u T = 0`, pairing `gradF F (obsOp hT K u)` with `calK hT K (q, 0)`
equals `-VectorMeasure.toC0Dual q (dualCurveC0 hT K F u hT0)`. -/
theorem inner_gradF_calK_zero_eq_neg_toC0Dual (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (u : BVSpace T d) (hT0 : dualCurve hT K F u T = 0) (q : BVMeas T d) :
    ⟪gradF F (obsOp hT K u), calK hT K (q, 0)⟫_ℝ =
      -VectorMeasure.toC0Dual q (dualCurveC0 hT K F u hT0) := by
  let ψ := K.adjoint (gradF F (obsOp hT K u))
  have hadj_eq : (adjointB hT ψ).1 = -dualCurveC0 hT K F u hT0 := by
    ext t
    rw [adjointB_apply, auxOdeSolDeriv_apply, ← dualCurve_T_eq_integral, hT0, smul_zero, zero_sub,
      FunLike.coe_neg, Pi.neg_apply, dualCurveC0_apply, dualCurve_def]
  rw [calK_apply]
  nth_rw 2 [obsOp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left K,
    inner_toLp2_operatorB_eq_adjointB hT ψ q 0, inner_zero_left, add_zero, hadj_eq, map_neg]

end DualCurve

/-! ### 4. First-order optimality conditions -/

section FirstOrderOptimality

private lemma isBVMinimizer_iff_variational {T : ℝ} {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hT : 0 < T) {β : ℝ} (hβ : 0 ≤ β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (uOpt : BVSpace T d) :
    IsBVMinimizer hT K F β uOpt ↔
      ∀ (q : BVMeas T d) (c : EuclideanSpace ℝ (Fin d)),
        β * ‖uOpt.derivMeasure‖ ≤
          ⟪gradF F (obsOp hT K uOpt),
            calK hT K (q - uOpt.derivMeasure, c - uOpt.meanValue)⟫_ℝ + β * ‖q‖ := by
  rw [isBVMinimizer_iff_sparseMinimizer hT K F β uOpt]
  let q₀ := uOpt.derivMeasure
  let c₀ := uOpt.meanValue
  let y₀ := obsOp hT K uOpt
  have hy₀ : calK hT K (q₀, c₀) = y₀ := by
    rw [calK_apply, VectorIntervalBV.operatorB_derivMeasure_meanValue]
  refine ⟨fun h q c ↦ ?_, fun h ⟨q, c⟩ ↦ ?_⟩
  · let v := calK hT K (q - q₀, c - c₀)
    let φ : ℝ → ℝ := fun t ↦ F (y₀ + t • v)
    have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
    have hγ : HasDerivAt (fun t : ℝ ↦ y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have hf0 : HasFDerivAt F (fderiv ℝ F y₀) (y₀ + (0 : ℝ) • v) := by
      simpa using (hF1 y₀).hasFDerivAt
    have hφ_deriv : HasDerivAt φ ⟪gradF F y₀, v⟫_ℝ 0 := by
      rw [inner_gradF_eq_fderiv]
      exact hf0.comp_hasDerivAt 0 hγ
    have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradF F y₀, v⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), β * (‖q₀‖ - ‖q‖) ≤ slope φ 0 t := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      let pt : BVMeas T d × EuclideanSpace ℝ (Fin d) :=
        (q₀ + t • (q - q₀), c₀ + t • (c - c₀))
      have hmin := h pt
      rw [sparseObjective_def, sparseObjective_def, hy₀] at hmin
      have h_calK : calK hT K pt = y₀ + t • v := by
        have hpt_eq : pt = (q₀, c₀) + t • (q - q₀, c - c₀) := by ext <;> simp [pt]
        rw [hpt_eq, map_add, map_smul, hy₀]
      have h_norm_q : ‖pt.1‖ ≤ (1 - t) * ‖q₀‖ + t * ‖q‖ := by
        have hq_eq : pt.1 = (1 - t) • q₀ + t • q := by
          dsimp only [pt]; module
        rw [hq_eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        · rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      have h_ineq : F y₀ + β * ‖q₀‖ ≤ F (y₀ + t • v) + β * ((1 - t) * ‖q₀‖ + t * ‖q‖) :=
        hmin.trans (by rw [h_calK]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h_norm_q hβ))
      have h_diff : t * (β * (‖q₀‖ - ‖q‖)) ≤ φ t - φ 0 := by
        have hφ0 : φ 0 = F y₀ := by simp [φ]
        have hφt : φ t = F (y₀ + t • v) := rfl
        linarith
      rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
      linarith
    have h_le : β * (‖q₀‖ - ‖q‖) ≤ ⟪gradF F y₀, v⟫_ℝ :=
      ge_of_tendsto hslope_lim h_ev
    linarith
  · rw [sparseObjective_def, sparseObjective_def, hy₀]
    have h_diff_calK : calK hT K (q, c) - y₀ = calK hT K (q - q₀, c - c₀) := by
      rw [← hy₀, ← map_sub]; rfl
    have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
    have hconv := gradF_sub_le hF_conv hF1 y₀ (calK hT K (q, c))
    rw [h_diff_calK] at hconv
    linarith [h q c]

/-- Necessary and sufficient first-order optimality conditions for primal BV minimizers in terms of
the dual curve `dualCurve hT K F uOpt`. -/
theorem isBVMinimizer_iff_firstOrder {T : ℝ} {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (uOpt : BVSpace T d) :
    IsBVMinimizer hT K F β uOpt ↔
      ∃ (hT0 : dualCurve hT K F uOpt T = 0),
        let pOpt := dualCurveC0 hT K F uOpt hT0
        ‖pOpt‖ ∈ @ite (Set ℝ) (uOpt.derivMeasure ≠ 0) (Classical.propDecidable _)
          ({β} : Set ℝ) (Icc 0 β) ∧
          VectorMeasure.toC0Dual uOpt.derivMeasure pOpt = β * ‖uOpt.derivMeasure‖ := by
  classical
  rw [isBVMinimizer_iff_variational hT hβ.le K hF_conv hF_diff uOpt]
  let q₀ := uOpt.derivMeasure
  let c₀ := uOpt.meanValue
  let y₀ := obsOp hT K uOpt
  refine ⟨fun hvar ↦ ?_, ?_⟩
  · have hc_zero : ∀ δc : EuclideanSpace ℝ (Fin d),
        0 ≤ ⟪gradF F y₀, calK hT K (0, δc)⟫_ℝ := fun δc ↦ by
      have h1 := hvar q₀ (c₀ + δc)
      rw [sub_self, add_sub_cancel_left] at h1
      linarith
    have hc_eq : ∀ δc : EuclideanSpace ℝ (Fin d),
        ⟪δc, dualCurve hT K F uOpt T⟫_ℝ = 0 := fun δc ↦ by
      have hpos : 0 ≤ ⟪δc, dualCurve hT K F uOpt T⟫_ℝ := by
        have hc := hc_zero δc
        dsimp only [y₀] at hc
        rwa [inner_gradF_calK_zero_left] at hc
      have hneg : 0 ≤ -⟪δc, dualCurve hT K F uOpt T⟫_ℝ := by
        have hc := hc_zero (-δc)
        dsimp only [y₀] at hc
        rwa [inner_gradF_calK_zero_left, inner_neg_left] at hc
      linarith
    have hT0 : dualCurve hT K F uOpt T = 0 := by
      have hsq : ‖dualCurve hT K F uOpt T‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        exact hc_eq (dualCurve hT K F uOpt T)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    refine ⟨hT0, ?_⟩
    let pOpt := dualCurveC0 hT K F uOpt hT0
    have hq_var : ∀ q : BVMeas T d,
        VectorMeasure.toC0Dual q pOpt - β * ‖q‖ ≤
          VectorMeasure.toC0Dual q₀ pOpt - β * ‖q₀‖ := fun q ↦ by
      have h1 := hvar q c₀
      have hsub : (q - q₀, c₀ - c₀) = (q - q₀, (0 : EuclideanSpace ℝ (Fin d))) := by
        ext <;> simp
      rw [hsub, inner_gradF_calK_zero_eq_neg_toC0Dual hT K F uOpt hT0,
        VectorMeasure.toC0Dual_sub, sub_apply] at h1
      linarith
    have h_pair_eq : VectorMeasure.toC0Dual q₀ pOpt = β * ‖q₀‖ := by
      have h0 := hq_var 0
      rw [VectorMeasure.toC0Dual_zero, zero_apply, norm_zero, mul_zero, sub_zero] at h0
      have h2 := hq_var ((2 : ℝ) • q₀)
      rw [VectorMeasure.toC0Dual_smul, smul_apply, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg (by positivity)] at h2
      linarith
    have h_dual_le : ∀ q : BVMeas T d, VectorMeasure.toC0Dual q pOpt ≤ β * ‖q‖ := fun q ↦ by
      have hq := hq_var q
      rw [h_pair_eq, sub_self] at hq
      linarith
    have hp_le : ‖pOpt‖ ≤ β := by
      refine (ZeroAtInftyContinuousMap.norm_le hβ.le).mpr fun t ↦ ?_
      have hdir := h_dual_le (VectorMeasure.bvDirac t (pOpt t))
      rw [VectorMeasure.toC0Dual_bvDirac_apply, real_inner_self_eq_norm_sq,
        VectorMeasure.norm_bvDirac] at hdir
      rcases eq_or_lt_of_le (norm_nonneg (pOpt t)) with h0 | hpos
      · linarith
      · exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith [sq (‖pOpt t‖)])
    refine ⟨?_, h_pair_eq⟩
    by_cases hq0 : q₀ = 0
    · simp only [q₀, hq0, ne_eq, not_true_eq_false, ↓reduceIte, mem_Icc]
      exact ⟨norm_nonneg pOpt, hp_le⟩
    · simp only [q₀, ne_eq, hq0, not_false_eq_true, ↓reduceIte, mem_singleton_iff]
      have hq0_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq0
      have h_ge : β * ‖q₀‖ ≤ ‖q₀‖ * ‖pOpt‖ := by
        calc β * ‖q₀‖ = VectorMeasure.toC0Dual q₀ pOpt := h_pair_eq.symm
          _ ≤ ‖VectorMeasure.toC0Dual q₀‖ * ‖pOpt‖ :=
              (le_abs_self _).trans ((VectorMeasure.toC0Dual q₀).le_opNorm pOpt)
          _ = ‖q₀‖ * ‖pOpt‖ := by rw [VectorMeasure.norm_toC0Dual]
      have hp_ge : β ≤ ‖pOpt‖ := by
        rw [mul_comm ‖q₀‖ ‖pOpt‖] at h_ge
        exact le_of_mul_le_mul_right h_ge hq0_pos
      exact le_antisymm hp_le hp_ge
  · rintro ⟨hT0, hp_mem, h_pair⟩ q c
    let pOpt := dualCurveC0 hT K F uOpt hT0
    have hp_le : ‖pOpt‖ ≤ β := by
      by_cases hq0 : q₀ = 0
      · simp only [q₀, hq0, ne_eq, not_true_eq_false, ↓reduceIte, mem_Icc] at hp_mem
        exact hp_mem.2
      · simp only [q₀, ne_eq, hq0, not_false_eq_true, ↓reduceIte, mem_singleton_iff] at hp_mem
        exact hp_mem.le
    have hsplit : calK hT K (q - q₀, c - c₀) = calK hT K (q - q₀, 0) + calK hT K (0, c - c₀) := by
      have hp_eq : (q - q₀, c - c₀) = (q - q₀, (0 : EuclideanSpace ℝ (Fin d))) + (0, c - c₀) := by
        ext <;> simp
      rw [hp_eq, map_add]
    rw [hsplit, inner_add_right, inner_gradF_calK_zero_left, hT0, inner_zero_right, add_zero,
      inner_gradF_calK_zero_eq_neg_toC0Dual hT K F uOpt hT0, VectorMeasure.toC0Dual_sub,
      sub_apply]
    have hq_bound : VectorMeasure.toC0Dual q pOpt ≤ β * ‖q‖ := by
      calc VectorMeasure.toC0Dual q pOpt
          ≤ ‖VectorMeasure.toC0Dual q‖ * ‖pOpt‖ :=
            (le_abs_self _).trans ((VectorMeasure.toC0Dual q).le_opNorm pOpt)
        _ = ‖q‖ * ‖pOpt‖ := by rw [VectorMeasure.norm_toC0Dual]
        _ ≤ ‖q‖ * β := mul_le_mul_of_nonneg_left hp_le (norm_nonneg q)
        _ = β * ‖q‖ := mul_comm _ _
    linarith

end FirstOrderOptimality

/-! ### 5. Finite-maximizer support sparsity and uniqueness -/

section SparsityAndUniqueness

/-- Measure sparsity under finite dual maximizers: when the dual curve `pOpt` of a minimizer `uOpt`
attains norm `β` at only a finite set `S ⊆ (0, T)`, `uOpt.derivMeasure` is a nonnegative linear
combination of normalized Dirac measures supported on `S`. -/
theorem derivMeasure_eq_sum_bvDirac_of_finite_maximizers {T : ℝ} {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {uOpt : BVSpace T d} (huOpt : IsBVMinimizer hT K F β uOpt)
    {S : Finset (Ioo (0 : ℝ) T)}
    (hS : {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uOpt (t : ℝ)‖ = β} =
      (S : Set (Ioo (0 : ℝ) T))) :
    uOpt.derivMeasure =
      ∑ t ∈ S, ‖(uOpt.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T)
          (EuclideanSpace ℝ (Fin d))) {t}‖ •
        VectorMeasure.bvDirac t (β⁻¹ • dualCurve hT K F uOpt (t : ℝ)) ∧
      (∀ t ∈ S, ‖β⁻¹ • dualCurve hT K F uOpt (t : ℝ)‖ = 1) ∧
      ‖uOpt.derivMeasure‖ =
        ∑ t ∈ S, ‖(uOpt.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T)
          (EuclideanSpace ℝ (Fin d))) {t}‖ := by
  classical
  obtain ⟨hT0, hp_mem, h_pair⟩ :=
    (isBVMinimizer_iff_firstOrder hT hβ K hF_conv hF_diff uOpt).mp huOpt
  let pOpt := dualCurveC0 hT K F uOpt hT0
  have hp_le : ‖pOpt‖ ≤ β := by
    by_cases hq0 : uOpt.derivMeasure = 0
    · simp only [hq0, ne_eq, not_true_eq_false, ↓reduceIte, mem_Icc] at hp_mem
      exact hp_mem.2
    · simp only [ne_eq, hq0, not_false_eq_true, ↓reduceIte, mem_singleton_iff] at hp_mem
      exact hp_mem.le
  let φ : C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) := β⁻¹ • pOpt
  have hφ_norm : ‖φ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
    exact (mul_le_mul_of_nonneg_left hp_le (inv_nonneg.mpr hβ.le)).trans_eq (inv_mul_cancel₀ hβ.ne')
  have h_eq_norm : ∫ᵛ x, φ x ∂[innerSL ℝ (E := EuclideanSpace ℝ (Fin d));
      (uOpt.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)))] =
      ‖uOpt.derivMeasure‖ := by
    rw [← VectorMeasure.toC0Dual_apply, show φ = β⁻¹ • pOpt from rfl,
      ContinuousLinearMap.map_smul, smul_eq_mul, h_pair, ← mul_assoc, inv_mul_cancel₀ hβ.ne',
      one_mul]
  have hS_lt : ∀ t : Ioo (0 : ℝ) T, t ∉ (S : Set (Ioo (0 : ℝ) T)) → ‖φ t‖ < 1 := fun t ht ↦ by
    have h_ne : ‖dualCurve hT K F uOpt (t : ℝ)‖ ≠ β := by
      intro heq
      exact ht (hS ▸ heq)
    have h_le : ‖dualCurve hT K F uOpt (t : ℝ)‖ ≤ β :=
      (dualCurveC0_apply hT K F uOpt hT0 t ▸ pOpt.norm_coe_le_norm t).trans hp_le
    have h_lt : ‖dualCurve hT K F uOpt (t : ℝ)‖ < β := lt_of_le_of_ne h_le h_ne
    change ‖β⁻¹ • pOpt t‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), dualCurveC0_apply]
    exact (mul_lt_mul_of_pos_left h_lt (inv_pos.mpr hβ)).trans_eq (inv_mul_cancel₀ hβ.ne')
  obtain ⟨_, h_decomp, h_align, h_norm⟩ :=
    VectorMeasure.eq_sum_bvDirac_of_toC0Dual_eq_norm hφ_norm h_eq_norm hS_lt
  refine ⟨?_, fun t ht ↦ ?_, h_norm⟩
  · conv_lhs => rw [h_decomp]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [← VectorMeasure.bvDirac_smul]
    exact congrArg (VectorMeasure.bvDirac t) (h_align t ht)
  · have h_eq_beta : ‖dualCurve hT K F uOpt (t : ℝ)‖ = β := by
      have ht' : t ∈ (S : Set (Ioo (0 : ℝ) T)) := ht
      rw [← hS] at ht'
      exact ht'
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), h_eq_beta, inv_mul_cancel₀ hβ.ne']

/-- Piecewise-constant representation under finite dual maximizers: under the hypotheses of
`derivMeasure_eq_sum_bvDirac_of_finite_maximizers`, `uOpt` is a constant function plus a finite sum
of `VectorIntervalBV.jumpIndicator` step functions supported on `S`. -/
theorem eq_constBV_add_sum_jumpIndicator_of_finite_maximizers {T : ℝ} {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {uOpt : BVSpace T d} (huOpt : IsBVMinimizer hT K F β uOpt)
    {S : Finset (Ioo (0 : ℝ) T)}
    (hS : {t : Ioo (0 : ℝ) T | ‖dualCurve hT K F uOpt (t : ℝ)‖ = β} =
      (S : Set (Ioo (0 : ℝ) T))) :
    ∃ c₀ : EuclideanSpace ℝ (Fin d),
      uOpt = VectorIntervalBV.constBV 0 T c₀ +
        ∑ t ∈ S, VectorIntervalBV.jumpIndicator hT t.2
          (‖(uOpt.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T)
              (EuclideanSpace ℝ (Fin d))) {t}‖ •
            (β⁻¹ • dualCurve hT K F uOpt (t : ℝ))) := by
  classical
  obtain ⟨h_decomp, -, -⟩ :=
    derivMeasure_eq_sum_bvDirac_of_finite_maximizers hT hβ K hF_conv hF_diff huOpt hS
  let v : Ioo (0 : ℝ) T → EuclideanSpace ℝ (Fin d) := fun t ↦
    ‖(uOpt.derivMeasure : VectorMeasure (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))) {t}‖ •
      (β⁻¹ • dualCurve hT K F uOpt (t : ℝ))
  have h_decomp' : uOpt.derivMeasure = ∑ t ∈ S, VectorMeasure.bvDirac t (v t) := by
    rw [h_decomp]
    refine Finset.sum_congr rfl fun t _ ↦ (VectorMeasure.bvDirac_smul t _ _).symm
  have h_rec : uOpt = VectorIntervalBV.operatorB hT (uOpt.derivMeasure, 0) +
      VectorIntervalBV.constBV 0 T uOpt.meanValue := by
    have h1 := VectorIntervalBV.operatorB_derivMeasure_meanValue hT uOpt
    have hsplit : (uOpt.derivMeasure, uOpt.meanValue) =
        (uOpt.derivMeasure, (0 : EuclideanSpace ℝ (Fin d))) + (0, uOpt.meanValue) := by
      ext <;> simp
    have h0c : VectorIntervalBV.operatorB hT (0, uOpt.meanValue) =
        VectorIntervalBV.constBV 0 T uOpt.meanValue := by
      apply (VectorIntervalBV.bvEquivMeasureProd hT).injective
      simp [VectorIntervalBV.bvEquivMeasureProd_apply, hT]
    calc uOpt = VectorIntervalBV.operatorB hT (uOpt.derivMeasure, uOpt.meanValue) := h1.symm
      _ = VectorIntervalBV.operatorB hT (uOpt.derivMeasure, 0) +
          VectorIntervalBV.operatorB hT (0, uOpt.meanValue) := by rw [hsplit, map_add]
      _ = VectorIntervalBV.operatorB hT (uOpt.derivMeasure, 0) +
          VectorIntervalBV.constBV 0 T uOpt.meanValue := by rw [h0c]
  have hB_sum : VectorIntervalBV.operatorB hT (uOpt.derivMeasure, 0) =
      ∑ t ∈ S, (VectorIntervalBV.jumpIndicator hT t.2 (v t) -
        VectorIntervalBV.constBV 0 T (((T - (t : ℝ)) / (T - 0)) • v t)) := by
    rw [h_decomp']
    have h_pair_sum : (∑ t ∈ S, VectorMeasure.bvDirac t (v t), (0 : EuclideanSpace ℝ (Fin d))) =
        ∑ t ∈ S, (VectorMeasure.bvDirac t (v t), (0 : EuclideanSpace ℝ (Fin d))) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [h_pair_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ VectorIntervalBV.operatorB_bvDirac_zero hT t.2 (v t)
  let c₀ : EuclideanSpace ℝ (Fin d) :=
    uOpt.meanValue - ∑ t ∈ S, ((T - (t : ℝ)) / (T - 0)) • v t
  refine ⟨c₀, ?_⟩
  have h_const_sum_aux : ∀ s : Finset (Ioo (0 : ℝ) T),
      VectorIntervalBV.constBV 0 T (∑ t ∈ s, ((T - (t : ℝ)) / (T - 0)) • v t) =
        ∑ t ∈ s, VectorIntervalBV.constBV 0 T (((T - (t : ℝ)) / (T - 0)) • v t) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, VectorIntervalBV.constBV_add, ih]
  have h_const_sum :
      VectorIntervalBV.constBV 0 T c₀ =
        VectorIntervalBV.constBV 0 T uOpt.meanValue -
          ∑ t ∈ S, VectorIntervalBV.constBV 0 T (((T - (t : ℝ)) / (T - 0)) • v t) := by
    dsimp only [c₀]
    rw [VectorIntervalBV.constBV_sub, h_const_sum_aux]
  conv_lhs =>
    rw [h_rec, hB_sum, Finset.sum_sub_distrib]
  rw [h_const_sum]
  change (∑ t ∈ S, VectorIntervalBV.jumpIndicator hT t.2 (v t) -
      ∑ t ∈ S, VectorIntervalBV.constBV 0 T (((T - (t : ℝ)) / (T - 0)) • v t)) +
      VectorIntervalBV.constBV 0 T uOpt.meanValue =
    (VectorIntervalBV.constBV 0 T uOpt.meanValue -
      ∑ t ∈ S, VectorIntervalBV.constBV 0 T (((T - (t : ℝ)) / (T - 0)) • v t)) +
      ∑ t ∈ S, VectorIntervalBV.jumpIndicator hT t.2 (v t)
  abel

/-- Uniqueness of the optimal observation `obsOp hT K u` when `F` is strictly convex. -/
theorem obsOp_eq_of_isBVMinimizer {T : ℝ} {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hT : 0 < T) {β : ℝ} (hβ : 0 ≤ β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F)
    {u₁ u₂ : BVSpace T d}
    (hu₁ : IsBVMinimizer hT K F β u₁) (hu₂ : IsBVMinimizer hT K F β u₂) :
    obsOp hT K u₁ = obsOp hT K u₂ := by
  by_contra hne
  let uMid : BVSpace T d := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  have h_obs : obsOp hT K uMid = (1 / 2 : ℝ) • obsOp hT K u₁ + (1 / 2 : ℝ) • obsOp hT K u₂ := by
    simp only [uMid, map_add, map_smul]
  have hF_lt : F (obsOp hT K uMid) <
      (1 / 2 : ℝ) * F (obsOp hT K u₁) + (1 / 2 : ℝ) * F (obsOp hT K u₂) := by
    rw [h_obs]
    exact hF_strict.2 (mem_univ _) (mem_univ _) hne (by norm_num) (by norm_num) (by norm_num)
  have h_deriv : ‖uMid.derivMeasure‖ ≤
      (1 / 2 : ℝ) * ‖u₁.derivMeasure‖ + (1 / 2 : ℝ) * ‖u₂.derivMeasure‖ := by
    simp only [uMid, VectorIntervalBV.derivMeasure_add, VectorIntervalBV.derivMeasure_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h_obj_lt : bvObjective hT K F β uMid <
      (1 / 2 : ℝ) * bvObjective hT K F β u₁ + (1 / 2 : ℝ) * bvObjective hT K F β u₂ := by
    rw [bvObjective_def, bvObjective_def, bvObjective_def]
    linarith [mul_le_mul_of_nonneg_left h_deriv hβ]
  have h1 : bvObjective hT K F β u₁ ≤ bvObjective hT K F β uMid :=
    (isBVMinimizer_iff hT K F β u₁).mp hu₁ uMid
  have h2 : bvObjective hT K F β u₂ ≤ bvObjective hT K F β uMid :=
    (isBVMinimizer_iff hT K F β u₂).mp hu₂ uMid
  linarith

/-- Uniqueness of optimal observation and dual curve: any two minimizers `u₁, u₂` of
`bvObjective hT K F β` with strictly convex `F` share the same optimal observation
`obsOp hT K u₁ = obsOp hT K u₂` and the same dual curve `dualCurve hT K F u₁ = dualCurve hT K F u₂`.
-/
theorem obsOp_eq_and_dualCurve_eq_of_isBVMinimizer {T : ℝ} {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hT : 0 < T) {β : ℝ} (hβ : 0 ≤ β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F)
    {u₁ u₂ : BVSpace T d}
    (hu₁ : IsBVMinimizer hT K F β u₁) (hu₂ : IsBVMinimizer hT K F β u₂) :
    obsOp hT K u₁ = obsOp hT K u₂ ∧
      ∀ t : ℝ, dualCurve hT K F u₁ t = dualCurve hT K F u₂ t := by
  have h_obs := obsOp_eq_of_isBVMinimizer hT hβ K hF_strict hu₁ hu₂
  refine ⟨h_obs, fun t ↦ ?_⟩
  rw [dualCurve_def, dualCurve_def, h_obs]

end SparsityAndUniqueness

end Papers.arxiv_2106_00633

end
