module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.AsymptoticBoundary
public import Papers.arxiv_2106_04196.ConnectionCoefficients
public import Papers.arxiv_2106_04196.JostSolutions
public import Papers.arxiv_2106_04196.MinimalMaximalOp
public import Papers.arxiv_2106_04196.QuasiResolvent
public import Papers.arxiv_2106_04196.SelfAdjointExtensions

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Semiclassical Analysis in the Limit Circle Case: Wronskian Parametrization

Formalization of the classical Wronskian boundary parametrization $\widetilde{H}_s$ described in
Section 4.5 (Concluding remarks, lines 1045–1054) of D. R. Yafaev, *Semiclassical analysis in the
limit circle case* (`arXiv:2106.04196`), together with the repaired nonvanishing-Wronskian
hypothesis and a genuine-carrier counterexample to the compiled vanishing-Wronskian condition.

## Main declarations

* `Papers.«arxiv-2106.04196».IsRealL2`: real-valued elements of $L^2(\mathbb{R}_+)$.
* `Papers.«arxiv-2106.04196».star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2`:
  for real-valued $u \in \mathcal{D}(H_{\max})$, $s_-(u) = \overline{s_+(u)}$.
* `Papers.«arxiv-2106.04196».tendsto_wronskian_maxOp_of_isRealL2`: asymptotic Wronskian limit
  $\lim_{x\to\infty} p(x)(u'(x)v(x) - u(x)v'(x)) = 2i(s_-(v)s_+(u) - s_+(v)s_-(u))$.
* `Papers.«arxiv-2106.04196».wronskianTestElem`, `Papers.«arxiv-2106.04196».wronskianExtDomain`,
  `Papers.«arxiv-2106.04196».wronskianExtOp`: the combinations $\varkappa_s$, domains
  $\mathcal{D}_s$, and restricted operators $\widetilde{H}_s$ ($s \in \mathbb{R} \cup \{\infty\}$).
* `Papers.«arxiv-2106.04196».isSelfAdjoint_wronskianExtOp_of_ne_zero`,
  `Papers.«arxiv-2106.04196».existsUnique_eq_wronskianExtOp_of_isSelfAdjoint`: repaired
  Coddington–Levinson/Naimark/Schmüdgen parametrization under nonzero limiting Wronskian.
* `Papers.«arxiv-2106.04196».not_all_isSelfAdjoint_of_tendsto_wronskian_zero`,
  `Papers.«arxiv-2106.04196».counterexample_section45_wronskian_zero`: universal refutation and
  genuine-carrier counterexample to the compiled line 1047 condition
  $\lim_{x\to\infty} p(x)(\varrho_1'(x)\varrho_2(x) - \varrho_1(x)\varrho_2'(x)) = 0$.
-/

namespace Papers.arxiv_2106_04196

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology InnerProductSpace LinearPMap

/-! ### 4.5a Real-Valued Maximal-Domain Elements and Asymptotic Wronskian -/

/-- A vector $v \in L^2(\mathbb{R}_+)$ is real-valued if its imaginary part vanishes a.e. on
$(0, \infty)$. -/
def IsRealL2 (v : L2HalfLine) : Prop :=
  ∀ᵐ x ∂halfLineMeasure, ((v : ℝ → ℂ) x).im = 0

theorem isRealL2_def (v : L2HalfLine) :
    IsRealL2 v ↔ ∀ᵐ x ∂halfLineMeasure, ((v : ℝ → ℂ) x).im = 0 :=
  Iff.rfl

theorem isRealL2_add {u v : L2HalfLine} (hu : IsRealL2 u) (hv : IsRealL2 v) :
    IsRealL2 (u + v) := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x hadd hux hvx
  rw [hadd, Pi.add_apply, Complex.add_im, hux, hvx, add_zero]

theorem isRealL2_smul_ofReal (s : ℝ) {v : L2HalfLine} (hv : IsRealL2 v) :
    IsRealL2 ((s : ℂ) • v) := by
  filter_upwards [Lp.coeFn_smul (s : ℂ) v, hv] with x hsmul hvx
  rw [hsmul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hvx, mul_zero, zero_mul, add_zero]

private lemma isRealL2_regPhiL2_zero {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) :
    IsRealL2 (regPhiL2 hcoeff α hl2 0) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    coeFn_regPhiL2_ae hcoeff α hl2 0] with x hx hφ
  have hconj := SturmLiouville.regPhi_conj hcoeff α 0 (Ioi_subset_Ici_self hx)
  simp only [map_zero] at hconj
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  rw [hφ]
  linarith

private lemma conj_toL2HalfLine_eq {u : L2HalfLine} (hu : IsRealL2 u) :
    toL2HalfLine (Complex.conjCLE.toContinuousLinearMap.comp_memLp u) = u := by
  ext1
  filter_upwards [coeFn_toL2HalfLine_ae
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp u), hu] with x huc hux
  change ((toL2HalfLine (Complex.conjCLE.toContinuousLinearMap.comp_memLp u) : L2HalfLine) :
    ℝ → ℂ) x = starRingEnd ℂ ((u : ℝ → ℂ) x) at huc
  rw [huc]
  exact Complex.ext rfl (by simp [hux])

private lemma maxOp_isRealL2 {p q : ℝ → ℝ}
    (α : SturmLiouville.BoundaryParam) {u : (maxOp p q α).domain}
    (hu : IsRealL2 (u : L2HalfLine)) :
    IsRealL2 ((maxOp p q α) u) := by
  let h : L2HalfLine := (maxOp p q α) u
  have hgraph : ((u : L2HalfLine), h) ∈ (maxOp p q α).graph :=
    (maxOp p q α).mem_graph_iff.mpr ⟨u, rfl, rfl⟩
  obtain ⟨ũ, ũ', f, hu_ae, hũ_deriv, hũ'_cont, hbc, hf_int, hw_ae⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp hgraph
  let uc_mem := Complex.conjCLE.toContinuousLinearMap.comp_memLp (u : L2HalfLine)
  let hc_mem := Complex.conjCLE.toContinuousLinearMap.comp_memLp h
  have hpair_conj : IsMaxPair p q α (toL2HalfLine uc_mem) (toL2HalfLine hc_mem) := by
    refine ⟨fun x ↦ starRingEnd ℂ (ũ x), fun x ↦ starRingEnd ℂ (ũ' x),
      fun x ↦ starRingEnd ℂ (f x), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [coeFn_toL2HalfLine_ae uc_mem, hu_ae] with x huc hux
      change ((toL2HalfLine uc_mem : L2HalfLine) : ℝ → ℂ) x =
        starRingEnd ℂ ((u : ℝ → ℂ) x) at huc
      rw [huc, hux]
    · intro x hx
      exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x (hũ_deriv x hx))
    · exact Complex.continuous_conj.comp_continuousOn hũ'_cont
    · exact SturmLiouville.satisfiesBCZero_conj hbc
    · intro b hb
      obtain ⟨hf_b, hf_ftc⟩ := hf_int b hb
      refine ⟨ContinuousLinearMap.integrable_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) hf_b,
        fun x hx ↦ ?_⟩
      have hc := congrArg (starRingEnd ℂ) (hf_ftc x hx)
      simp only [map_sub, map_mul, Complex.conj_ofReal] at hc
      rw [hc]
      exact (ContinuousLinearMap.intervalIntegral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hf_b.mono_set (Set.Icc_subset_Icc_right hx.2)))).symm
    · filter_upwards [coeFn_toL2HalfLine_ae hc_mem, hw_ae] with x hhc hwx
      change ((toL2HalfLine hc_mem : L2HalfLine) : ℝ → ℂ) x = starRingEnd ℂ ((h : ℝ → ℂ) x) at hhc
      rw [hhc, hwx]
      simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal]
  have hc_graph : ((u : L2HalfLine), toL2HalfLine hc_mem) ∈ (maxOp p q α).graph := by
    rw [← conj_toL2HalfLine_eq hu]
    exact (mem_maxOp_graph_iff p q α _ _).mpr hpair_conj
  obtain ⟨y, hy1, hy2⟩ := (maxOp p q α).mem_graph_iff.mp hc_graph
  have hy_eq : y = u := Subtype.ext hy1
  have hh_eq : toL2HalfLine hc_mem = h := by
    dsimp only at hy2; rw [hy_eq] at hy2; exact hy2.symm
  filter_upwards [coeFn_toL2HalfLine_ae hc_mem] with x hhc
  change ((toL2HalfLine hc_mem : L2HalfLine) : ℝ → ℂ) x = starRingEnd ℂ ((h : ℝ → ℂ) x) at hhc
  rw [hh_eq] at hhc
  have him := congrArg Complex.im hhc
  rw [Complex.conj_im] at him
  change ((h : ℝ → ℂ) x).im = 0
  linarith

private lemma inner_im_eq_zero_of_isRealL2 {u v : L2HalfLine}
    (hu : IsRealL2 u) (hv : IsRealL2 v) :
    (⟪u, v⟫_ℂ).im = 0 := by
  have hint : Integrable (fun x ↦ starRingEnd ℂ ((u : ℝ → ℂ) x) * (v : ℝ → ℂ) x)
      halfLineMeasure :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp u).integrable_mul (Lp.memLp v)
  have hconj : starRingEnd ℂ ⟪u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
    have hcomm : starRingEnd ℂ
        (∫ x in Set.Ioi (0 : ℝ), starRingEnd ℂ ((u : ℝ → ℂ) x) * (v : ℝ → ℂ) x) =
        ∫ x in Set.Ioi (0 : ℝ),
          starRingEnd ℂ (starRingEnd ℂ ((u : ℝ → ℂ) x) * (v : ℝ → ℂ) x) :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
    rw [inner_L2HalfLine_eq_integral, hcomm]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hu,
      (ae_restrict_iff' measurableSet_Ioi).mp hv] with x hux hvx hx0
    have hux' : starRingEnd ℂ ((u : ℝ → ℂ) x) = (u : ℝ → ℂ) x :=
      Complex.ext rfl (by simp [hux hx0])
    have hvx' : starRingEnd ℂ ((v : ℝ → ℂ) x) = (v : ℝ → ℂ) x :=
      Complex.ext rfl (by simp [hvx hx0])
    change starRingEnd ℂ (starRingEnd ℂ ((u : ℝ → ℂ) x) * (v : ℝ → ℂ) x) =
      starRingEnd ℂ ((u : ℝ → ℂ) x) * (v : ℝ → ℂ) x
    rw [map_mul, starRingEnd_self_apply, hux', hvx']
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

private lemma quasiResolvent_isRealL2 {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {h : L2HalfLine} (hh : IsRealL2 h) :
    IsRealL2 (quasiResolvent hcoeff α hl2 0 h) := by
  have hfn_real : ∀ x ∈ Set.Ioi (0 : ℝ),
      starRingEnd ℂ (quasiResolventFn p q α 0 h x) = quasiResolventFn p q α 0 h x := by
    intro x hx
    have hφ_int : IntegrableOn (fun y ↦ SturmLiouville.regPhi p q α 0 y * (h : ℝ → ℂ) y)
        (Set.Ioo (0 : ℝ) x) :=
      (integrableOn_regPhi_mul_Ioi hcoeff α hl2 0 h).mono_set Ioo_subset_Ioi_self
    have hθ_int : IntegrableOn (fun y ↦ SturmLiouville.regTheta p q α 0 y * (h : ℝ → ℂ) y)
        (Set.Ioi x) :=
      (integrableOn_regTheta_mul_Ioi hcoeff α hl2 0 h).mono_set (Set.Ioi_subset_Ioi hx.le)
    have hc1 : starRingEnd ℂ
        (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α 0 y * (h : ℝ → ℂ) y) =
        ∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α 0 y * (h : ℝ → ℂ) y := by
      have hcomm : starRingEnd ℂ
          (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α 0 y * (h : ℝ → ℂ) y) =
          ∫ y in Set.Ioo (0 : ℝ) x,
            starRingEnd ℂ (SturmLiouville.regPhi p q α 0 y * (h : ℝ → ℂ) y) :=
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hφ_int).symm
      rw [hcomm]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hh] with y hy hyoo
      have hφy : starRingEnd ℂ (SturmLiouville.regPhi p q α 0 y) =
          SturmLiouville.regPhi p q α 0 y := by
        simpa using SturmLiouville.regPhi_conj hcoeff α 0 (Ioi_subset_Ici_self hyoo.1)
      have hyh : starRingEnd ℂ ((h : ℝ → ℂ) y) = (h : ℝ → ℂ) y :=
        Complex.ext rfl (by simp [hy hyoo.1])
      change starRingEnd ℂ (SturmLiouville.regPhi p q α 0 y * (h : ℝ → ℂ) y) = _
      rw [map_mul, hφy, hyh]
    have hc2 : starRingEnd ℂ
        (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α 0 y * (h : ℝ → ℂ) y) =
        ∫ y in Set.Ioi x, SturmLiouville.regTheta p q α 0 y * (h : ℝ → ℂ) y := by
      have hcomm : starRingEnd ℂ
          (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α 0 y * (h : ℝ → ℂ) y) =
          ∫ y in Set.Ioi x,
            starRingEnd ℂ (SturmLiouville.regTheta p q α 0 y * (h : ℝ → ℂ) y) :=
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hθ_int).symm
      rw [hcomm]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hh] with y hy hyx
      have hy0 : y ∈ Set.Ioi (0 : ℝ) := lt_trans hx hyx
      have hθy : starRingEnd ℂ (SturmLiouville.regTheta p q α 0 y) =
          SturmLiouville.regTheta p q α 0 y := by
        simpa using SturmLiouville.regTheta_conj hcoeff α 0 (Ioi_subset_Ici_self hy0)
      have hyh : starRingEnd ℂ ((h : ℝ → ℂ) y) = (h : ℝ → ℂ) y :=
        Complex.ext rfl (by simp [hy hy0])
      change starRingEnd ℂ (SturmLiouville.regTheta p q α 0 y * (h : ℝ → ℂ) y) = _
      rw [map_mul, hθy, hyh]
    have hθx : starRingEnd ℂ (SturmLiouville.regTheta p q α 0 x) =
        SturmLiouville.regTheta p q α 0 x := by
      simpa using SturmLiouville.regTheta_conj hcoeff α 0 (Ioi_subset_Ici_self hx)
    have hφx : starRingEnd ℂ (SturmLiouville.regPhi p q α 0 x) =
        SturmLiouville.regPhi p q α 0 x := by
      simpa using SturmLiouville.regPhi_conj hcoeff α 0 (Ioi_subset_Ici_self hx)
    rw [quasiResolventFn_apply, map_add, map_mul, map_mul, hθx, hφx, hc1, hc2]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    coeFn_quasiResolvent_ae hcoeff α hl2 0 h] with x hx hq
  rw [hq]
  have him := congrArg Complex.im (hfn_real x hx)
  rw [Complex.conj_im] at him
  linarith

/-- For any real-valued $u \in \mathcal{D}(H_{\max})$, the asymptotic coefficients satisfy
$s_-(u) = \overline{s_+(u)}$. -/
theorem star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {u : (maxOp p q α).domain}
    (hu : IsRealL2 (u : L2HalfLine)) :
    starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ u) =
      asympCoeffMinus hcoeff α hl2 x₀ u := by
  have hφ_real := isRealL2_regPhiL2_zero hcoeff α hl2
  have hh_real := maxOp_isRealL2 α hu
  have hq_real := quasiResolvent_isRealL2 hcoeff α hl2 hh_real
  have hc_im : (⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ).im = 0 :=
    inner_im_eq_zero_of_isRealL2 hφ_real hh_real
  have hdiff_real : IsRealL2 ((u : L2HalfLine) - quasiResolvent hcoeff α hl2 0 ((maxOp p q α) u)) :=
    by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (quasiResolvent hcoeff α hl2 0 ((maxOp p q α) u))]
      exact isRealL2_add hu (by simpa using isRealL2_smul_ofReal (-1 : ℝ) hq_real)
  have hnum_im :
      (⟪regPhiL2 hcoeff α hl2 0,
        (u : L2HalfLine) - quasiResolvent hcoeff α hl2 0 ((maxOp p q α) u)⟫_ℂ).im = 0 :=
    inner_im_eq_zero_of_isRealL2 hφ_real hdiff_real
  have hden_im : (⟪regPhiL2 hcoeff α hl2 0, regPhiL2 hcoeff α hl2 0⟫_ℂ).im = 0 :=
    inner_im_eq_zero_of_isRealL2 hφ_real hφ_real
  have hΓ_im : (quasiResolventCoord hcoeff α hl2 0 (u : L2HalfLine) ((maxOp p q α) u)).im = 0 := by
    rw [quasiResolventCoord_def]
    have hnum_eq : ⟪regPhiL2 hcoeff α hl2 0,
        (u : L2HalfLine) - quasiResolvent hcoeff α hl2 0 ((maxOp p q α) u)⟫_ℂ =
        ((⟪regPhiL2 hcoeff α hl2 0,
          (u : L2HalfLine) - quasiResolvent hcoeff α hl2 0 ((maxOp p q α) u)⟫_ℂ).re : ℂ) :=
      Complex.ext rfl hnum_im
    have hden_eq : ⟪regPhiL2 hcoeff α hl2 0, regPhiL2 hcoeff α hl2 0⟫_ℂ =
        ((⟪regPhiL2 hcoeff α hl2 0, regPhiL2 hcoeff α hl2 0⟫_ℂ).re : ℂ) :=
      Complex.ext rfl hden_im
    rw [hnum_eq, hden_eq, ← Complex.ofReal_div, Complex.ofReal_im]
  have hΓ_conj : starRingEnd ℂ (quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u)) =
      quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u) :=
    Complex.ext rfl (by rw [Complex.conj_im, hΓ_im, neg_zero])
  have hc_conj : starRingEnd ℂ ⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ =
      ⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ :=
    Complex.ext rfl (by rw [Complex.conj_im, hc_im, neg_zero])
  have hsp : starRingEnd ℂ (connSigmaPlus p q α x₀ 0) = connSigmaMinus p q α x₀ 0 := by
    simpa using (connSigmaMinus_eq_star_connSigmaPlus_star hcoeff α x₀ 0).symm
  have htp : starRingEnd ℂ (connTauPlus p q α x₀ 0) = connTauMinus p q α x₀ 0 := by
    simpa using (connTauMinus_eq_star_connTauPlus_star hcoeff α x₀ 0).symm
  rw [asympCoeffPlus_def, asympCoeffMinus_def, map_add, map_mul, map_mul, hΓ_conj, hc_conj,
    hsp, htp]

private lemma eqOn_of_maxOp_rep {u : L2HalfLine} {ũ₁ ũ₁' ũ₂ ũ₂' : ℝ → ℂ}
    (hu₁ : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ₁)
    (hd₁ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ₁ (ũ₁' x) (Set.Ici (0 : ℝ)) x)
    (hu₂ : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ₂)
    (hd₂ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ₂ (ũ₂' x) (Set.Ici (0 : ℝ)) x) :
    Set.EqOn ũ₁ ũ₂ (Set.Ici (0 : ℝ)) ∧ Set.EqOn ũ₁' ũ₂' (Set.Ici (0 : ℝ)) := by
  have heq : Set.EqOn ũ₁ ũ₂ (Set.Ici (0 : ℝ)) :=
    eqOn_Ici_zero_of_ae_eq_halfLine (fun x hx ↦ (hd₁ x hx).continuousWithinAt)
      (fun x hx ↦ (hd₂ x hx).continuousWithinAt) (hu₁.symm.trans hu₂)
  refine ⟨heq, fun x hx ↦ ?_⟩
  rw [← (hd₁ x hx).derivWithin (uniqueDiffOn_Ici 0 x hx),
    ← (hd₂ x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)]
  exact derivWithin_congr heq (heq hx)

/-- **Asymptotic Wronskian limit (Section 4.5, lines 1047 & 1051)**: for any
$u, v \in \mathcal{D}(H_{\max})$ with $v$ real-valued and any $C^1$ representatives $(\tilde{u},
\tilde{u}')$ of $u$ and $(v_1, v_1')$ of $v$ on $[0, \infty)$,
$$\lim_{x \to \infty} p(x)\bigl(\tilde{u}'(x) v_1(x) - \tilde{u}(x) v_1'(x)\bigr)
  = 2i\bigl(s_-(v) s_+(u) - s_+(v) s_-(u)\bigr).$$ -/
theorem tendsto_wronskian_maxOp_of_isRealL2 {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (u v : (maxOp p q α).domain)
    (hv_real : IsRealL2 (v : L2HalfLine))
    {ũ ũ' v₁ v₁' : ℝ → ℂ}
    (hu_ae : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hu_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hv_ae : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] v₁)
    (hv_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v₁ (v₁' x) (Set.Ici (0 : ℝ)) x) :
    Tendsto (fun x ↦ (p x : ℂ) * (ũ' x * v₁ x - ũ x * v₁' x)) atTop
      (𝓝 (2 * Complex.I *
        (asympCoeffMinus hcoeff α hl2 x₀ v * asympCoeffPlus hcoeff α hl2 x₀ u -
          asympCoeffPlus hcoeff α hl2 x₀ v * asympCoeffMinus hcoeff α hl2 x₀ u))) := by
  obtain ⟨u₀, u₀', f_u, hu₀_ae, hu₀_deriv, hu₀'_cont, hbc_u, hf_u, hw_u⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨u, rfl, rfl⟩)
  obtain ⟨v₀, v₀', f_v, hv₀_ae, hv₀_deriv, hv₀'_cont, hbc_v, hf_v, hw_v⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨v, rfl, rfl⟩)
  have hgreen := greens_identity_maxOp hu₀_ae hu₀_deriv hu₀'_cont hbc_u hf_u hw_u
    hv₀_ae hv₀_deriv hv₀'_cont hbc_v hf_v hw_v
  have hgreen_neg :
      Tendsto (fun x ↦ -(p x : ℂ) * (u₀ x * starRingEnd ℂ (v₀' x) -
          u₀' x * starRingEnd ℂ (v₀ x))) atTop
        (𝓝 (-(⟪v.1, (maxOp p q α).toFun u⟫_ℂ - ⟪(maxOp p q α).toFun v, u.1⟫_ℂ))) := by
    simpa only [neg_mul] using hgreen.neg
  have hv₀_real : Set.EqOn (fun x ↦ starRingEnd ℂ (v₀ x)) v₀ (Set.Ici (0 : ℝ)) := by
    refine eqOn_Ici_zero_of_ae_eq_halfLine
      (Complex.continuous_conj.comp_continuousOn fun x hx ↦ (hv₀_deriv x hx).continuousWithinAt)
      (fun x hx ↦ (hv₀_deriv x hx).continuousWithinAt) ?_
    filter_upwards [hv₀_ae, hv_real] with x hvx hrx
    rw [← hvx]
    exact Complex.ext rfl (by simp [hrx])
  have hv₀'_real : Set.EqOn (fun x ↦ starRingEnd ℂ (v₀' x)) v₀' (Set.Ici (0 : ℝ)) := by
    intro x hx
    dsimp only
    have hd1 : HasDerivWithinAt (fun t ↦ starRingEnd ℂ (v₀ t)) (starRingEnd ℂ (v₀' x))
        (Set.Ici (0 : ℝ)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x (hv₀_deriv x hx)
    rw [← hd1.derivWithin (uniqueDiffOn_Ici 0 x hx),
      ← (hv₀_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)]
    exact derivWithin_congr hv₀_real (hv₀_real hx)
  obtain ⟨hu_eq, hu'_eq⟩ := eqOn_of_maxOp_rep hu_ae hu_deriv hu₀_ae hu₀_deriv
  obtain ⟨hv_eq, hv'_eq⟩ := eqOn_of_maxOp_rep hv_ae hv_deriv hv₀_ae hv₀_deriv
  have hlim_eq : -(⟪v.1, (maxOp p q α).toFun u⟫_ℂ - ⟪(maxOp p q α).toFun v, u.1⟫_ℂ) =
      2 * Complex.I *
        (asympCoeffMinus hcoeff α hl2 x₀ v * asympCoeffPlus hcoeff α hl2 x₀ u -
          asympCoeffPlus hcoeff α hl2 x₀ v * asympCoeffMinus hcoeff α hl2 x₀ u) := by
    have hinner := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 v u
    have hs_conj := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀)
      hcoeff α hl2 hv_real
    have hs_conj' : starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ v) =
        asympCoeffPlus hcoeff α hl2 x₀ v := by
      rw [← hs_conj, starRingEnd_self_apply]
    have hsub : -(⟪v.1, (maxOp p q α).toFun u⟫_ℂ - ⟪(maxOp p q α).toFun v, u.1⟫_ℂ) =
        ⟪(maxOp p q α) v, (u : L2HalfLine)⟫_ℂ - ⟪(v : L2HalfLine), (maxOp p q α) u⟫_ℂ := by
      change -(⟪(v : L2HalfLine), (maxOp p q α) u⟫_ℂ -
        ⟪(maxOp p q α) v, (u : L2HalfLine)⟫_ℂ) = _
      exact neg_sub _ _
    rw [hsub, hinner, hs_conj, hs_conj']
  rw [← hlim_eq]
  refine hgreen_neg.congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
  have hv₀r := hv₀_real hx
  have hv₀'r := hv₀'_real hx
  dsimp only at hv₀r hv₀'r
  rw [hu_eq hx, hu'_eq hx, hv_eq hx, hv'_eq hx, hv₀r, hv₀'r]
  ring

/-! ### 4.5b Classical Wronskian Parametrization $\widetilde{H}_s$ (Lines 1045–1054) -/

/-- The family $\varkappa_s$ of test elements in Section 4.5 (line 1049):
$\varkappa_s = s\varrho_1 + \varrho_2$ for $s = \mathrm{some}\; r$ ($r \in \mathbb{R}$), and
$\varkappa_\infty = \varrho_1$ for $s = \mathrm{none}$ ($\infty$). -/
@[expose] def wronskianTestElem {p q : ℝ → ℝ} {α : SturmLiouville.BoundaryParam}
    (ρ₁ ρ₂ : (maxOp p q α).domain) (s : Option ℝ) : (maxOp p q α).domain :=
  s.elim ρ₁ (fun r ↦ (r : ℂ) • ρ₁ + ρ₂)

/-- The boundary-condition domain $\mathcal{D}_\kappa \subset \mathcal{D}(H_{\max})$
(Section 4.5, line 1051) distinguished by the vanishing asymptotic Wronskian condition
$$\lim_{x \to \infty} p(x)\bigl(u'(x)\kappa(x) - u(x)\kappa'(x)\bigr) = 0.$$ -/
@[expose] def wronskianExtDomain (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (κ : (maxOp p q α).domain) : Submodule ℂ L2HalfLine where
  carrier := {u | ∃ _ : u ∈ (maxOp p q α).domain,
    ∃ (ũ ũ' κ₁ κ₁' : ℝ → ℂ),
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ ∧
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x) ∧
      ((κ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] κ₁ ∧
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt κ₁ (κ₁' x) (Set.Ici (0 : ℝ)) x) ∧
      Tendsto (fun x ↦ (p x : ℂ) * (ũ' x * κ₁ x - ũ x * κ₁' x)) atTop (𝓝 0)}
  zero_mem' := by
    obtain ⟨κ₁, κ₁', _, hκ_ae, hκ_deriv, _, _, _, _⟩ :=
      (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨κ, rfl, rfl⟩)
    refine ⟨(maxOp p q α).domain.zero_mem, 0, 0, κ₁, κ₁', Lp.coeFn_zero ℂ 2 halfLineMeasure,
      fun x _ ↦ hasDerivWithinAt_const x (Set.Ici (0 : ℝ)) 0, hκ_ae, hκ_deriv, ?_⟩
    simp
  add_mem' := by
    rintro u v ⟨hu, ũ, ũ', κ₁, κ₁', hu_ae, hu_d, hκ₁_ae, hκ₁_d, hlim_u⟩
      ⟨hv, v₁, v₁', κ₂, κ₂', hv_ae, hv_d, hκ₂_ae, hκ₂_d, hlim_v⟩
    obtain ⟨hκ_eq, hκ'_eq⟩ := eqOn_of_maxOp_rep hκ₁_ae hκ₁_d hκ₂_ae hκ₂_d
    refine ⟨(maxOp p q α).domain.add_mem hu hv, ũ + v₁, ũ' + v₁', κ₁, κ₁', ?_,
      fun x hx ↦ (hu_d x hx).add (hv_d x hx), hκ₁_ae, hκ₁_d, ?_⟩
    · filter_upwards [Lp.coeFn_add u v, hu_ae, hv_ae] with x hadd hux hvx
      change ((u + v : L2HalfLine) : ℝ → ℂ) x = (ũ + v₁) x
      rw [hadd, Pi.add_apply, hux, hvx, Pi.add_apply]
    · have hadd := hlim_u.add hlim_v
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
      simp only [Pi.add_apply]
      rw [hκ_eq hx, hκ'_eq hx]
      ring
  smul_mem' := by
    rintro c u ⟨hu, ũ, ũ', κ₁, κ₁', hu_ae, hu_d, hκ_ae, hκ_d, hlim_u⟩
    refine ⟨(maxOp p q α).domain.smul_mem c hu, c • ũ, c • ũ', κ₁, κ₁', ?_,
      fun x hx ↦ (hu_d x hx).const_smul c, hκ_ae, hκ_d, ?_⟩
    · filter_upwards [Lp.coeFn_smul c u, hu_ae] with x hsmul hux
      change ((c • u : L2HalfLine) : ℝ → ℂ) x = (c • ũ) x
      rw [hsmul, Pi.smul_apply, hux, Pi.smul_apply]
    · have hcmul := hlim_u.const_mul c
      rw [mul_zero] at hcmul
      refine hcmul.congr' ?_
      filter_upwards with x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- The restricted operator $\widetilde{H}_\kappa = H_{\max}|_{\mathcal{D}_\kappa}$
(Section 4.5, line 1053). -/
@[expose] def wronskianExtOp (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (κ : (maxOp p q α).domain) : L2HalfLine →ₗ.[ℂ] L2HalfLine :=
  (maxOp p q α).domRestrict (wronskianExtDomain p q α κ)

theorem mem_wronskianExtDomain_iff {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {κ : (maxOp p q α).domain}
    (hκ_real : IsRealL2 (κ : L2HalfLine)) (u : L2HalfLine) :
    u ∈ wronskianExtDomain p q α κ ↔
      ∃ hu : u ∈ (maxOp p q α).domain,
        asympCoeffMinus hcoeff α hl2 x₀ κ * asympCoeffPlus hcoeff α hl2 x₀ ⟨u, hu⟩ =
          asympCoeffPlus hcoeff α hl2 x₀ κ * asympCoeffMinus hcoeff α hl2 x₀ ⟨u, hu⟩ := by
  constructor
  · rintro ⟨hu, ũ, ũ', κ₁, κ₁', hu_ae, hu_d, hκ_ae, hκ_d, hlim⟩
    refine ⟨hu, ?_⟩
    have hlim' := tendsto_wronskian_maxOp_of_isRealL2 hcoeff htail hflux α hl2
      ⟨u, hu⟩ κ hκ_real hu_ae hu_d hκ_ae hκ_d
    have h0 := tendsto_nhds_unique hlim hlim'
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left h2i)
  · rintro ⟨hu, hrel⟩
    obtain ⟨ũ, ũ', _, hu_ae, hu_d, _, _, _, _⟩ :=
      (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨⟨u, hu⟩, rfl, rfl⟩)
    obtain ⟨κ₁, κ₁', _, hκ_ae, hκ_d, _, _, _, _⟩ :=
      (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨κ, rfl, rfl⟩)
    have hlim' := tendsto_wronskian_maxOp_of_isRealL2 hcoeff htail hflux α hl2
      ⟨u, hu⟩ κ hκ_real hu_ae hu_d hκ_ae hκ_d
    rw [sub_eq_zero.mpr hrel, mul_zero] at hlim'
    exact ⟨hu, ũ, ũ', κ₁, κ₁', hu_ae, hu_d, hκ_ae, hκ_d, hlim'⟩

/-- The asymptotic Wronskian condition reduces $\widetilde{H}_\kappa$ to $H_\omega$ with
$\omega = s_+(\kappa) / s_-(\kappa) \in \mathbb{T}$ whenever $\kappa \notin \mathcal{D}(H_{\min})$.
-/
theorem wronskianExtOp_eq_extOp_of_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {κ : (maxOp p q α).domain}
    (hκ_real : IsRealL2 (κ : L2HalfLine))
    (hκ_ne : asympCoeffMinus hcoeff α hl2 x₀ κ ≠ 0) :
    wronskianExtOp p q α κ =
      extOp hcoeff α hl2 x₀
        (asympCoeffPlus hcoeff α hl2 x₀ κ / asympCoeffMinus hcoeff α hl2 x₀ κ) := by
  let ω := asympCoeffPlus hcoeff α hl2 x₀ κ / asympCoeffMinus hcoeff α hl2 x₀ κ
  have hle1 : wronskianExtOp p q α κ ≤ maxOp p q α := LinearPMap.domRestrict_le
  have hle2 : extOp hcoeff α hl2 x₀ ω ≤ maxOp p q α := extOp_le_maxOp hcoeff α hl2 x₀ ω
  have hdom_eq : (wronskianExtOp p q α κ).domain = (extOp hcoeff α hl2 x₀ ω).domain := by
    ext u
    rw [wronskianExtOp, LinearPMap.domRestrict_domain, Submodule.mem_inf,
      mem_wronskianExtDomain_iff hcoeff htail hflux α hl2 hκ_real, mem_extOp_domain_iff]
    constructor
    · rintro ⟨⟨hu, hrel⟩, _⟩
      refine ⟨hu, ?_⟩
      apply mul_left_cancel₀ hκ_ne
      rw [hrel]
      dsimp only [ω]
      field_simp [hκ_ne]
    · rintro ⟨hu, hbc⟩
      refine ⟨⟨hu, ?_⟩, hu⟩
      rw [hbc]
      dsimp only [ω]
      field_simp [hκ_ne]
  refine le_antisymm ?_ ?_
  · refine ⟨fun u hu ↦ hdom_eq ▸ hu, fun {x y} hxy ↦
      (@hle1.2 x ⟨x.1, hle1.1 x.property⟩ rfl).trans
        (@hle2.2 y ⟨x.1, hle1.1 x.property⟩ hxy.symm).symm⟩
  · refine ⟨fun u hu ↦ hdom_eq.symm ▸ hu, fun {x y} hxy ↦
      (@hle2.2 x ⟨x.1, hle2.1 x.property⟩ rfl).trans
        (@hle1.2 y ⟨x.1, hle2.1 x.property⟩ hxy.symm).symm⟩

private lemma norm_asympCoeffPlus_div_minus_eq_one {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {κ : (maxOp p q α).domain}
    (hκ_real : IsRealL2 (κ : L2HalfLine))
    (hκ_ne : asympCoeffMinus hcoeff α hl2 x₀ κ ≠ 0) :
    ‖asympCoeffPlus hcoeff α hl2 x₀ κ / asympCoeffMinus hcoeff α hl2 x₀ κ‖ = 1 := by
  have hs := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀) hcoeff α hl2 hκ_real
  have hP_ne : asympCoeffPlus hcoeff α hl2 x₀ κ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs; exact hκ_ne hs.symm
  rw [norm_div, ← hs, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hP_ne)]

/-- **Section 4.5 (repaired Coddington–Levinson/Naimark/Schmüdgen parametrization)**:
let $\varrho_1, \varrho_2 \in \mathcal{D}(H_{\max})$ be real-valued with **nonzero** asymptotic
Wronskian limit
$$\lim_{x \to \infty} p(x)\bigl(\varrho_1'(x)\varrho_2(x) - \varrho_1(x)\varrho_2'(x)\bigr) \ne 0.$$
Then for every $s \in \mathbb{R} \cup \{\infty\}$, the restricted operator $\widetilde{H}_s$
is self-adjoint. -/
theorem isSelfAdjoint_wronskianExtOp_of_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ρ₁ ρ₂ : (maxOp p q α).domain}
    (hρ₁_real : IsRealL2 (ρ₁ : L2HalfLine)) (hρ₂_real : IsRealL2 (ρ₂ : L2HalfLine))
    {r₁ r₁' r₂ r₂' : ℝ → ℂ}
    (hρ₁_ae : ((ρ₁ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₁)
    (hρ₁_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₁ (r₁' x) (Set.Ici (0 : ℝ)) x)
    (hρ₂_ae : ((ρ₂ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₂)
    (hρ₂_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₂ (r₂' x) (Set.Ici (0 : ℝ)) x)
    (hwr_nz : ¬Tendsto (fun x ↦ (p x : ℂ) * (r₁' x * r₂ x - r₁ x * r₂' x)) atTop (𝓝 0))
    (s : Option ℝ) :
    IsSelfAdjoint (wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s)) := by
  have hlim := tendsto_wronskian_maxOp_of_isRealL2 hcoeff htail hflux α hl2
    ρ₁ ρ₂ hρ₂_real hρ₁_ae hρ₁_d hρ₂_ae hρ₂_d
  have hdet_ne : asympCoeffMinus hcoeff α hl2 x₀ ρ₂ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
      asympCoeffPlus hcoeff α hl2 x₀ ρ₂ * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlim
    exact hwr_nz hlim
  have hκ_real : IsRealL2 (wronskianTestElem ρ₁ ρ₂ s : L2HalfLine) := by
    cases s with
    | none => exact hρ₁_real
    | some t =>
      change IsRealL2 ((t : ℂ) • (ρ₁ : L2HalfLine) + (ρ₂ : L2HalfLine))
      exact isRealL2_add (isRealL2_smul_ofReal t hρ₁_real) hρ₂_real
  have hκ_ne : asympCoeffMinus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s) ≠ 0 := by
    intro h0
    have h0P : asympCoeffPlus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s) = 0 := by
      have hs := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀)
        hcoeff α hl2 hκ_real
      rw [h0] at hs
      exact star_eq_zero.mp hs
    cases s with
    | none =>
      dsimp only [wronskianTestElem, Option.elim_none] at h0 h0P
      rw [h0P, h0, mul_zero, mul_zero, sub_self] at hdet_ne
      exact hdet_ne rfl
    | some t =>
      dsimp only [wronskianTestElem, Option.elim_some] at h0 h0P
      rw [asympCoeffMinus_add, asympCoeffMinus_smul] at h0
      rw [asympCoeffPlus_add, asympCoeffPlus_smul] at h0P
      apply hdet_ne
      calc asympCoeffMinus hcoeff α hl2 x₀ ρ₂ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
            asympCoeffPlus hcoeff α hl2 x₀ ρ₂ * asympCoeffMinus hcoeff α hl2 x₀ ρ₁
          = ((t : ℂ) * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ + asympCoeffMinus hcoeff α hl2 x₀ ρ₂) *
              asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
            ((t : ℂ) * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ + asympCoeffPlus hcoeff α hl2 x₀ ρ₂) *
              asympCoeffMinus hcoeff α hl2 x₀ ρ₁ := by ring
        _ = 0 := by rw [h0, h0P, zero_mul, zero_mul, sub_self]
  rw [wronskianExtOp_eq_extOp_of_ne_zero hcoeff htail hflux α hl2 hκ_real hκ_ne]
  exact isSelfAdjoint_extOp hcoeff htail hflux α hl2
    (norm_asympCoeffPlus_div_minus_eq_one hcoeff α hl2 hκ_real hκ_ne)

/-- **Section 4.5 (repaired completeness)**: under the nonzero asymptotic Wronskian condition
on real $\varrho_1, \varrho_2 \in \mathcal{D}(H_{\max})$, every self-adjoint extension
$H_{\min} \le H = H^* \le H_{\max}$ coincides with $\widetilde{H}_s$ for a unique
$s \in \mathbb{R} \cup \{\infty\}$ (`Option ℝ`). -/
theorem existsUnique_eq_wronskianExtOp_of_isSelfAdjoint {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ρ₁ ρ₂ : (maxOp p q α).domain}
    (hρ₁_real : IsRealL2 (ρ₁ : L2HalfLine)) (hρ₂_real : IsRealL2 (ρ₂ : L2HalfLine))
    {r₁ r₁' r₂ r₂' : ℝ → ℂ}
    (hρ₁_ae : ((ρ₁ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₁)
    (hρ₁_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₁ (r₁' x) (Set.Ici (0 : ℝ)) x)
    (hρ₂_ae : ((ρ₂ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₂)
    (hρ₂_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₂ (r₂' x) (Set.Ici (0 : ℝ)) x)
    (hwr_nz : ¬Tendsto (fun x ↦ (p x : ℂ) * (r₁' x * r₂ x - r₁ x * r₂' x)) atTop (𝓝 0))
    {H : L2HalfLine →ₗ.[ℂ] L2HalfLine}
    (hmin : minOp hcoeff α ≤ H) (hSA : IsSelfAdjoint H) (hmax : H ≤ maxOp p q α) :
    ∃! s : Option ℝ, H = wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s) := by
  have hlim := tendsto_wronskian_maxOp_of_isRealL2 hcoeff htail hflux α hl2
    ρ₁ ρ₂ hρ₂_real hρ₁_ae hρ₁_d hρ₂_ae hρ₂_d
  have hdet_ne : asympCoeffMinus hcoeff α hl2 x₀ ρ₂ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
      asympCoeffPlus hcoeff α hl2 x₀ ρ₂ * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hlim; exact hwr_nz hlim
  have hκ_real : ∀ s, IsRealL2 (wronskianTestElem ρ₁ ρ₂ s : L2HalfLine) := fun s ↦ by
    cases s with
    | none => exact hρ₁_real
    | some t =>
      change IsRealL2 ((t : ℂ) • (ρ₁ : L2HalfLine) + (ρ₂ : L2HalfLine))
      exact isRealL2_add (isRealL2_smul_ofReal t hρ₁_real) hρ₂_real
  have hκ_ne : ∀ s, asympCoeffMinus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s) ≠ 0 := by
    intro s h0
    have h0P : asympCoeffPlus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s) = 0 := by
      have hs := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀)
        hcoeff α hl2 (hκ_real s)
      rw [h0] at hs
      exact star_eq_zero.mp hs
    cases s with
    | none =>
      dsimp only [wronskianTestElem, Option.elim_none] at h0 h0P
      rw [h0P, h0, mul_zero, mul_zero, sub_self] at hdet_ne; exact hdet_ne rfl
    | some t =>
      dsimp only [wronskianTestElem, Option.elim_some] at h0 h0P
      rw [asympCoeffMinus_add, asympCoeffMinus_smul] at h0
      rw [asympCoeffPlus_add, asympCoeffPlus_smul] at h0P
      apply hdet_ne
      calc asympCoeffMinus hcoeff α hl2 x₀ ρ₂ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
            asympCoeffPlus hcoeff α hl2 x₀ ρ₂ * asympCoeffMinus hcoeff α hl2 x₀ ρ₁
          = ((t : ℂ) * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ + asympCoeffMinus hcoeff α hl2 x₀ ρ₂) *
              asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
            ((t : ℂ) * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ + asympCoeffPlus hcoeff α hl2 x₀ ρ₂) *
              asympCoeffMinus hcoeff α hl2 x₀ ρ₁ := by ring
        _ = 0 := by rw [h0, h0P, zero_mul, zero_mul, sub_self]
  let om (s : Option ℝ) : ℂ :=
    asympCoeffPlus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s) /
      asympCoeffMinus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s)
  have hom_inj : ∀ s₁ s₂, om s₁ = om s₂ → s₁ = s₂ := by
    intro s₁ s₂ heq
    have hcross : asympCoeffPlus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s₁) *
        asympCoeffMinus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s₂) =
        asympCoeffPlus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s₂) *
        asympCoeffMinus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ s₁) := by
      dsimp only [om] at heq
      exact (div_eq_div_iff (hκ_ne s₁) (hκ_ne s₂)).mp heq
    cases s₁ with
    | none =>
      cases s₂ with
      | none => rfl
      | some t =>
        dsimp only [wronskianTestElem, Option.elim_none, Option.elim_some] at hcross
        rw [asympCoeffMinus_add, asympCoeffMinus_smul,
          asympCoeffPlus_add, asympCoeffPlus_smul] at hcross
        exfalso; apply hdet_ne
        linear_combination hcross
    | some t₁ =>
      cases s₂ with
      | none =>
        dsimp only [wronskianTestElem, Option.elim_none, Option.elim_some] at hcross
        rw [asympCoeffMinus_add, asympCoeffMinus_smul,
          asympCoeffPlus_add, asympCoeffPlus_smul] at hcross
        exfalso; apply hdet_ne
        linear_combination -hcross
      | some t₂ =>
        dsimp only [wronskianTestElem, Option.elim_some] at hcross
        rw [asympCoeffMinus_add, asympCoeffMinus_smul, asympCoeffPlus_add, asympCoeffPlus_smul,
          asympCoeffMinus_add, asympCoeffMinus_smul, asympCoeffPlus_add, asympCoeffPlus_smul]
          at hcross
        have hprod : ((t₁ : ℂ) - (t₂ : ℂ)) *
            (asympCoeffMinus hcoeff α hl2 x₀ ρ₂ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
              asympCoeffPlus hcoeff α hl2 x₀ ρ₂ * asympCoeffMinus hcoeff α hl2 x₀ ρ₁) = 0 := by
          linear_combination hcross
        exact congrArg some (Complex.ofReal_injective (sub_eq_zero.mp
          ((mul_eq_zero.mp hprod).resolve_right hdet_ne)))
  obtain ⟨ω, hω, hH_eq⟩ := exists_eq_extOp_of_isSelfAdjoint hcoeff htail hflux α hl2 hmin hSA hmax
  have hω_mul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  have hω_ne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; exact zero_ne_one hω
  have hs_uniq : ∀ s₁ s₂, wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s₁) =
      wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s₂) → s₁ = s₂ := by
    intro s₁ s₂ heq_op
    rw [wronskianExtOp_eq_extOp_of_ne_zero hcoeff htail hflux α hl2 (hκ_real s₁) (hκ_ne s₁),
      wronskianExtOp_eq_extOp_of_ne_zero hcoeff htail hflux α hl2 (hκ_real s₂) (hκ_ne s₂)]
      at heq_op
    apply hom_inj
    obtain ⟨u, huP, huM⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 (om s₁) 1
    have h1 : (u : L2HalfLine) ∈ (extOp hcoeff α hl2 x₀ (om s₁)).domain :=
      (mem_extOp_domain_iff hcoeff α hl2 x₀ (om s₁) u.1).mpr ⟨u.property, by rw [huP, huM, mul_one]⟩
    have h2 : (u : L2HalfLine) ∈ (extOp hcoeff α hl2 x₀ (om s₂)).domain := by
      rw [← heq_op]; exact h1
    obtain ⟨hu_max, hbc⟩ := (mem_extOp_domain_iff hcoeff α hl2 x₀ (om s₂) u.1).mp h2
    have hu' : (⟨u.1, hu_max⟩ : (maxOp p q α).domain) = u := Subtype.ext rfl
    rw [hu', huP, huM, mul_one] at hbc
    exact hbc
  by_cases hinf : asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
      ω * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ = 0
  · have hmain : H = wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ none) := by
      rw [wronskianExtOp_eq_extOp_of_ne_zero hcoeff htail hflux α hl2 (hκ_real none) (hκ_ne none)]
      have hω_eq : ω = om none := by
        have hne := hκ_ne none
        dsimp only [om, wronskianTestElem, Option.elim_none] at hne ⊢
        rw [eq_div_iff hne]
        exact (sub_eq_zero.mp hinf).symm
      rw [hH_eq, hω_eq]
    exact ⟨none, hmain, fun s hs ↦ hs_uniq s none (hs.symm.trans hmain)⟩
  · let d : ℂ := asympCoeffPlus hcoeff α hl2 x₀ ρ₁ - ω * asympCoeffMinus hcoeff α hl2 x₀ ρ₁
    let n : ℂ := -(asympCoeffPlus hcoeff α hl2 x₀ ρ₂ - ω * asympCoeffMinus hcoeff α hl2 x₀ ρ₂)
    let tc : ℂ := n / d
    have htc_mul : tc * d = n := div_mul_cancel₀ n hinf
    have hs1 := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀)
      hcoeff α hl2 hρ₁_real
    have hs2 := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀)
      hcoeff α hl2 hρ₂_real
    have hs1m : starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ ρ₁) =
        asympCoeffPlus hcoeff α hl2 x₀ ρ₁ := by rw [← hs1, starRingEnd_self_apply]
    have hs2m : starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ ρ₂) =
        asympCoeffPlus hcoeff α hl2 x₀ ρ₂ := by rw [← hs2, starRingEnd_self_apply]
    have hd_conj : ω * starRingEnd ℂ d = -d := by
      dsimp only [d]; rw [map_sub, map_mul, hs1, hs1m]
      calc ω * (asympCoeffMinus hcoeff α hl2 x₀ ρ₁ -
              starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ ρ₁)
          = ω * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ -
              (ω * starRingEnd ℂ ω) * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ := by ring
        _ = -d := by rw [hω_mul]; dsimp only [d]; ring
    have hn_conj : ω * starRingEnd ℂ n = -n := by
      dsimp only [n]; rw [map_neg, map_sub, map_mul, hs2, hs2m]
      calc ω * -(asympCoeffMinus hcoeff α hl2 x₀ ρ₂ -
              starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ ρ₂)
          = -ω * asympCoeffMinus hcoeff α hl2 x₀ ρ₂ +
              (ω * starRingEnd ℂ ω) * asympCoeffPlus hcoeff α hl2 x₀ ρ₂ := by ring
        _ = -n := by rw [hω_mul]; dsimp only [n]; ring
    have ht_real : starRingEnd ℂ tc = tc := by
      apply mul_right_cancel₀ (star_ne_zero.mpr hinf)
      apply mul_left_cancel₀ hω_ne
      calc ω * (starRingEnd ℂ tc * starRingEnd ℂ d)
          = ω * starRingEnd ℂ (tc * d) := by rw [map_mul]
        _ = ω * starRingEnd ℂ n := by rw [htc_mul]
        _ = -n := hn_conj
        _ = -(tc * d) := by rw [htc_mul]
        _ = tc * (-d) := by ring
        _ = ω * (tc * starRingEnd ℂ d) := by rw [← hd_conj]; ring
    have him0 : tc.im = 0 := by
      have him := congrArg Complex.im ht_real
      rw [Complex.conj_im] at him
      linarith
    have htc_eq : ((tc.re : ℝ) : ℂ) = tc :=
      Complex.ext rfl (by rw [Complex.ofReal_im, him0])
    have hω_eq : ω = om (some tc.re) := by
      have hne := hκ_ne (some tc.re)
      dsimp only [om, wronskianTestElem, Option.elim_some] at hne ⊢
      rw [eq_div_iff hne, asympCoeffPlus_add, asympCoeffPlus_smul,
        asympCoeffMinus_add, asympCoeffMinus_smul, htc_eq]
      linear_combination -htc_mul
    have hmain : H = wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ (some tc.re)) := by
      rw [wronskianExtOp_eq_extOp_of_ne_zero hcoeff htail hflux α hl2 (hκ_real (some tc.re))
        (hκ_ne (some tc.re)), hH_eq, hω_eq]
    exact ⟨some tc.re, hmain, fun s hs ↦ hs_uniq s (some tc.re) (hs.symm.trans hmain)⟩

/-! ### 4.5c Counterexample to the Compiled Vanishing-Wronskian Condition (Line 1047) -/

/-- **Universal refutation of the compiled Section 4.5 line 1047 hypothesis**:
for **any** regular limit-circle Sturm–Liouville problem and **any** real-valued functions
$\varrho_1, \varrho_2 \in \mathcal{D}(H_{\max})$ satisfying the compiled line 1047 condition
$$\lim_{x \to \infty} p(x)\bigl(\varrho_1'(x)\varrho_2(x) - \varrho_1(x)\varrho_2'(x)\bigr) = 0,$$
there exists $s \in \mathbb{R} \cup \{\infty\}$ (`Option ℝ`) for which $\widetilde{H}_s = H_{\max}$,
which is **not** self-adjoint. -/
theorem not_all_isSelfAdjoint_of_tendsto_wronskian_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ρ₁ ρ₂ : (maxOp p q α).domain}
    (hρ₁_real : IsRealL2 (ρ₁ : L2HalfLine)) (hρ₂_real : IsRealL2 (ρ₂ : L2HalfLine))
    {r₁ r₁' r₂ r₂' : ℝ → ℂ}
    (hρ₁_ae : ((ρ₁ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₁)
    (hρ₁_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₁ (r₁' x) (Set.Ici (0 : ℝ)) x)
    (hρ₂_ae : ((ρ₂ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₂)
    (hρ₂_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₂ (r₂' x) (Set.Ici (0 : ℝ)) x)
    (hwr0 : Tendsto (fun x ↦ (p x : ℂ) * (r₁' x * r₂ x - r₁ x * r₂' x)) atTop (𝓝 0)) :
    ∃ s : Option ℝ,
      wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s) = maxOp p q α ∧
      ¬IsSelfAdjoint (wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s)) := by
  have hlim := tendsto_wronskian_maxOp_of_isRealL2 hcoeff htail hflux α hl2
    ρ₁ ρ₂ hρ₂_real hρ₁_ae hρ₁_d hρ₂_ae hρ₂_d
  have h2i_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdet0 : asympCoeffMinus hcoeff α hl2 x₀ ρ₂ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ -
      asympCoeffPlus hcoeff α hl2 x₀ ρ₂ * asympCoeffMinus hcoeff α hl2 x₀ ρ₁ = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique hlim hwr0)).resolve_left h2i_ne
  have hs1 := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀) hcoeff α hl2 hρ₁_real
  have hs2 := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀) hcoeff α hl2 hρ₂_real
  have hnot_sa_max : ¬IsSelfAdjoint (maxOp p q α) := by
    intro hSA
    have hSA' : (maxOp p q α)† = maxOp p q α := hSA
    have hle : maxOp p q α ≤ minOp hcoeff α := by
      rw [← hSA', minOp_eq_adjoint_maxOp hcoeff α]
    obtain ⟨u, huP, _⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 1 0
    have hu_min : (u : L2HalfLine) ∈ (minOp hcoeff α).domain := hle.1 u.property
    have hP0 := ((mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 u).mp
      hu_min).1
    rw [huP] at hP0
    exact one_ne_zero hP0
  have h_eq_max : ∀ κ : (maxOp p q α).domain, IsRealL2 (κ : L2HalfLine) →
      asympCoeffPlus hcoeff α hl2 x₀ κ = 0 → asympCoeffMinus hcoeff α hl2 x₀ κ = 0 →
      wronskianExtOp p q α κ = maxOp p q α := by
    intro κ hκ_real hP0 hM0
    have hle1 : wronskianExtOp p q α κ ≤ maxOp p q α := LinearPMap.domRestrict_le
    have hdom_eq : (wronskianExtOp p q α κ).domain = (maxOp p q α).domain := by
      ext u
      rw [wronskianExtOp, LinearPMap.domRestrict_domain, Submodule.mem_inf,
        mem_wronskianExtDomain_iff hcoeff htail hflux α hl2 hκ_real]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨⟨hu, by simp [hP0, hM0]⟩, hu⟩⟩
    refine le_antisymm hle1 ⟨fun u hu ↦ hdom_eq.symm ▸ hu, fun {x y} hxy ↦ ?_⟩
    exact (@hle1.2 y x hxy.symm).symm
  by_cases h1 : asympCoeffPlus hcoeff α hl2 x₀ ρ₁ = 0
  · have h1m : asympCoeffMinus hcoeff α hl2 x₀ ρ₁ = 0 := by rw [← hs1, h1, map_zero]
    have hop : wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ none) = maxOp p q α :=
      h_eq_max ρ₁ hρ₁_real h1 h1m
    exact ⟨none, hop, by rwa [hop]⟩
  · let t : ℝ := -((asympCoeffMinus hcoeff α hl2 x₀ ρ₁ *
        asympCoeffPlus hcoeff α hl2 x₀ ρ₂).re /
      ‖asympCoeffPlus hcoeff α hl2 x₀ ρ₁‖ ^ 2)
    have hs1m : starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ ρ₁) =
        asympCoeffPlus hcoeff α hl2 x₀ ρ₁ := by rw [← hs1, starRingEnd_self_apply]
    have him : (asympCoeffMinus hcoeff α hl2 x₀ ρ₁ * asympCoeffPlus hcoeff α hl2 x₀ ρ₂).im = 0 := by
      have hid : asympCoeffMinus hcoeff α hl2 x₀ ρ₁ * asympCoeffPlus hcoeff α hl2 x₀ ρ₂ -
          starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ ρ₁ *
            asympCoeffPlus hcoeff α hl2 x₀ ρ₂) = 0 := by
        rw [map_mul, hs1m, hs2]
        linear_combination -hdet0
      have him' := congrArg Complex.im hid
      rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at him'
      linarith
    have hprod_re : asympCoeffMinus hcoeff α hl2 x₀ ρ₁ * asympCoeffPlus hcoeff α hl2 x₀ ρ₂ =
        ((asympCoeffMinus hcoeff α hl2 x₀ ρ₁ * asympCoeffPlus hcoeff α hl2 x₀ ρ₂).re : ℂ) :=
      Complex.ext rfl him
    have hκ_real : IsRealL2 (wronskianTestElem ρ₁ ρ₂ (some t) : L2HalfLine) := by
      change IsRealL2 ((t : ℂ) • (ρ₁ : L2HalfLine) + (ρ₂ : L2HalfLine))
      exact isRealL2_add (isRealL2_smul_ofReal t hρ₁_real) hρ₂_real
    have hnorm_sq : asympCoeffMinus hcoeff α hl2 x₀ ρ₁ * asympCoeffPlus hcoeff α hl2 x₀ ρ₁ =
        ((‖asympCoeffPlus hcoeff α hl2 x₀ ρ₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hs1, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm_ne : (‖asympCoeffPlus hcoeff α hl2 x₀ ρ₁‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
    have hκP0 : asympCoeffPlus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ (some t)) = 0 := by
      dsimp only [wronskianTestElem, Option.elim_some]
      rw [asympCoeffPlus_add, asympCoeffPlus_smul]
      apply mul_left_cancel₀ (show asympCoeffMinus hcoeff α hl2 x₀ ρ₁ ≠ 0 by
        rw [← hs1]; exact (map_ne_zero (starRingEnd ℂ)).mpr h1)
      rw [mul_zero, mul_add, ← mul_assoc, mul_comm (asympCoeffMinus hcoeff α hl2 x₀ ρ₁) (t : ℂ),
        mul_assoc, hnorm_sq, hprod_re]
      dsimp only [t]
      push_cast
      field_simp [hnorm_ne]; ring
    have hκM0 : asympCoeffMinus hcoeff α hl2 x₀ (wronskianTestElem ρ₁ ρ₂ (some t)) = 0 := by
      have hs := star_asympCoeffPlus_eq_asympCoeffMinus_of_isRealL2 (x₀ := x₀)
        hcoeff α hl2 hκ_real
      rw [← hs, hκP0, map_zero]
    have hop := h_eq_max (wronskianTestElem ρ₁ ρ₂ (some t)) hκ_real hκP0 hκM0
    exact ⟨some t, hop, by rwa [hop]⟩

/-- **Concrete genuine-carrier counterexample to the compiled Section 4.5 line 1047 condition**
(`main.tex`, lines 1045–1054):
for $p(x) = 1$, $q(x) = x^4$ on $(0, \infty)$ with $\alpha = \mathrm{finite}\;0$ and $x_0 = 1$,
taking the linearly independent real functions $\varrho_1 = \varphi_0$ and
$\varrho_2 = \varphi_0 + u_{\min}$ in $\mathcal{D}(H_{\max}) \setminus \mathcal{D}(H_{\min})$,
where $u_{\min} \in \mathcal{D}(H_{00}) \setminus \{0\}$ is a smooth real bump supported in
$(1, 3)$, gives $C^1([0, \infty))$ representatives $(r_1, r_1')$ and $(r_2, r_2')$ agreeing for
$x \ge 3$, so $\lim_{x\to\infty} p(x)(r_1'(x) r_2(x) - r_1(x) r_2'(x)) = 0$, yet there exists
$s \in \mathbb{R} \cup \{\infty\}$ for which $\widetilde{H}_s$ is **not** self-adjoint. -/
theorem counterexample_section45_wronskian_zero :
    let p : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun x ↦ x ^ 4
    let α : SturmLiouville.BoundaryParam := .finite 0
    ∃ (hcoeff : SturmLiouville.IsRegularCoeff p q),
      IsSemiclassicalTailCoeff p q 1 ∧
      HasVanishingAmpFlux p q 1 ∧
      HasL2RegularPair p q α ∧
      ∃ (ρ₁ ρ₂ : (maxOp p q α).domain) (r₁ r₁' r₂ r₂' : ℝ → ℂ),
        IsRealL2 (ρ₁ : L2HalfLine) ∧ IsRealL2 (ρ₂ : L2HalfLine) ∧
        (∀ a b : ℝ, (a : ℂ) • (ρ₁ : L2HalfLine) + (b : ℂ) • (ρ₂ : L2HalfLine) = 0 →
          a = 0 ∧ b = 0) ∧
        (ρ₁ : L2HalfLine) ∉ (minOp hcoeff α).domain ∧
        (ρ₂ : L2HalfLine) ∉ (minOp hcoeff α).domain ∧
        ((ρ₁ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₁ ∧
        (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₁ (r₁' x) (Set.Ici (0 : ℝ)) x) ∧
        ((ρ₂ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₂ ∧
        (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₂ (r₂' x) (Set.Ici (0 : ℝ)) x) ∧
        Tendsto (fun x ↦ (p x : ℂ) * (r₁' x * r₂ x - r₁ x * r₂' x)) atTop (𝓝 0) ∧
        ∃ s : Option ℝ,
          ¬IsSelfAdjoint (wronskianExtOp p q α (wronskianTestElem ρ₁ ρ₂ s)) := by
  intro p q α
  have hp_eq : p = fun x : ℝ ↦ x ^ (0 : ℝ) := by ext x; simp [p]
  have hq_eq : q = fun x : ℝ ↦ x ^ (4 : ℝ) := by ext x; simp [q]
  have hcoeff : SturmLiouville.IsRegularCoeff p q :=
    ⟨fun _ _ ↦ zero_lt_one, contDiffOn_const, (continuous_pow 4).continuousOn⟩
  obtain ⟨htail, hflux⟩ := powerLaw_satisfies_semiclassical (β := 0) (γ := 4) (by norm_num)
    (by norm_num)
  rw [← hp_eq, ← hq_eq] at htail hflux
  have hl2 : HasL2RegularPair p q α :=
    (isLimitCircleAtInf_of_semiclassical hcoeff htail hflux).hasL2RegularPair hcoeff α
  let ρ₁ : (maxOp p q α).domain :=
    ⟨regPhiL2 hcoeff α hl2 0, regPhiL2_mem_maxOp_domain hcoeff α hl2 0⟩
  let r₁ : ℝ → ℂ := SturmLiouville.regPhi p q α 0
  let r₁' : ℝ → ℂ := SturmLiouville.regPhiDeriv p q α 0
  have hρ₁_real : IsRealL2 (ρ₁ : L2HalfLine) := isRealL2_regPhiL2_zero hcoeff α hl2
  have hρ₁_not_min : (ρ₁ : L2HalfLine) ∉ (minOp hcoeff α).domain := fun hmin ↦ by
    have h0 := (mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 ρ₁).mp hmin
    obtain ⟨hφP, hφM⟩ := asympCoeff_regPhiL2 hcoeff htail hflux α hl2 0
    have hW := conn_wronskian_id hcoeff htail hflux α 0
    rw [hφP, hφM] at h0; rw [h0.1, h0.2] at hW; simp at hW
  have hρ₁_ae : ((ρ₁ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₁ :=
    coeFn_regPhiL2_ae hcoeff α hl2 0
  have hρ₁_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₁ (r₁' x) (Set.Ici (0 : ℝ)) x :=
    fun x hx ↦ (SturmLiouville.isSol_regPhi hcoeff α 0 x hx).1
  let B : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let Bfn : ℝ → ℝ := B
  let b : ℝ → ℂ := fun x ↦ (Bfn x : ℂ)
  have hB_c2 : ContDiff ℝ 2 Bfn := B.contDiff (n := (2 : ℕ∞))
  have hb_c2 : ContDiff ℝ 2 b := Complex.ofRealCLM.contDiff.comp hB_c2
  have hB_le1 : ∀ x ≤ (1 : ℝ), Bfn x = 0 := fun x hx ↦
    B.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
  have hB_ge3 : ∀ x ≥ (3 : ℝ), Bfn x = 0 := fun x hx ↦
    B.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  have hb_near0 : b =ᶠ[𝓝 (0 : ℝ)] Function.const ℝ (0 : ℂ) :=
    (eventually_lt_nhds zero_lt_one).mono fun x hx ↦ by simp [b, hB_le1 x hx.le]
  have hb0 : b 0 = 0 := hb_near0.eq_of_nhds
  have hb'0 : derivWithin b (Set.Ici (0 : ℝ)) 0 = 0 := by
    rw [(hb_near0.filter_mono nhdsWithin_le_nhds).derivWithin_eq hb0, derivWithin_const]; rfl
  let w_fn : ℝ → ℂ := fun x ↦
    -derivWithin (fun t ↦ (p t : ℂ) * derivWithin b (Set.Ici (0 : ℝ)) t) (Set.Ici (0 : ℝ)) x -
      (q x : ℂ) * b x
  obtain ⟨_, _, hf_cont, _⟩ := contDiffOn_two_sl_ftc hcoeff.hp_contDiff hb_c2.contDiffOn
  have hw_cont : ContinuousOn w_fn (Set.Ici (0 : ℝ)) :=
    hf_cont.neg.sub ((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).mul
      hb_c2.continuous.continuousOn)
  have hw_zero_3 : ∀ x, (3 : ℝ) < x → w_fn x = 0 := fun x hx ↦ by
    have hnear : (fun t ↦ (p t : ℂ) * derivWithin b (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝 x]
        Function.const ℝ (0 : ℂ) :=
      (eventually_gt_nhds hx).mono fun t ht ↦ by
        have hnear_t : b =ᶠ[𝓝 t] Function.const ℝ (0 : ℂ) :=
          (eventually_gt_nhds ht).mono fun s hs ↦ by simp [b, hB_ge3 s hs.le]
        have hd : derivWithin b (Set.Ici (0 : ℝ)) t = 0 := by
          rw [(hnear_t.filter_mono nhdsWithin_le_nhds).derivWithin_eq
            (by simp [b, hB_ge3 t ht.le]), derivWithin_const]; rfl
        simp [hd]
    have hd2 : derivWithin (fun t ↦ (p t : ℂ) * derivWithin b (Set.Ici (0 : ℝ)) t)
        (Set.Ici (0 : ℝ)) x = 0 := by
      rw [(hnear.filter_mono nhdsWithin_le_nhds).derivWithin_eq hnear.eq_of_nhds,
        derivWithin_const]; rfl
    simp [w_fn, hd2, b, hB_ge3 x hx.le]
  have hint_zero3 : ∀ {g : ℝ → ℂ}, ContinuousOn g (Set.Ici (0 : ℝ)) →
      (∀ x, (3 : ℝ) < x → g x = 0) → IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    fun hg_cont hg0 ↦ by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3)]
      exact IntegrableOn.union
        (((hg_cont.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
        ((integrableOn_zero (μ := volume) (s := Set.Ioi (3 : ℝ))).congr_fun
          (fun x hx ↦ by simp [hg0 x hx.out]) measurableSet_Ioi)
  have hb_mem := memLp2_of_continuousOn_integrableOn_norm_sq hb_c2.continuous.continuousOn
    (hint_zero3 hb_c2.continuous.continuousOn fun x hx ↦ by simp [b, hB_ge3 x hx.le])
  have hw_mem := memLp2_of_continuousOn_integrableOn_norm_sq hw_cont
    (hint_zero3 hw_cont hw_zero_3)
  let u_min : L2HalfLine := toL2HalfLine hb_mem
  have hu_pre : u_min ∈ (minPreOp hcoeff α).domain := by
    have hpair : IsPreMinPair p q α u_min (toL2HalfLine hw_mem) :=
      ⟨b, 3, by norm_num, coeFn_toL2HalfLine_ae hb_mem, hb_c2.contDiffOn,
        by rw [hb0, hb'0]; exact SturmLiouville.satisfiesBCZero_zero α,
        fun x hx ↦ by simp [b, hB_ge3 x hx], coeFn_toL2HalfLine_ae hw_mem⟩
    obtain ⟨z, hz1, _⟩ := (minPreOp hcoeff α).mem_graph_iff.mp
      ((mem_minPreOp_graph_iff hcoeff α _ _).mpr hpair)
    dsimp only at hz1; rw [← hz1]; exact z.property
  have hu_min_dom : u_min ∈ (minOp hcoeff α).domain := (minPreOp_le_minOp hcoeff α).1 hu_pre
  have hu_max_dom : u_min ∈ (maxOp p q α).domain := (minOp_le_maxOp hcoeff α).1 hu_min_dom
  have hu_min_real : IsRealL2 u_min := by
    filter_upwards [coeFn_toL2HalfLine_ae hb_mem] with x hx
    rw [hx]; simp [b]
  have hu_min_ne : u_min ≠ 0 := fun h0 ↦ by
    have hae : b =ᵐ[halfLineMeasure] (0 : ℝ → ℂ) :=
      (coeFn_toL2HalfLine_ae hb_mem).symm.trans
        (by change (u_min : ℝ → ℂ) =ᵐ[halfLineMeasure] _; rw [h0]; exact Lp.coeFn_zero ℂ 2 _)
    have h2 := eqOn_Ici_zero_of_ae_eq_halfLine hb_c2.continuous.continuousOn continuousOn_const
      hae (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
    have hB2 : Bfn 2 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
    change b 2 = (0 : ℂ) at h2
    rw [show b 2 = (1 : ℂ) by simp [b, hB2]] at h2
    exact one_ne_zero h2
  let ρ₂ : (maxOp p q α).domain := ρ₁ + ⟨u_min, hu_max_dom⟩
  let r₂ : ℝ → ℂ := fun x ↦ r₁ x + (Bfn x : ℂ)
  let r₂' : ℝ → ℂ := fun x ↦ r₁' x + ((deriv Bfn x : ℝ) : ℂ)
  have hρ₂_real : IsRealL2 (ρ₂ : L2HalfLine) := isRealL2_add hρ₁_real hu_min_real
  have hlin : ∀ a b : ℝ, (a : ℂ) • (ρ₁ : L2HalfLine) + (b : ℂ) • (ρ₂ : L2HalfLine) = 0 →
      a = 0 ∧ b = 0 := by
    intro a c hcomb
    have hcomb' : ((a + c : ℝ) : ℂ) • (ρ₁ : L2HalfLine) + (c : ℂ) • u_min = 0 := by
      change (a : ℂ) • (ρ₁ : L2HalfLine) + (c : ℂ) • ((ρ₁ : L2HalfLine) + u_min) = 0 at hcomb
      rw [smul_add] at hcomb
      rw [Complex.ofReal_add, add_smul]
      abel_nf at hcomb ⊢; exact hcomb
    by_cases hac : a + c = 0
    · have hac0 : ((a + c : ℝ) : ℂ) = 0 := by exact_mod_cast hac
      rw [hac0, zero_smul, zero_add, smul_eq_zero] at hcomb'
      have hc : c = 0 := Complex.ofReal_eq_zero.mp (hcomb'.resolve_right hu_min_ne)
      exact ⟨by linarith, hc⟩
    · exfalso; apply hρ₁_not_min
      have hac_ne : ((a + c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hac
      have hρ₁_eq : (ρ₁ : L2HalfLine) = (-((c : ℂ) / ((a + c : ℝ) : ℂ))) • u_min := by
        have h2 := congrArg (((a + c : ℝ) : ℂ)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcomb')
        rw [smul_smul, inv_mul_cancel₀ hac_ne, one_smul, smul_neg, smul_smul] at h2
        rw [h2, ← neg_smul]; congr 1; ring
      rw [hρ₁_eq]
      exact (minOp hcoeff α).domain.smul_mem _ hu_min_dom
  have hρ₂_not_min : (ρ₂ : L2HalfLine) ∉ (minOp hcoeff α).domain := fun hmem ↦ by
    apply hρ₁_not_min
    rw [show (ρ₁ : L2HalfLine) = (ρ₂ : L2HalfLine) - u_min by
      change (ρ₁ : L2HalfLine) = ((ρ₁ : L2HalfLine) + u_min) - u_min; abel]
    exact (minOp hcoeff α).domain.sub_mem hmem hu_min_dom
  have hρ₂_ae : ((ρ₂ : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] r₂ := by
    filter_upwards [Lp.coeFn_add (ρ₁ : L2HalfLine) u_min, hρ₁_ae,
      coeFn_toL2HalfLine_ae hb_mem] with x hadd h1 h2
    change (((ρ₁ : L2HalfLine) + u_min : L2HalfLine) : ℝ → ℂ) x = r₁ x + (Bfn x : ℂ)
    rw [hadd, Pi.add_apply, h1, h2]
  have hB_diff : Differentiable ℝ Bfn := (hB_c2.of_le one_le_two).differentiable one_ne_zero
  have hρ₂_d : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt r₂ (r₂' x) (Set.Ici (0 : ℝ)) x :=
    fun x hx ↦ (hρ₁_d x hx).add
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hB_diff x).hasDerivAt).hasDerivWithinAt
  have hwr0 : Tendsto (fun x ↦ (p x : ℂ) * (r₁' x * r₂ x - r₁ x * r₂' x)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    have hBx : Bfn x = 0 := hB_ge3 x hx.le
    have hB'x : deriv Bfn x = 0 := by
      have hnear : Bfn =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        (eventually_gt_nhds hx).mono fun y hy ↦ hB_ge3 y hy.le
      rw [hnear.deriv_eq, deriv_const]
    simp only [r₂, r₂', hBx, hB'x, Complex.ofReal_zero, add_zero]; ring
  obtain ⟨s, _, hnot_sa⟩ := not_all_isSelfAdjoint_of_tendsto_wronskian_zero hcoeff htail hflux
    α hl2 (ρ₁ := ρ₁) (ρ₂ := ρ₂) hρ₁_real hρ₂_real hρ₁_ae hρ₁_d hρ₂_ae hρ₂_d hwr0
  exact ⟨hcoeff, htail, hflux, hl2, ρ₁, ρ₂, r₁, r₁', r₂, r₂', hρ₁_real, hρ₂_real, hlin,
    hρ₁_not_min, hρ₂_not_min, hρ₁_ae, hρ₁_d, hρ₂_ae, hρ₂_d, hwr0, s, hnot_sa⟩

end

end

end Papers.arxiv_2106_04196
