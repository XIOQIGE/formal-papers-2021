module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10431.RectangleSobolev

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Edge Trace Operators, Boundary Subspaces, Admissible Convex Balls, and Carleman Weight

This module constructs the four 1D `L²` edge trace operators on `H¹(R)`, the `H¹` bottom and left
edge trace operators on `H²(R)`, the closed homogeneous boundary subspaces `H₀²(R)` and `H₀⁴(R)`,
the admissible convex sets `B(M, q₀, q₁)` and `\overline{B(M, q₀, q₁)}` in `H⁴(R)`, and the
exponential Carleman weight `ψ_λ(y, t) = exp (-2 λ (y + β t))` for `arXiv:2103.10431v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_10431.traceLeftCLM`, `Papers.arxiv_2103_10431.traceRightCLM`,
  `Papers.arxiv_2103_10431.traceBottomCLM`, `Papers.arxiv_2103_10431.traceTopCLM`:
  continuous linear `L²` edge trace operators on `H¹(R)` and their agreement with classical
  `C¹(\bar R)` slices and `rectHolderEmbedCLM` on `H²(R)`.
* `Papers.arxiv_2103_10431.traceBottomH1CLM`, `Papers.arxiv_2103_10431.traceLeftH1CLM`,
  `Papers.arxiv_2103_10431.norm_sq_restrict_traceBottomH1CLM`,
  `Papers.arxiv_2103_10431.traceLeft_partialT_eq_zero_of_traceLeft_eq_zero`:
  continuous linear `H¹` edge trace operators on `H²(R)`.
* `Papers.arxiv_2103_10431.h02Submodule`, `Papers.arxiv_2103_10431.h04Submodule`,
  `Papers.arxiv_2103_10431.admBall`, `Papers.arxiv_2103_10431.admClosedBall`,
  `Papers.arxiv_2103_10431.zeroBall`, `Papers.arxiv_2103_10431.zeroClosedBall`:
  closed boundary subspaces and convex admissible sets in `H⁴(R)`.
* `Papers.arxiv_2103_10431.carlemanWeight`,
  `Papers.arxiv_2103_10431.exp_le_carlemanWeight_on_triangleOpens`:
  Carleman weight function `ψ_λ(y, t) = exp (-2 λ (y + β t))` and its lower bound on `R_{β, μ, b}`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2
  (``, `\eqref{CWF}`, `\eqref{ball}`, ``, lines 768–846, 928–941).

## Formalization notes

* In `ex_article.tex` (`arXiv:2103.10431v1`, lines 773–774), the display defining `H₀²(R)` omits
  `= 0` after `u_y(0, t)`, printing `u(0, t) = u_y(0, t), u_y(b, t) = 0`. Lines 928–941 confirm
  the intended homogeneous lateral Cauchy–Neumann condition `u(0, t) = u_y(0, t) = 0` and
  `u_y(b, t) = 0`, which is formalized in `h02Submodule` (with a compiling counterexample to the
  literal display proved in `CarlemanCounterexamples.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "shVal(" Ω ", " k ")" => WkpHilbert.valueCLM Ω k
local notation "shLine(" Ω ", " k ", " v ")" => WkpHilbert.lineDerivCLM Ω k v
local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "rectCl(" b ", " T ")" => closure (rectOpens b T : Set Plane2)
local notation "intH(" a ", " c ", " k ")" => WkpHilbert (intervalOpens a c) k
local notation "edgeLp(" c ")" => Lp ℝ 2 (volume.restrict (Ioo 0 c))

/-! ### Continuous linear extension from dense smooth test functions -/

/-- Two continuous linear maps out of `H^k(R)` are equal if they agree on `ofRectTestFunction`. -/
theorem clm_eq_of_eq_on_ofRectTestFunction {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (k : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T₁ T₂ : rectH(b, Ttilde, k) →L[ℝ] F)
    (heq : ∀ psi, T₁ (ofRectTestFunction b Ttilde k psi) =
      T₂ (ofRectTestFunction b Ttilde k psi)) : T₁ = T₂ := by
  ext u
  exact (denseRange_ofRectTestFunction hb hT k).induction_on u
    (isClosed_eq T₁.continuous T₂.continuous) heq

/-- Compatibility of `ofRectTestFunction` with `ofRectContDiffOn`. -/
theorem ofRectTestFunction_eq_ofRectContDiffOn (b Ttilde : ℝ) (k : ℕ)
    (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    ofRectTestFunction b Ttilde k psi =
      ofRectContDiffOn b Ttilde k psi (psi.contDiff.of_le (by simp)).contDiffOn := by
  apply WkpHilbert.valueCLM_injective (rectOpens b Ttilde) k
  apply Lp.ext
  rw [ofRectTestFunction_eq_ofRectSmooth]
  exact (value_ofRectSmooth_ae b Ttilde k psi psi.contDiff).trans
    (value_ofRectContDiffOn_ae b Ttilde k psi (psi.contDiff.of_le (by simp)).contDiffOn).symm

private def extendFromTestFunctionsCLM {b Ttilde : ℝ} (k : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : 𝓓((⊤ : Opens Plane2), ℝ) →ₗ[ℝ] F) (C : ℝ)
    (hbound : ∀ psi, ‖L₀ psi‖ ≤ C * ‖ofRectTestFunction b Ttilde k psi‖) :
    rectH(b, Ttilde, k) →L[ℝ] F := by
  let S : Submodule ℝ rectH(b, Ttilde, k) := LinearMap.range (ofRectTestFunction b Ttilde k)
  have hwd : ∀ p q, ofRectTestFunction b Ttilde k p = ofRectTestFunction b Ttilde k q →
      L₀ p = L₀ q := fun p q hpq ↦ by
    have h0 : ofRectTestFunction b Ttilde k (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hnorm : ‖L₀ (p - q)‖ ≤ 0 := by simpa [h0] using hbound (p - q)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by rwa [map_sub] at hnorm))
  let fLin : S →ₗ[ℝ] F :=
    { toFun := fun u ↦ L₀ u.2.choose
      map_add' := fun u v ↦ by
        rw [← map_add]; apply hwd
        rw [map_add, (u + v).2.choose_spec, u.2.choose_spec, v.2.choose_spec]; rfl
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← map_smul]; apply hwd
        rw [map_smul, (r • u).2.choose_spec, u.2.choose_spec]; rfl }
  exact (LinearMap.mkContinuous fLin C fun u ↦
    (hbound u.2.choose).trans_eq (by rw [u.2.choose_spec]; rfl)).extend S.subtypeL

private theorem extendFromTestFunctionsCLM_ofRectTestFunction {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (k : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : 𝓓((⊤ : Opens Plane2), ℝ) →ₗ[ℝ] F) (C : ℝ)
    (hbound : ∀ psi, ‖L₀ psi‖ ≤ C * ‖ofRectTestFunction b Ttilde k psi‖)
    (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    extendFromTestFunctionsCLM k L₀ C hbound
      (ofRectTestFunction b Ttilde k psi) = L₀ psi := by
  let S : Submodule ℝ rectH(b, Ttilde, k) := LinearMap.range (ofRectTestFunction b Ttilde k)
  have hdense : DenseRange S.subtypeL := by
    change DenseRange (Subtype.val : S → _)
    rw [DenseRange, Subtype.range_coe]; exact denseRange_ofRectTestFunction hb hT k
  let u : S := ⟨ofRectTestFunction b Ttilde k psi, ⟨psi, rfl⟩⟩
  refine (ContinuousLinearMap.extend_eq _ hdense (isUniformInducing_val _) u).trans ?_
  have h0 : ofRectTestFunction b Ttilde k (u.2.choose - psi) = 0 := by
    rw [map_sub, u.2.choose_spec, sub_self]
  have hnorm : ‖L₀ (u.2.choose - psi)‖ ≤ 0 := by simpa [h0] using hbound (u.2.choose - psi)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by rwa [map_sub] at hnorm))

private theorem norm_extendFromTestFunctionsCLM_le {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (k : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L₀ : 𝓓((⊤ : Opens Plane2), ℝ) →ₗ[ℝ] F) (C : ℝ)
    (hbound : ∀ psi, ‖L₀ psi‖ ≤ C * ‖ofRectTestFunction b Ttilde k psi‖)
    (u : rectH(b, Ttilde, k)) :
    ‖extendFromTestFunctionsCLM k L₀ C hbound u‖ ≤ C * ‖u‖ := by
  let T := extendFromTestFunctionsCLM k L₀ C hbound
  exact (denseRange_ofRectTestFunction hb hT k).induction_on u
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) fun psi ↦ by
      change ‖T (ofRectTestFunction b Ttilde k psi)‖ ≤ C * ‖ofRectTestFunction b Ttilde k psi‖
      rw [extendFromTestFunctionsCLM_ofRectTestFunction hb hT]; exact hbound psi

/-! ### Four 1D `L²` edge trace operators on `H¹(R)` and `H²(R)` Hölder agreement -/

private theorem endpoint_sq_le_integral_Ioo {L : ℝ} (hL : 0 < L) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hg' : ContinuousOn g' (Icc 0 L))
    (hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt g (g' x) x) :
    g 0 ^ 2 ≤ (L⁻¹ + 1) * ∫ x in Ioo 0 L, (g x ^ 2 + g' x ^ 2) ∧
      g L ^ 2 ≤ (L⁻¹ + 1) * ∫ x in Ioo 0 L, (g x ^ 2 + g' x ^ 2) := by
  have hint : IntegrableOn (fun x ↦ g x ^ 2 + g' x ^ 2) (Ioo 0 L) volume :=
    ((hg.pow 2).add (hg'.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h_left : L * g 0 ^ 2 ≤ (1 + L) * ∫ x in Ioo 0 L, (g x ^ 2 + g' x ^ 2) := by
    let G : ℝ → ℝ := fun x ↦ (L - x) * g x ^ 2
    let G' : ℝ → ℝ := fun x ↦ -(g x ^ 2) + (L - x) * (2 * g x * g' x)
    have hG_c : ContinuousOn G (Icc 0 L) := (continuousOn_const.sub continuousOn_id).mul (hg.pow 2)
    have hG'_c : ContinuousOn G' (Icc 0 L) := (hg.pow 2).neg.add
      ((continuousOn_const.sub continuousOn_id).mul ((continuousOn_const.mul hg).mul hg'))
    have hG_d : ∀ x ∈ Ioo 0 L, HasDerivAt G (G' x) x := fun x hx ↦ by
      have hd := ((hasDerivAt_const x L).sub (hasDerivAt_id x)).mul ((hderiv x hx).pow 2)
      exact hd.congr_deriv (by dsimp only [G', Pi.pow_apply, Pi.sub_apply, id_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G) (f' := G') hL.le
      hG_c hG_d (hG'_c.intervalIntegrable_of_Icc hL.le)
    have hneg : L * g 0 ^ 2 = ∫ x in (0 : ℝ)..L, -G' x := by
      rw [intervalIntegral.integral_neg, hftc]; dsimp only [G]; ring
    rw [hneg, intervalIntegral.integral_of_le hL.le, ← restrict_Ioo_eq_restrict_Ioc,
      ← integral_const_mul]
    refine setIntegral_mono_on (hG'_c.neg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hint.const_mul (1 + L)) measurableSet_Ioo fun x hx ↦ ?_
    change -(-g x ^ 2 + (L - x) * (2 * g x * g' x)) ≤ (1 + L) * (g x ^ 2 + g' x ^ 2)
    nlinarith [hx.1, hx.2, sq_nonneg (g x + g' x), sq_nonneg (g x), sq_nonneg (g' x)]
  have h_right : L * g L ^ 2 ≤ (1 + L) * ∫ x in Ioo 0 L, (g x ^ 2 + g' x ^ 2) := by
    let H : ℝ → ℝ := fun x ↦ x * g x ^ 2
    let H' : ℝ → ℝ := fun x ↦ g x ^ 2 + x * (2 * g x * g' x)
    have hH_c : ContinuousOn H (Icc 0 L) := continuousOn_id.mul (hg.pow 2)
    have hH'_c : ContinuousOn H' (Icc 0 L) :=
      (hg.pow 2).add (continuousOn_id.mul ((continuousOn_const.mul hg).mul hg'))
    have hH_d : ∀ x ∈ Ioo 0 L, HasDerivAt H (H' x) x := fun x hx ↦ by
      have hd := (hasDerivAt_id x).mul ((hderiv x hx).pow 2)
      exact hd.congr_deriv (by dsimp only [H', Pi.pow_apply, id_eq]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := H) (f' := H') hL.le
      hH_c hH_d (hH'_c.intervalIntegrable_of_Icc hL.le)
    have hpos : L * g L ^ 2 = ∫ x in (0 : ℝ)..L, H' x := by
      rw [hftc]; dsimp only [H]; ring
    rw [hpos, intervalIntegral.integral_of_le hL.le, ← restrict_Ioo_eq_restrict_Ioc,
      ← integral_const_mul]
    refine setIntegral_mono_on (hH'_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hint.const_mul (1 + L)) measurableSet_Ioo fun x hx ↦ ?_
    change g x ^ 2 + x * (2 * g x * g' x) ≤ (1 + L) * (g x ^ 2 + g' x ^ 2)
    nlinarith [hx.1, hx.2, sq_nonneg (g x - g' x), sq_nonneg (g x), sq_nonneg (g' x)]
  have hfac : (1 + L) / L = L⁻¹ + 1 := by field_simp
  exact ⟨by rw [← hfac, div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]; exact h_left,
    by rw [← hfac, div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]; exact h_right⟩

/-- Directional derivative along `eY` gives classical `y`-slice `HasDerivAt`. -/
theorem hasDerivAt_planePt_left {f : Plane2 → ℝ} {df y t : ℝ}
    (h : HasLineDerivAt ℝ f df (planePt y t) eY) :
    HasDerivAt (fun s : ℝ ↦ f (planePt s t)) df y := by
  have hfun : (fun r : ℝ ↦ f (planePt (y + r) t)) = fun r : ℝ ↦ f (planePt y t + r • eY) := by
    ext r; congr 1; apply WithLp.ofLp_injective 2; ext
    · change y + r = y + r * 1; ring
    · change t = t + r * 0; ring
  rw [HasLineDerivAt, ← hfun] at h
  have hc := h.comp_of_eq y ((hasDerivAt_id y).sub_const y) (sub_self y).symm
  convert hc using 1
  · ext s; change f (planePt s t) = f (planePt (y + (s - y)) t); congr 2; ring
  · ring

/-- Directional derivative along `eT` gives classical `t`-slice `HasDerivAt`. -/
theorem hasDerivAt_planePt_right {f : Plane2 → ℝ} {df y t : ℝ}
    (h : HasLineDerivAt ℝ f df (planePt y t) eT) :
    HasDerivAt (fun s : ℝ ↦ f (planePt y s)) df t := by
  have hfun : (fun r : ℝ ↦ f (planePt y (t + r))) = fun r : ℝ ↦ f (planePt y t + r • eT) := by
    ext r; congr 1; apply WithLp.ofLp_injective 2; ext
    · change y = y + r * 0; ring
    · change t + r = t + r * 1; ring
  rw [HasLineDerivAt, ← hfun] at h
  have hc := h.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  convert hc using 1
  · ext s; change f (planePt y s) = f (planePt y (t + (s - t))); congr 2; ring
  · ring

private theorem edge_l2_sq_le_h1_of_contDiffOn {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)) :
    (∫ t in Ioo 0 Ttilde, f (planePt 0 t) ^ 2 ≤
        (b⁻¹ + 1) * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2) ∧
      (∫ t in Ioo 0 Ttilde, f (planePt b t) ^ 2 ≤
        (b⁻¹ + 1) * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2) ∧
      (∫ y in Ioo 0 b, f (planePt y 0) ^ 2 ≤
        (Ttilde⁻¹ + 1) * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2) ∧
      (∫ y in Ioo 0 b, f (planePt y Ttilde) ^ 2 ≤
        (Ttilde⁻¹ + 1) * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2) := by
  let s := rectCl(b, Ttilde); have hs_u := uniqueDiffOn_closure_rectOpens hb hT
  let fy : Plane2 → ℝ := fun x ↦ fderivWithin ℝ f s x eY
  let ft : Plane2 → ℝ := fun x ↦ fderivWithin ℝ f s x eT
  have hfy_c := (hf.continuousOn_fderivWithin hs_u le_rfl).clm_apply (g := fun _ ↦ eY)
    continuousOn_const
  have hft_c := (hf.continuousOn_fderivWithin hs_u le_rfl).clm_apply (g := fun _ ↦ eT)
    continuousOn_const
  have hdir (v : Plane2) (x : Plane2) (hx : x ∈ rectOpens b Ttilde) :
      HasLineDerivAt ℝ f (fderivWithin ℝ f s x v) x v := by
    have hd := (hf.contDiffAt (mem_of_superset ((rectOpens b Ttilde).isOpen.mem_nhds hx)
      subset_closure)).differentiableAt one_ne_zero
    rw [fderivWithin_eq_fderiv (hs_u x (subset_closure hx)) hd]
    exact hd.hasFDerivAt.hasLineDerivAt v
  let u := ofRectContDiffOn b Ttilde 1 f hf
  have hval := value_ofRectContDiffOn_ae b Ttilde 1 f hf
  have hpy : (shVal(rectOpens b Ttilde, 0) (partialYCLM (rectOpens b Ttilde) 0 u) : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict (rectOpens b Ttilde)] fy := by
    rw [partialYCLM_ofRectContDiffOn b Ttilde 0 hf (contDiffOn_zero.2 hfy_c) (hdir eY)]
    exact value_ofRectContDiffOn_ae b Ttilde 0 fy (contDiffOn_zero.2 hfy_c)
  have hpt : (shVal(rectOpens b Ttilde, 0) (partialTCLM (rectOpens b Ttilde) 0 u) : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict (rectOpens b Ttilde)] ft := by
    rw [partialTCLM_ofRectContDiffOn b Ttilde 0 hf (contDiffOn_zero.2 hft_c) (hdir eT)]
    exact value_ofRectContDiffOn_ae b Ttilde 0 ft (contDiffOn_zero.2 hft_c)
  have hi_c {g : Plane2 → ℝ} (hg : ContinuousOn g s) :
      IntegrableOn g (rectOpens b Ttilde) volume :=
    (hg.integrableOn_compact (isCompact_closure_rectOpens b Ttilde)).mono_set subset_closure
  have hi_f : IntegrableOn (fun x ↦ f x ^ 2) (rectOpens b Ttilde) volume :=
    hi_c (hf.continuousOn.pow 2)
  have hi_fy : IntegrableOn (fun x ↦ fy x ^ 2) (rectOpens b Ttilde) volume := hi_c (hfy_c.pow 2)
  have hi_ft : IntegrableOn (fun x ↦ ft x ^ 2) (rectOpens b Ttilde) volume := hi_c (hft_c.pow 2)
  have hint_fy : IntegrableOn (fun x ↦ f x ^ 2 + fy x ^ 2) (rectOpens b Ttilde) volume :=
    hi_f.add hi_fy
  have hint_ft : IntegrableOn (fun x ↦ f x ^ 2 + ft x ^ 2) (rectOpens b Ttilde) volume :=
    hi_f.add hi_ft
  have hint_tot := hint_fy.add hi_ft
  have hnorm_u : ‖u‖ ^ 2 =
      ∫ x in (rectOpens b Ttilde : Set Plane2), (f x ^ 2 + fy x ^ 2 + ft x ^ 2) := by
    rw [norm_sq_WkpHilbert_one_planar, norm_sq_lp_two, norm_sq_lp_two, norm_sq_lp_two,
      integral_congr_ae (hval.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      integral_congr_ae (hpy.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      integral_congr_ae (hpt.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      ← integral_add hi_f hi_fy, ← integral_add hint_fy hi_ft]
  have hst (t : ℝ) (ht : t ∈ Ioo 0 Ttilde) := endpoint_sq_le_integral_Ioo hb
    (hf.continuousOn.comp (contDiff_planePt_left t).continuous.continuousOn
      fun _ hy ↦ planePt_mem_closure_rectOpens hb hT hy (Ioo_subset_Icc_self ht))
    (hfy_c.comp (contDiff_planePt_left t).continuous.continuousOn
      fun _ hy ↦ planePt_mem_closure_rectOpens hb hT hy (Ioo_subset_Icc_self ht))
    (fun y hy ↦ hasDerivAt_planePt_left (hdir eY (planePt y t) ⟨hy, ht⟩))
  have hsy (y : ℝ) (hy : y ∈ Ioo 0 b) := endpoint_sq_le_integral_Ioo hT
    (hf.continuousOn.comp (contDiff_planePt_right y).continuous.continuousOn
      fun _ ht ↦ planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) ht)
    (hft_c.comp (contDiff_planePt_right y).continuous.continuousOn
      fun _ ht ↦ planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) ht)
    (fun t ht ↦ hasDerivAt_planePt_right (hdir eT (planePt y t) ⟨hy, ht⟩))
  have h_fy_le : ∫ t in Ioo 0 Ttilde, ∫ y in Ioo 0 b,
      (f (planePt y t) ^ 2 + fy (planePt y t) ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← integral_rectOpens_eq_iterated_ty hint_fy, hnorm_u]
    exact setIntegral_mono_on hint_fy hint_tot (rectOpens b Ttilde).isOpen.measurableSet
      fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have h_ft_le : ∫ y in Ioo 0 b, ∫ t in Ioo 0 Ttilde,
      (f (planePt y t) ^ 2 + ft (planePt y t) ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← integral_rectOpens_eq_iterated_yt hint_ft, hnorm_u]
    exact setIntegral_mono_on hint_ft hint_tot (rectOpens b Ttilde).isOpen.measurableSet
      fun x _ ↦ by linarith [sq_nonneg (fy x)]
  have hit_t : IntegrableOn (fun t ↦ ∫ y in Ioo 0 b,
      (f (planePt y t) ^ 2 + fy (planePt y t) ^ 2)) (Ioo 0 Ttilde) volume := by
    have hp := (integrableOn_rectOpens_iff.1 hint_fy).swap
    rw [IntegrableOn, ← Measure.prod_restrict] at hp; exact hp.integral_prod_left
  have hit_y : IntegrableOn (fun y ↦ ∫ t in Ioo 0 Ttilde,
      (f (planePt y t) ^ 2 + ft (planePt y t) ^ 2)) (Ioo 0 b) volume := by
    have hp := integrableOn_rectOpens_iff.1 hint_ft
    rw [Measure.volume_eq_prod ℝ ℝ, IntegrableOn, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_left
  have hi_v (y₀ : ℝ) (hy₀ : y₀ ∈ Icc 0 b) :
      IntegrableOn (fun t ↦ f (planePt y₀ t) ^ 2) (Ioo 0 Ttilde) volume :=
    ((hf.continuousOn.comp (contDiff_planePt_right y₀).continuous.continuousOn
      fun _ ht ↦ planePt_mem_closure_rectOpens hb hT hy₀ ht).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hi_h (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 Ttilde) :
      IntegrableOn (fun y ↦ f (planePt y t₀) ^ 2) (Ioo 0 b) volume :=
    ((hf.continuousOn.comp (contDiff_planePt_left t₀).continuous.continuousOn
      fun _ hy ↦ planePt_mem_closure_rectOpens hb hT hy ht₀).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  exact ⟨(setIntegral_mono_on (hi_v 0 ⟨le_rfl, hb.le⟩) (hit_t.const_mul (b⁻¹ + 1))
      measurableSet_Ioo fun t ht ↦ (hst t ht).1).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h_fy_le (by positivity))),
    (setIntegral_mono_on (hi_v b ⟨hb.le, le_rfl⟩) (hit_t.const_mul (b⁻¹ + 1))
      measurableSet_Ioo fun t ht ↦ (hst t ht).2).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h_fy_le (by positivity))),
    (setIntegral_mono_on (hi_h 0 ⟨le_rfl, hT.le⟩) (hit_y.const_mul (Ttilde⁻¹ + 1))
      measurableSet_Ioo fun y hy ↦ (hsy y hy).1).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h_ft_le (by positivity))),
    (setIntegral_mono_on (hi_h Ttilde ⟨hT.le, le_rfl⟩) (hit_y.const_mul (Ttilde⁻¹ + 1))
      measurableSet_Ioo fun y hy ↦ (hsy y hy).2).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left h_ft_le (by positivity)))⟩

private theorem memLp_slice_of_continuousOn {F : Type*} [NormedAddCommGroup F] {a c : ℝ}
    {g : ℝ → F} (hg : ContinuousOn g (Icc a c)) : MemLp g 2 (volume.restrict (Ioo a c)) := by
  by_cases hac : a < c
  · have hfin : Fact (volume (Ioo a c) < ⊤) := ⟨by simp⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact MemLp.of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
      ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ hM x (Ioo_subset_Icc_self hx)))
  · rw [Ioo_eq_empty hac, Measure.restrict_empty]; exact memLp_measure_zero

private def mkSliceToLpLinearMap {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ)
    (T : E →ₗ[ℝ] ℝ → ℝ) (hmem : ∀ x, MemLp (T x) 2 (volume.restrict (Ioo 0 c))) :
    E →ₗ[ℝ] edgeLp(c) where
  toFun x := (hmem x).toLp (T x)
  map_add' x y := by rw [← (hmem x).toLp_add (hmem y)]; congr 1; exact T.map_add x y
  map_smul' r x := Lp.ext <| by
    filter_upwards [(hmem (r • x)).coeFn_toLp, Lp.coeFn_smul r ((hmem x).toLp _),
      (hmem x).coeFn_toLp] with s h1 h2 h3
    rw [RingHom.id_apply, h1, T.map_smul, Pi.smul_apply, h2, Pi.smul_apply, h3]

private def edgeTestLinearMap (c : ℝ) (φ : ℝ → Plane2) (hφ : Continuous φ) :
    𝓓((⊤ : Opens Plane2), ℝ) →ₗ[ℝ] edgeLp(c) :=
  mkSliceToLpLinearMap c
    { toFun := fun psi ↦ psi ∘ φ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun psi ↦ memLp_slice_of_continuousOn (psi.contDiff.continuous.comp hφ).continuousOn

private theorem mkEdgeTrace_bound {b Ttilde c : ℝ} (γ : ℝ → Plane2) (hγ : Continuous γ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ C ^ 2 * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    ‖edgeTestLinearMap c γ hγ psi‖ ≤ C * ‖ofRectTestFunction b Ttilde 1 psi‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 ?_
  rw [mul_pow, norm_sq_lp_two, ofRectTestFunction_eq_ofRectContDiffOn]
  have hcoe := (memLp_slice_of_continuousOn (a := 0) (c := c)
    (psi.contDiff.continuous.comp hγ).continuousOn).coeFn_toLp
  have hint : ∫ s, (edgeTestLinearMap c γ hγ psi s) ^ 2 ∂volume.restrict (Ioo 0 c) =
      ∫ s in Ioo 0 c, psi (γ s) ^ 2 :=
    integral_congr_ae (hcoe.mono fun _ hs ↦ congrArg (· ^ 2) hs)
  rw [hint]
  exact hbound psi (psi.contDiff.of_le (by simp)).contDiffOn

private def mkEdgeTraceCLM {b Ttilde c : ℝ}
    (γ : ℝ → Plane2) (hγ : Continuous γ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ C ^ 2 * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2) :
    rectH(b, Ttilde, 1) →L[ℝ] edgeLp(c) :=
  extendFromTestFunctionsCLM 1 (edgeTestLinearMap c γ hγ) C (mkEdgeTrace_bound γ hγ hC hbound)

private theorem norm_mkEdgeTraceCLM_le {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (γ : ℝ → Plane2) (hγ : Continuous γ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ C ^ 2 * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    (u : rectH(b, Ttilde, 1)) : ‖mkEdgeTraceCLM γ hγ hC hbound u‖ ≤ C * ‖u‖ :=
  norm_extendFromTestFunctionsCLM_le hb hT 1 _ _ _ u

private theorem mkEdgeTraceCLM_ofRectContDiffOn_ae {b Ttilde c : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (γ : ℝ → Plane2) (hγ : Continuous γ)
    (hγ_mem : ∀ s ∈ Ioo 0 c, γ s ∈ rectCl(b, Ttilde)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ C ^ 2 * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)) :
    (mkEdgeTraceCLM γ hγ hC hbound (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)] fun s ↦ f (γ s) := by
  let tr := mkEdgeTraceCLM γ hγ hC hbound
  have hmem : MemLp (fun s ↦ f (γ s)) 2 (volume.restrict (Ioo 0 c)) := by
    by_cases hc : 0 < c
    · have hsub : Ioo 0 c ⊆ γ ⁻¹' rectCl(b, Ttilde) := fun s hs ↦ hγ_mem s hs
      have hc0 : Icc 0 c ⊆ γ ⁻¹' rectCl(b, Ttilde) := by
        rw [← closure_Ioo hc.ne]; exact closure_minimal hsub (isClosed_closure.preimage hγ)
      exact memLp_slice_of_continuousOn (hf.continuousOn.comp hγ.continuousOn hc0)
    · rw [Ioo_eq_empty hc, Measure.restrict_empty]; exact memLp_measure_zero
  suffices heq : tr (ofRectContDiffOn b Ttilde 1 f hf) = hmem.toLp _ by
    change (tr (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ) =ᵐ[_] _
    rw [heq]; exact hmem.coeFn_toLp
  apply sub_eq_zero.1; apply norm_le_zero_iff.1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  let K : ℝ := 2 * C + 1; have hK : 0 < K := by positivity
  obtain ⟨psi, hpsi⟩ := mem_closure_range_iff.1
    (denseRange_ofRectTestFunction hb hT 1 (ofRectContDiffOn b Ttilde 1 f hf)) (ε / K)
    (div_pos hε hK)
  rw [dist_eq_norm] at hpsi
  have h1 : ‖tr (ofRectContDiffOn b Ttilde 1 f hf) -
      tr (ofRectTestFunction b Ttilde 1 psi)‖ ≤ C * (ε / K) := by
    rw [← map_sub]
    exact (norm_mkEdgeTraceCLM_le hb hT γ hγ hC hbound _).trans
      (mul_le_mul_of_nonneg_left hpsi.le hC)
  have h2 : ‖hmem.toLp _ - tr (ofRectTestFunction b Ttilde 1 psi)‖ ≤ C * (ε / K) := by
    dsimp only [tr, mkEdgeTraceCLM]; rw [extendFromTestFunctionsCLM_ofRectTestFunction hb hT]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, norm_sq_lp_two]
    have hc1 : ContDiffOn ℝ (1 : ℕ) (psi : Plane2 → ℝ) rectCl(b, Ttilde) :=
      (psi.contDiff.of_le (by simp)).contDiffOn
    have hint_eq : ∫ s, ((hmem.toLp _ - edgeTestLinearMap c γ hγ psi) s) ^ 2
        ∂volume.restrict (Ioo 0 c) = ∫ s in Ioo 0 c, (f (γ s) - psi (γ s)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hmem.toLp _) (edgeTestLinearMap c γ hγ psi), hmem.coeFn_toLp,
        (memLp_slice_of_continuousOn
          (psi.contDiff.continuous.comp hγ).continuousOn).coeFn_toLp] with s hsub hf_s hpsi_s
      rw [hsub, Pi.sub_apply, hf_s]; dsimp only [edgeTestLinearMap, mkSliceToLpLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk]; rw [hpsi_s]; rfl
    rw [hint_eq]; refine (hbound (f - psi) (hf.sub hc1)).trans ?_
    rw [← ofRectContDiffOn_sub 1 hf hc1]
    have hsm : ofRectContDiffOn b Ttilde 1 (psi : Plane2 → ℝ) hc1 =
        ofRectTestFunction b Ttilde 1 psi :=
      (ofRectTestFunction_eq_ofRectContDiffOn b Ttilde 1 psi).symm
    rw [hsm]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hpsi.le)
      (sq_nonneg C)
  calc ‖tr (ofRectContDiffOn b Ttilde 1 f hf) - hmem.toLp _‖
      ≤ ‖tr (ofRectContDiffOn b Ttilde 1 f hf) - tr (ofRectTestFunction b Ttilde 1 psi)‖ +
        ‖hmem.toLp _ - tr (ofRectTestFunction b Ttilde 1 psi)‖ := by
          rw [norm_sub_rev (hmem.toLp _)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * C * (ε / K) := by linarith
    _ ≤ ε := by rw [← mul_div_assoc, div_le_iff₀ hK]; dsimp only [K]; nlinarith

private def holderEdgeFun {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (γ : ℝ → Plane2) (hγ_mem : ∀ s ∈ Icc 0 c, γ s ∈ rectCl(b, Ttilde))
    (u : rectH(b, Ttilde, 2)) (s : ℝ) : ℝ :=
  if hs : s ∈ Icc 0 c then rectHolderEmbedCLM hb hT u ⟨γ s, hγ_mem s hs⟩ else 0

private theorem memLp_holderEdgeFun {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (γ : ℝ → Plane2) (hγ : Continuous γ) (hγ_mem : ∀ s ∈ Icc 0 c, γ s ∈ rectCl(b, Ttilde))
    (u : rectH(b, Ttilde, 2)) :
    MemLp (holderEdgeFun hb hT γ hγ_mem u) 2 (volume.restrict (Ioo 0 c)) := by
  refine memLp_slice_of_continuousOn (continuousOn_iff_continuous_domRestrict.2 ?_)
  have heq : (Icc 0 c).domRestrict (holderEdgeFun hb hT γ hγ_mem u) =
      fun s : Icc 0 c ↦ rectHolderEmbedCLM hb hT u ⟨γ s.1, hγ_mem s.1 s.2⟩ := by
    ext s; simp only [Set.domRestrict_apply, holderEdgeFun, s.2, ↓reduceDIte]
  rw [heq]
  exact (TauCeti.HolderSpace.continuous (rectHolderEmbedCLM hb hT u)).comp
    ((hγ.comp continuous_subtype_val).subtype_mk fun s ↦ hγ_mem s.1 s.2)

private def holderEdgeToLpCLM {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (γ : ℝ → Plane2) (hγ : Continuous γ) (hγ_mem : ∀ s ∈ Icc 0 c, γ s ∈ rectCl(b, Ttilde)) :
    rectH(b, Ttilde, 2) →L[ℝ] edgeLp(c) :=
  LinearMap.mkContinuous
    (mkSliceToLpLinearMap c
      { toFun := holderEdgeFun hb hT γ hγ_mem
        map_add' := fun u v ↦ by
          ext s; dsimp only [holderEdgeFun, Pi.add_apply]; split_ifs with hs
          · rw [map_add, TauCeti.HolderSpace.add_apply]
          · simp
        map_smul' := fun r u ↦ by
          ext s; dsimp only [holderEdgeFun, Pi.smul_apply]; split_ifs with hs
          · rw [RingHom.id_apply, map_smul, TauCeti.HolderSpace.smul_apply]
          · simp }
      (memLp_holderEdgeFun hb hT γ hγ hγ_mem))
    (Real.sqrt (volume.real (Ioo 0 c)) * ‖rectHolderEmbedCLM hb hT‖) fun u ↦ by
      let hm := memLp_holderEdgeFun hb hT γ hγ hγ_mem u
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1 ?_
      rw [norm_sq_lp_two, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg]
      have hsq_eq : ∫ s, (hm.toLp _ s) ^ 2 ∂volume.restrict (Ioo 0 c) =
          ∫ s in Ioo 0 c, (holderEdgeFun hb hT γ hγ_mem u s) ^ 2 :=
        integral_congr_ae (hm.coeFn_toLp.mono fun _ hs ↦ congrArg (· ^ 2) hs)
      change ∫ s in Ioo 0 c, (hm.toLp _ s) ^ 2 ≤ _; rw [hsq_eq]
      refine (setIntegral_mono_on hm.integrable_sq
        (integrableOn_const (C := (‖rectHolderEmbedCLM hb hT‖ * ‖u‖) ^ 2)
          (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_
      · have hsIcc := Ioo_subset_Icc_self hs; simp only [holderEdgeFun, hsIcc, ↓reduceDIte]
        have h1 : |rectHolderEmbedCLM hb hT u ⟨γ s, hγ_mem s hsIcc⟩| ≤
            ‖rectHolderEmbedCLM hb hT‖ * ‖u‖ := by
          simpa [Real.norm_eq_abs] using
            (TauCeti.HolderSpace.norm_apply_le (rectHolderEmbedCLM hb hT u) _).trans
              ((rectHolderEmbedCLM hb hT).le_opNorm u)
        exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1)
      · rw [setIntegral_const, smul_eq_mul]; ring

private theorem mkEdgeTraceCLM_eq_rectHolderEmbedCLM_ae {b Ttilde c : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (γ : ℝ → Plane2) (hγ : Continuous γ)
    (hγ_mem : ∀ s ∈ Icc 0 c, γ s ∈ rectCl(b, Ttilde)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ C ^ 2 * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    (u : rectH(b, Ttilde, 2)) :
    (mkEdgeTraceCLM γ hγ hC hbound
      (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)] holderEdgeFun hb hT γ hγ_mem u := by
  let L₁ := (mkEdgeTraceCLM γ hγ hC hbound).comp
    (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2))
  let L₂ := holderEdgeToLpCLM hb hT γ hγ hγ_mem
  have hclm : L₁ = L₂ := clm_eq_of_eq_on_ofRectTestFunction hb hT 2 L₁ L₂ fun psi ↦ by
    have hcast : WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2)
        (ofRectTestFunction b Ttilde 2 psi) = ofRectTestFunction b Ttilde 1 psi := by
      rw [ofRectTestFunction_eq_ofRectContDiffOn, ofRectTestFunction_eq_ofRectContDiffOn]
      exact castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2) _ _
    change mkEdgeTraceCLM γ hγ hC hbound
      (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) (ofRectTestFunction b Ttilde 2 psi)) =
      L₂ (ofRectTestFunction b Ttilde 2 psi)
    have hedge : edgeTestLinearMap c γ hγ psi =
        (memLp_slice_of_continuousOn (a := 0) (c := c)
          (psi.contDiff.continuous.comp hγ).continuousOn).toLp (psi ∘ γ) := rfl
    have hhold : L₂ (ofRectTestFunction b Ttilde 2 psi) =
        (memLp_holderEdgeFun hb hT γ hγ hγ_mem (ofRectTestFunction b Ttilde 2 psi)).toLp
          (holderEdgeFun hb hT γ hγ_mem (ofRectTestFunction b Ttilde 2 psi)) := rfl
    rw [hcast, mkEdgeTraceCLM, extendFromTestFunctionsCLM_ofRectTestFunction hb hT, hedge, hhold]
    apply Lp.ext
    filter_upwards [(memLp_slice_of_continuousOn (a := 0) (c := c)
        (psi.contDiff.continuous.comp hγ).continuousOn).coeFn_toLp,
      (memLp_holderEdgeFun hb hT γ hγ hγ_mem (ofRectTestFunction b Ttilde 2 psi)).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsIoo
    have hsIcc := Ioo_subset_Icc_self hsIoo
    rw [hs2]; simp only [holderEdgeFun, hsIcc, ↓reduceDIte]
    rw [ofRectTestFunction_eq_ofRectSmooth]
    exact hs1.trans (rectHolderEmbedCLM_eq_of_continuousOn hb hT
      (ofRectSmooth b Ttilde 2 psi psi.contDiff) psi.contDiff.continuous.continuousOn
      (value_ofRectSmooth_ae b Ttilde 2 psi psi.contDiff) ⟨γ s, hγ_mem s hsIcc⟩).symm
  have hu : L₁ u = L₂ u := congrArg (fun T ↦ T u) hclm
  change (L₁ u : ℝ → ℝ) =ᵐ[_] _; rw [hu]
  exact (memLp_holderEdgeFun hb hT γ hγ hγ_mem u).coeFn_toLp

/-- Left-edge `L²(0, Ttilde)` trace operator `u ↦ u(0, ·)` on `H¹(R)`. -/
def traceLeftCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 1) →L[ℝ] edgeLp(Ttilde) :=
  mkEdgeTraceCLM (fun t ↦ planePt 0 t) (contDiff_planePt_right 0).continuous
    (Real.sqrt_nonneg (b⁻¹ + 1)) fun _ hf ↦ by
      rw [Real.sq_sqrt (by positivity)]; exact (edge_l2_sq_le_h1_of_contDiffOn hb hT hf).1

/-- Right-edge `L²(0, Ttilde)` trace operator `u ↦ u(b, ·)` on `H¹(R)`. -/
def traceRightCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 1) →L[ℝ] edgeLp(Ttilde) :=
  mkEdgeTraceCLM (fun t ↦ planePt b t) (contDiff_planePt_right b).continuous
    (Real.sqrt_nonneg (b⁻¹ + 1)) fun _ hf ↦ by
      rw [Real.sq_sqrt (by positivity)]; exact (edge_l2_sq_le_h1_of_contDiffOn hb hT hf).2.1

/-- Bottom-edge `L²(0, b)` trace operator `u ↦ u(·, 0)` on `H¹(R)`. -/
def traceBottomCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 1) →L[ℝ] edgeLp(b) :=
  mkEdgeTraceCLM (fun y ↦ planePt y 0) (contDiff_planePt_left 0).continuous
    (Real.sqrt_nonneg (Ttilde⁻¹ + 1)) fun _ hf ↦ by
      rw [Real.sq_sqrt (by positivity)]; exact (edge_l2_sq_le_h1_of_contDiffOn hb hT hf).2.2.1

/-- Top-edge `L²(0, b)` trace operator `u ↦ u(·, Ttilde)` on `H¹(R)`. -/
def traceTopCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 1) →L[ℝ] edgeLp(b) :=
  mkEdgeTraceCLM (fun y ↦ planePt y Ttilde) (contDiff_planePt_left Ttilde).continuous
    (Real.sqrt_nonneg (Ttilde⁻¹ + 1)) fun _ hf ↦ by
      rw [Real.sq_sqrt (by positivity)]; exact (edge_l2_sq_le_h1_of_contDiffOn hb hT hf).2.2.2

/-- Norm bound `‖traceLeftCLM u‖ ≤ √(b⁻¹ + 1) ‖u‖` on `H¹(R)`. -/
theorem norm_traceLeftCLM_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 1)) :
    ‖traceLeftCLM hb hT u‖ ≤ Real.sqrt (b⁻¹ + 1) * ‖u‖ :=
  norm_mkEdgeTraceCLM_le hb hT _ _ _ _ u

/-- Norm bound `‖traceRightCLM u‖ ≤ √(b⁻¹ + 1) ‖u‖` on `H¹(R)`. -/
theorem norm_traceRightCLM_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 1)) :
    ‖traceRightCLM hb hT u‖ ≤ Real.sqrt (b⁻¹ + 1) * ‖u‖ :=
  norm_mkEdgeTraceCLM_le hb hT _ _ _ _ u

/-- Norm bound `‖traceBottomCLM u‖ ≤ √(Ttilde⁻¹ + 1) ‖u‖` on `H¹(R)`. -/
theorem norm_traceBottomCLM_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 1)) :
    ‖traceBottomCLM hb hT u‖ ≤ Real.sqrt (Ttilde⁻¹ + 1) * ‖u‖ :=
  norm_mkEdgeTraceCLM_le hb hT _ _ _ _ u

/-- Norm bound `‖traceTopCLM u‖ ≤ √(Ttilde⁻¹ + 1) ‖u‖` on `H¹(R)`. -/
theorem norm_traceTopCLM_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 1)) :
    ‖traceTopCLM hb hT u‖ ≤ Real.sqrt (Ttilde⁻¹ + 1) * ‖u‖ :=
  norm_mkEdgeTraceCLM_le hb hT _ _ _ _ u

/-- Classical `C¹(\bar R)` slice agreement of `traceLeftCLM`. -/
theorem traceLeftCLM_ofRectContDiffOn_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)) :
    (traceLeftCLM hb hT (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 Ttilde)] fun t ↦ f (planePt 0 t) :=
  mkEdgeTraceCLM_ofRectContDiffOn_ae hb hT _ _
    (fun _ ht ↦ planePt_mem_closure_rectOpens hb hT ⟨le_rfl, hb.le⟩ (Ioo_subset_Icc_self ht))
    _ _ hf

/-- Classical `C¹(\bar R)` slice agreement of `traceRightCLM`. -/
theorem traceRightCLM_ofRectContDiffOn_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)) :
    (traceRightCLM hb hT (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 Ttilde)] fun t ↦ f (planePt b t) :=
  mkEdgeTraceCLM_ofRectContDiffOn_ae hb hT _ _
    (fun _ ht ↦ planePt_mem_closure_rectOpens hb hT ⟨hb.le, le_rfl⟩ (Ioo_subset_Icc_self ht))
    _ _ hf

/-- Classical `C¹(\bar R)` slice agreement of `traceBottomCLM`. -/
theorem traceBottomCLM_ofRectContDiffOn_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)) :
    (traceBottomCLM hb hT (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦ f (planePt y 0) :=
  mkEdgeTraceCLM_ofRectContDiffOn_ae hb hT _ _
    (fun _ hy ↦ planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) ⟨le_rfl, hT.le⟩)
    _ _ hf

/-- Classical `C¹(\bar R)` slice agreement of `traceTopCLM`. -/
theorem traceTopCLM_ofRectContDiffOn_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)) :
    (traceTopCLM hb hT (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦ f (planePt y Ttilde) :=
  mkEdgeTraceCLM_ofRectContDiffOn_ae hb hT _ _
    (fun _ hy ↦ planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) ⟨hT.le, le_rfl⟩)
    _ _ hf

/-- Agreement of `traceLeftCLM` on `H²(R)` with `rectHolderEmbedCLM` along `y = 0`. -/
theorem traceLeftCLM_eq_rectHolderEmbedCLM_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    (traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 Ttilde)] fun t ↦ if ht : t ∈ Icc 0 Ttilde then
        rectHolderEmbedCLM hb hT u
          ⟨planePt 0 t, planePt_mem_closure_rectOpens hb hT ⟨le_rfl, hb.le⟩ ht⟩ else 0 :=
  mkEdgeTraceCLM_eq_rectHolderEmbedCLM_ae hb hT _ _
    (fun _ ht ↦ planePt_mem_closure_rectOpens hb hT ⟨le_rfl, hb.le⟩ ht) _ _ u

/-- Agreement of `traceRightCLM` on `H²(R)` with `rectHolderEmbedCLM` along `y = b`. -/
theorem traceRightCLM_eq_rectHolderEmbedCLM_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    (traceRightCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 Ttilde)] fun t ↦ if ht : t ∈ Icc 0 Ttilde then
        rectHolderEmbedCLM hb hT u
          ⟨planePt b t, planePt_mem_closure_rectOpens hb hT ⟨hb.le, le_rfl⟩ ht⟩ else 0 :=
  mkEdgeTraceCLM_eq_rectHolderEmbedCLM_ae hb hT _ _
    (fun _ ht ↦ planePt_mem_closure_rectOpens hb hT ⟨hb.le, le_rfl⟩ ht) _ _ u

/-- Agreement of `traceBottomCLM` on `H²(R)` with `rectHolderEmbedCLM` along `t = 0`. -/
theorem traceBottomCLM_eq_rectHolderEmbedCLM_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    (traceBottomCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦ if hy : y ∈ Icc 0 b then
        rectHolderEmbedCLM hb hT u
          ⟨planePt y 0, planePt_mem_closure_rectOpens hb hT hy ⟨le_rfl, hT.le⟩⟩ else 0 :=
  mkEdgeTraceCLM_eq_rectHolderEmbedCLM_ae hb hT _ _
    (fun _ hy ↦ planePt_mem_closure_rectOpens hb hT hy ⟨le_rfl, hT.le⟩) _ _ u

/-- Agreement of `traceTopCLM` on `H²(R)` with `rectHolderEmbedCLM` along `t = Ttilde`. -/
theorem traceTopCLM_eq_rectHolderEmbedCLM_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    (traceTopCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦ if hy : y ∈ Icc 0 b then
        rectHolderEmbedCLM hb hT u
          ⟨planePt y Ttilde, planePt_mem_closure_rectOpens hb hT hy ⟨hT.le, le_rfl⟩⟩ else 0 :=
  mkEdgeTraceCLM_eq_rectHolderEmbedCLM_ae hb hT _ _
    (fun _ hy ↦ planePt_mem_closure_rectOpens hb hT hy ⟨hT.le, le_rfl⟩) _ _ u

/-! ### `H¹` edge trace operators on `H²(R)` -/

private theorem memLp_iteratedFDeriv_slice_of_testFunction (c : ℝ) (γ : ℝ → Plane2)
    (hγ : ContDiff ℝ ∞ γ) (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i (fun s ↦ psi (γ s))) 2
      (volume.restrict (intervalOpens 0 c)) := fun i _ ↦ by
  change MemLp (iteratedFDeriv ℝ i (psi ∘ γ)) 2 (volume.restrict (Ioo 0 c))
  have hcont : Continuous (iteratedFDeriv ℝ i (psi ∘ γ)) :=
    (psi.contDiff.comp hγ).continuous_iteratedFDeriv (by simp)
  exact memLp_slice_of_continuousOn (a := 0) (c := c) hcont.continuousOn

private def intervalTestFun (c : ℝ) (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ)
    (psi : 𝓓((⊤ : Opens Plane2), ℝ)) : intH(0, c, 1) :=
  WkpHilbert.ofContDiffOn (intervalOpens 0 c) 1 (fun s ↦ psi (γ s))
    ((psi.contDiff.comp hγ).of_le (by simp)).contDiffOn
    (memLp_iteratedFDeriv_slice_of_testFunction c γ hγ psi)

private def intervalTestLinearMap (c : ℝ) (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ) :
    𝓓((⊤ : Opens Plane2), ℝ) →ₗ[ℝ] intH(0, c, 1) where
  toFun := intervalTestFun c γ hγ
  map_add' p q := by
    apply WkpHilbert.valueCLM_injective (intervalOpens 0 c) 1
    rw [map_add]
    apply Lp.ext
    have hpq : (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ (p + q)) : ℝ → ℝ)
        =ᵐ[volume.restrict (intervalOpens 0 c)] fun s ↦ (p + q) (γ s) :=
      WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
    have hp : (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ p) : ℝ → ℝ)
        =ᵐ[volume.restrict (intervalOpens 0 c)] fun s ↦ p (γ s) :=
      WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
    have hq : (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ q) : ℝ → ℝ)
        =ᵐ[volume.restrict (intervalOpens 0 c)] fun s ↦ q (γ s) :=
      WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
    filter_upwards [hpq, Lp.coeFn_add (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ p))
      (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ q)), hp, hq] with s hs_pq hadd hs_p hs_q
    rw [hs_pq, hadd, Pi.add_apply, hs_p, hs_q]; rfl
  map_smul' r p := by
    rw [RingHom.id_apply]
    apply WkpHilbert.valueCLM_injective (intervalOpens 0 c) 1
    rw [map_smul]
    apply Lp.ext
    have hrp : (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ (r • p)) : ℝ → ℝ)
        =ᵐ[volume.restrict (intervalOpens 0 c)] fun s ↦ (r • p) (γ s) :=
      WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
    have hp : (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ p) : ℝ → ℝ)
        =ᵐ[volume.restrict (intervalOpens 0 c)] fun s ↦ p (γ s) :=
      WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
    filter_upwards [hrp, Lp.coeFn_smul r (shVal(intervalOpens 0 c, 1) (intervalTestFun c γ hγ p)),
      hp] with s hs_rp hsm hs_p
    rw [hs_rp, hsm, Pi.smul_apply, hs_p]; rfl

private theorem intervalTest_lineDeriv_ae (c : ℝ) (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ)
    (v : Plane2) (hdγ : ∀ psi : 𝓓((⊤ : Opens Plane2), ℝ), ∀ s,
      HasDerivAt (fun r ↦ psi (γ r)) (fderiv ℝ psi (γ s) v) s) (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    (shVal(intervalOpens 0 c, 0) (shLine(intervalOpens 0 c, 0, (1 : ℝ))
      (intervalTestLinearMap c γ hγ psi)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)] fun s ↦ fderiv ℝ psi (γ s) v := by
  have hval : (shVal(intervalOpens 0 c, 1) (intervalTestLinearMap c γ hγ psi) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)] fun s ↦ psi (γ s) :=
    WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
  have hd : ∀ s ∈ intervalOpens 0 c, HasLineDerivAt ℝ (fun r ↦ psi (γ r))
      (fderiv ℝ psi (γ s) v) s (1 : ℝ) := fun s _ ↦ by
    rw [HasLineDerivAt]
    have hc := (hdγ psi s).comp_of_eq 0 ((hasDerivAt_const 0 s).add (hasDerivAt_id 0))
      (add_zero s).symm
    convert hc using 1
    · ext t; change psi (γ (s + t • (1 : ℝ))) = psi (γ (s + t)); simp
    · ring
  have hdf_c : Continuous (fun s ↦ fderiv ℝ psi (γ s) v) :=
    (((contDiff_infty_iff_fderiv.1 psi.contDiff).2).clm_apply contDiff_const).continuous.comp
      hγ.continuous
  exact (WkpHilbert.hasWeakLineDerivOn_lineDerivCLM (1 : ℝ)
    (intervalTestLinearMap c γ hγ psi)).ae_eq
    ((TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((psi.contDiff.continuous.comp hγ.continuous).continuousOn.locallyIntegrableOn
        measurableSet_Ioo)
      (hdf_c.continuousOn.locallyIntegrableOn measurableSet_Ioo) hd).congr_ae hval.symm)

private theorem mkEdgeH1Trace_bound {b Ttilde c : ℝ}
    (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ) (v : Plane2) (hv : ‖v‖ = 1)
    (hdγ : ∀ psi : 𝓓((⊤ : Opens Plane2), ℝ), ∀ s,
      HasDerivAt (fun r ↦ psi (γ r)) (fderiv ℝ psi (γ s) v) s)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ K * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    ‖intervalTestLinearMap c γ hγ psi‖ ≤
      Real.sqrt (2 * K) * ‖ofRectTestFunction b Ttilde 2 psi‖ := by
  let u := intervalTestLinearMap c γ hγ psi
  have hval : (shVal(intervalOpens 0 c, 1) u : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)] fun s ↦ psi (γ s) :=
    WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _
  have hder := intervalTest_lineDeriv_ae c γ hγ v hdγ psi
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_WkpHilbert_one_intervalOpens,
    norm_sq_lp_two, norm_sq_lp_two]
  change (∫ s in Ioo 0 c, (shVal(intervalOpens 0 c, 1) u s) ^ 2) +
    (∫ s in Ioo 0 c, (shVal(intervalOpens 0 c, 0)
      (shLine(intervalOpens 0 c, 0, 1) u) s) ^ 2) ≤ _
  rw [integral_congr_ae (hval.mono fun _ hs ↦ congrArg (· ^ 2) hs),
    integral_congr_ae (hder.mono fun _ hs ↦ congrArg (· ^ 2) hs)]
  have hdf_sm : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ psi x v) :=
    ((contDiff_infty_iff_fderiv.1 psi.contDiff).2).clm_apply contDiff_const
  have h1 := hbound psi (psi.contDiff.of_le (by simp)).contDiffOn
  have h2 := hbound (fun x ↦ fderiv ℝ psi x v) (hdf_sm.of_le (by simp)).contDiffOn
  have hcast : ofRectContDiffOn b Ttilde 1 (psi : Plane2 → ℝ)
      (psi.contDiff.of_le (by simp)).contDiffOn =
        WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2)
          (ofRectTestFunction b Ttilde 2 psi) := by
    rw [ofRectTestFunction_eq_ofRectContDiffOn]
    exact (castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2) _ _).symm
  have hdv : ofRectContDiffOn b Ttilde 1 (fun x ↦ fderiv ℝ psi x v)
      (hdf_sm.of_le (by simp)).contDiffOn =
        shLine(rectOpens b Ttilde, 1, v) (ofRectTestFunction b Ttilde 2 psi) := by
    rw [ofRectTestFunction_eq_ofRectContDiffOn]
    exact (lineDerivCLM_ofRectContDiffOn b Ttilde 1 v _ _ fun x _ ↦
      ((psi.contDiff.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v).symm
  have hn1_le : ‖ofRectContDiffOn b Ttilde 1 (psi : Plane2 → ℝ)
      (psi.contDiff.of_le (by simp)).contDiffOn‖ ≤
        ‖ofRectTestFunction b Ttilde 2 psi‖ := by
    rw [hcast]; exact WkpHilbert.norm_castOrderLECLM_le _ _
  have hn2_le : ‖ofRectContDiffOn b Ttilde 1 (fun x ↦ fderiv ℝ psi x v)
      (hdf_sm.of_le (by simp)).contDiffOn‖ ≤
        ‖ofRectTestFunction b Ttilde 2 psi‖ := by
    rw [hdv]; exact (WkpHilbert.norm_lineDerivCLM_le v _).trans_eq (by rw [hv, one_mul])
  have hn1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hn1_le
  have hn2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hn2_le
  nlinarith

private def mkEdgeH1TraceCLM {b Ttilde c : ℝ}
    (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ) (v : Plane2) (hv : ‖v‖ = 1)
    (hdγ : ∀ psi : 𝓓((⊤ : Opens Plane2), ℝ), ∀ s,
      HasDerivAt (fun r ↦ psi (γ r)) (fderiv ℝ psi (γ s) v) s)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ K * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2) :
    rectH(b, Ttilde, 2) →L[ℝ] intH(0, c, 1) :=
  extendFromTestFunctionsCLM 2 (intervalTestLinearMap c γ hγ) (Real.sqrt (2 * K))
    (mkEdgeH1Trace_bound γ hγ v hv hdγ hK hbound)

private theorem valueCLM_mkEdgeH1TraceCLM {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ) (v : Plane2) (hv : ‖v‖ = 1)
    (hdγ : ∀ psi : 𝓓((⊤ : Opens Plane2), ℝ), ∀ s,
      HasDerivAt (fun r ↦ psi (γ r)) (fderiv ℝ psi (γ s) v) s)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ K * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    (trCLM : rectH(b, Ttilde, 1) →L[ℝ] edgeLp(c))
    (htr_ae : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      (trCLM (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 c)] fun s ↦ f (γ s)) (u : rectH(b, Ttilde, 2)) :
    shVal(intervalOpens 0 c, 1) (mkEdgeH1TraceCLM γ hγ v hv hdγ hK hbound u) =
      trCLM (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) := by
  refine (denseRange_ofRectTestFunction hb hT 2).induction_on u
    (isClosed_eq (shVal(intervalOpens 0 c, 1).continuous.comp
        (mkEdgeH1TraceCLM γ hγ v hv hdγ hK hbound).continuous)
      (trCLM.continuous.comp (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2)).continuous))
    fun psi ↦ ?_
  apply Lp.ext
  have h1 : shVal(intervalOpens 0 c, 1)
      (mkEdgeH1TraceCLM γ hγ v hv hdγ hK hbound (ofRectTestFunction b Ttilde 2 psi)) =
      shVal(intervalOpens 0 c, 1) (intervalTestLinearMap c γ hγ psi) := by
    dsimp only [mkEdgeH1TraceCLM]
    rw [extendFromTestFunctionsCLM_ofRectTestFunction hb hT]
  have h2 : trCLM (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2)
      (ofRectTestFunction b Ttilde 2 psi)) =
      trCLM (ofRectContDiffOn b Ttilde 1 psi (psi.contDiff.of_le (by simp)).contDiffOn) := by
    rw [ofRectTestFunction_eq_ofRectContDiffOn, castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2)]
  rw [h1, h2]
  exact (WkpHilbert.valueCLM_ofContDiffOn_ae (intervalOpens 0 c) 1 _ _ _).trans
    (htr_ae psi (psi.contDiff.of_le (by simp)).contDiffOn).symm

private theorem lineDeriv_mkEdgeH1TraceCLM {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (γ : ℝ → Plane2) (hγ : ContDiff ℝ ∞ γ) (v : Plane2) (hv : ‖v‖ = 1)
    (hdγ : ∀ psi : 𝓓((⊤ : Opens Plane2), ℝ), ∀ s,
      HasDerivAt (fun r ↦ psi (γ r)) (fderiv ℝ psi (γ s) v) s)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      ∫ s in Ioo 0 c, f (γ s) ^ 2 ≤ K * ‖ofRectContDiffOn b Ttilde 1 f hf‖ ^ 2)
    (trCLM : rectH(b, Ttilde, 1) →L[ℝ] edgeLp(c))
    (htr_ae : ∀ (f : Plane2 → ℝ) (hf : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde)),
      (trCLM (ofRectContDiffOn b Ttilde 1 f hf) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 c)] fun s ↦ f (γ s)) (u : rectH(b, Ttilde, 2)) :
    shVal(intervalOpens 0 c, 0) (shLine(intervalOpens 0 c, 0, (1 : ℝ))
      (mkEdgeH1TraceCLM γ hγ v hv hdγ hK hbound u)) =
      trCLM (shLine(rectOpens b Ttilde, 1, v) u) := by
  refine (denseRange_ofRectTestFunction hb hT 2).induction_on u
    (isClosed_eq ((shVal(intervalOpens 0 c, 0).continuous.comp
          shLine(intervalOpens 0 c, 0, (1 : ℝ)).continuous).comp
        (mkEdgeH1TraceCLM γ hγ v hv hdγ hK hbound).continuous)
      (trCLM.continuous.comp shLine(rectOpens b Ttilde, 1, v).continuous))
    fun psi ↦ ?_
  apply Lp.ext
  have hdf_c1 : ContDiffOn ℝ (1 : ℕ) (fun x ↦ fderiv ℝ psi x v) rectCl(b, Ttilde) :=
    ((((contDiff_infty_iff_fderiv.1 psi.contDiff).2).clm_apply contDiff_const).of_le
      (by simp)).contDiffOn
  have h1 : shVal(intervalOpens 0 c, 0) (shLine(intervalOpens 0 c, 0, (1 : ℝ))
      (mkEdgeH1TraceCLM γ hγ v hv hdγ hK hbound (ofRectTestFunction b Ttilde 2 psi))) =
      shVal(intervalOpens 0 c, 0) (shLine(intervalOpens 0 c, 0, (1 : ℝ))
        (intervalTestLinearMap c γ hγ psi)) := by
    dsimp only [mkEdgeH1TraceCLM]
    rw [extendFromTestFunctionsCLM_ofRectTestFunction hb hT]
  have h2 : trCLM (shLine(rectOpens b Ttilde, 1, v) (ofRectTestFunction b Ttilde 2 psi)) =
      trCLM (ofRectContDiffOn b Ttilde 1 (fun x ↦ fderiv ℝ psi x v) hdf_c1) := by
    rw [ofRectTestFunction_eq_ofRectContDiffOn,
      lineDerivCLM_ofRectContDiffOn b Ttilde 1 v _ hdf_c1 fun x _ ↦
        ((psi.contDiff.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v]
  rw [h1, h2]
  exact (intervalTest_lineDeriv_ae c γ hγ v hdγ psi).trans (htr_ae _ hdf_c1).symm

/-- Bottom-edge `H¹(0, b)` trace operator `u ↦ u(·, 0)` on `H²(R)`. -/
def traceBottomH1CLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 2) →L[ℝ] intH(0, b, 1) :=
  mkEdgeH1TraceCLM (fun y ↦ planePt y 0) (contDiff_planePt_left 0) eY norm_eY
    (fun psi y ↦ hasDerivAt_planePt_left
      (((psi.contDiff.differentiable (by simp)) (planePt y 0)).hasFDerivAt.hasLineDerivAt eY))
    (by positivity : 0 ≤ Ttilde⁻¹ + 1)
    (fun _ hf ↦ (edge_l2_sq_le_h1_of_contDiffOn hb hT hf).2.2.1)

/-- Left-edge `H¹(0, Ttilde)` trace operator `u ↦ u(0, ·)` on `H²(R)`. -/
def traceLeftH1CLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 2) →L[ℝ] intH(0, Ttilde, 1) :=
  mkEdgeH1TraceCLM (fun t ↦ planePt 0 t) (contDiff_planePt_right 0) eT norm_eT
    (fun psi t ↦ hasDerivAt_planePt_right
      (((psi.contDiff.differentiable (by simp)) (planePt 0 t)).hasFDerivAt.hasLineDerivAt eT))
    (by positivity : 0 ≤ b⁻¹ + 1)
    (fun _ hf ↦ (edge_l2_sq_le_h1_of_contDiffOn hb hT hf).1)

/-- `L²` value of `traceBottomH1CLM u` equals `traceBottomCLM (cast u)`. -/
theorem valueCLM_traceBottomH1CLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    shVal(intervalOpens 0 b, 1) (traceBottomH1CLM hb hT u) =
      traceBottomCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) :=
  valueCLM_mkEdgeH1TraceCLM hb hT _ _ _ _ _ _ _ (traceBottomCLM hb hT)
    (fun _ hf ↦ traceBottomCLM_ofRectContDiffOn_ae hb hT hf) u

/-- Weak derivative of `traceBottomH1CLM u` equals `traceBottomCLM (∂_y u)`. -/
theorem lineDeriv_traceBottomH1CLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    shVal(intervalOpens 0 b, 0) (shLine(intervalOpens 0 b, 0, (1 : ℝ)) (traceBottomH1CLM hb hT u)) =
      traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) :=
  lineDeriv_mkEdgeH1TraceCLM hb hT _ _ _ _ _ _ _ (traceBottomCLM hb hT)
    (fun _ hf ↦ traceBottomCLM_ofRectContDiffOn_ae hb hT hf) u

/-- Squared `H¹(0, c)` norm of the restricted bottom trace of `u ∈ H²(R)`. -/
theorem norm_sq_restrict_traceBottomH1CLM {b Ttilde c : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hcb : c ≤ b) (u : rectH(b, Ttilde, 2)) :
    ‖WkpHilbert.restrictCLM (intervalOpens_le_right hcb) 1 (traceBottomH1CLM hb hT u)‖ ^ 2 =
      ∫ y in Ioo 0 c, ((traceBottomCLM hb hT
          (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) y) ^ 2 +
        (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2) := by
  have hsub := intervalOpens_le_right (a := (0 : ℝ)) hcb
  rw [norm_sq_WkpHilbert_one_intervalOpens, lineDerivCLM_restrictCLM, norm_sq_lp_two,
    norm_sq_lp_two]
  have h1 : (shVal(intervalOpens 0 c, 1)
      (WkpHilbert.restrictCLM hsub 1 (traceBottomH1CLM hb hT u)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)]
        traceBottomCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) := by
    have ha := (WkpHilbert.valueCLM_restrictCLM_ae hsub 1
      (traceBottomH1CLM hb hT u)).filter_mono (ae_mono (le_of_eq rfl))
    rwa [valueCLM_traceBottomH1CLM hb hT u] at ha
  have h2 : (shVal(intervalOpens 0 c, 0) (WkpHilbert.restrictCLM hsub 0
      (shLine(intervalOpens 0 b, 0, (1 : ℝ)) (traceBottomH1CLM hb hT u))) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 c)]
        traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) := by
    have ha := (WkpHilbert.valueCLM_restrictCLM_ae hsub 0
      (shLine(intervalOpens 0 b, 0, (1 : ℝ)) (traceBottomH1CLM hb hT u))).filter_mono
      (ae_mono (le_of_eq rfl))
    rwa [lineDeriv_traceBottomH1CLM hb hT u] at ha
  have hi1_b : IntegrableOn (fun y ↦ (traceBottomCLM hb hT
      (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) y) ^ 2) (Ioo 0 b) volume :=
    (Lp.memLp _).integrable_sq
  have hi2_b : IntegrableOn (fun y ↦ (traceBottomCLM hb hT
      (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2) (Ioo 0 b) volume :=
    (Lp.memLp _).integrable_sq
  have hi1 := hi1_b.mono_set (Ioo_subset_Ioo_right hcb)
  have hi2 := hi2_b.mono_set (Ioo_subset_Ioo_right hcb)
  change (∫ y in Ioo 0 c, (shVal(intervalOpens 0 c, 1)
      (WkpHilbert.restrictCLM hsub 1 (traceBottomH1CLM hb hT u)) y) ^ 2) +
    (∫ y in Ioo 0 c, (shVal(intervalOpens 0 c, 0) (WkpHilbert.restrictCLM hsub 0
      (shLine(intervalOpens 0 b, 0, 1) (traceBottomH1CLM hb hT u))) y) ^ 2) = _
  rw [integral_congr_ae (h1.mono fun _ hy ↦ congrArg (· ^ 2) hy),
    integral_congr_ae (h2.mono fun _ hy ↦ congrArg (· ^ 2) hy), ← integral_add hi1 hi2]

/-- `L²` value of `traceLeftH1CLM u` equals `traceLeftCLM (cast u)`. -/
theorem valueCLM_traceLeftH1CLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    shVal(intervalOpens 0 Ttilde, 1) (traceLeftH1CLM hb hT u) =
      traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) :=
  valueCLM_mkEdgeH1TraceCLM hb hT _ _ _ _ _ _ _ (traceLeftCLM hb hT)
    (fun _ hf ↦ traceLeftCLM_ofRectContDiffOn_ae hb hT hf) u

/-- Weak derivative of `traceLeftH1CLM u` equals `traceLeftCLM (∂_t u)`. -/
theorem lineDeriv_traceLeftH1CLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    shVal(intervalOpens 0 Ttilde, 0)
        (shLine(intervalOpens 0 Ttilde, 0, (1 : ℝ)) (traceLeftH1CLM hb hT u)) =
      traceLeftCLM hb hT (partialTCLM (rectOpens b Ttilde) 1 u) :=
  lineDeriv_mkEdgeH1TraceCLM hb hT _ _ _ _ _ _ _ (traceLeftCLM hb hT)
    (fun _ hf ↦ traceLeftCLM_ofRectContDiffOn_ae hb hT hf) u

/-- If `u(0, ·) = 0` in `L²(0, Ttilde)` for `u ∈ H²(R)`, then `u_t(0, ·) = 0` in `L²(0, Ttilde)`. -/
theorem traceLeft_partialT_eq_zero_of_traceLeft_eq_zero {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {u : rectH(b, Ttilde, 2)}
    (hu : traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) = 0) :
    traceLeftCLM hb hT (partialTCLM (rectOpens b Ttilde) 1 u) = 0 := by
  have htr0 : traceLeftH1CLM hb hT u = 0 :=
    WkpHilbert.valueCLM_injective (intervalOpens 0 Ttilde) 1 <| by
      rw [map_zero]; apply Lp.ext; rw [valueCLM_traceLeftH1CLM, hu]; rfl
  apply Lp.ext; rw [← lineDeriv_traceLeftH1CLM hb hT u, htr0, map_zero, map_zero]; rfl

/-- If `u(0, ·) = 0` in `L²(0, Ttilde)` for `u ∈ H²(R)`, then `rectHolderEmbedCLM` vanishes on
the entire left edge `{0} × [0, Ttilde]`. -/
theorem rectHolderEmbedCLM_left_eq_zero_of_traceLeft_eq_zero {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {u : rectH(b, Ttilde, 2)}
    (hu : traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 Ttilde) :
    rectHolderEmbedCLM hb hT u
      ⟨planePt 0 t, planePt_mem_closure_rectOpens hb hT ⟨le_rfl, hb.le⟩ ht⟩ = 0 := by
  let φ : ℝ → ℝ := fun s ↦ rectHolderEmbedCLM hb hT u
    ⟨planePt 0 (max 0 (min Ttilde s)), planePt_mem_closure_rectOpens hb hT ⟨le_rfl, hb.le⟩
      ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩
  have hφ_c : Continuous φ :=
    (TauCeti.HolderSpace.continuous (rectHolderEmbedCLM hb hT u)).comp
      (((contDiff_planePt_right 0).continuous.comp
        (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _)
  have hae0 : ∀ᵐ s ∂volume.restrict (Ioo 0 Ttilde), φ s = 0 := by
    filter_upwards [(traceLeftCLM_eq_rectHolderEmbedCLM_ae hb hT u).symm.trans
      (hu ▸ Lp.coeFn_zero ℝ 2 _), ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hsIcc := Ioo_subset_Icc_self hsIoo
    simp only [hsIcc, ↓reduceDIte, Pi.zero_apply] at hs
    dsimp only [φ]
    have hcl : max 0 (min Ttilde s) = s := by
      rw [min_eq_right hsIcc.2, max_eq_right hsIcc.1]
    simpa [hcl] using hs
  have hint_zero : ∀ s ∈ Ioo 0 Ttilde, φ s = 0 := fun s hs ↦ by
    by_contra hne
    have hopen : IsOpen (Ioo 0 Ttilde ∩ {r | φ r ≠ 0}) :=
      isOpen_Ioo.inter (isOpen_ne_fun hφ_c continuous_const)
    have hpos := hopen.measure_ne_zero volume ⟨s, hs, hne⟩
    have hnull : volume (Ioo 0 Ttilde ∩ {r | φ r ≠ 0}) = 0 := by
      have hr : (volume.restrict (Ioo 0 Ttilde)) {r | φ r ≠ 0} = 0 := ae_iff.1 hae0
      rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hr
    exact hpos hnull
  have hcl_zero : ∀ s ∈ Icc 0 Ttilde, φ s = 0 := by
    rw [← closure_Ioo hT.ne]
    exact closure_minimal (fun s hs ↦ hint_zero s hs) (isClosed_eq hφ_c continuous_const)
  have hts : max 0 (min Ttilde t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
  simpa [φ, hts] using hcl_zero t ht

/-! ### Closed homogeneous boundary subspaces, convex admissible balls, and Carleman weight -/

/-- Closed Hilbert subspace `{u ∈ H²(R) | u(0, ·) = 0, u_y(0, ·) = 0, u_y(b, ·) = 0}`. -/
def h02Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    Submodule ℝ rectH(b, Ttilde, 2) :=
  ((traceLeftCLM hb hT).comp (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2))).ker ⊓
    (((traceLeftCLM hb hT).comp (partialYCLM (rectOpens b Ttilde) 1)).ker ⊓
      ((traceRightCLM hb hT).comp (partialYCLM (rectOpens b Ttilde) 1)).ker)

/-- Closed Hilbert subspace `H⁴(R) ∩ H₀²(R)`. -/
def h04Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    Submodule ℝ rectH(b, Ttilde, 4) :=
  (h02Submodule hb hT).comap (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4)).toLinearMap

private def bcTraceCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] edgeLp(Ttilde) × edgeLp(Ttilde) × edgeLp(Ttilde) :=
  ((traceLeftCLM hb hT).comp (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 4))).prod
    ((((traceLeftCLM hb hT).comp (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3))).comp
        (partialYCLM (rectOpens b Ttilde) 3)).prod
      (((traceRightCLM hb hT).comp (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3))).comp
        (partialYCLM (rectOpens b Ttilde) 3)))

/-- Open convex admissible ball `B(M, q₀, q₁)` in `H⁴(R)` with lateral Cauchy–Neumann data. -/
def admBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) : Set rectH(b, Ttilde, 4) :=
  {u | bcTraceCLM hb hT u = (q₀, q₁, 0) ∧ ‖u‖ < M}

/-- Closed convex admissible ball `\overline{B(M, q₀, q₁)}` in `H⁴(R)`. -/
def admClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) : Set rectH(b, Ttilde, 4) :=
  {u | bcTraceCLM hb hT u = (q₀, q₁, 0) ∧ ‖u‖ ≤ M}

/-- Open ball `{W ∈ H₀⁴(R) | ‖W‖ < R₀}` in the homogeneous boundary subspace. -/
def zeroBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (R₀ : ℝ) :
    Set rectH(b, Ttilde, 4) := {W | W ∈ h04Submodule hb hT ∧ ‖W‖ < R₀}

/-- Closed ball `{W ∈ H₀⁴(R) | ‖W‖ ≤ R₀}` in the homogeneous boundary subspace. -/
def zeroClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (R₀ : ℝ) :
    Set rectH(b, Ttilde, 4) := {W | W ∈ h04Submodule hb hT ∧ ‖W‖ ≤ R₀}

@[simp] theorem mem_h02Submodule_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {u : rectH(b, Ttilde, 2)} :
    u ∈ h02Submodule hb hT ↔
      traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u) = 0 ∧
        traceLeftCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) = 0 ∧
        traceRightCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) = 0 := Iff.rfl

/-- Closedness of `H₀²(R)` in `H²(R)`. -/
theorem isClosed_h02Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    IsClosed (h02Submodule hb hT : Set rectH(b, Ttilde, 2)) :=
  (ContinuousLinearMap.isClosed_ker _).inter
    ((ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _))

/-- Completeness of the closed Hilbert subspace `H₀²(R)`. -/
instance instCompleteSpaceH02Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    CompleteSpace (h02Submodule hb hT) :=
  (isClosed_h02Submodule hb hT).isComplete.completeSpace_coe

@[simp] theorem mem_h04Submodule_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {u : rectH(b, Ttilde, 4)} :
    u ∈ h04Submodule hb hT ↔
      WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4) u ∈ h02Submodule hb hT := Iff.rfl

/-- Closedness of `H₀⁴(R)` in `H⁴(R)`. -/
theorem isClosed_h04Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    IsClosed (h04Submodule hb hT : Set rectH(b, Ttilde, 4)) :=
  (isClosed_h02Submodule hb hT).preimage
    (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4)).continuous

/-- Completeness of the closed Hilbert subspace `H₀⁴(R)`. -/
instance instCompleteSpaceH04Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    CompleteSpace (h04Submodule hb hT) :=
  (isClosed_h04Submodule hb hT).isComplete.completeSpace_coe

private theorem bcTraceCLM_eq_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 4)) (q₀ q₁ q₂ : edgeLp(Ttilde)) :
    bcTraceCLM hb hT u = (q₀, q₁, q₂) ↔
      traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 4) u) = q₀ ∧
        traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
          (partialYCLM (rectOpens b Ttilde) 3 u)) = q₁ ∧
        traceRightCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
          (partialYCLM (rectOpens b Ttilde) 3 u)) = q₂ := by
  unfold bcTraceCLM
  dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩,
    fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (Prod.ext h2 h3)⟩

private theorem mem_h04Submodule_iff_bcTrace {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {w : rectH(b, Ttilde, 4)} :
    w ∈ h04Submodule hb hT ↔ bcTraceCLM hb hT w = 0 := by
  have hc1 : WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2)
      (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4) w) =
      WkpHilbert.castOrderLECLM (by decide : 1 ≤ 4) w := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T w)
      (WkpHilbert.castOrderLECLM_trans (Ω := rectOpens b Ttilde)
        (by decide : 1 ≤ 2) (by decide : 2 ≤ 4))
  have hc2 : partialYCLM (rectOpens b Ttilde) 1
      (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4) w) =
      WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
        (partialYCLM (rectOpens b Ttilde) 3 w) := by
    simpa [partialYCLM_def] using (castOrderLECLM_lineDerivCLM (by decide : 1 ≤ 3) eY w).symm
  rw [mem_h04Submodule_iff, mem_h02Submodule_iff, hc1, hc2]
  exact (bcTraceCLM_eq_iff hb hT w 0 0 0).symm

@[simp] theorem mem_admBall_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) {u : rectH(b, Ttilde, 4)} :
    u ∈ admBall hb hT M q₀ q₁ ↔
      traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 4) u) = q₀ ∧
        traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
          (partialYCLM (rectOpens b Ttilde) 3 u)) = q₁ ∧
        traceRightCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
          (partialYCLM (rectOpens b Ttilde) 3 u)) = 0 ∧ ‖u‖ < M := by
  change (bcTraceCLM hb hT u = (q₀, q₁, 0) ∧ ‖u‖ < M) ↔ _
  rw [bcTraceCLM_eq_iff, and_assoc, and_assoc]

@[simp] theorem mem_admClosedBall_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) {u : rectH(b, Ttilde, 4)} :
    u ∈ admClosedBall hb hT M q₀ q₁ ↔
      traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 4) u) = q₀ ∧
        traceLeftCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
          (partialYCLM (rectOpens b Ttilde) 3 u)) = q₁ ∧
        traceRightCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
          (partialYCLM (rectOpens b Ttilde) 3 u)) = 0 ∧ ‖u‖ ≤ M := by
  change (bcTraceCLM hb hT u = (q₀, q₁, 0) ∧ ‖u‖ ≤ M) ↔ _
  rw [bcTraceCLM_eq_iff, and_assoc, and_assoc]

/-- Inclusion `admBall ⊆ admClosedBall`. -/
theorem admBall_subset_admClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) :
    admBall hb hT M q₀ q₁ ⊆ admClosedBall hb hT M q₀ q₁ :=
  fun _ h ↦ ⟨h.1, h.2.le⟩

/-- Monotonicity of `admBall` in the radius `M`. -/
theorem admBall_mono_radius {b Ttilde M₁ M₂ : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hM : M₁ ≤ M₂) (q₀ q₁ : edgeLp(Ttilde)) :
    admBall hb hT M₁ q₀ q₁ ⊆ admBall hb hT M₂ q₀ q₁ :=
  fun _ h ↦ ⟨h.1, h.2.trans_le hM⟩

/-- Monotonicity of `admClosedBall` in the radius `M`. -/
theorem admClosedBall_mono_radius {b Ttilde M₁ M₂ : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hM : M₁ ≤ M₂) (q₀ q₁ : edgeLp(Ttilde)) :
    admClosedBall hb hT M₁ q₀ q₁ ⊆ admClosedBall hb hT M₂ q₀ q₁ :=
  fun _ h ↦ ⟨h.1, h.2.trans hM⟩

private theorem admClosedBall_eq_inter {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) :
    admClosedBall hb hT M q₀ q₁ = (bcTraceCLM hb hT) ⁻¹' {(q₀, q₁, 0)} ∩ closedBall 0 M := by
  ext u; dsimp only [admClosedBall]
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_closedBall_zero_iff]; rfl

/-- Convexity of `admBall`. -/
theorem convex_admBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) : Convex ℝ (admBall hb hT M q₀ q₁) := by
  have h : admBall hb hT M q₀ q₁ = (bcTraceCLM hb hT) ⁻¹' {(q₀, q₁, 0)} ∩ ball 0 M := by
    ext u; dsimp only [admBall]
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ball_zero_iff]; rfl
  rw [h]; exact ((convex_singleton _).linear_preimage (bcTraceCLM hb hT).toLinearMap).inter
    (convex_ball 0 M)

/-- Convexity of `admClosedBall`. -/
theorem convex_admClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) :
    Convex ℝ (admClosedBall hb hT M q₀ q₁) := by
  rw [admClosedBall_eq_inter]
  exact ((convex_singleton _).linear_preimage (bcTraceCLM hb hT).toLinearMap).inter
    (convex_closedBall 0 M)

/-- Closedness of `admClosedBall` in `H⁴(R)`. -/
theorem isClosed_admClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) :
    IsClosed (admClosedBall hb hT M q₀ q₁) := by
  rw [admClosedBall_eq_inter]
  exact (isClosed_singleton.preimage (bcTraceCLM hb hT).continuous).inter isClosed_closedBall

/-- Closure of a nonempty open admissible ball `B(M, q₀, q₁)` equals `admClosedBall`. -/
theorem closure_admBall_eq_admClosedBall {b Ttilde M : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {q₀ q₁ : edgeLp(Ttilde)} (hne : (admBall hb hT M q₀ q₁).Nonempty) :
    closure (admBall hb hT M q₀ q₁) = admClosedBall hb hT M q₀ q₁ := by
  refine Subset.antisymm
    (closure_minimal (admBall_subset_admClosedBall hb hT M q₀ q₁)
      (isClosed_admClosedBall hb hT M q₀ q₁))
    fun u hu ↦ ?_
  rcases eq_or_lt_of_le hu.2 with hnorm | hlt
  · obtain ⟨v, hv⟩ := hne; refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    let θ := min (1 / 2 : ℝ) (ε / (2 * (‖v - u‖ + 1)))
    have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hle : θ ≤ ε / (2 * (‖v - u‖ + 1)) := min_le_right _ _
    have hmul : θ * (2 * (‖v - u‖ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 hle
    have hθ_eps : θ * ‖v - u‖ < ε := by have := norm_nonneg (v - u); nlinarith
    let w := (1 - θ) • u + θ • v
    have hw_tr : bcTraceCLM hb hT w = (q₀, q₁, 0) := by
      rw [map_add (bcTraceCLM hb hT), map_smul, map_smul, hu.1, hv.1, ← add_smul, sub_add_cancel,
        one_smul]
    have hw_norm : ‖w‖ < M := (norm_add_le _ _).trans_lt <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0.le,
        hnorm]
      exact (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hv.2 hθ0)).trans_eq (by ring)
    refine ⟨w, ⟨hw_tr, hw_norm⟩, ?_⟩
    have hsub : u - w = θ • (u - v) := by dsimp only [w]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hθ0.le, norm_sub_rev u v]; exact hθ_eps
  · exact subset_closure ⟨hu.1, hlt⟩

@[simp] theorem mem_zeroBall_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (R₀ : ℝ) {W : rectH(b, Ttilde, 4)} :
    W ∈ zeroBall hb hT R₀ ↔ W ∈ h04Submodule hb hT ∧ ‖W‖ < R₀ := Iff.rfl

@[simp] theorem mem_zeroClosedBall_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (R₀ : ℝ) {W : rectH(b, Ttilde, 4)} :
    W ∈ zeroClosedBall hb hT R₀ ↔ W ∈ h04Submodule hb hT ∧ ‖W‖ ≤ R₀ := Iff.rfl

private theorem zeroClosedBall_eq_inter {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (R₀ : ℝ) :
    zeroClosedBall hb hT R₀ = (h04Submodule hb hT : Set _) ∩ closedBall 0 R₀ := by
  ext W; dsimp only [zeroClosedBall]
  simp only [mem_inter_iff, SetLike.mem_coe, mem_closedBall_zero_iff]; rfl

/-- Convexity of `zeroBall`. -/
theorem convex_zeroBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (R₀ : ℝ) :
    Convex ℝ (zeroBall hb hT R₀) := by
  have h : zeroBall hb hT R₀ = (h04Submodule hb hT : Set _) ∩ ball 0 R₀ := by
    ext W; dsimp only [zeroBall]
    simp only [mem_inter_iff, SetLike.mem_coe, mem_ball_zero_iff]; rfl
  rw [h]; exact (h04Submodule hb hT).convex.inter (convex_ball 0 R₀)

/-- Convexity of `zeroClosedBall`. -/
theorem convex_zeroClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (R₀ : ℝ) :
    Convex ℝ (zeroClosedBall hb hT R₀) := by
  rw [zeroClosedBall_eq_inter]; exact (h04Submodule hb hT).convex.inter (convex_closedBall 0 R₀)

/-- Closedness of `zeroClosedBall` in `H⁴(R)`. -/
theorem isClosed_zeroClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (R₀ : ℝ) :
    IsClosed (zeroClosedBall hb hT R₀) := by
  rw [zeroClosedBall_eq_inter]; exact (isClosed_h04Submodule hb hT).inter isClosed_closedBall

/-- Difference of any two elements sharing lateral traces `(q₀, q₁, 0)` belongs to `H₀⁴(R)`. -/
theorem sub_mem_h04Submodule_of_mem_admClosedBall {b Ttilde M₁ M₂ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {q₀ q₁ : edgeLp(Ttilde)}
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : V₁ ∈ admClosedBall hb hT M₁ q₀ q₁)
    (hV₂ : V₂ ∈ admClosedBall hb hT M₂ q₀ q₁) : V₂ - V₁ ∈ h04Submodule hb hT :=
  (mem_h04Submodule_iff_bcTrace hb hT).2
    (by rw [map_sub (bcTraceCLM hb hT), hV₂.1, hV₁.1, sub_self])

/-- Adding `h ∈ H₀⁴(R)` to `V` with lateral traces `(q₀, q₁, 0)` preserves lateral traces. -/
theorem add_mem_admBall_of_mem_h04Submodule {b Ttilde M₀ M : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {q₀ q₁ : edgeLp(Ttilde)}
    {V h : rectH(b, Ttilde, 4)} (hV : V ∈ admClosedBall hb hT M₀ q₀ q₁)
    (hh : h ∈ h04Submodule hb hT) (hnorm : ‖V + h‖ < M) :
    V + h ∈ admBall hb hT M q₀ q₁ :=
  ⟨by rw [map_add (bcTraceCLM hb hT), hV.1, (mem_h04Submodule_iff_bcTrace hb hT).1 hh, add_zero],
    hnorm⟩

/-- Adding `h ∈ H₀⁴(R)` to `V` with lateral traces `(q₀, q₁, 0)` preserves `admClosedBall`. -/
theorem add_mem_admClosedBall_of_mem_h04Submodule {b Ttilde M₀ M : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {q₀ q₁ : edgeLp(Ttilde)}
    {V h : rectH(b, Ttilde, 4)} (hV : V ∈ admClosedBall hb hT M₀ q₀ q₁)
    (hh : h ∈ h04Submodule hb hT) (hnorm : ‖V + h‖ ≤ M) :
    V + h ∈ admClosedBall hb hT M q₀ q₁ :=
  ⟨by rw [map_add (bcTraceCLM hb hT), hV.1, (mem_h04Submodule_iff_bcTrace hb hT).1 hh, add_zero],
    hnorm⟩

/-- Difference of two elements of `admClosedBall M` lies in `zeroClosedBall (2 M)`. -/
theorem sub_mem_zeroClosedBall_of_mem_admClosedBall {b Ttilde M : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {q₀ q₁ : edgeLp(Ttilde)}
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : V₁ ∈ admClosedBall hb hT M q₀ q₁)
    (hV₂ : V₂ ∈ admClosedBall hb hT M q₀ q₁) : V₂ - V₁ ∈ zeroClosedBall hb hT (2 * M) :=
  ⟨sub_mem_h04Submodule_of_mem_admClosedBall hb hT hV₁ hV₂,
    (norm_sub_le V₂ V₁).trans ((add_le_add hV₂.2 hV₁.2).trans_eq (by ring))⟩

/-- Sum of `W ∈ zeroBall (2 M)` and `F ∈ admBall M` lies in `admBall (3 M)`. -/
theorem add_mem_admBall_of_mem_zeroBall {b Ttilde M : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {q₀ q₁ : edgeLp(Ttilde)} {W F : rectH(b, Ttilde, 4)}
    (hW : W ∈ zeroBall hb hT (2 * M)) (hF : F ∈ admBall hb hT M q₀ q₁) :
    W + F ∈ admBall hb hT (3 * M) q₀ q₁ :=
  ⟨by rw [map_add (bcTraceCLM hb hT), (mem_h04Submodule_iff_bcTrace hb hT).1 hW.1,
      zero_add, hF.1],
    (norm_add_le W F).trans_lt ((add_lt_add hW.2 hF.2).trans_eq (by ring))⟩

/-- Sum of `W ∈ zeroClosedBall (2 M)` and `F ∈ admClosedBall M` lies in `admClosedBall (3 M)`. -/
theorem add_mem_admClosedBall_of_mem_zeroClosedBall {b Ttilde M : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {q₀ q₁ : edgeLp(Ttilde)} {W F : rectH(b, Ttilde, 4)}
    (hW : W ∈ zeroClosedBall hb hT (2 * M)) (hF : F ∈ admClosedBall hb hT M q₀ q₁) :
    W + F ∈ admClosedBall hb hT (3 * M) q₀ q₁ :=
  ⟨by rw [map_add (bcTraceCLM hb hT), (mem_h04Submodule_iff_bcTrace hb hT).1 hW.1,
      zero_add, hF.1],
    (norm_add_le W F).trans ((add_le_add hW.2 hF.2).trans_eq (by ring))⟩

/-! ### Carleman weight function -/

/-- Carleman weight function `ψ_λ(y, t) = exp (-2 * λ * (y + β * t))`. -/
@[expose] def carlemanWeight (β lam : ℝ) (x : Plane2) : ℝ :=
  Real.exp (-2 * lam * ((WithLp.ofLp x).1 + β * (WithLp.ofLp x).2))

@[simp] theorem carlemanWeight_planePt (β lam y t : ℝ) :
    carlemanWeight β lam (planePt y t) = Real.exp (-2 * lam * (y + β * t)) := rfl

/-- Strict positivity of `carlemanWeight`. -/
theorem carlemanWeight_pos (β lam : ℝ) (x : Plane2) : 0 < carlemanWeight β lam x :=
  Real.exp_pos _

/-- Smoothness of `carlemanWeight` on `ℝ²`. -/
theorem contDiff_carlemanWeight (β lam : ℝ) : ContDiff ℝ ∞ (carlemanWeight β lam) := by
  let L : Plane2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have heq : carlemanWeight β lam = fun x ↦ Real.exp ((-2 * lam) * L x) := by
    ext x; simp [carlemanWeight, L, mul_add]
  rw [heq]; exact (contDiff_const.mul L.contDiff).exp

/-- Lower bound `exp (-2 λ (2 β b - μ)) ≤ ψ_λ(x)` on `triangleOpens β μ b` for `0 ≤ λ`. -/
theorem exp_le_carlemanWeight_on_triangleOpens {β μ b lam : ℝ} (hlam : 0 ≤ lam)
    {x : Plane2} (hx : x ∈ triangleOpens β μ b) :
    Real.exp (-2 * lam * (2 * β * b - μ)) ≤ carlemanWeight β lam x :=
  Real.exp_le_exp.2 (by nlinarith [hx.2.2])

/-- Upper bound `ψ_λ(x) ≤ 1` on `closure (rectOpens b Ttilde)` for `0 ≤ β` and `0 ≤ λ`. -/
theorem carlemanWeight_le_one_on_closure {b Ttilde β lam : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    carlemanWeight β lam x ≤ 1 := by
  rw [closure_rectOpens_eq hb hT] at hx
  have hy0 : 0 ≤ (WithLp.ofLp x).1 := hx.1.1
  have ht0 : 0 ≤ (WithLp.ofLp x).2 := hx.2.1
  have hβt : 0 ≤ β * (WithLp.ofLp x).2 := mul_nonneg hβ ht0
  have hsum : 0 ≤ lam * ((WithLp.ofLp x).1 + β * (WithLp.ofLp x).2) :=
    mul_nonneg hlam (add_nonneg hy0 hβt)
  exact Real.exp_le_one_iff.2 (by linarith)

end Papers.arxiv_2103_10431
