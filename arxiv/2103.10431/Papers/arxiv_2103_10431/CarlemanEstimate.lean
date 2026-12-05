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

public import Papers.arxiv_2103_10431.RectangleTraces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-Time Carleman Estimate for `∂_{yy} - 2 ∂_{yt}`

This module proves the space-time Carleman estimate (Theorem 4.1, ``) for the
principal differential operator `∂_{yy} - 2 ∂_{yt}` on `R = (0, b) × (0, Ttilde)` with Carleman
weight `ψ_λ(y, t) = exp (-2 λ (y + β t))` (`0 < β < 1 / 2`), together with its `H⁴(R)`
pointwise form using `h4PrincipalPart`. See `CarlemanCounterexamples` for the two counterexamples
documenting literal misprints in `arXiv:2103.10431v1`.

## Main declarations

* `Papers.arxiv_2103_10431.carlemanConst`, `Papers.arxiv_2103_10431.carlemanThreshold`,
  `Papers.arxiv_2103_10431.carlemanConst_pos`,
  `Papers.arxiv_2103_10431.one_le_carlemanThreshold`: explicit positive Carleman constant and
  threshold `λ₀(β) ≥ 1`.
* `Papers.arxiv_2103_10431.integrableOn_carleman_bulk`,
  `Papers.arxiv_2103_10431.integrableOn_carleman_principalPart`,
  `Papers.arxiv_2103_10431.integrableOn_carleman_bottom`,
  `Papers.arxiv_2103_10431.integrableOn_carleman_top`: Bochner integrability on `H²(R)`.
* `Papers.arxiv_2103_10431.carleman_estimate_explicit`,
  `Papers.arxiv_2103_10431.carleman_estimate`, `Papers.arxiv_2103_10431.h4PrincipalPart`,
  `Papers.arxiv_2103_10431.carleman_estimate_h04`: Carleman estimate on `H₀²(R)` and `H₀⁴(R)`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2
  (`\eqref{CWF}`, Theorem 4.1 ``, lines 768–804, 928–941).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "shVal(" Ω ", " k ")" => WkpHilbert.valueCLM Ω k
local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "rectCl(" b ", " T ")" => closure (rectOpens b T : Set Plane2)
local notation "rectSet(" b ", " T ")" => (rectOpens b T : Set Plane2)
local notation "shCast(" k1 ", " k2 ")" => WkpHilbert.castOrderLECLM (by decide : k1 ≤ k2)

/-! ### Explicit Carleman constant and threshold -/

/-- Explicit positive Carleman constant `C(β) = 2 (1 - 2 β) / 3` for `β ∈ (0, 1 / 2)`. -/
def carlemanConst (β : ℝ) : ℝ := 2 * (1 - 2 * β) / 3

/-- Unfolded definition of `carlemanConst`. -/
theorem carlemanConst_def (β : ℝ) : carlemanConst β = 2 * (1 - 2 * β) / 3 := by rfl

/-- Strict positivity of `carlemanConst β` for `0 < β < 1 / 2`. -/
theorem carlemanConst_pos {β : ℝ} (_hβ0 : 0 < β) (hβ : β < 1 / 2) : 0 < carlemanConst β := by
  rw [carlemanConst_def]; linarith

/-- Explicit Carleman threshold `λ₀(β) = max 1 (4 / (1 - 2 β))`. -/
def carlemanThreshold (β : ℝ) : ℝ := max 1 (4 / (1 - 2 * β))

/-- Unfolded definition of `carlemanThreshold`. -/
theorem carlemanThreshold_def (β : ℝ) : carlemanThreshold β = max 1 (4 / (1 - 2 * β)) := by rfl

/-- The Carleman threshold satisfies `1 ≤ carlemanThreshold β`. -/
theorem one_le_carlemanThreshold (β : ℝ) : 1 ≤ carlemanThreshold β := le_max_left _ _

/-! ### Bounded-weight `L²` quadratic functionals and integrability -/

private theorem cont_sq {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ f x ^ 2) := hf.pow 2

private theorem int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) :
    IntegrableOn (fun x ↦ f x + g x) s μ := hf.add hg

private theorem int_R {b Ttilde : ℝ} {g : Plane2 → ℝ} (hg : Continuous g) :
    IntegrableOn g (rectOpens b Ttilde) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closure_rectOpens b Ttilde)).mono_set
    subset_closure

private theorem int_Ioo {a c : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Ioo a c) volume :=
  hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem int_Ioo_L {a c t : ℝ} {g : Plane2 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun y ↦ g (planePt y t)) (Ioo a c) volume :=
  int_Ioo (hg.comp (contDiff_planePt_left t).continuous)

private theorem int_Ioo_R {a c y : ℝ} {g : Plane2 → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t ↦ g (planePt y t)) (Ioo a c) volume :=
  int_Ioo (hg.comp (contDiff_planePt_right y).continuous)

private theorem int_iter_yt {b Ttilde : ℝ} {g : Plane2 → ℝ}
    (hg : IntegrableOn g (rectOpens b Ttilde) volume) :
    IntegrableOn (fun y ↦ ∫ t in Ioo 0 Ttilde, g (planePt y t)) (Ioo 0 b) volume := by
  have hp := integrableOn_rectOpens_iff.1 hg
  rw [Measure.volume_eq_prod ℝ ℝ, IntegrableOn, ← Measure.prod_restrict] at hp
  exact hp.integral_prod_left

private theorem int_iter_ty {b Ttilde : ℝ} {g : Plane2 → ℝ}
    (hg : IntegrableOn g (rectOpens b Ttilde) volume) :
    IntegrableOn (fun t ↦ ∫ y in Ioo 0 b, g (planePt y t)) (Ioo 0 Ttilde) volume := by
  have hp := (integrableOn_rectOpens_iff.1 hg).swap
  rw [IntegrableOn, ← Measure.prod_restrict] at hp; exact hp.integral_prod_left

private theorem cont_botExp (lam : ℝ) : Continuous (fun y : ℝ ↦ Real.exp (-2 * lam * y)) := by
  fun_prop

private theorem int_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w μ) (hw_b : ∀ᵐ x ∂μ, ‖w x‖ ≤ M)
    (f : Lp ℝ 2 μ) : Integrable (fun x ↦ (f x) ^ 2 * w x) μ :=
  ((Lp.memLp f).integrable_sq.bdd_mul hw_m hw_b).congr
    (Eventually.of_forall fun x ↦ mul_comm (w x) ((f x) ^ 2))

private theorem cont_int_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hw_m : AEStronglyMeasurable w μ)
    (hw_b : ∀ᵐ x ∂μ, ‖w x‖ ≤ M) :
    Continuous (fun f : Lp ℝ 2 μ ↦ ∫ x, (f x) ^ 2 * w x ∂μ) := by
  rw [Metric.continuous_iff]; intro f ε hε
  let A : ℝ := 1 + (1 + 2 * ‖f‖) ^ 2; let K : ℝ := (M + 1) * A
  let r : ℝ := min 1 (ε / K); have hK : 0 < K := by positivity
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε hK)
  refine ⟨r, hr, fun g hgf ↦ ?_⟩; rw [dist_eq_norm] at hgf ⊢
  have hnorm_add : ‖g + f‖ ≤ 1 + 2 * ‖f‖ := by
    rw [show g + f = (g - f) + (2 : ℝ) • f by module]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [hgf.le, min_le_left 1 (ε / K)]
  have hi_g := int_sq_mul hw_m hw_b g; have hi_f := int_sq_mul hw_m hw_b f
  have hi_d := (Lp.memLp (g - f)).integrable_sq; have hi_s := (Lp.memLp (g + f)).integrable_sq
  have hi_rhs : Integrable
      (fun x ↦ M * ((2 * r)⁻¹ * ((g - f) x) ^ 2 + (r / 2) * ((g + f) x) ^ 2)) μ :=
    ((hi_d.const_mul (2 * r)⁻¹).add (hi_s.const_mul (r / 2))).const_mul M
  have hae : ∀ᵐ x ∂μ, ‖(g x) ^ 2 * w x - (f x) ^ 2 * w x‖ ≤
      M * ((2 * r)⁻¹ * ((g - f) x) ^ 2 + (r / 2) * ((g + f) x) ^ 2) := by
    filter_upwards [hw_b, Lp.coeFn_sub g f, Lp.coeFn_add g f] with x hwx hsub hadd
    rw [Real.norm_eq_abs] at hwx ⊢
    rw [show (g x) ^ 2 * w x - (f x) ^ 2 * w x = w x * ((g x - f x) * (g x + f x)) by ring,
      abs_mul, abs_mul, ← Pi.sub_apply, ← hsub, ← Pi.add_apply, ← hadd,
      ← sq_abs ((g - f) x), ← sq_abs ((g + f) x)]
    have ham : |(g - f) x| * |(g + f) x| ≤
        (2 * r)⁻¹ * |(g - f) x| ^ 2 + (r / 2) * |(g + f) x| ^ 2 := by
      rw [← mul_le_mul_iff_right₀ (show 0 < 2 * r by positivity),
        show 2 * r * ((2 * r)⁻¹ * |(g - f) x| ^ 2 + (r / 2) * |(g + f) x| ^ 2) =
          |(g - f) x| ^ 2 + r ^ 2 * |(g + f) x| ^ 2 by field_simp]
      nlinarith [sq_nonneg (|(g - f) x| - r * |(g + f) x|)]
    exact mul_le_mul hwx ham (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM
  rw [← integral_sub hi_g hi_f]
  have hint_le : ‖∫ x, ((g x) ^ 2 * w x - (f x) ^ 2 * w x) ∂μ‖ ≤
      M * ((2 * r)⁻¹ * ‖g - f‖ ^ 2 + (r / 2) * ‖g + f‖ ^ 2) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hi_g.sub hi_f).norm
      hi_rhs hae).trans_eq ?_)
    rw [integral_const_mul M (fun x ↦ (2 * r)⁻¹ * (g - f) x ^ 2 + (r / 2) * (g + f) x ^ 2),
      integral_add (hi_d.const_mul (2 * r)⁻¹) (hi_s.const_mul (r / 2)),
      integral_const_mul, integral_const_mul, ← norm_sq_lp_two, ← norm_sq_lp_two]
  have h1 : (2 * r)⁻¹ * ‖g - f‖ ^ 2 ≤ r / 2 :=
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hr.le).2 hgf.le) (by positivity)).trans_eq
      (by have := hr.ne'; field_simp)
  have h2 : (r / 2) * ‖g + f‖ ^ 2 ≤ (r / 2) * (1 + 2 * ‖f‖) ^ 2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm_add)
      (by positivity)
  have h3 : M * ((2 * r)⁻¹ * ‖g - f‖ ^ 2 + (r / 2) * ‖g + f‖ ^ 2) ≤ (r / 2) * (M * A) := by
    have := mul_le_mul_of_nonneg_left (show (2 * r)⁻¹ * ‖g - f‖ ^ 2 + (r / 2) * ‖g + f‖ ^ 2 ≤
      (r / 2) * A by dsimp only [A]; linarith) hM
    linarith [show M * ((r / 2) * A) = (r / 2) * (M * A) by ring]
  have h4 : r * K ≤ ε := (le_div_iff₀ hK).1 (min_le_right 1 (ε / K))
  have h5 : 0 < (r / 2) * A := by dsimp only [A]; positivity
  dsimp only [K] at h4; linarith

private theorem bdd_cWeight (b Ttilde β lam : ℝ) :
    ∃ M ≥ 0, ∀ᵐ x ∂(volume : Measure Plane2).restrict (rectOpens b Ttilde),
      ‖carlemanWeight β lam x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closure_rectOpens b Ttilde).exists_bound_of_continuousOn
    (contDiff_carlemanWeight β lam).continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, (ae_restrict_iff' (rectOpens b Ttilde).isOpen.measurableSet).2
    (Eventually.of_forall fun x hx ↦ (hM x (subset_closure hx)).trans (le_max_left _ _))⟩

private theorem bdd_botExp (b lam : ℝ) :
    ∃ M ≥ 0, ∀ᵐ y ∂volume.restrict (Ioo 0 b), ‖Real.exp (-2 * lam * y)‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 b)
    (cont_botExp lam).continuousOn
  exact ⟨max M 0, le_max_right _ _, (ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun y hy ↦ (hM y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _))⟩

private theorem int_lp_cw {b Ttilde : ℝ} (β lam : ℝ)
    (f : Lp ℝ 2 ((volume : Measure Plane2).restrict (rectOpens b Ttilde))) :
    IntegrableOn (fun x ↦ (f x) ^ 2 * carlemanWeight β lam x) (rectOpens b Ttilde) volume := by
  obtain ⟨M, _, hM⟩ := bdd_cWeight b Ttilde β lam
  exact int_sq_mul (contDiff_carlemanWeight β lam).continuous.aestronglyMeasurable hM f

private theorem int_lp_be {b : ℝ} (lam : ℝ) (f : Lp ℝ 2 (volume.restrict (Ioo 0 b))) :
    IntegrableOn (fun y ↦ (f y) ^ 2 * Real.exp (-2 * lam * y)) (Ioo 0 b) volume := by
  obtain ⟨M, _, hM⟩ := bdd_botExp b lam
  exact int_sq_mul (cont_botExp lam).aestronglyMeasurable hM f

/-- Integrability of the interior Carleman integrand on `rectOpens b Ttilde` for `u ∈ H²(R)`. -/
theorem integrableOn_carleman_bulk {b Ttilde : ℝ} (β lam : ℝ) (u : rectH(b, Ttilde, 2)) :
    IntegrableOn (fun x ↦
      (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
        lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume := by
  have hy := int_lp_cw β lam (shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u))
  have ht := int_lp_cw β lam (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u))
  exact (((hy.add ht).const_mul lam).add
    ((int_lp_cw β lam (shVal(rectOpens b Ttilde, 2) u)).const_mul (lam ^ 3))).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Integrability of `(u_{yy} - 2 u_{yt})² ψ_λ` on `rectOpens b Ttilde` for `u ∈ H²(R)`. -/
theorem integrableOn_carleman_principalPart {b Ttilde : ℝ} (β lam : ℝ) (u : rectH(b, Ttilde, 2)) :
    IntegrableOn (fun x ↦
      (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
        2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
        carlemanWeight β lam x)
      (rectOpens b Ttilde) volume := by
  let f := shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u)
  let g := shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u)
  refine (int_lp_cw β lam (f - (2 : ℝ) • g)).congr ?_
  filter_upwards [Lp.coeFn_sub f ((2 : ℝ) • g), Lp.coeFn_smul (2 : ℝ) g] with x hsub hsmul
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul ⊢; rw [hsub, hsmul]

/-- Integrability of the `t = 0` Carleman boundary integrand on `(0, b)` for `u ∈ H²(R)`. -/
theorem integrableOn_carleman_bottom {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (lam : ℝ) (u : rectH(b, Ttilde, 2)) :
    IntegrableOn (fun y ↦
      (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) *
        Real.exp (-2 * lam * y)) (Ioo 0 b) volume :=
  (((int_lp_be lam (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u))).const_mul
    lam).add ((int_lp_be lam (traceBottomCLM hb hT (shCast(1, 2) u))).const_mul (lam ^ 3))).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Integrability of the `t = Ttilde` Carleman boundary integrand on `(0, b)` for `u ∈ H²(R)`. -/
theorem integrableOn_carleman_top {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (lam : ℝ) (u : rectH(b, Ttilde, 2)) :
    IntegrableOn (fun y ↦
      lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2) (Ioo 0 b) volume :=
  int_add (((Lp.memLp _).integrable_sq : IntegrableOn _ _ _).const_mul lam)
    (((Lp.memLp _).integrable_sq : IntegrableOn _ _ _).const_mul (lam ^ 3))

/-! ### 1D weighted Poincaré and 2D smooth transport inequalities -/

private theorem contDiff_dir {w : Plane2 → ℝ} (hw : ContDiff ℝ ∞ w) (v : Plane2) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ w x v) :=
  ((contDiff_infty_iff_fderiv.1 hw).2).clm_apply contDiff_const

private theorem hasDerivAt_sm_L {w : Plane2 → ℝ} (hw : ContDiff ℝ ∞ w) (y t : ℝ) :
    HasDerivAt (fun s ↦ w (planePt s t)) (fderiv ℝ w (planePt y t) eY) y :=
  hasDerivAt_planePt_left (((hw.differentiable (by simp)) _).hasFDerivAt.hasLineDerivAt eY)

private theorem hasDerivAt_sm_R {w : Plane2 → ℝ} (hw : ContDiff ℝ ∞ w) (y t : ℝ) :
    HasDerivAt (fun s ↦ w (planePt y s)) (fderiv ℝ w (planePt y t) eT) t :=
  hasDerivAt_planePt_right (((hw.differentiable (by simp)) _).hasFDerivAt.hasLineDerivAt eT)

private theorem hasDerivAt_cw_L (β lam y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ carlemanWeight β lam (planePt s t))
      (-2 * lam * carlemanWeight β lam (planePt y t)) y :=
  ((((hasDerivAt_id y).add_const (β * t)).const_mul (-2 * lam)).exp).congr_deriv
    (by dsimp only [id_eq]; rw [carlemanWeight_planePt]; ring)

private theorem hasDerivAt_cw_R (β lam y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ carlemanWeight β lam (planePt y s))
      (-2 * lam * β * carlemanWeight β lam (planePt y t)) t :=
  (((((hasDerivAt_id t).const_mul β).const_add y).const_mul (-2 * lam)).exp).congr_deriv
    (by dsimp only [id_eq]; rw [carlemanWeight_planePt]; ring)

private theorem weighted_poincare_Ioo {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 b)) (hg' : ContinuousOn g' (Icc 0 b))
    (hderiv : ∀ y ∈ Ioo 0 b, HasDerivAt g (g' y) y) :
    lam ^ 2 * ∫ y in Ioo 0 b, g y ^ 2 * Real.exp (-2 * lam * y) ≤
      (∫ y in Ioo 0 b, g' y ^ 2 * Real.exp (-2 * lam * y)) + lam * g 0 ^ 2 := by
  let e (y : ℝ) : ℝ := Real.exp (-2 * lam * y)
  have he_c : ContinuousOn e (Icc 0 b) := (cont_botExp lam).continuousOn
  have he_d (y : ℝ) : HasDerivAt e (-2 * lam * e y) y :=
    (((hasDerivAt_id y).const_mul (-2 * lam)).exp).congr_deriv (by dsimp only [e, id_eq]; ring)
  let H' (y : ℝ) : ℝ := (2 * g y * g' y - 2 * lam * g y ^ 2) * e y
  have hH'_c : ContinuousOn H' (Icc 0 b) :=
    (((continuousOn_const.mul hg).mul hg').sub (continuousOn_const.mul (hg.pow 2))).mul he_c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun y ↦ g y ^ 2 * e y) (f' := H') hb.le ((hg.pow 2).mul he_c)
    (fun y hy ↦ (((hderiv y hy).pow 2).mul (he_d y)).congr_deriv
      (by dsimp only [H', Pi.pow_apply]; ring)) (hH'_c.intervalIntegrable_of_Icc hb.le)
  have hint_neg : ∫ y in Ioo 0 b, -lam * H' y ≤ lam * g 0 ^ 2 := by
    rw [integral_const_mul, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hb.le,
      hftc]
    have hHb : 0 ≤ g b ^ 2 * e b := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    have hH0 : g 0 ^ 2 * e 0 = g 0 ^ 2 := by dsimp only [e]; simp
    nlinarith
  have hi_g : IntegrableOn (fun y ↦ g y ^ 2 * e y) (Ioo 0 b) volume :=
    ((ContinuousOn.mul (ContinuousOn.pow hg 2) he_c).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hi_g' : IntegrableOn (fun y ↦ g' y ^ 2 * e y) (Ioo 0 b) volume :=
    ((ContinuousOn.mul (ContinuousOn.pow hg' 2) he_c).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hi_lhs : IntegrableOn (fun y ↦ (lam ^ 2 * g y ^ 2 - g' y ^ 2) * e y) (Ioo 0 b) volume :=
    ((hi_g.const_mul (lam ^ 2)).sub hi_g').congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hmono := setIntegral_mono_on hi_lhs
    ((hH'_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (-lam))
    measurableSet_Ioo fun y _ ↦ by
      dsimp only [H']
      linarith [mul_nonneg (sq_nonneg (lam * g y - g' y)) (Real.exp_nonneg (-2 * lam * y)),
        show -lam * ((2 * g y * g' y - 2 * lam * g y ^ 2) * e y) -
          (lam ^ 2 * g y ^ 2 - g' y ^ 2) * e y = (lam * g y - g' y) ^ 2 * e y by ring]
  have hsplit : ∫ y in Ioo 0 b, (lam ^ 2 * g y ^ 2 - g' y ^ 2) * e y =
      lam ^ 2 * (∫ y in Ioo 0 b, g y ^ 2 * e y) - ∫ y in Ioo 0 b, g' y ^ 2 * e y := by
    symm; rw [← integral_const_mul (lam ^ 2), ← integral_sub (hi_g.const_mul (lam ^ 2)) hi_g']
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  linarith

private theorem transport_estimate_smooth {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2) (hlam : 0 < lam)
    (w : Plane2 → ℝ) (hw : ContDiff ℝ ∞ w) :
    let δ := 1 - 2 * β; let wy (x : Plane2) := fderiv ℝ w x eY
    let wt (x : Plane2) := fderiv ℝ w x eT
    (lam * δ) ^ 2 * (∫ x in rectSet(b, Ttilde), w x ^ 2 * carlemanWeight β lam x) +
      2 * lam * δ * (∫ y in Ioo 0 b, w (planePt y 0) ^ 2 * Real.exp (-2 * lam * y)) -
      2 * lam * δ * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b, w (planePt y Ttilde) ^ 2) ≤
      (∫ x in rectSet(b, Ttilde), (wy x - 2 * wt x) ^ 2 * carlemanWeight β lam x) +
        lam * δ * (∫ t in Ioo 0 Ttilde, w (planePt 0 t) ^ 2) := by
  intro δ wy wt; have hlamδ : 0 < lam * δ := mul_pos hlam (by dsimp only [δ]; linarith)
  have hw_c := hw.continuous; have hwy_c := (contDiff_dir hw eY).continuous
  have hwt_c := (contDiff_dir hw eT).continuous
  let ψ := carlemanWeight β lam; have hψ_c := (contDiff_carlemanWeight β lam).continuous
  let W (x : Plane2) := w x ^ 2 * ψ x; have hW_c : Continuous W := (cont_sq hw_c).mul hψ_c
  let dWy (x : Plane2) := (2 * w x * wy x - 2 * lam * w x ^ 2) * ψ x
  let dWt (x : Plane2) := (2 * w x * wt x - 2 * lam * β * w x ^ 2) * ψ x
  have hdWy_c : Continuous dWy := by fun_prop
  have hdWt_c : Continuous dWt := by fun_prop
  have hint_y : -(∫ t in Ioo 0 Ttilde, w (planePt 0 t) ^ 2) ≤ ∫ x in rectSet(b, Ttilde), dWy x := by
    rw [integral_rectOpens_eq_iterated_ty (int_R hdWy_c)]
    have hftc (t : ℝ) (_ : t ∈ Ioo 0 Ttilde) :
        ∫ y in Ioo 0 b, dWy (planePt y t) = W (planePt b t) - W (planePt 0 t) := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hb.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le
        (hW_c.comp (contDiff_planePt_left t).continuous).continuousOn
        (fun y _ ↦ (((hasDerivAt_sm_L hw y t).pow 2).mul (hasDerivAt_cw_L β lam y t)).congr_deriv
          (by dsimp only [dWy, wy, ψ, Pi.pow_apply]; ring))
        ((hdWy_c.comp (contDiff_planePt_left t).continuous).continuousOn.intervalIntegrable_of_Icc
          hb.le)
    rw [setIntegral_congr_fun measurableSet_Ioo hftc,
      integral_sub (int_Ioo_R hW_c) (int_Ioo_R hW_c)]
    have hWb_nn : 0 ≤ ∫ t in Ioo 0 Ttilde, W (planePt b t) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    have hW0_le := setIntegral_mono_on (int_Ioo_R (a := 0) (c := Ttilde) (y := 0) hW_c)
      (int_Ioo_R (cont_sq hw_c)) measurableSet_Ioo fun t ht ↦
      mul_le_of_le_one_right (sq_nonneg _) (carlemanWeight_le_one_on_closure hb hT hβ0.le hlam.le
        (planePt_mem_closure_rectOpens hb hT ⟨le_rfl, hb.le⟩ (Ioo_subset_Icc_self ht)))
    linarith
  have hint_t : 2 * (∫ y in Ioo 0 b, w (planePt y 0) ^ 2 * Real.exp (-2 * lam * y)) -
        2 * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b, w (planePt y Ttilde) ^ 2) ≤
      -2 * (∫ x in rectSet(b, Ttilde), dWt x) := by
    rw [integral_rectOpens_eq_iterated_yt (int_R hdWt_c)]
    have hftc (y : ℝ) (_ : y ∈ Ioo 0 b) :
        ∫ t in Ioo 0 Ttilde, dWt (planePt y t) = W (planePt y Ttilde) - W (planePt y 0) := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
        (hW_c.comp (contDiff_planePt_right y).continuous).continuousOn
        (fun t _ ↦ (((hasDerivAt_sm_R hw y t).pow 2).mul (hasDerivAt_cw_R β lam y t)).congr_deriv
          (by dsimp only [dWt, wt, ψ, Pi.pow_apply]; ring))
        ((hdWt_c.comp (contDiff_planePt_right y).continuous).continuousOn.intervalIntegrable_of_Icc
          hT.le)
    rw [setIntegral_congr_fun measurableSet_Ioo hftc,
      integral_sub (int_Ioo_L hW_c) (int_Ioo_L hW_c)]
    have hW0_eq : ∫ y in Ioo 0 b, W (planePt y 0) =
        ∫ y in Ioo 0 b, w (planePt y 0) ^ 2 * Real.exp (-2 * lam * y) :=
      setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
        dsimp only [W, ψ]; rw [carlemanWeight_planePt]; simp
    have hWT_le : ∫ y in Ioo 0 b, W (planePt y Ttilde) ≤
        Real.exp (-2 * lam * β * Ttilde) * ∫ y in Ioo 0 b, w (planePt y Ttilde) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (int_Ioo_L hW_c) ((int_Ioo_L (cont_sq hw_c)).const_mul _)
        measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [W, ψ]; rw [carlemanWeight_planePt]
      have := Real.exp_le_exp.2 (show -2 * lam * (y + β * Ttilde) ≤ -2 * lam * β * Ttilde by
        nlinarith [hy.1])
      nlinarith [sq_nonneg (w (planePt y Ttilde))]
    linarith
  have hi_F2 : IntegrableOn (fun x ↦ (wy x - 2 * wt x) ^ 2 * ψ x) (rectOpens b Ttilde) volume :=
    int_R ((cont_sq (hwy_c.sub (continuous_const.mul hwt_c))).mul hψ_c)
  have hp_le : lam * δ * ((∫ x in rectSet(b, Ttilde), dWy x) -
        2 * (∫ x in rectSet(b, Ttilde), dWt x)) ≤
      (∫ x in rectSet(b, Ttilde), (wy x - 2 * wt x) ^ 2 * ψ x) -
        (lam * δ) ^ 2 * (∫ x in rectSet(b, Ttilde), w x ^ 2 * ψ x) := by
    rw [← integral_const_mul (2 : ℝ), ← integral_sub (int_R hdWy_c) ((int_R hdWt_c).const_mul 2),
      ← integral_const_mul (lam * δ), ← integral_const_mul ((lam * δ) ^ 2),
      ← integral_sub hi_F2 ((int_R hW_c).const_mul ((lam * δ) ^ 2))]
    refine setIntegral_mono_on (((int_R hdWy_c).sub ((int_R hdWt_c).const_mul 2)).const_mul _)
      (hi_F2.sub ((int_R hW_c).const_mul _)) (rectOpens b Ttilde).isOpen.measurableSet fun x _ ↦ ?_
    dsimp only [dWy, dWt, W, δ]
    linarith [mul_nonneg (sq_nonneg ((wy x - 2 * wt x) - lam * (1 - 2 * β) * w x))
        (show 0 ≤ ψ x from Real.exp_nonneg _),
      show ((wy x - 2 * wt x) ^ 2 * ψ x - (lam * (1 - 2 * β)) ^ 2 * (w x ^ 2 * ψ x)) -
        lam * (1 - 2 * β) * ((2 * w x * wy x - 2 * lam * w x ^ 2) * ψ x -
          2 * ((2 * w x * wt x - 2 * lam * β * w x ^ 2) * ψ x)) =
        ((wy x - 2 * wt x) - lam * (1 - 2 * β) * w x) ^ 2 * ψ x by ring]
  nlinarith

/-! ### Smooth Carleman inequality and density passage to `H²(R)` -/

private theorem sndFDeriv_comm_eT_eY {f : Plane2 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane2) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z eT) x eY = fderiv ℝ (fun z ↦ fderiv ℝ f z eY) x eT := by
  have hdf := ((contDiff_infty_iff_fderiv.1 hf).2).differentiable (by simp)
  rw [((hdf x).hasFDerivAt.clm_apply (hasFDerivAt_const eT x)).fderiv,
    ((hdf x).hasFDerivAt.clm_apply (hasFDerivAt_const eY x)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq eY eT

private theorem poincare_q_smooth {b β lam : ℝ} (Ttilde : ℝ)
    (hb : 0 < b) (hβ0 : 0 < β) (hlam : 0 < lam) (f : Plane2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    let fy (x : Plane2) := fderiv ℝ f x eY; let ft (x : Plane2) := fderiv ℝ f x eT
    let fyy (x : Plane2) := fderiv ℝ fy x eY; let fyt (x : Plane2) := fderiv ℝ fy x eT
    lam ^ 2 * (∫ x in rectSet(b, Ttilde), (fy x - 2 * ft x) ^ 2 * carlemanWeight β lam x) ≤
      (∫ x in rectSet(b, Ttilde), (fyy x - 2 * fyt x) ^ 2 * carlemanWeight β lam x) +
        lam * ((2 : ℝ) * (∫ t in Ioo 0 Ttilde, fy (planePt 0 t) ^ 2) +
          8 * (∫ t in Ioo 0 Ttilde, ft (planePt 0 t) ^ 2)) := by
  intro fy ft fyy fyt; have hfy_sm := contDiff_dir hf eY; have hft_sm := contDiff_dir hf eT
  have hq_c : Continuous fun x ↦ fy x - 2 * ft x :=
    hfy_sm.continuous.sub (continuous_const.mul hft_sm.continuous)
  have hqy_c : Continuous fun x ↦ fyy x - 2 * fyt x :=
    (contDiff_dir hfy_sm eY).continuous.sub
      (continuous_const.mul (contDiff_dir hfy_sm eT).continuous)
  have hψ_c := (contDiff_carlemanWeight β lam).continuous
  have hi_q : IntegrableOn (fun x ↦ (fy x - 2 * ft x) ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
    int_R (b := b) (Ttilde := Ttilde) ((cont_sq hq_c).mul hψ_c)
  have hi_qy : IntegrableOn (fun x ↦ (fyy x - 2 * fyt x) ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
    int_R (b := b) (Ttilde := Ttilde) ((cont_sq hqy_c).mul hψ_c)
  rw [integral_rectOpens_eq_iterated_ty hi_q, integral_rectOpens_eq_iterated_ty hi_qy,
    ← integral_const_mul (lam ^ 2)]
  have hslice (t : ℝ) (ht : t ∈ Ioo 0 Ttilde) :
      lam ^ 2 * (∫ y in Ioo 0 b,
          (fy (planePt y t) - 2 * ft (planePt y t)) ^ 2 * carlemanWeight β lam (planePt y t)) ≤
        (∫ y in Ioo 0 b,
          (fyy (planePt y t) - 2 * fyt (planePt y t)) ^ 2 * carlemanWeight β lam (planePt y t)) +
          lam * (2 * fy (planePt 0 t) ^ 2 + 8 * ft (planePt 0 t) ^ 2) := by
    let et := Real.exp (-2 * lam * β * t)
    have het_le : et ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hlam.le hβ0.le, ht.1])
    have hwt (g : Plane2 → ℝ) :
        (∫ y in Ioo 0 b, g (planePt y t) ^ 2 * carlemanWeight β lam (planePt y t)) =
          et * ∫ y in Ioo 0 b, g (planePt y t) ^ 2 * Real.exp (-2 * lam * y) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      rw [carlemanWeight_planePt,
        show -2 * lam * (y + β * t) = -2 * lam * y + -2 * lam * β * t by ring, Real.exp_add]
      dsimp only [et]; ring
    rw [hwt (fun x ↦ fy x - 2 * ft x), hwt (fun x ↦ fyy x - 2 * fyt x)]
    have hd (y : ℝ) (_ : y ∈ Ioo 0 b) : HasDerivAt (fun s ↦ fy (planePt s t) - 2 * ft (planePt s t))
        (fyy (planePt y t) - 2 * fyt (planePt y t)) y :=
      ((hasDerivAt_sm_L hfy_sm y t).sub ((hasDerivAt_sm_L hft_sm y t).const_mul 2)).congr_deriv
        (by dsimp only [fyy]; rw [sndFDeriv_comm_eT_eY hf (planePt y t)])
    have hq_c_t : ContinuousOn (fun s ↦ fy (planePt s t) - 2 * ft (planePt s t)) (Icc 0 b) :=
      (hq_c.comp (contDiff_planePt_left t).continuous).continuousOn
    have hqy_c_t : ContinuousOn (fun s ↦ fyy (planePt s t) - 2 * fyt (planePt s t)) (Icc 0 b) :=
      (hqy_c.comp (contDiff_planePt_left t).continuous).continuousOn
    have hmul := mul_le_mul_of_nonneg_left
      (weighted_poincare_Ioo hb hlam hq_c_t hqy_c_t hd) (show 0 ≤ et from Real.exp_nonneg _)
    have hq0 : (fy (planePt 0 t) - 2 * ft (planePt 0 t)) ^ 2 ≤
        2 * fy (planePt 0 t) ^ 2 + 8 * ft (planePt 0 t) ^ 2 := by
      nlinarith [sq_nonneg (fy (planePt 0 t) + 2 * ft (planePt 0 t))]
    have het_q0 : et * (lam * (fy (planePt 0 t) - 2 * ft (planePt 0 t)) ^ 2) ≤
        lam * (fy (planePt 0 t) - 2 * ft (planePt 0 t)) ^ 2 := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right het_le
        (mul_nonneg hlam.le (sq_nonneg (fy (planePt 0 t) - 2 * ft (planePt 0 t))))
    have hq0' := mul_le_mul_of_nonneg_left hq0 hlam.le
    linarith
  have hi_fy0 := int_Ioo_R (a := 0) (c := Ttilde) (y := 0) (cont_sq hfy_sm.continuous)
  have hi_ft0 := int_Ioo_R (a := 0) (c := Ttilde) (y := 0) (cont_sq hft_sm.continuous)
  have hi_bd := (int_add (hi_fy0.const_mul 2) (hi_ft0.const_mul 8)).const_mul lam
  refine (setIntegral_mono_on ((int_iter_ty hi_q).const_mul (lam ^ 2))
    (int_add (int_iter_ty hi_qy) hi_bd) measurableSet_Ioo hslice).trans_eq ?_
  rw [integral_add (int_iter_ty hi_qy) hi_bd, integral_const_mul lam,
    integral_add (hi_fy0.const_mul 2) (hi_ft0.const_mul 8), integral_const_mul 2,
    integral_const_mul 8]

private theorem bulk_pointwise_le {δ lam a c d ψ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam0 : 0 < lam) (hlamδ : 4 ≤ lam * δ) (hψ : 0 ≤ ψ) :
    2 * δ * ((lam * (a ^ 2 + c ^ 2) + lam ^ 3 * d ^ 2) * ψ) ≤
      ((lam * δ) ^ 2 * (a ^ 2 * ψ) + lam ^ 2 * ((a - 2 * c) ^ 2 * ψ)) +
        lam ^ 2 * ((lam * δ) ^ 2 * (d ^ 2 * ψ)) := by
  have hlamδ2 : 4 * δ ≤ lam * δ ^ 2 := by
    nlinarith [show lam * δ ^ 2 - 4 * δ = (lam * δ - 4) * δ by ring]
  have hyt : a ^ 2 + c ^ 2 ≤ 2 * (a ^ 2 + (a - 2 * c) ^ 2) := by
    nlinarith [sq_nonneg (3 * a - 4 * c), sq_nonneg c]
  have ha := mul_le_mul_of_nonneg_right
    (show 4 * δ * lam ≤ (lam * δ) ^ 2 by nlinarith) (sq_nonneg a)
  have hb' := mul_le_mul_of_nonneg_right (show 4 * δ * lam ≤ lam ^ 2 by nlinarith)
    (sq_nonneg (a - 2 * c))
  have hc : 2 * δ * lam * (a ^ 2 + c ^ 2) ≤ 4 * δ * lam * (a ^ 2 + (a - 2 * c) ^ 2) := by
    nlinarith [mul_nonneg hδ0.le hlam0.le]
  have hd : 2 * δ * lam ^ 3 * d ^ 2 ≤ lam ^ 2 * ((lam * δ) ^ 2 * d ^ 2) := by
    have := mul_le_mul_of_nonneg_left
      (show 2 * δ * lam ≤ (lam * δ) ^ 2 by nlinarith) (sq_nonneg lam)
    nlinarith [sq_nonneg d]
  linarith [mul_le_mul_of_nonneg_right (show 2 * δ * (lam * (a ^ 2 + c ^ 2) + lam ^ 3 * d ^ 2) ≤
    (lam * δ) ^ 2 * a ^ 2 + lam ^ 2 * (a - 2 * c) ^ 2 + lam ^ 2 * ((lam * δ) ^ 2 * d ^ 2) by
      linarith) hψ]

private theorem carleman_estimate_smooth {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hlam : carlemanThreshold β ≤ lam) (f : Plane2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    let δ := 1 - 2 * β; let fy (x : Plane2) := fderiv ℝ f x eY
    let ft (x : Plane2) := fderiv ℝ f x eT
    let fyy (x : Plane2) := fderiv ℝ fy x eY; let fyt (x : Plane2) := fderiv ℝ fy x eT
    carlemanConst β * (∫ x in rectSet(b, Ttilde),
        (lam * (fy x ^ 2 + ft x ^ 2) + lam ^ 3 * f x ^ 2) * carlemanWeight β lam x) +
      carlemanConst β * (∫ y in Ioo 0 b,
        (lam * fy (planePt y 0) ^ 2 + lam ^ 3 * f (planePt y 0) ^ 2) * Real.exp (-2 * lam * y)) -
      carlemanConst β * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
        (lam * fy (planePt y Ttilde) ^ 2 + lam ^ 3 * f (planePt y Ttilde) ^ 2)) ≤
      (∫ x in rectSet(b, Ttilde), (fyy x - 2 * fyt x) ^ 2 * carlemanWeight β lam x) +
        (lam * (δ + 4) / 3 * (∫ t in Ioo 0 Ttilde, fy (planePt 0 t) ^ 2) +
          16 * lam / 3 * (∫ t in Ioo 0 Ttilde, ft (planePt 0 t) ^ 2) +
          lam ^ 3 * δ / 3 * (∫ t in Ioo 0 Ttilde, f (planePt 0 t) ^ 2)) := by
  intro δ fy ft fyy fyt
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one ((one_le_carlemanThreshold β).trans hlam)
  have hlamδ4 : 4 ≤ lam * δ := (div_le_iff₀ hδ0).1
    ((le_max_right 1 (4 / δ)).trans (by rw [← carlemanThreshold_def]; exact hlam))
  have hfy_sm := contDiff_dir hf eY; have hft_sm := contDiff_dir hf eT
  have hf_c := hf.continuous; have hfy_c := hfy_sm.continuous; have hft_c := hft_sm.continuous
  have hψ_c := (contDiff_carlemanWeight β lam).continuous
  have hest1 := transport_estimate_smooth hb hT hβ0 hβ hlam0 fy hfy_sm
  have hest2 := poincare_q_smooth Ttilde hb hβ0 hlam0 f hf
  have hest3 := mul_le_mul_of_nonneg_left
    (transport_estimate_smooth hb hT hβ0 hβ hlam0 f hf) (sq_nonneg lam)
  have hi_fy : IntegrableOn (fun x ↦ fy x ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume := int_R ((cont_sq hfy_c).mul hψ_c)
  have hi_q : IntegrableOn (fun x ↦ (fy x - 2 * ft x) ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
    int_R ((cont_sq (hfy_c.sub (continuous_const.mul hft_c))).mul hψ_c)
  have hi_f : IntegrableOn (fun x ↦ f x ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume := int_R ((cont_sq hf_c).mul hψ_c)
  have h12 := int_add (hi_fy.const_mul ((lam * δ) ^ 2)) (hi_q.const_mul (lam ^ 2))
  have hbulk : 2 * δ * (∫ x in rectSet(b, Ttilde),
        (lam * (fy x ^ 2 + ft x ^ 2) + lam ^ 3 * f x ^ 2) * carlemanWeight β lam x) ≤
      (lam * δ) ^ 2 * (∫ x in rectSet(b, Ttilde), fy x ^ 2 * carlemanWeight β lam x) +
        lam ^ 2 * (∫ x in rectSet(b, Ttilde), (fy x - 2 * ft x) ^ 2 * carlemanWeight β lam x) +
        lam ^ 2 * ((lam * δ) ^ 2 * (∫ x in rectSet(b, Ttilde),
          f x ^ 2 * carlemanWeight β lam x)) := by
    rw [← integral_const_mul (2 * δ)]
    refine (setIntegral_mono_on ((int_R (by fun_prop)).const_mul (2 * δ))
      (int_add h12 ((hi_f.const_mul ((lam * δ) ^ 2)).const_mul (lam ^ 2)))
      (rectOpens b Ttilde).isOpen.measurableSet fun x _ ↦
      bulk_pointwise_le hδ0 hδ1 hlam0 hlamδ4 (Real.exp_nonneg _)).trans_eq ?_
    rw [integral_add h12 ((hi_f.const_mul ((lam * δ) ^ 2)).const_mul (lam ^ 2)),
      integral_add (hi_fy.const_mul ((lam * δ) ^ 2)) (hi_q.const_mul (lam ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hbot_eq : ∫ y in Ioo 0 b,
      (lam * fy (planePt y 0) ^ 2 + lam ^ 3 * f (planePt y 0) ^ 2) * Real.exp (-2 * lam * y) =
      lam * (∫ y in Ioo 0 b, fy (planePt y 0) ^ 2 * Real.exp (-2 * lam * y)) +
        lam ^ 3 * (∫ y in Ioo 0 b, f (planePt y 0) ^ 2 * Real.exp (-2 * lam * y)) := by
    have h1 : IntegrableOn (fun y ↦ fy (planePt y 0) ^ 2 * Real.exp (-2 * lam * y))
        (Ioo 0 b) volume := int_Ioo
      ((cont_sq (hfy_c.comp (contDiff_planePt_left 0).continuous)).mul (cont_botExp lam))
    have h2 : IntegrableOn (fun y ↦ f (planePt y 0) ^ 2 * Real.exp (-2 * lam * y))
        (Ioo 0 b) volume := int_Ioo
      ((cont_sq (hf_c.comp (contDiff_planePt_left 0).continuous)).mul (cont_botExp lam))
    symm; rw [← integral_const_mul lam, ← integral_const_mul (lam ^ 3),
      ← integral_add (h1.const_mul lam) (h2.const_mul (lam ^ 3))]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have htop_eq : ∫ y in Ioo 0 b,
      (lam * fy (planePt y Ttilde) ^ 2 + lam ^ 3 * f (planePt y Ttilde) ^ 2) =
      lam * (∫ y in Ioo 0 b, fy (planePt y Ttilde) ^ 2) +
        lam ^ 3 * (∫ y in Ioo 0 b, f (planePt y Ttilde) ^ 2) := by
    rw [integral_add ((int_Ioo_L (cont_sq hfy_c)).const_mul lam)
      ((int_Ioo_L (cont_sq hf_c)).const_mul (lam ^ 3)), integral_const_mul, integral_const_mul]
  rw [carlemanConst_def, hbot_eq, htop_eq]; dsimp only [δ] at hbulk hest1 hest2 hest3 ⊢; linarith

private def carlemanLHS {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam C topW : ℝ) (u : rectH(b, Ttilde, 2)) : ℝ :=
  C * (∫ x in rectSet(b, Ttilde),
      (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
          (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
        lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
    C * (∫ y in Ioo 0 b,
      (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y)) -
    C * topW * (∫ y in Ioo 0 b,
      (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
        lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2))

private def carlemanRHS (b Ttilde β lam : ℝ) (u : rectH(b, Ttilde, 2)) : ℝ :=
  ∫ x in rectSet(b, Ttilde),
    (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
      2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
      carlemanWeight β lam x

private theorem continuous_carlemanLHS {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam C topW : ℝ) : Continuous (carlemanLHS hb hT β lam C topW) := by
  obtain ⟨M_R, hMR0, hMR⟩ := bdd_cWeight b Ttilde β lam
  obtain ⟨M_b, hMb0, hMb⟩ := bdd_botExp b lam
  have hQ_R := cont_int_sq_mul hMR0 (contDiff_carlemanWeight β lam).continuous.aestronglyMeasurable
    hMR
  have hQ_b := cont_int_sq_mul hMb0 (cont_botExp lam).aestronglyMeasurable hMb
  let py := shVal(rectOpens b Ttilde, 1).comp (partialYCLM (rectOpens b Ttilde) 1)
  let pt := shVal(rectOpens b Ttilde, 1).comp (partialTCLM (rectOpens b Ttilde) 1)
  let pu := shVal(rectOpens b Ttilde, 2)
  let bdy := (traceBottomCLM hb hT).comp (partialYCLM (rectOpens b Ttilde) 1)
  let bdu := (traceBottomCLM hb hT).comp shCast(1, 2)
  let tpy := (traceTopCLM hb hT).comp (partialYCLM (rectOpens b Ttilde) 1)
  let tpu := (traceTopCLM hb hT).comp shCast(1, 2)
  have heq : carlemanLHS hb hT β lam C topW = fun v ↦
      C * (lam * ((∫ x in rectSet(b, Ttilde), (py v x) ^ 2 * carlemanWeight β lam x) +
            (∫ x in rectSet(b, Ttilde), (pt v x) ^ 2 * carlemanWeight β lam x)) +
          lam ^ 3 * (∫ x in rectSet(b, Ttilde), (pu v x) ^ 2 * carlemanWeight β lam x)) +
        C * (lam * (∫ y in Ioo 0 b, (bdy v y) ^ 2 * Real.exp (-2 * lam * y)) +
          lam ^ 3 * (∫ y in Ioo 0 b, (bdu v y) ^ 2 * Real.exp (-2 * lam * y))) -
        C * topW * (lam * ‖tpy v‖ ^ 2 + lam ^ 3 * ‖tpu v‖ ^ 2) := by
    ext v; dsimp only [carlemanLHS]
    have h1 : (∫ x in rectSet(b, Ttilde),
        (lam * ((py v x) ^ 2 + (pt v x) ^ 2) + lam ^ 3 * (pu v x) ^ 2) * carlemanWeight β lam x) =
        lam * ((∫ x in rectSet(b, Ttilde), (py v x) ^ 2 * carlemanWeight β lam x) +
          (∫ x in rectSet(b, Ttilde), (pt v x) ^ 2 * carlemanWeight β lam x)) +
        lam ^ 3 * (∫ x in rectSet(b, Ttilde), (pu v x) ^ 2 * carlemanWeight β lam x) := by
      have hy := int_lp_cw β lam (py v); have ht := int_lp_cw β lam (pt v)
      symm; rw [← integral_add hy ht, ← integral_const_mul lam, ← integral_const_mul (lam ^ 3),
        ← integral_add ((int_add hy ht).const_mul lam) ((int_lp_cw β lam (pu v)).const_mul _)]
      exact setIntegral_congr_fun (rectOpens b Ttilde).isOpen.measurableSet fun _ _ ↦ by ring
    have h2 : (∫ y in Ioo 0 b,
          (lam * (bdy v y) ^ 2 + lam ^ 3 * (bdu v y) ^ 2) * Real.exp (-2 * lam * y)) =
        lam * (∫ y in Ioo 0 b, (bdy v y) ^ 2 * Real.exp (-2 * lam * y)) +
          lam ^ 3 * (∫ y in Ioo 0 b, (bdu v y) ^ 2 * Real.exp (-2 * lam * y)) := by
      symm; rw [← integral_const_mul lam, ← integral_const_mul (lam ^ 3),
        ← integral_add ((int_lp_be lam (bdy v)).const_mul lam)
          ((int_lp_be lam (bdu v)).const_mul (lam ^ 3))]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have h3 : (∫ y in Ioo 0 b, (lam * (tpy v y) ^ 2 + lam ^ 3 * (tpu v y) ^ 2)) =
        lam * ‖tpy v‖ ^ 2 + lam ^ 3 * ‖tpu v‖ ^ 2 := by
      rw [integral_add (((Lp.memLp (tpy v)).integrable_sq : IntegrableOn _ _ _).const_mul lam)
          (((Lp.memLp (tpu v)).integrable_sq : IntegrableOn _ _ _).const_mul (lam ^ 3)),
        integral_const_mul, integral_const_mul, ← norm_sq_lp_two, ← norm_sq_lp_two]
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (C * ·) h1) (congrArg (C * ·) h2))
      (congrArg (C * topW * ·) h3)
  rw [heq]
  exact ((continuous_const.mul ((continuous_const.mul ((hQ_R.comp py.continuous).add
        (hQ_R.comp pt.continuous))).add (continuous_const.mul (hQ_R.comp pu.continuous)))).add
      (continuous_const.mul ((continuous_const.mul (hQ_b.comp bdy.continuous)).add
        (continuous_const.mul (hQ_b.comp bdu.continuous))))).sub
    (continuous_const.mul ((continuous_const.mul (tpy.continuous.norm.pow 2)).add
      (continuous_const.mul (tpu.continuous.norm.pow 2))))

private theorem continuous_carlemanRHS (b Ttilde β lam : ℝ) :
    Continuous (carlemanRHS b Ttilde β lam) := by
  obtain ⟨M_R, hMR0, hMR⟩ := bdd_cWeight b Ttilde β lam
  have hQ_R := cont_int_sq_mul hMR0 (contDiff_carlemanWeight β lam).continuous.aestronglyMeasurable
    hMR
  let P_clm := shVal(rectOpens b Ttilde, 0).comp
    (partialYYCLM (rectOpens b Ttilde) 0 - (2 : ℝ) • partialYTCLM (rectOpens b Ttilde) 0)
  have heq : carlemanRHS b Ttilde β lam = fun v ↦
      ∫ x in rectSet(b, Ttilde), (P_clm v x) ^ 2 * carlemanWeight β lam x := by
    ext v; dsimp only [carlemanRHS]; refine integral_congr_ae ?_
    let f := shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 v)
    let g := shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 v)
    have hPv : P_clm v = f - (2 : ℝ) • g := by
      change shVal(rectOpens b Ttilde, 0)
        (partialYYCLM (rectOpens b Ttilde) 0 v - (2 : ℝ) • partialYTCLM (rectOpens b Ttilde) 0 v) =
        _; rw [map_sub, map_smul]
    rw [hPv]
    filter_upwards [Lp.coeFn_sub f ((2 : ℝ) • g), Lp.coeFn_smul (2 : ℝ) g] with x hsub hsmul
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul ⊢; rw [hsub, hsmul]
  rw [heq]; exact hQ_R.comp P_clm.continuous

private theorem carleman_ofRectContDiffOn {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f fy ft fyy fyt : Plane2 → ℝ} (hf2 : ContDiffOn ℝ (2 : ℕ) f rectCl(b, Ttilde))
    (hfy1 : ContDiffOn ℝ (1 : ℕ) fy rectCl(b, Ttilde))
    (hft1 : ContDiffOn ℝ (1 : ℕ) ft rectCl(b, Ttilde))
    (hfyy0 : ContDiffOn ℝ (0 : ℕ) fyy rectCl(b, Ttilde))
    (hfyt0 : ContDiffOn ℝ (0 : ℕ) fyt rectCl(b, Ttilde))
    (hdf_y : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (fy x) x eY)
    (hdf_t : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (ft x) x eT)
    (hdfy_y : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ fy (fyy x) x eY)
    (hdfy_t : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ fy (fyt x) x eT)
    (β lam C topW : ℝ) :
    let v := ofRectContDiffOn b Ttilde 2 f hf2
    carlemanLHS hb hT β lam C topW v =
      C * (∫ x in rectSet(b, Ttilde),
          (lam * (fy x ^ 2 + ft x ^ 2) + lam ^ 3 * f x ^ 2) * carlemanWeight β lam x) +
        C * (∫ y in Ioo 0 b,
          (lam * fy (planePt y 0) ^ 2 + lam ^ 3 * f (planePt y 0) ^ 2) * Real.exp (-2 * lam * y)) -
        C * topW * (∫ y in Ioo 0 b,
          (lam * fy (planePt y Ttilde) ^ 2 + lam ^ 3 * f (planePt y Ttilde) ^ 2)) ∧
    carlemanRHS b Ttilde β lam v =
      ∫ x in rectSet(b, Ttilde), (fyy x - 2 * fyt x) ^ 2 * carlemanWeight β lam x := by
  intro v; have hf1 : ContDiffOn ℝ (1 : ℕ) f rectCl(b, Ttilde) := hf2.of_le (by decide)
  have hv_py := partialYCLM_ofRectContDiffOn b Ttilde 1 hf2 hfy1 hdf_y
  have hv_pt := partialTCLM_ofRectContDiffOn b Ttilde 1 hf2 hft1 hdf_t
  have hv_pyy : partialYYCLM (rectOpens b Ttilde) 0 v = ofRectContDiffOn b Ttilde 0 fyy hfyy0 := by
    rw [partialYYCLM_apply, hv_py]; exact partialYCLM_ofRectContDiffOn b Ttilde 0 hfy1 hfyy0 hdfy_y
  have hv_pyt : partialYTCLM (rectOpens b Ttilde) 0 v = ofRectContDiffOn b Ttilde 0 fyt hfyt0 := by
    rw [partialYTCLM_apply, hv_py]; exact partialTCLM_ofRectContDiffOn b Ttilde 0 hfy1 hfyt0 hdfy_t
  dsimp only [carlemanLHS, carlemanRHS]
  rw [castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2) f hf2, hv_py, hv_pt, hv_pyy, hv_pyt]
  refine ⟨?_, integral_congr_ae ?_⟩
  · refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (C * ·) ?_) (congrArg (C * ·) ?_))
        (congrArg (C * topW * ·) ?_) <;> refine integral_congr_ae ?_
    · filter_upwards [value_ofRectContDiffOn_ae b Ttilde 1 fy hfy1,
        value_ofRectContDiffOn_ae b Ttilde 1 ft hft1,
        value_ofRectContDiffOn_ae b Ttilde 2 f hf2] with x h1 h2 h3; rw [h1, h2, h3]
    · filter_upwards [traceBottomCLM_ofRectContDiffOn_ae hb hT hfy1,
        traceBottomCLM_ofRectContDiffOn_ae hb hT hf1] with y h1 h2; rw [h1, h2]
    · filter_upwards [traceTopCLM_ofRectContDiffOn_ae hb hT hfy1,
        traceTopCLM_ofRectContDiffOn_ae hb hT hf1] with y h1 h2; rw [h1, h2]
  · filter_upwards [value_ofRectContDiffOn_ae b Ttilde 0 fyy hfyy0,
      value_ofRectContDiffOn_ae b Ttilde 0 fyt hfyt0] with x h1 h2; rw [h1, h2]

private theorem carleman_estimate_h2_general {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hlam : carlemanThreshold β ≤ lam) (u : rectH(b, Ttilde, 2)) :
    let δ := 1 - 2 * β
    carlemanLHS hb hT β lam (carlemanConst β) (Real.exp (-2 * lam * β * Ttilde)) u ≤
      carlemanRHS b Ttilde β lam u +
        (lam * (δ + 4) / 3 * ‖traceLeftCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u)‖ ^ 2 +
          16 * lam / 3 * ‖traceLeftCLM hb hT (partialTCLM (rectOpens b Ttilde) 1 u)‖ ^ 2 +
          lam ^ 3 * δ / 3 * ‖traceLeftCLM hb hT (shCast(1, 2) u)‖ ^ 2) := by
  intro δ
  have hR_cont : Continuous (fun v : rectH(b, Ttilde, 2) ↦ carlemanRHS b Ttilde β lam v +
      (lam * (δ + 4) / 3 * ‖traceLeftCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 v)‖ ^ 2 +
        16 * lam / 3 * ‖traceLeftCLM hb hT (partialTCLM (rectOpens b Ttilde) 1 v)‖ ^ 2 +
        lam ^ 3 * δ / 3 * ‖traceLeftCLM hb hT (shCast(1, 2) v)‖ ^ 2)) :=
    (continuous_carlemanRHS b Ttilde β lam).add
      (((continuous_const.mul ((((traceLeftCLM hb hT).comp
          (partialYCLM (rectOpens b Ttilde) 1)).continuous.norm).pow 2)).add
        (continuous_const.mul ((((traceLeftCLM hb hT).comp
          (partialTCLM (rectOpens b Ttilde) 1)).continuous.norm).pow 2))).add
        (continuous_const.mul ((((traceLeftCLM hb hT).comp shCast(1, 2)).continuous.norm).pow 2)))
  refine (denseRange_ofRectTestFunction hb hT 2).induction_on u
    (isClosed_le (continuous_carlemanLHS hb hT β lam _ _) hR_cont) fun psi ↦ ?_
  let f : Plane2 → ℝ := psi; have hf : ContDiff ℝ ∞ f := psi.contDiff
  have hfy := contDiff_dir hf eY; have hft := contDiff_dir hf eT
  have hf2 : ContDiffOn ℝ (2 : ℕ) f rectCl(b, Ttilde) := (hf.of_le (by simp)).contDiffOn
  have hfy1 : ContDiffOn ℝ (1 : ℕ) _ rectCl(b, Ttilde) := (hfy.of_le (by simp)).contDiffOn
  have hft1 : ContDiffOn ℝ (1 : ℕ) _ rectCl(b, Ttilde) := (hft.of_le (by simp)).contDiffOn
  have hdf_y (x : Plane2) (_ : x ∈ rectOpens b Ttilde) :=
    ((hf.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt eY
  have hdf_t (x : Plane2) (_ : x ∈ rectOpens b Ttilde) :=
    ((hf.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt eT
  have ⟨hlhs, hrhs⟩ := carleman_ofRectContDiffOn hb hT hf2 hfy1 hft1
    ((contDiff_dir hfy eY).of_le (by simp)).contDiffOn
    ((contDiff_dir hfy eT).of_le (by simp)).contDiffOn hdf_y hdf_t
    (fun x _ ↦ ((hfy.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt eY)
    (fun x _ ↦ ((hfy.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt eT)
    β lam (carlemanConst β) (Real.exp (-2 * lam * β * Ttilde))
  rw [ofRectTestFunction_eq_ofRectContDiffOn b Ttilde 2 psi, hlhs, hrhs,
    partialYCLM_ofRectContDiffOn b Ttilde 1 hf2 hfy1 hdf_y,
    partialTCLM_ofRectContDiffOn b Ttilde 1 hf2 hft1 hdf_t,
    castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 2) f hf2,
    norm_sq_lp_two, norm_sq_lp_two, norm_sq_lp_two,
    integral_congr_ae
      ((traceLeftCLM_ofRectContDiffOn_ae hb hT hfy1).mono fun _ h ↦ congrArg (· ^ 2) h),
    integral_congr_ae
      ((traceLeftCLM_ofRectContDiffOn_ae hb hT hft1).mono fun _ h ↦ congrArg (· ^ 2) h),
    integral_congr_ae
      ((traceLeftCLM_ofRectContDiffOn_ae hb hT (hf2.of_le (by decide))).mono
        fun _ h ↦ congrArg (· ^ 2) h)]
  exact carleman_estimate_smooth hb hT hβ0 hβ hlam f hf

/-! ### Carleman estimate on `H₀²(R)` and `H₀⁴(R)` -/

/-- Space-time Carleman estimate with explicit constants `carlemanConst β` and `carlemanThreshold β`
for `u ∈ H₀²(R)`. -/
theorem carleman_estimate_explicit {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    {u : rectH(b, Ttilde, 2)} (hu : u ∈ h02Submodule hb hT)
    (hlam : carlemanThreshold β ≤ lam) :
    carlemanConst β * (∫ x in rectSet(b, Ttilde),
        (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
      carlemanConst β * (∫ y in Ioo 0 b,
        (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y)) -
      carlemanConst β * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
        (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2)) ≤
      ∫ x in rectSet(b, Ttilde),
        (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
          2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
          carlemanWeight β lam x := by
  have ⟨hu0, huy0, _⟩ := (mem_h02Submodule_iff hb hT).1 hu
  have hut0 := traceLeft_partialT_eq_zero_of_traceLeft_eq_zero hb hT hu0
  have hgen := carleman_estimate_h2_general hb hT hβ0 hβ hlam u
  dsimp only [carlemanLHS, carlemanRHS] at hgen; rw [hu0, huy0, hut0] at hgen; simpa using hgen

/-- Existentially quantified space-time Carleman estimate on `H₀²(R)` for `0 < β < 1 / 2`. -/
theorem carleman_estimate {b Ttilde β : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    ∃ C > 0, ∃ lam0 ≥ (1 : ℝ), ∀ u ∈ h02Submodule hb hT, ∀ lam ≥ lam0,
      C * (∫ x in rectSet(b, Ttilde),
          (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
              (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
            lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
        C * (∫ y in Ioo 0 b,
          (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
            lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y)) -
        C * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
          (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
            lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2)) ≤
        ∫ x in rectSet(b, Ttilde),
          (shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 u) x -
            2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0 u) x) ^ 2 *
            carlemanWeight β lam x :=
  ⟨carlemanConst β, carlemanConst_pos hβ0 hβ, carlemanThreshold β, one_le_carlemanThreshold β,
    fun _ hu _ hlam ↦ carleman_estimate_explicit hb hT hβ0 hβ hu hlam⟩

/-- Continuous representative on `closure R` (extended by `0` outside `closure R`) of
`h_{yy} - 2 h_{yt}` for `h ∈ H⁴(R)`. -/
def h4PrincipalPart {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (x : Plane2) : ℝ := by
  classical
  exact if hx : x ∈ rectCl(b, Ttilde) then
    h4EvalYYCLM hb hT h ⟨x, hx⟩ - 2 * h4EvalYTCLM hb hT h ⟨x, hx⟩
  else 0

/-- Evaluation of `h4PrincipalPart` on points of `closure R`. -/
@[simp] theorem h4PrincipalPart_of_mem_closure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    h4PrincipalPart hb hT h x = h4EvalYYCLM hb hT h ⟨x, hx⟩ - 2 * h4EvalYTCLM hb hT h ⟨x, hx⟩ := by
  dsimp only [h4PrincipalPart]; simp only [hx, ↓reduceDIte]

/-- Almost-everywhere agreement of `(∂_{yy} - 2 ∂_{yt}) (cast h)` with `h4EvalYYCLM - 2 h4EvalYTCLM`
for `h ∈ H⁴(R)`. -/
theorem principalPart_cast_h4_ae_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) :
    ∀ᵐ x ∂(volume : Measure Plane2).restrict (rectOpens b Ttilde),
      ∀ hx : x ∈ rectOpens b Ttilde,
        shVal(rectOpens b Ttilde, 0) (partialYYCLM (rectOpens b Ttilde) 0 (shCast(2, 4) h)) x -
          2 * shVal(rectOpens b Ttilde, 0) (partialYTCLM (rectOpens b Ttilde) 0
            (shCast(2, 4) h)) x =
        h4EvalYYCLM hb hT h ⟨x, subset_closure hx⟩ -
          2 * h4EvalYTCLM hb hT h ⟨x, subset_closure hx⟩ := by
  have hyy : partialYYCLM (rectOpens b Ttilde) 0 (shCast(2, 4) h) =
      shCast(0, 2) (partialYYCLM (rectOpens b Ttilde) 2 h) := by
    rw [partialYYCLM_apply, partialYYCLM_apply, partialYCLM_def, partialYCLM_def, partialYCLM_def,
      partialYCLM_def, castOrderLECLM_lineDerivCLM (by decide : 0 ≤ 2),
      castOrderLECLM_lineDerivCLM (by decide : 1 ≤ 3)]
  have hyt : partialYTCLM (rectOpens b Ttilde) 0 (shCast(2, 4) h) =
      shCast(0, 2) (partialYTCLM (rectOpens b Ttilde) 2 h) := by
    rw [partialYTCLM_apply, partialYTCLM_apply, partialTCLM_def, partialYCLM_def, partialTCLM_def,
      partialYCLM_def, castOrderLECLM_lineDerivCLM (by decide : 0 ≤ 2),
      castOrderLECLM_lineDerivCLM (by decide : 1 ≤ 3)]
  filter_upwards [rectHolderEmbedCLM_restrict_ae hb hT (partialYYCLM (rectOpens b Ttilde) 2 h),
    rectHolderEmbedCLM_restrict_ae hb hT (partialYTCLM (rectOpens b Ttilde) 2 h)] with x h1 h2 hx
  rw [hyy, hyt, WkpHilbert.valueCLM_castOrderLECLM, WkpHilbert.valueCLM_castOrderLECLM,
    h4EvalYYCLM_def, h4EvalYTCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h1 hx, h2 hx]

/-- Pointwise `H⁴(R)` corollary of the Carleman estimate rewriting `(∂_{yy} - 2 ∂_{yt}) h` via
`h4PrincipalPart` (`h4EvalYYCLM - 2 h4EvalYTCLM` on `closure R`). -/
theorem carleman_estimate_h04 {b Ttilde β lam : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    {h : rectH(b, Ttilde, 4)} (hh : h ∈ h04Submodule hb hT)
    (hlam : carlemanThreshold β ≤ lam) :
    let u := shCast(2, 4) h
    carlemanConst β * (∫ x in rectSet(b, Ttilde),
        (lam * ((shVal(rectOpens b Ttilde, 1) (partialYCLM (rectOpens b Ttilde) 1 u) x) ^ 2 +
            (shVal(rectOpens b Ttilde, 1) (partialTCLM (rectOpens b Ttilde) 1 u) x) ^ 2) +
          lam ^ 3 * (shVal(rectOpens b Ttilde, 2) u x) ^ 2) * carlemanWeight β lam x) +
      carlemanConst β * (∫ y in Ioo 0 b,
        (lam * (traceBottomCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceBottomCLM hb hT (shCast(1, 2) u) y) ^ 2) * Real.exp (-2 * lam * y)) -
      carlemanConst β * Real.exp (-2 * lam * β * Ttilde) * (∫ y in Ioo 0 b,
        (lam * (traceTopCLM hb hT (partialYCLM (rectOpens b Ttilde) 1 u) y) ^ 2 +
          lam ^ 3 * (traceTopCLM hb hT (shCast(1, 2) u) y) ^ 2)) ≤
      ∫ x in rectSet(b, Ttilde), (h4PrincipalPart hb hT h x) ^ 2 * carlemanWeight β lam x := by
  intro u
  refine (carleman_estimate_explicit hb hT hβ0 hβ ((mem_h04Submodule_iff hb hT).1 hh)
    hlam).trans_eq (integral_congr_ae ?_)
  filter_upwards [principalPart_cast_h4_ae_eq hb hT h,
    ae_restrict_mem (rectOpens b Ttilde).isOpen.measurableSet] with x hx_eq hxR
  rw [h4PrincipalPart_of_mem_closure hb hT h (subset_closure hxR), ← hx_eq hxR]

end Papers.arxiv_2103_10431
