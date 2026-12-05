module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.KoenigsLinearization
public import Papers.arxiv_2106_03935.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Refutation of Global Fractional Iteration Representation and Contraction (`arXiv:2106.03935v1`)

Formalizes the refutations of `thmREPFRC`, `thmINJ`, `lmaCNTRC`, and the Section 5
derivative-nonvanishing lemma, together with the local Koenigs repair and the global fractional
iteration on $\{\Re(\xi) > -1/2\}$.

## Source correspondence

* `arXiv:2106.03935v1`, Sections 3–5 (`thmREPFRC`, `thmINJ`, `lmaCNTRC`, and Section 5).
-/

public section

namespace Papers.arxiv_2106_03935

open Dynamics Filter Function MeasureTheory Metric Set
open scoped Topology

/-! ### 1. Cayley basins, test map, and standing-hypothesis non-vacuity -/

/-- The open half-plane $\mathcal{G}_1 = \{\xi \in \mathbb{C} \mid \Re(\xi) > -1\}$. -/
def cayleyBasinDomain : Set ℂ := {ξ : ℂ | -1 < ξ.re}
/-- Definitional unfolding of `cayleyBasinDomain`. -/
theorem cayleyBasinDomain_def : cayleyBasinDomain = {ξ : ℂ | -1 < ξ.re} := by rfl
/-- Membership characterization for `cayleyBasinDomain`. -/
@[simp, grind =]
theorem mem_cayleyBasinDomain_iff {ξ : ℂ} : ξ ∈ cayleyBasinDomain ↔ -1 < ξ.re := by rfl

/-- The attracting Möbius test map $\varphi_1(\xi) = \xi / (2 + \xi)$. -/
noncomputable def cayleyIterMap (ξ : ℂ) : ℂ := ξ / (2 + ξ)
/-- Definitional unfolding of `cayleyIterMap`. -/
theorem cayleyIterMap_def : cayleyIterMap = fun ξ : ℂ ↦ ξ / (2 + ξ) := by rfl
/-- Pointwise evaluation of `cayleyIterMap`. -/
@[simp, grind =]
theorem cayleyIterMap_apply (ξ : ℂ) : cayleyIterMap ξ = ξ / (2 + ξ) := by rfl

/-- The smaller half-plane $\mathcal{G}_2 = \{\xi \in \mathbb{C} \mid \Re(\xi) > -1/2\}$. -/
def cayleyDiskDomain : Set ℂ := {ξ : ℂ | -1 / 2 < ξ.re}
/-- Definitional unfolding of `cayleyDiskDomain`. -/
theorem cayleyDiskDomain_def : cayleyDiskDomain = {ξ : ℂ | -1 / 2 < ξ.re} := by rfl
/-- Membership characterization for `cayleyDiskDomain`. -/
@[simp, grind =]
theorem mem_cayleyDiskDomain_iff {ξ : ℂ} : ξ ∈ cayleyDiskDomain ↔ -1 / 2 < ξ.re := by rfl

/-- The global fractional iteration $\Phi_2(z, \xi) = \xi / (2^z (1 + \xi) - \xi)$ on
`cayleyDiskDomain`. -/
noncomputable def cayleyFracIter (z ξ : ℂ) : ℂ := ξ / ((2 : ℂ) ^ z * (1 + ξ) - ξ)
/-- Definitional unfolding of `cayleyFracIter`. -/
theorem cayleyFracIter_def :
    cayleyFracIter = fun z ξ : ℂ ↦ ξ / ((2 : ℂ) ^ z * (1 + ξ) - ξ) := by rfl
/-- Pointwise evaluation of `cayleyFracIter`. -/
@[simp, grind =]
theorem cayleyFracIter_apply (z ξ : ℂ) :
    cayleyFracIter z ξ = ξ / ((2 : ℂ) ^ z * (1 + ξ) - ξ) := by rfl

private noncomputable def cayleyConj (ξ : ℂ) : ℂ := ξ / (1 + ξ)
private noncomputable def cayleyConjInv (u : ℂ) : ℂ := u / (1 - u)
private def leftOneHalfPlane : Set ℂ := {u : ℂ | u.re < 1}
private lemma re_pos_ne_zero {z : ℂ} (h : 0 < z.re) : z ≠ 0 :=
  fun e ↦ h.ne' (e ▸ Complex.zero_re)
private lemma norm_two_cpow (z : ℂ) : ‖(2 : ℂ) ^ z‖ = (2 : ℝ) ^ z.re := by
  simpa using Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) z
private lemma isPreconnected_re_gt (c : ℝ) : IsPreconnected {ξ : ℂ | c < ξ.re} :=
  ((convex_Ioi c).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
private lemma isDomain_re_gt (c : ℝ) (h : c < 0) : IsDomain {ξ : ℂ | c < ξ.re} :=
  isDomain_iff.mpr
    ⟨isOpen_lt continuous_const Complex.continuous_re, isPreconnected_re_gt c, ⟨0, h⟩⟩
private lemma one_add_ne_zero {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) : 1 + ξ ≠ 0 :=
  re_pos_ne_zero (by simp only [Complex.add_re, Complex.one_re]; linarith [hξ.out])
private lemma two_add_ne_zero {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) : 2 + ξ ≠ 0 :=
  re_pos_ne_zero (by simp only [Complex.add_re, Complex.re_ofNat]; linarith [hξ.out])
private lemma one_sub_ne_zero {u : ℂ} (hu : u ∈ leftOneHalfPlane) : 1 - u ≠ 0 :=
  re_pos_ne_zero (by simp only [Complex.sub_re, Complex.one_re]; linarith [show u.re < 1 from hu])
private lemma cayleyConj_mem {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) :
    cayleyConj ξ ∈ leftOneHalfPlane := by
  have h1 := one_add_ne_zero hξ
  have hp : 0 < (1 - cayleyConj ξ).re := by
    rw [show 1 - cayleyConj ξ = (1 + ξ)⁻¹ by dsimp [cayleyConj]; field_simp [h1]; ring,
      Complex.inv_re]
    exact div_pos (by simp; linarith [hξ.out]) (Complex.normSq_pos.mpr h1)
  change (cayleyConj ξ).re < 1; rw [Complex.sub_re, Complex.one_re] at hp; linarith
private lemma cayleyConjInv_mem {u : ℂ} (hu : u ∈ leftOneHalfPlane) :
    cayleyConjInv u ∈ cayleyBasinDomain := by
  have h1 := one_sub_ne_zero hu
  have hp : 0 < (1 + cayleyConjInv u).re := by
    rw [show 1 + cayleyConjInv u = (1 - u)⁻¹ by dsimp [cayleyConjInv]; field_simp [h1]; ring,
      Complex.inv_re]
    exact div_pos (by simp; linarith [show u.re < 1 from hu]) (Complex.normSq_pos.mpr h1)
  rw [mem_cayleyBasinDomain_iff, Complex.add_re, Complex.one_re] at *; linarith
private lemma cayleyConjInv_cayleyConj {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) :
    cayleyConjInv (cayleyConj ξ) = ξ := by
  have h1 := one_add_ne_zero hξ; dsimp [cayleyConjInv, cayleyConj]
  rw [show 1 - ξ / (1 + ξ) = 1 / (1 + ξ) by field_simp [h1]; ring]; field_simp [h1]
private lemma cayleyConj_cayleyConjInv {u : ℂ} (hu : u ∈ leftOneHalfPlane) :
    cayleyConj (cayleyConjInv u) = u := by
  have h1 := one_sub_ne_zero hu; dsimp [cayleyConj, cayleyConjInv]
  rw [show 1 + u / (1 - u) = 1 / (1 - u) by field_simp [h1]; ring]; field_simp [h1]
private lemma cayleyConj_cayleyIterMap {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) :
    cayleyConj (cayleyIterMap ξ) = (1 / 2 : ℂ) * cayleyConj ξ := by
  have h1 := one_add_ne_zero hξ; have h2 := two_add_ne_zero hξ
  simp only [cayleyConj, cayleyIterMap]
  rw [show 1 + ξ / (2 + ξ) = 2 * (1 + ξ) / (2 + ξ) by field_simp [h2]; ring]; field_simp [h1, h2]
private lemma norm_cayleyConj_lt_one_iff {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) :
    ‖cayleyConj ξ‖ < 1 ↔ ξ ∈ cayleyDiskDomain := by
  rw [cayleyConj, norm_div, div_lt_one (norm_pos_iff.mpr (one_add_ne_zero hξ)),
    mem_cayleyDiskDomain_iff, ← sq_lt_sq₀ (norm_nonneg ξ) (norm_nonneg (1 + ξ)), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  constructor <;> intro h <;> nlinarith
private lemma iterate_denom_re_pos {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) (n : ℕ) :
    ((2 : ℝ) ^ n - 1) * (1 + ξ.re) + 1 ≤ ((2 : ℂ) ^ n * (1 + ξ) - ξ).re ∧
      0 < ((2 : ℝ) ^ n - 1) * (1 + ξ.re) + 1 := by
  have h1 := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (a := (2 : ℝ)) (n := n) (by norm_num)))
    (by linarith [hξ.out] : 0 ≤ 1 + ξ.re)
  rw [show (2 : ℂ) ^ n * (1 + ξ) - ξ = (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) * (1 + ξ) + 1 by
    push_cast; ring, Complex.add_re, Complex.re_ofReal_mul, Complex.one_re]
  exact ⟨le_rfl, by linarith⟩
private lemma iterate_denom_ne_zero {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) (n : ℕ) :
    (2 : ℂ) ^ n * (1 + ξ) - ξ ≠ 0 :=
  have ⟨hle, hpos⟩ := iterate_denom_re_pos hξ n; re_pos_ne_zero (hpos.trans_le hle)

/-- Closed-form formula for the iterates of `cayleyIterMap` on `cayleyBasinDomain`. -/
theorem cayleyIterMap_iterate {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) (n : ℕ) :
    cayleyIterMap^[n] ξ = ξ / ((2 : ℂ) ^ n * (1 + ξ) - ξ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdn := iterate_denom_ne_zero hξ n; have hdn1 := iterate_denom_ne_zero hξ (n + 1)
    rw [Function.iterate_succ_apply', ih, cayleyIterMap_apply, show 2 + ξ / ((2 : ℂ) ^ n *
      (1 + ξ) - ξ) = ((2 : ℂ) ^ (n + 1) * (1 + ξ) - ξ) / ((2 : ℂ) ^ n * (1 + ξ) - ξ) by
        field_simp [hdn]; ring]
    field_simp [hdn, hdn1]

private lemma hasDerivAt_cayleyIterMap {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) :
    HasDerivAt cayleyIterMap (2 / (2 + ξ) ^ 2) ξ := by
  convert (hasDerivAt_id ξ).div ((hasDerivAt_id ξ).const_add (2 : ℂ)) (two_add_ne_zero hξ) using 1
  · ext w; simp [add_comm]
  · simp
private lemma attractingHolomorphicMap_cayleyBasin :
    AttractingHolomorphicMap cayleyBasinDomain cayleyIterMap 0 := by
  have h0 : (0 : ℂ) ∈ cayleyBasinDomain := by rw [mem_cayleyBasinDomain_iff]; norm_num
  have hd0 : deriv cayleyIterMap 0 = 1 / 2 := by rw [(hasDerivAt_cayleyIterMap h0).deriv]; norm_num
  refine attractingHolomorphicMap_iff.mpr ⟨isDomain_re_gt (-1) (by norm_num), h0,
    fun _ hξ ↦ (hasDerivAt_cayleyIterMap hξ).differentiableAt.differentiableWithinAt,
    fun ξ hξ ↦ ?_, by simp, by rw [hd0]; norm_num, by rw [hd0]; norm_num, by rw [hd0]; norm_num,
    fun ξ hξ ↦ by
      rw [(hasDerivAt_cayleyIterMap hξ).deriv]
      exact div_ne_zero two_ne_zero (pow_ne_zero 2 (two_add_ne_zero hξ))⟩
  have h2 := two_add_ne_zero hξ
  rw [mem_cayleyBasinDomain_iff, show cayleyIterMap ξ = -1 + 2 * (1 + ξ) / (2 + ξ) by
    simp [cayleyIterMap_apply]; field_simp [h2]; ring, Complex.add_re, Complex.neg_re,
    Complex.one_re, Complex.div_re, ← add_div]
  have hp : 0 < (2 * (1 + ξ)).re * (2 + ξ).re + (2 * (1 + ξ)).im * (2 + ξ).im := by
    simp; nlinarith [hξ.out, sq_nonneg ξ.im]
  linarith [div_pos hp (Complex.normSq_pos.mpr h2)]
private lemma tendsto_cayleyIterMap_iterate {ξ : ℂ} (hξ : ξ ∈ cayleyBasinDomain) :
    Tendsto (fun n : ℕ ↦ cayleyIterMap^[n] ξ) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n - 1) * (1 + ξ.re) + 1) atTop atTop :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_add
      tendsto_const_nhds).atTop_mul_const (by linarith [hξ.out])).atTop_add tendsto_const_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ((tendsto_const_nhds (x := ‖ξ‖)).div_atTop hden)
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [cayleyIterMap_iterate hξ n, norm_div]
  have ⟨hle, hpos⟩ := iterate_denom_re_pos hξ n
  exact div_le_div_of_nonneg_left (norm_nonneg ξ) hpos (hle.trans (Complex.re_le_norm _))
private lemma immediateBasin_cayleyBasin :
    immediateBasin cayleyBasinDomain cayleyIterMap 0 = cayleyBasinDomain := by
  rw [immediateBasin_def, show attractionBasin cayleyBasinDomain cayleyIterMap 0 =
    cayleyBasinDomain from Set.ext fun ξ ↦ by
      simp only [mem_attractionBasin_iff, and_iff_left_iff_imp]
      exact tendsto_cayleyIterMap_iterate]
  exact (isPreconnected_re_gt (-1)).connectedComponentIn (show -1 < (0 : ℂ).re by norm_num)
private lemma attractingHolomorphicMap_expSqrtTwo :
    AttractingHolomorphicMap Set.univ
      (fun ξ : ℂ ↦ Complex.exp (ξ * (Real.log (Real.sqrt 2) : ℂ))) 2 := by
  let f : ℂ → ℂ := fun ξ ↦ Complex.exp (ξ * (Real.log (Real.sqrt 2) : ℂ))
  have h2log : (2 : ℂ) * (Real.log (Real.sqrt 2) : ℂ) = (Real.log 2 : ℂ) := by
    exact_mod_cast (by rw [Real.log_sqrt (by norm_num)]; ring :
      2 * Real.log (Real.sqrt 2) = Real.log 2)
  have hfix : f 2 = 2 := by
    dsimp [f]; rw [h2log, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hderiv : ∀ ξ : ℂ, HasDerivAt f ((Real.log (Real.sqrt 2) : ℂ) * f ξ) ξ := fun ξ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id ξ).mul_const (Real.log (Real.sqrt 2) : ℂ)).cexp
  have hd2 : deriv f 2 = (Real.log 2 : ℂ) := by rw [(hderiv 2).deriv, hfix, mul_comm, h2log]
  have hlog_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) Real.exp_one_gt_two
  have hne : (Real.log (Real.sqrt 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [Real.log_sqrt (by norm_num)]; positivity)
  refine attractingHolomorphicMap_iff.mpr ⟨isDomain_iff.mpr
    ⟨isOpen_univ, isPreconnected_univ, ⟨2, mem_univ 2⟩⟩, mem_univ 2,
    ((differentiable_id.mul_const _).cexp).differentiableOn, mapsTo_univ _ _, hfix,
    by rw [hd2, Complex.ofReal_re]; exact Real.log_pos (by norm_num),
    by rw [hd2, Complex.ofReal_re]; exact hlog_lt, by rw [hd2, Complex.ofReal_im],
    fun ξ _ ↦ by rw [(hderiv ξ).deriv]; exact mul_ne_zero hne (Complex.exp_ne_zero _)⟩

/-- Standing hypotheses of `thmREPFRC` are non-vacuous on both $(\mathcal{G}_1, \varphi_1, 0)$
(with `immediateBasin` equal to $\mathcal{G}_1$) and $\xi \mapsto \exp(\xi \ln \sqrt{2})$ at
$\xi_0 = 2$. -/
theorem repfrc_hypotheses_inhabited :
    AttractingHolomorphicMap cayleyBasinDomain cayleyIterMap 0 ∧
      immediateBasin cayleyBasinDomain cayleyIterMap 0 = cayleyBasinDomain ∧
      AttractingHolomorphicMap Set.univ
        (fun ξ : ℂ ↦ Complex.exp (ξ * (Real.log (Real.sqrt 2) : ℂ))) 2 :=
  ⟨attractingHolomorphicMap_cayleyBasin, immediateBasin_cayleyBasin,
    attractingHolomorphicMap_expSqrtTwo⟩

/-! ### 2. Global non-existence disproof of `thmREPFRC` -/

/-- No global holomorphic fractional iteration exists for `cayleyIterMap` on its immediate
attracting basin `immediateBasin cayleyBasinDomain cayleyIterMap 0`. -/
theorem repfrc_refuted_no_fractional_iteration :
    ¬ ∃ Φ : ℂ → ℂ → ℂ,
      IsGlobalFractionalIteration (immediateBasin cayleyBasinDomain cayleyIterMap 0)
        cayleyIterMap Φ := by
  rintro ⟨Φ, hΦ⟩; rw [immediateBasin_cayleyBasin] at hΦ
  rcases isGlobalFractionalIteration_iff.mp hΦ with ⟨hΦz, hΦξ, hΦmaps, hΦ1, hΦadd⟩
  let G : ℂ → ℂ → ℂ := fun z u ↦ cayleyConj (Φ z (cayleyConjInv u))
  have hopenL : IsOpen leftOneHalfPlane := isOpen_lt Complex.continuous_re continuous_const
  have hdiffC : DifferentiableOn ℂ cayleyConj cayleyBasinDomain := fun _ hξ ↦
    (differentiableAt_id.div ((differentiableAt_const _).add differentiableAt_id)
      (one_add_ne_zero hξ)).differentiableWithinAt
  have hdiffCI : DifferentiableOn ℂ cayleyConjInv leftOneHalfPlane := fun _ hu ↦
    (differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id)
      (one_sub_ne_zero hu)).differentiableWithinAt
  have hG_maps : ∀ z ∈ rightHalfPlane, ∀ u ∈ leftOneHalfPlane, G z u ∈ leftOneHalfPlane :=
    fun z hz u hu ↦ cayleyConj_mem (hΦmaps z hz _ (cayleyConjInv_mem hu))
  have hG_diff : ∀ z ∈ rightHalfPlane, DifferentiableOn ℂ (G z) leftOneHalfPlane := fun z hz ↦
    hdiffC.comp ((hΦξ z hz).comp hdiffCI fun _ hu ↦ cayleyConjInv_mem hu)
      fun _ hu ↦ hΦmaps z hz _ (cayleyConjInv_mem hu)
  have h0l : (0 : ℂ) ∈ leftOneHalfPlane := by change (0 : ℂ).re < 1; norm_num
  have hm1l : (-1 : ℂ) ∈ leftOneHalfPlane := by change (-1 : ℂ).re < 1; norm_num
  have hG_half : ∀ z ∈ rightHalfPlane, ∀ u ∈ leftOneHalfPlane,
      G z ((1 / 2 : ℂ) * u) = (1 / 2 : ℂ) * G z u := fun z hz u hu ↦ by
    have hK := cayleyConjInv_mem hu
    have hK_half : cayleyConjInv ((1 / 2 : ℂ) * u) = cayleyIterMap (cayleyConjInv u) := by
      conv_lhs => rw [← cayleyConj_cayleyConjInv hu, ← cayleyConj_cayleyIterMap hK]
      exact cayleyConjInv_cayleyConj
        ((attractingHolomorphicMap_iff.mp attractingHolomorphicMap_cayleyBasin).2.2.2.1 hK)
    have hcomm :
        Φ z (cayleyIterMap (cayleyConjInv u)) = cayleyIterMap (Φ z (cayleyConjInv u)) := by
      rw [← hΦ1 _ hK, ← hΦadd z hz 1 (by simp) _ hK, add_comm, hΦadd 1 (by simp) z hz _ hK,
        hΦ1 _ (hΦmaps z hz _ hK)]
    simp only [G, hK_half, hcomm, cayleyConj_cayleyIterMap (hΦmaps z hz _ hK)]
  have hG_lin : ∀ z ∈ rightHalfPlane, ∀ u ∈ leftOneHalfPlane, G z u = deriv (G z) 0 * u :=
    fun z hz u hu ↦ by
      have hG0 : G z 0 = 0 := by
        have h := hG_half z hz 0 h0l; rw [mul_zero] at h; linear_combination 2 * h
      have hAn := (hG_diff z hz).analyticOnNhd hopenL
      exact hAn.eqOn_of_preconnected_of_eventuallyEq
        (fun _ _ ↦ analyticAt_const.mul analyticAt_id)
        ((convex_Iio 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected h0l
        (eventuallyEq_deriv_mul_of_comp_mul_eventuallyEq (hAn 0 h0l) hG0 (by norm_num) (by norm_num)
          (Eventually.mono (hopenL.mem_nhds h0l) (hG_half z hz))) hu
  let c : ℂ → ℂ := fun z ↦ deriv (G z) 0
  have hc_diff : DifferentiableOn ℂ c rightHalfPlane := by
    have hK_m1 := cayleyConjInv_mem hm1l
    exact (hdiffC.comp (hΦz _ hK_m1) fun z hz ↦ hΦmaps z hz _ hK_m1).neg.congr fun z hz ↦ by
      have h := hG_lin z hz (-1) hm1l; change deriv (G z) 0 = -G z (-1); rw [h]; ring
  have hc_an := hc_diff.analyticOnNhd isOpen_rightHalfPlane
  have hc1 : c 1 = 1 / 2 := by
    have hK := cayleyConjInv_mem hm1l; have h := hG_lin 1 (by simp) (-1) hm1l
    have hG1m : G 1 (-1) = (1 / 2 : ℂ) * (-1) := by
      dsimp [G]; rw [hΦ1 _ hK, cayleyConj_cayleyIterMap hK, cayleyConj_cayleyConjInv hm1l]
    rw [hG1m] at h; linear_combination h
  have hc_add : ∀ z₁ ∈ rightHalfPlane, ∀ z₂ ∈ rightHalfPlane, c (z₁ + z₂) = c z₁ * c z₂ :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
      have hz12 : z₁ + z₂ ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff, Complex.add_re]
        linarith [mem_rightHalfPlane_iff.mp hz₁, mem_rightHalfPlane_iff.mp hz₂]
      have hK_m1 := cayleyConjInv_mem hm1l
      have hcomp : G (z₁ + z₂) (-1) = G z₁ (G z₂ (-1)) := by
        simp only [G]
        rw [hΦadd z₁ hz₁ z₂ hz₂ _ hK_m1, cayleyConjInv_cayleyConj (hΦmaps z₂ hz₂ _ hK_m1)]
      rw [hG_lin (z₁ + z₂) hz12 (-1) hm1l, hG_lin z₁ hz₁ _ (hG_maps z₂ hz₂ (-1) hm1l),
        hG_lin z₂ hz₂ (-1) hm1l] at hcomp
      dsimp [c]; linear_combination -hcomp
  let κ : ℂ := 2 * deriv c 1
  have hc_deriv : ∀ z ∈ rightHalfPlane, HasDerivAt c (κ * c z) z := fun z hz ↦ by
    have hcz := (hc_an z hz).differentiableAt
    have eq1 : deriv c (z + 1) = deriv c z * c 1 := by
      rw [← deriv_comp_add_const c 1 z, Filter.EventuallyEq.deriv_eq (Eventually.mono
        (isOpen_rightHalfPlane.mem_nhds hz) fun u hu ↦ hc_add u hu 1 (by simp)),
        deriv_mul_const hcz]
    have eq2 : deriv c (z + 1) = c z * deriv c 1 := by
      rw [← deriv_comp_const_add c z 1, Filter.EventuallyEq.deriv_eq (Eventually.mono
        (isOpen_rightHalfPlane.mem_nhds (by simp : (1 : ℂ) ∈ rightHalfPlane))
        fun w hw ↦ hc_add z hz w hw), deriv_const_mul (c z) (hc_an 1 (by simp)).differentiableAt]
    rw [← show deriv c z = κ * c z by
      dsimp [κ]; linear_combination 2 * (by rw [← hc1, ← eq1, eq2] : deriv c z * (1 / 2) = _)]
    exact hcz.hasDerivAt
  have hc_exp : ∀ z ∈ rightHalfPlane, c z = (1 / 2 : ℂ) * Complex.exp (κ * (z - 1)) :=
    fun z hz ↦ by
      have hconst := IsOpen.eqOn_of_deriv_eq isOpen_rightHalfPlane isPreconnected_rightHalfPlane
        (hc_diff.mul ((differentiable_id.const_mul (-κ)).cexp).differentiableOn)
        (differentiableOn_const (c 1 * Complex.exp (-κ * 1))) (fun w hw ↦ by
          have hm := (hc_deriv w hw).mul (((hasDerivAt_id w).const_mul (-κ)).cexp)
          have h0 : deriv (fun x ↦ c x * Complex.exp (-κ * x)) w = 0 := by
            rw [show (fun x ↦ c x * Complex.exp (-κ * x)) = c * fun x ↦ Complex.exp (-κ * id x)
              from rfl, hm.deriv]; simp only [id_eq]; ring
          rw [deriv_const', show (c * fun x ↦ Complex.exp (-κ * id x)) =
            fun x ↦ c x * Complex.exp (-κ * x) from rfl, h0])
        (by simp : (1 : ℂ) ∈ rightHalfPlane) rfl hz
      change c z * Complex.exp (-κ * z) = c 1 * Complex.exp (-κ * 1) at hconst
      calc c z = (c z * Complex.exp (-κ * z)) * Complex.exp (κ * z) := by
            rw [mul_assoc, ← Complex.exp_add, show -κ * z + κ * z = 0 by ring,
              Complex.exp_zero, mul_one]
        _ = (1 / 2 : ℂ) * Complex.exp (κ * (z - 1)) := by
            rw [hconst, hc1, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hexp_k : Complex.exp κ = 1 / 2 := by
    have h2a := hc_add 1 (by simp) 1 (by simp); have h2e := hc_exp 2 (by simp)
    rw [show (1 : ℂ) + 1 = 2 by norm_num, hc1] at h2a
    rw [show (2 : ℂ) - 1 = 1 by norm_num, mul_one, h2a] at h2e; linear_combination -2 * h2e
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by
    rw [Complex.exp_add, hexp_k, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num :
    Complex.exp (κ + (Real.log 2 : ℂ)) = 1)
  let s : ℤ := if 0 ≤ m then 2 * m + 1 else 2 * m - 1
  have hs_odd : Odd s := by dsimp [s]; split_ifs <;> [exact ⟨m, rfl⟩; exact ⟨m - 1, by ring⟩]
  have hms_nonpos : m * (m - s) ≤ 0 := by dsimp [s]; split_ifs <;> nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let z₀ : ℂ := ⟨1 / 2, ((m - s : ℤ) : ℝ) * Real.pi / Real.log 2⟩
  have hz₀_rhp : z₀ ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; norm_num [z₀]
  let a : ℝ := -Real.log 2 / 2 - (2 * Real.pi ^ 2 / Real.log 2) * ((m * (m - s) : ℤ) : ℝ)
  have hk_re : κ.re = -Real.log 2 := by
    have h := congrArg Complex.re hm
    rw [Complex.add_re, Complex.ofReal_re,
      show ((m : ℂ) * (2 * Real.pi * Complex.I)).re = 0 by simp] at h; linarith
  have hk_im : κ.im = 2 * Real.pi * (m : ℝ) := by
    have h := congrArg Complex.im hm
    rw [Complex.add_im, Complex.ofReal_im, add_zero,
      show ((m : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (m : ℝ) by simp; ring] at h
    exact h
  have hkz : κ * z₀ = (a : ℂ) + (((s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> dsimp [z₀, a] <;> simp [hk_re, hk_im]
    · field_simp [hlog2_pos.ne']
    · field_simp [hlog2_pos.ne']; ring
  have hcz₀ : c z₀ = -(Real.exp a : ℂ) := by
    rcases hs_odd with ⟨k, hk⟩
    rw [hc_exp z₀ hz₀_rhp, show (1 / 2 : ℂ) = Complex.exp (-(Real.log 2 : ℂ)) by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num,
      ← Complex.exp_add, show -(Real.log 2 : ℂ) + κ * (z₀ - 1) =
        κ * z₀ - (m : ℂ) * (2 * Real.pi * Complex.I) by linear_combination -hm,
      Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hkz, Complex.exp_add,
      ← Complex.ofReal_exp, show (((s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by rw [hk]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; ring
  have hG_m3 := hG_maps z₀ hz₀_rhp (-3) (by change (-3 : ℂ).re < 1; norm_num)
  change (G z₀ (-3)).re < 1 at hG_m3
  rw [hG_lin z₀ hz₀_rhp (-3) (by change (-3 : ℂ).re < 1; norm_num),
    show deriv (G z₀) 0 = c z₀ from rfl, hcz₀, show -(Real.exp a : ℂ) * (-3) =
    ((3 * Real.exp a : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at hG_m3
  have ha : -Real.log 2 < a := by
    have : ((m * (m - s) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hms_nonpos
    dsimp [a]; nlinarith [show 0 ≤ 2 * Real.pi ^ 2 / Real.log 2 by positivity]
  have hexp_gt : (1 / 2 : ℝ) < Real.exp a := by
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr ha
  linarith

/-- Disproof of the literal statement of `thmREPFRC` under standard Lean axioms. -/
theorem repfrc_thm_refuted :
    ¬ ∀ (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ), AttractingHolomorphicMap G φ ξ₀ →
      ∃ Φ : ℂ → ℂ → ℂ,
        IsGlobalFractionalIteration (immediateBasin G φ ξ₀) φ Φ ∧
          ∀ z ∈ rightHalfPlane, ∀ ξ ∈ immediateBasin G φ ξ₀,
            Φ z ξ = rayDifferintegral 1 (z - 1) (thetaSeries φ ξ) 0 := by
  intro h
  obtain ⟨Φ, hΦ, _⟩ := h cayleyBasinDomain cayleyIterMap 0 attractingHolomorphicMap_cayleyBasin
  exact repfrc_refuted_no_fractional_iteration ⟨Φ, hΦ⟩

/-! ### 3. Differintegral non-integrability of `thetaSeries` at `ξ = -3 / 4` -/

private lemma two_pow_add_three_ne_zero (n : ℕ) : (2 : ℂ) ^ (n + 1) + 3 ≠ 0 :=
  re_pos_ne_zero (by
    rw [show (2 : ℂ) ^ (n + 1) + 3 = (((2 : ℝ) ^ (n + 1) + 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]; positivity)
private lemma norm_two_pow_add_three (n : ℕ) : ‖(2 : ℂ) ^ n + 3‖ = (2 : ℝ) ^ n + 3 := by
  rw [show (2 : ℂ) ^ n + 3 = (((2 : ℝ) ^ n + 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Explicit formula for `cayleyIterMap^[n + 1] (-3 / 4)`. -/
theorem cayleyIterMap_iterate_neg_three_fourths (n : ℕ) :
    cayleyIterMap^[n + 1] (-3 / 4 : ℂ) = (-3 : ℂ) / ((2 : ℂ) ^ (n + 1) + 3) := by
  have hm : (-3 / 4 : ℂ) ∈ cayleyBasinDomain := by rw [mem_cayleyBasinDomain_iff]; norm_num
  rw [cayleyIterMap_iterate hm (n + 1), show (2 : ℂ) ^ (n + 1) * (1 + (-3 / 4 : ℂ)) -
    (-3 / 4 : ℂ) = ((2 : ℂ) ^ (n + 1) + 3) / 4 by ring]
  field_simp [two_pow_add_three_ne_zero n]

private lemma norm_cayley_neg_three_fourths_le_one (n : ℕ) :
    ‖cayleyIterMap^[n + 1] (-3 / 4 : ℂ)‖ ≤ 1 := by
  rw [cayleyIterMap_iterate_neg_three_fourths n, norm_div, norm_two_pow_add_three,
    show ‖(-3 : ℂ)‖ = 3 by norm_num]
  exact div_le_one_of_le₀ (by linarith [one_le_pow₀ (a := (2 : ℝ)) (n := n + 1) (by norm_num)])
    (by positivity)
private lemma summable_theta_neg_three_fourths (w : ℂ) :
    Summable (fun n : ℕ ↦ cayleyIterMap^[n + 1] (-3 / 4 : ℂ) * w ^ n / (n.factorial : ℂ)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  simpa using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (norm_cayley_neg_three_fourths_le_one n) (pow_nonneg (norm_nonneg w) n)) (by positivity)

/-- Functional equation satisfied by `thetaSeries cayleyIterMap (-3 / 4)`:
$2\vartheta(2w, -3/4) + 3\vartheta(w, -3/4) = -3e^w$. -/
theorem thetaSeries_cayleyIterMap_neg_three_fourths_eq (w : ℂ) :
    2 * thetaSeries cayleyIterMap (-3 / 4 : ℂ) (2 * w) +
      3 * thetaSeries cayleyIterMap (-3 / 4 : ℂ) w = -3 * Complex.exp w := by
  simp only [thetaSeries_def]
  have h1 := (summable_theta_neg_three_fourths (2 * w)).mul_left 2
  have h2 := (summable_theta_neg_three_fourths w).mul_left 3
  rw [← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2]
  have hterm : ∀ n : ℕ, 2 * (cayleyIterMap^[n + 1] (-3 / 4 : ℂ) * (2 * w) ^ n / (n.factorial : ℂ)) +
      3 * (cayleyIterMap^[n + 1] (-3 / 4 : ℂ) * w ^ n / (n.factorial : ℂ)) =
      (-3 : ℂ) * ((n.factorial : ℂ)⁻¹ • w ^ n) := fun n ↦ by
    rw [cayleyIterMap_iterate_neg_three_fourths n, mul_pow, smul_eq_mul]
    have hd := two_pow_add_three_ne_zero n
    have hc : 2 * ((-3 : ℂ) / ((2 : ℂ) ^ (n + 1) + 3) * (2 : ℂ) ^ n) +
        3 * ((-3 : ℂ) / ((2 : ℂ) ^ (n + 1) + 3)) = -3 := by
      rw [show (2 : ℂ) ^ (n + 1) = 2 * (2 : ℂ) ^ n by rw [pow_succ']] at hd ⊢
      field_simp [hd]; ring
    linear_combination (w ^ n / (n.factorial : ℂ)) * hc
  simp_rw [hterm, tsum_mul_left]; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]

private lemma indicator_Ioi_comp_mul_left {E : Type*} [Zero E] (g : ℝ → E) {a : ℝ} (ha : 0 < a)
    (R : ℝ) : (fun t ↦ (Ioi R).indicator (fun x ↦ g (a * x)) t) =
      (fun t ↦ (Ioi (a * R)).indicator g (a * t)) := by
  ext t; by_cases ht : R < t
  · simp [show t ∈ Ioi R from ht, show a * t ∈ Ioi (a * R) from mul_lt_mul_of_pos_left ht ha]
  · simp [show t ∉ Ioi R from ht, show a * t ∉ Ioi (a * R) from fun h ↦
      ht (lt_of_mul_lt_mul_left h ha.le)]
private lemma setIntegral_Ioi_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∫ t in Ioi R, g (a * t) = a⁻¹ • ∫ s in Ioi (a * R), g s := by
  rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_comp_mul_left g ha R,
    Measure.integral_comp_mul_left ((Ioi (a * R)).indicator g) a,
    integral_indicator measurableSet_Ioi, abs_of_pos (inv_pos.mpr ha)]
private lemma integrableOn_Ioi_comp_mul_left_iff {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    IntegrableOn (fun t ↦ g (a * t)) (Ioi R) ↔ IntegrableOn g (Ioi (a * R)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  change Integrable (fun t ↦ (Ioi R).indicator (fun x ↦ g (a * x)) t) _ ↔ _
  rw [indicator_Ioi_comp_mul_left g ha R,
    integrable_comp_mul_left_iff ((Ioi (a * R)).indicator g) ha.ne',
    integrable_indicator_iff measurableSet_Ioi]

/-- Refutation of the differintegral integrability claim in `thmREPFRC` at `ξ = -3 / 4 ∈ A₀`. -/
theorem repfrc_refuted_theta_not_integrable :
    (-3 / 4 : ℂ) ∈ immediateBasin cayleyBasinDomain cayleyIterMap 0 ∧
      ¬ IntegrableOn (fun t : ℝ ↦ thetaSeries cayleyIterMap (-3 / 4 : ℂ) (-(t : ℂ)))
        (Ioi (0 : ℝ)) := by
  refine ⟨by rw [immediateBasin_cayleyBasin, mem_cayleyBasinDomain_iff]; norm_num, fun hf_int ↦ ?_⟩
  let F : ℂ → ℂ := fun w ↦ thetaSeries cayleyIterMap (-3 / 4 : ℂ) (-w)
  let term : ℕ → ℂ → ℂ :=
    fun k w ↦ -((-2 / 3 : ℂ) ^ k * Complex.exp (-(((2 : ℝ) ^ k : ℝ) : ℂ) * w))
  let H : ℂ → ℂ := fun w ↦ ∑' k : ℕ, term k w
  have hF_diff : Differentiable ℂ F := fun w₀ ↦ by
    let G : ℕ → ℂ → ℂ :=
      fun n w ↦ cayleyIterMap^[n + 1] (-3 / 4 : ℂ) * (-w) ^ n / (n.factorial : ℂ)
    have hball : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, G n w) (ball w₀ 1) :=
      Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial (‖w₀‖ + 1))
        (fun n ↦ ((((differentiable_id.neg.pow n).const_mul _).div_const _)).differentiableOn)
        isOpen_ball fun n w hw ↦ by
          have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
            have : ‖w - w₀‖ < 1 := by simpa [dist_eq_norm] using hw
            linarith [norm_le_insert' w w₀]
          simpa [G, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast] using
            div_le_div_of_nonneg_right (mul_le_mul (norm_cayley_neg_three_fourths_le_one n)
              (pow_le_pow_left₀ (norm_nonneg _) hw_le _) (by positivity) (by positivity))
              (by positivity)
    rw [show (fun w ↦ ∑' n : ℕ, G n w) = F by ext w; simp [F, G, thetaSeries_def]] at hball
    exact hball.differentiableAt (ball_mem_nhds w₀ one_pos)
  have hterm_norm : ∀ {w : ℂ}, 0 ≤ w.re → ∀ k : ℕ,
      ‖term k w‖ ≤ (2 / 3 : ℝ) ^ k * Real.exp (-w.re) := fun {w} hw0 k ↦ by
    have hre : (-(((2 : ℝ) ^ k : ℝ) : ℂ) * w).re = -((2 : ℝ) ^ k * w.re) := by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]; ring
    dsimp [term]; rw [norm_neg, norm_mul, norm_pow, show ‖(-2 / 3 : ℂ)‖ = 2 / 3 by norm_num,
      Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := k) (by norm_num)])) (by positivity)
  have hgeom : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hH_sum : ∀ {w : ℂ}, 0 ≤ w.re → Summable (fun k ↦ term k w) := fun {w} hw0 ↦
    Summable.of_norm_bounded (hgeom.mul_right (Real.exp (-w.re))) (hterm_norm hw0)
  have hH_diff : DifferentiableOn ℂ H rightHalfPlane :=
    Complex.differentiableOn_tsum_of_summable_norm hgeom
      (fun k ↦ ((((differentiable_id.const_mul _).cexp).const_mul _).neg).differentiableOn)
      isOpen_rightHalfPlane fun k w hw ↦ (hterm_norm (mem_rightHalfPlane_iff.mp hw).le k).trans
        (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by linarith [mem_rightHalfPlane_iff.mp hw])))
  have hh_int : IntegrableOn (fun t : ℝ ↦ H (t : ℂ)) (Ioi 0) :=
    Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul 3)
      ((hH_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun _ ht ↦ mem_rightHalfPlane_iff.mpr (by simpa using ht))).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 ≤ (t : ℂ).re := ht.out.le; have hs := hH_sum ht0
        calc ‖H (t : ℂ)‖ ≤ ∑' k : ℕ, ‖term k (t : ℂ)‖ := norm_tsum_le_tsum_norm hs.norm
          _ ≤ ∑' k : ℕ, (2 / 3 : ℝ) ^ k * Real.exp (-t) :=
              hs.norm.tsum_le_tsum (by simpa using hterm_norm ht0) (hgeom.mul_right _)
          _ = 3 * Real.exp (-t) := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hh_eq : ∀ {t : ℝ}, 0 ≤ t → 2 * H ((2 * t : ℝ) : ℂ) + 3 * H (t : ℂ) =
      -3 * Complex.exp (-(t : ℂ)) := fun {t} ht0 ↦ by
    have h1 := (hH_sum (show 0 ≤ ((2 * t : ℝ) : ℂ).re by simp [ht0])).mul_left 2
    have h2 := (hH_sum (show 0 ≤ (t : ℂ).re by simpa)).mul_left 3
    have h2' : Summable (fun k ↦ 3 * term (k + 1) (t : ℂ)) := h2.comp_injective Nat.succ_injective
    dsimp [H]; rw [← tsum_mul_left, ← tsum_mul_left, h2.tsum_eq_zero_add, add_left_comm,
      ← h1.tsum_add h2']
    have hcancel : ∀ k : ℕ, 2 * term k ((2 * t : ℝ) : ℂ) + 3 * term (k + 1) (t : ℂ) = 0 :=
      fun k ↦ by dsimp [term]; rw [show -(((2 : ℝ) ^ k : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) =
        -(((2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * (t : ℂ) by push_cast; ring, pow_succ']; ring
    simp_rw [hcancel, tsum_zero, add_zero]; dsimp [term]; simp
  have hd_eq : ∀ {t : ℝ}, 0 ≤ t → 3 * ‖F (t : ℂ) - H (t : ℂ)‖ =
      2 * ‖F ((2 * t : ℝ) : ℂ) - H ((2 * t : ℝ) : ℂ)‖ := fun {t} ht0 ↦ by
    have hfe : 2 * F ((2 * t : ℝ) : ℂ) + 3 * F (t : ℂ) = -3 * Complex.exp (-(t : ℂ)) := by
      dsimp [F]; rw [← show (2 : ℂ) * -(t : ℂ) = -((2 * t : ℝ) : ℂ) by push_cast; ring]
      exact thetaSeries_cayleyIterMap_neg_three_fourths_eq (-(t : ℂ))
    simpa [norm_mul, norm_neg] using congrArg norm (show (3 : ℂ) * (F (t : ℂ) - H (t : ℂ)) =
      -(2 * (F ((2 * t : ℝ) : ℂ) - H ((2 * t : ℝ) : ℂ))) by linear_combination hfe - hh_eq ht0)
  have hd_int_eq : 3 * ∫ t in Ioi (0 : ℝ), ‖F (t : ℂ) - H (t : ℂ)‖ =
      ∫ t in Ioi (0 : ℝ), ‖F (t : ℂ) - H (t : ℂ)‖ := by
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hd_eq ht.out.le,
      integral_const_mul, setIntegral_Ioi_comp_mul_left (fun s ↦ ‖F (s : ℂ) - H (s : ℂ)‖)
        two_pos 0, mul_zero, smul_eq_mul]; ring
  have hd_ae : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), F (t : ℂ) = H (t : ℂ) := by
    have hsub : IntegrableOn (fun t : ℝ ↦ F (t : ℂ) - H (t : ℂ)) (Ioi 0) :=
      (by simpa [F] using hf_int : IntegrableOn (fun t : ℝ ↦ F (t : ℂ)) _).sub hh_int
    have hnorm0 : (fun t : ℝ ↦ ‖F (t : ℂ) - H (t : ℂ)‖) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hsub.norm).mp (by linarith [hd_int_eq])
    filter_upwards [hnorm0] with t ht; exact sub_eq_zero.mp (norm_eq_zero.mp ht)
  have hf_eq_h : ∀ {t : ℝ}, 0 < t → F (t : ℂ) = H (t : ℂ) := fun {t} ht ↦ by
    by_contra hne
    have hcont : ContinuousOn (fun s : ℝ ↦ F (s : ℂ) - H (s : ℂ)) (Ioi 0) :=
      (hF_diff.continuous.comp Complex.continuous_ofReal).continuousOn.sub
        (hH_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun _ hs ↦ mem_rightHalfPlane_iff.mpr (by simpa using hs))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioi.mem_nhds
      (ht : t ∈ Ioi 0)) ((hcont.continuousAt (isOpen_Ioi.mem_nhds (ht : t ∈ Ioi 0))).eventually_ne
        (sub_ne_zero.mpr hne)))
    have hvol0 : volume ({s : ℝ | F (s : ℂ) ≠ H (s : ℂ)} ∩ Ioi (0 : ℝ)) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hd_ae
    have hle : volume (ball t r) ≤ volume ({s : ℝ | F (s : ℂ) ≠ H (s : ℂ)} ∩ Ioi (0 : ℝ)) :=
      measure_mono fun s hs ↦ ⟨sub_ne_zero.mp (hsub hs).2, (hsub hs).1⟩
    exact ((measure_ball_pos volume t hr).trans_le (hle.trans_eq hvol0)).false
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = H z := by
    rw [Filter.Frequently]; intro hev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let d := min ε 1 / 2; have hd : 0 < d := half_pos (lt_min hε zero_lt_one)
    have hdist : ((1 + d : ℝ) : ℂ) ∈ ball (1 : ℂ) ε := by
      rw [mem_ball, dist_eq_norm, show ((1 + d : ℝ) : ℂ) - 1 = (d : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left ε 1)
    have hne1 : ((1 + d : ℝ) : ℂ) ≠ 1 := fun h ↦ by
      have : 1 + d = 1 := by simpa using congrArg Complex.re h
      linarith
    exact hball hdist hne1 (hf_eq_h (by positivity))
  have hFH : EqOn F H rightHalfPlane := (hF_diff.differentiableOn.analyticOnNhd
    isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
      (hH_diff.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
      (by simp : (1 : ℂ) ∈ rightHalfPlane) hfreq
  let w₀ : ℂ := ⟨1 / 100, Real.pi / 2⟩
  have hw₀_rhp : w₀ ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; norm_num [w₀]
  have hFH_w₀ := congrArg Complex.im (hFH hw₀_rhp)
  have hH_im : (99 : ℝ) / 100 ≤ (H w₀).im := by
    rw [show H w₀ = ∑' k, term k w₀ from rfl,
      Complex.im_tsum (hH_sum (mem_rightHalfPlane_iff.mp hw₀_rhp).le)]
    have hterm0 : (term 0 w₀).im = Real.exp (-1 / 100) := by
      simp [term, Complex.exp_im, w₀]; norm_num
    have hterm_succ : ∀ k : ℕ, k ≠ 0 → (term k w₀).im = 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have him : (-(((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * w₀).im = -(((2 ^ m : ℕ) : ℝ) * Real.pi) := by
        rw [← Complex.ofReal_neg, Complex.im_ofReal_mul]; simp only [w₀]; rw [pow_succ']
        push_cast; ring
      dsimp [term]
      rw [show (-2 / 3 : ℂ) = ((-2 / 3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
        Complex.im_ofReal_mul, Complex.exp_im, him, Real.sin_neg, Real.sin_nat_mul_pi,
        neg_zero, mul_zero, mul_zero, neg_zero]
    rw [tsum_eq_single 0 hterm_succ, hterm0]; linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
  have hF_im : (F w₀).im < (99 : ℝ) / 100 := by
    let G : ℕ → ℂ :=
      fun n ↦ cayleyIterMap^[n + 1] (-3 / 4 : ℂ) * (-w₀) ^ n / (n.factorial : ℂ)
    have hsG := summable_theta_neg_three_fourths (-w₀)
    have hsplit : F w₀ = G 0 + G 1 + G 2 + ∑' k : ℕ, G (k + 3) := by
      dsimp [F]; rw [thetaSeries_def]
      change ∑' n, G n = G 0 + G 1 + G 2 + ∑' k : ℕ, G (k + 3)
      rw [← hsG.sum_add_tsum_nat_add 3, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    have hG0 : (G 0).im = 0 := by
      rw [show G 0 = ((-3 / 5 : ℝ) : ℂ) by
        dsimp [G]; norm_num [cayleyIterMap_apply, Nat.factorial], Complex.ofReal_im]
    have hG1 : (G 1).im = 3 * Real.pi / 14 := by
      rw [show G 1 = ((3 / 7 : ℝ) : ℂ) * w₀ by
        dsimp [G]; norm_num [cayleyIterMap_apply, Nat.factorial]]; simp [w₀]; ring
    have hG2 : (G 2).im ≤ 0 := by
      rw [show G 2 = ((-3 / 22 : ℝ) : ℂ) * (w₀ * w₀) by
        dsimp [G]; norm_num [cayleyIterMap_apply, Nat.factorial]; ring]
      simp [w₀]; linarith [Real.pi_pos]
    have hw₀_lt : ‖-w₀‖ < 8 / 5 := by
      rw [norm_neg, ← sq_lt_sq₀ (norm_nonneg w₀) (by norm_num), Complex.sq_norm,
        Complex.normSq_apply]; simp only [w₀]; nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hfac : ∀ k : ℕ, 6 * (4 : ℝ) ^ k ≤ ((k + 3).factorial : ℝ) := fun k ↦
      Nat.recOn k (by norm_num [Nat.factorial]) fun k ih ↦ by
        rw [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.factorial_succ, Nat.cast_mul, pow_succ']
        have : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
    have htail_le : ∀ k : ℕ, ‖G (k + 3)‖ ≤ (256 / 2375 : ℝ) * (2 / 5 : ℝ) ^ k := fun k ↦ by
      have h19 : ‖cayleyIterMap^[k + 4] (-3 / 4 : ℂ)‖ ≤ 3 / 19 := by
        rw [cayleyIterMap_iterate_neg_three_fourths (k + 3), norm_div, norm_two_pow_add_three,
          show ‖(-3 : ℂ)‖ = 3 by norm_num]
        have : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
          rw [pow_add]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := k) (by norm_num)]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      dsimp [G]; rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      calc ‖cayleyIterMap^[k + 4] (-3 / 4 : ℂ)‖ * ‖-w₀‖ ^ (k + 3) / ((k + 3).factorial : ℝ)
          ≤ (3 / 19 : ℝ) * (8 / 5 : ℝ) ^ (k + 3) / (6 * (4 : ℝ) ^ k) :=
            div_le_div₀ (by positivity) (mul_le_mul h19 (pow_le_pow_left₀ (norm_nonneg _)
              hw₀_lt.le _) (by positivity) (by norm_num)) (by positivity) (hfac k)
        _ = (256 / 2375 : ℝ) * (2 / 5 : ℝ) ^ k := by
            rw [pow_add, show (8 / 5 : ℝ) ^ k = (2 / 5 : ℝ) ^ k * (4 : ℝ) ^ k by
              rw [← mul_pow]; norm_num]; field_simp; ring
    have hsG_tail := hsG.comp_injective (add_left_injective 3)
    have htail_im : (∑' k : ℕ, G (k + 3)).im ≤ 256 / 1425 := calc
      (∑' k : ℕ, G (k + 3)).im ≤ ‖∑' k : ℕ, G (k + 3)‖ := (abs_le.mp (Complex.abs_im_le_norm _)).2
      _ ≤ ∑' k : ℕ, ‖G (k + 3)‖ := norm_tsum_le_tsum_norm hsG_tail.norm
      _ ≤ ∑' k : ℕ, (256 / 2375 : ℝ) * (2 / 5 : ℝ) ^ k := hsG_tail.norm.tsum_le_tsum htail_le
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = 256 / 1425 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hF_split_im :
        (F w₀).im = (G 0).im + (G 1).im + (G 2).im + (∑' k : ℕ, G (k + 3)).im := by
      rw [hsplit]; simp only [Complex.add_im]
    linarith [Real.pi_lt_d2]
  linarith

/-! ### 4. Global fractional iteration on `cayleyDiskDomain` and refutation of `lmaCNTRC` -/

private lemma cayleyDisk_subset {ξ : ℂ} (hξ : ξ ∈ cayleyDiskDomain) : ξ ∈ cayleyBasinDomain := by
  rw [mem_cayleyBasinDomain_iff]; linarith [mem_cayleyDiskDomain_iff.mp hξ]
private lemma attractingHolomorphicMap_cayleyDisk :
    AttractingHolomorphicMap cayleyDiskDomain cayleyIterMap 0 := by
  rcases attractingHolomorphicMap_iff.mp attractingHolomorphicMap_cayleyBasin with
    ⟨_, _, hdiff, hmaps_b, hfix, hre0, hre1, him0, hdnz⟩
  refine attractingHolomorphicMap_iff.mpr ⟨isDomain_re_gt (-1 / 2) (by norm_num),
    by rw [mem_cayleyDiskDomain_iff]; norm_num, hdiff.mono fun _ ↦ cayleyDisk_subset,
    fun ξ hξ ↦ (norm_cayleyConj_lt_one_iff (hmaps_b (cayleyDisk_subset hξ))).mp (by
      rw [cayleyConj_cayleyIterMap (cayleyDisk_subset hξ), norm_mul,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith [(norm_cayleyConj_lt_one_iff (cayleyDisk_subset hξ)).mpr hξ]),
    hfix, hre0, hre1, him0, fun ξ hξ ↦ hdnz ξ (cayleyDisk_subset hξ)⟩
private lemma immediateBasin_cayleyDisk :
    immediateBasin cayleyDiskDomain cayleyIterMap 0 = cayleyDiskDomain := by
  have hat : attractionBasin cayleyDiskDomain cayleyIterMap 0 = cayleyDiskDomain := by
    ext ξ; simp only [mem_attractionBasin_iff, and_iff_left_iff_imp]
    exact fun hξ ↦ tendsto_cayleyIterMap_iterate (cayleyDisk_subset hξ)
  rw [immediateBasin_def, hat]
  exact (isPreconnected_re_gt (-1 / 2)).connectedComponentIn (show -1 / 2 < (0 : ℂ).re by norm_num)
private lemma cayleyFracIter_denom_ne_zero {z ξ : ℂ} (hz : z ∈ rightHalfPlane)
    (hξ : ξ ∈ cayleyDiskDomain) : (2 : ℂ) ^ z * (1 + ξ) - ξ ≠ 0 := by
  have hξb := cayleyDisk_subset hξ
  have hu := (norm_cayleyConj_lt_one_iff hξb).mpr hξ
  rw [cayleyConj, norm_div, div_lt_one (norm_pos_iff.mpr (one_add_ne_zero hξb))] at hu
  have hpow : 1 < ‖(2 : ℂ) ^ z‖ := by
    rw [norm_two_cpow]; exact Real.one_lt_rpow (by norm_num) (mem_rightHalfPlane_iff.mp hz)
  exact sub_ne_zero.mpr (ne_of_apply_ne norm (by
    rw [norm_mul]; nlinarith [norm_nonneg (1 + ξ)] : ‖ξ‖ < ‖(2 : ℂ) ^ z * (1 + ξ)‖).ne')
private lemma mul_two_cpow_neg_norm_lt_one {z ξ : ℂ} (hz : z ∈ rightHalfPlane)
    (hξ : ξ ∈ cayleyDiskDomain) : ‖(2 : ℂ) ^ (-z) * cayleyConj ξ‖ < 1 := by
  rw [norm_mul, norm_two_cpow, Complex.neg_re]
  have hpow := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (neg_lt_zero.mpr (mem_rightHalfPlane_iff.mp hz))
  have hu := (norm_cayleyConj_lt_one_iff (cayleyDisk_subset hξ)).mpr hξ
  nlinarith [norm_nonneg (cayleyConj ξ), Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-z.re)]
private lemma cayleyFracIter_eq_cayleyConjInv {z ξ : ℂ} (hz : z ∈ rightHalfPlane)
    (hξ : ξ ∈ cayleyDiskDomain) :
    cayleyFracIter z ξ = cayleyConjInv ((2 : ℂ) ^ (-z) * cayleyConj ξ) := by
  have h1ξ := one_add_ne_zero (cayleyDisk_subset hξ)
  have h2z : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hd := cayleyFracIter_denom_ne_zero hz hξ
  have hd2 : 1 - (2 : ℂ) ^ (-z) * (ξ / (1 + ξ)) ≠ 0 := fun h ↦ hd <| by
    have hm : (2 : ℂ) ^ z * (1 + ξ) * (1 - (2 : ℂ) ^ (-z) * (ξ / (1 + ξ))) = 0 := by
      rw [h, mul_zero]
    rw [← hm, Complex.cpow_neg]; field_simp [h1ξ, h2z]
  simp only [cayleyFracIter_apply, cayleyConjInv, cayleyConj, Complex.cpow_neg] at hd2 ⊢
  field_simp [h1ξ, h2z, hd, hd2]
private lemma isGlobalFractionalIteration_cayleyFracIter :
    IsGlobalFractionalIteration cayleyDiskDomain cayleyIterMap cayleyFracIter := by
  have hmaps : ∀ z ∈ rightHalfPlane, ∀ ξ ∈ cayleyDiskDomain,
      cayleyFracIter z ξ ∈ cayleyDiskDomain := fun z hz ξ hξ ↦ by
    have hw : (2 : ℂ) ^ (-z) * cayleyConj ξ ∈ leftOneHalfPlane :=
      (Complex.re_le_norm _).trans_lt (mul_two_cpow_neg_norm_lt_one hz hξ)
    rw [cayleyFracIter_eq_cayleyConjInv hz hξ]
    refine (norm_cayleyConj_lt_one_iff (cayleyConjInv_mem hw)).mp ?_
    rw [cayleyConj_cayleyConjInv hw]; exact mul_two_cpow_neg_norm_lt_one hz hξ
  refine isGlobalFractionalIteration_iff.mpr ⟨fun ξ hξ z hz ↦ ((differentiableAt_const ξ).div
      ((((hasDerivAt_id z).const_cpow (Or.inl two_ne_zero)).differentiableAt.mul_const
        (1 + ξ)).sub_const ξ) (cayleyFracIter_denom_ne_zero hz hξ)).differentiableWithinAt,
    fun z hz ξ hξ ↦ (differentiableAt_id.div ((differentiableAt_const ((2 : ℂ) ^ z) |>.mul
      (differentiableAt_id.const_add (1 : ℂ))).sub differentiableAt_id)
      (cayleyFracIter_denom_ne_zero hz hξ)).differentiableWithinAt,
    hmaps, fun ξ hξ ↦ ?_, fun z₁ hz₁ z₂ hz₂ ξ hξ ↦ ?_⟩
  · rw [cayleyFracIter_eq_cayleyConjInv (by simp : (1 : ℂ) ∈ rightHalfPlane) hξ,
      Complex.cpow_neg_one, ← one_div, ← cayleyConj_cayleyIterMap (cayleyDisk_subset hξ),
      cayleyConjInv_cayleyConj]
    exact cayleyDisk_subset
      ((attractingHolomorphicMap_iff.mp attractingHolomorphicMap_cayleyDisk).2.2.2.1 hξ)
  · have hz12 : z₁ + z₂ ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff, Complex.add_re]
      linarith [mem_rightHalfPlane_iff.mp hz₁, mem_rightHalfPlane_iff.mp hz₂]
    have hw : (2 : ℂ) ^ (-z₂) * cayleyConj ξ ∈ leftOneHalfPlane :=
      (Complex.re_le_norm _).trans_lt (mul_two_cpow_neg_norm_lt_one hz₂ hξ)
    rw [cayleyFracIter_eq_cayleyConjInv hz12 hξ, cayleyFracIter_eq_cayleyConjInv hz₁
        (hmaps z₂ hz₂ ξ hξ), cayleyFracIter_eq_cayleyConjInv hz₂ hξ,
      cayleyConj_cayleyConjInv hw, neg_add, Complex.cpow_add _ _ two_ne_zero, mul_assoc]
private lemma integrableOn_cpow_mul_exp_neg_mul_Ioi {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-(r : ℂ) * (t : ℂ))) (Ioi 0) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ (Real.exp (-x) : ℂ) * (x : ℂ) ^ (a - 1)) hr 0).mpr
    (by simpa using Complex.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (Integrable.const_mul hcomp ((r : ℂ) ^ (1 - a)))
    (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le ht.out.le, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_mul, show -((r : ℂ) * (t : ℂ)) = -(r : ℂ) * (t : ℂ) by ring]
  have hpow : (r : ℂ) ^ (1 - a) * (r : ℂ) ^ (a - 1) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne'),
      show (1 - a) + (a - 1) = 0 by ring, Complex.cpow_zero]
  linear_combination ((t : ℂ) ^ (a - 1) * Complex.exp (-(r : ℂ) * (t : ℂ))) * hpow
private lemma half_pow_mul_inv_cpow (z : ℂ) (m : ℕ) :
    (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) * (1 / (((1 / 2 : ℝ) ^ m : ℝ) : ℂ)) ^ (1 - z) =
      ((2 : ℂ) ^ (-z)) ^ m := by
  have hne : (((2 : ℝ) ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show (1 / (((1 / 2 : ℝ) ^ m : ℝ) : ℂ)) = (((2 : ℝ) ^ m : ℝ) : ℂ) by push_cast; simp,
    show (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) = (((2 : ℝ) ^ m : ℝ) : ℂ)⁻¹ by push_cast; simp,
    ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hne, show (-1 : ℂ) + (1 - z) = -z by ring]
  have hpow : ∀ k : ℕ, (((2 : ℝ) ^ k : ℝ) : ℂ) ^ (-z) = ((2 : ℂ) ^ (-z)) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (by positivity) (by norm_num), ih, pow_succ]; simp
  exact hpow m
private lemma cayleyFracIter_eq_rayDifferintegral {z ξ : ℂ} (hz0 : 0 < z.re) (_hz1 : z.re < 1)
    (hξ : ξ ∈ cayleyDiskDomain) :
    cayleyFracIter z ξ = rayDifferintegral 1 (z - 1) (thetaSeries cayleyIterMap ξ) 0 := by
  have hξb := cayleyDisk_subset hξ; let u : ℂ := cayleyConj ξ
  have hu : ‖u‖ < 1 := (norm_cayleyConj_lt_one_iff hξb).mpr hξ
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_le : ∀ k, r k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hcoeff_le : ∀ k, ‖u‖ ^ (k + 1) * r k ≤ ‖u‖ ^ k := fun k ↦
    (mul_le_of_le_one_right (by positivity) (hr_le k)).trans
      (by rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg u) k) hu.le)
  have hiter_sum : ∀ n : ℕ, cayleyIterMap^[n + 1] ξ =
      ∑' k : ℕ, u ^ (k + 1) * (r k : ℂ) ^ (n + 1) := fun n ↦ by
    let q : ℂ := u * (1 / 2 : ℂ) ^ (n + 1)
    have hq : ‖q‖ < 1 := by
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hu
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq; linarith
    have hLHS : cayleyIterMap^[n + 1] ξ = q / (1 - q) := by
      rw [cayleyIterMap_iterate hξb (n + 1)]
      simp only [q, u, cayleyConj, show (1 / 2 : ℂ) ^ (n + 1) = ((2 : ℂ) ^ (n + 1))⁻¹ by simp]
      field_simp [one_add_ne_zero hξb, iterate_denom_ne_zero hξb (n + 1), h1q,
        pow_ne_zero (n + 1) two_ne_zero]
    rw [hLHS, div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hq,
      ← (summable_geometric_of_norm_lt_one hq).tsum_mul_left]
    exact tsum_congr fun k ↦ by simp only [q, r]; push_cast; rw [mul_pow, pow_succ']; ring
  have htheta_eq : ∀ {t : ℝ}, 0 ≤ t → thetaSeries cayleyIterMap ξ (-(t : ℂ)) =
      ∑' k : ℕ, u ^ (k + 1) * (r k : ℂ) * Complex.exp (-(r k : ℂ) * (t : ℂ)) := fun {t} ht0 ↦ by
    let A : ℕ → ℕ → ℂ := fun k n ↦ u ^ (k + 1) * (r k : ℂ) *
      ((-(r k : ℂ) * (t : ℂ)) ^ n / (n.factorial : ℂ))
    have hsum_un : Summable (Function.uncurry A) := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hu).mul_of_nonneg
        (Real.summable_pow_div_factorial t) (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      fun p ↦ by
        dsimp [Function.uncurry, A]
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos p.1).le, Complex.norm_real, Real.norm_of_nonneg ht0,
          Complex.norm_natCast]
        have ht1 : (r p.1 * t) ^ p.2 ≤ t ^ p.2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (pow_nonneg ht0 _)
            (pow_le_one₀ (by positivity) (hr_le p.1))
        exact mul_le_mul (hcoeff_le p.1) (div_le_div_of_nonneg_right ht1 (by positivity))
          (by positivity) (by positivity)
    have hinner : ∀ n : ℕ, (∑' k : ℕ, u ^ (k + 1) * (r k : ℂ) ^ (n + 1)) * (-(t : ℂ)) ^ n /
        (n.factorial : ℂ) = ∑' k : ℕ, A k n := fun n ↦ by
      have hsk : Summable (fun k : ℕ ↦ u ^ (k + 1) * (r k : ℂ) ^ (n + 1)) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hu) fun k ↦ by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le]
          exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
            (hr_le k))).trans (by rw [pow_succ']; exact mul_le_of_le_one_left (by positivity) hu.le)
      rw [div_eq_mul_inv, mul_assoc, ← hsk.tsum_mul_right]
      exact tsum_congr fun k ↦ by dsimp [A]; rw [pow_succ (r k : ℂ) n, show -(r k : ℂ) * (t : ℂ) =
        (r k : ℂ) * (-(t : ℂ)) by ring, mul_pow]; ring
    calc thetaSeries cayleyIterMap ξ (-(t : ℂ))
        = ∑' n : ℕ, ∑' k : ℕ, A k n := by simp_rw [thetaSeries_def, hiter_sum, hinner]
      _ = ∑' k : ℕ, ∑' n : ℕ, A k n := hsum_un.tsum_comm
      _ = _ := tsum_congr fun k ↦ by
          dsimp [A]; simp_rw [tsum_mul_left, div_eq_mul_inv, mul_comm _ ((_ : ℕ) : ℂ)⁻¹,
            ← smul_eq_mul]; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  let G : ℕ → ℝ → ℂ := fun k t ↦
    u ^ (k + 1) * (r k : ℂ) * Complex.exp (-(r k : ℂ) * (t : ℂ)) * (t : ℂ) ^ (-z)
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Ioi 0)) := fun k ↦
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_cpow_mul_exp_neg_mul_Ioi
      (a := 1 - z) (r := r k) (by simp; linarith) (hr_pos k)) (u ^ (k + 1) * (r k : ℂ)))
      (fun t _ ↦ by dsimp [G]; rw [show (1 - z) - 1 = -z by ring]; ring) measurableSet_Ioi
  have hG_int_val : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), G k t =
      (u * (2 : ℂ) ^ (-z)) ^ (k + 1) * Complex.Gamma (1 - z) := fun k ↦ by
    have hcongr : ∫ t in Ioi (0 : ℝ), G k t = (u ^ (k + 1) * (r k : ℂ)) * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ ((1 - z) - 1) * Complex.exp (-((r k : ℂ) * (t : ℂ))) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp [G]; rw [show (1 - z) - 1 = -z by ring, neg_mul]; ring
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := 1 - z) (r := r k)
      (by simp; linarith) (hr_pos k), ← mul_assoc, mul_assoc (u ^ (k + 1)),
      half_pow_mul_inv_cpow z (k + 1), ← mul_pow]
  have hnorm_sum : Summable (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖G k t‖) := by
    let I₀ : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (-z.re) * Real.exp (-s)
    have hI₀ : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi
      fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.out.le _) (Real.exp_pos _).le
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioi
        fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hu).mul_right I₀)
    have hcongr : ∫ t in Ioi (0 : ℝ), ‖G k t‖ = (‖u‖ ^ (k + 1) * r k * (r k) ^ z.re) *
        ∫ t in Ioi (0 : ℝ), (r k * t) ^ (-z.re) * Real.exp (-(r k * t)) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_eq : t ^ (-z.re) * Real.exp (-r k * t) =
          (r k) ^ z.re * ((r k * t) ^ (-z.re) * Real.exp (-(r k * t))) := by
        rw [Real.mul_rpow (hr_pos k).le ht.out.le,
          show r k ^ z.re * (r k ^ (-z.re) * t ^ (-z.re) * Real.exp (-(r k * t))) =
            (r k ^ z.re * r k ^ (-z.re)) * t ^ (-z.re) * Real.exp (-(r k * t)) by ring,
          ← Real.rpow_add (hr_pos k), add_neg_cancel, Real.rpow_zero, one_mul, neg_mul]
      dsimp [G]; rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hr_pos k).le, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.neg_re, show Complex.exp (-(r k : ℂ) * (t : ℂ)) = (Real.exp (-r k * t) : ℂ) by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp],
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show ‖u‖ ^ (k + 1) * r k * Real.exp (-r k * t) * t ^ (-z.re) =
          ‖u‖ ^ (k + 1) * r k * (t ^ (-z.re) * Real.exp (-r k * t)) by ring, ht_eq]; ring
    rw [hcongr, setIntegral_Ioi_comp_mul_left (fun s ↦ s ^ (-z.re) * Real.exp (-s))
        (hr_pos k) 0, mul_zero, smul_eq_mul, show ‖u‖ ^ (k + 1) * r k * (r k) ^ z.re *
        ((r k)⁻¹ * I₀) = (‖u‖ ^ (k + 1) * (r k) ^ z.re) * I₀ by
      rw [← mul_assoc, mul_comm _ (r k)⁻¹, ← mul_assoc]; field_simp [(hr_pos k).ne']]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (hr_pos k).le (hr_le k) hz0.le)).trans
      (by rw [pow_succ']; exact mul_le_of_le_one_left (by positivity) hu.le)) hI₀
  have htsum_eq : ∀ t ∈ Ioi (0 : ℝ),
      thetaSeries cayleyIterMap ξ (-(t : ℂ)) * (t : ℂ) ^ (-z) = ∑' k : ℕ, G k t := fun t ht ↦ by
    rw [htheta_eq (show 0 ≤ t from ht.out.le)]
    have hsk : Summable (fun k : ℕ ↦
        u ^ (k + 1) * (r k : ℂ) * Complex.exp (-(r k : ℂ) * (t : ℂ))) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hu) fun k ↦ by
        have he1 : ‖Complex.exp (-(r k : ℂ) * (t : ℂ))‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff,
            show -(r k : ℂ) * (t : ℂ) = ((-r k * t : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos k).le) ht.out.le
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le]
        exact (mul_le_of_le_one_right (by positivity) he1).trans (hcoeff_le k)
    rw [← hsk.tsum_mul_right]
  rw [rayDifferintegral_def, rayIntegral_def]
  simp only [neg_sub, mul_one, zero_sub, sub_sub_cancel_left]
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq,
    ← integral_tsum_of_summable_integral_norm hG_int hnorm_sum]
  simp_rw [hG_int_val]
  have hq : ‖u * (2 : ℂ) ^ (-z)‖ < 1 := by
    rw [mul_comm]; exact mul_two_cpow_neg_norm_lt_one (mem_rightHalfPlane_iff.mpr hz0) hξ
  have hgs : Summable (fun k : ℕ ↦ (u * (2 : ℂ) ^ (-z)) ^ (k + 1)) :=
    (summable_geometric_of_norm_lt_one hq).comp_injective (add_left_injective 1)
  have hq_val : ∑' k : ℕ, (u * (2 : ℂ) ^ (-z)) ^ (k + 1) =
      (u * (2 : ℂ) ^ (-z)) / (1 - u * (2 : ℂ) ^ (-z)) := by
    simp_rw [pow_succ']
    rw [(summable_geometric_of_norm_lt_one hq).tsum_mul_left,
      tsum_geometric_of_norm_lt_one hq, div_eq_mul_inv]
  rw [hgs.tsum_mul_right, mul_comm _ (Complex.Gamma (1 - z)), ← mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)), one_mul, hq_val]
  have h1q : 1 - u * (2 : ℂ) ^ (-z) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; linarith
  simp only [cayleyFracIter_apply, u, cayleyConj, Complex.cpow_neg]
  field_simp [h1q, one_add_ne_zero hξb, Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero),
    cayleyFracIter_denom_ne_zero (mem_rightHalfPlane_iff.mpr hz0) hξ]

/-- On the restricted half-plane `cayleyDiskDomain = {Re(ξ) > -1 / 2}`, `cayleyIterMap`
satisfies `AttractingHolomorphicMap`, has `immediateBasin = cayleyDiskDomain`, and admits the
global fractional iteration `cayleyFracIter` satisfying the differintegral formula on
`0 < z.re < 1`. -/
theorem cntrc_global_exists :
    AttractingHolomorphicMap cayleyDiskDomain cayleyIterMap 0 ∧
      immediateBasin cayleyDiskDomain cayleyIterMap 0 = cayleyDiskDomain ∧
      IsGlobalFractionalIteration cayleyDiskDomain cayleyIterMap cayleyFracIter ∧
      ∀ z ∈ rightHalfPlane, z.re < 1 → ∀ ξ ∈ cayleyDiskDomain,
        cayleyFracIter z ξ = rayDifferintegral 1 (z - 1) (thetaSeries cayleyIterMap ξ) 0 :=
  ⟨attractingHolomorphicMap_cayleyDisk, immediateBasin_cayleyDisk,
    isGlobalFractionalIteration_cayleyFracIter, fun _ hz0 hz1 _ hξ ↦
      cayleyFracIter_eq_rayDifferintegral (mem_rightHalfPlane_iff.mp hz0) hz1 hξ⟩

/-- Explicit contraction counterexample on `cayleyDiskDomain`: at `ξ = -1 / 4` and
`z = 1 / 10 + i π / log 2`, `‖(-1 / 4 : ℂ) - 0‖ < ‖cayleyFracIter z (-1 / 4) - 0‖`. -/
theorem cntrc_refuted :
    (-1 / 4 : ℂ) ∈ immediateBasin cayleyDiskDomain cayleyIterMap 0 ∧
      ∃ z ∈ rightHalfPlane, z.re < 1 ∧
        ‖(-1 / 4 : ℂ) - 0‖ < ‖cayleyFracIter z (-1 / 4 : ℂ) - 0‖ := by
  refine ⟨by rw [immediateBasin_cayleyDisk, mem_cayleyDiskDomain_iff]; norm_num, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let z : ℂ := ⟨1 / 10, Real.pi / Real.log 2⟩
  refine ⟨z, by rw [mem_rightHalfPlane_iff]; norm_num [z], by norm_num [z], ?_⟩
  have h2z : (2 : ℂ) ^ z = -(((2 : ℝ) ^ (1 / 10 : ℝ) : ℝ) : ℂ) := by
    have harg : (Real.log 2 : ℂ) * z =
        (((1 / 10 : ℝ) * Real.log 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [← Complex.re_add_im z, show z.re = 1 / 10 from rfl,
        show z.im = Real.pi / Real.log 2 from rfl, mul_add, ← mul_assoc, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, mul_div_cancel₀ _ hlog2_pos.ne']
      push_cast; ring
    rw [Complex.cpow_def_of_ne_zero two_ne_zero,
      show Complex.log (2 : ℂ) = (Real.log 2 : ℂ) from (Complex.ofReal_log (by norm_num)).symm,
      harg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]; ring
  have hpow_gt : 1 < (2 : ℝ) ^ (1 / 10 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hpow_lt : (2 : ℝ) ^ (1 / 10 : ℝ) < 5 / 4 := by
    refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hden_pos : 0 < 3 * (2 : ℝ) ^ (1 / 10 : ℝ) - 1 := by linarith
  have hval : cayleyFracIter z (-1 / 4 : ℂ) = (((3 * (2 : ℝ) ^ (1 / 10 : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
    rw [cayleyFracIter_apply, h2z, show -(((2 : ℝ) ^ (1 / 10 : ℝ) : ℝ) : ℂ) * (1 + (-1 / 4 : ℂ)) -
      (-1 / 4 : ℂ) = -(((3 * (2 : ℝ) ^ (1 / 10 : ℝ) - 1 : ℝ) : ℂ) / 4) by push_cast; ring]
    have hne : ((3 * (2 : ℝ) ^ (1 / 10 : ℝ) - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    push_cast; field_simp [hne]
  rw [sub_zero, sub_zero, hval, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), show ‖(-1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  exact (one_div_lt_one_div_of_lt hden_pos (by linarith)).trans_eq (one_div _)

/-- Disproof of `lmaCNTRC`, even assuming `IsGlobalFractionalIteration` and the differintegral
representation on `0 < z.re < 1`. -/
theorem cntrc_thm_refuted :
    ¬ ∀ (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) (Φ : ℂ → ℂ → ℂ),
      AttractingHolomorphicMap G φ ξ₀ →
        IsGlobalFractionalIteration (immediateBasin G φ ξ₀) φ Φ →
        (∀ z ∈ rightHalfPlane, z.re < 1 → ∀ ξ ∈ immediateBasin G φ ξ₀,
          Φ z ξ = rayDifferintegral 1 (z - 1) (thetaSeries φ ξ) 0) →
        ∀ z ∈ rightHalfPlane, ∀ ξ ∈ immediateBasin G φ ξ₀, ‖Φ z ξ - ξ₀‖ ≤ ‖ξ - ξ₀‖ := by
  intro h
  rcases cntrc_global_exists with ⟨hatt, himm, hglob, hdiff⟩
  rcases cntrc_refuted with ⟨hmem, z, hz, _, hlt⟩
  rw [← himm] at hglob
  have hle := h cayleyDiskDomain cayleyIterMap 0 cayleyFracIter hatt hglob
    (fun w hw hw1 ξ hξ ↦ hdiff w hw hw1 ξ (himm ▸ hξ)) z hz (-1 / 4 : ℂ) hmem
  linarith

/-! ### 5. Refutation of `thmINJ` & Lemma 5.1 at `ξ = ξ₀`, plus local Koenigs repair -/

/-- Both `thmINJ` and Lemma 5.1 fail at the fixed point `ξ = 0` on `(cayleyDiskDomain,
cayleyIterMap, cayleyFracIter)`: `cayleyFracIter z 0 = 0` for all `z`, so it is neither
injective on the period strip nor has nonvanishing `z`-derivative. -/
theorem inj_and_lemma51_refuted_at_fixedPt :
    (0 : ℂ) ∈ immediateBasin cayleyDiskDomain cayleyIterMap 0 ∧
      (∀ z : ℂ, cayleyFracIter z 0 = 0) ∧
      ¬ InjOn (fun z : ℂ ↦ cayleyFracIter z 0) {z ∈ rightHalfPlane |
        0 ≤ z.im ∧ z.im < 2 * Real.pi / |Real.log ‖deriv cayleyIterMap 0‖|} ∧
      deriv (fun z : ℂ ↦ cayleyFracIter z 0) 1 = 0 := by
  have hd0 : deriv cayleyIterMap 0 = 1 / 2 := by
    rw [(hasDerivAt_cayleyIterMap (cayleyDisk_subset (by simp; norm_num))).deriv]; norm_num
  have hsp : 0 < 2 * Real.pi / |Real.log ‖deriv cayleyIterMap 0‖| := by
    rw [hd0, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    exact div_pos (by positivity) (abs_pos.mpr (Real.log_ne_zero.mpr (by norm_num)))
  refine ⟨by rw [immediateBasin_cayleyDisk, mem_cayleyDiskDomain_iff]; norm_num,
    fun _ ↦ by simp, fun h ↦ (by norm_num : (1 : ℂ) ≠ 2)
      (h ⟨by simp, by simp [hsp]⟩ ⟨by simp, by simp [hsp]⟩ (by simp)), by simp⟩

/-- Disproof of the literal universal statements of `thmINJ` and Lemma 5.1 under
`AttractingHolomorphicMap ∧ IsGlobalFractionalIteration` and the differintegral representation on
`0 < z.re < 1`. -/
theorem inj_thm_refuted :
    (¬ ∀ (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) (Φ : ℂ → ℂ → ℂ),
        AttractingHolomorphicMap G φ ξ₀ →
          IsGlobalFractionalIteration (immediateBasin G φ ξ₀) φ Φ →
          (∀ z ∈ rightHalfPlane, z.re < 1 → ∀ ξ ∈ immediateBasin G φ ξ₀,
            Φ z ξ = rayDifferintegral 1 (z - 1) (thetaSeries φ ξ) 0) →
          ∀ ξ ∈ immediateBasin G φ ξ₀, InjOn (fun z ↦ Φ z ξ)
            {z ∈ rightHalfPlane | 0 ≤ z.im ∧ z.im < 2 * Real.pi / |Real.log ‖deriv φ ξ₀‖|}) ∧
      (¬ ∀ (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) (Φ : ℂ → ℂ → ℂ),
        AttractingHolomorphicMap G φ ξ₀ →
          IsGlobalFractionalIteration (immediateBasin G φ ξ₀) φ Φ →
          (∀ z ∈ rightHalfPlane, z.re < 1 → ∀ ξ ∈ immediateBasin G φ ξ₀,
            Φ z ξ = rayDifferintegral 1 (z - 1) (thetaSeries φ ξ) 0) →
          ∀ ξ ∈ immediateBasin G φ ξ₀, ∀ z ∈ rightHalfPlane, deriv (fun w ↦ Φ w ξ) z ≠ 0) := by
  rcases cntrc_global_exists with ⟨hatt, himm, hglob, hdiff⟩
  rcases inj_and_lemma51_refuted_at_fixedPt with ⟨h0m, _, hnot_inj, hd0⟩
  rw [← himm] at hglob
  have hd : ∀ w ∈ rightHalfPlane, w.re < 1 → ∀ ξ ∈ immediateBasin cayleyDiskDomain
      cayleyIterMap 0,
      cayleyFracIter w ξ = rayDifferintegral 1 (w - 1) (thetaSeries cayleyIterMap ξ) 0 :=
    fun w hw hw1 ξ hξ ↦ hdiff w hw hw1 ξ (himm ▸ hξ)
  exact ⟨fun h ↦ hnot_inj (h _ _ _ _ hatt hglob hd 0 h0m),
    fun h ↦ (h _ _ _ _ hatt hglob hd 0 h0m 1 (by simp)) hd0⟩

/-- Local repair of `thmINJ` and Lemma 5.1 via Koenigs linearization: for any analytic
map `φ` with fixed point `ξ₀` and positive real multiplier `0 < φ'(ξ₀) < 1`, on a punctured
Koenigs disc `B(ξ₀, r) \ {ξ₀}` the local Koenigs fractional iterate
`ψ ((deriv φ ξ₀) ^ z * koenigsCoord φ ξ₀ ξ)` satisfies the fractional iteration axioms, is
injective in `z` on the strip `{z ∈ rightHalfPlane | 0 ≤ z.im < 2π / |log ‖φ'(ξ₀)‖|}`, and has
nonvanishing `z`-derivative on `rightHalfPlane`. -/
theorem koenigs_local_inj_and_deriv_ne_zero {φ : ℂ → ℂ} {ξ₀ : ℂ}
    (hφ : AnalyticAt ℂ φ ξ₀) (hfix : φ ξ₀ = ξ₀)
    (hre_pos : 0 < (deriv φ ξ₀).re) (hre_lt : (deriv φ ξ₀).re < 1)
    (him : (deriv φ ξ₀).im = 0) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ), 0 < r ∧
      (let Φ : ℂ → ℂ → ℂ := fun z ξ ↦ ψ ((deriv φ ξ₀) ^ z * Dynamics.koenigsCoord φ ξ₀ ξ)
      (∀ ξ ∈ ball ξ₀ r, DifferentiableOn ℂ (fun z ↦ Φ z ξ) rightHalfPlane) ∧
      (∀ ξ ∈ ball ξ₀ r, Φ 1 ξ = φ ξ) ∧
      (∀ z₁ ∈ rightHalfPlane, ∀ z₂ ∈ rightHalfPlane, ∀ ξ ∈ ball ξ₀ r,
        Φ (z₁ + z₂) ξ = Φ z₁ (Φ z₂ ξ)) ∧
      (∀ ξ ∈ ball ξ₀ r \ {ξ₀}, InjOn (fun z ↦ Φ z ξ)
        {z ∈ rightHalfPlane | 0 ≤ z.im ∧ z.im < 2 * Real.pi / |Real.log ‖deriv φ ξ₀‖|}) ∧
      (∀ ξ ∈ ball ξ₀ r \ {ξ₀}, ∀ z ∈ rightHalfPlane, deriv (fun u ↦ Φ u ξ) z ≠ 0)) := by
  have hl_eq : deriv φ ξ₀ = ((deriv φ ξ₀).re : ℂ) := Complex.ext rfl him
  have hnorm_eq : ‖deriv φ ξ₀‖ = (deriv φ ξ₀).re := by
    rw [hl_eq, Complex.norm_real, Real.norm_of_nonneg hre_pos.le, Complex.ofReal_re]
  have hl_ne : deriv φ ξ₀ ≠ 0 := by rw [hl_eq]; exact Complex.ofReal_ne_zero.mpr hre_pos.ne'
  have hnorm0 : 0 < ‖deriv φ ξ₀‖ := by linarith
  have hnorm1 : ‖deriv φ ξ₀‖ < 1 := by linarith
  obtain ⟨Θ, hΘ_coe, hz₀_src, h0_tgt, _, hψ_tgt, _, hψ_deriv, hconj_ev⟩ :=
    (isKoenigsLinearizer_koenigsCoord hφ hfix hnorm0 hnorm1).exists_openPartialHomeomorph_symm
      hφ.continuousAt hfix
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (show {u : ℂ | u ∈ Θ.target ∧
      deriv Θ.symm u ≠ 0 ∧ φ (Θ.symm u) = Θ.symm (deriv φ ξ₀ * u)} ∈ 𝓝 (0 : ℂ) by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt,
      (hψ_tgt 0 h0_tgt).deriv.continuousAt.eventually_ne (by rw [hψ_deriv]; exact one_ne_zero),
      hconj_ev] with u hu hd hcu; exact ⟨hu, hd, hcu.2.2⟩)
  have ht : Tendsto (koenigsCoord φ ξ₀) (𝓝 ξ₀) (𝓝 0) := by
    simpa [koenigsCoord_self (show IsFixedPt φ ξ₀ from hfix)] using
      (analyticAt_koenigsCoord hφ hfix hnorm0 hnorm1).continuousAt.tendsto
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and
    (Θ.open_source.mem_nhds hz₀_src) (ht (ball_mem_nhds 0 hr₀)) :
      {ξ : ℂ | ξ ∈ Θ.source ∧ koenigsCoord φ ξ₀ ξ ∈ ball (0 : ℂ) r₀} ∈ 𝓝 ξ₀)
  have hpow_mem : ∀ z ∈ rightHalfPlane, ∀ ξ ∈ ball ξ₀ r,
      (deriv φ ξ₀) ^ z * koenigsCoord φ ξ₀ ξ ∈ ball (0 : ℂ) r₀ := fun z hz ξ hξ ↦ by
    have hp : ‖(deriv φ ξ₀) ^ z‖ < 1 := by
      rw [hl_eq, Complex.norm_cpow_eq_rpow_re_of_pos hre_pos, ← hnorm_eq]
      exact Real.rpow_lt_one hnorm0.le hnorm1 (mem_rightHalfPlane_iff.mp hz)
    have hw := (hr_sub hξ).2; rw [mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hp.le).trans_lt hw
  have hK_ne : ∀ ξ ∈ ball ξ₀ r \ {ξ₀}, koenigsCoord φ ξ₀ ξ ≠ 0 := fun ξ hξ hw0 ↦
    hξ.2 (Θ.injOn (hr_sub hξ.1).1 hz₀_src (by
      rw [hΘ_coe, hw0, koenigsCoord_self (show IsFixedPt φ ξ₀ from hfix)]))
  refine ⟨r, Θ.symm, hr, fun ξ hξ z hz ↦ ((hψ_tgt _ (hr₀_sub (hpow_mem z hz ξ hξ)).1
      ).differentiableAt.comp z ((((hasDerivAt_id z).const_cpow
        (Or.inl hl_ne)).differentiableAt).mul_const _)).differentiableWithinAt,
    fun ξ hξ ↦ ?_, fun z₁ hz₁ z₂ hz₂ ξ hξ ↦ ?_, fun ξ hξ z₁ hz₁ z₂ hz₂ heq ↦ ?_,
    fun ξ hξ z hz ↦ ?_⟩
  · dsimp only; rw [Complex.cpow_one, ← (hr₀_sub (hr_sub hξ).2).2.2,
      show Θ.symm (koenigsCoord φ ξ₀ ξ) = ξ by rw [← hΘ_coe]; exact Θ.left_inv (hr_sub hξ).1]
  · dsimp only; rw [show koenigsCoord φ ξ₀ (Θ.symm ((deriv φ ξ₀) ^ z₂ * koenigsCoord φ ξ₀ ξ)) =
      (deriv φ ξ₀) ^ z₂ * koenigsCoord φ ξ₀ ξ by
        rw [← hΘ_coe]; exact Θ.right_inv (by rw [hΘ_coe]; exact (hr₀_sub (hpow_mem z₂ hz₂ ξ hξ)).1),
      ← mul_assoc, ← Complex.cpow_add _ _ hl_ne]
  · have hcpow_eq := mul_right_cancel₀ (hK_ne ξ hξ) (Θ.symm.injOn
      (hr₀_sub (hpow_mem z₁ hz₁.1 ξ hξ.1)).1 (hr₀_sub (hpow_mem z₂ hz₂.1 ξ hξ.1)).1 heq)
    have hlog_eq : Complex.log (deriv φ ξ₀) = (Real.log ‖deriv φ ξ₀‖ : ℂ) := by
      rw [hnorm_eq, hl_eq]; exact (Complex.ofReal_log hre_pos.le).symm
    rw [Complex.cpow_def_of_ne_zero hl_ne, Complex.cpow_def_of_ne_zero hl_ne,
      Complex.exp_eq_exp_iff_exists_int, hlog_eq] at hcpow_eq
    obtain ⟨k, hk⟩ := hcpow_eq
    have hlog_ne : Real.log ‖deriv φ ξ₀‖ ≠ 0 := (Real.log_neg hnorm0 hnorm1).ne
    have hre : Real.log ‖deriv φ ξ₀‖ * z₁.re = Real.log ‖deriv φ ξ₀‖ * z₂.re := by
      simpa using congrArg Complex.re hk
    have him : Real.log ‖deriv φ ξ₀‖ * z₁.im =
        Real.log ‖deriv φ ξ₀‖ * z₂.im + (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have hk0 : k = 0 := by
      have him_b : |z₁.im - z₂.im| < 2 * Real.pi / |Real.log ‖deriv φ ξ₀‖| := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2]
      have hk_abs : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
        conv_lhs => rw [← abs_of_pos Real.two_pi_pos]
        rw [← abs_mul, show (k : ℝ) * (2 * Real.pi) = Real.log ‖deriv φ ξ₀‖ * (z₁.im - z₂.im) by
          linarith, abs_mul]
        exact (mul_lt_mul_of_pos_left him_b (abs_pos.mpr hlog_ne)).trans_eq
          (mul_div_cancel₀ _ (abs_ne_zero.mpr hlog_ne))
      rcases abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1) :
        |k| < 1) with ⟨_, _⟩; omega
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him
    exact Complex.ext (mul_left_cancel₀ hlog_ne hre) (mul_left_cancel₀ hlog_ne him)
  · have hmem := hpow_mem z hz ξ hξ.1
    have hpow_d : HasDerivAt (fun w : ℂ ↦ (deriv φ ξ₀) ^ w * koenigsCoord φ ξ₀ ξ)
        ((deriv φ ξ₀) ^ z * Complex.log (deriv φ ξ₀) * koenigsCoord φ ξ₀ ξ) z := by
      simpa using (((hasDerivAt_id z).const_cpow (Or.inl hl_ne)).mul_const _)
    have hlog_ne : Complex.log (deriv φ ξ₀) ≠ 0 := by
      rw [hl_eq, ← Complex.ofReal_log hre_pos.le]
      exact Complex.ofReal_ne_zero.mpr (Real.log_neg hre_pos hre_lt).ne
    change deriv (Θ.symm ∘ fun w ↦ (deriv φ ξ₀) ^ w * koenigsCoord φ ξ₀ ξ) z ≠ 0
    rw [((hψ_tgt _ (hr₀_sub hmem).1).differentiableAt.hasDerivAt.comp z hpow_d).deriv]
    exact mul_ne_zero (hr₀_sub hmem).2.1 (mul_ne_zero (mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hl_ne)) hlog_ne) (hK_ne ξ hξ))

end Papers.arxiv_2106_03935
