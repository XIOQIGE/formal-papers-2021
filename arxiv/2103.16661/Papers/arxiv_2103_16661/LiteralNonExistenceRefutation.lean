module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16661.LiteralRefutationODE

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PlanarSaddleManifold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Literal Theorem 1(ii) Disproof at `(η, μ, ν) = (3 / 4, 1, 1 / 100)`

Case 1 disproof of literal Theorem 1(ii) under `(1.14)` (`IsLiteralStrictlyCausal`) at
`(η, μ, ν) = (3 / 4, 1, 1 / 100)` (`arXiv:2103.16661`): saddle separatrix from
`(vMinus qt, wEq (vMinus qt))`, forward trapping in the wedge (`qt ≤ 0.999`) and box + Lyapunov
decay (`qt > 0.999`), and `C¹` dissipation profiles for all `qt ∈ (3 / 4, 1)`, all
`IsStandingLaxShock2`, and all `IsLaxShock4` (`theorem1_part_ii_literal_disproof`).

## Source correspondence

`TWRFD_v270321.tex` (§1 `(1.14)` L180–182, §2–§3 L244–673).
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Set Topology

/-! ### 1. Calculus and Boundary-Crossing Helpers -/

section Helpers

private lemma hasFDerivAt_quot_lin {f g L1 L2 D : ℝ × ℝ → ℝ} {K1 K2 : (ℝ × ℝ) →L[ℝ] ℝ}
    {p₀ : ℝ × ℝ} (hf : DifferentiableAt ℝ f p₀) (hg : DifferentiableAt ℝ g p₀)
    (hD : DifferentiableAt ℝ D p₀) (hD0 : D p₀ ≠ 0) (hL10 : L1 p₀ = 0) (hL20 : L2 p₀ = 0)
    (hL1 : HasFDerivAt L1 K1 p₀) (hL2 : HasFDerivAt L2 K2 p₀) :
    HasFDerivAt (fun p ↦ (f p * L1 p + g p * L2 p) / D p)
      ((f p₀ / D p₀) • K1 + (g p₀ / D p₀) • K2) p₀ := by
  have hfD : DifferentiableAt ℝ (fun p ↦ f p / D p) p₀ := by fun_prop (disch := exact hD0)
  have hgD : DifferentiableAt ℝ (fun p ↦ g p / D p) p₀ := by fun_prop (disch := exact hD0)
  have h1 : HasFDerivAt (fun p ↦ f p / D p * L1 p) ((f p₀ / D p₀) • K1) p₀ := by
    simpa only [hL10, zero_smul, add_zero] using hfD.hasFDerivAt.fun_mul hL1
  have h2 : HasFDerivAt (fun p ↦ g p / D p * L2 p) ((g p₀ / D p₀) • K2) p₀ := by
    simpa only [hL20, zero_smul, add_zero] using hgD.hasFDerivAt.fun_mul hL2
  exact (h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by ring)

private lemma locallyLipschitzOn_neg_literalX (q0 : ℝ) :
    LocallyLipschitzOn univ (-literalX q0) := fun z _ ↦ by
  obtain ⟨K, U, hU, hK⟩ := (contDiff_literalX q0).neg.contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

private lemma wEq_gt_45_100 {v : ℝ} (hv : (34 / 100 : ℝ) ≤ v) : (45 / 100 : ℝ) < wEq v := by
  rw [wEq_def]; nlinarith

private lemma thirtySeven_lt_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (37 / 100 : ℝ) < vMinus qt := by
  have h1 : (37 / 100 : ℝ) ^ 2 < ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (37 / 100 : ℝ) < (Real.sqrt 2)⁻¹ := by
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  exact h2.trans (inv_sqrt_two_lt_vMinus hqt)

private lemma eventually_gt_nhdsGT_of_ge_of_deriv_pos {f : ℝ → ℝ} {t d a : ℝ}
    (hf : HasDerivWithinAt f d (Ici t) t) (ha : a ≤ f t) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] t, a < f s := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · have hs := ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono t fun _ (h : _ ∈ Ioi t) ↦ ⟨h.le, h.ne'⟩)).eventually (Ioi_mem_nhds hd)
    filter_upwards [hs, self_mem_nhdsWithin] with s h hs'
    rwa [slope_def_field, lt_div_iff₀ (sub_pos.mpr hs'), zero_mul, sub_pos] at h
  · exact (hf.continuousWithinAt.mono Ioi_subset_Ici_self).eventually (Ioi_mem_nhds hlt)

private lemma eventually_lt_nhdsGT_of_le_of_deriv_neg {f : ℝ → ℝ} {t d b : ℝ}
    (hf : HasDerivWithinAt f d (Ici t) t) (hb : f t ≤ b) (hd : d < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < b := by
  simpa using eventually_gt_nhdsGT_of_ge_of_deriv_pos hf.neg (neg_le_neg hb) (neg_pos.mpr hd)

private lemma eventually_gt_nhdsLT_of_ge_of_deriv_neg {f : ℝ → ℝ} {t d a : ℝ}
    (hf : HasDerivWithinAt f d (Iic t) t) (ha : a ≤ f t) (hd : d < 0) :
    ∀ᶠ s in 𝓝[<] t, a < f s := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · have hs := ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono t fun _ (h : _ ∈ Iio t) ↦ ⟨h.le, h.ne⟩)).eventually (Iio_mem_nhds hd)
    filter_upwards [hs, self_mem_nhdsWithin] with s h hst
    rwa [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hst), zero_mul, sub_pos] at h
  · exact (hf.continuousWithinAt.mono fun _ (h : _ ∈ Iio t) ↦ h.le).eventually (Ioi_mem_nhds hlt)

private lemma exists_first_nonpos {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hga : 0 < g a) (hgb : g b ≤ 0) :
    ∃ t ∈ Ioc a b, g t ≤ 0 ∧ ∀ s ∈ Ico a t, 0 < g s := by
  let B : Set ℝ := {r ∈ Icc a b | g r ≤ 0}
  have ht : sInf B ∈ B := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
    ⟨b, ⟨hab, le_rfl⟩, hgb⟩ ⟨a, fun _ h ↦ h.1.1⟩
  refine ⟨sInf B, ⟨lt_of_le_of_ne ht.1.1 fun h ↦ by linarith [h ▸ ht.2], ht.1.2⟩, ht.2,
    fun s hs ↦ ?_⟩
  by_contra hle; exact (not_le_of_gt hs.2)
    (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, not_lt.mp hle⟩)

private lemma exists_last_nonpos {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ t ∈ Ico a b, g t = 0 ∧ ∀ s ∈ Ioc t b, 0 < g s := by
  obtain ⟨u, hu, hle, hpos⟩ := exists_first_nonpos (sub_nonneg.mpr hab)
    (hcont.comp (by fun_prop : ContinuousOn (fun x ↦ b - x) _)
      fun _ (hx : _ ∈ Icc 0 (b - a)) ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by simpa using hgb) (by simpa using hga)
  have hlt : b - u < b := by linarith [hu.1]
  have hpos' : ∀ s ∈ Ioc (b - u) b, 0 < g s := fun s hs ↦ by
    simpa using hpos (b - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have hge : 0 ≤ g (b - u) := by
    have : (𝓝[Ioc (b - u) b] (b - u)).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto ((hcont (b - u) ⟨by linarith [hu.2], hlt.le⟩).mono_left
      (nhdsWithin_mono _ fun _ (h : _ ∈ Ioc (b - u) b) ↦ ⟨by linarith [hu.2, h.1], h.2⟩))
      (eventually_nhdsWithin_of_forall fun _ h ↦ (hpos' _ h).le)
  exact ⟨b - u, ⟨by linarith [hu.2], hlt⟩, le_antisymm hle hge, hpos'⟩

private def wedgeStrip (qt a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ wEq p.1 ≤ p.2 ∧ p.2 ≤ wUpper qt p.1}

private lemma isClosed_wedgeStrip (qt a b : ℝ) : IsClosed (wedgeStrip qt a b) := by
  have heq : wedgeStrip qt a b = {p : ℝ × ℝ | p.1 ∈ Icc a b} ∩
      {p | 0 ≤ p.2 - wEq p.1} ∩ {p | 0 ≤ wUpper qt p.1 - p.2} := by
    ext p; simp [wedgeStrip, sub_nonneg, and_assoc]
  have h1 : Continuous fun p : ℝ × ℝ ↦ p.2 - wEq p.1 := by simp only [funext wEq_def]; fun_prop
  have h2 : Continuous fun p : ℝ × ℝ ↦ wUpper qt p.1 - p.2 := by
    simp only [funext (wUpper_def qt)]; fun_prop
  rw [heq]; exact ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_Ici.preimage h1)).inter (isClosed_Ici.preimage h2)

private lemma isCompact_wedgeStrip {qt a b : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    (hb : b ≤ vMinus qt) : IsCompact (wedgeStrip qt a b) := by
  refine (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ))
    (b := wEq (vMinus qt)))).of_isClosed_subset (isClosed_wedgeStrip qt a b)
    fun p hp ↦ ⟨hp.1, (wEq_pos p.1).le.trans hp.2.1, hp.2.2.trans ?_⟩
  rw [← wUpper_at_vMinus qt, wUpper_def, wUpper_def]
  linarith [mul_le_mul_of_nonneg_left (hp.1.2.trans hb) (upperSlope_pos hqt).le]

end Helpers

/-! ### 2. Saddle Linearization and Backward Separatrix at `(vMinus qt, wEq (vMinus qt))` -/

section BackwardSeparatrix

private lemma hasDerivAt_shockS {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    HasDerivAt (shockS ((Real.sqrt qt)⁻¹))
      (4 * (1 - 2 * vMinus qt ^ 2) / (uVel (vMinus qt) * (4 * vMinus qt ^ 2 + 1)))
      (vMinus qt) := by
  let q0 := (Real.sqrt qt)⁻¹; let vm := vMinus qt; let um := uVel vm
  have hq0_eq : q0 * (4 * vm ^ 2 + 1) = 4 * um * vm := by
    have := shockS_vMinus hqt; rw [shockS_def] at this; linarith
  have hu2 : um ^ 2 = 1 + vm ^ 2 := uVel_sq vm; have hu_pos : 0 < um := uVel_pos vm
  have hd : HasDerivAt (shockS q0) (4 * ((vm / um) * vm + um * 1) - q0 * (4 * (2 * vm))) vm :=
    (((((hasDerivAt_uVel vm).const_mul 4).fun_mul (hasDerivAt_id' vm)).fun_sub
      ((((hasDerivAt_pow 2 vm).const_mul 4).add_const 1).const_mul q0)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ shockS_def q0 v)).congr_deriv (by ring)
  refine hd.congr_deriv (eq_div_of_mul_eq (by positivity) ?_)
  have hid : (4 * ((vm / um) * vm + um * 1) - q0 * (4 * (2 * vm))) * (um * (4 * vm ^ 2 + 1)) =
      4 * (vm ^ 2 + um ^ 2) * (4 * vm ^ 2 + 1) - 8 * (q0 * (4 * vm ^ 2 + 1)) * um * vm := by
    field_simp [hu_pos.ne']; ring
  rw [hid, hq0_eq]; change _ = 4 * (1 - 2 * vm ^ 2); linear_combination (4 - 16 * vm ^ 2) * hu2

private lemma hasFDerivAt_literalX_at_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    let q0 := (Real.sqrt qt)⁻¹; let vm := vMinus qt; let wm := wEq vm
    let a := 4 * vm * (2 * vm ^ 2 - 1)
    let b := (1 + vm ^ 2) * (2 * vm ^ 2 - 1) / (100 * (4 * vm ^ 2 + 1))
    let c := (16 / 3 : ℝ) * vm ^ 2 * (4 * vm ^ 2 + 1)
    let d := -(4 / 3 : ℝ) * vm * ((298 / 100 : ℝ) * vm ^ 2 + 301 / 100)
    HasFDerivAt (literalX q0)
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) (vm, wm) := by
  intro q0 vm wm a b c d; let p₀ : ℝ × ℝ := (vm, wm)
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fstL p₀ := hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) sndL p₀ := hasFDerivAt_snd
  have hu_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ uVel p.1) p₀ :=
    ((contDiff_uVel.comp contDiff_fst).differentiable one_ne_zero) p₀
  have hdW : HasFDerivAt (fun p : ℝ × ℝ ↦ deltaW p.1 p.2)
      (sndL - ((8 / 3 : ℝ) * vm) • fstL) p₀ :=
    ((hf2.fun_sub ((hasDerivAt_wEq vm).comp_hasFDerivAt p₀ hf1)).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ deltaW_def p.1 p.2)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp)
  have hS_d : HasFDerivAt (fun p : ℝ × ℝ ↦ shockS q0 p.1)
      ((4 * (1 - 2 * vm ^ 2) / (uVel vm * (4 * vm ^ 2 + 1))) • fstL) p₀ :=
    ((hasDerivAt_shockS hqt).comp_hasFDerivAt p₀ hf1).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by dsimp [vm])
  have hdw0 : deltaW p₀.1 p₀.2 = 0 := by dsimp [p₀, wm]; rw [deltaW_def, sub_self]
  have hS0 : shockS q0 p₀.1 = 0 := shockS_vMinus hqt
  have hu_ne := (uVel_pos vm).ne'; have hden1 : 100 * (4 * vm ^ 2 + 1) ≠ 0 := by positivity
  have hden2 : 4 * vm ^ 2 + 1 ≠ 0 := by positivity
  have mk_d {h f g D : ℝ × ℝ → ℝ} {k1 k2 : ℝ} (hf : DifferentiableAt ℝ f p₀)
      (hg : DifferentiableAt ℝ g p₀) (hD : DifferentiableAt ℝ D p₀) (hD0 : D p₀ ≠ 0)
      (heq : h = fun p ↦ (f p * deltaW p.1 p.2 + g p * shockS q0 p.1) / D p)
      (hk1 : (f p₀ / D p₀) * (-((8 / 3 : ℝ) * vm)) +
        (g p₀ / D p₀) * (4 * (1 - 2 * vm ^ 2) / (uVel vm * (4 * vm ^ 2 + 1))) = k1)
      (hk2 : f p₀ / D p₀ = k2) : HasFDerivAt h (k1 • fstL + k2 • sndL) p₀ := by
    rw [heq]; refine (hasFDerivAt_quot_lin hf hg hD hD0 hdw0 hS0 hdW hS_d).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    dsimp [fstL, sndL]; simp [smul_eq_mul]; linear_combination z.1 * hk1 + z.2 * hk2
  rw [show literalX q0 = fun p ↦ (literalX1 q0 p.1 p.2, literalX2 q0 p.1 p.2)
    from funext (literalX_def q0)]
  refine (mk_d (f := fun p ↦ (1 + p.1 ^ 2) * (2 * p.1 ^ 2 - 1))
    (g := fun p ↦ -(uVel p.1 * p.2 * p.1 * (1202 * p.1 ^ 2 + 302)))
    (D := fun p ↦ 100 * (4 * p.1 ^ 2 + 1)) (by fun_prop)
    ((((hu_diff.mul differentiableAt_snd).mul differentiableAt_fst).mul (by fun_prop)).neg)
    (by fun_prop) hden1 (funext fun p ↦ eq_div_of_mul_eq (by positivity) (by
      rw [mul_comm, literalX1_eq_factor]
      rw [show uVel p.1 * (deltaW p.1 p.2 * uVel p.1 * (2 * p.1 ^ 2 - 1) -
        p.2 * p.1 * (1202 * p.1 ^ 2 + 302) * shockS q0 p.1) = uVel p.1 ^ 2 * (2 * p.1 ^ 2 - 1) *
        deltaW p.1 p.2 - uVel p.1 * p.2 * p.1 * (1202 * p.1 ^ 2 + 302) * shockS q0 p.1 by ring,
        uVel_sq]; ring))
    (by dsimp [p₀, a, wm]; rw [wEq_def]; field_simp [hden1, hden2, hu_ne]; ring)
    (by dsimp [p₀, b])).prodMk
    (mk_d (f := fun p ↦ -4 * p.2 * (p.1 * ((298 / 100 : ℝ) * p.1 ^ 2 + 301 / 100)))
    (g := fun p ↦ -4 * p.2 * ((302 / 100 : ℝ) * uVel p.1 * p.1 ^ 2 * p.2))
    (D := fun p ↦ 4 * p.1 ^ 2 + 1) (by fun_prop)
    ((differentiableAt_snd.const_mul (-4)).mul
      (((hu_diff.const_mul (302 / 100)).mul (by fun_prop)).mul differentiableAt_snd))
    (by fun_prop) hden2 (funext fun p ↦ eq_div_of_mul_eq (by positivity) (by
      rw [mul_comm, literalX2_eq_factor]; ring))
    (by dsimp [p₀, c, wm]; rw [wEq_def]; field_simp [hden2, hu_ne]; ring)
    (by dsimp [p₀, d, wm]; rw [wEq_def]; field_simp [hden2]))

private lemma exists_saddle_slope {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    let vm := vMinus qt; let a := 4 * vm * (2 * vm ^ 2 - 1)
    let b := (1 + vm ^ 2) * (2 * vm ^ 2 - 1) / (100 * (4 * vm ^ 2 + 1))
    let c := (16 / 3 : ℝ) * vm ^ 2 * (4 * vm ^ 2 + 1)
    let d := -(4 / 3 : ℝ) * vm * ((298 / 100 : ℝ) * vm ^ 2 + 301 / 100)
    ∃ m ∈ Ioo (upperSlope qt) ((8 / 3 : ℝ) * vm),
      b * m ^ 2 + (a - d) * m - c = 0 ∧ 0 < a + b * m ∧ (d - b * m) / (a + b * m) < 0 := by
  intro vm a b c d; have hvm := vMinus_pos hqt
  have hvm2 : (1 / 2 : ℝ) < vm ^ 2 := by dsimp [vm]; rw [vMinus_sq hqt]; exact half_lt_vMinusSq hqt
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have hb_pos : 0 < b := div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  have hd_neg : d < 0 := by dsimp [d]; nlinarith [sq_nonneg vm]
  let Q : ℝ → ℝ := fun m ↦ b * m ^ 2 + (a - d) * m - c
  have hQ_hi : 0 < Q ((8 / 3 : ℝ) * vm) := by
    have hid : Q ((8 / 3 : ℝ) * vm) = b * ((8 / 3 : ℝ) * vm) ^ 2 +
        (16 / 3 : ℝ) * (298 / 300 : ℝ) * vm ^ 2 * (2 * vm ^ 2 - 1) := by dsimp [Q, a, c, d]; ring
    have : 0 < b * ((8 / 3 : ℝ) * vm) ^ 2 := by positivity
    nlinarith [sq_pos_of_pos hvm]
  have hQ_lo : Q (upperSlope qt) < 0 := by
    let q0 := (Real.sqrt qt)⁻¹; let sl := upperSlope qt
    let F : ℝ → ℝ := fun v ↦ literalX2 q0 v (wUpper qt v) - sl * literalX1 q0 v (wUpper qt v)
    have hLX := hasFDerivAt_literalX_at_vMinus hqt
    dsimp only at hLX; rw [← wUpper_at_vMinus qt] at hLX
    have hcomp : HasDerivAt (fun v ↦ literalX q0 (v, wUpper qt v)) (a + b * sl, c + d * sl) vm :=
      (hLX.comp vm ((hasFDerivAt_id vm).prodMk
        (hasDerivAt_wUpper qt vm).hasFDerivAt)).hasDerivAt.congr_deriv
        (Prod.ext (by simp [sl]; ring) (by simp [sl]; ring))
    have hF_d : HasDerivAt F (-Q sl) vm :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt vm hcomp).fun_sub
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt vm hcomp).const_mul
          sl)).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp [F, literalX_def])
        |>.congr_deriv (by dsimp [Q]; ring)
    have hF0 : F vm = 0 := by
      have h0 := literalX_vMinus hqt; rw [literalX_def] at h0; dsimp only at h0
      obtain ⟨h0x, h0y⟩ := Prod.ext_iff.mp h0
      simp only [Prod.fst_zero, Prod.snd_zero] at h0x h0y
      dsimp only [F, q0, vm]; rw [wUpper_at_vMinus qt, h0x, h0y]; ring
    have hslope_lim : Tendsto (fun v ↦ F v / (v - vm)) (𝓝[<] vm) (𝓝 (-Q sl)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hF_d).mono_left
        (nhdsWithin_mono vm fun _ (hv : _ ∈ Iio vm) ↦ hv.ne)).congr'
        (Eventually.of_forall fun v ↦ by rw [slope_def_field, hF0, sub_zero])
    let R : ℝ → ℝ := fun v ↦ (v - vPlus qt) * (wUpper qt v * v / (300 * (4 * v ^ 2 + 1) ^ 2))
    have hR_lim : Tendsto R (𝓝[<] vm) (𝓝 (R vm)) :=
      (show Continuous R by dsimp [R]; simp only [funext (wUpper_def qt)]; fun_prop
        (disch := intro x; positivity)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle_ev : R ≤ᶠ[𝓝[<] vm] fun v ↦ F v / (v - vm) := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt (vPlus_lt_vMinus hqt)
        (thirtySeven_lt_vMinus hqt))] with v hv
      rw [le_div_iff_of_neg (sub_neg.mpr hv.2), show R v * (v - vm) = -(v - vPlus qt) * (vm - v) *
        (wUpper qt v * v / (300 * (4 * v ^ 2 + 1) ^ 2)) by dsimp [R]; ring]
      exact literalX2_sub_upperSlope_literalX1_le_gap hqt hv
    have hR_pos : 0 < R vm := by
      dsimp [R]; rw [wUpper_at_vMinus qt]
      have := wEq_pos vm; have := sub_pos.mpr (vPlus_lt_vMinus hqt); positivity
    linarith [le_of_tendsto_of_tendsto hR_lim hslope_lim hle_ev]
  have hsl_lt : upperSlope qt < (8 / 3 : ℝ) * vm := by
    rw [upperSlope_def]; linarith [vPlus_lt_vMinus hqt]
  obtain ⟨m, hm_icc, hm_eq⟩ := intermediate_value_Icc hsl_lt.le
    (show ContinuousOn Q _ by dsimp [Q]; fun_prop) ⟨hQ_lo.le, hQ_hi.le⟩
  have hm_ioo : m ∈ Ioo (upperSlope qt) ((8 / 3 : ℝ) * vm) :=
    ⟨lt_of_le_of_ne hm_icc.1 (fun h ↦ by rw [← h] at hm_eq; linarith),
     lt_of_le_of_ne hm_icc.2 (fun h ↦ by rw [h] at hm_eq; linarith)⟩
  have hm_pos : 0 < m := (upperSlope_pos hqt).trans hm_ioo.1
  exact ⟨m, hm_ioo, hm_eq, by positivity, div_neg_of_neg_of_pos (by nlinarith) (by positivity)⟩

private lemma exists_backward_separatrix {qt vMin : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1)
    (hvMin_gt : (34 / 100 : ℝ) < vMin) (hvMin_vp : vPlus qt ≤ vMin)
    (hvMin_vm : vMin < vMinus qt) :
    ∃ x₀ y₀ : ℝ, x₀ ∈ Ioo vMin (vMinus qt) ∧ y₀ ∈ Ioo (wEq x₀) (wUpper qt x₀) ∧
      ∃ γB : ℝ → ℝ × ℝ, IsIntegralCurveOn γB (fun _ ↦ literalX ((Real.sqrt qt)⁻¹)) (Iic 0) ∧
        γB 0 = (x₀, y₀) ∧ Tendsto γB atBot (𝓝 (vMinus qt, wEq (vMinus qt))) ∧
        (∀ t ≤ 0, (34 / 100 : ℝ) ≤ (γB t).1 ∧ (45 / 100 : ℝ) ≤ (γB t).2) := by
  let q0 := (Real.sqrt qt)⁻¹; let vm := vMinus qt; let wm := wEq vm
  obtain ⟨m, hm_ioo, hm_eq, hlam, hsaddle⟩ := exists_saddle_slope hqt
  obtain ⟨y, hy_cd, hy_vm, hy_deriv, _, δ, hδ_pos, hy_flow⟩ :=
    ODE.exists_planarC1Field_separatrix_isIntegralCurve (contDiff_literalX q0).contDiffAt
      (literalX_vMinus hqt) (hasFDerivAt_literalX_at_vMinus hqt) hm_eq hlam.ne' hsaddle
  dsimp only at hy_vm hy_deriv
  have hy_hd : HasDerivAt y m vm :=
    (hy_cd.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hy_deriv
  have hev_lo : ∀ᶠ x in 𝓝[<] vm, wEq x < y x :=
    (eventually_gt_nhdsLT_of_ge_of_deriv_neg (a := 0) (hy_hd.fun_sub
      (hasDerivAt_wEq vm)).hasDerivWithinAt (by dsimp [vm]; linarith [hy_vm])
      (by linarith [hm_ioo.2])).mono fun _ hx ↦ by linarith
  have hev_hi : ∀ᶠ x in 𝓝[<] vm, y x < wUpper qt x :=
    (eventually_gt_nhdsLT_of_ge_of_deriv_neg (a := 0) ((hasDerivAt_wUpper qt vm).fun_sub
      hy_hd).hasDerivWithinAt (by dsimp [vm]; rw [wUpper_at_vMinus qt, hy_vm, sub_self])
      (by linarith [hm_ioo.1])).mono fun _ hx ↦ by linarith
  obtain ⟨a₀, ha₀_lt, ha₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev_lo.and hev_hi)
  let b₀ := max a₀ (max vMin (vm - δ)); let x₀ := (b₀ + vm) / 2
  have hx₀_gt : b₀ < x₀ := by
    have : b₀ < vm := max_lt ha₀_lt (max_lt hvMin_vm (by linarith)); dsimp [x₀]; linarith
  have hx₀_lt : x₀ < vm := by
    have : b₀ < vm := max_lt ha₀_lt (max_lt hvMin_vm (by linarith)); dsimp [x₀]; linarith
  have hx₀_vMin : vMin < x₀ := (le_trans (le_max_left _ _) (le_max_right a₀ _)).trans_lt hx₀_gt
  have hx₀_a₀ : a₀ < x₀ := (le_max_left _ _).trans_lt hx₀_gt
  have hx₀_ball : x₀ ∈ Metric.ball vm δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx₀_lt)]
    linarith [(le_trans (le_max_right _ _) (le_max_right a₀ _)).trans_lt hx₀_gt]
  obtain ⟨γB, hγB_ic, hγB_0, hγB_bot, hγB_graph⟩ := (hy_flow x₀ hx₀_ball).2 hlam
  have hγB_cont : ContinuousOn γB (Iic 0) := fun t ht ↦ (hγB_ic t ht).continuousWithinAt
  have hγB_lt : ∀ t ≤ (0 : ℝ), (γB t).1 < vm := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨t₀, ht₀, hxt₀⟩ := intermediate_value_Icc' ht
      (continuous_fst.comp_continuousOn (hγB_cont.mono fun _ (h : _ ∈ Icc t 0) ↦ h.2))
      ⟨by dsimp; rw [hγB_0]; exact hx₀_lt.le, hnot⟩
    have ht₀_neg : t₀ < 0 := lt_of_le_of_ne ht₀.2 fun h ↦ by
      dsimp at hxt₀; rw [h, hγB_0] at hxt₀; exact hx₀_lt.ne hxt₀
    have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 (-t₀)) (Iic 0) :=
      fun _ hs ↦ by change t₀ + _ ≤ 0; linarith [hs.2]
    have hsol1 : ODE.IsLocalForwardODESol (literalX q0) univ (vm, wm) (-t₀)
        fun s ↦ γB (t₀ + s) :=
      ⟨(neg_pos.mpr ht₀_neg).le, Prod.ext (by dsimp at hxt₀ ⊢; rw [add_zero]; exact hxt₀)
          (by dsimp at hxt₀ ⊢; rw [add_zero, hγB_graph t₀ ht₀.2, hxt₀, hy_vm]),
        fun _ _ ↦ trivial, fun s hs ↦ by
          simpa only [Function.comp_def, one_smul] using (hγB_ic (t₀ + s)
            (hmaps hs)).scomp s ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt hmaps⟩
    have hsol2 : ODE.IsLocalForwardODESol (literalX q0) univ (vm, wm) (-t₀) fun _ ↦ (vm, wm) :=
      ⟨(neg_pos.mpr ht₀_neg).le, rfl, fun _ _ ↦ trivial, fun s _ ↦
        ((hasDerivAt_const s (vm, wm)).hasDerivWithinAt (s := Icc 0 (-t₀))).congr_deriv
          (by dsimp [q0, vm, wm]; exact (literalX_vMinus hqt).symm)⟩
    have h0 := congrArg Prod.fst (ODE.eqOn_Icc_of_locallyLipschitzOn
      (locallyLipschitzOn_literalX q0) hsol1 hsol2 ⟨(neg_pos.mpr ht₀_neg).le, le_rfl⟩)
    simp only [add_neg_cancel, hγB_0] at h0; exact hx₀_lt.ne h0
  have hγB_ge : ∀ t ≤ (0 : ℝ), x₀ ≤ (γB t).1 := by
    have hx₀_w := ha₀_sub ⟨hx₀_a₀, hx₀_lt⟩
    have hx1_neg : literalX1 q0 x₀ (y x₀) < 0 := literalX1_neg_on_wedge hqt
      ⟨hvMin_vp.trans_lt hx₀_vMin, hx₀_lt⟩ ⟨hx₀_w.1.le, hx₀_w.2.le⟩
    have hd0 : HasDerivWithinAt (fun s ↦ (γB s).1) (literalX1 q0 x₀ (y x₀)) (Iic 0) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', hγB_0, literalX_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (hγB_ic 0 le_rfl)
    obtain ⟨c₀, hc₀_neg, hc₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (eventually_gt_nhdsLT_of_ge_of_deriv_neg (a := x₀) hd0 (by simp [hγB_0]) hx1_neg)
    let c₁ := c₀ / 2
    have hc₁_mem : c₁ ∈ Ioo c₀ 0 := ⟨by dsimp [c₁]; linarith [hc₀_neg.out],
      by dsimp [c₁]; linarith [hc₀_neg.out]⟩
    intro t ht; by_contra hnot; push Not at hnot
    have ht_le : t ≤ c₁ := by
      by_contra hlt; push Not at hlt
      rcases eq_or_lt_of_le ht with rfl | ht0
      · simp [hγB_0] at hnot
      · have := hc₀_sub ⟨hc₁_mem.1.trans hlt, ht0⟩; dsimp at this; linarith
    obtain ⟨tstar, htstar, htstar_eq, hgt_c₁⟩ := exists_last_nonpos ht_le
      ((continuous_fst.comp_continuousOn (hγB_cont.mono fun _ (h : _ ∈ Icc t c₁) ↦
        h.2.trans hc₁_mem.2.le)).fun_sub (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ x₀) _))
      (by dsimp; linarith) (by have := hc₀_sub hc₁_mem; dsimp at this ⊢; linarith)
    have htstar_neg : tstar < 0 := lt_trans htstar.2 hc₁_mem.2
    have htstar_x : (γB tstar).1 = x₀ := sub_eq_zero.mp htstar_eq
    have hdt : HasDerivWithinAt (fun s ↦ (γB s).1) (literalX1 q0 x₀ (y x₀)) (Ici tstar) tstar := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', literalX_def,
        hγB_graph tstar htstar_neg.le, htstar_x] using
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar
          ((hγB_ic tstar htstar_neg.le).hasDerivAt (Iic_mem_nhds htstar_neg))).hasDerivWithinAt
    obtain ⟨s, hs_lt, hs_ioo⟩ := ((eventually_lt_nhdsGT_of_le_of_deriv_neg hdt htstar_x.le
      hx1_neg).and (Ioo_mem_nhdsGT htstar_neg)).exists
    rcases le_or_gt s c₁ with hsc | hcs
    · have := hgt_c₁ s ⟨hs_ioo.1, hsc⟩; dsimp at this; linarith
    · have := hc₀_sub ⟨hc₁_mem.1.trans hcs, hs_ioo.2⟩; dsimp at this; linarith
  refine ⟨x₀, y x₀, ⟨hx₀_vMin, hx₀_lt⟩, ha₀_sub ⟨hx₀_a₀, hx₀_lt⟩, γB, hγB_ic, hγB_0, hγB_bot, ?_⟩
  intro t ht; have hx := (hvMin_gt.trans hx₀_vMin).le.trans (hγB_ge t ht)
  exact ⟨hx, (wEq_gt_45_100 hx).le.trans
    (by rw [hγB_graph t ht]; exact (ha₀_sub ⟨hx₀_a₀.trans_le (hγB_ge t ht), hγB_lt t ht⟩).1.le)⟩

end BackwardSeparatrix

/-! ### 3. Shared Wedge Invariance, Strip-Exit Helper, and Case 1 (`qt ∈ (3 / 4, 999 / 1000]`) -/

section WedgeAndCase1

private lemma antitoneOn_clm_add {q0 a b c : ℝ} {z : ℝ → ℝ × ℝ} (π : (ℝ × ℝ) →L[ℝ] ℝ)
    (hcont : ContinuousOn z (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt z (literalX q0 (z t)) t)
    (hle : ∀ t ∈ Ioo a b, π (literalX q0 (z t)) + c ≤ 0) :
    AntitoneOn (fun t ↦ π (z t) + c * t) (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    ((π.continuous.comp_continuousOn hcont).fun_add
      (continuous_const.mul continuous_id).continuousOn)
    (fun t ht ↦ ((π.hasFDerivAt.comp_hasDerivAt t
      (hd t (interior_Icc (a := a) (b := b) ▸ ht))).fun_add
      ((hasDerivAt_id' t).const_mul c)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have hm : t ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ ht
      have hd' : HasDerivAt (fun s ↦ π (z s) + c * s) (π (literalX q0 (z t)) + c * 1) t :=
        (π.hasFDerivAt.comp_hasDerivAt t (hd t hm)).fun_add ((hasDerivAt_id' t).const_mul c)
      rw [hd'.deriv, mul_one]; exact hle t hm

private lemma exists_first_fst_le {v0 x₀ y₀ T s q0 : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (literalX q0) univ (x₀, y₀) T z) (hs : s ∈ Icc 0 T)
    (hx0 : v0 < x₀) (hnot : (z s).1 ≤ v0) :
    ∃ te ∈ Icc 0 s, (z te).1 ≤ v0 ∧ ∀ r ∈ Ico 0 te, v0 < (z r).1 := by
  obtain ⟨te, hte, hte_le, hgt⟩ := exists_first_nonpos hs.1
    ((continuous_fst.comp_continuousOn (hz.continuousOn.mono
      (Icc_subset_Icc_right hs.2))).fun_sub (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ v0) _))
    (by dsimp; rw [hz.apply_zero]; linarith) (by dsimp; linarith)
  exact ⟨te, ⟨hte.1.le, hte.2⟩, by dsimp at hte_le; linarith,
    fun r hr ↦ by have h := hgt r hr; dsimp at h; linarith⟩

private lemma wedge_invariance_while_gt {qt vMin x₀ y₀ T : ℝ} {z : ℝ → ℝ × ℝ}
    (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (hvMin_vp : vPlus qt ≤ vMin) (hvMin_x0 : vMin < x₀)
    (hx0_vm : x₀ < vMinus qt) (hy0_lo : wEq x₀ < y₀) (hy0_hi : y₀ < wUpper qt x₀)
    (hUpNeg : ∀ v ∈ Ioo vMin (vMinus qt),
      literalX2 ((Real.sqrt qt)⁻¹) v (wUpper qt v) -
        upperSlope qt * literalX1 ((Real.sqrt qt)⁻¹) v (wUpper qt v) < 0)
    (hz : ODE.IsLocalForwardODESol (literalX ((Real.sqrt qt)⁻¹)) univ (x₀, y₀) T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hgt : ∀ s ∈ Ico 0 t, vMin < (z s).1) :
    (∀ s ∈ Ico 0 t, (z s).1 < vMinus qt ∧ wEq (z s).1 < (z s).2 ∧
        (z s).2 < wUpper qt (z s).1) ∧
      (∀ s ∈ Icc 0 t, vMin ≤ (z s).1 ∧ (z s).1 ≤ x₀ ∧
        wEq (z s).1 ≤ (z s).2 ∧ (z s).2 ≤ wUpper qt (z s).1) := by
  let q0 := (Real.sqrt qt)⁻¹; let vm := vMinus qt
  have hle_x0 (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ T)
      (hgood : ∀ r ∈ Ico 0 u, vMin < (z r).1 ∧ (z r).1 < vm ∧
        wEq (z r).1 < (z r).2 ∧ (z r).2 < wUpper qt (z r).1) : (z u).1 ≤ x₀ := by
    have hanti := antitoneOn_clm_add (c := 0) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (hz.continuousOn.mono (Icc_subset_Icc_right huT))
      (fun r hr ↦ hz.hasDerivAt ⟨hr.1, lt_of_lt_of_le hr.2 huT⟩) fun r hr ↦ by
        have hgr := hgood r ⟨hr.1.le, hr.2⟩
        simpa [literalX_def] using (literalX1_neg_on_wedge hqt ⟨hvMin_vp.trans_lt hgr.1, hgr.2.1⟩
          ⟨hgr.2.2.1.le, hgr.2.2.2.le⟩).le
    simpa [hz.apply_zero] using hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hstrict : ∀ s ∈ Ico 0 t, (z s).1 < vm ∧ wEq (z s).1 < (z s).2 ∧
      (z s).2 < wUpper qt (z s).1 := by
    intro s₀ hs₀; by_contra hbad
    let badFun : ℝ × ℝ → ℝ := fun p ↦ min (vm - p.1) (min (p.2 - wEq p.1) (wUpper qt p.1 - p.2))
    have hbad_cont : Continuous badFun := by
      dsimp [badFun]; simp only [funext wEq_def, funext (wUpper_def qt)]; fun_prop
    have hs₀_le : badFun (z s₀) ≤ 0 := by
      dsimp [badFun]; simp only [min_le_iff, sub_nonpos]
      by_contra hlt; push Not at hlt; exact hbad hlt
    obtain ⟨tstar, htstar, htstar_le, hgt_bad⟩ := exists_first_nonpos hs₀.1
      (hbad_cont.comp_continuousOn
        (hz.continuousOn.mono (Icc_subset_Icc_right (hs₀.2.le.trans ht.2))))
      (by dsimp; rw [hz.apply_zero]; simp only [badFun, lt_min_iff, sub_pos]
          exact ⟨by linarith, by linarith, by linarith⟩) hs₀_le
    have htstar_pos : 0 < tstar := htstar.1; have htstar_lt_t : tstar < t := htstar.2.trans_lt hs₀.2
    have hgood : ∀ r ∈ Ico 0 tstar, vMin < (z r).1 ∧ (z r).1 < vm ∧
        wEq (z r).1 < (z r).2 ∧ (z r).2 < wUpper qt (z r).1 := fun r hr ↦ by
      have hnb := hgt_bad r hr; dsimp [badFun] at hnb; simp only [lt_min_iff, sub_pos] at hnb
      exact ⟨hgt r ⟨hr.1, lt_trans hr.2 htstar_lt_t⟩, hnb.1, hnb.2.1, hnb.2.2⟩
    have hv_mem : (z tstar).1 ∈ Ioo vMin vm := ⟨hgt tstar ⟨htstar_pos.le, htstar_lt_t⟩,
       (hle_x0 tstar htstar_pos.le (htstar_lt_t.le.trans ht.2) hgood).trans_lt hx0_vm⟩
    have hbounds : wEq (z tstar).1 ≤ (z tstar).2 ∧ (z tstar).2 ≤ wUpper qt (z tstar).1 := by
      have : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      exact ((isClosed_wedgeStrip qt vMin vm).mem_of_tendsto
        ((hz.continuousOn tstar ⟨htstar_pos.le, htstar_lt_t.le.trans ht.2⟩).mono_left
          (nhdsWithin_mono tstar fun _ (hr : _ ∈ Ico 0 tstar) ↦
            ⟨hr.1, hr.2.le.trans (htstar_lt_t.le.trans ht.2)⟩))
        (eventually_nhdsWithin_of_forall fun r hr ↦ ⟨⟨(hgood r hr).1.le, (hgood r hr).2.1.le⟩,
          (hgood r hr).2.2.1.le, (hgood r hr).2.2.2.le⟩)).2
    have hdz := hz.hasDerivAt ⟨htstar_pos, htstar_lt_t.trans_le ht.2⟩
    have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hdz
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hdz
    dsimp [badFun] at htstar_le; simp only [min_le_iff, sub_nonpos] at htstar_le
    rcases htstar_le with hvm_le | hlo_le | hhi_le
    · linarith [hv_mem.2]
    · have heq : (z tstar).2 = wEq (z tstar).1 := le_antisymm hlo_le hbounds.1
      have hg1 : HasDerivAt (fun r ↦ (z r).2 - wEq (z r).1)
          (literalX2 q0 (z tstar).1 (wEq (z tstar).1) -
            (8 / 3 : ℝ) * (z tstar).1 * literalX1 q0 (z tstar).1 (wEq (z tstar).1)) tstar := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          literalX_def, heq, mul_comm ((8 / 3 : ℝ) * (z tstar).1)] using
          hd2.fun_sub ((hasDerivAt_wEq (z tstar).1).comp tstar hd1)
      have hg1_neg : HasDerivWithinAt (fun r ↦ -(z r).2 + wEq (z r).1)
          (-(literalX2 q0 (z tstar).1 (wEq (z tstar).1) -
            (8 / 3 : ℝ) * (z tstar).1 * literalX1 q0 (z tstar).1 (wEq (z tstar).1)))
          (Iic tstar) tstar :=
        (hg1.neg.hasDerivWithinAt).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp; ring) (by dsimp; ring)
      obtain ⟨r, hr_gt, hr_ico⟩ := ((eventually_gt_nhdsLT_of_ge_of_deriv_neg (a := 0) hg1_neg
        (by rw [heq, neg_add_cancel])
        (neg_lt_zero.mpr (literalX2_sub_lowerSlope_pos hqt
          ⟨hvMin_vp.trans_lt hv_mem.1, hv_mem.2⟩))).and (Ico_mem_nhdsLT htstar_pos)).exists
      linarith [(hgood r hr_ico).2.2.1]
    · have heq : (z tstar).2 = wUpper qt (z tstar).1 := le_antisymm hbounds.2 hhi_le
      have hg2 : HasDerivAt (fun r ↦ (z r).2 - wUpper qt (z r).1)
          (literalX2 q0 (z tstar).1 (wUpper qt (z tstar).1) -
            upperSlope qt * literalX1 q0 (z tstar).1 (wUpper qt (z tstar).1)) tstar := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          literalX_def, heq, mul_comm (upperSlope qt)] using
          hd2.fun_sub ((hasDerivAt_wUpper qt (z tstar).1).comp tstar hd1)
      obtain ⟨r, hr_pos, hr_ico⟩ := ((eventually_gt_nhdsLT_of_ge_of_deriv_neg (a := 0)
        hg2.hasDerivWithinAt (by rw [heq, sub_self]) (hUpNeg (z tstar).1 hv_mem)).and
        (Ico_mem_nhdsLT htstar_pos)).exists
      linarith [(hgood r hr_ico).2.2.2]
  refine ⟨hstrict, fun s hs ↦ ?_⟩
  have hico (r : ℝ) (hr : r ∈ Ico 0 t) : z r ∈ wedgeStrip qt vMin x₀ :=
    ⟨⟨(hgt r hr).le, hle_x0 r hr.1 (hr.2.le.trans ht.2) fun u hu ↦
      ⟨hgt u ⟨hu.1, hu.2.trans hr.2⟩, hstrict u ⟨hu.1, hu.2.trans hr.2⟩⟩⟩,
      (hstrict r hr).2.1.le, (hstrict r hr).2.2.le⟩
  rcases eq_or_lt_of_le hs.2 with hst | hs_lt
  · rw [hst] at hs ⊢
    rcases eq_or_lt_of_le hs.1 with ht0 | ht_pos
    · rw [← ht0, hz.apply_zero]; exact ⟨hvMin_x0.le, le_rfl, hy0_lo.le, hy0_hi.le⟩
    · have : (𝓝[Ico 0 t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
      have hK := (isClosed_wedgeStrip qt vMin x₀).mem_of_tendsto
        ((hz.continuousOn t ht).mono_left
          (nhdsWithin_mono t (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))
        (eventually_nhdsWithin_of_forall hico)
      exact ⟨hK.1.1, hK.1.2, hK.2⟩
  · have hK := hico s ⟨hs.1, hs_lt⟩; exact ⟨hK.1.1, hK.1.2, hK.2⟩

private lemma not_stay_in_compact_strip {qt vLo x₀ y₀ : ℝ} {γF : ℝ → ℝ × ℝ}
    (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (hvp_lt : vPlus qt < vLo) (hvLo_x0 : vLo ≤ x₀)
    (hx0_vm : x₀ < vMinus qt) (hy0_lo : wEq x₀ ≤ y₀) (hy0_hi : y₀ ≤ wUpper qt x₀)
    (hγF : ODE.IsGlobalForwardODESol (literalX ((Real.sqrt qt)⁻¹)) univ (x₀, y₀) γF)
    (hmem : ∀ t ≥ 0, vLo ≤ (γF t).1 ∧ (γF t).1 ≤ x₀ ∧
      wEq (γF t).1 ≤ (γF t).2 ∧ (γF t).2 ≤ wUpper qt (γF t).1) : False := by
  let q0 := (Real.sqrt qt)⁻¹; let K' := wedgeStrip qt vLo x₀
  obtain ⟨pstar, hpstar_K', hpstar_max⟩ := (isCompact_wedgeStrip hqt hx0_vm.le).exists_isMaxOn
    ⟨(x₀, y₀), ⟨⟨hvLo_x0, le_rfl⟩, hy0_lo, hy0_hi⟩⟩
    (continuous_fst.comp (continuous_literalX q0)).continuousOn
  let c := -literalX1 q0 pstar.1 pstar.2
  have hc_pos : 0 < c := neg_pos.mpr (literalX1_neg_on_wedge hqt
    ⟨hvp_lt.trans_le hpstar_K'.1.1, hpstar_K'.1.2.trans_lt hx0_vm⟩ hpstar_K'.2)
  let T_bad := (x₀ - vLo + 1) / c; have hT_bad : 0 ≤ T_bad := div_nonneg (by linarith) hc_pos.le
  have h_anti := antitoneOn_clm_add (a := 0) (b := T_bad) (c := c) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (hγF.continuousOn.mono Icc_subset_Ici_self) (fun t ht ↦ hγF.hasDerivAt ht.1) fun t ht ↦ by
      have hmt := hmem t ht.1.le
      have hmax : (Prod.fst ∘ literalX q0) (γF t) ≤ (Prod.fst ∘ literalX q0) pstar :=
        hpstar_max (show γF t ∈ K' from ⟨⟨hmt.1, hmt.2.1⟩, hmt.2.2⟩)
      simp only [Function.comp_def, literalX_def] at hmax
      dsimp only [c, q0] at hmax ⊢
      change (literalX ((Real.sqrt qt)⁻¹) (γF t)).1 + (-literalX1 q0 pstar.1 pstar.2) ≤ 0
      rw [literalX_def]; dsimp only [q0] at *; linarith
  have hbad := h_anti ⟨le_rfl, hT_bad⟩ ⟨hT_bad, le_rfl⟩ hT_bad
  simp only [ContinuousLinearMap.coe_fst', hγF.apply_zero, mul_zero, add_zero] at hbad
  rw [mul_div_cancel₀ _ hc_pos.ne'] at hbad; linarith [(hmem T_bad hT_bad).1]

private lemma exists_forward_case1 {qt x₀ y₀ : ℝ} (hqt : qt ∈ Ioc (3 / 4 : ℝ) (999 / 1000))
    (hx₀ : x₀ ∈ Ioo (vPlus qt) (vMinus qt)) (hy₀ : y₀ ∈ Ioo (wEq x₀) (wUpper qt x₀)) :
    ∃ γF : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (literalX ((Real.sqrt qt)⁻¹)) univ (x₀, y₀) γF ∧
      Tendsto γF atTop (𝓝 (vPlus qt, wEq (vPlus qt))) ∧
      (∀ t ≥ 0, (34 / 100 : ℝ) ≤ (γF t).1 ∧ (45 / 100 : ℝ) ≤ (γF t).2) := by
  have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hqt.1, hqt.2.trans_lt (by norm_num)⟩
  let q0 := (Real.sqrt qt)⁻¹; let vp := vPlus qt; let wp := wEq vp
  have h_gt_vp : ∀ (T : ℝ), 0 ≤ T → ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (literalX q0) univ (x₀, y₀) T z → ∀ s ∈ Icc 0 T, vp < (z s).1 := by
    intro T _ z hz s hs; by_contra hnot; push Not at hnot
    obtain ⟨te, hte, hte_le, hgt_te⟩ := exists_first_fst_le hz hs hx₀.1 hnot
    have hte_T : te ∈ Icc 0 T := ⟨hte.1, hte.2.trans hs.2⟩
    have hinv := (wedge_invariance_while_gt hqt_o le_rfl hx₀.1 hx₀.2 hy₀.1 hy₀.2
      (fun v hv ↦ literalX2_sub_upperSlope_literalX1_neg_case1 hqt hv) hz hte_T hgt_te).2 te
        ⟨hte_T.1, le_rfl⟩
    have hte_v : (z te).1 = vp := le_antisymm hte_le hinv.1
    have hte_w : (z te).2 = wp := le_antisymm
      (hinv.2.2.2.trans_eq (by rw [hte_v]; exact wUpper_at_vPlus qt))
      (by dsimp [wp]; rw [← hte_v]; exact hinv.2.2.1)
    have hmaps : MapsTo (fun r : ℝ ↦ te - r) (Icc 0 te) (Icc 0 T) :=
      fun r hr ↦ ⟨sub_nonneg.mpr hr.2, (sub_le_self te hr.1).trans hte_T.2⟩
    have h_rev : ODE.IsLocalForwardODESol (-literalX q0) univ (vp, wp) te fun r ↦ z (te - r) :=
      ⟨hte_T.1, by dsimp; rw [sub_zero]; exact Prod.ext hte_v hte_w, fun _ _ ↦ trivial,
        fun r hr ↦ by
          simpa only [Function.comp_def, smul_eq_mul, neg_one_smul, Pi.neg_apply] using
            (hz.hasDerivWithinAt (hmaps hr)).scomp r
              ((hasDerivAt_id' r).const_sub te).hasDerivWithinAt hmaps⟩
    have h_const : ODE.IsLocalForwardODESol (-literalX q0) univ (vp, wp) te fun _ ↦ (vp, wp) :=
      ⟨hte_T.1, rfl, fun _ _ ↦ trivial, fun r _ ↦
        ((hasDerivAt_const r (vp, wp)).hasDerivWithinAt (s := Icc 0 te)).congr_deriv
          (by dsimp [q0, vp, wp]; simp [literalX_vPlus hqt_o])⟩
    have h0 := congrArg Prod.fst (ODE.eqOn_Icc_of_locallyLipschitzOn
      (locallyLipschitzOn_neg_literalX q0) h_rev h_const ⟨hte_T.1, le_rfl⟩)
    simp only [sub_self, hz.apply_zero] at h0; exact hx₀.1.ne' h0
  obtain ⟨γF, hγF_sol, hγF_K1, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_literalX q0) (isCompact_wedgeStrip hqt_o hx₀.2.le)
    (subset_univ _) ⟨⟨hx₀.1.le, le_rfl⟩, hy₀.1.le, hy₀.2.le⟩
    (fun T hT z hz s hs ↦ by
      have hw := (wedge_invariance_while_gt hqt_o le_rfl hx₀.1 hx₀.2 hy₀.1 hy₀.2
        (fun v hv ↦ literalX2_sub_upperSlope_literalX1_neg_case1 hqt hv) hz ⟨hT, le_rfl⟩
        (fun r hr ↦ h_gt_vp T hT z hz r (Ico_subset_Icc_self hr))).2 s hs
      exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩)
  have hγF_gt : ∀ t ≥ 0, vp < (γF t).1 := fun t ht ↦
    h_gt_vp t ht γF (hγF_sol.restrict_Icc ht) t ⟨ht, le_rfl⟩
  have hγF_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → (γF t).1 ≤ (γF s).1 := fun {s t} hs hst ↦ by
    have ha := antitoneOn_clm_add (c := 0) (b := t) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (hγF_sol.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ hγF_sol.hasDerivAt hr.1)
      fun r hr ↦ by simpa [literalX_def] using (literalX1_neg_on_wedge hqt_o
        ⟨hγF_gt r hr.1.le, (hγF_K1 r hr.1.le).1.2.trans_lt hx₀.2⟩ (hγF_K1 r hr.1.le).2).le
    simpa using ha ⟨hs, hst⟩ ⟨hs.trans hst, le_rfl⟩ hst
  let vInf := sInf ((fun t ↦ (γF t).1) '' Ici 0)
  have hbdd : BddBelow ((fun t ↦ (γF t).1) '' Ici 0) :=
    ⟨vp, fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγF_gt t ht).le⟩
  have hne : ((fun t ↦ (γF t).1) '' Ici 0).Nonempty := ⟨(γF 0).1, 0, le_rfl, rfl⟩
  have hvInf_eq : vInf = vp := by
    by_contra hne_vp
    exact not_stay_in_compact_strip hqt_o
      (lt_of_le_of_ne (le_csInf hne fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγF_gt t ht).le) (Ne.symm hne_vp))
      ((csInf_le hbdd ⟨0, le_rfl, rfl⟩).trans_eq (congrArg Prod.fst hγF_sol.apply_zero))
      hx₀.2 hy₀.1.le hy₀.2.le hγF_sol fun t ht ↦
        ⟨csInf_le hbdd ⟨t, ht, rfl⟩, (hγF_K1 t ht).1.2, (hγF_K1 t ht).2⟩
  have hv1_lim : Tendsto (fun t ↦ (γF t).1) atTop (𝓝 vp) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨T, hT0, rfl⟩, _⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right vInf hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hγF_gt s ((le_max_right T 0).trans hs)).le)]
    linarith [hγF_anti hT0 ((le_max_left T 0).trans hs), hvInf_eq]
  have hw_lim : Tendsto (fun t ↦ (γF t).2) atTop (𝓝 wp) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ((contDiff_wEq.continuous.tendsto vp).comp hv1_lim)
      (by have h := ((show Continuous (wUpper qt) by
            simp only [funext (wUpper_def qt)]; fun_prop).tendsto vp).comp hv1_lim
          rwa [wUpper_at_vPlus qt] at h)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hγF_K1 t ht).2.1)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hγF_K1 t ht).2.2)
  refine ⟨γF, hγF_sol, hv1_lim.prodMk_nhds hw_lim, fun t ht ↦ ?_⟩
  have h34 : (34 / 100 : ℝ) ≤ (γF t).1 :=
    (by linarith [vPlus_gt_3535 hqt_o] : (34 / 100 : ℝ) ≤ vp).trans (hγF_gt t ht).le
  exact ⟨h34, (wEq_gt_45_100 h34).le.trans (hγF_K1 t ht).2.1⟩

end WedgeAndCase1

/-! ### 4. Box Invariance, Case 2 (`qt ∈ (999 / 1000, 1)`), and Lyapunov Exponential Decay -/

section BoxAndCase2

private lemma box_forward_invariant {q0 a b c d T : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (literalX q0) univ z₀ T z) (hz₀ : z₀ ∈ Icc a b ×ˢ Icc c d)
    (hLeft : ∀ w ∈ Icc c d, 0 < literalX1 q0 a w) (hRight : ∀ w ∈ Icc c d, literalX1 q0 b w < 0)
    (hBot : ∀ v ∈ Icc a b, 0 < literalX2 q0 v c) (hTop : ∀ v ∈ Icc a b, literalX2 q0 v d < 0) :
    ∀ t ∈ Icc 0 T, z t ∈ Icc a b ×ˢ Icc c d := by
  intro s₀ hs₀; by_contra hnot
  let m : ℝ × ℝ → ℝ := fun p ↦ min (min (p.1 - a) (b - p.1)) (min (p.2 - c) (d - p.2))
  have hm_iff (p : ℝ × ℝ) : 0 ≤ m p ↔ p ∈ Icc a b ×ˢ Icc c d := by
    simp only [m, mem_prod, mem_Icc, le_min_iff, sub_nonneg, and_assoc]
  obtain ⟨tstar, htstar, ht0, hout⟩ := exists_last_nonpos hs₀.1
    ((show Continuous m by dsimp [m]; fun_prop).neg.comp_continuousOn
      (hz.continuousOn.mono (Icc_subset_Icc_right hs₀.2)))
    (neg_nonpos.mpr ((hm_iff _).mpr (by rw [hz.apply_zero]; exact hz₀)))
    (neg_pos.mpr (not_le.mp fun h ↦ hnot ((hm_iff _).mp h)))
  dsimp [Function.comp_def] at ht0
  have ht_mem : z tstar ∈ Icc a b ×ˢ Icc c d := (hm_iff _).mp (by linarith)
  have hdz := hz.hasDerivWithinAt_Ici ⟨htstar.1, htstar.2.trans_le hs₀.2⟩
  have hd1 : HasDerivWithinAt (fun r ↦ (z r).1) (literalX1 q0 (z tstar).1 (z tstar).2)
      (Ici tstar) tstar := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', literalX_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt tstar hdz
  have hd2 : HasDerivWithinAt (fun r ↦ (z r).2) (literalX2 q0 (z tstar).1 (z tstar).2)
      (Ici tstar) tstar := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', literalX_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt tstar hdz
  have ev_lo {f : ℝ → ℝ} {df lo : ℝ} (hd : HasDerivWithinAt f df (Ici tstar) tstar)
      (hlo : lo ≤ f tstar) (hp : f tstar = lo → 0 < df) : ∀ᶠ r in 𝓝[>] tstar, lo < f r :=
    hlo.eq_or_lt.elim (fun h ↦ eventually_gt_nhdsGT_of_ge_of_deriv_pos hd hlo (hp h.symm))
      fun h ↦ (hd.continuousWithinAt.mono Ioi_subset_Ici_self).eventually (Ioi_mem_nhds h)
  have ev_hi {f : ℝ → ℝ} {df hi : ℝ} (hd : HasDerivWithinAt f df (Ici tstar) tstar)
      (hhi : f tstar ≤ hi) (hn : f tstar = hi → df < 0) : ∀ᶠ r in 𝓝[>] tstar, f r < hi :=
    hhi.eq_or_lt.elim (fun h ↦ eventually_lt_nhdsGT_of_le_of_deriv_neg hd hhi (hn h))
      fun h ↦ (hd.continuousWithinAt.mono Ioi_subset_Ici_self).eventually (Iio_mem_nhds h)
  obtain ⟨r, ha, hb, hc, hd, h_ioc⟩ := ((ev_lo hd1 ht_mem.1.1 fun h ↦ h ▸ hLeft _ ht_mem.2).and
    ((ev_hi hd1 ht_mem.1.2 fun h ↦ h ▸ hRight _ ht_mem.2).and
      ((ev_lo hd2 ht_mem.2.1 fun h ↦ h ▸ hBot _ ht_mem.1).and
        ((ev_hi hd2 ht_mem.2.2 fun h ↦ h ▸ hTop _ ht_mem.1).and
          (Ioc_mem_nhdsGT htstar.2))))).exists
  exact absurd ((hm_iff _).mpr ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩)
    (not_le_of_gt (neg_pos.mp (hout r h_ioc)))

private lemma q0_bounds_case2 {qt : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1) :
    1 < (Real.sqrt qt)⁻¹ ∧ (Real.sqrt qt)⁻¹ < 1001 / 1000 ∧
      ((Real.sqrt qt)⁻¹) ^ 2 < 1000 / 999 := by
  have hqt_pos : 0 < qt := by linarith [hqt.1]
  have hrt_gt : (1000 / 1001 : ℝ) < Real.sqrt qt :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith [hqt.1])
  have hq0_pos := Real.sqrt_pos.mpr hqt_pos
  exact ⟨(one_lt_inv₀ hq0_pos).mpr ((Real.sqrt_lt' one_pos).mpr (by linarith [hqt.2])),
    by rw [← one_div, div_lt_iff₀ hq0_pos]; nlinarith,
    by rw [inv_pow, Real.sq_sqrt hqt_pos.le, ← one_div, div_lt_div_iff₀ hqt_pos (by norm_num)]
       linarith [hqt.1]⟩

private lemma uVel_bounds_box {v : ℝ} (hv : v ∈ Icc (34 / 100 : ℝ) (37 / 100)) :
    (1056 / 1000 : ℝ) ≤ uVel v ∧ uVel v ≤ 1067 / 1000 := by
  have h1 : (34 / 100 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith [hv.1]
  have h2 : v ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2]
  exact ⟨by rw [uVel_def]; exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith),
    by rw [uVel_def]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩

private lemma literalX1_left_edge {qt w : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1) (hw : 0 ≤ w) :
    0 < literalX1 ((Real.sqrt qt)⁻¹) (34 / 100) w := by
  have hq0 := (q0_bounds_case2 hqt).1; have hu_lo := (uVel_bounds_box ⟨le_rfl, by norm_num⟩).1
  have hu_hi : uVel (34 / 100) < (1057 / 1000 : ℝ) := by
    rw [uVel_def]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hbr : 0 < (Real.sqrt qt)⁻¹ * (34 / 100 : ℝ) *
        ((1202 / 100 : ℝ) * (34 / 100 : ℝ) ^ 2 + 302 / 100) -
      uVel (34 / 100) * ((1202 / 100 : ℝ) * (34 / 100 : ℝ) ^ 2 + 1 / 100) := by nlinarith
  rw [literalX1_def]; nlinarith [mul_nonneg hw hbr.le]

private lemma literalX1_right_edge {qt w : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1)
    (hw : (45 / 100 : ℝ) ≤ w) : literalX1 ((Real.sqrt qt)⁻¹) (37 / 100) w < 0 := by
  have hq0 := (q0_bounds_case2 hqt).2.1
  have hu_lo : (1066 / 1000 : ℝ) < uVel (37 / 100) := by
    rw [uVel_def]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu_hi := (uVel_bounds_box ⟨by norm_num, le_rfl⟩).2
  have hbr : (Real.sqrt qt)⁻¹ * (37 / 100 : ℝ) *
        ((1202 / 100 : ℝ) * (37 / 100 : ℝ) ^ 2 + 302 / 100) -
      uVel (37 / 100) * ((1202 / 100 : ℝ) * (37 / 100 : ℝ) ^ 2 + 1 / 100) < -3 / 100 := by
    nlinarith
  rw [literalX1_def]; refine mul_neg_of_pos_of_neg (uVel_pos _) ?_; nlinarith

private lemma literalX2_bot_edge {qt v : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1)
    (hv : v ∈ Icc (34 / 100 : ℝ) (37 / 100)) :
    0 < literalX2 ((Real.sqrt qt)⁻¹) v (45 / 100) := by
  have hq0 := (q0_bounds_case2 hqt).1; have hu := uVel_ge_one v
  have hv2 : v ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2]
  have hqu : (1 : ℝ) ≤ (Real.sqrt qt)⁻¹ * uVel v := by nlinarith
  have hq : (34 / 100 : ℝ) ≤ (Real.sqrt qt)⁻¹ * uVel v * v := by nlinarith [hv.1]
  rw [literalX2_def]; nlinarith [hv.1]

private lemma literalX2_top_edge {qt v w : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1)
    (hv : v ∈ Icc (34 / 100 : ℝ) (37 / 100)) (hw : 1 ≤ w) :
    literalX2 ((Real.sqrt qt)⁻¹) v w ≤ -w ^ 2 := by
  have hq0 := (q0_bounds_case2 hqt).2.1; have hu := (uVel_bounds_box hv).2
  have hv2_lo : (34 / 100 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith [hv.1, hv.2]
  have hv2_hi : v ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2]
  have hq_ub : (Real.sqrt qt)⁻¹ * uVel v * v ≤ (1001 / 1000 : ℝ) * (1067 / 1000) * (37 / 100) :=
    mul_le_mul (mul_le_mul hq0.le hu (uVel_pos v).le (by linarith [(q0_bounds_case2 hqt).1]))
      hv.2 (by linarith [hv.1]) (by positivity)
  have hB : (302 / 100 : ℝ) * (Real.sqrt qt)⁻¹ * uVel v * v ^ 2 -
      v * ((302 / 100 : ℝ) * v ^ 2 + 301 / 100) ≤ -(68 / 100 : ℝ) := by nlinarith [hv.1]
  have hbr : v * (301 / 100 + (298 / 100 : ℝ) * v ^ 2) / 3 + w * ((302 / 100 : ℝ) *
      (Real.sqrt qt)⁻¹ * uVel v * v ^ 2 - v * ((302 / 100 : ℝ) * v ^ 2 + 301 / 100)) ≤
      -(1 / 4 : ℝ) * w := by nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ w)]
  rw [literalX2_def]; nlinarith [show 0 ≤ 4 * w by linarith]

private lemma quad_lyapunov_step {c1 c2 c3 c4 dv dw : ℝ} (hc1 : c1 ≤ -(2 / 5 : ℝ))
    (hc4 : c4 ≤ -(9 / 10 : ℝ)) (hc2 : |c2| ≤ (3 / 50 : ℝ)) (hc3 : |c3| ≤ (3 : ℝ)) :
    2 * dv * (c1 * dv + c2 * dw) + (1 / 10 : ℝ) * dw * (c3 * dv + c4 * dw) ≤
      -(1 / 10 : ℝ) * (dv ^ 2 + (1 / 20 : ℝ) * dw ^ 2) := by
  let k := 2 * c2 + (1 / 10 : ℝ) * c3
  rcases abs_le.mp hc2 with ⟨hc2l, hc2u⟩; rcases abs_le.mp hc3 with ⟨hc3l, hc3u⟩
  have hk2 : k ^ 2 ≤ (42 / 100 : ℝ) ^ 2 := by
    have hk1 : -(42 / 100 : ℝ) ≤ k := by dsimp [k]; linarith
    have hk2' : k ≤ (42 / 100 : ℝ) := by dsimp [k]; linarith
    nlinarith only [hk1, hk2']
  have h1 : 2 * dv ^ 2 * c1 ≤ -(4 / 5 : ℝ) * dv ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 2 * dv ^ 2 by positivity)]
  have h4 : (1 / 10 : ℝ) * dw ^ 2 * c4 ≤ -(9 / 100 : ℝ) * dw ^ 2 := by
    linarith only
      [mul_le_mul_of_nonneg_left hc4 (show (0 : ℝ) ≤ (1 / 10 : ℝ) * dw ^ 2 by positivity)]
  have hrem : 0 ≤ ((85 / 1000 : ℝ) - (5 / 14 : ℝ) * k ^ 2) * dw ^ 2 :=
    mul_nonneg (by linarith only [hk2]) (sq_nonneg dw)
  have hquad : 0 ≤ (7 / 10 : ℝ) * (dv - (5 / 7 : ℝ) * k * dw) ^ 2 := by positivity
  have hid : 2 * dv * (c1 * dv + c2 * dw) + (1 / 10 : ℝ) * dw * (c3 * dv + c4 * dw) =
      2 * dv ^ 2 * c1 + k * dv * dw + (1 / 10 : ℝ) * dw ^ 2 * c4 := by dsimp [k]; ring
  have htop : -(4 / 5 : ℝ) * dv ^ 2 + k * dv * dw - (9 / 100 : ℝ) * dw ^ 2 =
      -(1 / 10 : ℝ) * (dv ^ 2 + (1 / 20 : ℝ) * dw ^ 2) - (7 / 10 : ℝ) *
        (dv - (5 / 7 : ℝ) * k * dw) ^ 2 - ((85 / 1000 : ℝ) - (5 / 14 : ℝ) * k ^ 2) * dw ^ 2 := by
    ring
  rw [hid]; linarith only [h1, h4, hrem, hquad, htop]

private lemma lyapunov_B0_diss {qt v w : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1)
    (hv : v ∈ Icc (34 / 100 : ℝ) (37 / 100)) (hw : w ∈ Icc (45 / 100 : ℝ) 1) :
    let q0 := (Real.sqrt qt)⁻¹; let vp := vPlus qt; let wp := wEq vp
    2 * (v - vp) * literalX1 q0 v w + (1 / 10 : ℝ) * (w - wp) * literalX2 q0 v w ≤
      -(1 / 10 : ℝ) * ((v - vp) ^ 2 + (1 / 20 : ℝ) * (w - wp) ^ 2) := by
  intro q0 vp wp; have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hqt.1], hqt.2⟩
  obtain ⟨hq0_lo, hq0_hi, hq0_sq⟩ := q0_bounds_case2 hqt
  have hvp_gt := vPlus_gt_3535 hqt_o; have hvp_lt := vPlus_lt_354 hqt_o hqt.1
  have hvp_mem : vp ∈ Icc (34 / 100 : ℝ) (37 / 100) := ⟨by linarith, by linarith⟩
  have hvp2_lo : (34 / 100 : ℝ) ^ 2 ≤ vp ^ 2 := by nlinarith only [hvp_mem.1]
  have hvp2_hi : vp ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith only [hvp_mem.1, hvp_mem.2]
  have hv2_lo : (34 / 100 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith only [hv.1]
  have hv2_hi : v ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith only [hv.1, hv.2]
  have hvvp_lo : (34 / 100 : ℝ) ^ 2 ≤ v * vp := by nlinarith only [hv.1, hvp_mem.1]
  have hvvp_hi : v * vp ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith only [hv.1, hv.2, hvp_mem.1, hvp_mem.2]
  have hwp_lo : (499 / 1000 : ℝ) ≤ wp := by dsimp [wp]; rw [wEq_def]; nlinarith only [hvp_gt]
  have hwp_hi : wp ≤ (501 / 1000 : ℝ) := by
    dsimp [wp]; rw [wEq_def]; nlinarith only [hvp_gt, hvp_lt]
  obtain ⟨huv_lo, huv_hi⟩ := uVel_bounds_box hv; obtain ⟨hup_lo, hup_hi⟩ := uVel_bounds_box hvp_mem
  let Δv := v - vp; let Δw := w - wp; let δu := (v + vp) / (uVel v + uVel vp)
  have hdu_eq : uVel v - uVel vp = δu * Δv := by
    have hpos : 0 < uVel v + uVel vp := by linarith
    have hsq : (uVel v - uVel vp) * (uVel v + uVel vp) = (v + vp) * Δv := by
      have hu2 := uVel_sq v; have hup2 := uVel_sq vp; dsimp [Δv]; nlinarith only [hu2, hup2]
    dsimp [δu]; field_simp [hpos.ne']; linarith
  have hdu_lo : (318 / 1000 : ℝ) ≤ δu := by
    dsimp [δu]; rw [le_div_iff₀ (by linarith)]; nlinarith only [hv.1, hvp_mem.1, huv_hi, hup_hi]
  have hdu_hi : δu ≤ (351 / 1000 : ℝ) := by
    dsimp [δu]; rw [div_le_iff₀ (by linarith)]; nlinarith only [hv.2, hvp_mem.2, huv_lo, hup_lo]
  have hX1 : literalX1 q0 vp wp = 0 := by
    simpa [literalX_def] using congrArg Prod.fst (literalX_vPlus hqt_o)
  have hX2 : literalX2 q0 vp wp = 0 := by
    simpa [literalX_def] using congrArg Prod.snd (literalX_vPlus hqt_o)
  let c2 := q0 * uVel v * v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100) -
    (1 + v ^ 2) * ((1202 / 100 : ℝ) * v ^ 2 + 1 / 100)
  let c1 := -(v + vp) * (1 + 2 * (v ^ 2 + vp ^ 2)) / 300 -
    wp * (v + vp) * ((1202 / 100 : ℝ) * (v ^ 2 + vp ^ 2) + 1203 / 100) +
    wp * q0 * (δu * (v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100)) +
      uVel vp * ((1202 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 302 / 100))
  have hx1_eq (x y : ℝ) : literalX1 q0 x y = (1 + x ^ 2) * ((1 - 2 * x ^ 2) / 300 -
      y * ((1202 / 100 : ℝ) * x ^ 2 + 1 / 100)) +
      y * q0 * uVel x * x * ((1202 / 100 : ℝ) * x ^ 2 + 302 / 100) := by
    rw [literalX1_def]; ring_nf; rw [uVel_sq x]; ring
  have hc1_fac : literalX1 q0 v w = c1 * Δv + c2 * Δw := by
    rw [show literalX1 q0 v w = literalX1 q0 v w - literalX1 q0 vp wp by rw [hX1, sub_zero],
      hx1_eq, hx1_eq]; dsimp [c1, c2, Δv, Δw]
    linear_combination wp * q0 * (v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100)) * hdu_eq
  have hc2_bd : |c2| ≤ (3 / 50 : ℝ) := by
    let A := q0 * uVel v * v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100)
    let B := (1 + v ^ 2) * ((1202 / 100 : ℝ) * v ^ 2 + 1 / 100)
    have hquv : (1056 / 1000 : ℝ) * (34 / 100) ≤ q0 * uVel v * v := by
      have : (1056 / 1000 : ℝ) ≤ q0 * uVel v := by nlinarith only [hq0_lo, huv_lo]
      nlinarith only [this, hv.1]
    have hA_lb : (3 / 2 : ℝ) ≤ A := by dsimp [A]; nlinarith only [hquv, hv2_lo]
    have hB_lb : (3 / 2 : ℝ) ≤ B := by dsimp [B]; nlinarith only [hv2_lo]
    set z := v ^ 2; let P0 := -(7212 / 100 : ℝ) * z ^ 2 + (88799 / 10000 : ℝ) * z - 1 / 10000
    have hP0_ub : P0 ≤ 7 / 100 := by
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ z - 1156 / 10000 by linarith)
        (show -(7212 / 100 : ℝ) * (z + 1156 / 10000) + 88799 / 10000 ≤ 0 by linarith)
      dsimp [P0] at *; nlinarith only [this]
    have hP0_lb : -(14 / 100 : ℝ) ≤ P0 := by
      have := mul_nonneg (show (0 : ℝ) ≤ 1369 / 10000 - z by linarith)
        (show (0 : ℝ) ≤ (7212 / 100 : ℝ) * (z + 1369 / 10000) - 88799 / 10000 by linarith)
      dsimp [P0] at *; nlinarith only [this]
    have hdiff_sq : A ^ 2 - B ^ 2 = (1 + z) *
        ((q0 ^ 2 - 1) * z * ((1202 / 100 : ℝ) * z + 302 / 100) ^ 2 + P0) := by
      dsimp [A, B, P0, z]; have hu2 := uVel_sq v; ring_nf; rw [hu2]; ring
    have hq_nn : 0 ≤ (q0 ^ 2 - 1) * z * ((1202 / 100 : ℝ) * z + 302 / 100) ^ 2 :=
      mul_nonneg (mul_nonneg (by nlinarith only [hq0_lo]) (sq_nonneg v)) (sq_nonneg _)
    have hq_ub : (q0 ^ 2 - 1) * z * ((1202 / 100 : ℝ) * z + 302 / 100) ^ 2 ≤ (1 / 250 : ℝ) := by
      have hz_ub : z * ((1202 / 100 : ℝ) * z + 302 / 100) ^ 2 ≤ 3 := by
        nlinarith only [hv2_lo, hv2_hi]
      have hq1 : q0 ^ 2 - 1 ≤ 1 / 999 := by linarith only [hq0_sq]
      rw [mul_assoc]
      exact le_trans (mul_le_mul hq1 hz_ub (by positivity) (by norm_num)) (by norm_num)
    have hsq : |A ^ 2 - B ^ 2| ≤ (16 / 100 : ℝ) := by
      have hmid_lo : -(14 / 100 : ℝ) ≤
          (q0 ^ 2 - 1) * z * ((1202 / 100 : ℝ) * z + 302 / 100) ^ 2 + P0 := by linarith
      have hmid_hi : (q0 ^ 2 - 1) * z * ((1202 / 100 : ℝ) * z + 302 / 100) ^ 2 + P0 ≤
          74 / 1000 := by linarith
      rw [hdiff_sq, abs_le]; constructor <;> nlinarith only [hv2_lo, hv2_hi, hmid_lo, hmid_hi]
    rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < A + B)] at hsq
    change |A - B| ≤ 3 / 50; nlinarith only [hsq, hA_lb, hB_lb, abs_nonneg (A - B)]
  have hc1_bd : c1 ≤ -(2 / 5 : ℝ) := by
    have h1 : (10 : ℝ) ≤ (v + vp) * ((1202 / 100 : ℝ) * (v ^ 2 + vp ^ 2) + 1203 / 100) := by
      nlinarith only [hv.1, hvp_mem.1, hv2_lo, hvp2_lo]
    have hneg : (499 / 100 : ℝ) ≤
        wp * (v + vp) * ((1202 / 100 : ℝ) * (v ^ 2 + vp ^ 2) + 1203 / 100) := by
      nlinarith only [h1, hwp_lo]
    have h2 : v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100) ≤ (173 / 100 : ℝ) := by
      nlinarith only [hv.1, hv.2, hv2_hi]
    have h3 : (1202 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 302 / 100 ≤ (796 / 100 : ℝ) := by
      nlinarith only [hv2_hi, hvp2_hi, hvvp_hi]
    have hpos_in : δu * (v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100)) +
        uVel vp * ((1202 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 302 / 100) ≤ 911 / 100 := by
      nlinarith only [h2, h3, hdu_lo, hdu_hi, hup_lo, hup_hi, hv.1, hv2_lo, hvp2_lo, hvvp_lo]
    have hpos_nn : 0 ≤ δu * (v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100)) +
        uVel vp * ((1202 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 302 / 100) := by
      have hv_nn : 0 ≤ v := by linarith [hv.1]
      have hvvp_nn : 0 ≤ v * vp := by linarith [hvvp_lo]
      have hdu_nn : 0 ≤ δu := by linarith [hdu_lo]
      have hup_nn : 0 ≤ uVel vp := by linarith [hup_lo]
      have hsq_nn : 0 ≤ v ^ 2 + v * vp + vp ^ 2 := by positivity
      positivity
    have hwq : wp * q0 ≤ (502 / 1000 : ℝ) := by nlinarith only [hwp_lo, hwp_hi, hq0_lo, hq0_hi]
    have hpos : wp * q0 * (δu * (v * ((1202 / 100 : ℝ) * v ^ 2 + 302 / 100)) +
        uVel vp * ((1202 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 302 / 100)) ≤ 458 / 100 := by
      nlinarith only [hwq, hpos_in, hpos_nn, hwp_lo, hq0_lo]
    have h4 : 0 ≤ (v + vp) * (1 + 2 * (v ^ 2 + vp ^ 2)) := by
      nlinarith only [hv.1, hvp_mem.1, hv2_lo, hvp2_lo]
    dsimp [c1]; linarith only [hneg, hpos, h4]
  let A_f (x : ℝ) := x * (301 / 100 + (298 / 100 : ℝ) * x ^ 2) / 3
  let B_f (x : ℝ) :=
    (302 / 100 : ℝ) * q0 * uVel x * x ^ 2 - x * ((302 / 100 : ℝ) * x ^ 2 + 301 / 100)
  let c4 := 4 * A_f v + 4 * (w + wp) * B_f v
  let c3 := 4 * wp * ((301 / 100 + (298 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2)) / 3) +
    4 * wp ^ 2 * ((302 / 100 : ℝ) * q0 * (δu * v ^ 2 + uVel vp * (v + vp)) -
      ((302 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 301 / 100))
  have hc2_fac : literalX2 q0 v w = c3 * Δv + c4 * Δw := by
    rw [show literalX2 q0 v w = literalX2 q0 v w - literalX2 q0 vp wp by rw [hX2, sub_zero]]
    dsimp [c3, c4, A_f, B_f, Δv, Δw]; simp only [literalX2_def]
    linear_combination 4 * wp ^ 2 * (302 / 100 : ℝ) * q0 * v ^ 2 * hdu_eq
  have hc4_bd : c4 ≤ -(9 / 10 : ℝ) := by
    have hqu : q0 * uVel v ≤ (1001 / 1000 : ℝ) * (1067 / 1000) := by
      nlinarith only [hq0_lo, hq0_hi, huv_lo, huv_hi]
    have hq_ub : (302 / 100 : ℝ) * q0 * uVel v * v ≤ (1194 / 1000 : ℝ) := by
      nlinarith only [hqu, hv.1, hv.2]
    have hBv : B_f v ≤ -(73 / 100 : ℝ) := by dsimp [B_f]; nlinarith only [hq_ub, hv.1, hv2_lo]
    have h4A : 4 * A_f v ≤ (169 / 100 : ℝ) := by dsimp [A_f]; nlinarith only [hv.1, hv.2, hv2_hi]
    dsimp [c4]; nlinarith only [hBv, h4A, hw.1, hwp_lo]
  have hc3_bd : |c3| ≤ (3 : ℝ) := by
    have hS2_lo : (3468 / 10000 : ℝ) ≤ v ^ 2 + v * vp + vp ^ 2 := by linarith
    have hS2_hi : v ^ 2 + v * vp + vp ^ 2 ≤ (4107 / 10000 : ℝ) := by linarith
    have hdu1 : (76 / 100 : ℝ) ≤ δu * v ^ 2 + uVel vp * (v + vp) := by
      nlinarith only [hdu_lo, hv2_lo, hup_lo, hv.1, hvp_gt]
    have hdu2 : δu * v ^ 2 + uVel vp * (v + vp) ≤ (84 / 100 : ℝ) := by
      have ha : δu * v ^ 2 ≤ 49 / 1000 := by nlinarith only [hdu_lo, hdu_hi, hv2_lo, hv2_hi]
      have hb : uVel vp * (v + vp) ≤ 79 / 100 := by
        nlinarith only [hup_lo, hup_hi, hv.1, hv.2, hvp_mem.1, hvp_mem.2]
      linarith
    have hT1_lo : (267 / 100 : ℝ) ≤
        4 * wp * ((301 / 100 + (298 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2)) / 3) := by
      nlinarith only [hwp_lo, hS2_lo]
    have hT1_hi : 4 * wp * ((301 / 100 + (298 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2)) / 3) ≤
        285 / 100 := by nlinarith only [hwp_hi, hwp_lo, hS2_hi]
    have hQ2_lo : -(196 / 100 : ℝ) ≤
        (302 / 100 : ℝ) * q0 * (δu * v ^ 2 + uVel vp * (v + vp)) -
          ((302 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 301 / 100) := by
      nlinarith only [hq0_lo, hdu1, hS2_hi]
    have hQ2_hi : (302 / 100 : ℝ) * q0 * (δu * v ^ 2 + uVel vp * (v + vp)) -
        ((302 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 301 / 100) ≤ -(151 / 100 : ℝ) := by
      nlinarith only [hq0_lo, hq0_hi, hdu1, hdu2, hS2_lo]
    have hwp2_lo : (99 / 100 : ℝ) ≤ 4 * wp ^ 2 := by nlinarith only [hwp_lo]
    have hwp2_hi : 4 * wp ^ 2 ≤ (101 / 100 : ℝ) := by nlinarith only [hwp_lo, hwp_hi]
    have hT2_lo : -(198 / 100 : ℝ) ≤ 4 * wp ^ 2 * ((302 / 100 : ℝ) * q0 *
        (δu * v ^ 2 + uVel vp * (v + vp)) -
          ((302 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 301 / 100)) :=
      by nlinarith only [hQ2_lo, hwp2_lo, hwp2_hi]
    have hT2_hi : 4 * wp ^ 2 * ((302 / 100 : ℝ) * q0 * (δu * v ^ 2 + uVel vp * (v + vp)) -
        ((302 / 100 : ℝ) * (v ^ 2 + v * vp + vp ^ 2) + 301 / 100)) ≤ -(149 / 100 : ℝ) := by
      nlinarith only [hQ2_hi, hwp2_lo]
    dsimp [c3]; rw [abs_le]; constructor <;> linarith only [hT1_lo, hT1_hi, hT2_lo, hT2_hi]
  rw [hc1_fac, hc2_fac]; exact quad_lyapunov_step hc1_bd hc4_bd hc2_bd hc3_bd

private lemma exists_forward_case2 {qt x₀ y₀ : ℝ} (hqt : qt ∈ Ioo (999 / 1000 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (37 / 100 : ℝ) (vMinus qt)) (hy₀ : y₀ ∈ Ioo (wEq x₀) (wUpper qt x₀)) :
    ∃ γF : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (literalX ((Real.sqrt qt)⁻¹)) univ (x₀, y₀) γF ∧
      Tendsto γF atTop (𝓝 (vPlus qt, wEq (vPlus qt))) ∧
      (∀ t ≥ 0, (34 / 100 : ℝ) ≤ (γF t).1 ∧ (45 / 100 : ℝ) ≤ (γF t).2) := by
  have hqt_o : qt ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hqt.1], hqt.2⟩
  let q0 := (Real.sqrt qt)⁻¹; let vp := vPlus qt; let wp := wEq vp; let vm := vMinus qt
  have hvp_lt : vp < 37 / 100 := by linarith [vPlus_lt_354 hqt_o hqt.1]
  let K_strip := wedgeStrip qt (37 / 100) vm; let W_max := max 1 (wUpper qt (37 / 100))
  let R_box : Set (ℝ × ℝ) := Icc (34 / 100 : ℝ) (37 / 100) ×ˢ Icc (45 / 100 : ℝ) W_max
  let B₀ : Set (ℝ × ℝ) := Icc (34 / 100 : ℝ) (37 / 100) ×ˢ Icc (45 / 100 : ℝ) 1
  have hR_box_inv {T : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
      (hz : ODE.IsLocalForwardODESol (literalX q0) univ z₀ T z) (hz₀ : z₀ ∈ R_box) :
      ∀ t ∈ Icc 0 T, z t ∈ R_box :=
    box_forward_invariant hz hz₀ (fun _ hw ↦ literalX1_left_edge hqt (by linarith [hw.1]))
      (fun _ hw ↦ literalX1_right_edge hqt hw.1) (fun _ hv ↦ literalX2_bot_edge hqt hv)
      (fun _ hv ↦ (literalX2_top_edge hqt hv (le_max_left _ _)).trans_lt
        (neg_lt_zero.mpr (by have : 1 ≤ W_max := le_max_left _ _; positivity)))
  have htrap : ∀ (T : ℝ), 0 ≤ T → ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (literalX q0) univ (x₀, y₀) T z →
      ∀ s ∈ Icc 0 T, z s ∈ K_strip ∪ R_box := by
    intro T _ z hz s hs
    by_cases hgt : ∀ r ∈ Ico 0 s, (37 / 100 : ℝ) < (z r).1
    · have hw := (wedge_invariance_while_gt hqt_o hvp_lt.le hx₀.1 hx₀.2 hy₀.1 hy₀.2
        (fun v hv ↦ literalX2_sub_upperSlope_literalX1_neg_case2 hqt ⟨hv.1.le, hv.2⟩) hz hs hgt).2
        s ⟨hs.1, le_rfl⟩
      exact Or.inl ⟨⟨hw.1, hw.2.1.trans hx₀.2.le⟩, hw.2.2⟩
    · push Not at hgt; obtain ⟨r₀, hr₀, hr₀_le⟩ := hgt
      obtain ⟨te, hte, hte_le, hgt_te⟩ :=
        exists_first_fst_le hz ⟨hr₀.1, hr₀.2.le.trans hs.2⟩ hx₀.1 hr₀_le
      have hte_T : te ∈ Icc 0 T := ⟨hte.1, hte.2.trans (hr₀.2.le.trans hs.2)⟩
      have hwe := (wedge_invariance_while_gt hqt_o hvp_lt.le hx₀.1 hx₀.2 hy₀.1 hy₀.2
        (fun v hv ↦ literalX2_sub_upperSlope_literalX1_neg_case2 hqt ⟨hv.1.le, hv.2⟩)
        hz hte_T hgt_te).2 te ⟨hte.1, le_rfl⟩
      have hzte_v : (z te).1 = 37 / 100 := le_antisymm hte_le hwe.1
      have hzte_R : z te ∈ R_box := ⟨⟨by linarith, by linarith⟩,
        (wEq_gt_45_100 (by norm_num)).le.trans (hzte_v ▸ hwe.2.2.1),
        (hzte_v ▸ hwe.2.2.2).trans (le_max_right _ _)⟩
      refine Or.inr ?_
      have hmem := hR_box_inv (hz.shift hte_T) hzte_R (s - te)
        ⟨sub_nonneg.mpr (hte.2.trans hr₀.2.le), by linarith [hs.2]⟩
      rwa [sub_add_cancel] at hmem
  obtain ⟨γF, hγF_sol, hγF_K2, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_literalX q0)
    ((isCompact_wedgeStrip hqt_o le_rfl).union (isCompact_Icc.prod isCompact_Icc))
    (subset_univ _) (Or.inl ⟨⟨hx₀.1.le, hx₀.2.le⟩, hy₀.1.le, hy₀.2.le⟩) htrap
  have hex_enter : ∃ te ≥ (0 : ℝ), γF te ∈ R_box := by
    by_contra hnot; push Not at hnot
    have hgt : ∀ t ≥ (0 : ℝ), (37 / 100 : ℝ) < (γF t).1 := fun t ht ↦ by
      rcases hγF_K2 t ht with hs | hr
      · refine lt_of_le_of_ne hs.1.1 fun heq ↦ hnot t ht ⟨⟨by linarith, by linarith⟩,
          (wEq_gt_45_100 (by norm_num)).le.trans (heq ▸ hs.2.1),
          (heq ▸ hs.2.2).trans (le_max_right _ _)⟩
      · exact (hnot t ht hr).elim
    exact not_stay_in_compact_strip hqt_o hvp_lt hx₀.1.le hx₀.2 hy₀.1.le hy₀.2.le hγF_sol
      fun t ht ↦ (wedge_invariance_while_gt hqt_o hvp_lt.le hx₀.1 hx₀.2 hy₀.1 hy₀.2
        (fun v hv ↦ literalX2_sub_upperSlope_literalX1_neg_case2 hqt ⟨hv.1.le, hv.2⟩)
        (hγF_sol.restrict_Icc (show 0 ≤ t + 1 by linarith)) ⟨by linarith, le_rfl⟩
        (fun r hr ↦ hgt r hr.1)).2 t ⟨ht, by linarith⟩
  obtain ⟨te, hte, hγte_R⟩ := hex_enter
  have hγ_R : ∀ t ≥ te, γF t ∈ R_box := fun t ht ↦ by
    have hmem := hR_box_inv ((hγF_sol.shift hte).restrict_Icc (sub_nonneg.mpr ht)) hγte_R (t - te)
      ⟨sub_nonneg.mpr ht, le_rfl⟩
    rwa [sub_add_cancel] at hmem
  have hex_B0 : ∃ t₂ ≥ te, γF t₂ ∈ B₀ := by
    by_contra hnot; push Not at hnot
    have h_gt1 : ∀ t ∈ Icc te (te + W_max), 1 < (γF t).2 := fun t ht ↦ by
      by_contra hle; exact hnot t ht.1 ⟨(hγ_R t ht.1).1, (hγ_R t ht.1).2.1, not_lt.mp hle⟩
    have hanti2 := antitoneOn_clm_add (c := 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (hγF_sol.continuousOn.mono fun _ h ↦ hte.trans h.1)
      (fun t ht ↦ hγF_sol.hasDerivAt (hte.trans_lt ht.1)) fun t ht ↦ by
        have htop := literalX2_top_edge hqt (hγ_R t ht.1.le).1 (h_gt1 t (Ioo_subset_Icc_self ht)).le
        have h1 : 1 ≤ (γF t).2 ^ 2 := by nlinarith [h_gt1 t (Ioo_subset_Icc_self ht)]
        simpa [literalX_def] using by linarith
    have hWnn : 0 ≤ W_max := zero_le_one.trans (le_max_left _ _)
    have hle := hanti2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp at hle; linarith [h_gt1 (te + W_max) ⟨by linarith, le_rfl⟩, hγte_R.2.2]
  obtain ⟨t₂, ht₂_ge, hγt₂_B0⟩ := hex_B0
  have hB0_inv : ∀ t ≥ t₂, γF t ∈ B₀ := fun t ht ↦ by
    have hmem := box_forward_invariant
      ((hγF_sol.shift (hte.trans ht₂_ge)).restrict_Icc (sub_nonneg.mpr ht)) hγt₂_B0
      (fun _ hw ↦ literalX1_left_edge hqt (by linarith [hw.1]))
      (fun _ hw ↦ literalX1_right_edge hqt hw.1) (fun _ hv ↦ literalX2_bot_edge hqt hv)
      (fun _ hv ↦ (literalX2_top_edge hqt hv le_rfl).trans_lt (by norm_num))
      (t - t₂) ⟨sub_nonneg.mpr ht, le_rfl⟩
    rwa [sub_add_cancel] at hmem
  let V : ℝ → ℝ := fun t ↦ ((γF t).1 - vp) ^ 2 + (1 / 20 : ℝ) * ((γF t).2 - wp) ^ 2
  have hcγ : ContinuousOn γF (Ici t₂) :=
    hγF_sol.continuousOn.mono (Ici_subset_Ici.mpr (hte.trans ht₂_ge))
  have hV_cont : ContinuousOn V (Ici t₂) :=
    (((continuous_fst.comp_continuousOn hcγ).sub continuousOn_const).pow 2).add
      (continuousOn_const.mul
        (((continuous_snd.comp_continuousOn hcγ).sub continuousOn_const).pow 2))
  have hV_d (t : ℝ) (ht : t ∈ Ici t₂) :
      HasDerivWithinAt V (2 * ((γF t).1 - vp) * literalX1 q0 (γF t).1 (γF t).2 +
        (1 / 10 : ℝ) * ((γF t).2 - wp) * literalX2 q0 (γF t).1 (γF t).2) (Ici t) t := by
    have hdz := hγF_sol.hasDerivWithinAt_Ici (hte.trans (ht₂_ge.trans ht))
    have h1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdz).sub_const vp
    have h2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hdz).sub_const wp
    exact (((h1.pow 2).add ((h2.pow 2).const_mul (1 / 20 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv (by simp [literalX_def]; ring)
  have hexp : Tendsto (fun t ↦ -(1 / 10 : ℝ) * (t - t₂)) atTop atBot :=
    tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr ⟨t₂ - 10 * B, fun t ht ↦ by linarith⟩
  have hV_tend : Tendsto V atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hexp))
      (eventually_ge_atTop t₂ |>.mono fun t _ ↦ by dsimp [V]; positivity)
      (eventually_ge_atTop t₂ |>.mono fun t ht ↦ ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        hV_cont hV_d (fun s hs ↦ lyapunov_B0_diss hqt (hB0_inv s hs).1 (hB0_inv s hs).2) ht)
  have hsq_lim {f : ℝ → ℝ} {c a : ℝ} (hc : 0 < c) (hle : ∀ t ≥ t₂, c * (f t - a) ^ 2 ≤ V t) :
      Tendsto f atTop (𝓝 a) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hV_tend (Iio_mem_nhds (by positivity : 0 < c * ε ^ 2)))
    refine ⟨max T t₂, fun t ht ↦ ?_⟩
    have hlt := (hle t ((le_max_right T t₂).trans ht)).trans_lt (hT t ((le_max_left T t₂).trans ht))
    have hsq : (f t - a) ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hlt hc.le
    rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith
  refine ⟨γF, hγF_sol, (hsq_lim one_pos fun t _ ↦ by
      dsimp [V]; linarith [sq_nonneg ((γF t).2 - wp)]).prodMk_nhds
    (hsq_lim (by norm_num : (0 : ℝ) < 1 / 20) fun t _ ↦ by
      dsimp [V]; linarith [sq_nonneg ((γF t).1 - vp)]), fun t ht ↦ ?_⟩
  rcases hγF_K2 t ht with hs | hr
  · have h34 : (34 / 100 : ℝ) ≤ (γF t).1 := (by norm_num : (34 / 100 : ℝ) ≤ 37 / 100).trans hs.1.1
    exact ⟨h34, (wEq_gt_45_100 h34).le.trans hs.2.1⟩
  · exact ⟨hr.1.1, hr.2.1⟩

end BoxAndCase2

/-! ### 5. Gluing, Lifting to 1+1D & 3+1D, and Literal Theorem 1(ii) Disproof -/

section Disproof

private lemma exists_profile2_literalCounterexample {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    ∃ ψhat : ℝ → ℝ × ℝ,
      IsDissipationProfile2 (3 / 4) 1 (1 / 100) (psiMinus qt) (psiPlus qt) ψhat := by
  let q0 := (Real.sqrt qt)⁻¹; let vm := vMinus qt; let vp := vPlus qt
  let vMin : ℝ := if qt ≤ (999 / 1000 : ℝ) then vp else (37 / 100 : ℝ)
  have hvMin_gt : (34 / 100 : ℝ) < vMin := by
    dsimp [vMin]; split_ifs <;> [linarith [vPlus_gt_3535 hqt]; norm_num]
  have hvMin_vp : vp ≤ vMin := by
    dsimp [vMin]; split_ifs with h999
    · exact le_rfl
    · linarith [vPlus_lt_354 hqt (lt_of_not_ge h999)]
  have hvMin_vm : vMin < vm := by
    dsimp [vMin]; split_ifs <;> [exact vPlus_lt_vMinus hqt; exact thirtySeven_lt_vMinus hqt]
  obtain ⟨x₀, y₀, hx₀, hy₀, γB, hγB_ic, hγB_0, hγB_bot, hγB_bd⟩ :=
    exists_backward_separatrix hqt hvMin_gt hvMin_vp hvMin_vm
  obtain ⟨γF, hγF_sol, hγF_top, hγF_bd⟩ :
      ∃ γF : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (literalX q0) univ (x₀, y₀) γF ∧
        Tendsto γF atTop (𝓝 (vp, wEq vp)) ∧
        (∀ t ≥ 0, (34 / 100 : ℝ) ≤ (γF t).1 ∧ (45 / 100 : ℝ) ≤ (γF t).2) := by
    by_cases h999 : qt ≤ (999 / 1000 : ℝ)
    · exact exists_forward_case1 ⟨hqt.1, h999⟩ (by simpa [vMin, h999] using hx₀) hy₀
    · exact exists_forward_case2 ⟨lt_of_not_ge h999, hqt.2⟩ (by simpa [vMin, h999] using hx₀) hy₀
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γF t else γB t
  have hγ_Ici : EqOn γ γF (Ici 0) := fun _ ht ↦ ite_eq_left ht
  have hγ_Iic : EqOn γ γB (Iic 0) := fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ by simp [γ, h, hγF_sol.apply_zero, hγB_0])
      fun hlt ↦ ite_eq_right (not_le.mpr hlt)
  have hγ_ode : ∀ τ : ℝ, HasDerivAt γ (literalX q0 (γ τ)) τ := fun τ ↦ by
    rcases lt_trichotomy τ 0 with hτ | rfl | hτ
    · exact (((hγB_ic τ hτ.le).hasDerivAt (Iic_mem_nhds hτ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hτ) fun _ hs ↦ hγ_Iic hs.le)).congr_deriv
        (by dsimp; rw [hγ_Iic hτ.le])
    · have h1 : HasDerivWithinAt γ (literalX q0 (γ 0)) (Iic 0) 0 :=
        ((hγB_ic 0 le_rfl).congr hγ_Iic (hγ_Iic le_rfl)).congr_deriv (by dsimp; rw [hγ_Iic le_rfl])
      have h2 : HasDerivWithinAt γ (literalX q0 (γ 0)) (Ici 0) 0 :=
        ((hγF_sol.hasDerivWithinAt le_rfl).congr hγ_Ici (hγ_Ici le_rfl)).congr_deriv
          (by rw [hγ_Ici le_rfl])
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h1.union h2
    · exact ((hγF_sol.hasDerivAt hτ).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hτ) fun _ hs ↦ hγ_Ici hs.le)).congr_deriv
        (by rw [hγ_Ici hτ.le])
  exact isDissipationProfile2_of_literalX_integralCurve hqt hγ_ode
    (fun τ ↦ (le_or_gt 0 τ).elim (fun h ↦ hγ_Ici h ▸ (hγF_bd τ h).1)
      fun h ↦ hγ_Iic h.le ▸ (hγB_bd τ h.le).1)
    (fun τ ↦ (le_or_gt 0 τ).elim (fun h ↦ hγ_Ici h ▸ (hγF_bd τ h).2)
      fun h ↦ hγ_Iic h.le ▸ (hγB_bd τ h.le).2)
    (hγB_bot.congr' (Eventually.mono (eventually_le_atBot 0) fun _ ht ↦ (hγ_Iic ht).symm))
    (hγF_top.congr' (Eventually.mono (eventually_ge_atTop 0) fun _ ht ↦ (hγ_Ici ht).symm))

/-- **Every 1+1D standing Lax shock admits a dissipation profile at `(3 / 4, 1, 1 / 100)`**. -/
theorem exists_dissipationProfile2_standing_literalCounterexample {ψm ψp : ℝ × ℝ}
    (hshock : IsStandingLaxShock2 ψm ψp) :
    ∃ ψhat : ℝ → ℝ × ℝ, IsDissipationProfile2 (3 / 4) 1 (1 / 100) ψm ψp ψhat := by
  rcases isStandingLaxShock2_iff.mp hshock with hright | hleft
  · obtain ⟨qt, a, hqt, ha, rfl, rfl, _⟩ := exists_qtilde_of_isRightMovingLaxShock2 hright
    obtain ⟨ψhat, hprof⟩ := exists_profile2_literalCounterexample hqt
    exact ⟨_, isDissipationProfile2_smul ha hprof⟩
  · have hr : IsRightMovingLaxShock2 (reflect2 ψp) (reflect2 ψm) := by
      rw [reflect2_def, reflect2_def]; exact isLeftMovingLaxShock2_iff.mp hleft
    obtain ⟨qt, a, hqt, ha, hp_eq, hm_eq, _⟩ := exists_qtilde_of_isRightMovingLaxShock2 hr
    obtain ⟨ψhat, hprof⟩ := exists_profile2_literalCounterexample hqt
    have hprof_sc := isDissipationProfile2_smul ha hprof
    rw [← hp_eq, ← hm_eq] at hprof_sc
    have hprof_ref := isDissipationProfile2_leftMoving_of_rightMoving hprof_sc
      (isRightMovingLaxShock2_iff.mp hr).2.2.1
    rw [reflect2_reflect2, reflect2_reflect2] at hprof_ref; exact ⟨_, hprof_ref⟩

/-- **Every 3+1D Lax shock admits a dissipation profile at `(3 / 4, 1, 1 / 100)`**. -/
theorem exists_dissipationProfile4_literalCounterexample {ξ ψm ψp : Fin 4 → ℝ}
    (hshock : IsLaxShock4 ξ ψm ψp) :
    ∃ ψhat : ℝ → Fin 4 → ℝ, IsDissipationProfile4 (3 / 4) 1 (1 / 100) ξ ψm ψp ψhat := by
  rcases (isLaxShock4_def _ _ _).mp hshock with ⟨Λ, c, φm, φp, hΛ, hc, hξ, rfl, rfl, hrlax⟩
  obtain ⟨φhat, hprof2⟩ := exists_dissipationProfile2_standing_literalCounterexample
    (isStandingLaxShock2_iff.mpr (Or.inl hrlax))
  exact ⟨_, isDissipationProfile4_of_isDissipationProfile2 hΛ hc hξ hprof2⟩

/-- **Case 1 Disproof of literal Theorem 1(ii)** (`(1.14)` `IsLiteralStrictlyCausal`): at
`(η, μ, ν) = (3 / 4, 1, 1 / 100)` (`0 < η`, `0 < μ`, `0 < ν`, `nuStar (3 / 4) 1 = 3`,
`IsLiteralStrictlyCausal (3 / 4) 1 (1 / 100)`), **every** `qt ∈ (3 / 4, 1)` right-moving shock
`(psiMinus qt, psiPlus qt)`, **every** 1+1D standing Lax shock `IsStandingLaxShock2`, and
**every** 3+1D Lax shock `IsLaxShock4` (in particular an explicit Rankine–Hugoniot Lax shock
witness at `qt = 4 / 5`) admits a global `C¹` dissipation profile. -/
theorem theorem1_part_ii_literal_disproof :
    let η : ℝ := 3 / 4; let μ : ℝ := 1; let ν : ℝ := 1 / 100
    0 < η ∧ 0 < μ ∧ 0 < ν ∧ IsLiteralStrictlyCausal η μ ν ∧
      (∀ qt ∈ Ioo (3 / 4 : ℝ) 1,
        ∃ ψhat : ℝ → ℝ × ℝ, IsDissipationProfile2 η μ ν (psiMinus qt) (psiPlus qt) ψhat) ∧
      (∀ {ψm ψp : ℝ × ℝ}, IsStandingLaxShock2 ψm ψp →
        ∃ ψhat : ℝ → ℝ × ℝ, IsDissipationProfile2 η μ ν ψm ψp ψhat) ∧
      (∀ {ξ ψm ψp : Fin 4 → ℝ}, IsLaxShock4 ξ ψm ψp →
        ∃ ψhat : ℝ → Fin 4 → ℝ, IsDissipationProfile4 η μ ν ξ ψm ψp ψhat) ∧
      (∃ ξ ψm ψp : Fin 4 → ℝ, IsRankineHugoniot4 ξ ψm ψp ∧ IsLaxShock4 ξ ψm ψp ∧
        ∃ ψhat : ℝ → Fin 4 → ℝ, IsDissipationProfile4 η μ ν ξ ψm ψp ψhat) := by
  intro η μ ν
  have hnu : nuStar η μ = 3 := by rw [nuStar_eq_div (by norm_num) (by norm_num)]; norm_num [η, μ]
  have hlsc : IsLiteralStrictlyCausal η μ ν := by
    rw [isLiteralStrictlyCausal_iff, hnu]; norm_num [η, μ, ν]
  have hqt45 : (4 / 5 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := by norm_num
  let ψm4 : Fin 4 → ℝ := ![(psiMinus (4 / 5)).1, (psiMinus (4 / 5)).2, 0, 0]
  let ψp4 : Fin 4 → ℝ := ![(psiPlus (4 / 5)).1, (psiPlus (4 / 5)).2, 0, 0]
  have hrh4 : IsRankineHugoniot4 ![0, 1, 0, 0] ψm4 ψp4 := by
    rw [isRankineHugoniot4_def]
    refine ⟨embed_mem_stateCone4_iff.mpr (psiMinus_mem_futureCone _),
      embed_mem_stateCone4_iff.mpr (psiPlus_mem_futureCone _),
      fun heq ↦ psiMinus_ne_psiPlus hqt45
        (Prod.ext (by simpa [ψm4, ψp4] using congrFun heq 0)
          (by simpa [ψm4, ψp4] using congrFun heq 1)), fun α ↦ ?_⟩
    have hfl : stressFlux2 (psiMinus (4 / 5)) = stressFlux2 (psiPlus (4 / 5)) :=
      (stressFlux2_psiMinus hqt45).trans (stressFlux2_psiPlus hqt45).symm
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, zero_mul, zero_add, one_mul]
    fin_cases α <;> simp [ψm4, ψp4, stressEnergy4_embed_0_1, stressEnergy4_embed_1_1,
      stressEnergy4_embed_2_1, stressEnergy4_embed_3_1, hfl]
  have hlax4 : IsLaxShock4 ![0, 1, 0, 0] ψm4 ψp4 := isLaxShock4_def _ _ _ ▸
    ⟨1, 1, psiMinus (4 / 5), psiPlus (4 / 5), isOrthochronousLorentz4_one, one_pos,
      fun β ↦ by fin_cases β <;> simp [Matrix.one_apply],
      (Matrix.one_mulVec _).symm, (Matrix.one_mulVec _).symm,
      isRightMovingLaxShock2_psiMinus_psiPlus hqt45⟩
  exact ⟨by norm_num, by norm_num, by norm_num, hlsc,
    fun _ hqt ↦ exists_profile2_literalCounterexample hqt,
    fun h ↦ exists_dissipationProfile2_standing_literalCounterexample h,
    fun h ↦ exists_dissipationProfile4_literalCounterexample h,
    ⟨![0, 1, 0, 0], ψm4, ψp4, hrh4, hlax4, exists_dissipationProfile4_literalCounterexample hlax4⟩⟩

end Disproof

end Papers.arxiv_2103_16661
