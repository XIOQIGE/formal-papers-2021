module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation
   in Soma", arXiv:2109.14095 (v1), https://arxiv.org/abs/2109.14095. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_14095.Kernels
public import Papers.arxiv_2109_14095.Model
public import Papers.arxiv_2109_14095.PoincareAgmon
public import Papers.arxiv_2109_14095.TargetSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target-System Lyapunov Derivative Identities and Lemma 1 (`\eqref{vdotbound}`)

Formalization of Section 4.3 (moving-boundary Reynolds transport, exact Lyapunov time derivatives
`\eqref{V1dot-2}`, `\eqref{A-3-2:V2dot2-1}`, `\eqref{V3dot}`, and Lemma 1 `\eqref{vdotbound}`) of
Cenk Demir, Shumon Koga, and Miroslav Krstic, *Neuron Growth Control by PDE Backstepping: Axon
Length Regulation by Tubulin Flux Actuation in Soma* (`arXiv:2109.14095v1`,
`final_CDC_draft.tex`).

## Main declarations

- **Mixed partial & moving-boundary Reynolds transport**:
  `hasDerivWithinAt_spatial_of_hasFDerivWithinAt_mixed`, `hasDerivWithinAt_reynolds_half_sq`.
- **Target-system Lyapunov derivatives**:
  `hasDerivWithinAt_lyapunovV1`, `hasDerivWithinAt_lyapunovV2`,
  `hasDerivWithinAt_lyapunovV2_add_left`, `hasDerivWithinAt_lyapunovV3`,
  `hasDerivWithinAt_lyapunovTotal`, `continuousOn_lyapunovTotal`.
- **Lemma 1 (``)**:
  `lemmaOneAlpha`, `lemmaOneAlpha_def`, `lemmaOneAlpha_pos`,
  `lyapunov_vdot_bound_pointwise`, `lyapunov_vdot_bound_lemma1`.

## Source correspondence

- Section 4.3 (``--``, lines 567--706):
  `hasDerivWithinAt_lyapunovV1` (`\eqref{V1dot-2}`), `hasDerivWithinAt_lyapunovV2` and
  `hasDerivWithinAt_lyapunovV2_add_left` (`\eqref{A-3-2:V2dot2-1}`),
  `hasDerivWithinAt_lyapunovV3` (`\eqref{V3dot}`), `lemmaOneAlpha`,
  `lyapunov_vdot_bound_pointwise`, and `lyapunov_vdot_bound_lemma1` (`\eqref{vdotbound}`).

## Formalization Notes

In `final_CDC_draft.tex`, line 608 prints `-\dot{l}(t) \int_0^{l(t)} F_x w_x\, dx` in
`\eqref{A-3-2:V2dot2-1}` (while `\eqref{A-3-2:V2dot2-4}` and `\eqref{dotVwalpha}` use the
consistent `+` sign from `\eqref{tar-PDE}` with `+\dot{l}(t) F(x, X(t))`), line 597 writes
`2g + D / (4 \bar{l})` in `\alpha` while `\eqref{poincare-1}` (line 546) uses `\bar{l}^2`, and
line 626 scales `d_2` inversely with `a` rather than `\gamma D`. The parameter thresholds in
`lyapunov_vdot_bound_pointwise` enforce `\alpha \le 2g + D / (4\bar{l}^2)` and handle arbitrary
`a \le \gamma D`.
-/

public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open Function (uncurry)
open ContinuousLinearMap (fst snd)
open scoped Matrix

/-! ### 1. Mixed Partial Symmetry and Moving-Boundary Reynolds Transport -/

section CalculusTransport

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc' {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) :
    ∫ x in a..b, g' x = g b - g a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg
    (fun y hy ↦ (hd y (mem_Icc_of_Ioo hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
    (hg'.intervalIntegrable_of_Icc hab)

private lemma integral_mul_deriv_eq_sub {u u' v v' : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hu : ContinuousOn u (Icc 0 l)) (hu' : ContinuousOn u' (Icc 0 l))
    (hdu : ∀ x ∈ Icc 0 l, HasDerivWithinAt u (u' x) (Icc 0 l) x)
    (hv : ContinuousOn v (Icc 0 l)) (hv' : ContinuousOn v' (Icc 0 l))
    (hdv : ∀ x ∈ Icc 0 l, HasDerivWithinAt v (v' x) (Icc 0 l) x) :
    ∫ x in (0 : ℝ)..l, u x * v' x = u l * v l - u 0 * v 0 - ∫ x in (0 : ℝ)..l, u' x * v x := by
  have hsum : ∫ x in (0 : ℝ)..l, (u' x * v x + u x * v' x) = u l * v l - u 0 * v 0 :=
    integral_eq_sub_of_hasDerivWithinAt_Icc' hl (hu.mul hv) ((hu'.mul hv).add (hu.mul hv'))
      fun x hx ↦ (hdu x hx).mul (hdv x hx)
  rw [intervalIntegral.integral_add (f := fun x ↦ u' x * v x) (g := fun x ↦ u x * v' x)
    ((hu'.mul hv).intervalIntegrable_of_Icc (μ := volume) hl)
    ((hu.mul hv').intervalIntegrable_of_Icc (μ := volume) hl)] at hsum
  linarith

private lemma exists_deriv_eq_sub_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hgd : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) :
    ∃ c ∈ Icc a b, g b - g a = g' c * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by ring⟩
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg
      fun x hx ↦ (hgd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact ⟨c, Ioo_subset_Icc_self hc, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma exists_deriv_eq_sub_uIcc {g g' : ℝ → ℝ} {t τ : ℝ}
    (hg : ContinuousOn g (uIcc t τ))
    (hgd : ∀ s ∈ uIcc t τ, HasDerivWithinAt g (g' s) (uIcc t τ) s) :
    ∃ c ∈ uIcc t τ, g τ - g t = g' c * (τ - t) := by
  rcases le_total t τ with hle | hle
  · rw [uIcc_of_le hle] at hg hgd ⊢; exact exists_deriv_eq_sub_Icc hle hg hgd
  · rw [uIcc_of_ge hle] at hg hgd ⊢
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_sub_Icc hle hg hgd
    exact ⟨c, hc, by linarith⟩

private lemma hasDerivWithinAt_time_slice {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    {x : ℝ} {S : Set ℝ} (hmaps : Set.MapsTo (fun s ↦ (x, s)) S (spacetimeDomain l))
    {s : ℝ} (hs : s ∈ S) : HasDerivWithinAt (fun r ↦ f x r) (ft x s) S s := by
  have hγ : HasDerivWithinAt (fun r ↦ (x, r)) ((0 : ℝ), (1 : ℝ)) S s :=
    (hasDerivWithinAt_const s S x).prodMk (hasDerivWithinAt_id s S)
  refine ((hf (x, s) (hmaps hs)).comp_hasDerivWithinAt s hγ hmaps).congr_deriv ?_
  simp [smul_eq_mul]

private lemma exists_deriv_eq_sub_time_slice {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry f) (spacetimeDomain l))
    (hf_deriv : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    {x t τ : ℝ} (hmaps : Set.MapsTo (fun s ↦ (x, s)) (uIcc t τ) (spacetimeDomain l)) :
    ∃ c ∈ uIcc t τ, f x τ - f x t = ft x c * (τ - t) :=
  exists_deriv_eq_sub_uIcc
    (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
    fun _ hs ↦ hasDerivWithinAt_time_slice hf_deriv hmaps hs

private lemma hasDerivWithinAt_space_Icc {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : b ≤ l τ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ f y τ) (fx x τ) (Icc a b) x := by
  have hmaps : Set.MapsTo (fun y ↦ (y, τ)) (Icc a b) (spacetimeDomain l) :=
    fun _ hy ↦ ⟨hτ, ha.trans hy.1, hy.2.trans hb⟩
  have hγ : HasDerivWithinAt (fun y ↦ (y, τ)) ((1 : ℝ), (0 : ℝ)) (Icc a b) x :=
    (hasDerivWithinAt_id x (Icc a b)).prodMk (hasDerivWithinAt_const x (Icc a b) τ)
  refine ((hf (x, τ) (hmaps hx)).comp_hasDerivWithinAt x hγ hmaps).congr_deriv ?_
  simp [smul_eq_mul]

private lemma continuousOn_space_Icc {l : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (uncurry f) (spacetimeDomain l))
    {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : b ≤ l τ) :
    ContinuousOn (fun y ↦ f y τ) (Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hy ↦ ⟨hτ, ha.trans hy.1, hy.2.trans hb⟩

private lemma hasDerivWithinAt_of_bound {φ : ℝ → ℝ} {φ' : ℝ} {S : Set ℝ} {t : ℝ}
    (hS : S ∈ nhdsWithin t (Set.Ici 0))
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ S, |τ - t| < ρ →
      |φ τ - φ t - (τ - t) * φ'| ≤ ε * |τ - t|) :
    HasDerivWithinAt φ φ' (Set.Ici 0) t := by
  refine (hasDerivWithinAt_iff_tendsto.2 ?_).mono_of_mem_nhdsWithin hS
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, hle⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨ρ, hρ, fun {τ} hτS hdist ↦ ?_⟩
  simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs, smul_eq_mul]
  rcases eq_or_ne τ t with rfl | hne
  · simp [hε]
  · have hpos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    calc |τ - t|⁻¹ * |φ τ - φ t - (τ - t) * φ'|
        ≤ |τ - t|⁻¹ * ((ε / 2) * |τ - t|) := mul_le_mul_of_nonneg_left
          (hle τ hτS (by simpa [Real.dist_eq] using hdist)) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := half_lt_self hε

private lemma hasDerivWithinAt_bound_of_hasDeriv {l : ℝ → ℝ} {t l' : ℝ}
    (hl : HasDerivWithinAt l l' (Set.Ici 0) t) :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Set.Ici 0, |τ - t| < ρ →
      |l τ - l t - (τ - t) * l'| ≤ η * |τ - t| := by
  intro η hη
  obtain ⟨ρ, hρ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hasDerivWithinAt_iff_tendsto.1 hl) η hη
  refine ⟨ρ, hρ, fun τ hτ hdist ↦ ?_⟩
  rcases eq_or_ne τ t with rfl | hne
  · simp
  · have hpos : 0 < |τ - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hbd := hlt hτ (by simpa [Real.dist_eq] using hdist)
    simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
      smul_eq_mul] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd.le hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith [mul_comm |τ - t| η]

private lemma abs_sub_le_of_mem_uIcc {c t τ : ℝ} (hc : c ∈ uIcc t τ) : |c - t| ≤ |τ - t| := by
  rw [mem_uIcc] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith

private lemma uIcc_subset_Icc {a b t τ : ℝ} (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    uIcc t τ ⊆ Icc a b := fun _ hs ↦ by
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ht.1.trans h1, h2.trans hτ.2⟩
  · exact ⟨hτ.1.trans h1, h2.trans ht.2⟩

private lemma exists_closed_Icc_nhds {l : ℝ → ℝ} (hl_cont : ContinuousOn l (Set.Ici 0))
    {t bound : ℝ} (ht : 0 ≤ t) (hbound : bound < l t) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ Icc a b ∈ nhdsWithin t (Set.Ici 0) ∧
      ∀ τ ∈ Icc a b, bound < l τ := by
  obtain ⟨u, hu_open, hut, hu_sub⟩ :=
    mem_nhdsWithin.1 ((hl_cont t ht).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hbound))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hu_open t hut
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ_pos
  have hδ'_lt : δ' < δ := half_lt_self hδ_pos
  refine ⟨max 0 (t - δ'), t + δ', le_max_left _ _, max_le ht (by linarith), by linarith, ?_, ?_⟩
  · refine mem_nhdsWithin.2 ⟨Ioo (t - δ') (t + δ'), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
    rintro τ ⟨⟨h1, h2⟩, h3⟩; exact ⟨max_le h3 h1.le, h2.le⟩
  · intro τ hτ
    have h1 : t - δ' ≤ τ := (le_max_right 0 (t - δ')).trans hτ.1
    have hdist : dist τ t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.2]
    exact hu_sub ⟨hball hdist, (le_max_left 0 (t - δ')).trans hτ.1⟩

private lemma hasDerivWithinAt_intervalIntegral_fixed {l : ℝ → ℝ} {g gx gt : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (uncurry g) (spacetimeDomain l))
    (hgt_cont : ContinuousOn (uncurry gt) (spacetimeDomain l))
    (hg_deriv : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry g)
      (gx q.1 q.2 • fst ℝ ℝ ℝ + gt q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    (hl_cont : ContinuousOn l (Set.Ici 0)) {t x : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x)
    (hxt : x < l t) :
    HasDerivWithinAt (fun τ ↦ ∫ y in (0 : ℝ)..x, g y τ) (∫ y in (0 : ℝ)..x, gt y t)
      (Set.Ici 0) t := by
  obtain ⟨a, b, ha0, hat, htb, hS_mem, hS_lt⟩ := exists_closed_Icc_nhds hl_cont ht hxt
  let S : Set ℝ := Icc a b
  have hS_sub : S ⊆ Set.Ici 0 := fun τ hτ ↦ ha0.trans hτ.1
  have hK_sub : Icc 0 x ×ˢ S ⊆ spacetimeDomain l := fun q hq ↦
    ⟨hS_sub hq.2, hq.1.1, hq.1.2.trans (hS_lt q.2 hq.2).le⟩
  have hgt_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hgt_cont.mono hK_sub)
  refine hasDerivWithinAt_of_bound hS_mem fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / (x + 1)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.1 hgt_uc ε₁ (div_pos hε (by positivity))
  refine ⟨ρ, hρ_pos, fun τ hτ hdist ↦ ?_⟩
  have hdiff_pt : ∀ y ∈ Icc 0 x, |g y τ - g y t - (τ - t) * gt y t| ≤ ε₁ * |τ - t| := by
    intro y hy
    have hmaps : Set.MapsTo (fun s ↦ (y, s)) (uIcc t τ) (spacetimeDomain l) :=
      fun _ hs ↦ hK_sub ⟨hy, uIcc_subset_Icc ⟨hat, htb⟩ hτ hs⟩
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_sub_time_slice hg_cont hg_deriv hmaps
    have hcdist : dist (y, c) (y, t) < ρ := by
      simpa [Prod.dist_eq, Real.dist_eq] using (abs_sub_le_of_mem_uIcc hc).trans_lt hdist
    have hgt_err : |gt y c - gt y t| < ε₁ := by
      simpa [Real.dist_eq] using
        hρ (y, c) ⟨hy, uIcc_subset_Icc ⟨hat, htb⟩ hτ hc⟩ (y, t) ⟨hy, hat, htb⟩ hcdist
    rw [hEq, show gt y c * (τ - t) - (τ - t) * gt y t = (gt y c - gt y t) * (τ - t) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hgt_err.le (abs_nonneg _)
  have hint_τ : IntervalIntegrable (fun y ↦ g y τ) volume 0 x :=
    (continuousOn_space_Icc hg_cont (hS_sub hτ) le_rfl (hS_lt τ hτ).le).intervalIntegrable_of_Icc
      hx0
  have hint_t : IntervalIntegrable (fun y ↦ g y t) volume 0 x :=
    (continuousOn_space_Icc hg_cont ht le_rfl hxt.le).intervalIntegrable_of_Icc hx0
  have hint_gt : IntervalIntegrable (fun y ↦ gt y t) volume 0 x :=
    (continuousOn_space_Icc hgt_cont ht le_rfl hxt.le).intervalIntegrable_of_Icc hx0
  rw [← intervalIntegral.integral_sub hint_τ hint_t, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint_τ.sub hint_t) (hint_gt.const_mul (τ - t))]
  have hmono := intervalIntegral.integral_mono_on hx0
    ((hint_τ.sub hint_t).sub (hint_gt.const_mul (τ - t))).abs intervalIntegrable_const hdiff_pt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc |∫ y in (0 : ℝ)..x, (g y τ - g y t - (τ - t) * gt y t)|
      ≤ x * (ε₁ * |τ - t|) :=
        (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hx0).trans hmono
    _ ≤ (x + 1) * ε₁ * |τ - t| := by
        have hnn : 0 ≤ ε₁ * |τ - t| := mul_nonneg (div_pos hε (by positivity)).le (abs_nonneg _)
        nlinarith
    _ = ε * |τ - t| := by dsimp only [ε₁]; field_simp [(by linarith : x + 1 ≠ 0)]

/-- **Mixed partial derivative symmetry on a moving-boundary domain**: for any
`IsClassicalAxonFieldOn l f fx ft fxx fxt` with `ContinuousOn l (Set.Ici 0)`, `0 ≤ t`, and
`0 < l t`, the spatial slice `y ↦ ft y t` is differentiable within `[0, l t]` with derivative
`fxt x t` at every `x ∈ [0, l t]`. -/
theorem hasDerivWithinAt_spatial_of_hasFDerivWithinAt_mixed
    {l : ℝ → ℝ} {f fx ft fxx fxt : ℝ → ℝ → ℝ}
    (hf : IsClassicalAxonFieldOn l f fx ft fxx fxt)
    (hl_cont : ContinuousOn l (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) (hl_pos : 0 < l t)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (l t)) :
    HasDerivWithinAt (fun y ↦ ft y t) (fxt x t) (Set.Icc 0 (l t)) x := by
  have hint_eq_Ico : ∀ y ∈ Set.Ico 0 (l t), ft y t - ft 0 t = ∫ z in (0 : ℝ)..y, fxt z t := by
    intro y hy
    obtain ⟨u, hu_open, hut, hu_sub⟩ := mem_nhdsWithin.1
      ((hl_cont t ht).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hy.2))
    let S : Set ℝ := u ∩ Set.Ici 0
    have hS_mem : S ∈ nhdsWithin t (Set.Ici 0) := mem_nhdsWithin.2 ⟨u, hu_open, hut, fun _ h ↦ h⟩
    have hFTC_eq : ∀ τ ∈ S, f y τ - f 0 τ = ∫ z in (0 : ℝ)..y, fx z τ := fun τ hτ ↦
      (integral_eq_sub_of_hasDerivWithinAt_Icc' hy.1
        (continuousOn_space_Icc hf.continuousOn_u hτ.2 le_rfl (hu_sub hτ).le)
        (continuousOn_space_Icc hf.continuousOn_ux hτ.2 le_rfl (hu_sub hτ).le)
        fun z hz ↦ hasDerivWithinAt_space_Icc (fun _ hq ↦ hf.hasFDerivWithinAt_u hq)
          hτ.2 le_rfl (hu_sub hτ).le hz).symm
    have hd_lhs := hasDerivWithinAt_intervalIntegral_fixed hf.continuousOn_ux hf.continuousOn_uxt
      (fun _ hq ↦ hf.hasFDerivWithinAt_ux hq) hl_cont ht hy.1 hy.2
    have hmaps_y : Set.MapsTo (fun τ ↦ (y, τ)) S (spacetimeDomain l) :=
      fun _ hτ ↦ ⟨hτ.2, hy.1, (hu_sub hτ).le⟩
    have hmaps_0 : Set.MapsTo (fun τ ↦ ((0 : ℝ), τ)) S (spacetimeDomain l) :=
      fun _ hτ ↦ ⟨hτ.2, le_rfl, hy.1.trans (hu_sub hτ).le⟩
    have hd_rhs : HasDerivWithinAt (fun τ ↦ f y τ - f 0 τ) (ft y t - ft 0 t) (Set.Ici 0) t :=
      ((hasDerivWithinAt_time_slice (fun _ hq ↦ hf.hasFDerivWithinAt_u hq) hmaps_y ⟨hut, ht⟩).sub
        (hasDerivWithinAt_time_slice (fun _ hq ↦ hf.hasFDerivWithinAt_u hq) hmaps_0
          ⟨hut, ht⟩)).mono_of_mem_nhdsWithin hS_mem
    have hd_lhs' := hd_lhs.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hS_mem hFTC_eq)
      (hFTC_eq t ⟨hut, ht⟩)
    exact (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ hd_rhs hd_lhs'
  let g : ℝ → ℝ := fun z ↦ fxt (max 0 (min z (l t))) t
  have hg_cont : Continuous g :=
    hf.continuousOn_uxt.comp_continuous
      ((continuous_const.max (continuous_id.min continuous_const)).prodMk continuous_const)
      fun _ ↦ ⟨ht, le_max_left 0 _, max_le hl_pos.le (min_le_right _ (l t))⟩
  have hg_eq_on : ∀ y ∈ Set.Icc 0 (l t), ∫ z in (0 : ℝ)..y, g z = ∫ z in (0 : ℝ)..y, fxt z t :=
    fun y hy ↦ intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le hy.1] at hz; simp [g, min_eq_left (hz.2.trans hy.2), max_eq_right hz.1]
  have hint_eq_Icc : ∀ y ∈ Set.Icc 0 (l t), ft y t - ft 0 t = ∫ z in (0 : ℝ)..y, fxt z t := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · have : (nhdsWithin (l t) (Set.Ico 0 (l t))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ico hl_pos.ne]; exact ⟨hl_pos.le, le_rfl⟩)
      have hF1 : ContinuousOn (fun y ↦ ft y t - ft 0 t) (Set.Icc 0 (l t)) :=
        (continuousOn_space_Icc hf.continuousOn_ut ht le_rfl le_rfl).sub continuousOn_const
      have hF2 : ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..y, g z) (Set.Icc 0 (l t)) :=
        (continuous_iff_continuousAt.2 fun y ↦
          (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 y)
            (hg_cont.stronglyMeasurableAtFilter _ _)
            hg_cont.continuousAt).continuousAt).continuousOn
      have h1 := ((hF1 (l t) ⟨hl_pos.le, le_rfl⟩).mono Ico_subset_Icc_self).tendsto
      have h2 := (((hF2 (l t) ⟨hl_pos.le, le_rfl⟩).mono Ico_subset_Icc_self).tendsto).congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ by
          rw [hg_eq_on z (Ico_subset_Icc_self hz), ← hint_eq_Ico z hz])
      rw [← hg_eq_on (l t) ⟨hl_pos.le, le_rfl⟩]; exact tendsto_nhds_unique h1 h2
    · exact hint_eq_Ico y ⟨hy.1, hlt⟩
  have hderiv_g := ((hasDerivWithinAt_const x (Set.Icc 0 (l t)) (ft 0 t)).add
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).hasDerivWithinAt).congr_deriv
    (by ring)
  have hgx : g x = fxt x t := by simp [g, min_eq_left hx.2, max_eq_right hx.1]
  refine (hgx ▸ hderiv_g).congr (fun y hy ↦ ?_) ?_
  · simp only [Pi.add_apply]; rw [hg_eq_on y hy, ← hint_eq_Icc y hy]; ring
  · simp only [Pi.add_apply]; rw [hg_eq_on x hx, ← hint_eq_Icc x hx]; ring

private lemma reynolds_box_mapsTo {l : ℝ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a)
    (hS_pos : ∀ τ ∈ Icc a b, 0 < l τ) :
    Set.MapsTo (fun p : ℝ × ℝ ↦ (l p.2 * p.1, p.2)) (Icc 0 1 ×ˢ Icc a b) (spacetimeDomain l) :=
  fun ⟨_, _⟩ ⟨hy, hτ⟩ ↦
    ⟨ha0.trans hτ.1, mul_nonneg (hS_pos _ hτ).le hy.1, by nlinarith [(hS_pos _ hτ).le, hy.2]⟩

private lemma reynolds_box_compact {l : ℝ → ℝ} (hl_cont : ContinuousOn l (Set.Ici 0))
    {a b : ℝ} (ha0 : 0 ≤ a) :
    IsCompact ((fun p : ℝ × ℝ ↦ (l p.2 * p.1, p.2)) '' (Icc 0 1 ×ˢ Icc a b)) := by
  have hS : Icc a b ⊆ Set.Ici 0 := fun _ hτ ↦ ha0.trans hτ.1
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc 0 1 ×ˢ Icc a b) := continuousOn_snd
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((((hl_cont.mono hS).comp h2 fun _ h ↦ h.2).mul continuousOn_fst).prodMk h2)

private lemma reynolds_linear_pt_bound {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry f) (spacetimeDomain l))
    (hfx_cont : ContinuousOn (uncurry fx) (spacetimeDomain l))
    (hft_cont : ContinuousOn (uncurry ft) (spacetimeDomain l))
    (hf_deriv : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    (hl_cont : ContinuousOn l (Set.Ici 0)) {t l' a b : ℝ}
    (ha0 : 0 ≤ a) (ht_mem : t ∈ Icc a b) (hS_pos : ∀ τ ∈ Icc a b, 0 < l τ)
    (hl : HasDerivWithinAt l l' (Set.Ici 0) t)
    {Mfx : ℝ} (hMfx : ∀ q ∈ (fun p : ℝ × ℝ ↦ (l p.2 * p.1, p.2)) '' (Icc 0 1 ×ˢ Icc a b),
      ‖uncurry fx q‖ ≤ Mfx) (hMfx_nn : 0 ≤ Mfx) :
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Icc a b, |τ - t| < ρ →
      ∀ y ∈ Icc (0 : ℝ) 1,
        |f (l τ * y) τ - f (l t * y) t -
          (τ - t) * (l' * y * fx (l t * y) t + ft (l t * y) t)| ≤ ε₀ * |τ - t| := by
  let S : Set ℝ := Icc a b
  have hS_sub : S ⊆ Set.Ici 0 := fun _ hτ ↦ ha0.trans hτ.1
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (l p.2 * p.1, p.2)
  have hΦ_maps := reynolds_box_mapsTo ha0 hS_pos
  have hK_compact : IsCompact (Φ '' (Icc 0 1 ×ˢ S)) := reynolds_box_compact hl_cont ha0
  have hfx_uc := hK_compact.uniformContinuousOn_of_continuous (hfx_cont.mono hΦ_maps.image_subset)
  have hft_uc := hK_compact.uniformContinuousOn_of_continuous (hft_cont.mono hΦ_maps.image_subset)
  intro ε₀ hε₀
  let C_l : ℝ := |l'| + 1
  have hC_l : 0 < C_l := by positivity
  let η₁ : ℝ := min 1 (ε₀ / (4 * (Mfx + 1)))
  let η₂ : ℝ := ε₀ / (4 * (3 * C_l + 1))
  obtain ⟨ρ_l, hρ_l, hl_bd⟩ := hasDerivWithinAt_bound_of_hasDeriv hl η₁
    (lt_min one_pos (div_pos hε₀ (by positivity)))
  obtain ⟨ρ_fx, hρ_fx, hfx_bd⟩ := Metric.uniformContinuousOn_iff.1 hfx_uc η₂ (by positivity)
  obtain ⟨ρ_ft, hρ_ft, hft_bd⟩ := Metric.uniformContinuousOn_iff.1 hft_uc (ε₀ / 4) (by positivity)
  refine ⟨min ρ_l (min ρ_fx ρ_ft / (C_l + 1)),
    lt_min hρ_l (div_pos (lt_min hρ_fx hρ_ft) (by positivity)), fun τ hτ hdist y hy ↦ ?_⟩
  have hρ1 : |τ - t| < ρ_l := hdist.trans_le (min_le_left _ _)
  have hρ2 : |τ - t| < min ρ_fx ρ_ft / (C_l + 1) := hdist.trans_le (min_le_right _ _)
  have huIcc_sub : uIcc t τ ⊆ S := uIcc_subset_Icc ht_mem hτ
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_uIcc.exists_isMinOn
    ⟨t, left_mem_uIcc⟩ ((hl_cont.mono hS_sub).mono huIcc_sub)
  let m : ℝ := l s₀
  have hs₀_S : s₀ ∈ S := huIcc_sub hs₀_mem
  have hm_pos : 0 < m := hS_pos s₀ hs₀_S
  have hl_lip : ∀ s ∈ S, |s - t| ≤ |τ - t| → |l s - l t| ≤ C_l * |τ - t| := fun s hs hst ↦ by
    have h1 := hl_bd s (hS_sub hs) (hst.trans_lt hρ1)
    have h2 : |l s - l t| - |(s - t) * l'| ≤ |l s - l t - (s - t) * l'| :=
      abs_sub_abs_le_abs_sub _ _
    have hη1 : η₁ ≤ 1 := min_le_left _ _
    rw [abs_mul, mul_comm |s - t|] at h2
    calc |l s - l t| ≤ (|l'| + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
      _ ≤ C_l * |τ - t| := mul_le_mul_of_nonneg_left hst hC_l.le
  have hlτ_diff := hl_lip τ hτ le_rfl
  have hm_diff := hl_lip s₀ hs₀_S (abs_sub_le_of_mem_uIcc hs₀_mem)
  have hlτ_m : l τ - m ≤ 2 * C_l * |τ - t| := by
    linarith [le_abs_self (l τ - l t), neg_abs_le (m - l t), hm_diff]
  have hlt_m : l t - m ≤ C_l * |τ - t| :=
    (le_abs_self _).trans ((abs_sub_comm (l t) m).symm ▸ hm_diff)
  have hmy_nn : 0 ≤ m * y := mul_nonneg hm_pos.le hy.1
  have hlτy_le : l τ * y ≤ l τ := mul_le_of_le_one_right (hS_pos τ hτ).le hy.2
  have hlty_le : l t * y ≤ l t := mul_le_of_le_one_right (hS_pos t ht_mem).le hy.2
  obtain ⟨z₁, hz₁, hEq₁⟩ := exists_deriv_eq_sub_Icc
    (mul_le_mul_of_nonneg_right (hs₀_min right_mem_uIcc) hy.1)
    (continuousOn_space_Icc hf_cont (hS_sub hτ) hmy_nn hlτy_le)
    fun _ hz ↦ hasDerivWithinAt_space_Icc hf_deriv (hS_sub hτ) hmy_nn hlτy_le hz
  obtain ⟨z₂, hz₂, hEq₂⟩ := exists_deriv_eq_sub_Icc
    (mul_le_mul_of_nonneg_right (hs₀_min left_mem_uIcc) hy.1)
    (continuousOn_space_Icc hf_cont (hS_sub ht_mem) hmy_nn hlty_le)
    fun _ hz ↦ hasDerivWithinAt_space_Icc hf_deriv (hS_sub ht_mem) hmy_nn hlty_le hz
  have hmaps_m : Set.MapsTo (fun s ↦ (m * y, s)) (uIcc t τ) (spacetimeDomain l) := fun _ hs ↦
    ⟨hS_sub (huIcc_sub hs), hmy_nn, (mul_le_of_le_one_right hm_pos.le hy.2).trans (hs₀_min hs)⟩
  obtain ⟨c, hc, hEq₃⟩ := exists_deriv_eq_sub_time_slice hf_cont hf_deriv hmaps_m
  have mem_K : ∀ {z s : ℝ}, s ∈ S → 0 ≤ z → z ≤ l s → (z, s) ∈ Φ '' (Icc 0 1 ×ˢ S) :=
    fun {z s} hs hz0 hzl ↦
      ⟨(z / l s, s), ⟨⟨div_nonneg hz0 (hS_pos s hs).le, (div_le_one (hS_pos s hs)).2 hzl⟩, hs⟩,
        by simp [Φ, mul_div_cancel₀ _ (hS_pos s hs).ne']⟩
  have hdist_box : ∀ {z u : ℝ}, m * y ≤ z → z ≤ u * y → |u - l t| ≤ C_l * |τ - t| →
      |z - l t * y| ≤ C_l * |τ - t| := fun {z u} hzlo hzhi hu ↦ by
    have hm_le : -(C_l * |τ - t|) ≤ m - l t := by linarith [neg_abs_le (m - l t), hm_diff]
    have hu_le : u - l t ≤ C_l * |τ - t| := (le_abs_self _).trans hu
    have hCnn : 0 ≤ C_l * |τ - t| := mul_nonneg hC_l.le (abs_nonneg _)
    rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2]
  have hprod_lt : ∀ {a₁ a₂ b₁ b₂ d₁ : ℝ}, |a₁ - a₂| ≤ C_l * |τ - t| → |b₁ - b₂| ≤ |τ - t| →
      0 < d₁ → |τ - t| < d₁ / (C_l + 1) → dist (a₁, b₁) (a₂, b₂) < d₁ := by
    intro a₁ a₂ b₁ b₂ d₁ ha hb hd1 hdt
    have hlt1 : (C_l + 1) * |τ - t| < d₁ :=
      (mul_lt_mul_of_pos_left hdt (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨ha.trans_lt (by nlinarith [abs_nonneg (τ - t)]),
      hb.trans_lt (by nlinarith [abs_nonneg (τ - t), hC_l])⟩
  have hlty_K : (l t * y, t) ∈ Φ '' (Icc 0 1 ×ˢ S) := ⟨(y, t), ⟨hy, ht_mem⟩, rfl⟩
  have hfx1_err : |fx z₁ τ - fx (l t * y) t| < η₂ := by
    simpa [Real.dist_eq] using hfx_bd (z₁, τ)
      (mem_K hτ (hmy_nn.trans hz₁.1) (hz₁.2.trans hlτy_le)) (l t * y, t) hlty_K
      (hprod_lt (hdist_box hz₁.1 hz₁.2 hlτ_diff) le_rfl hρ_fx
        (hρ2.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))))
  have hfx2_err : |fx z₂ t - fx (l t * y) t| < η₂ := by
    simpa [Real.dist_eq] using hfx_bd (z₂, t)
      (mem_K ht_mem (hmy_nn.trans hz₂.1) (hz₂.2.trans hlty_le)) (l t * y, t) hlty_K
      (hprod_lt (hdist_box hz₂.1 hz₂.2 (by rw [sub_self, abs_zero]; positivity))
        (by rw [sub_self, abs_zero]; exact abs_nonneg _) hρ_fx
        (hρ2.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))))
  have hft_err : |ft (m * y) c - ft (l t * y) t| < ε₀ / 4 := by
    simpa [Real.dist_eq] using hft_bd (m * y, c)
      (mem_K (huIcc_sub hc) hmy_nn ((mul_le_of_le_one_right hm_pos.le hy.2).trans (hs₀_min hc)))
      (l t * y, t) hlty_K
      (hprod_lt (hdist_box le_rfl (mul_le_mul_of_nonneg_right (hs₀_min left_mem_uIcc) hy.1)
        (by rw [sub_self, abs_zero]; positivity)) (abs_sub_le_of_mem_uIcc hc) hρ_ft
        (hρ2.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))))
  have hdecomp : f (l τ * y) τ - f (l t * y) t -
        (τ - t) * (l' * y * fx (l t * y) t + ft (l t * y) t) =
      (l τ - l t - (τ - t) * l') * y * fx (l t * y) t +
      (l τ - m) * y * (fx z₁ τ - fx (l t * y) t) -
      (l t - m) * y * (fx z₂ t - fx (l t * y) t) +
      (τ - t) * (ft (m * y) c - ft (l t * y) t) := by
    have hsp : f (l τ * y) τ - f (l t * y) t =
        (f (l τ * y) τ - f (l s₀ * y) τ) + (f (m * y) τ - f (m * y) t) -
        (f (l t * y) t - f (l s₀ * y) t) := by dsimp only [m]; ring
    rw [hsp, hEq₁, hEq₂, hEq₃]; dsimp only [m]; ring
  have hfx_bd0 : |fx (l t * y) t| ≤ Mfx := by simpa [Real.norm_eq_abs] using hMfx _ hlty_K
  have ht1 : |(l τ - l t - (τ - t) * l') * y * fx (l t * y) t| ≤ (ε₀ / 4) * |τ - t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hy.1]
    have h1 : |l τ - l t - (τ - t) * l'| * y ≤ η₁ * |τ - t| :=
      (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)).trans
        (by simpa only [mul_one] using hl_bd τ (hS_sub hτ) hρ1)
    have hη1 : η₁ * Mfx ≤ ε₀ / 4 :=
      (mul_le_mul (min_le_right _ _) (by linarith : Mfx ≤ Mfx + 1) hMfx_nn (by positivity)).trans_eq
        (by field_simp [(by linarith : Mfx + 1 ≠ 0)])
    exact ((mul_le_mul h1 hfx_bd0 (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hη1 (abs_nonneg _))
  have hterm_fx : ∀ {u z s C : ℝ}, 0 ≤ u - m → u - m ≤ C * |τ - t| →
      |fx z s - fx (l t * y) t| < η₂ →
      |(u - m) * y * (fx z s - fx (l t * y) t)| ≤ C * η₂ * |τ - t| :=
    fun {u z s C} hm_le hu hfx ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hy.1, abs_of_nonneg hm_le]
      have h1 : (u - m) * y ≤ C * |τ - t| :=
        (mul_le_mul_of_nonneg_left hy.2 hm_le).trans ((mul_one (u - m)).symm ▸ hu)
      exact (mul_le_mul h1 hfx.le (abs_nonneg _) (hm_le.trans hu)).trans_eq (by ring)
  have ht2 := hterm_fx (sub_nonneg.mpr (hs₀_min right_mem_uIcc)) hlτ_m hfx1_err
  have ht3 := hterm_fx (sub_nonneg.mpr (hs₀_min left_mem_uIcc)) hlt_m hfx2_err
  have ht4 : |(τ - t) * (ft (m * y) c - ft (l t * y) t)| ≤ (ε₀ / 4) * |τ - t| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hft_err.le (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hη2_bd : 3 * C_l * η₂ ≤ ε₀ / 2 := by
    dsimp only [η₂]
    exact (mul_le_mul_of_nonneg_right (by linarith : 3 * C_l ≤ 3 * C_l + 1)
      (by positivity)).trans (by field_simp [(by positivity : 3 * C_l + 1 ≠ 0)]; linarith)
  have htri (x₁ x₂ x₃ x₄ : ℝ) : |x₁ + x₂ - x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := by
    rw [sub_eq_add_neg]
    linarith [abs_add_le (x₁ + x₂ + -x₃) x₄, abs_add_le (x₁ + x₂) (-x₃), abs_add_le x₁ x₂,
      abs_neg x₃]
  rw [hdecomp]
  exact (htri _ _ _ _).trans
    ((by linarith : _ ≤ (ε₀ / 4 + 3 * C_l * η₂ + ε₀ / 4) * |τ - t|).trans
      ((by gcongr : (ε₀ / 4 + 3 * C_l * η₂ + ε₀ / 4) * |τ - t| ≤
        (ε₀ / 4 + ε₀ / 2 + ε₀ / 4) * |τ - t|).trans_eq (by ring)))

private lemma reynolds_unit_integral_hasDerivWithinAt {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry f) (spacetimeDomain l))
    (hfx_cont : ContinuousOn (uncurry fx) (spacetimeDomain l))
    (hft_cont : ContinuousOn (uncurry ft) (spacetimeDomain l))
    (hf_deriv : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    (hl_cont : ContinuousOn l (Set.Ici 0)) {t l' a b : ℝ}
    (ha0 : 0 ≤ a) (ht_mem : t ∈ Icc a b) (hS_mem : Icc a b ∈ nhdsWithin t (Set.Ici 0))
    (hS_pos : ∀ τ ∈ Icc a b, 0 < l τ) (hl : HasDerivWithinAt l l' (Set.Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ ∫ y in (0 : ℝ)..1, (1 / 2) * f (l τ * y) τ ^ 2)
      (∫ y in (0 : ℝ)..1, f (l t * y) t * (l' * y * fx (l t * y) t + ft (l t * y) t))
      (Set.Ici 0) t := by
  let S : Set ℝ := Icc a b
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (l p.2 * p.1, p.2)
  have hΦ_maps := reynolds_box_mapsTo ha0 hS_pos
  have hK_compact : IsCompact (Φ '' (Icc 0 1 ×ˢ S)) := reynolds_box_compact hl_cont ha0
  have hK_ne : (Φ '' (Icc 0 1 ×ˢ S)).Nonempty :=
    ⟨Φ (0, t), ⟨(0, t), ⟨⟨le_rfl, zero_le_one⟩, ht_mem⟩, rfl⟩⟩
  obtain ⟨Mf, hMf⟩ := hK_compact.exists_bound_of_continuousOn (hf_cont.mono hΦ_maps.image_subset)
  obtain ⟨Mfx, hMfx⟩ := hK_compact.exists_bound_of_continuousOn (hfx_cont.mono hΦ_maps.image_subset)
  obtain ⟨Mft, hMft⟩ := hK_compact.exists_bound_of_continuousOn (hft_cont.mono hΦ_maps.image_subset)
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (hMf _ hK_ne.some_mem)
  have hMfx_nn : 0 ≤ Mfx := (norm_nonneg _).trans (hMfx _ hK_ne.some_mem)
  have hMft_nn : 0 ≤ Mft := (norm_nonneg _).trans (hMft _ hK_ne.some_mem)
  have hlin_pt := reynolds_linear_pt_bound hf_cont hfx_cont hft_cont hf_deriv hl_cont
    ha0 ht_mem hS_pos hl hMfx hMfx_nn
  refine hasDerivWithinAt_of_bound hS_mem fun ε hε ↦ ?_
  let ε₀ : ℝ := min 1 (ε / (2 * (Mf + 1)))
  let C_B : ℝ := 1 + (|l'| + 1) * Mfx + Mft
  have hC_B : 0 < C_B := by positivity
  obtain ⟨ρ₁, hρ₁, hlin⟩ := hlin_pt ε₀ (lt_min one_pos (div_pos hε (by positivity)))
  refine ⟨min ρ₁ (ε / (C_B ^ 2 + 1)), lt_min hρ₁ (div_pos hε (by positivity)), fun τ hτ hdist ↦ ?_⟩
  have hρ1 : |τ - t| < ρ₁ := hdist.trans_le (min_le_left _ _)
  have hρ2 : |τ - t| < ε / (C_B ^ 2 + 1) := hdist.trans_le (min_le_right _ _)
  have hpt_err : ∀ y ∈ Icc (0 : ℝ) 1,
      |(1 / 2) * f (l τ * y) τ ^ 2 - (1 / 2) * f (l t * y) t ^ 2 -
        (τ - t) * (f (l t * y) t * (l' * y * fx (l t * y) t + ft (l t * y) t))| ≤
        ε * |τ - t| := fun y hy ↦ by
    have hlty_K : (l t * y, t) ∈ Φ '' (Icc 0 1 ×ˢ S) := ⟨(y, t), ⟨hy, ht_mem⟩, rfl⟩
    have hf_bd0 : |f (l t * y) t| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf _ hlty_K
    have hfx_bd0 : |fx (l t * y) t| ≤ Mfx := by simpa [Real.norm_eq_abs] using hMfx _ hlty_K
    have hft_bd0 : |ft (l t * y) t| ≤ Mft := by simpa [Real.norm_eq_abs] using hMft _ hlty_K
    let B : ℝ := f (l τ * y) τ - f (l t * y) t
    let D : ℝ := l' * y * fx (l t * y) t + ft (l t * y) t
    have hD_bd : |D| ≤ (|l'| + 1) * Mfx + Mft := by
      have h1 : |l' * y * fx (l t * y) t| ≤ (|l'| + 1) * Mfx := by
        rw [abs_mul, abs_mul, abs_of_nonneg hy.1]
        exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hy.2) hfx_bd0 (abs_nonneg _)
          (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (by linarith) hMfx_nn)
      exact (abs_add_le _ _).trans (add_le_add h1 hft_bd0)
    have hB_bd : |B| ≤ C_B * |τ - t| := by
      have h1 := abs_sub_abs_le_abs_sub B ((τ - t) * D)
      have hε₀_le : ε₀ ≤ 1 := min_le_left _ _
      have hB_err := hlin τ hτ hρ1 y hy
      rw [abs_mul] at h1
      calc |B| ≤ ε₀ * |τ - t| + |τ - t| * |D| := by linarith
        _ ≤ 1 * |τ - t| + |τ - t| * ((|l'| + 1) * Mfx + Mft) := by gcongr
        _ = C_B * |τ - t| := by dsimp [C_B]; ring
    have hterm1 : |f (l t * y) t * (B - (τ - t) * D)| ≤ (ε / 2) * |τ - t| := by
      rw [abs_mul]
      have hMf_ε : Mf * ε₀ ≤ ε / 2 :=
        (mul_le_mul (by linarith : Mf ≤ Mf + 1) (min_le_right _ _) (by positivity)
          (by positivity)).trans_eq (by field_simp [(by linarith : Mf + 1 ≠ 0)])
      exact ((mul_le_mul hf_bd0 (hlin τ hτ hρ1 y hy) (abs_nonneg _) hMf_nn).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right hMf_ε (abs_nonneg _))
    have hterm2 : |(1 / 2) * B ^ 2| ≤ (ε / 2) * |τ - t| := by
      rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
      have h1 : C_B ^ 2 * |τ - t| ≤ (C_B ^ 2 + 1) * (ε / (C_B ^ 2 + 1)) :=
        mul_le_mul (by linarith) hρ2.le (abs_nonneg _) (by positivity)
      calc (1 / 2) * |B| ^ 2 ≤ (1 / 2) * (C_B * |τ - t|) ^ 2 := by gcongr
        _ = (1 / 2) * (C_B ^ 2 * |τ - t|) * |τ - t| := by ring
        _ ≤ (1 / 2) * ((C_B ^ 2 + 1) * (ε / (C_B ^ 2 + 1))) * |τ - t| := by gcongr
        _ = (ε / 2) * |τ - t| := by field_simp [(by positivity : C_B ^ 2 + 1 ≠ 0)]
    rw [show (1 / 2) * f (l τ * y) τ ^ 2 - (1 / 2) * f (l t * y) t ^ 2 -
          (τ - t) * (f (l t * y) t * D) = f (l t * y) t * (B - (τ - t) * D) + (1 / 2) * B ^ 2
        by dsimp only [B]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hc_scale : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (uncurry g) (spacetimeDomain l) →
      ∀ s ∈ S, ContinuousOn (fun y ↦ g (l s * y) s) (Icc 0 1) := fun hg s hs ↦
    hg.comp ((continuous_id.const_mul (l s)).prodMk continuous_const).continuousOn
      fun y hy ↦ by simpa [Φ] using hΦ_maps (x := (y, s)) ⟨hy, hs⟩
  have hint_τ : IntervalIntegrable (fun y ↦ (1 / 2) * f (l τ * y) τ ^ 2) volume 0 1 :=
    (((hc_scale hf_cont τ hτ).pow 2).const_mul (1 / 2)).intervalIntegrable_of_Icc zero_le_one
  have hint_t : IntervalIntegrable (fun y ↦ (1 / 2) * f (l t * y) t ^ 2) volume 0 1 :=
    (((hc_scale hf_cont t ht_mem).pow 2).const_mul (1 / 2)).intervalIntegrable_of_Icc zero_le_one
  have hint_D : IntervalIntegrable (fun y ↦
      f (l t * y) t * (l' * y * fx (l t * y) t + ft (l t * y) t)) volume 0 1 :=
    ((hc_scale hf_cont t ht_mem).mul
      (((continuousOn_const.mul continuousOn_id).mul (hc_scale hfx_cont t ht_mem)).add
        (hc_scale hft_cont t ht_mem))).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hint_τ hint_t, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint_τ.sub hint_t) (hint_D.const_mul (τ - t))]
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hint_τ.sub hint_t).sub (hint_D.const_mul (τ - t))).abs intervalIntegrable_const hpt_err
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  exact (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans hmono

private lemma hasDerivWithinAt_reynolds_half_sq_of_hasFDerivWithinAt
    {l : ℝ → ℝ} {f fx ft : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry f) (spacetimeDomain l))
    (hfx_cont : ContinuousOn (uncurry fx) (spacetimeDomain l))
    (hft_cont : ContinuousOn (uncurry ft) (spacetimeDomain l))
    (hf_deriv : ∀ q ∈ spacetimeDomain l, HasFDerivWithinAt (uncurry f)
      (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    (hl_cont : ContinuousOn l (Set.Ici 0)) {t l' : ℝ} (ht : 0 ≤ t) (hl_pos : 0 < l t)
    (hl : HasDerivWithinAt l l' (Set.Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2) * ∫ x in (0 : ℝ)..(l τ), f x τ ^ 2)
      ((1 / 2) * l' * f (l t) t ^ 2 + ∫ x in (0 : ℝ)..(l t), f x t * ft x t)
      (Set.Ici 0) t := by
  obtain ⟨a, b, ha0, hat, htb, hS_mem, hS_half⟩ :=
    exists_closed_Icc_nhds hl_cont ht (half_lt_self hl_pos)
  have hS_pos : ∀ τ ∈ Icc a b, 0 < l τ := fun τ hτ ↦ lt_trans (half_pos hl_pos) (hS_half τ hτ)
  have hI_deriv := reynolds_unit_integral_hasDerivWithinAt hf_cont hfx_cont hft_cont hf_deriv
    hl_cont ha0 ⟨hat, htb⟩ hS_mem hS_pos hl
  let I : ℝ → ℝ := fun τ ↦ ∫ y in (0 : ℝ)..1, (1 / 2) * f (l τ * y) τ ^ 2
  let I' : ℝ := ∫ y in (0 : ℝ)..1, f (l t * y) t * (l' * y * fx (l t * y) t + ft (l t * y) t)
  have hEq_on : ∀ τ ∈ Icc a b, (1 / 2) * ∫ x in (0 : ℝ)..(l τ), f x τ ^ 2 = l τ * I τ :=
    fun τ hτ ↦ by
      have hcov := intervalIntegral.integral_comp_mul_left (fun x ↦ f x τ ^ 2)
        (hS_pos τ hτ).ne' (a := 0) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcov
      dsimp only [I]; rw [intervalIntegral.integral_const_mul, hcov]; field_simp [(hS_pos τ hτ).ne']
  have hderiv_val : l' * I t + l t * I' =
      (1 / 2) * l' * f (l t) t ^ 2 + ∫ x in (0 : ℝ)..(l t), f x t * ft x t := by
    have hc_t : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (uncurry g) (spacetimeDomain l) →
        ContinuousOn (fun y ↦ g (l t * y) t) (Icc 0 1) := fun hg ↦
      hg.comp ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨ht, mul_nonneg hl_pos.le hy.1, mul_le_of_le_one_right hl_pos.le hy.2⟩
    have hint_A : IntervalIntegrable (fun y ↦ (1 / 2) * f (l t * y) t ^ 2) volume 0 1 :=
      (continuousOn_const.mul ((hc_t hf_cont).pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hint_B : IntervalIntegrable (fun y ↦ y * l t * f (l t * y) t * fx (l t * y) t)
        volume 0 1 :=
      (((continuousOn_id.mul continuousOn_const).mul (hc_t hf_cont)).mul
        (hc_t hfx_cont)).intervalIntegrable_of_Icc zero_le_one
    have hint_D : IntervalIntegrable (fun y ↦ l t * (f (l t * y) t * ft (l t * y) t))
        volume 0 1 :=
      ((hc_t hf_cont).mul (hc_t hft_cont)).intervalIntegrable_of_Icc zero_le_one |>.const_mul (l t)
    have hsplit : l t * I' =
        (l' * ∫ y in (0 : ℝ)..1, (y * l t * f (l t * y) t * fx (l t * y) t)) +
        (l t * ∫ y in (0 : ℝ)..1, (f (l t * y) t * ft (l t * y) t)) := by
      have hc : ∫ y in (0 : ℝ)..1,
          l t * (f (l t * y) t * (l' * y * fx (l t * y) t + ft (l t * y) t)) =
          ∫ y in (0 : ℝ)..1, (l' * (y * l t * f (l t * y) t * fx (l t * y) t) +
            l t * (f (l t * y) t * ft (l t * y) t)) :=
        intervalIntegral.integral_congr fun y _ ↦ by ring
      dsimp only [I']
      rw [← intervalIntegral.integral_const_mul, hc,
        intervalIntegral.integral_add (hint_B.const_mul l') hint_D,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcov1 : l t * ∫ y in (0 : ℝ)..1, (f (l t * y) t * ft (l t * y) t) =
        ∫ x in (0 : ℝ)..(l t), f x t * ft x t := by
      have hcov := intervalIntegral.integral_comp_mul_left (fun x ↦ f x t * ft x t) hl_pos.ne'
        (a := 0) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcov
      rw [hcov, ← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul]
    have hIBP : ∫ y in (0 : ℝ)..1,
        ((1 / 2) * f (l t * y) t ^ 2 + y * l t * f (l t * y) t * fx (l t * y) t) =
        (1 / 2) * f (l t) t ^ 2 := by
      have hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun z ↦ (1 / 2) * z * f (l t * z) t ^ 2)
          ((1 / 2) * f (l t * y) t ^ 2 + y * l t * f (l t * y) t * fx (l t * y) t)
          (Icc 0 1) y := fun y hy ↦ by
        have hlin : HasDerivWithinAt (fun z ↦ l t * z) (l t) (Icc 0 1) y := by
          simpa using (hasDerivWithinAt_id y (Icc 0 1)).const_mul (l t)
        have hmaps_lin : Set.MapsTo (fun z ↦ l t * z) (Icc 0 1) (Icc 0 (l t)) := fun z hz ↦
          ⟨mul_nonneg hl_pos.le hz.1, mul_le_of_le_one_right hl_pos.le hz.2⟩
        have hcomp := ((hasDerivWithinAt_space_Icc hf_deriv ht le_rfl le_rfl
          (hmaps_lin hy)).comp y hlin hmaps_lin).congr_deriv (mul_comm _ _)
        refine (((hasDerivWithinAt_id y (Icc 0 1)).const_mul (1 / 2 : ℝ)).mul
          (hcomp.pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Function.comp_def, id_eq, Pi.pow_apply]; ring
      have hFTC := integral_eq_sub_of_hasDerivWithinAt_Icc' zero_le_one
        ((continuousOn_const.mul continuousOn_id).mul ((hc_t hf_cont).pow 2))
        ((continuousOn_const.mul ((hc_t hf_cont).pow 2)).add
          (((continuousOn_id.mul continuousOn_const).mul (hc_t hf_cont)).mul (hc_t hfx_cont)))
        hd
      simp only [Pi.mul_apply, Pi.pow_apply] at hFTC; simpa using hFTC
    rw [hsplit, hcov1]
    have hadd : I t + ∫ y in (0 : ℝ)..1, (y * l t * f (l t * y) t * fx (l t * y) t) =
        ∫ y in (0 : ℝ)..1, ((1 / 2) * f (l t * y) t ^ 2 +
          y * l t * f (l t * y) t * fx (l t * y) t) := by
      dsimp only [I]; exact (intervalIntegral.integral_add hint_A hint_B).symm
    calc l' * I t + (l' * (∫ y in (0 : ℝ)..1, y * l t * f (l t * y) t * fx (l t * y) t) +
          ∫ x in (0 : ℝ)..(l t), f x t * ft x t)
        = l' * (I t + ∫ y in (0 : ℝ)..1, y * l t * f (l t * y) t * fx (l t * y) t) +
          ∫ x in (0 : ℝ)..(l t), f x t * ft x t := by ring
      _ = (1 / 2) * l' * f (l t) t ^ 2 + ∫ x in (0 : ℝ)..(l t), f x t * ft x t := by
          rw [hadd, hIBP]; ring
  refine ((hl.mul hI_deriv).congr_deriv hderiv_val).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hS_mem hEq_on) (hEq_on t ⟨hat, htb⟩)

/-- **Moving-boundary Reynolds transport theorem for $\frac{1}{2} \int_0^{l(t)} f(x, t)^2\,dx$**:
for `IsClassicalAxonFieldOn l f fx ft fxx fxt` with `ContinuousOn l (Set.Ici 0)`, `0 ≤ t`,
`0 < l t`, and `HasDerivWithinAt l l' (Set.Ici 0) t`, the time derivative within `[0, ∞)` is
`\frac{1}{2} l' f(l(t), t)^2 + \int_0^{l(t)} f(x, t) f_t(x, t)\, dx`. -/
theorem hasDerivWithinAt_reynolds_half_sq
    {l : ℝ → ℝ} {f fx ft fxx fxt : ℝ → ℝ → ℝ}
    (hf : IsClassicalAxonFieldOn l f fx ft fxx fxt)
    (hl_cont : ContinuousOn l (Set.Ici 0)) {t l' : ℝ} (ht : 0 ≤ t) (hl_pos : 0 < l t)
    (hl : HasDerivWithinAt l l' (Set.Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2) * ∫ x in (0 : ℝ)..(l τ), f x τ ^ 2)
      ((1 / 2) * l' * f (l t) t ^ 2 + ∫ x in (0 : ℝ)..(l t), f x t * ft x t)
      (Set.Ici 0) t :=
  hasDerivWithinAt_reynolds_half_sq_of_hasFDerivWithinAt hf.continuousOn_u hf.continuousOn_ux
    hf.continuousOn_ut (fun _ hq ↦ hf.hasFDerivWithinAt_u hq) hl_cont ht hl_pos hl

end CalculusTransport

/-! ### 2. Exact Time Derivatives of the Target-System Lyapunov Functional -/

section LyapunovDerivatives

private lemma continuous_targetForcingVec (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (targetForcingVec p K) := by
  rw [show targetForcingVec p K = fun s ↦ phiKernelDeriv p K s +
      ((1 / p.D) * (phiKernel p K s ⬝ᵥ p.vecB)) • p.vecC from funext (targetForcingVec_def p K)]
  exact (continuous_phiKernelDeriv p K).add
    ((continuous_const.mul ((continuous_phiKernel p K).dotProduct continuous_const)).smul
      continuous_const)

private lemma continuous_targetForcingVecDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (targetForcingVecDeriv p K) := by
  rw [show targetForcingVecDeriv p K = fun s ↦ phiKernelSecondDeriv p K s +
      ((1 / p.D) * (phiKernelDeriv p K s ⬝ᵥ p.vecB)) • p.vecC from
    funext (targetForcingVecDeriv_def p K)]
  exact (continuous_phiKernelSecondDeriv p K).add
    ((continuous_const.mul ((continuous_phiKernelDeriv p K).dotProduct continuous_const)).smul
      continuous_const)

private lemma continuousOn_forcing (p : AxonParameters) (K : Fin 2 → ℝ) (X : Fin 2 → ℝ)
    (l : ℝ) : ContinuousOn (fun x ↦ targetForcingVec p K (x - l) ⬝ᵥ X) (Icc 0 l) :=
  (((continuous_targetForcingVec p K).comp (continuous_id.sub continuous_const)).dotProduct
    continuous_const).continuousOn

private lemma continuousOn_forcingDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (X : Fin 2 → ℝ)
    (l : ℝ) : ContinuousOn (fun x ↦ targetForcingVecDeriv p K (x - l) ⬝ᵥ X) (Icc 0 l) :=
  (((continuous_targetForcingVecDeriv p K).comp (continuous_id.sub continuous_const)).dotProduct
    continuous_const).continuousOn

private lemma ibp_w_wxx {w wx wxx : ℝ → ℝ → ℝ} {l γ : ℝ} {t : ℝ} (hl : 0 ≤ l)
    (hw_c : ContinuousOn (fun y ↦ w y t) (Icc 0 l))
    (hwx_c : ContinuousOn (fun y ↦ wx y t) (Icc 0 l))
    (hwxx_c : ContinuousOn (fun y ↦ wxx y t) (Icc 0 l))
    (hd_w : ∀ x ∈ Icc 0 l, HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc 0 l) x)
    (hd_wx : ∀ x ∈ Icc 0 l, HasDerivWithinAt (fun y ↦ wx y t) (wxx x t) (Icc 0 l) x)
    (hbc0 : wx 0 t = γ * w 0 t) (hbcl : w l t = 0) :
    ∫ x in (0 : ℝ)..l, w x t * wxx x t = -(γ * w 0 t ^ 2) - ∫ x in (0 : ℝ)..l, wx x t ^ 2 := by
  have h := integral_mul_deriv_eq_sub hl hw_c hwx_c hd_w hwx_c hwxx_c hd_wx
  rw [hbcl, hbc0, zero_mul, zero_sub, intervalIntegral.integral_congr
    (f := fun x ↦ wx x t * wx x t) (g := fun x ↦ wx x t ^ 2) fun _ _ ↦ by ring] at h
  linarith

/-- Exact time derivative of `lyapunovV1 w l` along any target-system solution
(`\eqref{V1dot-2}`, line 603). -/
theorem hasDerivWithinAt_lyapunovV1
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapunovV1 w l)
      (-p.D * (∫ x in (0 : ℝ)..(l t), wx x t ^ 2) -
        p.g * (∫ x in (0 : ℝ)..(l t), w x t ^ 2) -
        (γ * p.D - p.a / 2) * w 0 t ^ 2 +
        (p.rG * X t 0) *
          (∫ x in (0 : ℝ)..(l t), (targetForcingVec p K (x - l t) ⬝ᵥ X t) * w x t))
      (Set.Ici 0) t := by
  have hl_pos := hsol.l_pos ht
  have hreyn := hasDerivWithinAt_reynolds_half_sq hsol.classicalField hsol.continuousOn_l ht hl_pos
    (hsol.hasDerivWithinAt_l ht)
  rw [hsol.bc_right ht, zero_pow two_ne_zero, mul_zero, zero_add] at hreyn
  have hw_c := continuousOn_space_Icc hsol.classicalField.continuousOn_u ht le_rfl le_rfl
  have hwx_c := continuousOn_space_Icc hsol.classicalField.continuousOn_ux ht le_rfl le_rfl
  have hwxx_c := continuousOn_space_Icc hsol.classicalField.continuousOn_uxx ht le_rfl le_rfl
  have hF_c := continuousOn_forcing p K (X t) (l t)
  have hd_w : ∀ x ∈ Icc 0 (l t), HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc 0 (l t)) x :=
    fun _ hx ↦ hsol.classicalField.hasDerivWithinAt_space ht hx
  have hd_wx : ∀ x ∈ Icc 0 (l t), HasDerivWithinAt (fun y ↦ wx y t) (wxx x t) (Icc 0 (l t)) x :=
    fun _ hx ↦ hsol.classicalField.hasDerivWithinAt_space_deriv ht hx
  have hIBP_wxx := ibp_w_wxx hl_pos.le hw_c hwx_c hwxx_c hd_w hd_wx (hsol.bc_left ht)
    (hsol.bc_right ht)
  have hIBP_wx : ∫ x in (0 : ℝ)..(l t), w x t * wx x t = -(1 / 2) * w 0 t ^ 2 := by
    have hFTC := integral_eq_sub_of_hasDerivWithinAt_Icc' hl_pos.le
      (continuousOn_const.mul (hw_c.pow 2)) (hw_c.mul hwx_c) fun x hx ↦
        (((hd_w x hx).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
          (by simp only [Nat.cast_ofNat, Pi.mul_apply]; ring)
    simp only [Pi.mul_apply, Pi.pow_apply] at hFTC; rw [hsol.bc_right ht] at hFTC; linarith
  have hwxx_i : IntervalIntegrable (fun x ↦ p.D * (w x t * wxx x t)) volume 0 (l t) :=
    ((hw_c.mul hwxx_c).const_mul p.D).intervalIntegrable_of_Icc hl_pos.le
  have hwx_i : IntervalIntegrable (fun x ↦ p.a * (w x t * wx x t)) volume 0 (l t) :=
    ((hw_c.mul hwx_c).const_mul p.a).intervalIntegrable_of_Icc hl_pos.le
  have hw2_i : IntervalIntegrable (fun x ↦ p.g * w x t ^ 2) volume 0 (l t) :=
    ((hw_c.pow 2).const_mul p.g).intervalIntegrable_of_Icc hl_pos.le
  have hF_i : IntervalIntegrable
      (fun x ↦ (p.rG * X t 0) * ((targetForcingVec p K (x - l t) ⬝ᵥ X t) * w x t))
      volume 0 (l t) :=
    ((hF_c.mul hw_c).const_mul (p.rG * X t 0)).intervalIntegrable_of_Icc hl_pos.le
  have hcongr : ∫ x in (0 : ℝ)..(l t), w x t * wt x t =
      ∫ x in (0 : ℝ)..(l t), (p.D * (w x t * wxx x t) - p.a * (w x t * wx x t) -
        p.g * w x t ^ 2 + (p.rG * X t 0) * ((targetForcingVec p K (x - l t) ⬝ᵥ X t) * w x t)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hl_pos.le] at hx; rw [hsol.pde ⟨ht, hx.1, hx.2⟩]; ring
  rw [hcongr, intervalIntegral.integral_add ((hwxx_i.sub hwx_i).sub hw2_i) hF_i,
    intervalIntegral.integral_sub (hwxx_i.sub hwx_i) hw2_i,
    intervalIntegral.integral_sub hwxx_i hwx_i,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hIBP_wxx, hIBP_wx] at hreyn
  exact hreyn.congr_deriv (by ring)

/-- Exact time derivative of `lyapunovV2 wx l` along any target-system solution
(`\eqref{A-3-2:V2dot2-1}`, lines 605--608, with the consistent `+` forcing sign). -/
theorem hasDerivWithinAt_lyapunovV2
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapunovV2 wx l)
      (-p.D * (∫ x in (0 : ℝ)..(l t), wxx x t ^ 2) +
        p.a * (∫ x in (0 : ℝ)..(l t), wxx x t * wx x t) -
        p.g * (∫ x in (0 : ℝ)..(l t), wx x t ^ 2) -
        γ * w 0 t * wt 0 t -
        (1 / 2) * (p.rG * X t 0) * wx (l t) t ^ 2 -
        (p.rG * X t 0) * ((targetForcingVec p K (l t - l t) ⬝ᵥ X t) * wx (l t) t -
          γ * (targetForcingVec p K (0 - l t) ⬝ᵥ X t) * w 0 t) -
        γ * p.g * w 0 t ^ 2 +
        (p.rG * X t 0) * (∫ x in (0 : ℝ)..(l t),
          (targetForcingVecDeriv p K (x - l t) ⬝ᵥ X t) * wx x t))
      (Set.Ici 0) t := by
  have hl_pos := hsol.l_pos ht
  have hreyn := hasDerivWithinAt_reynolds_half_sq_of_hasFDerivWithinAt
    hsol.classicalField.continuousOn_ux hsol.classicalField.continuousOn_uxx
    hsol.classicalField.continuousOn_uxt
    (fun _ hq ↦ hsol.classicalField.hasFDerivWithinAt_ux hq)
    hsol.continuousOn_l ht hl_pos (hsol.hasDerivWithinAt_l ht)
  have hw_c := continuousOn_space_Icc hsol.classicalField.continuousOn_u ht le_rfl le_rfl
  have hwx_c := continuousOn_space_Icc hsol.classicalField.continuousOn_ux ht le_rfl le_rfl
  have hwt_c := continuousOn_space_Icc hsol.classicalField.continuousOn_ut ht le_rfl le_rfl
  have hwxx_c := continuousOn_space_Icc hsol.classicalField.continuousOn_uxx ht le_rfl le_rfl
  have hwxt_c := continuousOn_space_Icc hsol.classicalField.continuousOn_uxt ht le_rfl le_rfl
  have hF_c := continuousOn_forcing p K (X t) (l t)
  have hFx_c := continuousOn_forcingDeriv p K (X t) (l t)
  have hd_w : ∀ x ∈ Icc 0 (l t), HasDerivWithinAt (fun y ↦ w y t) (wx x t) (Icc 0 (l t)) x :=
    fun _ hx ↦ hsol.classicalField.hasDerivWithinAt_space ht hx
  have hd_wx : ∀ x ∈ Icc 0 (l t), HasDerivWithinAt (fun y ↦ wx y t) (wxx x t) (Icc 0 (l t)) x :=
    fun _ hx ↦ hsol.classicalField.hasDerivWithinAt_space_deriv ht hx
  have hd_wt : ∀ x ∈ Icc 0 (l t), HasDerivWithinAt (fun y ↦ wt y t) (wxt x t) (Icc 0 (l t)) x :=
    fun _ hx ↦ hasDerivWithinAt_spatial_of_hasFDerivWithinAt_mixed hsol.classicalField
      hsol.continuousOn_l ht hl_pos hx
  have hd_F : ∀ x ∈ Icc 0 (l t), HasDerivWithinAt (fun y ↦ targetForcingVec p K (y - l t) ⬝ᵥ X t)
      (targetForcingVecDeriv p K (x - l t) ⬝ᵥ X t) (Icc 0 (l t)) x := fun x _ ↦ by
    have h1 := (((hasDerivAt_targetForcingVec p K (x - l t)).scomp x
      ((hasDerivAt_id' x).sub_const (l t))).congr_deriv (one_smul _ _)).hasDerivWithinAt
      (s := Icc 0 (l t))
    rw [show (fun r ↦ targetForcingVec p K (r - l t) ⬝ᵥ X t) =
        fun r ↦ targetForcingVec p K (r - l t) 0 * X t 0 +
          targetForcingVec p K (r - l t) 1 * X t 1 from
      funext fun r ↦ by simp [dotProduct, Fin.sum_univ_two]]
    exact (((hasDerivWithinAt_pi.1 h1 0).mul_const (X t 0)).add
      ((hasDerivWithinAt_pi.1 h1 1).mul_const (X t 1))).congr_deriv
      (by simp [dotProduct, Fin.sum_univ_two])
  have hIBP_wxt : ∫ x in (0 : ℝ)..(l t), wx x t * wxt x t =
      -(p.rG * X t 0) * wx (l t) t ^ 2 - γ * w 0 t * wt 0 t -
        ∫ x in (0 : ℝ)..(l t), wxx x t * wt x t := by
    have h := integral_mul_deriv_eq_sub hl_pos.le hwx_c hwxx_c hd_wx hwt_c hwxt_c hd_wt
    have hwt_bd : wt (l t) t = -(p.rG * X t 0) * wx (l t) t := by linarith [hsol.wt_at_boundary ht]
    rw [hwt_bd, hsol.bc_left ht] at h; linarith
  have hIBP_wxx_w : ∫ x in (0 : ℝ)..(l t), wxx x t * w x t =
      -(γ * w 0 t ^ 2) - ∫ x in (0 : ℝ)..(l t), wx x t ^ 2 := by
    rw [intervalIntegral.integral_congr (f := fun x ↦ wxx x t * w x t)
      (g := fun x ↦ w x t * wxx x t) fun _ _ ↦ mul_comm _ _]
    exact ibp_w_wxx hl_pos.le hw_c hwx_c hwxx_c hd_w hd_wx (hsol.bc_left ht) (hsol.bc_right ht)
  have hIBP_wxx_F : ∫ x in (0 : ℝ)..(l t), wxx x t * (targetForcingVec p K (x - l t) ⬝ᵥ X t) =
      (targetForcingVec p K (l t - l t) ⬝ᵥ X t) * wx (l t) t -
        γ * (targetForcingVec p K (0 - l t) ⬝ᵥ X t) * w 0 t -
        ∫ x in (0 : ℝ)..(l t), (targetForcingVecDeriv p K (x - l t) ⬝ᵥ X t) * wx x t := by
    have h := integral_mul_deriv_eq_sub hl_pos.le hF_c hFx_c hd_F hwx_c hwxx_c hd_wx
    rw [hsol.bc_left ht, intervalIntegral.integral_congr
      (f := fun x ↦ (targetForcingVec p K (x - l t) ⬝ᵥ X t) * wxx x t)
      (g := fun x ↦ wxx x t * (targetForcingVec p K (x - l t) ⬝ᵥ X t))
      fun _ _ ↦ mul_comm _ _] at h
    linarith
  have h1 : IntervalIntegrable (fun x ↦ p.D * wxx x t ^ 2) volume 0 (l t) :=
    ((hwxx_c.pow 2).const_mul p.D).intervalIntegrable_of_Icc hl_pos.le
  have h2 : IntervalIntegrable (fun x ↦ p.a * (wxx x t * wx x t)) volume 0 (l t) :=
    ((hwxx_c.mul hwx_c).const_mul p.a).intervalIntegrable_of_Icc hl_pos.le
  have h3 : IntervalIntegrable (fun x ↦ p.g * (wxx x t * w x t)) volume 0 (l t) :=
    ((hwxx_c.mul hw_c).const_mul p.g).intervalIntegrable_of_Icc hl_pos.le
  have h4 : IntervalIntegrable
      (fun x ↦ (p.rG * X t 0) * (wxx x t * (targetForcingVec p K (x - l t) ⬝ᵥ X t)))
      volume 0 (l t) :=
    ((hwxx_c.mul hF_c).const_mul (p.rG * X t 0)).intervalIntegrable_of_Icc hl_pos.le
  have hwt_expand : ∫ x in (0 : ℝ)..(l t), wxx x t * wt x t =
      ∫ x in (0 : ℝ)..(l t), (p.D * wxx x t ^ 2 - p.a * (wxx x t * wx x t) -
        p.g * (wxx x t * w x t) +
        (p.rG * X t 0) * (wxx x t * (targetForcingVec p K (x - l t) ⬝ᵥ X t))) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hl_pos.le] at hx; rw [hsol.pde ⟨ht, hx.1, hx.2⟩]; ring
  rw [hwt_expand, intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
    intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hIBP_wxx_w, hIBP_wxx_F] at hIBP_wxt
  rw [hIBP_wxt] at hreyn
  exact hreyn.congr_deriv (by ring)

/-- Exact time derivative of the combined derivative-plus-boundary term
`lyapunovV2 wx l τ + (γ / 2) * w 0 τ ^ 2` along any target-system solution, cancelling the
`-γ w(0, t) w_t(0, t)` boundary term in `\eqref{A-3-2:V2dot2-1}`. -/
theorem hasDerivWithinAt_lyapunovV2_add_left
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ lyapunovV2 wx l τ + (γ / 2) * w 0 τ ^ 2)
      (-p.D * (∫ x in (0 : ℝ)..(l t), wxx x t ^ 2) +
        p.a * (∫ x in (0 : ℝ)..(l t), wxx x t * wx x t) -
        p.g * (∫ x in (0 : ℝ)..(l t), wx x t ^ 2) -
        (1 / 2) * (p.rG * X t 0) * wx (l t) t ^ 2 -
        (p.rG * X t 0) * ((targetForcingVec p K (l t - l t) ⬝ᵥ X t) * wx (l t) t -
          γ * (targetForcingVec p K (0 - l t) ⬝ᵥ X t) * w 0 t) -
        γ * p.g * w 0 t ^ 2 +
        (p.rG * X t 0) * (∫ x in (0 : ℝ)..(l t),
          (targetForcingVecDeriv p K (x - l t) ⬝ᵥ X t) * wx x t))
      (Set.Ici 0) t := by
  have hw0 : HasDerivWithinAt (fun τ ↦ (γ / 2) * w 0 τ ^ 2) (γ * w 0 t * wt 0 t) (Set.Ici 0) t :=
    (((hsol.hasDerivWithinAt_w_left ht).pow 2).const_mul (γ / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  exact ((hasDerivWithinAt_lyapunovV2 hsol ht).add hw0).congr_deriv (by ring)

/-- Exact time derivative of `lyapunovV3 P X` along any target-system solution (`\eqref{V3dot}`,
line 609) when `P` is symmetric and solves `(A + B Kᵀ)ᵀ P + P (A + B Kᵀ) = -Q`. -/
theorem hasDerivWithinAt_lyapunovV3
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (hlyap : (closedLoopMatA p K)ᵀ * P + P * closedLoopMatA p K = -Q)
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapunovV3 P X)
      (-(X t ⬝ᵥ (Q *ᵥ X t)) + 2 * wx (l t) t * (p.vecB ⬝ᵥ (P *ᵥ X t)))
      (Set.Ici 0) t := by
  have hX := hsol.hasDerivWithinAt_X ht
  let X' : Fin 2 → ℝ := closedLoopMatA p K *ᵥ X t + wx (l t) t • p.vecB
  have hX0 := (hasDerivWithinAt_pi.1 hX) 0
  have hX1 := (hasDerivWithinAt_pi.1 hX) 1
  have hPX : HasDerivWithinAt (fun τ ↦ P *ᵥ X τ) (P *ᵥ X') (Set.Ici 0) t := by
    rw [hasDerivWithinAt_pi]; intro i
    rw [show (fun τ ↦ (P *ᵥ X τ) i) = fun τ ↦ P i 0 * X τ 0 + P i 1 * X τ 1 from
        funext fun τ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      show (P *ᵥ X') i = P i 0 * X' 0 + P i 1 * X' 1 by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    exact (hX0.const_mul (P i 0)).add (hX1.const_mul (P i 1))
  have hdot : HasDerivWithinAt (lyapunovV3 P X) (X' ⬝ᵥ (P *ᵥ X t) + X t ⬝ᵥ (P *ᵥ X'))
      (Set.Ici 0) t := by
    rw [show lyapunovV3 P X = fun τ ↦ X τ 0 * (P *ᵥ X τ) 0 + X τ 1 * (P *ᵥ X τ) 1 from
      funext fun τ ↦ by simp [lyapunovV3_apply, dotProduct, Fin.sum_univ_two]]
    refine ((hX0.mul ((hasDerivWithinAt_pi.1 hPX) 0)).add
      (hX1.mul ((hasDerivWithinAt_pi.1 hPX) 1))).congr_deriv ?_
    simp [X', dotProduct, Fin.sum_univ_two]; ring
  refine hdot.congr_deriv ?_
  have hPT : Pᵀ = P := by simpa using hP.eq
  have hsym : ∀ u v : Fin 2 → ℝ, u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := fun u v ↦ by
    calc u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
      _ = v ⬝ᵥ (u ᵥ* P) := dotProduct_comm _ _
      _ = v ⬝ᵥ (Pᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (P *ᵥ u) := by rw [hPT]
  have hAc : (closedLoopMatA p K *ᵥ X t) ⬝ᵥ (P *ᵥ X t) +
      X t ⬝ᵥ (P *ᵥ (closedLoopMatA p K *ᵥ X t)) = -(X t ⬝ᵥ (Q *ᵥ X t)) := by
    have h1 : (closedLoopMatA p K *ᵥ X t) ⬝ᵥ (P *ᵥ X t) =
        X t ⬝ᵥ (((closedLoopMatA p K)ᵀ * P) *ᵥ X t) := by
      calc (closedLoopMatA p K *ᵥ X t) ⬝ᵥ (P *ᵥ X t)
          = ((P *ᵥ X t) ᵥ* closedLoopMatA p K) ⬝ᵥ X t :=
            (dotProduct_comm _ _).trans (Matrix.dotProduct_mulVec _ (closedLoopMatA p K) _)
        _ = ((closedLoopMatA p K)ᵀ *ᵥ (P *ᵥ X t)) ⬝ᵥ X t := by rw [Matrix.mulVec_transpose]
        _ = X t ⬝ᵥ (((closedLoopMatA p K)ᵀ * P) *ᵥ X t) := by
            rw [dotProduct_comm, Matrix.mulVec_mulVec]
    rw [h1, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, hlyap,
      Matrix.neg_mulVec, dotProduct_neg]
  have hB : (wx (l t) t • p.vecB) ⬝ᵥ (P *ᵥ X t) + X t ⬝ᵥ (P *ᵥ (wx (l t) t • p.vecB)) =
      2 * wx (l t) t * (p.vecB ⬝ᵥ (P *ᵥ X t)) := by
    rw [← hsym (wx (l t) t • p.vecB) (X t), smul_dotProduct, smul_eq_mul]; ring
  dsimp only [X']; rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add]
  linear_combination hAc + hB

/-- Exact time derivative of the total Lyapunov functional `lyapunovTotal γ d1 d2 P w wx X l`
along any target-system solution. -/
theorem hasDerivWithinAt_lyapunovTotal
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ d1 d2 : ℝ}
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (hlyap : (closedLoopMatA p K)ᵀ * P + P * closedLoopMatA p K = -Q)
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (lyapunovTotal γ d1 d2 P w wx X l)
      (d1 * (-p.D * (∫ x in (0 : ℝ)..(l t), wx x t ^ 2) -
          p.g * (∫ x in (0 : ℝ)..(l t), w x t ^ 2) -
          (γ * p.D - p.a / 2) * w 0 t ^ 2 +
          (p.rG * X t 0) *
            (∫ x in (0 : ℝ)..(l t), (targetForcingVec p K (x - l t) ⬝ᵥ X t) * w x t)) +
        (-p.D * (∫ x in (0 : ℝ)..(l t), wxx x t ^ 2) +
          p.a * (∫ x in (0 : ℝ)..(l t), wxx x t * wx x t) -
          p.g * (∫ x in (0 : ℝ)..(l t), wx x t ^ 2) -
          (1 / 2) * (p.rG * X t 0) * wx (l t) t ^ 2 -
          (p.rG * X t 0) * ((targetForcingVec p K (l t - l t) ⬝ᵥ X t) * wx (l t) t -
            γ * (targetForcingVec p K (0 - l t) ⬝ᵥ X t) * w 0 t) -
          γ * p.g * w 0 t ^ 2 +
          (p.rG * X t 0) * (∫ x in (0 : ℝ)..(l t),
            (targetForcingVecDeriv p K (x - l t) ⬝ᵥ X t) * wx x t)) +
        d2 * (-(X t ⬝ᵥ (Q *ᵥ X t)) + 2 * wx (l t) t * (p.vecB ⬝ᵥ (P *ᵥ X t))))
      (Set.Ici 0) t := by
  rw [show lyapunovTotal γ d1 d2 P w wx X l = fun τ ↦
      d1 * lyapunovV1 w l τ + (lyapunovV2 wx l τ + (γ / 2) * w 0 τ ^ 2) +
        d2 * lyapunovV3 P X τ from funext fun τ ↦ by rw [lyapunovTotal_apply]; ring]
  exact (((hasDerivWithinAt_lyapunovV1 hsol ht).const_mul d1).add
    (hasDerivWithinAt_lyapunovV2_add_left hsol ht)).add
    ((hasDerivWithinAt_lyapunovV3 hP hlyap hsol ht).const_mul d2)

/-- Continuity of `lyapunovTotal γ d1 d2 P w wx X l` on `[0, ∞)` for any target-system solution. -/
theorem continuousOn_lyapunovTotal
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ d1 d2 : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsTargetSystemSol p K γ w wx wt wxx wxt X l) :
    ContinuousOn (lyapunovTotal γ d1 d2 P w wx X l) (Set.Ici 0) := by
  rw [show lyapunovTotal γ d1 d2 P w wx X l = fun τ ↦
      d1 * lyapunovV1 w l τ + (lyapunovV2 wx l τ + (γ / 2) * w 0 τ ^ 2) +
        d2 * lyapunovV3 P X τ from funext fun τ ↦ by rw [lyapunovTotal_apply]; ring]
  exact ContinuousOn.add
    (ContinuousOn.add
      (fun _ ht ↦ ((hasDerivWithinAt_lyapunovV1 hsol ht).const_mul d1).continuousWithinAt)
      (fun _ ht ↦ (hasDerivWithinAt_lyapunovV2_add_left hsol ht).continuousWithinAt))
    (continuousOn_const.mul (continuousOn_lyapunovV3 P hsol.continuousOn_X))

end LyapunovDerivatives

/-! ### 3. Lemma 1: Nonlinear Lyapunov Decay Estimate (`\eqref{vdotbound}`) -/

section LemmaOne

/-- Decay-rate parameter `\alpha` from Lemma 1 (``, line 597):
`\min \{ 2 g + D / (4 \bar{l}), (4 g + d_1 D) / 2, \lambda_{\min}(Q) / (2 \lambda_{\max}(P)),
d_2 (2 d_1 D + g) / 4 \}`. -/
@[expose] noncomputable def lemmaOneAlpha (p : AxonParameters) (lbar d1 d2 : ℝ)
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) : ℝ :=
  min (2 * p.g + p.D / (4 * lbar))
    (min ((4 * p.g + d1 * p.D) / 2)
      (min (lambdaMin hQ / (2 * lambdaMax hP)) (d2 * (2 * d1 * p.D + p.g) / 4)))

/-- Definitional unfolding of `lemmaOneAlpha`. -/
theorem lemmaOneAlpha_def (p : AxonParameters) (lbar d1 d2 : ℝ)
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    lemmaOneAlpha p lbar d1 d2 hP hQ =
      min (2 * p.g + p.D / (4 * lbar))
        (min ((4 * p.g + d1 * p.D) / 2)
          (min (lambdaMin hQ / (2 * lambdaMax hP)) (d2 * (2 * d1 * p.D + p.g) / 4))) := rfl

/-- Strict positivity of `lemmaOneAlpha` for positive parameters `p`, `lbar`, `d1`, `d2` and
positive-definite `P`, `Q`. -/
theorem lemmaOneAlpha_pos {p : AxonParameters} (hp : p.IsPhysical)
    {lbar d1 d2 : ℝ} (hlbar : 0 < lbar) (hd1 : 0 < d1) (hd2 : 0 < d2)
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    0 < lemmaOneAlpha p lbar d1 d2 hP.isHermitian hQ.isHermitian := by
  have hD := hp.1; have hg := hp.2.1
  have hQmin := lambdaMin_pos hQ; have hPmax := lambdaMax_pos hP
  rw [lemmaOneAlpha_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

private lemma dotProduct_self_nonneg_fin2 (v : Fin 2 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma abs_mul_le_half_sq_add (a b : ℝ) : |a| * |b| ≤ (1 / 2) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private lemma young_two_dotProduct {v X : Fin 2 → ℝ} {wx_end lam : ℝ} (hlam : 0 < lam) :
    2 * wx_end * (v ⬝ᵥ X) ≤ (lam / 2) * (X ⬝ᵥ X) + (2 * (v ⬝ᵥ v) / lam) * wx_end ^ 2 := by
  have hv0 := dotProduct_self_nonneg_fin2 v
  have hX0 := dotProduct_self_nonneg_fin2 X
  have hcs : |v ⬝ᵥ X| ≤ Real.sqrt (v ⬝ᵥ v) * Real.sqrt (X ⬝ᵥ X) := by
    rw [← Real.sqrt_mul hv0]
    exact Real.le_sqrt_of_sq_le ((sq_abs (v ⬝ᵥ X)).symm ▸ sq_dotProduct_le v X)
  have h1 : 2 * wx_end * (v ⬝ᵥ X) ≤
      2 * |wx_end| * (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (X ⬝ᵥ X)) :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hcs (by positivity))
  have hsq : 0 ≤ (lam * Real.sqrt (X ⬝ᵥ X) - 2 * |wx_end| * Real.sqrt (v ⬝ᵥ v)) ^ 2 :=
    sq_nonneg _
  have hmul : 4 * lam * |wx_end| * Real.sqrt (v ⬝ᵥ v) * Real.sqrt (X ⬝ᵥ X) ≤
      lam ^ 2 * Real.sqrt (X ⬝ᵥ X) ^ 2 + 4 * |wx_end| ^ 2 * Real.sqrt (v ⬝ᵥ v) ^ 2 := by linarith
  rw [Real.sq_sqrt hX0, Real.sq_sqrt hv0, sq_abs] at hmul
  have hmul2 : 2 * |wx_end| * (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (X ⬝ᵥ X)) * (2 * lam) ≤
      ((lam / 2) * (X ⬝ᵥ X) + (2 * (v ⬝ᵥ v) / lam) * wx_end ^ 2) * (2 * lam) := by
    have hdiv : (2 * (v ⬝ᵥ v) / lam) * wx_end ^ 2 * (2 * lam) =
        4 * wx_end ^ 2 * (v ⬝ᵥ v) := by field_simp [hlam.ne']; ring
    linarith
  exact h1.trans (le_of_mul_le_mul_right hmul2 (by linarith))

private lemma mul_sqrt_eq_rpow_three_halves {V : ℝ} (hV : 0 ≤ V) :
    V * Real.sqrt V = V ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hV with rfl | hpos
  · norm_num
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hpos, Real.rpow_one]

private lemma nonlin_integral_bound {F w : ℝ → ℝ} {l ldot r V C_F C_w : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hF : ContinuousOn F (Icc 0 l)) (hw : ContinuousOn w (Icc 0 l))
    (hF_int : ∫ x in (0 : ℝ)..l, F x ^ 2 ≤ C_F * V)
    (hw_int : ∫ x in (0 : ℝ)..l, w x ^ 2 ≤ C_w * V)
    (hldot : |ldot| ≤ r * Real.sqrt V) :
    ldot * (∫ x in (0 : ℝ)..l, F x * w x) ≤ r * ((1 / 2) * (C_F + C_w)) * (V * Real.sqrt V) := by
  have hL : IntervalIntegrable (fun x ↦ F x * w x) volume 0 l :=
    (hF.mul hw).intervalIntegrable_of_Icc hl
  have hF2 : IntervalIntegrable (fun x ↦ F x ^ 2) volume 0 l :=
    (hF.pow 2).intervalIntegrable_of_Icc hl
  have hw2 : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 l :=
    (hw.pow 2).intervalIntegrable_of_Icc hl
  have h1 := intervalIntegral.integral_mono_on hl hL.abs ((hF2.add hw2).const_mul (1 / 2))
    fun x _ ↦ by rw [abs_mul]; exact abs_mul_le_half_sq_add (F x) (w x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hF2 hw2] at h1
  have hmono : ∫ x in (0 : ℝ)..l, |F x * w x| ≤ (1 / 2) * (C_F * V + C_w * V) :=
    h1.trans (mul_le_mul_of_nonneg_left (add_le_add hF_int hw_int) (by norm_num))
  calc ldot * (∫ x in (0 : ℝ)..l, F x * w x)
      ≤ |ldot| * |∫ x in (0 : ℝ)..l, F x * w x| := (le_abs_self _).trans (by rw [abs_mul])
    _ ≤ (r * Real.sqrt V) * ((1 / 2) * (C_F * V + C_w * V)) :=
        mul_le_mul hldot ((intervalIntegral.abs_integral_le_integral_abs (μ := volume) hl).trans
          hmono) (abs_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _))
    _ = r * ((1 / 2) * (C_F + C_w)) * (V * Real.sqrt V) := by ring

private lemma lyapunov_vdot_v2_quad_bound {p : AxonParameters} (hp : p.IsPhysical)
    {γ lbar l : ℝ} (hγ_pos : 0 < γ) (hlbar : 0 < lbar) (hl_pos : 0 < l) (hl_le : l ≤ lbar)
    {wx wxx : ℝ → ℝ} (hwx_c : ContinuousOn wx (Icc 0 l)) (hwxx_c : ContinuousOn wxx (Icc 0 l))
    (hd_wx : ∀ x ∈ Icc 0 l, HasDerivWithinAt wx (wxx x) (Icc 0 l) x)
    {w0 F_end ldot : ℝ} (hrobin : wx 0 = γ * w0)
    (hv_le : |ldot| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar))) :
    p.a * (∫ x in (0 : ℝ)..l, wxx x * wx x) - (1 / 2) * ldot * wx l ^ 2 -
        ldot * (F_end * wx l) ≤
      (p.D / 4 + p.D / 2) * (∫ x in (0 : ℝ)..l, wxx x ^ 2) +
        (p.a ^ 2 / p.D) * (∫ x in (0 : ℝ)..l, wx x ^ 2) +
        (γ * p.g / 2) * w0 ^ 2 + (|ldot| / 2) * F_end ^ 2 := by
  have hD := hp.1
  have hagmon := agmon_robin_endpoint (w := fun _ ↦ w0) hl_pos.le hl_le hwx_c hwxx_c hd_wx hrobin
  have hint_young : p.a * (∫ x in (0 : ℝ)..l, wxx x * wx x) ≤
      (p.D / 4) * (∫ x in (0 : ℝ)..l, wxx x ^ 2) +
        (p.a ^ 2 / p.D) * (∫ x in (0 : ℝ)..l, wx x ^ 2) := by
    have hL : IntervalIntegrable (fun x ↦ p.a * (wxx x * wx x)) volume 0 l :=
      ((hwxx_c.mul hwx_c).const_mul p.a).intervalIntegrable_of_Icc hl_pos.le
    have hR1 : IntervalIntegrable (fun x ↦ (p.D / 4) * wxx x ^ 2) volume 0 l :=
      ((hwxx_c.pow 2).const_mul (p.D / 4)).intervalIntegrable_of_Icc hl_pos.le
    have hR2 : IntervalIntegrable (fun x ↦ (p.a ^ 2 / p.D) * wx x ^ 2) volume 0 l :=
      ((hwx_c.pow 2).const_mul (p.a ^ 2 / p.D)).intervalIntegrable_of_Icc hl_pos.le
    have hm := intervalIntegral.integral_mono_on hl_pos.le hL (hR1.add hR2) fun x _ ↦ by
      have hsq : 0 ≤ (p.D * wxx x - 2 * p.a * wx x) ^ 2 := sq_nonneg _
      have hEq : (p.a ^ 2 / p.D) * wx x ^ 2 * (4 * p.D) = 4 * p.a ^ 2 * wx x ^ 2 := by
        field_simp [hD.ne']
      exact le_of_mul_le_mul_right (by linarith :
        (p.a * (wxx x * wx x)) * (4 * p.D) ≤
          ((p.D / 4) * wxx x ^ 2 + (p.a ^ 2 / p.D) * wx x ^ 2) * (4 * p.D)) (by positivity)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hR1 hR2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have h1 : -(1 / 2) * ldot * wx l ^ 2 ≤ (|ldot| / 2) * wx l ^ 2 := by
    nlinarith [neg_le_abs ldot, sq_nonneg (wx l)]
  have h2 : -(ldot * (F_end * wx l)) ≤ (|ldot| / 2) * F_end ^ 2 + (|ldot| / 2) * wx l ^ 2 := by
    have habs1 : -ldot * (F_end * wx l) ≤ |ldot| * (|F_end| * |wx l|) :=
      (le_abs_self _).trans (by rw [abs_mul, abs_mul, abs_neg])
    have hsq2 := mul_le_mul_of_nonneg_left (abs_mul_le_half_sq_add F_end (wx l)) (abs_nonneg ldot)
    linarith
  have ha1 : |ldot| * (2 * γ ^ 2) ≤ γ * p.g / 2 :=
    (mul_le_mul_of_nonneg_right (hv_le.trans (min_le_left _ _)) (by positivity)).trans_eq
      (by field_simp [hγ_pos.ne']; ring)
  have ha2 : |ldot| * (4 * lbar) ≤ p.D / 2 :=
    (mul_le_mul_of_nonneg_right (hv_le.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp [hlbar.ne']; ring)
  have hm := mul_le_mul_of_nonneg_left hagmon (abs_nonneg ldot)
  have hEwxx0 : 0 ≤ ∫ x in (0 : ℝ)..l, wxx x ^ 2 :=
    intervalIntegral.integral_nonneg hl_pos.le fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg w0]

private lemma lyapunov_vdot_scalar_combine
    {D a g rG γ lbar d1 d2 lamQmin lamPmax vBsq L1 L2 L3 cX α : ℝ}
    (hD : 0 < D) (hg : 0 < g) (hrG : 0 < rG)
    (hγ_pos : 0 < γ) (haD : a ≤ γ * D) (hlbar : 0 < lbar)
    (hd1_ge : 4 * a ^ 2 / D ^ 2 ≤ d1) (hd1_pos : 0 < d1) (hd2_pos : 0 < d2) (hd2_le1 : d2 ≤ 1)
    (hd2_xx : d2 ≤ D * lamQmin / (64 * lbar * vBsq + 1))
    (hd2_w0 : d2 ≤ g * lamQmin / (16 * γ * vBsq + 1))
    (hd2_l2 : d2 ≤ 4 * (2 * g + D / (4 * lbar ^ 2)) / (2 * d1 * D + g))
    (hQmin : 0 < lamQmin) (hPmax : 0 < lamPmax) (hvB0 : 0 ≤ vBsq)
    (hL1 : 0 < L1) (hcX : 0 < cX)
    (hα_wx : α ≤ (4 * g + d1 * D) / 2) (hα_X : α ≤ lamQmin / (2 * lamPmax))
    (hα_d2 : α ≤ d2 * (2 * d1 * D + g) / 4)
    {Ew Ewx Ewxx w0 wxl XdotX XQX BdotPX V3 V ldot F0 Fl int_wxx int_Fx int_Fw : ℝ}
    (hEw0 : 0 ≤ Ew) (hEwx0 : 0 ≤ Ewx) (hEwxx0 : 0 ≤ Ewxx) (hV0 : 0 ≤ V) (hV30 : 0 ≤ V3)
    (hV_eq : V = d1 * ((1 / 2) * Ew) + (1 / 2) * Ewx + (γ / 2) * w0 ^ 2 + d2 * V3)
    (hV3_le : V3 ≤ lamPmax * XdotX) (hpoinc : Ew ≤ 4 * lbar ^ 2 * Ewx)
    (hV2_bd : a * int_wxx - (1 / 2) * ldot * wxl ^ 2 - ldot * (Fl * wxl) ≤
      (D / 4 + D / 2) * Ewxx + (a ^ 2 / D) * Ewx + (γ * g / 2) * w0 ^ 2 + (|ldot| / 2) * Fl ^ 2)
    (hV3_bd : -XQX + 2 * wxl * BdotPX ≤
      -(lamQmin / 2) * XdotX + (2 * vBsq / lamQmin) * (2 * γ ^ 2 * w0 ^ 2 + 4 * lbar * Ewxx))
    (hldot_bd : |ldot| ≤ rG * Real.sqrt cX * Real.sqrt V)
    (hw0_le : w0 ^ 2 ≤ (2 / γ) * V) (hF0_V : F0 ^ 2 ≤ L1 * cX * V) (hFl_V : Fl ^ 2 ≤ L1 * cX * V)
    (hnonlin3 : ldot * int_Fx ≤
      rG * Real.sqrt cX * ((1 / 2) * (L2 * cX + 2)) * (V * Real.sqrt V))
    (hnonlin4 : ldot * int_Fw ≤
      rG * Real.sqrt cX * ((1 / 2) * (L3 * cX + 2 / d1)) * (V * Real.sqrt V)) :
    d1 * (-D * Ewx - g * Ew - (γ * D - a / 2) * w0 ^ 2 + ldot * int_Fw) +
      (-D * Ewxx + a * int_wxx - g * Ewx - (1 / 2) * ldot * wxl ^ 2 -
        ldot * (Fl * wxl - γ * F0 * w0) - γ * g * w0 ^ 2 + ldot * int_Fx) +
      d2 * (-XQX + 2 * wxl * BdotPX) ≤
    -α * V +
      (rG * Real.sqrt cX * ((1 / 2) * L1 * cX + (γ / 2) * (L1 * cX + 2 / γ) +
        (1 / 2) * (L2 * cX + 2) + (d1 / 2) * (L3 * cX + 2 / d1))) * V ^ (3 / 2 : ℝ) := by
  have hnonlin1 : (|ldot| / 2) * Fl ^ 2 ≤
      (rG * Real.sqrt cX * ((1 / 2) * L1 * cX)) * (V * Real.sqrt V) :=
    (mul_le_mul (div_le_div_of_nonneg_right hldot_bd (by norm_num)) hFl_V (sq_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hnonlin2 : ldot * (γ * F0 * w0) ≤
      (rG * Real.sqrt cX * ((γ / 2) * (L1 * cX + 2 / γ))) * (V * Real.sqrt V) := by
    have habs : ldot * (γ * F0 * w0) ≤ |ldot| * γ * (|F0| * |w0|) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγ_pos]; exact le_of_eq (by ring))
    have h1 : |F0| * |w0| ≤ (1 / 2) * (L1 * cX * V + (2 / γ) * V) :=
      (abs_mul_le_half_sq_add F0 w0).trans
        (mul_le_mul_of_nonneg_left (add_le_add hF0_V hw0_le) (by norm_num))
    exact (habs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right hldot_bd hγ_pos.le) le_rfl
        (by positivity) (by positivity)).trans_eq (by ring))
  have hα_l2 : α ≤ 2 * g + D / (4 * lbar ^ 2) := by
    have h1 : d2 * (2 * d1 * D + g) / 4 ≤
        (4 * (2 * g + D / (4 * lbar ^ 2)) / (2 * d1 * D + g)) * (2 * d1 * D + g) / 4 := by gcongr
    have hEq : 4 * (2 * g + D / (4 * lbar ^ 2)) / (2 * d1 * D + g) * (2 * d1 * D + g) / 4 =
        2 * g + D / (4 * lbar ^ 2) := by field_simp [(by positivity : 2 * d1 * D + g ≠ 0)]
    linarith only [hα_d2, h1, hEq]
  have hα_w0 : α ≤ (2 * d1 * D + g) / 2 := by
    have h2 : d2 * (2 * d1 * D + g) / 4 ≤ 1 * (2 * d1 * D + g) / 4 := by gcongr
    linarith only [hα_d2, h2, show 0 ≤ 2 * d1 * D + g by positivity]
  have hcoeff_xx : -D + (D / 4 + D / 2) + d2 * (2 * vBsq / lamQmin * (4 * lbar)) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hd2_xx (by positivity : 0 ≤ 8 * lbar * vBsq)
    have hEq : D * lamQmin / (64 * lbar * vBsq + 1) * (64 * lbar * vBsq + 1) / 8 =
        D * lamQmin / 8 := by field_simp [(by positivity : 64 * lbar * vBsq + 1 ≠ 0)]
    have hpos : 0 ≤ D * lamQmin / (64 * lbar * vBsq + 1) := by positivity
    have hc : d2 * (8 * lbar * vBsq) ≤ D * lamQmin / 8 := by
      nlinarith only [hmul, hEq, hpos, mul_nonneg hlbar.le hvB0]
    have hEq2 : d2 * (2 * vBsq / lamQmin * (4 * lbar)) * lamQmin = d2 * (8 * lbar * vBsq) := by
      field_simp [hQmin.ne']; ring
    have hle := le_of_mul_le_mul_right (by linarith only [hc, hEq2, mul_pos hD hQmin] :
      d2 * (2 * vBsq / lamQmin * (4 * lbar)) * lamQmin ≤ (D / 4) * lamQmin) hQmin
    linarith only [hle]
  have hcoeff_w0 : -d1 * (γ * D - a / 2) + (γ * g / 2 - γ * g) +
      d2 * (2 * vBsq / lamQmin * (2 * γ ^ 2)) ≤ -α * (γ / 2) := by
    have hd1g : -d1 * (γ * D - a / 2) ≤ -d1 * (γ * D / 2) := by nlinarith only [hd1_pos, haD]
    have hmul := mul_le_mul_of_nonneg_right hd2_w0 (by positivity : 0 ≤ 4 * γ ^ 2 * vBsq)
    have hle : g * lamQmin / (16 * γ * vBsq + 1) * (4 * γ ^ 2 * vBsq) ≤
        g * lamQmin / (16 * γ * vBsq + 1) * ((16 * γ * vBsq + 1) * (γ / 4)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hγ_pos, hvB0]) (by positivity)
    have hEq : g * lamQmin / (16 * γ * vBsq + 1) * ((16 * γ * vBsq + 1) * (γ / 4)) =
        γ * g * lamQmin / 4 := by field_simp [(by positivity : 16 * γ * vBsq + 1 ≠ 0)]
    have hEq2 : d2 * (2 * vBsq / lamQmin * (2 * γ ^ 2)) * lamQmin = d2 * (4 * γ ^ 2 * vBsq) := by
      field_simp [hQmin.ne']; ring
    have hdiv := le_of_mul_le_mul_right (by linarith only [hmul, hle, hEq, hEq2] :
      d2 * (2 * vBsq / lamQmin * (2 * γ ^ 2)) * lamQmin ≤ (γ * g / 4) * lamQmin) hQmin
    linarith only [hd1g, hdiv, mul_le_mul_of_nonneg_right hα_w0 (by positivity : 0 ≤ γ / 2)]
  have hquad_Ew_Ewx : -d1 * D * Ewx - d1 * g * Ew + (a ^ 2 / D - g) * Ewx ≤
      -α * (d1 * ((1 / 2) * Ew)) - α * ((1 / 2) * Ewx) := by
    have ha2 : a ^ 2 / D ≤ (d1 * D) / 4 := by
      have h := mul_le_mul_of_nonneg_right hd1_ge (by positivity : 0 ≤ D / 4)
      have h1 : 4 * a ^ 2 / D ^ 2 * (D / 4) = a ^ 2 / D := by field_simp [hD.ne']
      linarith
    have ha2_Ewx :=
      mul_le_mul_of_nonneg_right (by linarith only [ha2] : a ^ 2 / D - g ≤ (d1 * D) / 4 - g) hEwx0
    have hpoinc_mul : (d1 * D / (8 * lbar ^ 2)) * Ew ≤ (d1 * D / 2) * Ewx :=
      (mul_le_mul_of_nonneg_left hpoinc (by positivity : 0 ≤ d1 * D / (8 * lbar ^ 2))).trans_eq
        (by field_simp [hlbar.ne']; ring)
    have hα_w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_l2
      (by positivity : 0 ≤ d1 / 2)) hEw0
    have hα_wx' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_wx
      (by norm_num : (0 : ℝ) ≤ 1 / 2)) hEwx0
    have hEq_w : (2 * g + D / (4 * lbar ^ 2)) * (d1 / 2) =
        d1 * g + d1 * D / (8 * lbar ^ 2) := by field_simp [hlbar.ne']; ring
    rw [hEq_w, add_mul] at hα_w
    linarith only [ha2_Ewx, hpoinc_mul, hα_w, hα_wx']
  have hquad_X : -d2 * (lamQmin / 2) * XdotX ≤ -α * (d2 * V3) := by
    have hα_mul := mul_le_mul hα_X hV3_le hV30 (by positivity)
    have hEq : lamQmin / (2 * lamPmax) * (lamPmax * XdotX) = (lamQmin / 2) * XdotX := by
      field_simp [hPmax.ne']
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hα_mul, hEq] :
      α * V3 ≤ (lamQmin / 2) * XdotX) hd2_pos.le
    linarith only [h1]
  have hxx_mul := mul_nonpos_of_nonpos_of_nonneg hcoeff_xx hEwxx0
  have hw0_mul := mul_le_mul_of_nonneg_right hcoeff_w0 (sq_nonneg w0)
  have hnonlin4' := mul_le_mul_of_nonneg_left hnonlin4 hd1_pos.le
  rw [← mul_sqrt_eq_rpow_three_halves hV0]
  have hV_split : -α * V = -α * (d1 * ((1 / 2) * Ew)) - α * ((1 / 2) * Ewx) -
      α * ((γ / 2) * w0 ^ 2) - α * (d2 * V3) := by rw [hV_eq]; ring
  have hbeta_eq : rG * Real.sqrt cX * ((1 / 2) * L1 * cX + (γ / 2) * (L1 * cX + 2 / γ) +
        (1 / 2) * (L2 * cX + 2) + (d1 / 2) * (L3 * cX + 2 / d1)) * (V * Real.sqrt V) =
      (rG * Real.sqrt cX * ((1 / 2) * L1 * cX)) * (V * Real.sqrt V) +
      (rG * Real.sqrt cX * ((γ / 2) * (L1 * cX + 2 / γ))) * (V * Real.sqrt V) +
      (rG * Real.sqrt cX * ((1 / 2) * (L2 * cX + 2))) * (V * Real.sqrt V) +
      d1 * (rG * Real.sqrt cX * ((1 / 2) * (L3 * cX + 2 / d1)) * (V * Real.sqrt V)) := by
    field_simp [hd1_pos.ne']
  rw [hV_split, hbeta_eq]
  linarith only [hV2_bd, mul_le_mul_of_nonneg_left hV3_bd hd2_pos.le,
    hnonlin1, hnonlin2, hnonlin3, hnonlin4', hxx_mul, hw0_mul, hquad_Ew_Ewx, hquad_X]

/-- **Pointwise Lemma 1 (`\eqref{vdotbound}`, lines 589--598)**: at any time `t ≥ 0` where
`l t ≤ lbar` and `|p.rG * X t 0| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar))`, the total
Lyapunov functional satisfies `V'(t) ≤ -α V(t) + β V(t)^{3/2}` for any sufficiently large `d1`
and sufficiently small `d2 > 0`. -/
theorem lyapunov_vdot_bound_pointwise
    {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (closedLoopMatA p K)ᵀ * P + P * closedLoopMatA p K = -Q)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_ge : p.a / p.D ≤ γ)
    {lbar : ℝ} (hlbar : 0 < lbar) :
    ∃ D1 > 0, ∀ d1 ≥ D1, ∃ D2 > 0, ∀ d2 ∈ Set.Ioc 0 D2, ∃ beta > 0,
      ∀ {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
        IsTargetSystemSol p K γ w wx wt wxx wxt X l →
        ∀ {t : ℝ}, 0 ≤ t → l t ≤ lbar →
          |p.rG * X t 0| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar)) →
          ∃ V', HasDerivWithinAt (lyapunovTotal γ d1 d2 P w wx X l) V' (Set.Ici 0) t ∧
            V' ≤ -(lemmaOneAlpha p lbar d1 d2 hP.isHermitian hQ.isHermitian) *
              lyapunovTotal γ d1 d2 P w wx X l t +
              beta * (lyapunovTotal γ d1 d2 P w wx X l t) ^ (3 / 2 : ℝ) := by
  have hD := hp.1; have hg := hp.2.1; have hrG := hp.2.2.2.1
  have hQmin := lambdaMin_pos hQ; have hPmin := lambdaMin_pos hP; have hPmax := lambdaMax_pos hP
  let vB : Fin 2 → ℝ := p.vecB ᵥ* P
  have hvB0 := dotProduct_self_nonneg_fin2 vB
  let D1 : ℝ := max (4 * p.a ^ 2 / p.D ^ 2) 1
  have hD1 : 0 < D1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨D1, hD1, fun d1 hd1 ↦ ?_⟩
  have hd1_pos : 0 < d1 := lt_of_lt_of_le hD1 hd1
  let D2 : ℝ := min 1 (min (p.D * lambdaMin hQ.isHermitian / (64 * lbar * (vB ⬝ᵥ vB) + 1))
    (min (p.g * lambdaMin hQ.isHermitian / (16 * γ * (vB ⬝ᵥ vB) + 1))
      (4 * (2 * p.g + p.D / (4 * lbar ^ 2)) / (2 * d1 * p.D + p.g))))
  have hD2 : 0 < D2 := lt_min one_pos (lt_min (div_pos (mul_pos hD hQmin) (by positivity))
    (lt_min (div_pos (mul_pos hg hQmin) (by positivity)) (div_pos (by positivity) (by positivity))))
  refine ⟨D2, hD2, fun d2 hd2 ↦ ?_⟩
  have hd2_pos : 0 < d2 := hd2.1
  obtain ⟨L1, L2, L3, hL1, hL2, hL3, hF_bounds⟩ := exists_targetForcing_bounds p K hlbar.le
  let cX : ℝ := 1 / (d2 * lambdaMin hP.isHermitian)
  have hcX : 0 < cX := by positivity
  let beta : ℝ := p.rG * Real.sqrt cX *
    ((1 / 2) * L1 * cX + (γ / 2) * (L1 * cX + 2 / γ) +
      (1 / 2) * (L2 * cX + 2) + (d1 / 2) * (L3 * cX + 2 / d1))
  refine ⟨beta, by dsimp only [beta]; positivity, fun {w wx wt wxx wxt X l} hsol {t} ht hl_le
      hv_le ↦ ?_⟩
  refine ⟨_, hasDerivWithinAt_lyapunovTotal hP.isHermitian hlyap hsol ht, ?_⟩
  have hl_pos := hsol.l_pos ht
  have hw_c := continuousOn_space_Icc hsol.classicalField.continuousOn_u ht le_rfl le_rfl
  have hwx_c := continuousOn_space_Icc hsol.classicalField.continuousOn_ux ht le_rfl le_rfl
  have hwxx_c := continuousOn_space_Icc hsol.classicalField.continuousOn_uxx ht le_rfl le_rfl
  have hpoinc := poincare_dirichlet_right_bound hl_pos.le hl_le hw_c hwx_c
    (fun x hx ↦ hsol.classicalField.hasDerivWithinAt_space ht hx) (hsol.bc_right ht)
  have hagmon := agmon_robin_endpoint (w := fun x ↦ w x t) hl_pos.le hl_le hwx_c hwxx_c
    (fun x hx ↦ hsol.classicalField.hasDerivWithinAt_space_deriv ht hx) (hsol.bc_left ht)
  set ldot : ℝ := p.rG * X t 0
  set Ew : ℝ := ∫ x in (0 : ℝ)..(l t), w x t ^ 2
  set Ewx : ℝ := ∫ x in (0 : ℝ)..(l t), wx x t ^ 2
  set Ewxx : ℝ := ∫ x in (0 : ℝ)..(l t), wxx x t ^ 2
  set V : ℝ := lyapunovTotal γ d1 d2 P w wx X l t
  have hnn : ∀ f : ℝ → ℝ, 0 ≤ ∫ x in (0 : ℝ)..(l t), f x ^ 2 := fun f ↦
    intervalIntegral.integral_nonneg hl_pos.le fun _ _ ↦ sq_nonneg _
  have hV0 := lyapunovTotal_nonneg hγ_pos.le hd1_pos.le hd2_pos.le hP w wx X l hl_pos.le
  have hV2_bd := lyapunov_vdot_v2_quad_bound hp hγ_pos hlbar hl_pos hl_le hwx_c hwxx_c
    (fun x hx ↦ hsol.classicalField.hasDerivWithinAt_space_deriv ht hx) (hsol.bc_left ht) hv_le
    (F_end := targetForcingVec p K (l t - l t) ⬝ᵥ X t)
  have hV3_bd : -(X t ⬝ᵥ (Q *ᵥ X t)) + 2 * wx (l t) t * (p.vecB ⬝ᵥ (P *ᵥ X t)) ≤
      -(lambdaMin hQ.isHermitian / 2) * (X t ⬝ᵥ X t) + (2 * (vB ⬝ᵥ vB) / lambdaMin hQ.isHermitian) *
        (2 * γ ^ 2 * w 0 t ^ 2 + 4 * lbar * Ewxx) := by
    have hQray := lambdaMin_mul_dotProduct_le hQ.isHermitian (X t)
    have hy := young_two_dotProduct (v := vB) (X := X t) (wx_end := wx (l t) t) hQmin
    have hwx_ag := mul_le_mul_of_nonneg_left hagmon
      (by positivity : 0 ≤ 2 * (vB ⬝ᵥ vB) / lambdaMin hQ.isHermitian)
    rw [Matrix.dotProduct_mulVec p.vecB P (X t)]; linarith only [hQray, hy, hwx_ag]
  have hX_le_cXV : X t ⬝ᵥ X t ≤ cX * V := by
    have hV3 := d2_mul_lyapunovV3_le_lyapunovTotal hγ_pos.le hd1_pos.le w wx X P l hl_pos.le
      (d2 := d2)
    rw [lyapunovV3_apply] at hV3
    have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (lambdaMin_mul_dotProduct_le hP.isHermitian (X t)) hd2_pos.le).trans hV3) hcX.le
    exact hmul.trans_eq' (by dsimp only [cX]; field_simp [hd2_pos.ne', hPmin.ne'])
  have hldot_bd : |ldot| ≤ p.rG * Real.sqrt cX * Real.sqrt V := by
    have hXt0 : (X t 0) ^ 2 ≤ X t ⬝ᵥ X t := by
      simp only [dotProduct, Fin.sum_univ_two]; linarith [sq_nonneg (X t 1)]
    have hsq : |ldot| ^ 2 ≤ (p.rG * Real.sqrt cX * Real.sqrt V) ^ 2 := by
      rw [sq_abs]
      calc (p.rG * X t 0) ^ 2 ≤ p.rG ^ 2 * (cX * V) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hXt0.trans hX_le_cXV) (sq_nonneg _)
        _ = (p.rG * Real.sqrt cX * Real.sqrt V) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hcX.le, Real.sq_sqrt hV0]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hw0_le : w 0 t ^ 2 ≤ (2 / γ) * V :=
    (mul_le_mul_of_nonneg_left
      (boundary_sq_le_lyapunovTotal (γ := γ) hd1_pos.le hd2_pos.le hP w wx X l hl_pos.le)
      (by positivity : 0 ≤ 2 / γ)).trans_eq' (by field_simp [hγ_pos.ne'])
  have hEw_le : Ew ≤ (2 / d1) * V := by
    have hb := d1_mul_lyapunovV1_le_lyapunovTotal hγ_pos.le hd2_pos.le hP w wx X l hl_pos.le
      (d1 := d1)
    rw [lyapunovV1_apply] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / d1)).trans_eq'
      (by dsimp only [Ew]; field_simp [hd1_pos.ne'])
  have hEwx_le : Ewx ≤ 2 * V := by
    have hb := lyapunovV2_le_lyapunovTotal hγ_pos.le hd1_pos.le hd2_pos.le hP w wx X l hl_pos.le
    rw [lyapunovV2_apply] at hb; linarith only [hb]
  obtain ⟨hF0_bd, hFl_bd, hFx_int_bd, hF_int_bd⟩ := hF_bounds hl_pos.le hl_le (X t)
  have hsc : ∀ {A L : ℝ}, 0 ≤ L → A ≤ L * (X t ⬝ᵥ X t) → A ≤ L * cX * V := fun hL hA ↦
    hA.trans ((mul_le_mul_of_nonneg_left hX_le_cXV hL).trans_eq (mul_assoc _ _ _).symm)
  have hnonlin3 := nonlin_integral_bound hl_pos.le (by positivity)
    (continuousOn_forcingDeriv p K (X t) (l t)) hwx_c (hsc hL2.le hFx_int_bd) hEwx_le hldot_bd
  have hnonlin4 := nonlin_integral_bound hl_pos.le (by positivity)
    (continuousOn_forcing p K (X t) (l t)) hw_c (hsc hL3.le hF_int_bd) hEw_le hldot_bd
  have hV_eq : V = d1 * ((1 / 2) * Ew) + (1 / 2) * Ewx + (γ / 2) * w 0 t ^ 2 +
      d2 * lyapunovV3 P X t := by
    dsimp only [V]; rw [lyapunovTotal_apply, lyapunovV1_apply, lyapunovV2_apply]
  exact lyapunov_vdot_scalar_combine (α := lemmaOneAlpha p lbar d1 d2 hP.isHermitian hQ.isHermitian)
    hD hg hrG hγ_pos ((div_le_iff₀ hD).1 hγ_ge) hlbar
    ((le_max_left _ _).trans hd1) hd1_pos hd2_pos (hd2.2.trans (min_le_left _ _))
    (hd2.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hd2.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hd2.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    hQmin hPmax hvB0 hL1 hcX
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hnn _) (hnn _) (hnn _) hV0 (lyapunovV3_nonneg hP X t) hV_eq
    (dotProduct_le_lambdaMax_mul_dotProduct hP.isHermitian (X t)) hpoinc
    hV2_bd hV3_bd hldot_bd hw0_le (hsc hL1.le hF0_bd) (hsc hL1.le hFl_bd) hnonlin3 hnonlin4

/-- **Lemma 1 (``, lines 589--598)**: global-in-`t` nonlinear Lyapunov decay
inequality `V'(t) ≤ -α V(t) + β V(t)^{3/2}` for all `t ≥ 0` along any target-system solution
satisfying `l t ≤ lbar` and `|p.rG * X t 0| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar))` for all
`t ≥ 0`. -/
theorem lyapunov_vdot_bound_lemma1
    {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (closedLoopMatA p K)ᵀ * P + P * closedLoopMatA p K = -Q)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_ge : p.a / p.D ≤ γ)
    {lbar : ℝ} (hlbar : 0 < lbar) :
    ∃ D1 > 0, ∀ d1 ≥ D1, ∃ D2 > 0, ∀ d2 ∈ Set.Ioc 0 D2, ∃ beta > 0,
      ∀ {w wx wt wxx wxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ},
        IsTargetSystemSol p K γ w wx wt wxx wxt X l →
        (∀ t ≥ 0, l t ≤ lbar) →
        (∀ t ≥ 0, |p.rG * X t 0| ≤ min (p.g / (4 * γ)) (p.D / (8 * lbar))) →
        ∀ t ≥ 0, ∃ V', HasDerivWithinAt (lyapunovTotal γ d1 d2 P w wx X l) V' (Set.Ici 0) t ∧
          V' ≤ -(lemmaOneAlpha p lbar d1 d2 hP.isHermitian hQ.isHermitian) *
            lyapunovTotal γ d1 d2 P w wx X l t +
            beta * (lyapunovTotal γ d1 d2 P w wx X l t) ^ (3 / 2 : ℝ) := by
  obtain ⟨D1, hD1, hrest⟩ := lyapunov_vdot_bound_pointwise hp hP hQ hlyap hγ_pos hγ_ge hlbar
  refine ⟨D1, hD1, fun d1 hd1 ↦ ?_⟩
  obtain ⟨D2, hD2, hpt⟩ := hrest d1 hd1
  refine ⟨D2, hD2, fun d2 hd2 ↦ ?_⟩
  obtain ⟨beta, hbeta, hgoal⟩ := hpt d2 hd2
  exact ⟨beta, hbeta, fun hsol hl_le hv_le t ht ↦ hgoal hsol ht (hl_le t ht) (hv_le t ht)⟩

end LemmaOne

end Papers.arxiv_2109_14095

end
