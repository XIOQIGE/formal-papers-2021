module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.ProblemStatement

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nullcline Geometry, Characteristic Velocities, and Phase Portrait Classification

Formalizes the phase-portrait nullcline analysis of `\eqref{eq:dyn_sys_cap_non-eq}` and
`\eqref{eq:dyn_sys_cap_diff}` in Section 4.2 (`04-Dyn-system.tex`):

1. **Ray slope unimodality & nullcline roots**: for every concentration `c ∈ [0, 1]` and
   adsorption parameter `d₁ > 0`, the ray slope `σ(s, c) = f(s, c) / (s + d₁)` is strictly
   unimodal on `[0, 1]` with unique interior maximizer `sTan f d₁ c ∈ (s^I(c), 1)` and peak
   velocity `vTan f d₁ c > 1 / (1 + d₁)`. For `v ≤ vTan f d₁ c`, the horizontal slice
   `{s ∈ [0, 1] : f(s, c) = v(s + d₁)}` admits a unique lower root `sLower f d₁ c v` (with
   `f_s > v` when `v < vTan`, strictly increasing and continuous in `v`) and (for `v ≥ 1/(1+d₁)`)
   a unique upper root `sUpper f d₁ c v` (with `f_s < v` when `v < vTan`, strictly decreasing
   and continuous in `v`).
2. **Characteristic velocities `vMin < vMax`**: by `(F4)`, `c ↦ vTan f d₁ c` is continuous and
   strictly quasiconvex on `[0, 1]` with a unique global minimizer `cStar f d₁ ∈ (0, 1)` and
   `vMin f d₁ = vTan f d₁ (cStar f d₁)`. At `v = vMin`, the tangent saturation `s_* = sTan (cStar)`
   lies strictly between `sLower c vMin` and `sUpper c vMin` for every `c ≠ cStar`. This yields
   `1 / (1 + d₁) < vMin < vMax < ∞`, where `vMax` separates Type II from either Type II-III
   (with Type III present) or Type II-IV (when Type III is omitted).
3. **Complete 10-class phase portrait classification & Remark 2**:
   formalizes the five wide portrait classes (`Type 0`, `Type I`, `Type II`, `Type III`, `Type IV`)
   and five border classes (`Type 0-I`, `Type I-II`, `Type II-III`, `Type II-IV`, `Type III-IV`),
   proves their exact monotone evolution in `v`, and verifies that direct transitions `I → III`,
   `I → IV`, and `0 → II/III/IV` as well as multi-branch overlaps (>2 nullcline roots on a slice)
   are impossible under `(F1)`--`(F4)`.

## Main declarations

* `Papers.arxiv_2111_15001.raySlope`, `rayNumer`, `sTan`, `vTan`, `sLower`, `sUpper`:
  ray slope, tangent point, peak curve `vTan(c)`, and nullcline roots `s₁(c, v) ≤ s₂(c, v)`.
* `Papers.arxiv_2111_15001.cStar`, `vMin`, `vMax`, `vMin_and_cStar_spec`, `vMax_spec`:
  unique interior minimum `c_* ∈ (0, 1)` and strict velocity bounds `1/(1 + d₁) < vMin < vMax`.
* `Papers.arxiv_2111_15001.PortraitType`, `classifyPortrait`, `classifyPortrait_spec`:
  the 5 wide and 5 intermediate borderline phase portrait classes of Section 4.2.2.
* `Papers.arxiv_2111_15001.remark_bad_portraits`:
  impossibility of Type II collapse, non-adjacent transitions, and multi-branch overlaps.

## Source correspondence

* `04-Dyn-system.tex` §4.2: nullclines, `v_min`, `v_max`, classification, and
  `\label{remark_bad_portraits}`.

## Formalization Notes

None in Section 4.2.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

/-! ### 1. Ray Slope Unimodality and Single-Slice Nullcline Roots -/

section RaySlopeAndRoots

/-- Ray slope `σ(s, c) = f(s, c) / (s + d₁)` from `Q = (-d₁, 0)` to `(s, f(s, c))`. -/
def raySlope (f : ℝ × ℝ → ℝ) (d₁ s c : ℝ) : ℝ :=
  f (s, c) / (s + d₁)

theorem raySlope_def (f : ℝ × ℝ → ℝ) (d₁ : ℝ) :
    raySlope f d₁ = fun s c ↦ f (s, c) / (s + d₁) := rfl

@[simp, grind =]
theorem raySlope_apply (f : ℝ × ℝ → ℝ) (d₁ s c : ℝ) :
    raySlope f d₁ s c = f (s, c) / (s + d₁) := rfl

/-- Numerator `N(s, c) = f_s(s, c) * (s + d₁) - f(s, c)` of `(s + d₁)^2 ∂_s σ(s, c)`. -/
def rayNumer (f : ℝ × ℝ → ℝ) (d₁ s c : ℝ) : ℝ :=
  partialS f s c * (s + d₁) - f (s, c)

theorem rayNumer_def (f : ℝ × ℝ → ℝ) (d₁ : ℝ) :
    rayNumer f d₁ = fun s c ↦ partialS f s c * (s + d₁) - f (s, c) := rfl

@[simp, grind =]
theorem rayNumer_apply (f : ℝ × ℝ → ℝ) (d₁ s c : ℝ) :
    rayNumer f d₁ s c = partialS f s c * (s + d₁) - f (s, c) := rfl

/-- Tangent saturation `s_tan(c) ∈ (0, 1)` maximizing `s ↦ f(s, c) / (s + d₁)` on `[0, 1]`. -/
def sTan (f : ℝ × ℝ → ℝ) (d₁ c : ℝ) : ℝ :=
  sSup {s ∈ Icc (0 : ℝ) 1 | 0 ≤ rayNumer f d₁ s c}

/-- Maximum ray slope `v_tan(c) = sup_{s ∈ [0, 1]} f(s, c) / (s + d₁)`. -/
def vTan (f : ℝ × ℝ → ℝ) (d₁ c : ℝ) : ℝ :=
  sSup ((fun s ↦ raySlope f d₁ s c) '' Icc (0 : ℝ) 1)

theorem vTan_def (f : ℝ × ℝ → ℝ) (d₁ : ℝ) :
    vTan f d₁ = fun c ↦ sSup ((fun s ↦ raySlope f d₁ s c) '' Icc (0 : ℝ) 1) := rfl

private lemma contDiffOn_sSlice {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ 2 (fun s ↦ f (s, c)) (Icc 0 1) :=
  hf.1.comp ((contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)).prodMk contDiffOn_const)
    fun _ hs ↦ ⟨hs, hc⟩

private lemma contDiffOn_cSlice {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ 2 (fun c ↦ f (s, c)) (Icc 0 1) :=
  hf.1.comp (contDiffOn_const.prodMk (contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)))
    fun _ hc ↦ ⟨hs, hc⟩

private lemma hasDerivAt_sSlice {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ f (x, c)) (partialS f s c) s := by
  rw [partialS_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact (((contDiffOn_sSlice hf hc).differentiableOn (by decide) s
    (Ioo_subset_Icc_self hs)).differentiableAt (Icc_mem_nhds hs.1 hs.2)).hasDerivAt

private lemma hasDerivAt_cSlice {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ f (s, y)) (partialC f s c) c := by
  rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
  exact (((contDiffOn_cSlice hf hs).differentiableOn (by decide) c
    (Ioo_subset_Icc_self hc)).differentiableAt (Icc_mem_nhds hc.1 hc.2)).hasDerivAt

private lemma hasDerivAt_partialS_sSlice {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ partialS f x c) (partialSS f s c) s := by
  have hderiv : ContDiffOn ℝ 1 (derivWithin (fun x ↦ f (x, c)) (Icc 0 1)) (Icc 0 1) :=
    (contDiffOn_sSlice hf hc).derivWithin (uniqueDiffOn_Icc zero_lt_one)
      (m := (1 : ℕ∞)) (by decide)
  rw [partialSS_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact ((hderiv.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
    (Icc_mem_nhds hs.1 hs.2)).hasDerivAt

private lemma continuousOn_rayNumer {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    (d₁ : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun s ↦ rayNumer f d₁ s c) (Icc 0 1) := by
  have hslice := contDiffOn_sSlice hf hc
  have hps : ContinuousOn (fun s ↦ partialS f s c) (Icc 0 1) :=
    hslice.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by decide)
  exact (hps.mul (continuous_id.continuousOn.add continuousOn_const)).sub hslice.continuousOn

private lemma hasDerivAt_rayNumer {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    (d₁ : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ rayNumer f d₁ x c) (partialSS f s c * (s + d₁)) s := by
  have h4 := ((hasDerivAt_partialS_sSlice hf hc hs).mul ((hasDerivAt_id s).add_const d₁)).sub
    (hasDerivAt_sSlice hf hc hs)
  refine h4.congr_deriv ?_
  simp only [id_eq]
  ring

private lemma hasDerivAt_raySlope {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ raySlope f d₁ x c) (rayNumer f d₁ s c / (s + d₁) ^ 2) s := by
  refine ((hasDerivAt_sSlice hf hc hs).div ((hasDerivAt_id s).add_const d₁)
    (by simp only [id_eq]; linarith [hs.1])).congr_deriv ?_
  simp only [id_eq, rayNumer_apply]
  ring

private lemma continuousOn_raySlope_s {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun s ↦ raySlope f d₁ s c) (Icc 0 1) :=
  (contDiffOn_sSlice hf hc).continuousOn.div
    (continuous_id.continuousOn.add continuousOn_const) fun s hs ↦ by linarith [hs.1]

/-- Joint continuity of `partialS f` and `partialC f` on `(0, 1) × (0, 1)`. -/
theorem continuousOn_partialS_and_partialC {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f) :
    ContinuousOn (fun p : ℝ × ℝ ↦ partialS f p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ partialC f p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have hfd : ContinuousOn (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (Icc 0 1 ×ˢ Icc 0 1) := hf.1.continuousOn_fderivWithin hU (by decide)
  have hnhds : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 p := fun p hp ↦
    prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) (Icc_mem_nhds hp.2.1 hp.2.2)
  have hdiff : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivAt f (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) p) p := fun p hp ↦
    ((hf.1.differentiableOn (by decide) p (prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self hp)).hasFDerivWithinAt).hasFDerivAt (hnhds p hp)
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn
      (hfd.mono hsub)).congr fun p hp ↦ ?_,
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn
      (hfd.mono hsub)).congr fun p hp ↦ ?_⟩
  · have hcomp : HasDerivAt (fun x : ℝ ↦ f (x, p.2))
        (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) p (1, 0)) p.1 :=
      (hdiff p hp).comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    rw [partialS_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)]
    exact hcomp.deriv
  · have hcomp : HasDerivAt (fun y : ℝ ↦ f (p.1, y))
        (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) p (0, 1)) p.2 :=
      (hdiff p hp).comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hp.2.1 hp.2.2)]
    exact hcomp.deriv

/-- On `[0, 1]`, `sTan f d₁ c ∈ (0, 1)` is the unique zero of `rayNumer f d₁ · c` on `(0, 1)`,
and `s ↦ raySlope f d₁ s c` strictly increases on `[0, sTan f d₁ c]` and strictly decreases on
`[sTan f d₁ c, 1]`. -/
theorem raySlope_unimodal {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    sTan f d₁ c ∈ Ioo (0 : ℝ) 1 ∧
      rayNumer f d₁ (sTan f d₁ c) c = 0 ∧
      (∀ s ∈ Ioo (0 : ℝ) (sTan f d₁ c), 0 < rayNumer f d₁ s c) ∧
      (∀ s ∈ Ioo (sTan f d₁ c) 1, rayNumer f d₁ s c < 0) ∧
      StrictMonoOn (fun s ↦ raySlope f d₁ s c) (Icc 0 (sTan f d₁ c)) ∧
      StrictAntiOn (fun s ↦ raySlope f d₁ s c) (Icc (sTan f d₁ c) 1) ∧
      vTan f d₁ c = raySlope f d₁ (sTan f d₁ c) c := by
  obtain ⟨sI, ⟨hsI_mem, hsI_pos, hsI_neg⟩, _⟩ := hf.2.2.2.2.1 c hc
  have hcontN := continuousOn_rayNumer hf d₁ hc
  have hN0 : rayNumer f d₁ 0 c = 0 := by
    simp only [rayNumer_apply, zero_add, (hf.2.1 c hc).1, (hf.2.2.2.1 c hc).1, zero_mul, sub_zero]
  have hN1 : rayNumer f d₁ 1 c = -1 := by
    simp only [rayNumer_apply, (hf.2.1 c hc).2, (hf.2.2.2.1 c hc).2, zero_mul, zero_sub]
  have hmono1 : StrictMonoOn (fun s ↦ rayNumer f d₁ s c) (Icc 0 sI) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 sI)
      (hcontN.mono (Icc_subset_Icc_right hsI_mem.2.le)) fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_rayNumer hf d₁ hc ⟨hs.1, hs.2.trans hsI_mem.2⟩).deriv]
        exact mul_pos (hsI_pos s hs) (by linarith [hs.1])
  have hanti2 : StrictAntiOn (fun s ↦ rayNumer f d₁ s c) (Icc sI 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc sI 1)
      (hcontN.mono (Icc_subset_Icc_left hsI_mem.1.le)) fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_rayNumer hf d₁ hc ⟨hsI_mem.1.trans hs.1, hs.2⟩).deriv]
        exact mul_neg_of_neg_of_pos (hsI_neg s hs) (by linarith [hs.1, hsI_mem.1])
  have hNsI : 0 < rayNumer f d₁ sI c :=
    hN0 ▸ hmono1 (left_mem_Icc.mpr hsI_mem.1.le) (right_mem_Icc.mpr hsI_mem.1.le) hsI_mem.1
  obtain ⟨st, hst_Icc, hst_zero⟩ := intermediate_value_Icc' hsI_mem.2.le
    (hcontN.mono (Icc_subset_Icc_left hsI_mem.1.le)) ⟨by linarith [hN1], hNsI.le⟩
  dsimp only at hst_zero
  have hst_gt_sI : sI < st := lt_of_le_of_ne hst_Icc.1 fun h ↦ by rw [← h] at hst_zero; linarith
  have hst_lt_1 : st < 1 := lt_of_le_of_ne hst_Icc.2 fun h ↦ by rw [h] at hst_zero; linarith
  have hst_mem : st ∈ Ioo (0 : ℝ) 1 := ⟨hsI_mem.1.trans hst_gt_sI, hst_lt_1⟩
  have hN_pos : ∀ s ∈ Ioo (0 : ℝ) st, 0 < rayNumer f d₁ s c := by
    intro s hs
    rcases le_or_gt s sI with hle | hgt
    · exact hN0 ▸ hmono1 (left_mem_Icc.mpr hsI_mem.1.le) ⟨hs.1.le, hle⟩ hs.1
    · exact hst_zero ▸ hanti2 ⟨hgt.le, (hs.2.trans hst_lt_1).le⟩ ⟨hst_gt_sI.le, hst_lt_1.le⟩ hs.2
  have hN_neg : ∀ s ∈ Ioo st 1, rayNumer f d₁ s c < 0 := by
    intro s hs
    rw [← hst_zero]
    exact hanti2 ⟨hst_gt_sI.le, hst_lt_1.le⟩ ⟨(hst_gt_sI.trans hs.1).le, hs.2.le⟩ hs.1
  have hset_eq : {s ∈ Icc (0 : ℝ) 1 | 0 ≤ rayNumer f d₁ s c} = Icc 0 st := by
    ext s
    refine ⟨fun ⟨hs01, hsN⟩ ↦ ⟨hs01.1, ?_⟩, fun hs ↦ ⟨⟨hs.1, hs.2.trans hst_lt_1.le⟩, ?_⟩⟩
    · by_contra hgt
      push Not at hgt
      rcases eq_or_lt_of_le hs01.2 with rfl | hs1
      · linarith
      · exact (hN_neg s ⟨hgt, hs1⟩).not_ge hsN
    · rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · linarith
      · rcases eq_or_lt_of_le hs.2 with rfl | hsst
        · exact hst_zero.ge
        · exact (hN_pos s ⟨hs0, hsst⟩).le
  have hsTan_eq : sTan f d₁ c = st := by
    rw [sTan, hset_eq, csSup_Icc hst_mem.1.le]
  rw [hsTan_eq]
  have hcontR := continuousOn_raySlope_s hf hd1 hc
  have hmonoR : StrictMonoOn (fun s ↦ raySlope f d₁ s c) (Icc 0 st) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 st) (hcontR.mono (Icc_subset_Icc_right hst_lt_1.le))
      fun s hs ↦ by
        rw [interior_Icc] at hs
        have hder := (hasDerivAt_raySlope hf hd1 hc ⟨hs.1, hs.2.trans hst_lt_1⟩).deriv
        rw [hder]
        exact div_pos (hN_pos s hs) (sq_pos_of_pos (by linarith [hs.1]))
  have hantiR : StrictAntiOn (fun s ↦ raySlope f d₁ s c) (Icc st 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc st 1) (hcontR.mono (Icc_subset_Icc_left hst_mem.1.le))
      fun s hs ↦ by
        rw [interior_Icc] at hs
        have hder := (hasDerivAt_raySlope hf hd1 hc ⟨hst_mem.1.trans hs.1, hs.2⟩).deriv
        rw [hder]
        exact div_neg_of_neg_of_pos (hN_neg s hs) (sq_pos_of_pos (by linarith [hs.1, hst_mem.1]))
  have hvTan_eq : vTan f d₁ c = raySlope f d₁ st c := by
    rw [vTan]
    have hne : ((fun s ↦ raySlope f d₁ s c) '' Icc (0 : ℝ) 1).Nonempty :=
      ⟨raySlope f d₁ st c, st, Ioo_subset_Icc_self hst_mem, rfl⟩
    refine le_antisymm (csSup_le hne ?_)
      (le_csSup (isCompact_Icc.image_of_continuousOn hcontR).bddAbove
        ⟨st, Ioo_subset_Icc_self hst_mem, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s st with hle | hle
    · exact hmonoR.monotoneOn ⟨hs.1, hle⟩ (right_mem_Icc.mpr hst_mem.1.le) hle
    · exact hantiR.antitoneOn (left_mem_Icc.mpr hst_lt_1.le) ⟨hle, hs.2⟩ hle
  exact ⟨hst_mem, hst_zero, hN_pos, hN_neg, hmonoR, hantiR, hvTan_eq⟩

/-- Peak ray slope `vTan f d₁ c` strictly exceeds the endpoint chord slope `1 / (1 + d₁)`. -/
theorem one_div_one_add_lt_vTan {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    1 / (1 + d₁) < vTan f d₁ c := by
  obtain ⟨hst, _, _, _, _, hanti, hvTan⟩ := raySlope_unimodal hf hd1 hc
  rw [hvTan]
  have h1 : raySlope f d₁ 1 c = 1 / (1 + d₁) := by
    simp [raySlope_apply, (hf.2.1 c hc).2]
  rw [← h1]
  exact hanti (left_mem_Icc.mpr hst.2.le) (right_mem_Icc.mpr hst.2.le) hst.2

/-- Strict global maximality of `sTan f d₁ c`: `raySlope f d₁ s c < vTan f d₁ c` for `s ≠ sTan`. -/
theorem raySlope_lt_vTan_of_ne {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ sTan f d₁ c) :
    raySlope f d₁ s c < vTan f d₁ c := by
  obtain ⟨hst, _, _, _, hmono, hanti, hvTan⟩ := raySlope_unimodal hf hd1 hc
  rw [hvTan]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hs.1, hlt.le⟩ (right_mem_Icc.mpr hst.1.le) hlt
  · exact hanti (left_mem_Icc.mpr hst.2.le) ⟨hgt.le, hs.2⟩ hgt

/-- Non-strict global bound `raySlope f d₁ s c ≤ vTan f d₁ c` for all `s ∈ [0, 1]`. -/
theorem raySlope_le_vTan {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    raySlope f d₁ s c ≤ vTan f d₁ c := by
  rcases eq_or_ne s (sTan f d₁ c) with rfl | hne
  · exact (raySlope_unimodal hf hd1 hc).2.2.2.2.2.2.ge
  · exact (raySlope_lt_vTan_of_ne hf hd1 hc hs hne).le

/-- Lower nullcline root `s₁(c, v) ∈ [0, sTan c]` solving `raySlope f d₁ s c = v`. -/
def sLower (f : ℝ × ℝ → ℝ) (d₁ c v : ℝ) : ℝ :=
  sSup {s ∈ Icc (0 : ℝ) (sTan f d₁ c) | raySlope f d₁ s c ≤ v}

/-- Upper nullcline root `s₂(c, v) ∈ [sTan c, 1]` solving `raySlope f d₁ s c = v`. -/
def sUpper (f : ℝ × ℝ → ℝ) (d₁ c v : ℝ) : ℝ :=
  sInf {s ∈ Icc (sTan f d₁ c) 1 | raySlope f d₁ s c ≤ v}

/-- Properties of the lower nullcline branch `sLower f d₁ c v` for `0 < v ≤ vTan f d₁ c`. -/
theorem sLower_spec {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {v : ℝ} (hv0 : 0 < v) (hv_le : v ≤ vTan f d₁ c) :
    sLower f d₁ c v ∈ Ioc (0 : ℝ) (sTan f d₁ c) ∧
      f (sLower f d₁ c v, c) = v * (sLower f d₁ c v + d₁) ∧
      (∀ s ∈ Icc (0 : ℝ) (sTan f d₁ c), f (s, c) = v * (s + d₁) ↔ s = sLower f d₁ c v) ∧
      (∀ s ∈ Ico (0 : ℝ) (sLower f d₁ c v), f (s, c) < v * (s + d₁)) ∧
      (v < vTan f d₁ c → sLower f d₁ c v < sTan f d₁ c ∧ v < partialS f (sLower f d₁ c v) c) ∧
      (v = vTan f d₁ c → sLower f d₁ c v = sTan f d₁ c) := by
  obtain ⟨hst, _, hN_pos, _, hmono, _, hvTan⟩ := raySlope_unimodal hf hd1 hc
  have hcont := continuousOn_raySlope_s hf hd1 hc
  have hR0 : raySlope f d₁ 0 c = 0 := by simp [raySlope_apply, (hf.2.1 c hc).1]
  have hv_mem : v ∈ Icc (raySlope f d₁ 0 c) (raySlope f d₁ (sTan f d₁ c) c) :=
    ⟨by linarith [hR0], by rwa [← hvTan]⟩
  obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ := intermediate_value_Icc hst.1.le
    (hcont.mono (Icc_subset_Icc_right hst.2.le)) hv_mem
  dsimp only at hs₁_eq
  have hs₁_pos : 0 < s₁ := by
    rcases eq_or_lt_of_le hs₁_Icc.1 with rfl | hlt
    · linarith [hR0]
    · exact hlt
  have hs₁_mem : s₁ ∈ Ioc (0 : ℝ) (sTan f d₁ c) := ⟨hs₁_pos, hs₁_Icc.2⟩
  have hset_eq : {s ∈ Icc (0 : ℝ) (sTan f d₁ c) | raySlope f d₁ s c ≤ v} = Icc 0 s₁ := by
    ext s
    refine ⟨fun ⟨hsI, hsR⟩ ↦ ⟨hsI.1, ?_⟩, fun hs ↦ ⟨⟨hs.1, hs.2.trans hs₁_mem.2⟩, ?_⟩⟩
    · by_contra hgt
      push Not at hgt
      refine (hmono hs₁_Icc hsI hgt).not_ge ?_
      change raySlope f d₁ s c ≤ raySlope f d₁ s₁ c; rw [hs₁_eq]; exact hsR
    · rw [← hs₁_eq]
      exact hmono.monotoneOn ⟨hs.1, hs.2.trans hs₁_mem.2⟩ hs₁_Icc hs.2
  have hsLower_eq : sLower f d₁ c v = s₁ := by
    rw [sLower, hset_eq, csSup_Icc hs₁_pos.le]
  rw [hsLower_eq]
  have hdenom_pos : ∀ s : ℝ, 0 ≤ s → 0 < s + d₁ := fun s hs ↦ by linarith
  have heq_s₁ : f (s₁, c) = v * (s₁ + d₁) := by
    have hR := hs₁_eq
    rw [raySlope_apply] at hR
    exact (div_eq_iff (hdenom_pos s₁ hs₁_pos.le).ne').mp hR
  refine ⟨hs₁_mem, heq_s₁, fun s hs ↦ ?_, fun s hs ↦ ?_, fun hv_lt ↦ ?_, fun hv_eq ↦ ?_⟩
  · constructor
    · intro hfeq
      have hReq : raySlope f d₁ s c = raySlope f d₁ s₁ c := by
        rw [raySlope_apply, raySlope_apply, hfeq, heq_s₁,
          mul_div_cancel_right₀ _ (hdenom_pos s hs.1).ne',
          mul_div_cancel_right₀ _ (hdenom_pos s₁ hs₁_pos.le).ne']
      exact hmono.injOn hs hs₁_Icc hReq
    · rintro rfl
      exact heq_s₁
  · have hlt : raySlope f d₁ s c < v := by
      rw [← hs₁_eq]
      exact hmono ⟨hs.1, hs.2.le.trans hs₁_mem.2⟩ hs₁_Icc hs.2
    rw [raySlope_apply, div_lt_iff₀ (hdenom_pos s hs.1)] at hlt
    exact hlt
  · have hlt_st : s₁ < sTan f d₁ c := by
      rcases eq_or_lt_of_le hs₁_mem.2 with rfl | hlt
      · rw [hvTan] at hv_lt; exact absurd hs₁_eq.symm hv_lt.ne
      · exact hlt
    have hN := hN_pos s₁ ⟨hs₁_pos, hlt_st⟩
    rw [rayNumer_apply, heq_s₁] at hN
    have hlt_ps : v < partialS f s₁ c := by
      have : 0 < (partialS f s₁ c - v) * (s₁ + d₁) := by linarith
      nlinarith [hdenom_pos s₁ hs₁_pos.le]
    exact ⟨hlt_st, hlt_ps⟩
  · rw [hvTan] at hv_eq
    exact hmono.injOn hs₁_Icc (right_mem_Icc.mpr hst.1.le) (hs₁_eq.trans hv_eq)

/-- Properties of the upper nullcline branch `sUpper f d₁ c v` for `1/(1+d₁) ≤ v ≤ vTan f d₁ c`. -/
theorem sUpper_spec {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {v : ℝ} (hv_ge : 1 / (1 + d₁) ≤ v) (hv_le : v ≤ vTan f d₁ c) :
    sUpper f d₁ c v ∈ Icc (sTan f d₁ c) 1 ∧
      f (sUpper f d₁ c v, c) = v * (sUpper f d₁ c v + d₁) ∧
      (∀ s ∈ Icc (sTan f d₁ c) 1, f (s, c) = v * (s + d₁) ↔ s = sUpper f d₁ c v) ∧
      (∀ s ∈ Ioc (sUpper f d₁ c v) 1, f (s, c) < v * (s + d₁)) ∧
      (1 / (1 + d₁) < v → sUpper f d₁ c v < 1) ∧
      (v < vTan f d₁ c → sTan f d₁ c < sUpper f d₁ c v ∧ partialS f (sUpper f d₁ c v) c < v) ∧
      (v = vTan f d₁ c → sUpper f d₁ c v = sTan f d₁ c) := by
  obtain ⟨hst, _, _, hN_neg, _, hanti, hvTan⟩ := raySlope_unimodal hf hd1 hc
  have hcont := continuousOn_raySlope_s hf hd1 hc
  have hR1 : raySlope f d₁ 1 c = 1 / (1 + d₁) := by
    simp [raySlope_apply, (hf.2.1 c hc).2]
  have hv_mem : v ∈ Icc (raySlope f d₁ 1 c) (raySlope f d₁ (sTan f d₁ c) c) :=
    ⟨by linarith [hR1], by rwa [← hvTan]⟩
  obtain ⟨s₂, hs₂_Icc, hs₂_eq⟩ := intermediate_value_Icc' hst.2.le
    (hcont.mono (Icc_subset_Icc_left hst.1.le)) hv_mem
  dsimp only at hs₂_eq
  have hset_eq : {s ∈ Icc (sTan f d₁ c) 1 | raySlope f d₁ s c ≤ v} = Icc s₂ 1 := by
    ext s
    refine ⟨fun ⟨hsI, hsR⟩ ↦ ⟨?_, hsI.2⟩, fun hs ↦ ⟨⟨hs₂_Icc.1.trans hs.1, hs.2⟩, ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      refine (hanti hsI hs₂_Icc hlt).not_ge ?_
      change raySlope f d₁ s c ≤ raySlope f d₁ s₂ c; rw [hs₂_eq]; exact hsR
    · rw [← hs₂_eq]
      exact hanti.antitoneOn hs₂_Icc ⟨hs₂_Icc.1.trans hs.1, hs.2⟩ hs.1
  have hsUpper_eq : sUpper f d₁ c v = s₂ := by
    rw [sUpper, hset_eq, csInf_Icc hs₂_Icc.2]
  rw [hsUpper_eq]
  have hdenom_pos : ∀ s : ℝ, 0 ≤ s → 0 < s + d₁ := fun s hs ↦ by linarith
  have heq_s₂ : f (s₂, c) = v * (s₂ + d₁) := by
    have hR := hs₂_eq
    rw [raySlope_apply] at hR
    exact (div_eq_iff (hdenom_pos s₂ (hst.1.le.trans hs₂_Icc.1)).ne').mp hR
  refine ⟨hs₂_Icc, heq_s₂, fun s hs ↦ ?_, fun s hs ↦ ?_, fun hv_gt1 ↦ ?_, fun hv_lt ↦ ?_,
    fun hv_eq ↦ ?_⟩
  · constructor
    · intro hfeq
      have hReq : raySlope f d₁ s c = raySlope f d₁ s₂ c := by
        rw [raySlope_apply, raySlope_apply, hfeq, heq_s₂,
          mul_div_cancel_right₀ _ (hdenom_pos s (hst.1.le.trans hs.1)).ne',
          mul_div_cancel_right₀ _ (hdenom_pos s₂ (hst.1.le.trans hs₂_Icc.1)).ne']
      exact hanti.injOn hs hs₂_Icc hReq
    · rintro rfl
      exact heq_s₂
  · have hlt : raySlope f d₁ s c < v := by
      rw [← hs₂_eq]
      exact hanti hs₂_Icc ⟨hs₂_Icc.1.trans hs.1.le, hs.2⟩ hs.1
    rw [raySlope_apply,
      div_lt_iff₀ (hdenom_pos s (hst.1.le.trans (hs₂_Icc.1.trans hs.1.le)))] at hlt
    exact hlt
  · rcases eq_or_lt_of_le hs₂_Icc.2 with rfl | hlt
    · rw [hR1] at hs₂_eq; linarith
    · exact hlt
  · have hlt_st : sTan f d₁ c < s₂ := by
      rcases eq_or_lt_of_le hs₂_Icc.1 with hst_eq | hlt
      · rw [hvTan, hst_eq] at hv_lt; exact absurd hs₂_eq.symm hv_lt.ne
      · exact hlt
    rcases eq_or_lt_of_le hs₂_Icc.2 with rfl | hs₂_lt1
    · rw [(hf.2.2.2.1 c hc).2]
      have h0_lt : (0 : ℝ) < 1 / (1 + d₁) := by positivity
      exact ⟨hlt_st, by linarith⟩
    · have hN := hN_neg s₂ ⟨hlt_st, hs₂_lt1⟩
      rw [rayNumer_apply, heq_s₂] at hN
      have hlt_ps : partialS f s₂ c < v := by
        have : (partialS f s₂ c - v) * (s₂ + d₁) < 0 := by linarith
        nlinarith [hdenom_pos s₂ (hst.1.le.trans hlt_st.le)]
      exact ⟨hlt_st, hlt_ps⟩
  · rw [hvTan] at hv_eq
    exact hanti.injOn hs₂_Icc (left_mem_Icc.mpr hst.2.le) (hs₂_eq.trans hv_eq)

/-- Between `sLower f d₁ c v` and `sUpper f d₁ c v`, `v * (s + d₁) < f (s, c)`. -/
theorem mul_add_lt_f_between {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {v : ℝ} (hv_ge : 1 / (1 + d₁) ≤ v) (hv_lt : v < vTan f d₁ c)
    {s : ℝ} (hs1 : sLower f d₁ c v < s) (hs2 : s < sUpper f d₁ c v) :
    v * (s + d₁) < f (s, c) := by
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hL := sLower_spec hf hd1 hc hv0 hv_lt.le
  have hU := sUpper_spec hf hd1 hc hv_ge hv_lt.le
  have hs_pos : 0 < s := hL.1.1.trans hs1
  have hs_le1 : s ≤ 1 := hs2.le.trans hU.1.2
  have hdenom : 0 < s + d₁ := by linarith
  suffices v < raySlope f d₁ s c by
    rw [raySlope_apply, lt_div_iff₀ hdenom] at this
    exact this
  rcases le_total s (sTan f d₁ c) with hst | hst
  · obtain ⟨_, _, _, _, hmono, _⟩ := raySlope_unimodal hf hd1 hc
    have hR1 : raySlope f d₁ (sLower f d₁ c v) c = v := by
      rw [raySlope_apply, hL.2.1, mul_div_cancel_right₀ _ (by linarith [hL.1.1])]
    rw [← hR1]
    exact hmono ⟨hL.1.1.le, hL.1.2⟩ ⟨hs_pos.le, hst⟩ hs1
  · obtain ⟨_, _, _, _, _, hanti, _⟩ := raySlope_unimodal hf hd1 hc
    have hR2 : raySlope f d₁ (sUpper f d₁ c v) c = v := by
      rw [raySlope_apply, hU.2.1,
        mul_div_cancel_right₀ _ (by linarith [hU.1.1, (raySlope_unimodal hf hd1 hc).1.1])]
    rw [← hR2]
    exact hanti ⟨hst, hs_le1⟩ hU.1 hs2

/-- Complete nullcline classification on a single horizontal line `c ∈ [0, 1]`. -/
theorem nullcline_slice_dichotomy {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv0 : 0 < v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (heq : f (s, c) = v * (s + d₁)) :
    (v = vTan f d₁ c ∧ s = sTan f d₁ c) ∨
      (1 / (1 + d₁) ≤ v ∧ v < vTan f d₁ c ∧ (s = sLower f d₁ c v ∨ s = sUpper f d₁ c v)) ∨
      (v < 1 / (1 + d₁) ∧ s = sLower f d₁ c v) := by
  have hdenom : 0 < s + d₁ := by linarith [hs.1]
  have hv_le : v ≤ vTan f d₁ c := by
    have hR : raySlope f d₁ s c = v := by
      rw [raySlope_apply, heq, mul_div_cancel_right₀ _ hdenom.ne']
    rw [← hR]
    exact raySlope_le_vTan hf hd1 hc hs
  rcases eq_or_lt_of_le hv_le with rfl | hv_lt
  · refine Or.inl ⟨rfl, ?_⟩
    by_contra hne
    have hlt := raySlope_lt_vTan_of_ne hf hd1 hc hs hne
    rw [raySlope_apply, heq, mul_div_cancel_right₀ _ hdenom.ne'] at hlt
    exact hlt.ne rfl
  · refine Or.inr ?_
    have hL := sLower_spec hf hd1 hc hv0 hv_lt.le
    rcases le_or_gt (1 / (1 + d₁)) v with hv_ge1 | hv_lt1
    · refine Or.inl ⟨hv_ge1, hv_lt, ?_⟩
      have hU := sUpper_spec hf hd1 hc hv_ge1 hv_lt.le
      rcases le_total s (sTan f d₁ c) with hst | hst
      · exact Or.inl ((hL.2.2.1 s ⟨hs.1, hst⟩).mp heq)
      · exact Or.inr ((hU.2.2.1 s ⟨hst, hs.2⟩).mp heq)
    · refine Or.inr ⟨hv_lt1, ?_⟩
      rcases le_total s (sTan f d₁ c) with hst | hst
      · exact (hL.2.2.1 s ⟨hs.1, hst⟩).mp heq
      · exfalso
        have hst_mem := (raySlope_unimodal hf hd1 hc).1
        have hR : raySlope f d₁ s c = v := by
          rw [raySlope_apply, heq, mul_div_cancel_right₀ _ hdenom.ne']
        have h1 : raySlope f d₁ 1 c = 1 / (1 + d₁) := by
          simp [raySlope_apply, (hf.2.1 c hc).2]
        have hle1 : 1 / (1 + d₁) ≤ raySlope f d₁ s c := by
          rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
          · exact h1.ge
          · rw [← h1]
            exact ((raySlope_unimodal hf hd1 hc).2.2.2.2.2.1 ⟨hst, hs.2⟩
              (right_mem_Icc.mpr hst_mem.2.le) hs_lt1).le
        linarith

/-- `v ↦ sLower f d₁ c v` is strictly increasing on `(0, vTan f d₁ c]`. -/
theorem strictMonoOn_sLower {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun v ↦ sLower f d₁ c v) (Ioc 0 (vTan f d₁ c)) := by
  intro v₁ hv₁ v₂ hv₂ hv12
  have hL1 := sLower_spec hf hd1 hc hv₁.1 hv₁.2
  have hL2 := sLower_spec hf hd1 hc hv₂.1 hv₂.2
  by_contra hle
  push Not at hle
  have hmem2 : sLower f d₁ c v₂ ∈ Ico (0 : ℝ) (sLower f d₁ c v₁) :=
    ⟨hL2.1.1.le, lt_of_le_of_ne hle fun heq ↦ by
      have h1 := hL1.2.1
      have h2 := hL2.2.1
      rw [← heq] at h1
      have hdenom : 0 < sLower f d₁ c v₂ + d₁ := by linarith [hL2.1.1]
      exact hv12.ne (mul_right_cancel₀ hdenom.ne' (h1.symm.trans h2))⟩
  have hlt := hL1.2.2.2.1 (sLower f d₁ c v₂) hmem2
  rw [hL2.2.1] at hlt
  exact hv12.not_ge (le_of_mul_le_mul_right hlt.le (by linarith [hL2.1.1]))

/-- `v ↦ sUpper f d₁ c v` is strictly decreasing on `[1/(1+d₁), vTan f d₁ c]`. -/
theorem strictAntiOn_sUpper {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun v ↦ sUpper f d₁ c v) (Icc (1 / (1 + d₁)) (vTan f d₁ c)) := by
  intro v₁ hv₁ v₂ hv₂ hv12
  have hU1 := sUpper_spec hf hd1 hc hv₁.1 hv₁.2
  have hU2 := sUpper_spec hf hd1 hc hv₂.1 hv₂.2
  have hst := (raySlope_unimodal hf hd1 hc).1
  by_contra hle
  push Not at hle
  have hmem2 : sUpper f d₁ c v₂ ∈ Ioc (sUpper f d₁ c v₁) 1 :=
    ⟨lt_of_le_of_ne hle fun heq ↦ by
      have h1 := hU1.2.1
      have h2 := hU2.2.1
      rw [heq] at h1
      have hdenom : 0 < sUpper f d₁ c v₂ + d₁ := by linarith [hU2.1.1, hst.1]
      exact hv12.ne (mul_right_cancel₀ hdenom.ne' (h1.symm.trans h2)), hU2.1.2⟩
  have hlt := hU1.2.2.2.1 (sUpper f d₁ c v₂) hmem2
  rw [hU2.2.1] at hlt
  exact hv12.not_ge (le_of_mul_le_mul_right hlt.le (by linarith [hU2.1.1, hst.1]))

private lemma continuousOn_inv_of_strictMonoOn {g sInv : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : StrictMonoOn g (Icc a b))
    (hsInv : ∀ v ∈ Icc (g a) (g b), sInv v ∈ Icc a b ∧ g (sInv v) = v) :
    ContinuousOn sInv (Icc (g a) (g b)) := by
  rw [Metric.continuousOn_iff]
  intro v₀ hv₀ ε hε
  obtain ⟨hx₀, hgx₀⟩ := hsInv v₀ hv₀
  set x₀ := sInv v₀
  set xLo := max a (x₀ - ε / 2)
  set xHi := min b (x₀ + ε / 2)
  have hxLo : xLo ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hx₀.2])⟩
  have hxHi : xHi ∈ Icc a b := ⟨le_min hab (by linarith [hx₀.1]), min_le_left _ _⟩
  obtain ⟨δ₁, hδ₁, hL⟩ : ∃ δ₁ > 0, ∀ v ∈ Icc (g a) (g b), v₀ - δ₁ < v → xLo ≤ sInv v := by
    rcases eq_or_lt_of_le hx₀.1 with h | h
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      change max a (x₀ - ε / 2) ≤ sInv v
      rw [max_eq_left (by linarith [h])]
      exact (hsInv v hv).1.1
    · refine ⟨v₀ - g xLo, sub_pos.mpr (hgx₀ ▸ hmono hxLo hx₀ (max_lt h (by linarith))),
        fun v hv hlt ↦ le_of_not_gt fun hgt ↦ ?_⟩
      have hle := hmono.monotoneOn (hsInv v hv).1 hxLo hgt.le
      rw [(hsInv v hv).2] at hle; linarith
  obtain ⟨δ₂, hδ₂, hR⟩ : ∃ δ₂ > 0, ∀ v ∈ Icc (g a) (g b), v < v₀ + δ₂ → sInv v ≤ xHi := by
    rcases eq_or_lt_of_le hx₀.2 with h | h
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      change sInv v ≤ min b (x₀ + ε / 2)
      rw [min_eq_left (by linarith [h])]
      exact (hsInv v hv).1.2
    · refine ⟨g xHi - v₀, sub_pos.mpr (hgx₀ ▸ hmono hx₀ hxHi (lt_min h (by linarith))),
        fun v hv hlt ↦ le_of_not_gt fun hgt ↦ ?_⟩
      have hle := hmono.monotoneOn hxHi (hsInv v hv).1 hgt.le
      rw [(hsInv v hv).2] at hle; linarith
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist ⊢
  have h1 := hL v hv (by linarith [hdist.2, min_le_left δ₁ δ₂])
  have h2 := hR v hv (by linarith [hdist.1, min_le_right δ₁ δ₂])
  exact ⟨by linarith [min_le_right b (x₀ + ε / 2)], by linarith [le_max_right a (x₀ - ε / 2)]⟩

/-- Continuity of `v ↦ sLower f d₁ c v` on `(0, vTan f d₁ c]`. -/
theorem continuousOn_sLower {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ sLower f d₁ c v) (Ioc 0 (vTan f d₁ c)) := by
  obtain ⟨hst, _, _, _, hmono, _, hvTan⟩ := raySlope_unimodal hf hd1 hc
  have hR0 : raySlope f d₁ 0 c = 0 := by simp [raySlope_apply, (hf.2.1 c hc).1]
  have hcont : ContinuousOn (fun v ↦ sLower f d₁ c v)
      (Icc (raySlope f d₁ 0 c) (raySlope f d₁ (sTan f d₁ c) c)) := by
    refine continuousOn_inv_of_strictMonoOn hst.1.le hmono fun v hv ↦ ?_
    rw [hR0, ← hvTan] at hv
    rcases eq_or_lt_of_le hv.1 with hv0 | hv0
    · have hset : {s ∈ Icc (0 : ℝ) (sTan f d₁ c) | raySlope f d₁ s c ≤ 0} = {0} := by
        ext s
        refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun h ↦ by
          subst h; exact ⟨left_mem_Icc.mpr hst.1.le, hR0.le⟩⟩
        by_contra hne
        have hpos := hmono (left_mem_Icc.mpr hst.1.le) hs (lt_of_le_of_ne hs.1 (Ne.symm hne))
        linarith [hR0]
      have hs0 : sLower f d₁ c 0 = 0 := by rw [sLower, hset, csSup_singleton]
      rw [← hv0, hs0]
      exact ⟨left_mem_Icc.mpr hst.1.le, hR0⟩
    · have hL := sLower_spec hf hd1 hc hv0 hv.2
      refine ⟨⟨hL.1.1.le, hL.1.2⟩, ?_⟩
      rw [raySlope_apply, hL.2.1, mul_div_cancel_right₀ _ (by linarith [hL.1.1])]
  rw [hR0, ← hvTan] at hcont
  exact hcont.mono Ioc_subset_Icc_self

/-- Continuity of `v ↦ sUpper f d₁ c v` on `[1/(1+d₁), vTan f d₁ c]`. -/
theorem continuousOn_sUpper {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ sUpper f d₁ c v) (Icc (1 / (1 + d₁)) (vTan f d₁ c)) := by
  obtain ⟨hst, _, _, _, _, hanti, hvTan⟩ := raySlope_unimodal hf hd1 hc
  have hR1 : raySlope f d₁ 1 c = 1 / (1 + d₁) := by simp [raySlope_apply, (hf.2.1 c hc).2]
  have hcont_neg : ContinuousOn (fun w ↦ sUpper f d₁ c (-w))
      (Icc (-raySlope f d₁ (sTan f d₁ c) c) (-raySlope f d₁ 1 c)) := by
    refine @continuousOn_inv_of_strictMonoOn
      (fun s ↦ -raySlope f d₁ s c) (fun w ↦ sUpper f d₁ c (-w)) (sTan f d₁ c) 1
      hst.2.le (fun _ hx _ hy hxy ↦ neg_lt_neg (hanti hx hy hxy)) fun w hw ↦ ?_
    rw [← hvTan, hR1] at hw
    have hv : -w ∈ Icc (1 / (1 + d₁)) (vTan f d₁ c) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hU := sUpper_spec hf hd1 hc hv.1 hv.2
    refine ⟨hU.1, ?_⟩
    rw [raySlope_apply, hU.2.1, mul_div_cancel_right₀ _ (by linarith [hU.1.1, hst.1])]
    ring
  have hcont : ContinuousOn (fun v ↦ sUpper f d₁ c (- -v))
      (Icc (1 / (1 + d₁)) (vTan f d₁ c)) :=
    hcont_neg.comp continuousOn_neg fun v hv ↦ by
      rw [← hvTan, hR1]; exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  simpa only [neg_neg] using hcont

end RaySlopeAndRoots

/-! ### 2. Strict Quasiconvexity of `vTan` and Unique Interior Minimum `cStar`, `vMin` -/

section VMinAndCStar

/-- Minimum peak ray slope `v_min = inf_{c ∈ [0, 1]} vTan(c)` (velocity of Type I-II portrait). -/
def vMin (f : ℝ × ℝ → ℝ) (d₁ : ℝ) : ℝ :=
  sInf (vTan f d₁ '' Icc (0 : ℝ) 1)

theorem vMin_def (f : ℝ × ℝ → ℝ) (d₁ : ℝ) :
    vMin f d₁ = sInf (vTan f d₁ '' Icc (0 : ℝ) 1) := rfl

/-- Unique interior concentration `c_* ∈ (0, 1)` attaining `vTan f d₁ c_* = vMin f d₁`. -/
def cStar (f : ℝ × ℝ → ℝ) (d₁ : ℝ) : ℝ :=
  sInf {c ∈ Icc (0 : ℝ) 1 | vTan f d₁ c ≤ vMin f d₁}

/-- For fixed `s ∈ (0, 1)`, `c ↦ f(s, c)` is strictly decreasing on `[0, c_s]` and strictly
increasing on `[c_s, 1]`, hence strictly unimodal with unique minimizer `c_s ∈ (0, 1)`. -/
private lemma cSlice_unimodal {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ cₛ ∈ Ioo (0 : ℝ) 1,
      StrictAntiOn (fun c ↦ f (s, c)) (Icc 0 cₛ) ∧
      StrictMonoOn (fun c ↦ f (s, c)) (Icc cₛ 1) := by
  obtain ⟨cₛ, hcₛ_mem, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 s hs
  have hcont := (contDiffOn_cSlice hf (Ioo_subset_Icc_self hs)).continuousOn
  refine ⟨cₛ, hcₛ_mem, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 cₛ)
      (hcont.mono (Icc_subset_Icc_right hcₛ_mem.2.le)) fun c hc ↦ ?_
    rw [interior_Icc] at hc
    rw [(hasDerivAt_cSlice hf (Ioo_subset_Icc_self hs) ⟨hc.1, hc.2.trans hcₛ_mem.2⟩).deriv]
    exact hcₛ_neg c hc
  · refine strictMonoOn_of_deriv_pos (convex_Icc cₛ 1)
      (hcont.mono (Icc_subset_Icc_left hcₛ_mem.1.le)) fun c hc ↦ ?_
    rw [interior_Icc] at hc
    rw [(hasDerivAt_cSlice hf (Ioo_subset_Icc_self hs) ⟨hcₛ_mem.1.trans hc.1, hc.2⟩).deriv]
    exact hcₛ_pos c hc

/-- Strict quasiconvexity of `c ↦ vTan f d₁ c` on `[0, 1]`. -/
theorem strictQuasiconvexOn_vTan {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) :
    ∀ ⦃c₁ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → ∀ ⦃c₂ : ℝ⦄, c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≠ c₂ →
      ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        vTan f d₁ ((1 - t) * c₁ + t * c₂) < max (vTan f d₁ c₁) (vTan f d₁ c₂) := by
  intro c₁ hc₁ c₂ hc₂ hne t ht
  have hct_mem : (1 - t) * c₁ + t * c₂ ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hc₁ hc₂ (by linarith [ht.2]) ht.1.le (by ring)
  obtain ⟨hst_mem, _, _, _, _, _, hvTan_ct⟩ := raySlope_unimodal hf hd1 hct_mem
  set sₜ := sTan f d₁ ((1 - t) * c₁ + t * c₂)
  set cₜ := (1 - t) * c₁ + t * c₂
  obtain ⟨cₛ, _, hanti', hmono'⟩ := cSlice_unimodal hf hst_mem
  have hf_lt : f (sₜ, cₜ) < max (f (sₜ, c₁)) (f (sₜ, c₂)) := by
    rcases le_or_gt cₜ cₛ with hle | hgt
    · rcases lt_or_gt_of_ne hne with h12 | h21
      · have hc₁_lt : c₁ < cₜ := by dsimp [cₜ]; nlinarith [ht.1, h12]
        exact lt_max_iff.mpr (Or.inl (hanti' ⟨hc₁.1, hc₁_lt.le.trans hle⟩ ⟨hct_mem.1, hle⟩ hc₁_lt))
      · have hc₂_lt : c₂ < cₜ := by dsimp [cₜ]; nlinarith [ht.2, h21]
        exact lt_max_iff.mpr (Or.inr (hanti' ⟨hc₂.1, hc₂_lt.le.trans hle⟩ ⟨hct_mem.1, hle⟩ hc₂_lt))
    · rcases lt_or_gt_of_ne hne with h12 | h21
      · have hct_lt : cₜ < c₂ := by dsimp [cₜ]; nlinarith [ht.2, h12]
        exact lt_max_iff.mpr
          (Or.inr (hmono' ⟨hgt.le, hct_mem.2⟩ ⟨(hgt.trans hct_lt).le, hc₂.2⟩ hct_lt))
      · have hct_lt : cₜ < c₁ := by dsimp [cₜ]; nlinarith [ht.1, h21]
        exact lt_max_iff.mpr
          (Or.inl (hmono' ⟨hgt.le, hct_mem.2⟩ ⟨(hgt.trans hct_lt).le, hc₁.2⟩ hct_lt))
  have hdenom : 0 < sₜ + d₁ := by linarith [hst_mem.1]
  rw [hvTan_ct, raySlope_apply, div_lt_iff₀ hdenom]
  have hR1 : raySlope f d₁ sₜ c₁ ≤ vTan f d₁ c₁ :=
    raySlope_le_vTan hf hd1 hc₁ (Ioo_subset_Icc_self hst_mem)
  have hR2 : raySlope f d₁ sₜ c₂ ≤ vTan f d₁ c₂ :=
    raySlope_le_vTan hf hd1 hc₂ (Ioo_subset_Icc_self hst_mem)
  rw [raySlope_apply] at hR1 hR2
  rcases lt_max_iff.mp hf_lt with hlt1 | hlt2
  · have hlt1' : f (sₜ, cₜ) / (sₜ + d₁) < raySlope f d₁ sₜ c₁ := by
      rw [raySlope_apply]; exact div_lt_div_of_pos_right hlt1 hdenom
    have hlt_max : raySlope f d₁ sₜ cₜ < max (vTan f d₁ c₁) (vTan f d₁ c₂) :=
      lt_max_of_lt_left (hlt1'.trans_le (by rw [raySlope_apply]; exact hR1))
    rwa [raySlope_apply, div_lt_iff₀ hdenom] at hlt_max
  · have hlt2' : f (sₜ, cₜ) / (sₜ + d₁) < raySlope f d₁ sₜ c₂ := by
      rw [raySlope_apply]; exact div_lt_div_of_pos_right hlt2 hdenom
    have hlt_max : raySlope f d₁ sₜ cₜ < max (vTan f d₁ c₁) (vTan f d₁ c₂) :=
      lt_max_of_lt_right (hlt2'.trans_le (by rw [raySlope_apply]; exact hR2))
    rwa [raySlope_apply, div_lt_iff₀ hdenom] at hlt_max

/-- Joint uniform continuity of `raySlope f d₁` on `[0, 1] × [0, 1]`. -/
private lemma uniformContinuousOn_raySlope {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ raySlope f d₁ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ raySlope f d₁ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hf.1.continuousOn.div (continuous_fst.continuousOn.add continuousOn_const)
      fun p hp ↦ by linarith [hp.1.1]
  exact hcomp.uniformContinuousOn_of_continuous hcont

/-- Continuity of `c ↦ vTan f d₁ c` on `[0, 1]`. -/
theorem continuousOn_vTan {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) : ContinuousOn (vTan f d₁) (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro c₀ hc₀ ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_raySlope hf hd1)
    (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun c hc hdist ↦ ?_⟩
  obtain ⟨hst0, _, _, _, _, _, hvTan0⟩ := raySlope_unimodal hf hd1 hc₀
  obtain ⟨hstc, _, _, _, _, _, hvTanc⟩ := raySlope_unimodal hf hd1 hc
  have h1 := hunif (sTan f d₁ c₀, c) ⟨Ioo_subset_Icc_self hst0, hc⟩
    (sTan f d₁ c₀, c₀) ⟨Ioo_subset_Icc_self hst0, hc₀⟩
    (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have h2 := hunif (sTan f d₁ c, c₀) ⟨Ioo_subset_Icc_self hstc, hc₀⟩
    (sTan f d₁ c, c) ⟨Ioo_subset_Icc_self hstc, hc⟩
    (by simpa [Prod.dist_eq, Real.dist_eq, abs_sub_comm] using hdist)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have h1' : raySlope f d₁ (sTan f d₁ c₀) c₀ < raySlope f d₁ (sTan f d₁ c₀) c + ε / 2 := by
    linarith [h1.1]
  have h2' : raySlope f d₁ (sTan f d₁ c) c < raySlope f d₁ (sTan f d₁ c) c₀ + ε / 2 := by
    linarith [h2.1]
  have hub1 : vTan f d₁ c₀ ≤ vTan f d₁ c + ε / 2 :=
    hvTan0 ▸ h1'.le.trans
      (add_le_add (raySlope_le_vTan hf hd1 hc (Ioo_subset_Icc_self hst0)) le_rfl)
  have hub2 : vTan f d₁ c ≤ vTan f d₁ c₀ + ε / 2 :=
    hvTanc ▸ h2'.le.trans
      (add_le_add (raySlope_le_vTan hf hd1 hc₀ (Ioo_subset_Icc_self hstc)) le_rfl)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Uniform strict-drop helper showing an interior minimum of `vTan` cannot sit strictly below
or strictly above `c_*(s₀)`. -/
private lemma vTan_strict_drop_of_sign {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c₀ c₁ s₀ : ℝ} (hc₀_mem : c₀ ∈ Icc (0 : ℝ) 1)
    (hc₁_mem : c₁ ∈ Ioo (0 : ℝ) 1) (hc_ne : c₀ ≠ c₁)
    (hs₀_mem : s₀ ∈ Ioo (0 : ℝ) 1) (_hvTan₀ : vTan f d₁ c₀ = raySlope f d₁ s₀ c₀)
    (hc_joint : ContinuousOn (fun p ↦ partialC f p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        dist x y < δ → dist (raySlope f d₁ x.1 x.2) (raySlope f d₁ y.1 y.2) < ε)
    (hcompact : ∀ r > 0, s₀ - r ∈ Ioo (0 : ℝ) 1 → s₀ + r ∈ Ioo (0 : ℝ) 1 →
      ∃ M < vTan f d₁ c₀, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≥ r → raySlope f d₁ s c₀ ≤ M)
    (hdir : (c₀ < c₁ ∧ partialC f s₀ c₁ < 0) ∨ (c₁ < c₀ ∧ 0 < partialC f s₀ c₁)) :
    ∃ c ∈ Icc (0 : ℝ) 1, vTan f d₁ c < vTan f d₁ c₀ := by
  have hpc_ne : partialC f s₀ c₁ ≠ 0 := by
    rcases hdir with ⟨_, hn⟩ | ⟨_, hp⟩ <;> linarith
  have hcont_s : ContinuousWithinAt (fun s ↦ partialC f s c₁) (Ioo 0 1) s₀ :=
    (hc_joint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hc₁_mem⟩)
      s₀ hs₀_mem
  obtain ⟨r₀, _, hr₀_ball⟩ :=
    Metric.continuousWithinAt_iff.mp hcont_s (|partialC f s₀ c₁| / 2) (by positivity)
  set r := min (r₀ / 2) (min (s₀ / 2) ((1 - s₀) / 2))
  have hr_pos : 0 < r :=
    lt_min (by positivity) (lt_min (by linarith [hs₀_mem.1]) (by linarith [hs₀_mem.2]))
  have hr_s0 : r ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_1s0 : r ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlo : s₀ - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hs₀_mem.2]⟩
  have hhi : s₀ + r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs₀_mem.1], by linarith⟩
  obtain ⟨M, hM_lt, hM_bound⟩ := hcompact r hr_pos hlo hhi
  set ε := (vTan f d₁ c₀ - M) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hM_lt)
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := hunif ε hε
  have hc_step : ∃ c ∈ Icc (0 : ℝ) 1, |c - c₀| < δ ∧
      ((c₀ < c ∧ c < c₁) ∨ (c₁ < c ∧ c < c₀)) := by
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · set c := min ((c₀ + c₁) / 2) (c₀ + δ / 2)
      have hc_Ioo : c ∈ Ioo c₀ c₁ := ⟨lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith)⟩
      have hle : c ≤ c₀ + δ / 2 := min_le_right _ _
      exact ⟨c, ⟨hc₀_mem.1.trans hc_Ioo.1.le, hc_Ioo.2.le.trans hc₁_mem.2.le⟩,
        by rw [abs_of_pos (sub_pos.mpr hc_Ioo.1)]; linarith, Or.inl hc_Ioo⟩
    · set c := max ((c₁ + c₀) / 2) (c₀ - δ / 2)
      have hc_Ioo : c ∈ Ioo c₁ c₀ := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
      have hle : c₀ - δ / 2 ≤ c := le_max_right _ _
      exact ⟨c, ⟨hc₁_mem.1.le.trans hc_Ioo.1.le, hc_Ioo.2.le.trans hc₀_mem.2⟩,
        by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hc_Ioo.2)]; linarith, Or.inr hc_Ioo⟩
  obtain ⟨c, hc_mem, habs_c, hc_bet⟩ := hc_step
  refine ⟨c, hc_mem, ?_⟩
  obtain ⟨hstc, _, _, _, _, _, hvTanc⟩ := raySlope_unimodal hf hd1 hc_mem
  set s := sTan f d₁ c
  rw [hvTanc]
  rcases lt_or_ge |s - s₀| r with hs_close | hs_far
  · have hd_r0 : dist s s₀ < r₀ := by
      rw [Real.dist_eq]; exact hs_close.trans_le ((min_le_left _ _).trans (by linarith))
    have hball := hr₀_ball hstc hd_r0
    rw [Real.dist_eq, abs_lt] at hball
    obtain ⟨cₛ', _, hcₛ'_neg, hcₛ'_pos⟩ := hf.2.2.2.2.2 s hstc
    have hf_lt : f (s, c) < f (s, c₀) := by
      rcases hc_bet with ⟨hc0c, hcc1⟩ | ⟨hc1c, hcc0⟩
      · have hpc_s_neg : partialC f s c₁ < 0 := by
          rcases hdir with ⟨_, hn⟩ | ⟨_, _⟩
          · rw [abs_of_neg hn] at hball; linarith
          · linarith
        have hc₁_le : c₁ ≤ cₛ' := by
          by_contra hc₁_gt; push Not at hc₁_gt
          exact (hcₛ'_pos c₁ ⟨hc₁_gt, hc₁_mem.2⟩).not_gt hpc_s_neg
        have hc_anti : StrictAntiOn (fun y ↦ f (s, y)) (Icc c₀ c) :=
          strictAntiOn_of_deriv_neg (convex_Icc c₀ c)
            ((contDiffOn_cSlice hf (Ioo_subset_Icc_self hstc)).continuousOn.mono
              (Icc_subset_Icc hc₀_mem.1 hc_mem.2))
            fun y hy ↦ by
              rw [interior_Icc] at hy
              have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 :=
                ⟨hc₀_mem.1.trans_lt hy.1, hy.2.trans (hcc1.trans hc₁_mem.2)⟩
              rw [(hasDerivAt_cSlice hf (Ioo_subset_Icc_self hstc) hy_Ioo).deriv]
              exact hcₛ'_neg y ⟨hy_Ioo.1, hy.2.trans (hcc1.trans_le hc₁_le)⟩
        exact hc_anti (left_mem_Icc.mpr hc0c.le) (right_mem_Icc.mpr hc0c.le) hc0c
      · have hpc_s_pos : 0 < partialC f s c₁ := by
          rcases hdir with ⟨_, _⟩ | ⟨_, hp⟩
          · linarith
          · rw [abs_of_pos hp] at hball; linarith
        have hcₛ'_le : cₛ' ≤ c₁ := by
          by_contra hc₁_lt; push Not at hc₁_lt
          exact (hcₛ'_neg c₁ ⟨hc₁_mem.1, hc₁_lt⟩).not_gt hpc_s_pos
        have hc_mono : StrictMonoOn (fun y ↦ f (s, y)) (Icc c c₀) :=
          strictMonoOn_of_deriv_pos (convex_Icc c c₀)
            ((contDiffOn_cSlice hf (Ioo_subset_Icc_self hstc)).continuousOn.mono
              (Icc_subset_Icc hc_mem.1 hc₀_mem.2))
            fun y hy ↦ by
              rw [interior_Icc] at hy
              have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 :=
                ⟨lt_trans (hc₁_mem.1.trans hc1c) hy.1, hy.2.trans_le hc₀_mem.2⟩
              rw [(hasDerivAt_cSlice hf (Ioo_subset_Icc_self hstc) hy_Ioo).deriv]
              exact hcₛ'_pos y ⟨hcₛ'_le.trans_lt (hc1c.trans hy.1), hy_Ioo.2⟩
        exact hc_mono (left_mem_Icc.mpr hcc0.le) (right_mem_Icc.mpr hcc0.le) hcc0
    have hR_lt : raySlope f d₁ s c < raySlope f d₁ s c₀ := by
      rw [raySlope_apply, raySlope_apply]
      exact div_lt_div_of_pos_right hf_lt (by linarith [hstc.1])
    exact hR_lt.trans_le (raySlope_le_vTan hf hd1 hc₀_mem (Ioo_subset_Icc_self hstc))
  · have hdiff := hδ_unif (s, c) ⟨Ioo_subset_Icc_self hstc, hc_mem⟩
      (s, c₀) ⟨Ioo_subset_Icc_self hstc, hc₀_mem⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using habs_c)
    have hM := hM_bound s (Ioo_subset_Icc_self hstc) hs_far
    rw [Real.dist_eq, abs_lt] at hdiff
    have hdiff_ub : raySlope f d₁ s c - raySlope f d₁ s c₀ < (vTan f d₁ c₀ - M) / 2 := hdiff.2
    linarith

private lemma vTan_not_isMinOn_of_ne_cStarSlice {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {c₀ : ℝ} (hc₀_mem : c₀ ∈ Icc (0 : ℝ) 1)
    {cₛ : ℝ} (hcₛ_mem : cₛ ∈ Ioo (0 : ℝ) 1)
    (hcₛ_neg : ∀ c ∈ Ioo 0 cₛ, partialC f (sTan f d₁ c₀) c < 0)
    (hcₛ_pos : ∀ c ∈ Ioo cₛ 1, 0 < partialC f (sTan f d₁ c₀) c) :
    IsMinOn (vTan f d₁) (Icc 0 1) c₀ → c₀ = cₛ := by
  intro hc₀_min
  obtain ⟨hs₀_mem, _, _, _, _, _, hvTan₀⟩ := raySlope_unimodal hf hd1 hc₀_mem
  set s₀ := sTan f d₁ c₀
  have hunif := Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_raySlope hf hd1)
  have hc_joint := (continuousOn_partialS_and_partialC hf).2
  by_contra hne
  have hcompact : ∀ r > 0, s₀ - r ∈ Ioo (0 : ℝ) 1 → s₀ + r ∈ Ioo (0 : ℝ) 1 →
      ∃ M < vTan f d₁ c₀, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≥ r → raySlope f d₁ s c₀ ≤ M := by
    intro r _ _ _
    let K : Set ℝ := Icc (0 : ℝ) 1 \ Ioo (s₀ - r) (s₀ + r)
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨vTan f d₁ c₀ - 1, by linarith, fun s hs hdist ↦ ?_⟩
      have hsK : s ∈ K := ⟨hs, fun hmem ↦ by
        have habs : |s - s₀| < r := abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        linarith⟩
      rw [hKe] at hsK; exact False.elim hsK
    · obtain ⟨sK, hsK_mem, hsK_max⟩ :=
        (isCompact_Icc.diff isOpen_Ioo).exists_isMaxOn hKne
          ((continuousOn_raySlope_s hf hd1 hc₀_mem).mono sdiff_subset)
      have hsK_ne : sK ≠ s₀ := fun heq ↦ by
        rw [heq] at hsK_mem; exact hsK_mem.2 ⟨by linarith, by linarith⟩
      exact ⟨raySlope f d₁ sK c₀, raySlope_lt_vTan_of_ne hf hd1 hc₀_mem hsK_mem.1 hsK_ne,
        fun s hs hdist ↦ hsK_max ⟨hs, fun hmem ↦ by
          have habs : |s - s₀| < r :=
            abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          linarith⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc₁_mem : (c₀ + cₛ) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hc₀_mem.1], by linarith [hcₛ_mem.2]⟩
    obtain ⟨c, hc_mem, hv_lt⟩ := vTan_strict_drop_of_sign hf hd1 hc₀_mem hc₁_mem (by linarith)
      hs₀_mem hvTan₀ hc_joint hunif hcompact
      (Or.inl ⟨by linarith, hcₛ_neg ((c₀ + cₛ) / 2) ⟨by linarith [hc₀_mem.1], by linarith⟩⟩)
    exact (hc₀_min hc_mem).not_gt hv_lt
  · have hc₁_mem : (cₛ + c₀) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hcₛ_mem.1], by linarith [hc₀_mem.2]⟩
    obtain ⟨c, hc_mem, hv_lt⟩ := vTan_strict_drop_of_sign hf hd1 hc₀_mem hc₁_mem (by linarith)
      hs₀_mem hvTan₀ hc_joint hunif hcompact
      (Or.inr ⟨by linarith, hcₛ_pos ((cₛ + c₀) / 2) ⟨by linarith, by linarith [hc₀_mem.2]⟩⟩)
    exact (hc₀_min hc_mem).not_gt hv_lt

private lemma interior_isMinOn_deriv_zero {g g' : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) (hg_deriv : HasDerivAt g (g' c₀) c₀)
    (hmin : IsMinOn g (Icc 0 1) c₀) : g' c₀ = 0 := by
  have hge0 : 0 ≤ g' c₀ := by
    refine ge_of_tendsto hg_deriv.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hc₀.2)] with t ht
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonneg (sub_nonneg.mpr (hmin ⟨by linarith [hc₀.1, ht.1], by linarith [ht.2]⟩)) ht.1.le
  have hle0 : g' c₀ ≤ 0 := by
    refine le_of_tendsto hg_deriv.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hc₀.1)] with t ht
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hmin ⟨by linarith [ht.1], by linarith [hc₀.2, ht.2]⟩)) ht.2.le
  exact le_antisymm hle0 hge0

/-- Existence and uniqueness of the interior minimizer `cStar f d₁ ∈ (0, 1)` of `vTan`, with
`1 / (1 + d₁) < vMin f d₁ < vTan f d₁ c` for all `c ∈ [0, 1] \ {cStar}` and
`sLower f d₁ c (vMin f d₁) < sTan f d₁ (cStar f d₁) < sUpper f d₁ c (vMin f d₁)`. -/
theorem vMin_and_cStar_spec {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) :
    cStar f d₁ ∈ Ioo (0 : ℝ) 1 ∧
      vTan f d₁ (cStar f d₁) = vMin f d₁ ∧
      1 / (1 + d₁) < vMin f d₁ ∧
      partialC f (sTan f d₁ (cStar f d₁)) (cStar f d₁) = 0 ∧
      (∀ c ∈ Icc (0 : ℝ) 1, c ≠ cStar f d₁ →
        vMin f d₁ < vTan f d₁ c ∧
          sLower f d₁ c (vMin f d₁) < sTan f d₁ (cStar f d₁) ∧
          sTan f d₁ (cStar f d₁) < sUpper f d₁ c (vMin f d₁)) := by
  have hcont := continuousOn_vTan hf hd1
  have hcomp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hcomp.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont
  have hvMin_eq : vMin f d₁ = vTan f d₁ c₀ := by
    rw [vMin]
    refine le_antisymm (csInf_le (hcomp.image_of_continuousOn hcont).bddBelow ⟨c₀, hc₀_mem, rfl⟩)
      (le_csInf ⟨vTan f d₁ c₀, c₀, hc₀_mem, rfl⟩ ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact hc₀_min hc
  have hc₀_uniq : ∀ c ∈ Icc (0 : ℝ) 1, c ≠ c₀ → vTan f d₁ c₀ < vTan f d₁ c := by
    intro c hc hne
    have hmid_mem : (1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c ∈ Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) hc₀_mem hc (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid_mem
    have hle : vTan f d₁ c₀ ≤ vTan f d₁ ((1 / 2 : ℝ) * c₀ + (1 / 2 : ℝ) * c) := hc₀_min hmid_mem
    have hlt := @strictQuasiconvexOn_vTan f hf d₁ hd1 c₀ hc₀_mem c hc hne.symm (1 / 2)
      ⟨by norm_num, by norm_num⟩
    rw [show (1 - (1 / 2 : ℝ)) * c₀ + (1 / 2 : ℝ) * c = (1 / 2 : ℝ) * c₀ + (1 / 2 : ℝ) * c by ring]
      at hlt
    exact (lt_max_iff.mp (hle.trans_lt hlt)).resolve_left (lt_irrefl _)
  have hset_eq : {c ∈ Icc (0 : ℝ) 1 | vTan f d₁ c ≤ vMin f d₁} = {c₀} := by
    ext c
    refine ⟨fun ⟨hc, hle⟩ ↦ ?_, fun h ↦ h ▸ ⟨hc₀_mem, hvMin_eq.ge⟩⟩
    by_contra hne
    exact (hc₀_uniq c hc hne).not_ge (hvMin_eq ▸ hle)
  have hcStar_eq : cStar f d₁ = c₀ := by
    rw [cStar, hset_eq, csInf_singleton]
  rw [hcStar_eq]
  obtain ⟨hs₀_mem, _, _, _, _, _, hvTan₀⟩ := raySlope_unimodal hf hd1 hc₀_mem
  obtain ⟨cₛ, hcₛ_mem, hcₛ_neg, hcₛ_pos⟩ := hf.2.2.2.2.2 (sTan f d₁ c₀) hs₀_mem
  have hc₀_eq_cₛ : c₀ = cₛ :=
    vTan_not_isMinOn_of_ne_cStarSlice hf hd1 hc₀_mem hcₛ_mem hcₛ_neg hcₛ_pos hc₀_min
  have hcont_c := (contDiffOn_cSlice hf (Ioo_subset_Icc_self hs₀_mem)).continuousOn
  have hanti_s : StrictAntiOn (fun c ↦ f (sTan f d₁ c₀, c)) (Icc 0 cₛ) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 cₛ)
      (hcont_c.mono (Icc_subset_Icc_right hcₛ_mem.2.le)) fun c hc ↦ by
        rw [interior_Icc] at hc
        rw [(hasDerivAt_cSlice hf (Ioo_subset_Icc_self hs₀_mem) ⟨hc.1, hc.2.trans hcₛ_mem.2⟩).deriv]
        exact hcₛ_neg c hc
  have hmono_s : StrictMonoOn (fun c ↦ f (sTan f d₁ c₀, c)) (Icc cₛ 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc cₛ 1)
      (hcont_c.mono (Icc_subset_Icc_left hcₛ_mem.1.le)) fun c hc ↦ by
        rw [interior_Icc] at hc
        rw [(hasDerivAt_cSlice hf (Ioo_subset_Icc_self hs₀_mem) ⟨hcₛ_mem.1.trans hc.1, hc.2⟩).deriv]
        exact hcₛ_pos c hc
  have hpc₀ : partialC f (sTan f d₁ c₀) c₀ = 0 := by
    have hcₛ_min : IsMinOn (fun c ↦ f (sTan f d₁ c₀, c)) (Icc 0 1) cₛ := fun c hc ↦ by
      rcases le_total c cₛ with hle | hge
      · exact hanti_s.antitoneOn ⟨hc.1, hle⟩ (right_mem_Icc.mpr hcₛ_mem.1.le) hle
      · exact hmono_s.monotoneOn (left_mem_Icc.mpr hcₛ_mem.2.le) ⟨hge, hc.2⟩ hge
    exact interior_isMinOn_deriv_zero (hc₀_eq_cₛ ▸ hcₛ_mem)
      (hasDerivAt_cSlice hf (Ioo_subset_Icc_self hs₀_mem) (hc₀_eq_cₛ ▸ hcₛ_mem))
      (hc₀_eq_cₛ.symm ▸ hcₛ_min)
  refine ⟨hc₀_eq_cₛ ▸ hcₛ_mem, hvMin_eq.symm, hvMin_eq ▸ one_div_one_add_lt_vTan hf hd1 hc₀_mem,
    hpc₀, fun c hc hne ↦ ?_⟩
  have hv_lt : vTan f d₁ c₀ < vTan f d₁ c := hc₀_uniq c hc hne
  refine ⟨hvMin_eq ▸ hv_lt, ?_⟩
  rw [hvMin_eq]
  have hf_strict : f (sTan f d₁ c₀, c₀) < f (sTan f d₁ c₀, c) := by
    have hne' : c ≠ cₛ := hc₀_eq_cₛ ▸ hne
    rw [show f (sTan f d₁ c₀, c₀) = f (sTan f d₁ c₀, cₛ) by rw [hc₀_eq_cₛ]]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hanti_s ⟨hc.1, hlt.le⟩ (right_mem_Icc.mpr hcₛ_mem.1.le) hlt
    · exact hmono_s (left_mem_Icc.mpr hcₛ_mem.2.le) ⟨hgt.le, hc.2⟩ hgt
  have hdenom : 0 < sTan f d₁ c₀ + d₁ := by linarith [hs₀_mem.1]
  have hR_lt : vTan f d₁ c₀ < raySlope f d₁ (sTan f d₁ c₀) c := by
    rw [hvTan₀, raySlope_apply, raySlope_apply]
    exact div_lt_div_of_pos_right hf_strict hdenom
  obtain ⟨hstc, _, _, _, hmono_c, hanti_c, hvTanc⟩ := raySlope_unimodal hf hd1 hc
  have hv0 : 0 < vTan f d₁ c₀ :=
    lt_trans (by positivity) (one_div_one_add_lt_vTan hf hd1 hc₀_mem)
  have hv1 : 1 / (1 + d₁) ≤ vTan f d₁ c₀ :=
    (one_div_one_add_lt_vTan hf hd1 hc₀_mem).le
  have hL := sLower_spec hf hd1 hc hv0 hv_lt.le
  have hU := sUpper_spec hf hd1 hc hv1 hv_lt.le
  have hRL : raySlope f d₁ (sLower f d₁ c (vTan f d₁ c₀)) c = vTan f d₁ c₀ := by
    rw [raySlope_apply, hL.2.1, mul_div_cancel_right₀ _ (by linarith [hL.1.1])]
  have hRU : raySlope f d₁ (sUpper f d₁ c (vTan f d₁ c₀)) c = vTan f d₁ c₀ := by
    rw [raySlope_apply, hU.2.1, mul_div_cancel_right₀ _ (by linarith [hU.1.1, hstc.1])]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases le_total (sTan f d₁ c₀) (sTan f d₁ c) with hst | hst
    · exact hR_lt.not_ge (hRL ▸ hmono_c.monotoneOn ⟨hs₀_mem.1.le, hst⟩
        ⟨hL.1.1.le, hL.1.2⟩ hle)
    · have hlt_st := (hL.2.2.2.2.1 hv_lt).1
      linarith
  · by_contra hge
    push Not at hge
    rcases le_total (sTan f d₁ c) (sTan f d₁ c₀) with hst | hst
    · exact hR_lt.not_ge (hRU ▸ hanti_c.antitoneOn hU.1 ⟨hst, hs₀_mem.2.le⟩ hge)
    · have hst_lt := (hU.2.2.2.2.2.1 hv_lt).1
      linarith

end VMinAndCStar

/-! ### 3. Upper Bounding Velocity `vMax` and Type II / Type II-III / Type II-IV Transition -/

section VMaxAndTransition

/-- Upper velocity bound `v_max` of the Type II regime for boundary concentrations
`cPlus < c_* < cMinus`: largest `v ∈ [vMin, min(vTan cPlus, vTan cMinus)]` with
`sLower f d₁ cPlus v ≤ sUpper f d₁ cMinus v`. -/
def vMax (f : ℝ × ℝ → ℝ) (d₁ cPlus cMinus : ℝ) : ℝ :=
  sSup {v ∈ Icc (vMin f d₁) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus)) |
    sLower f d₁ cPlus v ≤ sUpper f d₁ cMinus v}

theorem vMax_def (f : ℝ × ℝ → ℝ) (d₁ cPlus cMinus : ℝ) :
    vMax f d₁ cPlus cMinus =
      sSup {v ∈ Icc (vMin f d₁) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus)) |
        sLower f d₁ cPlus v ≤ sUpper f d₁ cMinus v} := rfl

/-- Complete characterization of `vMax`, proving `vMin < vMax ≤ min(vTan cPlus, vTan cMinus)`,
strict separation `sLower cPlus v < sUpper cMinus v` for all `v ∈ [vMin, vMax)`, non-strict
ordering `sLower cPlus vMax ≤ sUpper cMinus vMax`, nonempty empty-nullcline interval `(c₁, c₂)`
for all `v ∈ (vMin, vMax]`, and exact dichotomy between Type II-III (`vMax < vEnd`) and Type II-IV
(`vMax = vEnd`). -/
theorem vMax_spec {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {cPlus cMinus : ℝ}
    (hcP_mem : cPlus ∈ Icc (0 : ℝ) 1) (hcM_mem : cMinus ∈ Icc (0 : ℝ) 1)
    (hcP_lt : cPlus < cStar f d₁) (hcM_gt : cStar f d₁ < cMinus) :
    vMin f d₁ < vMax f d₁ cPlus cMinus ∧
      vMax f d₁ cPlus cMinus ≤ min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
      sLower f d₁ cPlus (vMax f d₁ cPlus cMinus) ≤
        sUpper f d₁ cMinus (vMax f d₁ cPlus cMinus) ∧
      (∀ v ∈ Ico (vMin f d₁) (vMax f d₁ cPlus cMinus),
        sLower f d₁ cPlus v < sUpper f d₁ cMinus v) ∧
      (vMax f d₁ cPlus cMinus < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) →
        sLower f d₁ cPlus (vMax f d₁ cPlus cMinus) =
          sUpper f d₁ cMinus (vMax f d₁ cPlus cMinus) ∧
        ∀ v ∈ Ioo (vMax f d₁ cPlus cMinus) (min (vTan f d₁ cPlus) (vTan f d₁ cMinus)),
          sUpper f d₁ cMinus v < sLower f d₁ cPlus v) ∧
      (∀ v ∈ Ioc (vMin f d₁) (vMax f d₁ cPlus cMinus),
        ∃ c₁ c₂ : ℝ, cPlus < c₁ ∧ c₁ < c₂ ∧ c₂ < cMinus ∧
          ∀ c ∈ Ioo c₁ c₂, ∀ s ∈ Icc (0 : ℝ) 1, f (s, c) < v * (s + d₁)) := by
  obtain ⟨hcStar_Ioo, hvTan_cStar, hvMin_gt1, _, hcStar_rest⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hvP_gt, hsLP_min, _⟩ := hcStar_rest cPlus hcP_mem hcP_lt.ne
  obtain ⟨hvM_gt, _, hsUM_min⟩ := hcStar_rest cMinus hcM_mem hcM_gt.ne'
  set vEnd := min (vTan f d₁ cPlus) (vTan f d₁ cMinus)
  have hvMin_lt_vEnd : vMin f d₁ < vEnd := lt_min hvP_gt hvM_gt
  have hv0 : 0 < vMin f d₁ := lt_trans (by positivity) hvMin_gt1
  have hsubP : Icc (vMin f d₁) vEnd ⊆ Ioc 0 (vTan f d₁ cPlus) :=
    fun v hv ↦ ⟨lt_of_lt_of_le hv0 hv.1, hv.2.trans (min_le_left _ _)⟩
  have hsubM : Icc (vMin f d₁) vEnd ⊆ Icc (1 / (1 + d₁)) (vTan f d₁ cMinus) :=
    fun v hv ↦ ⟨hvMin_gt1.le.trans hv.1, hv.2.trans (min_le_right _ _)⟩
  have hmonoP : StrictMonoOn (fun v ↦ sLower f d₁ cPlus v) (Icc (vMin f d₁) vEnd) :=
    (strictMonoOn_sLower hf hd1 hcP_mem).mono hsubP
  have hantiM : StrictAntiOn (fun v ↦ sUpper f d₁ cMinus v) (Icc (vMin f d₁) vEnd) :=
    (strictAntiOn_sUpper hf hd1 hcM_mem).mono hsubM
  have hcontP : ContinuousOn (fun v ↦ sLower f d₁ cPlus v) (Icc (vMin f d₁) vEnd) :=
    (continuousOn_sLower hf hd1 hcP_mem).mono hsubP
  have hcontM : ContinuousOn (fun v ↦ sUpper f d₁ cMinus v) (Icc (vMin f d₁) vEnd) :=
    (continuousOn_sUpper hf hd1 hcM_mem).mono hsubM
  let Δ : ℝ → ℝ := fun v ↦ sUpper f d₁ cMinus v - sLower f d₁ cPlus v
  have hΔ_cont : ContinuousOn Δ (Icc (vMin f d₁) vEnd) := hcontM.sub hcontP
  have hΔ_anti : StrictAntiOn Δ (Icc (vMin f d₁) vEnd) :=
    fun v₁ hv₁ v₂ hv₂ hv12 ↦ sub_lt_sub (hantiM hv₁ hv₂ hv12) (hmonoP hv₁ hv₂ hv12)
  have hΔ_min : 0 < Δ (vMin f d₁) := by
    change 0 < sUpper f d₁ cMinus (vMin f d₁) - sLower f d₁ cPlus (vMin f d₁)
    linarith
  have hvMax_char : ∃ vM ∈ Ioo (vMin f d₁) (vEnd + 1),
      vM ∈ Icc (vMin f d₁) vEnd ∧ vMax f d₁ cPlus cMinus = vM ∧ 0 ≤ Δ vM ∧
      (∀ v ∈ Ico (vMin f d₁) vM, 0 < Δ v) ∧
      (vM < vEnd → Δ vM = 0 ∧ ∀ v ∈ Ioo vM vEnd, Δ v < 0) := by
    rcases le_or_gt 0 (Δ vEnd) with hEnd_nonneg | hEnd_neg
    · have hset_eq : {v ∈ Icc (vMin f d₁) vEnd | sLower f d₁ cPlus v ≤ sUpper f d₁ cMinus v} =
          Icc (vMin f d₁) vEnd := by
        ext v
        refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, sub_nonneg.mp ?_⟩⟩
        rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
        · exact hEnd_nonneg
        · exact (hEnd_nonneg.trans_lt (hΔ_anti hv (right_mem_Icc.mpr hvMin_lt_vEnd.le) hv_lt)).le
      exact ⟨vEnd, ⟨hvMin_lt_vEnd, lt_add_one vEnd⟩, right_mem_Icc.mpr hvMin_lt_vEnd.le,
        by rw [vMax_def, hset_eq, csSup_Icc hvMin_lt_vEnd.le], hEnd_nonneg,
        fun v hv ↦ hEnd_nonneg.trans_lt (hΔ_anti ⟨hv.1, hv.2.le⟩
          (right_mem_Icc.mpr hvMin_lt_vEnd.le) hv.2), fun hlt ↦ False.elim (hlt.ne rfl)⟩
    · obtain ⟨vM, hvM_Icc, hvM_zero⟩ := intermediate_value_Icc' hvMin_lt_vEnd.le hΔ_cont
        ⟨hEnd_neg.le, hΔ_min.le⟩
      have hvMin_lt_vM : vMin f d₁ < vM :=
        lt_of_le_of_ne hvM_Icc.1 (fun h ↦ by rw [← h] at hvM_zero; linarith)
      have hvM_lt_vEnd : vM < vEnd :=
        lt_of_le_of_ne hvM_Icc.2 (fun h ↦ by rw [h] at hvM_zero; linarith)
      have hset_eq : {v ∈ Icc (vMin f d₁) vEnd | sLower f d₁ cPlus v ≤ sUpper f d₁ cMinus v} =
          Icc (vMin f d₁) vM := by
        ext v
        refine ⟨fun ⟨hv, hle⟩ ↦ ⟨hv.1, le_of_not_gt fun hv_gt ↦
          (hvM_zero ▸ hΔ_anti hvM_Icc hv hv_gt).not_ge (sub_nonneg.mpr hle)⟩,
          fun hv ↦ ⟨⟨hv.1, hv.2.trans hvM_Icc.2⟩, sub_nonneg.mp ?_⟩⟩
        rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
        · exact hvM_zero.ge
        · exact (hvM_zero ▸ hΔ_anti ⟨hv.1, hv.2.trans hvM_Icc.2⟩ hvM_Icc hv_lt).le
      exact ⟨vM, ⟨hvMin_lt_vM, hvM_lt_vEnd.trans (lt_add_one vEnd)⟩, hvM_Icc,
        by rw [vMax_def, hset_eq, csSup_Icc hvMin_lt_vM.le], hvM_zero.ge,
        fun v hv ↦ hvM_zero ▸ hΔ_anti ⟨hv.1, hv.2.le.trans hvM_Icc.2⟩ hvM_Icc hv.2,
        fun _ ↦ ⟨hvM_zero, fun v hv ↦ hvM_zero ▸ hΔ_anti hvM_Icc ⟨hvM_Icc.1.trans hv.1.le, hv.2.le⟩
          hv.1⟩⟩
  obtain ⟨vM, hvM_range, hvM_Icc, hvM_eq, hvM_nonneg, hv_lt_pos, hv_iii⟩ := hvMax_char
  rw [hvM_eq]
  refine ⟨hvM_range.1, hvM_Icc.2, sub_nonneg.mp hvM_nonneg,
    fun v hv ↦ sub_pos.mp (hv_lt_pos v hv),
    fun hlt ↦ ⟨(sub_eq_zero.mp (hv_iii hlt).1).symm, fun v hv ↦ sub_neg.mp ((hv_iii hlt).2 v hv)⟩,
    fun v hv ↦ ?_⟩
  have hcont_vTan : ContinuousWithinAt (vTan f d₁) (Icc 0 1) (cStar f d₁) :=
    (continuousOn_vTan hf hd1) (cStar f d₁) (Ioo_subset_Icc_self hcStar_Ioo)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp ((continuousOn_vTan hf hd1) (cStar f d₁)
      (Ioo_subset_Icc_self hcStar_Ioo)) ((v - vMin f d₁) / 2) (by linarith [hv.1])
  set ρ := min (δ / 2) (min ((cStar f d₁ - cPlus) / 2) ((cMinus - cStar f d₁) / 2))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hρ_d : ρ ≤ δ / 2 := min_le_left _ _
  have hρ_L : ρ ≤ (cStar f d₁ - cPlus) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_R : ρ ≤ (cMinus - cStar f d₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cStar f d₁ - ρ, cStar f d₁ + ρ, by linarith, by linarith, by linarith, fun c hc s hs ↦ ?_⟩
  have hc_Icc : c ∈ Icc (0 : ℝ) 1 :=
    ⟨hcP_mem.1.trans (by linarith [hc.1]), (by linarith [hc.2] : c ≤ cMinus).trans hcM_mem.2⟩
  have hvTan_c_lt : vTan f d₁ c < v := by
    have hball := hδ_ball hc_Icc (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hc.2],
      by linarith [hc.1]⟩)
    rw [Real.dist_eq, abs_lt, hvTan_cStar] at hball
    linarith
  have hR_lt : raySlope f d₁ s c < v := (raySlope_le_vTan hf hd1 hc_Icc hs).trans_lt hvTan_c_lt
  rw [raySlope_apply, div_lt_iff₀ (by linarith [hs.1])] at hR_lt
  exact hR_lt

end VMaxAndTransition

/-! ### 4. Complete 10-Class Phase Portrait Classification & Remark 2 -/

section PortraitClassification

/-- The 10 phase portrait classes of Section 4.2.2 (`04-Dyn-system.tex`):
5 wide classes (`type0`, `typeI`, `typeII`, `typeIII`, `typeIV`) and
5 intermediate border classes (`type0_I`, `typeI_II`, `typeII_III`, `typeII_IV`, `typeIII_IV`). -/
inductive PortraitType
  | type0
  | type0_I
  | typeI
  | typeI_II
  | typeII
  | typeII_III
  | typeIII
  | typeII_IV
  | typeIII_IV
  | typeIV
  deriving DecidableEq, Repr

/-- Exact monotone classification of the phase portrait at wave speed `v > 0`
for boundary concentrations `cPlus < cStar < cMinus`. -/
def classifyPortrait (f : ℝ × ℝ → ℝ) (d₁ cPlus cMinus v : ℝ) : PortraitType :=
  let vEnd := min (vTan f d₁ cPlus) (vTan f d₁ cMinus)
  let vm := vMin f d₁
  let vM := vMax f d₁ cPlus cMinus
  if v < 1 / (1 + d₁) then .type0
  else if v = 1 / (1 + d₁) then .type0_I
  else if v < vm then .typeI
  else if v = vm then .typeI_II
  else if v < vM then .typeII
  else if v = vM then
    if vM < vEnd then .typeII_III else .typeII_IV
  else if v < vEnd then .typeIII
  else if v = vEnd then .typeIII_IV
  else .typeIV

/-- Geometric nullcline characterization of every phase portrait class returned by
`classifyPortrait f d₁ cPlus cMinus v` for any `v > 0`. -/
theorem classifyPortrait_spec {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {cPlus cMinus : ℝ}
    (hcP_mem : cPlus ∈ Icc (0 : ℝ) 1) (hcM_mem : cMinus ∈ Icc (0 : ℝ) 1)
    (hcP_lt : cPlus < cStar f d₁) (hcM_gt : cStar f d₁ < cMinus)
    {v : ℝ} (hv0 : 0 < v) :
    match classifyPortrait f d₁ cPlus cMinus v with
    | .type0 =>
        v < 1 / (1 + d₁) ∧
          ∀ c ∈ Icc cPlus cMinus, ∃! s ∈ Ioo (0 : ℝ) 1, f (s, c) = v * (s + d₁)
    | .type0_I =>
        v = 1 / (1 + d₁) ∧
          ∀ c ∈ Icc cPlus cMinus,
            sLower f d₁ c v ∈ Ioo (0 : ℝ) (sTan f d₁ c) ∧
            sUpper f d₁ c v = 1
    | .typeI =>
        1 / (1 + d₁) < v ∧ v < vMin f d₁ ∧
          ∀ c ∈ Icc cPlus cMinus,
            0 < sLower f d₁ c v ∧ sLower f d₁ c v < sUpper f d₁ c v ∧ sUpper f d₁ c v < 1
    | .typeI_II =>
        v = vMin f d₁ ∧
          sTan f d₁ (cStar f d₁) ∈ Ioo (0 : ℝ) 1 ∧
          ∀ c ∈ Icc cPlus cMinus, c ≠ cStar f d₁ →
            sLower f d₁ c v < sTan f d₁ (cStar f d₁) ∧
            sTan f d₁ (cStar f d₁) < sUpper f d₁ c v
    | .typeII =>
        vMin f d₁ < v ∧ v < vMax f d₁ cPlus cMinus ∧
          0 < sLower f d₁ cPlus v ∧ sLower f d₁ cPlus v < sUpper f d₁ cPlus v ∧
          sUpper f d₁ cPlus v < 1 ∧
          0 < sLower f d₁ cMinus v ∧ sLower f d₁ cMinus v < sUpper f d₁ cMinus v ∧
          sUpper f d₁ cMinus v < 1 ∧
          sLower f d₁ cPlus v < sUpper f d₁ cMinus v ∧
          ∃ c₁ c₂ : ℝ, cPlus < c₁ ∧ c₁ < c₂ ∧ c₂ < cMinus ∧
            ∀ c ∈ Ioo c₁ c₂, ∀ s ∈ Icc (0 : ℝ) 1, f (s, c) < v * (s + d₁)
    | .typeII_III =>
        v = vMax f d₁ cPlus cMinus ∧
          vMax f d₁ cPlus cMinus < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
          sLower f d₁ cPlus v = sUpper f d₁ cMinus v
    | .typeII_IV =>
        v = vMax f d₁ cPlus cMinus ∧
          vMax f d₁ cPlus cMinus = min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
          sLower f d₁ cPlus v ≤ sUpper f d₁ cMinus v ∧
          (sLower f d₁ cPlus v = sUpper f d₁ cPlus v ∨
            sLower f d₁ cMinus v = sUpper f d₁ cMinus v)
    | .typeIII =>
        vMax f d₁ cPlus cMinus < v ∧
          v < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
          sUpper f d₁ cMinus v < sLower f d₁ cPlus v
    | .typeIII_IV =>
        vMax f d₁ cPlus cMinus < min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
          v = min (vTan f d₁ cPlus) (vTan f d₁ cMinus) ∧
          sUpper f d₁ cMinus v < sLower f d₁ cPlus v ∧
          (sLower f d₁ cPlus v = sUpper f d₁ cPlus v ∨
            sLower f d₁ cMinus v = sUpper f d₁ cMinus v)
    | .typeIV =>
        min (vTan f d₁ cPlus) (vTan f d₁ cMinus) < v ∧
          ((∀ s ∈ Icc (0 : ℝ) 1, f (s, cPlus) < v * (s + d₁)) ∨
            (∀ s ∈ Icc (0 : ℝ) 1, f (s, cMinus) < v * (s + d₁))) := by
  obtain ⟨hcStar_Ioo, _, hvMin_gt1, _, hcStar_rest⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hvMin_lt_vMax, hvMax_le_vEnd, hM_le, hIco_lt, hIII_spec, hgap_spec⟩ :=
    vMax_spec hf hd1 hcP_mem hcM_mem hcP_lt hcM_gt
  set vEnd := min (vTan f d₁ cPlus) (vTan f d₁ cMinus)
  set vm := vMin f d₁
  set vM := vMax f d₁ cPlus cMinus
  have htan_eq : ∀ {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1),
      v = vTan f d₁ c → sLower f d₁ c v = sUpper f d₁ c v := fun {c} hc hv_eq ↦
    ((sLower_spec hf hd1 hc hv0 hv_eq.le).2.2.2.2.2 hv_eq).trans
      ((sUpper_spec hf hd1 hc (hv_eq ▸ (one_div_one_add_lt_vTan hf hd1 hc).le)
        hv_eq.le).2.2.2.2.2.2 hv_eq).symm
  unfold classifyPortrait
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · refine ⟨h1, fun c hc ↦ ?_⟩
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hcP_mem.1.trans hc.1, hc.2.trans hcM_mem.2⟩
    have hv_lt : v < vTan f d₁ c := h1.trans (one_div_one_add_lt_vTan hf hd1 hc_Icc)
    have hL := sLower_spec hf hd1 hc_Icc hv0 hv_lt.le
    refine ⟨sLower f d₁ c v,
      ⟨⟨hL.1.1, hL.1.2.trans_lt (raySlope_unimodal hf hd1 hc_Icc).1.2⟩, hL.2.1⟩,
      fun s ⟨hs, heq⟩ ↦ ?_⟩
    rcases nullcline_slice_dichotomy hf hd1 hc_Icc hv0 (Ioo_subset_Icc_self hs) heq with
      ⟨rfl, _⟩ | ⟨hge1, _⟩ | ⟨_, hseq⟩
    · exact absurd hv_lt (lt_irrefl _)
    · linarith
    · exact hseq
  · refine ⟨h2, fun c hc ↦ ?_⟩
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hcP_mem.1.trans hc.1, hc.2.trans hcM_mem.2⟩
    have hv_lt : v < vTan f d₁ c := h2 ▸ one_div_one_add_lt_vTan hf hd1 hc_Icc
    have hL := sLower_spec hf hd1 hc_Icc hv0 hv_lt.le
    have hU := sUpper_spec hf hd1 hc_Icc h2.ge hv_lt.le
    refine ⟨⟨hL.1.1, (hL.2.2.2.2.1 hv_lt).1⟩, ?_⟩
    have h1 : f (1, c) = v * (1 + d₁) := by
      have hdne : (1 + d₁) ≠ 0 := by positivity
      rw [h2, (hf.2.1 c hc_Icc).2, one_div_mul_cancel hdne]
    exact ((hU.2.2.1 1 ⟨(raySlope_unimodal hf hd1 hc_Icc).1.2.le, le_rfl⟩).mp h1).symm
  · have hv_gt1 : 1 / (1 + d₁) < v := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    refine ⟨hv_gt1, h3, fun c hc ↦ ?_⟩
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hcP_mem.1.trans hc.1, hc.2.trans hcM_mem.2⟩
    have hvMin_le : vm ≤ vTan f d₁ c := by
      rcases eq_or_ne c (cStar f d₁) with rfl | hne
      · exact (vMin_and_cStar_spec hf hd1).2.1.ge
      · exact (hcStar_rest c hc_Icc hne).1.le
    have hv_lt : v < vTan f d₁ c := h3.trans_le hvMin_le
    have hL := sLower_spec hf hd1 hc_Icc hv0 hv_lt.le
    have hU := sUpper_spec hf hd1 hc_Icc hv_gt1.le hv_lt.le
    exact ⟨hL.1.1, (hL.2.2.2.2.1 hv_lt).1.trans (hU.2.2.2.2.2.1 hv_lt).1, hU.2.2.2.2.1 hv_gt1⟩
  · refine ⟨h4, (raySlope_unimodal hf hd1 (Ioo_subset_Icc_self hcStar_Ioo)).1,
      fun c hc hne ↦ ?_⟩
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hcP_mem.1.trans hc.1, hc.2.trans hcM_mem.2⟩
    rw [h4]
    exact ⟨(hcStar_rest c hc_Icc hne).2.1, (hcStar_rest c hc_Icc hne).2.2⟩
  · have hv_gt : vm < v := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
    have hv_ltP : v < vTan f d₁ cPlus := h5.trans_le (hvMax_le_vEnd.trans (min_le_left _ _))
    have hv_ltM : v < vTan f d₁ cMinus := h5.trans_le (hvMax_le_vEnd.trans (min_le_right _ _))
    have hv_gt1 : 1 / (1 + d₁) < v := hvMin_gt1.trans hv_gt
    have hLP := sLower_spec hf hd1 hcP_mem hv0 hv_ltP.le
    have hUP := sUpper_spec hf hd1 hcP_mem hv_gt1.le hv_ltP.le
    have hLM := sLower_spec hf hd1 hcM_mem hv0 hv_ltM.le
    have hUM := sUpper_spec hf hd1 hcM_mem hv_gt1.le hv_ltM.le
    exact ⟨hv_gt, h5, hLP.1.1, (hLP.2.2.2.2.1 hv_ltP).1.trans (hUP.2.2.2.2.2.1 hv_ltP).1,
      hUP.2.2.2.2.1 hv_gt1, hLM.1.1, (hLM.2.2.2.2.1 hv_ltM).1.trans (hUM.2.2.2.2.2.1 hv_ltM).1,
      hUM.2.2.2.2.1 hv_gt1, hIco_lt v ⟨hv_gt.le, h5⟩, hgap_spec v ⟨hv_gt, h5.le⟩⟩
  · exact ⟨h6, h7, h6 ▸ (hIII_spec h7).1⟩
  · have hvEnd_eq : vM = vEnd := le_antisymm hvMax_le_vEnd (not_lt.mp h7)
    have hv_eq_min : v = min (vTan f d₁ cPlus) (vTan f d₁ cMinus) := h6.trans hvEnd_eq
    refine ⟨h6, hvEnd_eq, h6 ▸ hM_le, ?_⟩
    rcases min_cases (vTan f d₁ cPlus) (vTan f d₁ cMinus) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact Or.inl (htan_eq hcP_mem (hv_eq_min.trans hmin))
    · exact Or.inr (htan_eq hcM_mem (hv_eq_min.trans hmin))
  · have hvM_lt : vM < v := lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h6)
    exact ⟨hvM_lt, h8, (hIII_spec (hvM_lt.trans h8)).2 v ⟨hvM_lt, h8⟩⟩
  · have hvM_lt : vM < v := lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h6)
    have hvM_lt_vEnd : vM < vEnd := by
      change vM < min (vTan f d₁ cPlus) (vTan f d₁ cMinus)
      rw [← h9]; exact hvM_lt
    refine ⟨hvM_lt_vEnd, h9, ?_, ?_⟩
    · by_contra hlt_opp
      push Not at hlt_opp
      obtain ⟨w₀, hw₀⟩ := exists_between hvM_lt_vEnd
      have hbad := (hIII_spec hvM_lt_vEnd).2 w₀ hw₀
      have hP_lt : sLower f d₁ cPlus w₀ < sLower f d₁ cPlus vEnd :=
        (strictMonoOn_sLower hf hd1 hcP_mem)
          ⟨lt_trans (by positivity) (hvMin_gt1.trans (hvMin_lt_vMax.trans hw₀.1)),
            hw₀.2.le.trans (min_le_left _ _)⟩
          ⟨lt_trans (by positivity) (hvMin_gt1.trans (hvMin_lt_vMax.trans hvM_lt_vEnd)),
            min_le_left _ _⟩ hw₀.2
      have hM_lt : sUpper f d₁ cMinus vEnd < sUpper f d₁ cMinus w₀ :=
        (strictAntiOn_sUpper hf hd1 hcM_mem)
          ⟨hvMin_gt1.le.trans (hvMin_lt_vMax.trans hw₀.1).le, hw₀.2.le.trans (min_le_right _ _)⟩
          ⟨hvMin_gt1.le.trans (hvMin_lt_vMax.trans hvM_lt_vEnd).le, min_le_right _ _⟩ hw₀.2
      have hv_eq : v = vEnd := h9
      rw [← hv_eq] at hP_lt hM_lt
      linarith
    · rcases min_cases (vTan f d₁ cPlus) (vTan f d₁ cMinus) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (htan_eq hcP_mem (h9.trans hmin))
      · exact Or.inr (htan_eq hcM_mem (h9.trans hmin))
  · have hvEnd_lt : vEnd < v := lt_of_le_of_ne (not_lt.mp h8) (Ne.symm h9)
    refine ⟨hvEnd_lt, ?_⟩
    rcases min_lt_iff.mp (hvEnd_lt : min (vTan f d₁ cPlus) (vTan f d₁ cMinus) < v) with
      hltP | hltM
    · refine Or.inl fun s hs ↦ ?_
      have hR := (raySlope_le_vTan hf hd1 hcP_mem hs).trans_lt hltP
      rwa [raySlope_apply, div_lt_iff₀ (by linarith [hs.1])] at hR
    · refine Or.inr fun s hs ↦ ?_
      have hR := (raySlope_le_vTan hf hd1 hcM_mem hs).trans_lt hltM
      rwa [raySlope_apply, div_lt_iff₀ (by linarith [hs.1])] at hR

/-- **Remark 2**:
1. Type II is never empty (`∃ v > 0, classifyPortrait f d₁ cPlus cMinus v = .typeII`).
2. Direct transitions `typeI → typeIII`, `typeI → typeIV`, and `type0 → typeII/typeIII/typeIV`
   are impossible under `(F1)`--`(F4)`.
3. For every fixed concentration `c ∈ [0, 1]` and speed `v > 0`, at most two saturations
   `s ∈ [0, 1]` lie on the nullcline `f(s, c) = v(s + d₁)`, and for every fixed saturation
   `s ∈ (0, 1)` and speed `v > 0`, at most two concentrations `c ∈ [0, 1]` lie on
   `f(s, c) = v(s + d₁)` (ruling out the overlapping/disconnected portraits of Fig. 5). -/
theorem remark_bad_portraits {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {d₁ : ℝ} (hd1 : 0 < d₁) {cPlus cMinus : ℝ}
    (hcP_mem : cPlus ∈ Icc (0 : ℝ) 1) (hcM_mem : cMinus ∈ Icc (0 : ℝ) 1)
    (hcP_lt : cPlus < cStar f d₁) (hcM_gt : cStar f d₁ < cMinus) :
    (∃ v > 0, classifyPortrait f d₁ cPlus cMinus v = .typeII) ∧
      (∀ v > 0, ∀ c ∈ Icc (0 : ℝ) 1,
        ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ∀ s₃ ∈ Icc (0 : ℝ) 1,
          s₁ < s₂ → s₂ < s₃ →
          ¬ (f (s₁, c) = v * (s₁ + d₁) ∧ f (s₂, c) = v * (s₂ + d₁) ∧
              f (s₃, c) = v * (s₃ + d₁))) ∧
      (∀ v > 0, ∀ s ∈ Ioo (0 : ℝ) 1,
        ∀ c₁ ∈ Icc (0 : ℝ) 1, ∀ c₂ ∈ Icc (0 : ℝ) 1, ∀ c₃ ∈ Icc (0 : ℝ) 1,
          c₁ < c₂ → c₂ < c₃ →
          ¬ (f (s, c₁) = v * (s + d₁) ∧ f (s, c₂) = v * (s + d₁) ∧
              f (s, c₃) = v * (s + d₁))) := by
  obtain ⟨_, _, hvMin_gt1, _, _⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hvMin_lt_vMax, _⟩ := vMax_spec hf hd1 hcP_mem hcM_mem hcP_lt hcM_gt
  refine ⟨⟨(vMin f d₁ + vMax f d₁ cPlus cMinus) / 2,
      by linarith [show 0 < vMin f d₁ from lt_trans (by positivity) hvMin_gt1], ?_⟩,
    fun v hv0 c hc s₁ hs₁ s₂ hs₂ s₃ hs₃ hs12 hs23 ⟨heq1, heq2, heq3⟩ ↦ ?_,
    fun v _ s hs c₁ hc₁ c₂ hc₂ c₃ hc₃ hc12 hc23 ⟨heq1, heq2, heq3⟩ ↦ ?_⟩
  · rw [classifyPortrait]
    split_ifs <;> first | rfl | linarith
  · rcases nullcline_slice_dichotomy hf hd1 hc hv0 hs₁ heq1 with
      ⟨rfl, h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, h1⟩ <;>
    rcases nullcline_slice_dichotomy hf hd1 hc hv0 hs₂ heq2 with
      ⟨h2eq, h2⟩ | ⟨_, _, h2 | h2⟩ | ⟨_, h2⟩ <;>
    rcases nullcline_slice_dichotomy hf hd1 hc hv0 hs₃ heq3 with
      ⟨h3eq, h3⟩ | ⟨_, _, h3 | h3⟩ | ⟨_, h3⟩ <;>
    linarith
  · obtain ⟨cₛ, _, hanti, hmono⟩ := cSlice_unimodal hf hs
    rcases le_total c₂ cₛ with hle | hge
    · have hlt := hanti ⟨hc₁.1, hc12.le.trans hle⟩ ⟨hc₁.1.trans hc12.le, hle⟩ hc12
      linarith
    · have hlt := hmono ⟨hge, hc₃.2.trans' hc23.le⟩ ⟨hge.trans hc23.le, hc₃.2⟩ hc23
      linarith

end PortraitClassification

end Papers.arxiv_2111_15001

end
