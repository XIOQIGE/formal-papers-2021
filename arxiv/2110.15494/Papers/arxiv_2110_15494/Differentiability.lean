module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15494.NormalEquations
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Differentiability of the VPM Objective and Noise-Free Formulas (`arXiv:2110.15494`)

Formalization of Section 4b (`paper.ltx`, lines 641–715) and the
high-`α` limit `\label{eqn:elimit}` (lines 843–857) of William W. Symes, *Error Bounds for Extended
Source Inversion applied to an Acoustic Transmission Inverse Problem* (`arXiv:2110.15494`):
- canonical `W^{1,∞}_{loc}(ℝ)` and `W^{1,∞}(ℝ)` predicates (`MemW1InftyLoc`, `MemW1Infty`) built
  on `TauCeti.HasWeakLineDerivOn` and `MemLp ... ⊤`, together with locally Lipschitz and `C¹`
  constructors and the ramp annihilator weak derivative `rampDerivFun`;
- continuous differentiability `ContDiff ℝ 1` of `m ↦ \tilde{J}_α[m; d]`
  and the exact derivative formula `hasDerivAt_vpmObj` (`\label{eqn:dexpjgen}`, repaired with the
  missing factor `r`), plus the counterexample `dexpjgen_missing_r_false`;
- noise-free explicit formulas: `relError_normalSol_noiseFree_eq`
  (`\label{eqn:residnorm}`, repaired with `(4πr)^4`), `extPenalty_normalSol_noiseFree_eq`,
  `vpmObj_noiseFree_eq`, and
  `hasDerivAt_vpmObj_noiseFree`, with whole-line and `(-λ)..λ`
  forms plus counterexample `residnorm_missing_four_pi_r_pow_four_false`;
- high-`α` limit `lim_{α → ∞} e[m, w_α[m; d]; d] = 1 / 2` (`tendsto_relError_normalSol_atTop`,
  specializations to `rampLInfty` and noise-free data, and counterexample
  `elimit_unnormalized_false`).

## Main declarations

- **Sobolev spaces & ramp derivative**: `MemW1InftyLoc`, `memW1InftyLoc_iff`,
  `MemW1InftyLoc.congr_ae_left`, `locallyLipschitzOn_memW1InftyLoc_of_ae_hasDerivAt`,
  `locallyLipschitz_memW1InftyLoc_of_ae_hasDerivAt`, `locallyLipschitz_memW1InftyLoc`,
  `contDiff_memW1InftyLoc`, `MemW1Infty`, `memW1Infty_iff`, `MemW1Infty.memW1InftyLoc`,
  `MemW1Infty.congr_ae_left`, `rampDerivFun`, `rampDerivFun_def`, `abs_rampDerivFun_le_one`,
  `rampFun_mul_rampDerivFun`, `memW1InftyLoc_rampFun`, `memW1Infty_rampFun`,
  `memW1InftyLoc_rampLInfty`, `memW1Infty_rampLInfty`.
- **Differentiability & `\label{thm:diffobj}`**: `integrableOn_deriv_vpmObj`, `hasDerivAt_vpmObj`,
  `continuous_deriv_vpmObj`, `contDiff_vpmObj`, `contDiffOn_vpmObj`,
  `contDiffOn_vpmObj_of_normInv`, `dexpjgen_missing_r_false`.
- **Noise-free formulas**: `relError_normalSol_noiseFree_eq`,
  `relError_normalSol_noiseFree_eq_intervalIntegral`, `extPenalty_normalSol_noiseFree_eq`,
  `extPenalty_normalSol_noiseFree_eq_intervalIntegral`, `vpmObj_noiseFree_eq`,
  `vpmObj_noiseFree_eq_intervalIntegral`, `hasDerivAt_vpmObj_noiseFree`,
  `hasDerivAt_vpmObj_noiseFree_intervalIntegral`, `hasDerivAt_vpmObj_noiseFree_of_memW1Infty`,
  `residnorm_missing_four_pi_r_pow_four_false`.
- **High-`α` limit**: `tendsto_relError_normalSol_atTop`,
  `tendsto_relError_normalSol_ramp_atTop`, `tendsto_relError_normalSol_noiseFree_atTop`,
  `elimit_unnormalized_false`.

## Source correspondence

`paper.ltx`:
- `\label{thm:diffobj}`, `\label{eqn:dexpjgen}` (lines 641–659): `hasDerivAt_vpmObj`,
  `continuous_deriv_vpmObj`, `contDiff_vpmObj`, `contDiffOn_vpmObj`,
  `contDiffOn_vpmObj_of_normInv`.
- `\label{thm:epjnonoise}` (lines 664–693):
  - `\label{eqn:residnorm}`: `relError_normalSol_noiseFree_eq`,
    `relError_normalSol_noiseFree_eq_intervalIntegral`;
  - `\label{eqn:anninorm}`: `extPenalty_normalSol_noiseFree_eq`,
    `extPenalty_normalSol_noiseFree_eq_intervalIntegral`;
  - `\label{eqn:expjnonoise}`: `vpmObj_noiseFree_eq`, `vpmObj_noiseFree_eq_intervalIntegral`;
  - `\label{eqn:dexpjnonoise}`: `hasDerivAt_vpmObj_noiseFree`,
    `hasDerivAt_vpmObj_noiseFree_intervalIntegral`, `hasDerivAt_vpmObj_noiseFree_of_memW1Infty`.
- `\label{eqn:ann}`, `\label{eqn:taudef}` (lines 699–702): `rampDerivFun`, `memW1InftyLoc_rampFun`,
  `memW1Infty_rampFun`, `memW1InftyLoc_rampLInfty`, `memW1Infty_rampLInfty`.
- `\label{eqn:elimit}` (lines 843–857): `tendsto_relError_normalSol_atTop`,
  `tendsto_relError_normalSol_ramp_atTop`, `tendsto_relError_normalSol_noiseFree_atTop`.

## Formalization Notes

- `paper.ltx`, line 653: omits the
  chain-rule factor `r` in `-r (4πrα)² / ‖d‖² ∫ ...`. Refuted in `dexpjgen_missing_r_false`
  (at `r = 2`, `α = 1`, `a = rampLInfty 10`, `m = 0`) and repaired in `hasDerivAt_vpmObj`.
- `paper.ltx`, line 671: omits the factor
  `(4πr)⁴` in `(4πr)⁴ α⁴ / (2 ‖w_*‖²) ∫ ...` (consistent with `‖d‖ = ‖w_*‖ / (4πr)` and with
  line 829 of the paper). Refuted in `residnorm_missing_four_pi_r_pow_four_false` and
  repaired in `relError_normalSol_noiseFree_eq` (with standing `w_* ≠ 0` guard).
- `paper.ltx`, lines 853–857: equates
  `lim_{α → ∞} e[m, w_α[m; d]; d]` to `(1/2) (4πr)⁻² ‖w_*‖² = (1/2) ‖d‖²`, whereas `e` is
  normalized by `‖d‖²` and therefore converges to `1/2` (and for general `a` requires `a ≠ 0`
  a.e.). Refuted in `elimit_unnormalized_false` and repaired in `tendsto_relError_normalSol_atTop`.
- Generality: `contDiff_vpmObj` and `contDiffOn_vpmObj` generalize `\label{thm:diffobj}` from
  `M = (mMin, mMax)` to all of `ℝ` without the redundant `\label{thm:norminv}` coercivity
  hypotheses; `hasDerivAt_vpmObj_noiseFree` weakens `W^{1,∞}(ℝ)` to `W^{1,∞}_{loc}(ℝ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal Topology Interval

/-! ### 1. Canonical Sobolev Regularity `W^{1,∞}_{loc}(ℝ)`, `W^{1,∞}(ℝ)`, and Ramp Derivative -/

/-- Local Sobolev regularity `a ∈ W^{1,∞}_{loc}(ℝ)` with weak derivative `a'`: `a'` is the weak
line derivative of `a` in direction `1` on all of `ℝ`, and `a' ∈ L∞((A, B))` on every bounded
open interval `(A, B)`. -/
def MemW1InftyLoc (a a' : ℝ → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ a a' 1 ∧
    ∀ A B : ℝ, A < B → MemLp a' ⊤ (volume.restrict (Set.Ioo A B))

@[simp]
theorem memW1InftyLoc_iff (a a' : ℝ → ℝ) :
    MemW1InftyLoc a a' ↔
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ a a' 1 ∧
        ∀ A B : ℝ, A < B → MemLp a' ⊤ (volume.restrict (Set.Ioo A B)) := by rfl

/-- `MemW1InftyLoc` is invariant under replacing `a` by an almost-everywhere equal function. -/
theorem MemW1InftyLoc.congr_ae_left {a b a' : ℝ → ℝ}
    (ha : MemW1InftyLoc a a') (hab : a =ᵐ[volume] b) :
    MemW1InftyLoc b a' :=
  ⟨ha.1.congr_ae (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hab),
    ha.2⟩

/-- A function locally Lipschitz on all of `ℝ` with classical derivative `a'` almost everywhere
lies in `W^{1,∞}_{loc}(ℝ)` with weak derivative `a'`. -/
theorem locallyLipschitzOn_memW1InftyLoc_of_ae_hasDerivAt {a a' : ℝ → ℝ}
    (ha : LocallyLipschitzOn Set.univ a) (hd : ∀ᵐ t ∂volume, HasDerivAt a (a' t) t) :
    MemW1InftyLoc a a' := by
  have ha_on : LocallyLipschitzOn ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) a := by
    simpa only [TopologicalSpace.Opens.coe_top] using ha
  have hline : ∀ᵐ t ∂volume, t ∈ ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) →
      HasLineDerivAt ℝ a (a' t) t 1 := by
    filter_upwards [hd] with t ht _
    have hid : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add t
    have hcomp : HasDerivAt (fun s : ℝ ↦ a (t + s)) (a' t * 1) 0 :=
      ht.comp_of_eq 0 hid (add_zero t).symm
    simpa only [HasLineDerivAt, smul_eq_mul, mul_one] using hcomp
  refine ⟨ha_on.hasWeakLineDerivOn hline, fun A B _ ↦ ?_⟩
  obtain ⟨K, hK⟩ := (ha.mono (Set.subset_univ (Set.Icc A B))).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  have hmem := (hK.mono Set.Ioo_subset_Icc_self).memLp_lineDeriv (μ := (volume : Measure ℝ))
    isOpen_Ioo (1 : ℝ)
  refine hmem.ae_eq ?_
  filter_upwards [ae_restrict_of_ae hd] with t ht
  rw [TauCeti.lineDeriv_one, ht.deriv]

/-- A locally Lipschitz function `a : ℝ → ℝ` with classical derivative `a'` almost everywhere lies
in `W^{1,∞}_{loc}(ℝ)` with weak derivative `a'`. -/
theorem locallyLipschitz_memW1InftyLoc_of_ae_hasDerivAt {a a' : ℝ → ℝ}
    (ha : LocallyLipschitz a) (hd : ∀ᵐ t ∂volume, HasDerivAt a (a' t) t) :
    MemW1InftyLoc a a' :=
  locallyLipschitzOn_memW1InftyLoc_of_ae_hasDerivAt ha.locallyLipschitzOn hd

/-- Every locally Lipschitz function `a : ℝ → ℝ` lies in `W^{1,∞}_{loc}(ℝ)` with weak derivative
`deriv a` (by Rademacher's theorem). -/
theorem locallyLipschitz_memW1InftyLoc {a : ℝ → ℝ} (ha : LocallyLipschitz a) :
    MemW1InftyLoc a (deriv a) := by
  have ha_univ : LocallyLipschitzOn Set.univ a := ha.locallyLipschitzOn
  have hdiff : ∀ᵐ t ∂volume, DifferentiableAt ℝ a t := by
    filter_upwards [ha_univ.ae_differentiableAt_of_mem isOpen_univ] with t ht
    exact ht (Set.mem_univ t)
  exact locallyLipschitz_memW1InftyLoc_of_ae_hasDerivAt ha (hdiff.mono fun _ ht ↦ ht.hasDerivAt)

/-- Every `C¹` function `a : ℝ → ℝ` lies in `W^{1,∞}_{loc}(ℝ)` with weak derivative `deriv a`. -/
theorem contDiff_memW1InftyLoc {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) :
    MemW1InftyLoc a (deriv a) :=
  locallyLipschitz_memW1InftyLoc ha.locallyLipschitz

/-- Global Sobolev regularity `a ∈ W^{1,∞}(ℝ)` with weak derivative `a'`: `a'` is the weak line
derivative of `a` in direction `1` on `ℝ`, and `a, a' ∈ L∞(ℝ)`. -/
def MemW1Infty (a a' : ℝ → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ a a' 1 ∧
    MemLp a ⊤ (volume : Measure ℝ) ∧ MemLp a' ⊤ (volume : Measure ℝ)

@[simp]
theorem memW1Infty_iff (a a' : ℝ → ℝ) :
    MemW1Infty a a' ↔
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ a a' 1 ∧
        MemLp a ⊤ (volume : Measure ℝ) ∧ MemLp a' ⊤ (volume : Measure ℝ) := by rfl

/-- Every `W^{1,∞}(ℝ)` function lies in `W^{1,∞}_{loc}(ℝ)`. -/
theorem MemW1Infty.memW1InftyLoc {a a' : ℝ → ℝ} (ha : MemW1Infty a a') :
    MemW1InftyLoc a a' :=
  ⟨ha.1, fun _ _ _ ↦ ha.2.2.restrict _⟩

/-- `MemW1Infty` is invariant under replacing `a` by an almost-everywhere equal function. -/
theorem MemW1Infty.congr_ae_left {a b a' : ℝ → ℝ}
    (ha : MemW1Infty a a') (hab : a =ᵐ[volume] b) :
    MemW1Infty b a' :=
  ⟨ha.1.congr_ae (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hab),
    ha.2.1.ae_eq hab, ha.2.2⟩

/-- Pointwise weak derivative of the ramp annihilator `a(t) = min(|t|, τ)`: `sign(t)` for
`|t| < τ` (with `0` at `t = 0`), and `0` for `|t| ≥ τ`. -/
def rampDerivFun (tau t : ℝ) : ℝ :=
  if |t| < tau then (if t < 0 then -1 else if 0 < t then 1 else 0) else 0

theorem rampDerivFun_def (tau t : ℝ) :
    rampDerivFun tau t =
      if |t| < tau then (if t < 0 then -1 else if 0 < t then 1 else 0) else 0 := by rfl

/-- Uniform bound `|rampDerivFun τ t| ≤ 1`. -/
theorem abs_rampDerivFun_le_one (tau t : ℝ) : |rampDerivFun tau t| ≤ 1 := by
  rw [rampDerivFun_def]
  split_ifs <;> norm_num

/-- Pointwise product identity `rampFun τ t * rampDerivFun τ t = if |t| < τ then t else 0`
(unconditional in `τ : ℝ`). -/
theorem rampFun_mul_rampDerivFun (tau t : ℝ) :
    rampFun tau t * rampDerivFun tau t = if |t| < tau then t else 0 := by
  rw [rampFun_def, rampDerivFun_def]
  split_ifs with hlt hneg hpos
  · rw [min_eq_left hlt.le, abs_of_neg hneg]; ring
  · rw [min_eq_left hlt.le, abs_of_pos hpos, mul_one]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp [ht0]
  · simp

private lemma lipschitzWith_rampFun (tau : ℝ) : LipschitzWith 1 (rampFun tau) :=
  LipschitzWith.mk_one fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, rampFun_def, rampFun_def]
    calc
      |min |x| tau - min |y| tau| ≤ |(|x| - |y|)| := by
        simpa [Real.dist_eq] using
          (LipschitzWith.id.min_const tau).dist_le_mul |x| |y|
      _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y

private lemma ae_hasDerivAt_rampFun (tau : ℝ) :
    ∀ᵐ t ∂volume, HasDerivAt (rampFun tau) (rampDerivFun tau t) t := by
  have hfin : ({-tau, 0, tau} : Set ℝ).Finite := by simp
  have hae : ∀ᵐ t ∂volume, t ∉ ({-tau, 0, tau} : Set ℝ) := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h ↦ not_not.mp h) (hfin.measure_zero volume)
  filter_upwards [hae] with t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  rcases ht with ⟨ht_neg, ht0, ht_pos⟩
  have habs_ne : |t| ≠ tau := fun habs ↦ by
    rcases abs_eq ((abs_nonneg t).trans_eq habs) |>.mp habs with h1 | h2
    · exact ht_pos h1
    · exact ht_neg h2
  rcases habs_ne.lt_or_gt with hlt | hgt
  · rcases lt_or_gt_of_ne ht0 with ht_l | ht_g
    · have hlt' := abs_lt.mp hlt
      have hev : rampFun tau =ᶠ[𝓝 t] fun s ↦ -s := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt'.1, ht_l⟩] with s hs
        rw [rampFun_def, abs_of_neg hs.2, min_eq_left (by linarith [hs.1, hs.2])]
      have hd : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
      rw [rampDerivFun_def]
      simp only [hlt, ht_l, ↓reduceIte]
      exact hd.congr_of_eventuallyEq hev
    · have hlt' := abs_lt.mp hlt
      have hev : rampFun tau =ᶠ[𝓝 t] id := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht_g, hlt'.2⟩] with s hs
        rw [rampFun_def, abs_of_pos hs.1, min_eq_left (by linarith [hs.1, hs.2]), id_eq]
      have hd : HasDerivAt (id : ℝ → ℝ) 1 t := hasDerivAt_id t
      rw [rampDerivFun_def]
      simp only [hlt, ht_g, not_lt.mpr ht_g.le, ↓reduceIte]
      exact hd.congr_of_eventuallyEq hev
  · have hev : rampFun tau =ᶠ[𝓝 t] fun _ ↦ tau := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      rw [rampFun_def, min_eq_right hs.le]
    rw [rampDerivFun_def]
    simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact (hasDerivAt_const t tau).congr_of_eventuallyEq hev

/-- The ramp function `rampFun τ` lies in `W^{1,∞}_{loc}(ℝ)` with weak derivative
`rampDerivFun τ`. -/
theorem memW1InftyLoc_rampFun (tau : ℝ) :
    MemW1InftyLoc (rampFun tau) (rampDerivFun tau) :=
  locallyLipschitz_memW1InftyLoc_of_ae_hasDerivAt (lipschitzWith_rampFun tau).locallyLipschitz
    (ae_hasDerivAt_rampFun tau)

/-- The ramp function `rampFun τ` lies in `W^{1,∞}(ℝ)` with weak derivative `rampDerivFun τ`. -/
theorem memW1Infty_rampFun (tau : ℝ) :
    MemW1Infty (rampFun tau) (rampDerivFun tau) := by
  have hmeas : Measurable (rampDerivFun tau) := by
    have h_eq : rampDerivFun tau =
        fun t ↦ if |t| < tau then (if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0) else 0 :=
      funext fun t ↦ rampDerivFun_def tau t
    rw [h_eq]
    refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_
      measurable_const
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hder_lp : MemLp (rampDerivFun tau) ⊤ (volume : Measure ℝ) :=
    memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]
      exact abs_rampDerivFun_le_one tau t)
  exact ⟨(memW1InftyLoc_rampFun tau).1, memLp_rampFun tau, hder_lp⟩

/-- The `L∞` ramp annihilator `rampLInfty τ` lies in `W^{1,∞}_{loc}(ℝ)` with weak derivative
`rampDerivFun τ`. -/
theorem memW1InftyLoc_rampLInfty (tau : ℝ) :
    MemW1InftyLoc (rampLInfty tau : ℝ → ℝ) (rampDerivFun tau) :=
  (memW1InftyLoc_rampFun tau).congr_ae_left (coeFn_rampLInfty tau).symm

/-- The `L∞` ramp annihilator `rampLInfty τ` lies in `W^{1,∞}(ℝ)` with weak derivative
`rampDerivFun τ`. -/
theorem memW1Infty_rampLInfty (tau : ℝ) :
    MemW1Infty (rampLInfty tau : ℝ → ℝ) (rampDerivFun tau) :=
  (memW1Infty_rampFun tau).congr_ae_left (coeFn_rampLInfty tau).symm

private lemma ae_rampLInfty_nonneg (tau : ℝ) (htau : 0 ≤ tau) :
    ∀ᵐ t ∂volume, 0 ≤ (rampLInfty tau : ℝ → ℝ) t := by
  filter_upwards [coeFn_rampLInfty tau] with t ht
  rw [ht, rampFun_def]; exact le_min (abs_nonneg t) htau

private lemma ae_rampLInfty_ge {c tau : ℝ} (hc : c ≤ tau) :
    ∀ᵐ t ∂volume, c ≤ |t| → c ≤ (rampLInfty tau : ℝ → ℝ) t := by
  filter_upwards [coeFn_rampLInfty tau] with t ht h1
  rw [ht, rampFun_def]; exact le_min h1 hc

/-! ### 2. `C¹` Regularity and Derivative Formula for `\tilde{J}_α` -/

private lemma integrable_lp2_sq {μ : Measure ℝ} (d : Lp ℝ 2 μ) :
    Integrable (fun t ↦ d t ^ 2) μ := by
  refine ((Lp.memLp d).integrable_norm_rpow (by norm_num) (by norm_num)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma ae_bound_memLp_top {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f ⊤ μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ u ∂μ, |f u| ≤ K := by
  have hlt : eLpNorm f ⊤ μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  refine ⟨(eLpNormEssSup f μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with u hu
  have h := ENNReal.toReal_mono hlt hu
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h

private lemma ae_bound_Lp_top (a : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ u ∂volume, |a u| ≤ ‖a‖ := by
  have hlt : eLpNorm (a : ℝ → ℝ) ⊤ (volume : Measure ℝ) ≠ ⊤ := (Lp.eLpNorm_lt_top a).ne
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable a)] at hlt
  filter_upwards [ae_le_eLpNormEssSup (f := (a : ℝ → ℝ)) (μ := (volume : Measure ℝ))] with u hu
  have h := ENNReal.toReal_mono hlt hu
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ← eLpNorm_exponent_top (Lp.aestronglyMeasurable a), ← Lp.norm_def] at h

private lemma memLp_shift_deriv_on_Icc {a a' : ℝ → ℝ}
    (ha : MemW1InftyLoc a a') (tMin tMax m r : ℝ) (ht : tMin ≤ tMax) :
    MemLp (fun t ↦ a' (t - m * r)) ⊤ (volume.restrict (Set.Icc tMin tMax)) := by
  let A := tMin - m * r - 1
  let B := tMax - m * r + 1
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hmaps : Set.MapsTo (· + -(m * r)) (Set.Icc tMin tMax) (Set.Ioo A B) := fun t htm ↦
    ⟨by dsimp only [A]; linarith [htm.1], by dsimp only [B]; linarith [htm.2]⟩
  simpa only [sub_eq_add_neg] using
    (ha.2 A B hAB).comp_add_right_restrict_of_mapsTo hmaps

private lemma aeStronglyMeasurable_shift_on_Icc (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (tMin tMax m r : ℝ) :
    AEStronglyMeasurable (fun t ↦ a (t - m * r)) (volume.restrict (Set.Icc tMin tMax)) := by
  refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
      (measurePreserving_add_right (volume : Measure ℝ) (-(m * r))).quasiMeasurePreserving

/-- `IntegrableOn` verification for the integrand in `\label{eqn:dexpjgen}`. -/
theorem integrableOn_deriv_vpmObj {tMin tMax r : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a') (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    IntegrableOn
      (fun t ↦ (a (t - m * r) * a' (t - m * r)) /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2)
      (Set.Icc tMin tMax) volume := by
  rcases le_or_gt tMin tMax with ht | ht
  · have ha'_lp := memLp_shift_deriv_on_Icc ha tMin tMax m r ht
    obtain ⟨K, _, hK⟩ := ae_bound_memLp_top ha'_lp
    have ha_meas := aeStronglyMeasurable_shift_on_Icc a tMin tMax m r
    have ha_bd : ∀ᵐ t ∂volume.restrict (Set.Icc tMin tMax), |a (t - m * r)| ≤ ‖a‖ := by
      refine ae_restrict_of_ae ?_
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ)
          (-(m * r))).quasiMeasurePreserving.tendsto_ae.eventually (ae_bound_Lp_top a)
    have hmeas : AEStronglyMeasurable
        (fun t ↦ (a (t - m * r) * a' (t - m * r)) /
          (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2)
        (volume.restrict (Set.Icc tMin tMax)) :=
      ((ha_meas.aemeasurable.mul ha'_lp.aestronglyMeasurable.aemeasurable).div
        ((aemeasurable_const.add
          ((aemeasurable_const.mul ha_meas.aemeasurable).pow_const 2)).pow_const
          2)).aestronglyMeasurable
    refine (integrable_lp2_sq d).bdd_mul (c := ‖a‖ * K) hmeas ?_
    filter_upwards [ha_bd, hK] with t hat ha't
    have hden : (1 : ℝ) ≤ (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 := by
      have h1 : 1 ≤ 1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden)]
    calc
      |a (t - m * r) * a' (t - m * r)| / (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 ≤
          |a (t - m * r) * a' (t - m * r)| := div_le_self (abs_nonneg _) hden
      _ = |a (t - m * r)| * |a' (t - m * r)| := abs_mul _ _
      _ ≤ ‖a‖ * K := mul_le_mul hat ha't (abs_nonneg _) (norm_nonneg a)
  · simp [IntegrableOn, Set.Icc_eq_empty_of_lt ht]

private lemma hasDerivAt_phi (c y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (c * x) ^ 2 / (1 + (c * x) ^ 2))
      (2 * c ^ 2 * y / (1 + (c * y) ^ 2) ^ 2) y := by
  have hl : HasDerivAt (fun x : ℝ ↦ c * x) c y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul c
  have h1 : HasDerivAt (fun x : ℝ ↦ (c * x) ^ 2) (2 * c ^ 2 * y) y := by
    refine (hl.pow 2).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (c * x) ^ 2) (2 * c ^ 2 * y) y :=
    h1.const_add 1
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  have hden : 1 + (c * y) ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma lipschitzWith_phi (c : ℝ) :
    LipschitzWith ‖c‖₊ (fun y : ℝ ↦ (c * y) ^ 2 / (1 + (c * y) ^ 2)) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun y ↦ (hasDerivAt_phi c y).differentiableAt) fun y ↦ ?_
  rw [(hasDerivAt_phi c y).deriv, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hden : 0 < (1 + (c * y) ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h2cy : 2 * |c * y| ≤ 1 + (c * y) ^ 2 := by
    have hsq : 0 ≤ (1 - |c * y|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (c * y)]
  have h1le : (1 : ℝ) ≤ 1 + (c * y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  calc
    |2 * c ^ 2 * y| = |c| * (2 * |c * y|) := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul c y]
      ring
    _ ≤ |c| * (1 + (c * y) ^ 2) := mul_le_mul_of_nonneg_left h2cy (abs_nonneg c)
    _ ≤ |c| * (1 + (c * y) ^ 2) ^ 2 := by gcongr; nlinarith

private lemma exists_lipschitzOnWith_of_memW1InftyLoc {a a' : ℝ → ℝ}
    (ha : MemW1InftyLoc a a') {A B : ℝ} (hAB : A < B) :
    ∃ (K : ℝ) (v : ℝ → ℝ), 0 ≤ K ∧ ContinuousOn v (Set.Icc A B) ∧
      (∀ᵐ u ∂volume.restrict (Set.Ioo A B), a u = v u) ∧
      LipschitzOnWith K.toNNReal v (Set.Icc A B) ∧
      (∀ᵐ u ∂volume, u ∈ Ι A B → HasDerivAt v (a' u) u) := by
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo A B, isOpen_Ioo⟩ a a' 1 :=
    ha.1.mono (Ω' := ⟨Set.Ioo A B, isOpen_Ioo⟩) le_top
  have ha'_lp := ha.2 A B hAB
  have ha'_int : IntegrableOn a' (Set.Ioo A B) volume := ha'_lp.integrable le_top
  obtain ⟨K, hK_nonneg, hK⟩ := ae_bound_memLp_top ha'_lp
  obtain ⟨v, hv_cont, hav⟩ := hweak.exists_continuousOn_ae_eq ha'_int
  have hv_lip : LipschitzOnWith K.toNNReal v (Set.Icc A B) := by
    refine LipschitzOnWith.of_dist_le' fun u₁ hu₁ u₂ hu₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← hweak.integral_eq_sub ha'_int hv_cont hav hu₂ hu₁]
    have hK_icc : ∀ᵐ s ∂volume.restrict (Set.Icc A B), |a' s| ≤ K := by
      rwa [← restrict_Ioo_eq_restrict_Icc]
    have hK_uIoc : ∀ᵐ s ∂volume, s ∈ Ι u₂ u₁ → ‖a' s‖ ≤ K := by
      have hsub : Ι u₂ u₁ ⊆ Set.Icc A B := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hu₂ hu₁)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hK_icc] with s hs hsI
      rw [Real.norm_eq_abs]; exact hs (hsub hsI)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hK_uIoc
  exact ⟨K, v, hK_nonneg, hv_cont, hav, hv_lip,
    hweak.ae_hasDerivAt (hv_cont.mono Set.Ioo_subset_Icc_self) hav hAB.le⟩

private lemma vpmObj_integrand_lipschitzOnWith {c K r m₀ A B t : ℝ} (hr : 0 < r)
    (hK_nonneg : 0 ≤ K) {v : ℝ → ℝ} (hv_lip : LipschitzOnWith K.toNNReal v (Set.Icc A B))
    (dt : ℝ) (hshift : ∀ m' ∈ Metric.ball m₀ 1, t - m' * r ∈ Set.Ioo A B) :
    LipschitzOnWith (Real.nnabs (|c| * K * r * dt ^ 2))
      (fun m' ↦ ((c * v (t - m' * r)) ^ 2 / (1 + (c * v (t - m' * r)) ^ 2)) * dt ^ 2)
      (Metric.ball m₀ 1) := by
  refine lipschitzOnWith_iff_dist_le_mul.2 fun m₁ hm₁ m₂ hm₂ ↦ ?_
  have hnn : 0 ≤ |c| * K * r * dt ^ 2 := by positivity
  rw [Real.coe_nnabs, abs_of_nonneg hnn]
  have hΦ := (lipschitzWith_phi c).dist_le_mul (v (t - m₁ * r)) (v (t - m₂ * r))
  have hv_d := hv_lip.dist_le_mul (t - m₁ * r) (Set.Ioo_subset_Icc_self (hshift m₁ hm₁))
    (t - m₂ * r) (Set.Ioo_subset_Icc_self (hshift m₂ hm₂))
  rw [coe_nnNorm, Real.norm_eq_abs] at hΦ
  rw [Real.coe_toNNReal _ hK_nonneg] at hv_d
  calc
    dist (((c * v (t - m₁ * r)) ^ 2 / (1 + (c * v (t - m₁ * r)) ^ 2)) * dt ^ 2)
        (((c * v (t - m₂ * r)) ^ 2 / (1 + (c * v (t - m₂ * r)) ^ 2)) * dt ^ 2) =
        dist ((c * v (t - m₁ * r)) ^ 2 / (1 + (c * v (t - m₁ * r)) ^ 2))
          ((c * v (t - m₂ * r)) ^ 2 / (1 + (c * v (t - m₂ * r)) ^ 2)) * dt ^ 2 := by
      simp only [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg dt)]
    _ ≤ (|c| * dist (v (t - m₁ * r)) (v (t - m₂ * r))) * dt ^ 2 :=
      mul_le_mul_of_nonneg_right hΦ (sq_nonneg _)
    _ ≤ (|c| * (K * dist (t - m₁ * r) (t - m₂ * r))) * dt ^ 2 := by gcongr
    _ = (|c| * K * r * dt ^ 2) * dist m₁ m₂ := by
      rw [Real.dist_eq, Real.dist_eq, show (t - m₁ * r) - (t - m₂ * r) = -(r * (m₁ - m₂)) by ring,
        abs_neg, abs_mul r (m₁ - m₂), abs_of_pos hr]
      ring

private lemma vpmObj_deriv_hasDerivAt_aux {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a') (alpha m₀ : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    HasDerivAt
      (fun m' ↦ ∫ t in tMin..tMax,
        (4 * Real.pi * r * alpha * a (t - m' * r)) ^ 2 /
          (1 + (4 * Real.pi * r * alpha * a (t - m' * r)) ^ 2) * d t ^ 2)
      (-2 * r * (4 * Real.pi * r * alpha) ^ 2 *
        ∫ t in tMin..tMax, (a (t - m₀ * r) * a' (t - m₀ * r)) /
          (1 + (4 * Real.pi * r * alpha * a (t - m₀ * r)) ^ 2) ^ 2 * d t ^ 2)
      m₀ := by
  have ht_lt : tMin < tMax := tMin_lt_tMax_of_data_ne_zero hd
  let c : ℝ := 4 * Real.pi * r * alpha
  let Φ : ℝ → ℝ := fun y ↦ (c * y) ^ 2 / (1 + (c * y) ^ 2)
  let A : ℝ := tMin - (m₀ + 1) * r - 1
  let B : ℝ := tMax - (m₀ - 1) * r + 1
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hshift_mem : ∀ m' ∈ Metric.ball m₀ 1, ∀ t ∈ Set.Icc tMin tMax, t - m' * r ∈ Set.Ioo A B := by
    intro m' hm' t ht
    have hdist : |m' - m₀| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hm'
    exact ⟨by dsimp only [A]; nlinarith [(abs_lt.mp hdist).2, ht.1],
      by dsimp only [B]; nlinarith [(abs_lt.mp hdist).1, ht.2]⟩
  obtain ⟨K, v, hK_nonneg, hv_cont, hav, hv_lip, hv_ae_diff⟩ :=
    exists_lipschitzOnWith_of_memW1InftyLoc ha hAB
  let F : ℝ → ℝ → ℝ := fun m' t ↦ Φ (v (t - m' * r)) * d t ^ 2
  let F' : ℝ → ℝ := fun t ↦
    (-2 * r * c ^ 2 * (v (t - m₀ * r) * a' (t - m₀ * r)) /
      (1 + (c * v (t - m₀ * r)) ^ 2) ^ 2) * d t ^ 2
  have hv_ae_shift : ∀ m' ∈ Metric.ball m₀ 1,
      ∀ᵐ t ∂volume.restrict (Set.Icc tMin tMax), a (t - m' * r) = v (t - m' * r) := by
    intro m' hm'
    have h0 : ∀ᵐ u ∂volume, u ∈ Set.Ioo A B → a u = v u :=
      (ae_restrict_iff' measurableSet_Ioo).mp hav
    have h1 := (measurePreserving_add_right (volume : Measure ℝ)
      (-(m' * r))).quasiMeasurePreserving.tendsto_ae.eventually h0
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with t ht htm
    simpa only [sub_eq_add_neg] using ht (hshift_mem m' hm' t htm)
  have hF_int_eq : ∀ m' ∈ Metric.ball m₀ 1,
      (∫ t in tMin..tMax, (c * a (t - m' * r)) ^ 2 / (1 + (c * a (t - m' * r)) ^ 2) * d t ^ 2) =
        ∫ t in tMin..tMax, F m' t := by
    intro m' hm'
    rw [intervalIntegral.integral_of_le ht_lt.le, intervalIntegral.integral_of_le ht_lt.le,
      restrict_Ioc_eq_restrict_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae_shift m' hm'] with t ht
    simp only [F, Φ, ht]
  have hv_shift_cont : ∀ m' ∈ Metric.ball m₀ 1,
      ContinuousOn (fun t ↦ v (t - m' * r)) (Set.Icc tMin tMax) := fun m' hm' ↦
    hv_cont.comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht ↦ Set.Ioo_subset_Icc_self (hshift_mem m' hm' t ht))
  have hm0_ball : m₀ ∈ Metric.ball m₀ 1 := Metric.mem_ball_self zero_lt_one
  have hIoc_sub : volume.restrict (Ι tMin tMax) ≤ volume.restrict (Set.Icc tMin tMax) :=
    Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl |>.trans_eq
      (by rw [Set.uIcc_of_le ht_lt.le])
  have hΦ_cont : ∀ m' ∈ Metric.ball m₀ 1,
      ContinuousOn (fun t ↦ Φ (v (t - m' * r))) (Set.Icc tMin tMax) := fun m' hm' ↦
    ((continuousOn_const.mul (hv_shift_cont m' hm')).pow 2).div
      (continuousOn_const.add ((continuousOn_const.mul (hv_shift_cont m' hm')).pow 2))
      (fun t _ ↦ by positivity)
  have hF_meas : ∀ᶠ m' in 𝓝 m₀, AEStronglyMeasurable (F m') (volume.restrict (Ι tMin tMax)) := by
    filter_upwards [Metric.ball_mem_nhds m₀ zero_lt_one] with m' hm'
    exact ((((hΦ_cont m' hm').aestronglyMeasurable measurableSet_Icc).aemeasurable.mul
      ((Lp.aestronglyMeasurable d).aemeasurable.pow_const 2)).aestronglyMeasurable).mono_measure
        hIoc_sub
  have hF_int : IntervalIntegrable (F m₀) volume tMin tMax := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_lt.le]
    refine (integrable_lp2_sq d).bdd_mul (c := 1)
      ((hΦ_cont m₀ hm0_ball).aestronglyMeasurable measurableSet_Icc)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hnonneg : 0 ≤ Φ (v (t - m₀ * r)) := by dsimp only [Φ]; positivity
    have hden : 0 < 1 + (c * v (t - m₀ * r)) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_le_one hden]; linarith
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ι tMin tMax)) := by
    have hv_m0 : AEStronglyMeasurable (fun t ↦ v (t - m₀ * r))
        (volume.restrict (Set.Icc tMin tMax)) :=
      (hv_shift_cont m₀ hm0_ball).aestronglyMeasurable measurableSet_Icc
    have ha'_m0 :=
      (memLp_shift_deriv_on_Icc ha tMin tMax m₀ r ht_lt.le).aestronglyMeasurable.aemeasurable
    have h_ratio : AEStronglyMeasurable
        (fun t ↦ (-2 * r * c ^ 2 * (v (t - m₀ * r) * a' (t - m₀ * r)) /
          (1 + (c * v (t - m₀ * r)) ^ 2) ^ 2))
        (volume.restrict (Set.Icc tMin tMax)) :=
      ((aemeasurable_const.mul (hv_m0.aemeasurable.mul ha'_m0)).div
        ((aemeasurable_const.add ((aemeasurable_const.mul hv_m0.aemeasurable).pow_const
          2)).pow_const 2)).aestronglyMeasurable
    exact ((h_ratio.aemeasurable.mul
      ((Lp.aestronglyMeasurable d).aemeasurable.pow_const 2)).aestronglyMeasurable).mono_measure
        hIoc_sub
  have h_lipsch : ∀ᵐ t ∂volume, t ∈ Ι tMin tMax →
      LipschitzOnWith (Real.nnabs (|c| * K * r * d t ^ 2))
        (fun m' ↦ F m' t) (Metric.ball m₀ 1) := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc tMin tMax :=
      (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le ht_lt.le])) ht
    exact vpmObj_integrand_lipschitzOnWith hr hK_nonneg hv_lip (d t)
      (fun m' hm' ↦ hshift_mem m' hm' t ht_icc)
  have bound_integrable :
      IntervalIntegrable (fun t ↦ |c| * K * r * d t ^ 2) volume tMin tMax := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_lt.le]
    exact (integrable_lp2_sq d).const_mul (|c| * K * r)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι tMin tMax → HasDerivAt (fun m' ↦ F m' t) (F' t) m₀ := by
    have h1 := (measurePreserving_add_right (volume : Measure ℝ)
      (-(m₀ * r))).quasiMeasurePreserving.tendsto_ae.eventually hv_ae_diff
    filter_upwards [h1] with t ht htI
    have ht_icc : t ∈ Set.Icc tMin tMax :=
      (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le ht_lt.le])) htI
    have hv_diff : HasDerivAt v (a' (t - m₀ * r)) (t - m₀ * r) := by
      refine ht ?_
      rw [← sub_eq_add_neg, Set.uIoc_of_le hAB.le]
      exact Set.Ioo_subset_Ioc_self (hshift_mem m₀ hm0_ball t ht_icc)
    have hlin : HasDerivAt (fun m' : ℝ ↦ t - m' * r) (-r) m₀ :=
      (((hasDerivAt_id' m₀).mul_const r).const_sub t).congr_deriv (by ring)
    have hcomp := (hasDerivAt_phi c (v (t - m₀ * r))).comp_of_eq m₀
      (hv_diff.comp_of_eq m₀ hlin rfl) rfl
    refine (hcomp.mul_const (d t ^ 2)).congr_deriv ?_
    dsimp only [F']; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds m₀ zero_lt_one) hF_meas hF_int hF'_meas h_lipsch
    bound_integrable h_diff).2
  have hev_int :
      (fun m' ↦ ∫ t in tMin..tMax,
        (c * a (t - m' * r)) ^ 2 / (1 + (c * a (t - m' * r)) ^ 2) * d t ^ 2) =ᶠ[𝓝 m₀]
      fun m' ↦ ∫ t in tMin..tMax, F m' t := by
    filter_upwards [Metric.ball_mem_nhds m₀ zero_lt_one] with m' hm'
    exact hF_int_eq m' hm'
  have hderiv_eq :
      ∫ t in tMin..tMax, F' t =
        -2 * r * c ^ 2 * ∫ t in tMin..tMax, (a (t - m₀ * r) * a' (t - m₀ * r)) /
          (1 + (c * a (t - m₀ * r)) ^ 2) ^ 2 * d t ^ 2 := by
    rw [intervalIntegral.integral_of_le ht_lt.le, intervalIntegral.integral_of_le ht_lt.le,
      restrict_Ioc_eq_restrict_Icc, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae_shift m₀ hm0_ball] with t ht
    dsimp only [F']; rw [ht]; ring
  rw [← hderiv_eq]
  exact hmain.congr_of_eventuallyEq hev_int

/-- Exact derivative formula for `\tilde{J}_α[·; d]` at any `m : ℝ` under `a ∈ W^{1,∞}_{loc}(ℝ)`
(`\label{eqn:dexpjgen}`, repaired with the missing chain-rule factor `r`). -/
theorem hasDerivAt_vpmObj {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a') (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖d‖ ^ 2) *
        ∫ t in tMin..tMax, (a (t - m * r) * a' (t - m * r)) /
          (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2)
      m := by
  have h_aux := vpmObj_deriv_hasDerivAt_aux hr ha alpha m hd
  have heq : (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) =
      fun m' ↦ (1 / (2 * ‖d‖ ^ 2)) *
        ∫ t in tMin..tMax,
          (4 * Real.pi * r * alpha * a (t - m' * r)) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - m' * r)) ^ 2) * d t ^ 2 :=
    funext fun m' ↦ vpmObj_eq_integral hr a alpha m' hd
  rw [heq]
  refine (h_aux.const_mul (1 / (2 * ‖d‖ ^ 2))).congr_deriv ?_
  ring

/-- Continuity of `m ↦ deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m` on `ℝ`. -/
theorem continuous_deriv_vpmObj {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a') (alpha : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    Continuous fun m ↦ deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m := by
  rw [continuous_iff_continuousAt]
  intro m₀
  have ht_lt : tMin < tMax := tMin_lt_tMax_of_data_ne_zero hd
  let c₀ : ℝ := -r * (4 * Real.pi * r * alpha) ^ 2 / ‖d‖ ^ 2
  have hderiv_eq : (fun m ↦ deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m) =
      fun m ↦ c₀ * ∫ t in tMin..tMax, (a (t - m * r) * a' (t - m * r)) /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 :=
    funext fun m ↦ (hasDerivAt_vpmObj hr ha alpha m hd).deriv
  rw [hderiv_eq]
  let A : ℝ := tMin - (m₀ + 1) * r - 1
  let B : ℝ := tMax - (m₀ - 1) * r + 1
  have hAB : A < B := by dsimp only [A, B]; linarith
  have hshift_mem : ∀ m ∈ Metric.ball m₀ 1, ∀ t ∈ Set.Icc tMin tMax, t - m * r ∈ Set.Ioo A B := by
    intro m hm t ht
    have hdist : |m - m₀| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hm
    exact ⟨by dsimp only [A]; nlinarith [(abs_lt.mp hdist).2, ht.1],
      by dsimp only [B]; nlinarith [(abs_lt.mp hdist).1, ht.2]⟩
  let G : ℝ → ℝ := (Set.Ioo A B).indicator
    (fun u ↦ (a u * a' u) / (1 + (4 * Real.pi * r * alpha * a u) ^ 2) ^ 2)
  let D : ℝ → ℝ := (Set.Icc tMin tMax).indicator (fun t ↦ d t ^ 2)
  have hD_int : Integrable D volume :=
    IntegrableOn.integrable_indicator (integrable_lp2_sq d) measurableSet_Icc
  obtain ⟨K, hK_nonneg, hK⟩ := ae_bound_memLp_top (ha.2 A B hAB)
  have hG_meas : AEStronglyMeasurable G volume := by
    have ha'_ind : AEStronglyMeasurable ((Set.Ioo A B).indicator a') volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 (ha.2 A B hAB).aestronglyMeasurable
    have h_eq : G = fun u ↦ (a u * (Set.Ioo A B).indicator a' u) /
        (1 + (4 * Real.pi * r * alpha * a u) ^ 2) ^ 2 := by
      ext u; by_cases hu : u ∈ Set.Ioo A B <;> simp [G, hu]
    rw [h_eq]
    exact (((Lp.aestronglyMeasurable a).aemeasurable.mul ha'_ind.aemeasurable).div
      ((aemeasurable_const.add
        ((aemeasurable_const.mul (Lp.aestronglyMeasurable a).aemeasurable).pow_const
          2)).pow_const 2)).aestronglyMeasurable
  have hG_bd : ∀ᵐ u ∂volume, |G u| ≤ ‖a‖ * K := by
    have h1 : ∀ᵐ u ∂volume, u ∈ Set.Ioo A B → |a' u| ≤ K :=
      (ae_restrict_iff' measurableSet_Ioo).mp hK
    filter_upwards [ae_bound_Lp_top a, h1] with u hau ha'u
    by_cases hu : u ∈ Set.Ioo A B
    · simp only [G, Set.indicator_of_mem hu]
      have hpos : 1 ≤ 1 + (4 * Real.pi * r * alpha * a u) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hden : (1 : ℝ) ≤ (1 + (4 * Real.pi * r * alpha * a u) ^ 2) ^ 2 := by nlinarith
      rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden)]
      calc
        |a u * a' u| / (1 + (4 * Real.pi * r * alpha * a u) ^ 2) ^ 2 ≤ |a u * a' u| :=
          div_le_self (abs_nonneg _) hden
        _ = |a u| * |a' u| := abs_mul _ _
        _ ≤ ‖a‖ * K := mul_le_mul hau (ha'u hu) (abs_nonneg _) (norm_nonneg a)
    · simp only [G, Set.indicator_of_notMem hu, abs_zero]
      exact mul_nonneg (norm_nonneg a) hK_nonneg
  let I : ℝ → ℝ := fun m ↦ ∫ u, G u * D (u + m * r)
  have hI_eq : ∀ m ∈ Metric.ball m₀ 1,
      (∫ t in tMin..tMax, (a (t - m * r) * a' (t - m * r)) /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2) = I m := by
    intro m hm
    rw [intervalIntegral.integral_of_le ht_lt.le, restrict_Ioc_eq_restrict_Icc,
      ← integral_indicator measurableSet_Icc]
    have h_pt : ∀ t, (Set.Icc tMin tMax).indicator
        (fun t ↦ (a (t - m * r) * a' (t - m * r)) /
          (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2) t =
        G (t - m * r) * D t := fun t ↦ by
      by_cases ht : t ∈ Set.Icc tMin tMax
      · simp only [Set.indicator_of_mem ht, D, G, Set.indicator_of_mem (hshift_mem m hm t ht)]
      · simp [ht, D]
    simp_rw [h_pt]
    rw [← integral_add_right_eq_self _ (m * r)]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun u ↦ by simp only [add_sub_cancel_right])
  have hGD_int : ∀ m, Integrable (fun u ↦ G u * D (u + m * r)) volume := fun m ↦ by
    have hDm : Integrable (fun u ↦ D (u + m * r)) volume := by
      simpa only [add_comm] using hD_int.comp_add_right (m * r)
    simpa only [mul_comm] using hDm.bdd_mul hG_meas (hG_bd.mono fun u hu ↦ by
      simpa only [Real.norm_eq_abs] using hu)
  have hI_tend : Filter.Tendsto I (𝓝 m₀) (𝓝 (I m₀)) := by
    have htr : Filter.Tendsto
        (fun m : ℝ ↦ (‖a‖ * K) * ∫ u : ℝ, |D (u - -(m * r)) - D (u - -(m₀ * r))| ∂volume)
        (𝓝 m₀) (𝓝 0) := by
      have h0 := hD_int.tendsto_integral_norm_translate_sub
        (c := fun m : ℝ ↦ -(m * r)) (b := -(m₀ * r))
        (((continuous_id.mul continuous_const).neg).continuousAt.tendsto)
      simpa only [mul_zero, Real.norm_eq_abs] using h0.const_mul (‖a‖ * K)
    rw [Metric.tendsto_nhds] at htr ⊢
    intro eps heps
    filter_upwards [htr eps heps] with m hm
    rw [Real.dist_eq] at hm ⊢
    have hdiff : |I m - I m₀| ≤
        (‖a‖ * K) * ∫ u : ℝ, |D (u - -(m * r)) - D (u - -(m₀ * r))| ∂volume := by
      dsimp only [I]
      rw [← integral_sub (hGD_int m) (hGD_int m₀)]
      have h_sub : (fun u ↦ G u * D (u + m * r) - G u * D (u + m₀ * r)) =
          fun u ↦ G u * (D (u - -(m * r)) - D (u - -(m₀ * r))) := by
        ext u; simp only [sub_neg_eq_add]; ring
      rw [h_sub]
      have hDsub : Integrable (fun u ↦ D (u - -(m * r)) - D (u - -(m₀ * r))) volume :=
        (hD_int.comp_sub_right (-(m * r))).sub (hD_int.comp_sub_right (-(m₀ * r)))
      have hint_sub : Integrable
          (fun u ↦ |G u * (D (u - -(m * r)) - D (u - -(m₀ * r)))|) volume := by
        have h1 : Integrable (fun u ↦ G u * (D (u - -(m * r)) - D (u - -(m₀ * r)))) volume := by
          rw [← h_sub]; exact (hGD_int m).sub (hGD_int m₀)
        exact h1.norm.congr
          (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [Real.norm_eq_abs])
      calc
        |∫ u, G u * (D (u - -(m * r)) - D (u - -(m₀ * r)))| ≤
            ∫ u, |G u * (D (u - -(m * r)) - D (u - -(m₀ * r)))| := by
          rw [← Real.norm_eq_abs]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u ↦ G u * (D (u - -(m * r)) - D (u - -(m₀ * r))))
        _ ≤ ∫ u, (‖a‖ * K) * |D (u - -(m * r)) - D (u - -(m₀ * r))| := by
          refine integral_mono_ae hint_sub
            (by simpa only [Real.norm_eq_abs] using hDsub.norm.const_mul (‖a‖ * K)) ?_
          filter_upwards [hG_bd] with u hu
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
        _ = (‖a‖ * K) * ∫ u, |D (u - -(m * r)) - D (u - -(m₀ * r))| := integral_const_mul _ _
    have hnn : 0 ≤ (‖a‖ * K) * ∫ u : ℝ, |D (u - -(m * r)) - D (u - -(m₀ * r))| ∂volume :=
      mul_nonneg (mul_nonneg (norm_nonneg a) hK_nonneg) (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [sub_zero, abs_of_nonneg hnn] at hm
    exact hdiff.trans_lt hm
  have hev : (fun m ↦ c₀ * ∫ t in tMin..tMax, (a (t - m * r) * a' (t - m * r)) /
        (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2) =ᶠ[𝓝 m₀]
      fun m ↦ c₀ * I m := by
    filter_upwards [Metric.ball_mem_nhds m₀ zero_lt_one] with m hm
    rw [hI_eq m hm]
  refine ((hI_tend.const_mul c₀).congr' hev.symm).trans_eq ?_
  dsimp only
  rw [hI_eq m₀ (Metric.mem_ball_self zero_lt_one)]

/-- Global `C¹` regularity of `m ↦ \tilde{J}_α[m; d]` on `ℝ` (`\label{thm:diffobj}` generalized
from `(mMin, mMax)` to `ℝ` without redundant coercivity hypotheses). -/
theorem contDiff_vpmObj {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a') (alpha : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    ContDiff ℝ 1 (fun m ↦ vpmObj tMin tMax r (multOp a) alpha m d) :=
  contDiff_one_iff_deriv.2 ⟨fun m ↦ (hasDerivAt_vpmObj hr ha alpha m hd).differentiableAt,
    continuous_deriv_vpmObj hr ha alpha hd⟩

/-- `C¹` regularity of `m ↦ \tilde{J}_α[m; d]` on `(mMin, mMax)`. -/
theorem contDiffOn_vpmObj {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a') (alpha : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    (mMin mMax : ℝ) :
    ContDiffOn ℝ 1 (fun m ↦ vpmObj tMin tMax r (multOp a) alpha m d) (Set.Ioo mMin mMax) :=
  (contDiff_vpmObj hr ha alpha hd).contDiffOn

/-- Specialization of `\label{thm:diffobj}` under the full hypotheses of `\label{thm:norminv}`,
combining `C¹` regularity of `\tilde{J}_α[·; d]` on `M = (mMin, mMax)` with uniqueness of the
inner minimizer of `J_α[m, ·; d]`. -/
theorem contDiffOn_vpmObj_of_normInv {tMin tMax r mMin mMax lamMax C alpha : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (ha : MemW1InftyLoc (a : ℝ → ℝ) a')
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    ContDiffOn ℝ 1 (fun m ↦ vpmObj tMin tMax r (multOp a) alpha m d) (Set.Ioo mMin mMax) ∧
      ∀ m ∈ Set.Ioo mMin mMax,
        ∃! w, extObj tMin tMax r (multOp a) alpha m w d =
          vpmObj tMin tMax r (multOp a) alpha m d :=
  ⟨contDiffOn_vpmObj hr ha alpha hd mMin mMax, fun _ hm ↦
    unique_minimizer_extObj hrec hr (Set.Ioo_subset_Icc_self hm) halpha hC ha_bdd hd⟩

/-- Compiling erratum disproof for `\label{eqn:dexpjgen}` (line 653): the source formula omits
the chain-rule factor `r`, which fails even when all hypotheses of Theorem `\ref{thm:diffobj}`
and `0 < mMin` hold (for instance at `tMin = 0`, `tMax = 8`, `r = 2`, `mMin = 1`, `mMax = 3`,
`α = 1`, `a = rampLInfty 10`, `m = 2`, and `d = 1_{[5, 6]}`). -/
theorem dexpjgen_missing_r_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax C alpha m : ℝ)
        (a : Lp ℝ ⊤ (volume : Measure ℝ)) (a' : ℝ → ℝ)
        (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → 0 < lamMax → m ∈ Set.Ioo mMin mMax → 0 < alpha → 0 < C →
        (∀ᵐ t ∂volume, 0 ≤ a t) → (∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) →
        MemW1InftyLoc (a : ℝ → ℝ) a' → d ≠ 0 →
        HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d)
          ((-(4 * Real.pi * r * alpha) ^ 2 / ‖d‖ ^ 2) *
            ∫ t in tMin..tMax, (a (t - m * r) * a' (t - m * r)) /
              (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2)
          m := by
  intro hclaim
  have hμd :
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 8)) (Set.Icc (5 : ℝ) 6) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Icc]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_left)
  let d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 8)) :=
    indicatorConstLp 2 measurableSet_Icc hμd (1 : ℝ)
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
      Real.volume_Icc]
    norm_num
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hd_norm; norm_num at hd_norm
  have hrec : FullRecordCondition 0 8 2 1 3 (1 / 2) := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have h_wrong := hclaim 0 8 2 1 3 (1 / 2) (1 / 2) 1 2
    (rampLInfty 10) (rampDerivFun 10) d hrec (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)
    (ae_rampLInfty_nonneg 10 (by norm_num)) (ae_rampLInfty_ge (tau := 10) (by norm_num))
    (memW1InftyLoc_rampLInfty 10) hd_ne
  have h_right := hasDerivAt_vpmObj (tMin := 0) (tMax := 8) (r := 2) (by norm_num)
    (memW1InftyLoc_rampLInfty 10) 1 2 hd_ne
  have hderiv_eq := h_right.unique h_wrong
  let I : ℝ := ∫ t in (0 : ℝ)..8,
    ((rampLInfty 10 : ℝ → ℝ) (t - 2 * 2) * rampDerivFun 10 (t - 2 * 2)) /
      (1 + (4 * Real.pi * 2 * 1 * (rampLInfty 10 : ℝ → ℝ) (t - 2 * 2)) ^ 2) ^ 2 * d t ^ 2
  have hI_pos : 0 < I := by
    let c_lb : ℝ := (1 : ℝ) / (1 + (16 * Real.pi) ^ 2) ^ 2
    let g : ℝ → ℝ := (Set.Icc (5 : ℝ) 6).indicator (fun _ ↦ c_lb)
    have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 8) volume :=
      (integrableOn_const (by simp [Real.volume_Icc] :
        (volume : Measure ℝ) (Set.Icc (0 : ℝ) 8) ≠ ∞)).indicator measurableSet_Icc
    have hg_val : ∫ t in Set.Icc (0 : ℝ) 8, g t = c_lb := by
      rw [setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
        setIntegral_const, measureReal_def, Real.volume_Icc]
      norm_num [c_lb]
    have hint_f := integrableOn_deriv_vpmObj (r := 2) (memW1InftyLoc_rampLInfty 10) 1 2 d
    have hae_shift :
        ∀ᵐ t ∂volume, (rampLInfty 10 : ℝ → ℝ) (t - 2 * 2) = rampFun 10 (t - 2 * 2) := by
      simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ)
        (-(2 * (2 : ℝ)))).quasiMeasurePreserving.tendsto_ae.eventually (coeFn_rampLInfty 10)
    have hae_le : g ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 8)]
        fun t ↦ ((rampLInfty 10 : ℝ → ℝ) (t - 2 * 2) * rampDerivFun 10 (t - 2 * 2)) /
          (1 + (4 * Real.pi * 2 * 1 * (rampLInfty 10 : ℝ → ℝ) (t - 2 * 2)) ^ 2) ^ 2 * d t ^ 2 := by
      filter_upwards [ae_restrict_of_ae hae_shift,
        indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμd) (c := (1 : ℝ))]
        with t ha_eq hd_eq
      rw [ha_eq, hd_eq]
      by_cases ht : t ∈ Set.Icc (5 : ℝ) 6
      · have hpos : 0 < t - 2 * 2 := by linarith [ht.1]
        have hle2 : t - 2 * 2 ≤ 2 := by linarith [ht.2]
        have hlt10 : |t - 2 * 2| < 10 := by rw [abs_of_pos hpos]; linarith
        have har : rampFun 10 (t - 2 * 2) = t - 2 * 2 := by
          rw [rampFun_def, abs_of_pos hpos, min_eq_left (by linarith)]
        have had : rampDerivFun 10 (t - 2 * 2) = 1 := by
          rw [rampDerivFun_def]
          simp only [hlt10, hpos, not_lt.mpr hpos.le, ↓reduceIte]
        rw [har, had, Set.indicator_of_mem ht]
        simp only [g, Set.indicator_of_mem ht, mul_one, one_pow, c_lb]
        have hmul : 4 * Real.pi * 2 * (t - 2 * 2) ≤ 16 * Real.pi := by nlinarith [Real.pi_pos]
        have hden_pos : 0 < (1 + (4 * Real.pi * 2 * (t - 2 * 2)) ^ 2) ^ 2 := by positivity
        have hden_le : (1 + (4 * Real.pi * 2 * (t - 2 * 2)) ^ 2) ^ 2 ≤
            (1 + (16 * Real.pi) ^ 2) ^ 2 := by
          have h0 : 0 ≤ 4 * Real.pi * 2 * (t - 2 * 2) := by positivity
          gcongr
        exact (one_div_le_one_div_of_le hden_pos hden_le).trans
          (div_le_div_of_nonneg_right (by linarith [ht.1]) hden_pos.le)
      · simp [g, ht]
    have hI_eq : I = ∫ t in Set.Icc (0 : ℝ) 8,
        ((rampLInfty 10 : ℝ → ℝ) (t - 2 * 2) * rampDerivFun 10 (t - 2 * 2)) /
          (1 + (4 * Real.pi * 2 * 1 * (rampLInfty 10 : ℝ → ℝ) (t - 2 * 2)) ^ 2) ^ 2 * d t ^ 2 := by
      dsimp only [I]
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    rw [hI_eq]
    have hc_pos : 0 < c_lb := by dsimp only [c_lb]; positivity
    exact hc_pos.trans_le (hg_val.symm.trans_le (integral_mono_ae hg_int hint_f hae_le))
  have h_pos_c : 0 < (4 * Real.pi * 2 * 1) ^ 2 := by positivity
  rw [hd_norm] at hderiv_eq
  change -2 * (4 * Real.pi * 2 * 1) ^ 2 / 1 ^ 2 * I =
      -(4 * Real.pi * 2 * 1) ^ 2 / 1 ^ 2 * I at hderiv_eq
  nlinarith

/-! ### 3. Noise-Free Explicit Formulas -/

private lemma noiseFree_data_norm_and_ne_zero
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) :
    ‖d‖ = (4 * Real.pi * r)⁻¹ * ‖wStar‖ ∧ d ≠ 0 := by
  have hnorm : ‖d‖ = (4 * Real.pi * r)⁻¹ * ‖wStar‖ := by
    rw [hd, ← restrictedForwardOp_apply tMin tMax r lam mStar ⟨wStar, hwStar⟩]
    exact norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hmStar ⟨wStar, hwStar⟩
  have hd_pos : 0 < ‖d‖ := by
    rw [hnorm]
    exact mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hwStar_ne)
  exact ⟨hnorm, norm_pos_iff.mp hd_pos⟩

private lemma noiseFree_integral_eq
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (m : ℝ) (g : ℝ → ℝ) :
    (∫ t in tMin..tMax, g (t - m * r) * d t ^ 2) =
      (4 * Real.pi * r)⁻¹ ^ 2 * ∫ u : ℝ, g (u - (m - mStar) * r) * wStar u ^ 2 := by
  have ⟨_, hd_ne⟩ := noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd
  have ht_lt : tMin < tMax := tMin_lt_tMax_of_data_ne_zero hd_ne
  rw [intervalIntegral.integral_of_le ht_lt.le, ← integral_Icc_eq_integral_Ioc]
  have hd_ae : ∀ᵐ t ∂volume.restrict (Set.Icc tMin tMax),
      g (t - m * r) * d t ^ 2 =
        (4 * Real.pi * r)⁻¹ ^ 2 * (g (t - m * r) * wStar (t - mStar * r) ^ 2) := by
    have hfw := coeFn_forwardOp tMin tMax r mStar wStar
    rw [← hd] at hfw
    filter_upwards [hfw] with t ht
    rw [ht]; ring
  rw [integral_congr_ae hd_ae, integral_const_mul, ← integral_indicator measurableSet_Icc,
    ← integral_add_right_eq_self _ (mStar * r)]
  congr 1
  refine integral_congr_ae ?_
  have hsub := Icc_neg_lam_subset_shift_of_fullRecordCondition hrec hr.le hlam hmStar
  rw [mem_waveletSuppSubmodule_iff] at hwStar
  filter_upwards [hwStar] with u hu
  by_cases hshift : u + mStar * r ∈ Set.Icc tMin tMax
  · simp only [Set.indicator_of_mem hshift, add_sub_cancel_right,
      show u + mStar * r - m * r = u - (m - mStar) * r by ring]
  · have hnot : u ∉ Set.Icc (-lam) lam := fun hm ↦
      hshift ⟨by linarith [(hsub hm).1], by linarith [(hsub hm).2]⟩
    simp [Set.indicator_of_notMem hshift, hu hnot]

private lemma noiseFree_scaled_integral_eq
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (m c : ℝ) (g : ℝ → ℝ) :
    (1 / (2 * ‖d‖ ^ 2)) * (∫ t in tMin..tMax, (c * g (t - m * r)) * d t ^ 2) =
      (c / (2 * ‖wStar‖ ^ 2)) * ∫ u : ℝ, g (u - (m - mStar) * r) * wStar u ^ 2 := by
  obtain ⟨hnorm, _⟩ := noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd
  have hint := noiseFree_integral_eq hrec hr hlam hmStar hwStar hwStar_ne hd m (fun x ↦ c * g x)
  have hsplit : (∫ u : ℝ, (c * g (u - (m - mStar) * r)) * wStar u ^ 2) =
      c * ∫ u : ℝ, g (u - (m - mStar) * r) * wStar u ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    ring
  rw [hint, hsplit, hnorm]
  have hpi : 4 * Real.pi * r ≠ 0 := by positivity
  have hw_ne : ‖wStar‖ ≠ 0 := norm_ne_zero_iff.mpr hwStar_ne
  field_simp [hpi, hw_ne]

private lemma integral_mul_sq_waveletSupp_eq_intervalIntegral {lam : ℝ} (hlam : 0 < lam)
    {wStar : Lp ℝ 2 (volume : Measure ℝ)} (hwStar : wStar ∈ waveletSuppSubmodule lam)
    (f : ℝ → ℝ) :
    ∫ u : ℝ, f u * wStar u ^ 2 = ∫ u in (-lam)..lam, f u * wStar u ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  rw [mem_waveletSuppSubmodule_iff] at hwStar
  filter_upwards [hwStar] with u hu
  by_cases hmem : u ∈ Set.Icc (-lam) lam
  · simp [hmem]
  · simp [hmem, hu hmem]

/-- Noise-free formula for `e[m, w_α[m; d]; d]` on `ℝ` (`\label{eqn:residnorm}`, repaired with
the missing `(4πr)⁴` factor and guarded by `w_* ≠ 0`). -/
theorem relError_normalSol_noiseFree_eq {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha m : ℝ) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d =
      ((4 * Real.pi * r) ^ 4 * alpha ^ 4 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t : ℝ,
          a (t - (m - mStar) * r) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2 := by
  obtain ⟨_, hd_ne⟩ := noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd
  rw [relError_normalSol_eq hr a alpha m hd_ne]
  have hsc := noiseFree_scaled_integral_eq hrec hr hlam hmStar hwStar hwStar_ne hd m
    ((4 * Real.pi * r) ^ 4 * alpha ^ 4)
    (fun x ↦ a x ^ 4 / (1 + (4 * Real.pi * r * alpha * a x) ^ 2) ^ 2)
  exact (congrArg ((1 / (2 * ‖d‖ ^ 2)) * ·)
    (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ by ring))).trans hsc

/-- Interval-integral form of `relError_normalSol_noiseFree_eq` over `(-λ)..λ`. -/
theorem relError_normalSol_noiseFree_eq_intervalIntegral
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha m : ℝ) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d =
      ((4 * Real.pi * r) ^ 4 * alpha ^ 4 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t in (-lam)..lam,
          a (t - (m - mStar) * r) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2 := by
  rw [relError_normalSol_noiseFree_eq hrec hr hlam hmStar hwStar hwStar_ne hd alpha m,
    integral_mul_sq_waveletSupp_eq_intervalIntegral hlam.1 hwStar]

/-- Noise-free formula for `g[w_α[m; d]; d]` on `ℝ`. -/
theorem extPenalty_normalSol_noiseFree_eq {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha m : ℝ) :
    extPenalty (multOp a) (normalSol tMin tMax r a alpha m d) d =
      ((4 * Real.pi * r) ^ 2 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t : ℝ,
          a (t - (m - mStar) * r) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2 := by
  obtain ⟨_, hd_ne⟩ := noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd
  rw [extPenalty_normalSol_eq hr a alpha m hd_ne]
  have hsc := noiseFree_scaled_integral_eq hrec hr hlam hmStar hwStar hwStar_ne hd m
    ((4 * Real.pi * r) ^ 2) (fun x ↦ a x ^ 2 / (1 + (4 * Real.pi * r * alpha * a x) ^ 2) ^ 2)
  exact (congrArg ((1 / (2 * ‖d‖ ^ 2)) * ·)
    (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ by ring))).trans hsc

/-- Interval-integral form of `extPenalty_normalSol_noiseFree_eq` over `(-λ)..λ`. -/
theorem extPenalty_normalSol_noiseFree_eq_intervalIntegral
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha m : ℝ) :
    extPenalty (multOp a) (normalSol tMin tMax r a alpha m d) d =
      ((4 * Real.pi * r) ^ 2 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t in (-lam)..lam,
          a (t - (m - mStar) * r) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2 := by
  rw [extPenalty_normalSol_noiseFree_eq hrec hr hlam hmStar hwStar hwStar_ne hd alpha m,
    integral_mul_sq_waveletSupp_eq_intervalIntegral hlam.1 hwStar]

/-- Noise-free formula for `\tilde{J}_α[m; d]` on `ℝ`. -/
theorem vpmObj_noiseFree_eq {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha m : ℝ) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      ((4 * Real.pi * r * alpha) ^ 2 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t : ℝ,
          a (t - (m - mStar) * r) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) * wStar t ^ 2 := by
  obtain ⟨_, hd_ne⟩ := noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd
  rw [vpmObj_eq_integral hr a alpha m hd_ne]
  have hsc := noiseFree_scaled_integral_eq hrec hr hlam hmStar hwStar hwStar_ne hd m
    ((4 * Real.pi * r * alpha) ^ 2) (fun x ↦ a x ^ 2 / (1 + (4 * Real.pi * r * alpha * a x) ^ 2))
  exact (congrArg ((1 / (2 * ‖d‖ ^ 2)) * ·)
    (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ by ring))).trans hsc

/-- Interval-integral form of `vpmObj_noiseFree_eq` over `(-λ)..λ`. -/
theorem vpmObj_noiseFree_eq_intervalIntegral {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha m : ℝ) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      ((4 * Real.pi * r * alpha) ^ 2 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t in (-lam)..lam,
          a (t - (m - mStar) * r) ^ 2 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) * wStar t ^ 2 := by
  rw [vpmObj_noiseFree_eq hrec hr hlam hmStar hwStar hwStar_ne hd alpha m,
    integral_mul_sq_waveletSupp_eq_intervalIntegral hlam.1 hwStar]

/-- Noise-free derivative formula for `\tilde{J}_α[·; d]` on `ℝ` (`\label{eqn:dexpjnonoise}`,
generalized from `W^{1,∞}(ℝ)` to `W^{1,∞}_{loc}(ℝ)`). -/
theorem hasDerivAt_vpmObj_noiseFree {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (ha : MemW1InftyLoc (a : ℝ → ℝ) a')
    (alpha m : ℝ) :
    HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ t : ℝ,
          (a (t - (m - mStar) * r) * a' (t - (m - mStar) * r)) /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2)
      m := by
  obtain ⟨hnorm, hd_ne⟩ := noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd
  have hder := hasDerivAt_vpmObj hr ha alpha m hd_ne
  have hint := noiseFree_integral_eq hrec hr hlam hmStar hwStar hwStar_ne hd m
    (fun x ↦ (a x * a' x) / (1 + (4 * Real.pi * r * alpha * a x) ^ 2) ^ 2)
  refine hder.congr_deriv ?_
  rw [hint, hnorm]
  have hpi : 4 * Real.pi * r ≠ 0 := by positivity
  have hw_ne : ‖wStar‖ ≠ 0 := norm_ne_zero_iff.mpr hwStar_ne
  field_simp [hpi, hw_ne]

/-- Interval-integral form of `hasDerivAt_vpmObj_noiseFree` over `(-λ)..λ`. -/
theorem hasDerivAt_vpmObj_noiseFree_intervalIntegral
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (ha : MemW1InftyLoc (a : ℝ → ℝ) a')
    (alpha m : ℝ) :
    HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ t in (-lam)..lam,
          (a (t - (m - mStar) * r) * a' (t - (m - mStar) * r)) /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2)
      m := by
  simpa only [integral_mul_sq_waveletSupp_eq_intervalIntegral hlam.1 hwStar] using
    hasDerivAt_vpmObj_noiseFree hrec hr hlam hmStar hwStar hwStar_ne hd ha alpha m

/-- Noise-free derivative formula under `a ∈ W^{1,∞}(ℝ)` as stated in `\label{thm:epjnonoise}`. -/
theorem hasDerivAt_vpmObj_noiseFree_of_memW1Infty
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {a' : ℝ → ℝ} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (ha : MemW1Infty (a : ℝ → ℝ) a')
    (alpha m : ℝ) :
    HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ t : ℝ,
          (a (t - (m - mStar) * r) * a' (t - (m - mStar) * r)) /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2)
      m :=
  hasDerivAt_vpmObj_noiseFree hrec hr hlam hmStar hwStar hwStar_ne hd ha.memW1InftyLoc alpha m

/-- Compiling erratum disproof for `\label{eqn:residnorm}` (line 671): omitting the factor
`(4πr)⁴` produces a false equality even when all hypotheses of `\label{thm:epjnonoise}` hold. -/
theorem residnorm_missing_four_pi_r_pow_four_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax lam mStar C alpha m : ℝ)
        (a : Lp ℝ ⊤ (volume : Measure ℝ)) (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → lam ∈ Set.Ioc 0 lamMax → mStar ∈ Set.Ioo mMin mMax →
        m ∈ Set.Ioo mMin mMax → 0 < alpha → 0 < C →
        (∀ᵐ t ∂volume, 0 ≤ a t) → (∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) →
        wStar ∈ waveletSuppSubmodule lam → wStar ≠ 0 →
        d = forwardOp tMin tMax r mStar wStar →
        relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d =
          (alpha ^ 4 / (2 * ‖wStar‖ ^ 2)) *
            ∫ t : ℝ,
              a (t - (m - mStar) * r) ^ 4 /
                (1 + (4 * Real.pi * r) ^ 2 * alpha ^ 2 *
                  a (t - (m - mStar) * r) ^ 2) ^ 2 * wStar t ^ 2 := by
  intro hclaim
  have hμw : (volume : Measure ℝ) (Set.Icc (2⁻¹ : ℝ) 1) ≠ ∞ := by simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  have hw_norm : ‖wStar‖ = (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hw_ne : wStar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hw_norm
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) _).ne hw_norm
  have hw_mem : wStar ∈ waveletSuppSubmodule 1 :=
    mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμw
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) 1
  have hrec : FullRecordCondition (-2) 6 1 1 5 1 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have ha_nonneg := ae_rampLInfty_nonneg 1 zero_le_one
  have ha_bdd := ae_rampLInfty_ge (tau := 1) le_rfl
  let d := forwardOp (-2) 6 1 2 wStar
  have h_wrong := hclaim (-2) 6 1 1 5 1 1 2 1 1 2 (rampLInfty 1) wStar d hrec (by norm_num)
    (by norm_num) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) ha_nonneg ha_bdd hw_mem hw_ne rfl
  have h_right := relError_normalSol_noiseFree_eq (a := rampLInfty 1) (mStar := 2) hrec
    (by norm_num) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl 1 2
  let f : ℝ → ℝ := fun t ↦
    (rampLInfty 1 : ℝ → ℝ) t ^ 4 / (1 + (4 * Real.pi * (rampLInfty 1 : ℝ → ℝ) t) ^ 2) ^ 2 *
      wStar t ^ 2
  let I : ℝ := ∫ t : ℝ, f t
  have heqL : (∫ t : ℝ,
      (rampLInfty 1 : ℝ → ℝ) (t - (2 - 2) * 1) ^ 4 /
        (1 + (4 * Real.pi * 1 * 1 * (rampLInfty 1 : ℝ → ℝ) (t - (2 - 2) * 1)) ^ 2) ^ 2 *
        wStar t ^ 2) = I :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp only [f, sub_self, sub_zero, mul_one])
  have heqR : (∫ t : ℝ,
      (rampLInfty 1 : ℝ → ℝ) (t - (2 - 2) * 1) ^ 4 /
        (1 + (4 * Real.pi * 1) ^ 2 * 1 ^ 2 *
          (rampLInfty 1 : ℝ → ℝ) (t - (2 - 2) * 1) ^ 2) ^ 2 * wStar t ^ 2) = I :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp only [f, sub_self, sub_zero, mul_one, one_pow]; ring)
  have hI_pos : 0 < I := by
    let c_lb : ℝ := (2⁻¹ : ℝ) ^ 4 / (1 + (4 * Real.pi) ^ 2) ^ 2
    let g : ℝ → ℝ := (Set.Icc (2⁻¹ : ℝ) 1).indicator (fun _ ↦ c_lb)
    have hg_int : Integrable g volume :=
      (integrableOn_const (by simp [Real.volume_Icc] :
        (volume : Measure ℝ) (Set.Icc (2⁻¹ : ℝ) 1) ≠ ∞)).integrable_indicator measurableSet_Icc
    have hg_val : ∫ t : ℝ, g t = 2⁻¹ * c_lb := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc]
      norm_num [c_lb]
    have ha_m := (Lp.aestronglyMeasurable (rampLInfty 1)).aemeasurable
    have hint_I : Integrable f volume := by
      refine (integrable_lp2_sq wStar).bdd_mul (c := ‖rampLInfty 1‖ ^ 4)
        (((ha_m.pow_const 4).div ((aemeasurable_const.add
          ((aemeasurable_const.mul ha_m).pow_const 2)).pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_bound_Lp_top (rampLInfty 1)] with t ht
      have h1 : 1 ≤ 1 + (4 * Real.pi * (rampLInfty 1 : ℝ → ℝ) t) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hden : 1 ≤ (1 + (4 * Real.pi * (rampLInfty 1 : ℝ → ℝ) t) ^ 2) ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden), abs_pow]
      exact (div_le_self (by positivity) hden).trans (by gcongr)
    have hae_le : g ≤ᵐ[volume] f := by
      filter_upwards [coeFn_rampLInfty 1,
        indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμw) (c := (1 : ℝ))]
        with t ha_eq hw_eq
      dsimp only [f]; rw [ha_eq, hw_eq]
      by_cases ht : t ∈ Set.Icc (2⁻¹ : ℝ) 1
      · have ht0 : 0 ≤ t := by linarith [ht.1]
        have har : rampFun 1 t = t := by
          rw [rampFun_def, abs_of_pos (by linarith [ht.1]), min_eq_left ht.2]
        rw [har, Set.indicator_of_mem ht]
        simp only [g, Set.indicator_of_mem ht, one_pow, mul_one, c_lb]
        have hmul : 4 * Real.pi * t ≤ 4 * Real.pi := mul_le_of_le_one_right (by positivity) ht.2
        have hden_pos : 0 < (1 + (4 * Real.pi * t) ^ 2) ^ 2 := by positivity
        have hden_le : (1 + (4 * Real.pi * t) ^ 2) ^ 2 ≤ (1 + (4 * Real.pi) ^ 2) ^ 2 := by
          have h0 : 0 ≤ 4 * Real.pi * t := by positivity
          gcongr
        exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans
          (div_le_div_of_nonneg_right (by gcongr; exact ht.1) hden_pos.le)
      · simp only [g, Set.indicator_of_notMem ht, zero_pow two_ne_zero, mul_zero, le_refl]
    have hc_pos : 0 < 2⁻¹ * c_lb := by dsimp only [c_lb]; positivity
    exact hc_pos.trans_le (hg_val.symm.trans_le (integral_mono_ae hg_int hint_I hae_le))
  have hrel := h_right.symm.trans h_wrong
  rw [heqL, heqR] at hrel
  have h4pi : (8 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have hsq : (64 : ℝ) ≤ (4 * Real.pi) ^ 2 := by nlinarith
  have hpi_gt : (1 : ℝ) < (4 * Real.pi) ^ 4 := by nlinarith
  have h1 : (4 * Real.pi) ^ 4 / (2 * ‖wStar‖ ^ 2) * I =
      1 / (2 * ‖wStar‖ ^ 2) * I := by simpa only [mul_one, one_pow] using hrel
  have hw_den : 2 * ‖wStar‖ ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
  have h2 : (4 * Real.pi) ^ 4 = 1 :=
    (div_left_inj₀ hw_den).1 (mul_right_cancel₀ hI_pos.ne' h1)
  linarith

/-! ### 4. High-`α` Limit -/

/-- Asymptotic high-`α` limit `lim_{α → ∞} e[m, w_α[m; d]; d] = 1 / 2` for any `r > 0`, `d ≠ 0`,
and `a ≠ 0` almost everywhere (`\label{eqn:elimit}`, normalized). -/
theorem tendsto_relError_normalSol_atTop {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} (ha_nz : ∀ᵐ u ∂volume, a u ≠ 0) (m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    Filter.Tendsto
      (fun alpha ↦ relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht_lt : tMin < tMax := tMin_lt_tMax_of_data_ne_zero hd
  have heq :
      (fun alpha ↦ relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d) =
        fun alpha ↦ (1 / (2 * ‖d‖ ^ 2)) *
          ∫ t in tMin..tMax,
            (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
              (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2 :=
    funext fun alpha ↦ relError_normalSol_eq hr a alpha m hd
  rw [heq]
  have hint_lim : Filter.Tendsto
      (fun alpha : ℝ ↦ ∫ t in tMin..tMax,
        (4 * Real.pi * r * alpha * a (t - m * r)) ^ 4 /
          (1 + (4 * Real.pi * r * alpha * a (t - m * r)) ^ 2) ^ 2 * d t ^ 2)
      Filter.atTop (𝓝 (∫ t in tMin..tMax, d t ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t ↦ d t ^ 2)
      (Filter.Eventually.of_forall fun alpha ↦ ?_)
      (Filter.Eventually.of_forall fun alpha ↦ Filter.Eventually.of_forall fun t _ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_lt.le).2 (integrable_lp2_sq d))
      ?_
    · have hsub : Ι tMin tMax ⊆ Set.Icc tMin tMax :=
        Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le ht_lt.le])
      exact ((integrableOn_relError_normalSol tMin tMax r a alpha m d).mono_set
        hsub).integrable.aestronglyMeasurable
    · let y := 4 * Real.pi * r * alpha * a (t - m * r)
      have hnonneg : 0 ≤ y ^ 4 / (1 + y ^ 2) ^ 2 * d t ^ 2 := by positivity
      have hden : 0 < (1 + y ^ 2) ^ 2 := by positivity
      have hfrac : y ^ 4 / (1 + y ^ 2) ^ 2 ≤ 1 := by
        rw [div_le_one hden]; nlinarith [sq_nonneg y]
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact mul_le_of_le_one_left (sq_nonneg _) hfrac
    · have ha_shift : ∀ᵐ t ∂volume, a (t - m * r) ≠ 0 := by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure ℝ)
            (-(m * r))).quasiMeasurePreserving.tendsto_ae.eventually ha_nz
      filter_upwards [ha_shift] with t hat _
      let k := 4 * Real.pi * r * a (t - m * r)
      have hk : k ≠ 0 := by dsimp only [k]; positivity
      have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
      have hsq_atTop : Filter.Tendsto (fun alpha : ℝ ↦ alpha ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.2 fun b ↦
          (Filter.eventually_ge_atTop (max 1 b)).mono fun x hx ↦
            (le_max_right 1 b).trans (by nlinarith [le_max_left 1 b])
      have hdiv_tend : Filter.Tendsto (fun alpha : ℝ ↦ (k ^ 2 * alpha ^ 2)⁻¹)
          Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hsq_atTop.const_mul_atTop hk2_pos)
      have hrat_tend : Filter.Tendsto
          (fun alpha : ℝ ↦ (1 / (1 + (k ^ 2 * alpha ^ 2)⁻¹)) ^ 2 * d t ^ 2)
          Filter.atTop (𝓝 ((1 / (1 + 0)) ^ 2 * d t ^ 2)) :=
        ((tendsto_const_nhds.div (tendsto_const_nhds.add hdiv_tend) (by norm_num)).pow 2).mul_const
          (d t ^ 2)
      rw [show (1 / (1 + (0 : ℝ))) ^ 2 * d t ^ 2 = d t ^ 2 by ring] at hrat_tend
      refine hrat_tend.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with alpha halpha
      have hden' : 1 + (k * alpha) ^ 2 ≠ 0 := by positivity
      have hka : k ^ 2 * alpha ^ 2 ≠ 0 := (mul_pos hk2_pos (sq_pos_of_pos halpha)).ne'
      have hfrac_eq : (k * alpha) ^ 4 / (1 + (k * alpha) ^ 2) ^ 2 =
          (1 / (1 + (k ^ 2 * alpha ^ 2)⁻¹)) ^ 2 := by
        field_simp [hden', hka]; ring
      rw [show 4 * Real.pi * r * alpha * a (t - m * r) = k * alpha by dsimp only [k]; ring,
        hfrac_eq]
  have hd_int : ∫ t in tMin..tMax, d t ^ 2 = ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht_lt.le, ← integral_Icc_eq_integral_Ioc,
      ← Lp.integral_norm_sq_eq_norm_sq d]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  have hnorm_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hlim_eq : (1 / (2 * ‖d‖ ^ 2)) * ∫ t in tMin..tMax, d t ^ 2 = 1 / 2 := by
    rw [hd_int]; field_simp [hnorm_ne]
  exact hlim_eq ▸ hint_lim.const_mul (1 / (2 * ‖d‖ ^ 2))

/-- Specialization of `tendsto_relError_normalSol_atTop` to the ramp annihilator `rampLInfty τ`
for any `τ > 0`. -/
theorem tendsto_relError_normalSol_ramp_atTop {tMin tMax r tau : ℝ} (hr : 0 < r)
    (htau : 0 < tau) (m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    Filter.Tendsto
      (fun alpha ↦ relError tMin tMax r m (normalSol tMin tMax r (rampLInfty tau) alpha m d) d)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have ha_nz : ∀ᵐ u ∂volume, (rampLInfty tau : ℝ → ℝ) u ≠ 0 := by
    have hu0 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by
      rw [ae_iff]
      exact measure_mono_null (t := {(0 : ℝ)}) (fun _ h ↦ not_not.mp h) (measure_singleton 0)
    filter_upwards [coeFn_rampLInfty tau, hu0] with u hu hne
    rw [hu, rampFun_def]
    exact (lt_min (abs_pos.mpr hne) htau).ne'
  exact tendsto_relError_normalSol_atTop hr ha_nz m hd

/-- Specialization of `tendsto_relError_normalSol_atTop` to noise-free data `d = F[m_*] w_*` with
`w_* ≠ 0` and `a ≠ 0` a.e. -/
theorem tendsto_relError_normalSol_noiseFree_atTop
    {tMin tMax r mMin mMax lamMax lam mStar : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (ha_nz : ∀ᵐ u ∂volume, a u ≠ 0) (m : ℝ) :
    Filter.Tendsto
      (fun alpha ↦ relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_relError_normalSol_atTop hr ha_nz m
    (noiseFree_data_norm_and_ne_zero hrec hr hlam hmStar hwStar hwStar_ne hd).2

/-- Compiling erratum disproof for `\label{eqn:elimit}` (lines 853–857): `e[m, w_α[m; d]; d]` is
normalized by `‖d‖²`, so it converges to `1 / 2` rather than `(1 / 2) * ‖d‖²` whenever
`‖d‖ ≠ 1`. -/
theorem elimit_unnormalized_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax lam mStar m : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ)),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → lam ∈ Set.Ioc 0 lamMax → mStar ∈ Set.Ioo mMin mMax →
        m ∈ Set.Ioo mMin mMax →
        wStar ∈ waveletSuppSubmodule lam → wStar ≠ 0 →
        let tau := tauCutoff tMin tMax r mMin mMax
        Filter.Tendsto
          (fun alpha ↦ relError tMin tMax r m
            (normalSol tMin tMax r (rampLInfty tau) alpha m
              (forwardOp tMin tMax r mStar wStar))
            (forwardOp tMin tMax r mStar wStar))
          Filter.atTop (𝓝 ((1 / 2 : ℝ) * ‖forwardOp tMin tMax r mStar wStar‖ ^ 2)) := by
  intro hclaim
  have hμw : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  have hw_norm : ‖wStar‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hw_ne : wStar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hw_mem : wStar ∈ waveletSuppSubmodule 1 :=
    mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμw
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) 1
  have hrec : FullRecordCondition (-2) 6 1 1 5 1 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  let d := forwardOp (-2) 6 1 2 wStar
  obtain ⟨hd_norm, hd_ne⟩ := noiseFree_data_norm_and_ne_zero (mStar := 2) hrec (by norm_num)
    ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl
  have h_wrong := hclaim (-2) 6 1 1 5 1 1 2 2 wStar hrec (by norm_num) (by norm_num)
    ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw_mem hw_ne
  have htau_pos : 0 < tauCutoff (-2) 6 1 1 5 := by rw [tauCutoff_def]; norm_num
  have h_right := tendsto_relError_normalSol_ramp_atTop (tMin := -2) (tMax := 6) (r := 1)
    (tau := tauCutoff (-2) 6 1 1 5) (by norm_num) htau_pos 2 hd_ne
  have hlim_eq := tendsto_nhds_unique h_right h_wrong
  rw [hd_norm, hw_norm] at hlim_eq
  have h4pi : (8 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have hsq : (4 * Real.pi * 1)⁻¹ ^ 2 < 1 := by
    rw [mul_one, inv_pow, inv_lt_one_iff₀]
    right; nlinarith
  nlinarith

end Papers.arxiv_2110_15494

end
