module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Defs

import PaperLib.Analysis.BoundedVariation.OneDimDecomposition
import PaperLib.Analysis.BoundedVariation.ThreePartDecomposition
import PaperLib.Analysis.Sobolev.IntervalFlatNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Papers.arxiv_2106_06470.Compactness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Truncated Recovery Sequences with Optimal `L^∞` Jump Bound (`arXiv:2106.06470v2`)

Lussardi–Vitali truncation of approximating `W^{1,1}(a, b) × 𝓜(a, b)` sequences so that
the `L^∞` norm of `uBar_k - u` asymptotically concentrates at `maxJump a b u`, while preserving
admissibility, `L^q` convergence (`1 ≤ q < ∞`), energy monotonicity, and flat-norm convergence of
the modified eigendeformation measures under uniform energy bounds, verified under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».exists_bv_oscillation_bound_Ioo`: small-scale oscillation and
  subinterval clamping bounds for the right-continuous representative `uR` of `u ∈ BV(a, b)`.
- `Papers.«arxiv-2106.06470».exists_truncated_recovery_limsup_maxJump`: Lemma `LVtrunE`
  (`main.tex:857–950`), constructing `(uBar, γBar)` with continuous/AC representatives `uBarRep`
  and densities `gBar`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: estimate from below 1d`, Subsection
  `subsec: estimate from below volume part 1d`, Lemma `LVtrunE` (`main.tex:857–950`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Clamping on subintervals and `BV(a, b)` small-scale oscillation bound -/

private lemma countable_isolated_real (S : Set ℝ) :
    Set.Countable {x ∈ S | ∃ r > 0, S ∩ Metric.ball x r ⊆ {x}} := by
  have hex : ∀ x : {x : ℝ // x ∈ S ∧ ∃ r > 0, S ∩ Metric.ball x r ⊆ {x}},
      ∃ p : ℚ × ℚ, (p.1 : ℝ) < x.1 ∧ x.1 < (p.2 : ℝ) ∧
        S ∩ Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ {x.1} := fun ⟨x, _, r, hr, hsub⟩ ↦ by
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hr)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
    refine ⟨(q₁, q₂), hq₁_hi, hq₂_lo, fun y hy ↦ hsub ⟨hy.1, ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  choose f hf using hex
  have hinj : Injective f := fun x₁ x₂ heq ↦ Subtype.ext <| by
    have hmem : x₁.1 ∈ S ∩ Ioo ((f x₂).1 : ℝ) ((f x₂).2 : ℝ) := by
      rw [← heq]; exact ⟨x₁.2.1, (hf x₁).1, (hf x₁).2.1⟩
    exact mem_singleton_iff.mp ((hf x₂).2.2 hmem)
  exact Set.countable_coe_iff.mp hinj.countable

private lemma ae_deriv_eq_on_coincidence {f g : ℝ → ℝ} :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → f x = g x →
      deriv f x = deriv g x := by
  let S : Set ℝ := {y | f y = g y}
  let Iso : Set ℝ := {x ∈ S | ∃ r > 0, S ∩ Metric.ball x r ⊆ {x}}
  filter_upwards [compl_mem_ae_iff.mpr ((countable_isolated_real S).measure_zero volume)]
    with x hx_not_iso hdf hdg hfg
  by_contra hne
  have hfreq : ∃ᶠ y in 𝓝[≠] x, y ∈ S := by
    rw [Filter.frequently_iff]; intro U hU; rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hxV, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hxV
    obtain ⟨y, ⟨hyS, hy_ball⟩, hy_ne⟩ := Set.not_subset.mp fun h ↦
      hx_not_iso ⟨hfg, r, hr_pos, h⟩
    exact ⟨y, hVU ⟨hr_sub hy_ball, hy_ne⟩, hyS⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
  have hev : ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt) (hU₁.mem_nhds hx₁),
      (hasDerivAt_iff_tendsto_slope.mp hdg.hasDerivAt) (hU₂.mem_nhds hx₂)] with y hy₁ hy₂ hyS
    have heq_sl : slope f x y = slope g x y := by
      have hyfg : f y = g y := hyS
      simp only [slope_def_field, hyfg, hfg]
    exact Set.disjoint_left.mp hdisj hy₁ (heq_sl ▸ hy₂)
  exact (hfreq.and_eventually hev).exists |> fun ⟨_, h1, h2⟩ ↦ h2 h1

private lemma lipschitzWith_clamp (L U : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ min (max t L) U) := by
  have hm (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
    rw [abs_le]
    have hlo : -|a - b| ≤ a - b := neg_abs_le (a - b)
    have hhi : a - b ≤ |a - b| := le_abs_self (a - b)
    rcases le_total a c with h1 | h1 <;> rcases le_total b c with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, sub_self]
      exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
    · rw [max_eq_right h1, max_eq_left h2]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h1, max_eq_right h2]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h1, max_eq_left h2]; exact ⟨hlo, hhi⟩
  have hn (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
    rw [abs_le]
    have hlo : -|a - b| ≤ a - b := neg_abs_le (a - b)
    have hhi : a - b ≤ |a - b| := le_abs_self (a - b)
    rcases le_total a c with h1 | h1 <;> rcases le_total b c with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact ⟨hlo, hhi⟩
    · rw [min_eq_left h1, min_eq_right h2]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h1, min_eq_left h2]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h1, min_eq_right h2, sub_self]
      exact ⟨by linarith [abs_nonneg (a - b)], abs_nonneg _⟩
  exact LipschitzWith.of_dist_le_mul fun s t ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (hn (max s L) (max t L) U).trans (hm s t L)

private lemma clamp_subinterval_ac_and_deriv {v : ℝ → ℝ} {α β L U : ℝ} (hαβ : α ≤ β)
    (hLU : L ≤ U) (hv : AbsolutelyContinuousOnInterval v α β) :
    let w : ℝ → ℝ := fun x ↦ min (max (v x) L) U
    AbsolutelyContinuousOnInterval w α β ∧
      deriv w =ᵐ[volume.restrict (Ioo α β)] {x | w x = v x}.indicator (deriv v) := by
  intro w
  have hw_ac : AbsolutelyContinuousOnInterval w α β :=
    (lipschitzWith_clamp L U).comp_absolutelyContinuousOnInterval hv
  refine ⟨hw_ac, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have hv_cont : ContinuousOn v (Icc α β) := by simpa [uIcc_of_le hαβ] using hv.continuousOn
  filter_upwards [hv.ae_differentiableAt, hw_ac.ae_differentiableAt,
    ae_deriv_eq_on_coincidence (f := w) (g := v)] with x hdv hdw hcoinc hx
  have hx_uicc : x ∈ uIcc α β := by rw [uIcc_of_le hαβ]; exact Ioo_subset_Icc_self hx
  by_cases heq : w x = v x
  · rw [indicator_of_mem heq]; exact hcoinc (hdw hx_uicc) (hdv hx_uicc) heq
  · rw [indicator_of_notMem heq]
    have hv_ca : ContinuousAt v x :=
      (hv_cont x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    rcases (show v x < L ∨ U < v x by
      by_contra h; push Not at h
      exact heq (by dsimp [w]; rw [max_eq_left h.1, min_eq_left h.2])) with hlt | hgt
    · have hev : w =ᶠ[𝓝 x] fun _ ↦ L := (hv_ca.eventually (gt_mem_nhds hlt)).mono fun y hy ↦ by
        dsimp [w]; rw [max_eq_right hy.le, min_eq_left hLU]
      rw [hev.deriv_eq, deriv_const]
    · have hev : w =ᶠ[𝓝 x] fun _ ↦ U := (hv_ca.eventually (lt_mem_nhds hgt)).mono fun y hy ↦ by
        dsimp [w]; rw [max_eq_left (hLU.trans hy.le), min_eq_right hy.le]
      rw [hev.deriv_eq, deriv_const]

private lemma jumpSeries_diff_le {a b : ℝ} (hab : a < b) {u u_j : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u)
    (huj_eq : ∀ x, u_j x = ∑' y : {y // y ∈ approxJumpSet a b u ∧ y ≤ x}, approxJump u y.1)
    {p q : ℝ} (hpq : p ≤ q) :
    |u_j q - u_j p| ≤
      ∑' z : approxJumpSet a b u, if z.1 ∈ Ioc p q then |approxJump u z.1| else 0 := by
  obtain ⟨-, hsum_abs, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  let J := approxJumpSet a b u
  have hpure (x : ℝ) : u_j x = ∑' z : J, if z.1 ≤ x then approxJump u z.1 else 0 := by
    let P : Set J := {z : J | z.1 ≤ x}
    let e : {y : ℝ // y ∈ J ∧ y ≤ x} ≃ P :=
      ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    calc u_j x = ∑' y : {y // y ∈ J ∧ y ≤ x}, approxJump u y.1 := huj_eq x
      _ = ∑' y : P, approxJump u y.1.1 := e.tsum_eq fun y : P ↦ approxJump u y.1.1
      _ = ∑' z : J, P.indicator (fun z : J ↦ approxJump u z.1) z :=
          tsum_subtype P fun z : J ↦ approxJump u z.1
      _ = ∑' z : J, if z.1 ≤ x then approxJump u z.1 else 0 :=
          tsum_congr fun z ↦ by by_cases hz : z.1 ≤ x <;> simp [P, hz]
  have hsum_x (x : ℝ) : Summable (fun z : J ↦ if z.1 ≤ x then approxJump u z.1 else 0) :=
    Summable.of_norm_bounded hsum_abs fun z ↦ by split_ifs <;> simp [abs_nonneg]
  have hsum_ioc : Summable (fun z : J ↦ if z.1 ∈ Ioc p q then |approxJump u z.1| else 0) :=
    Summable.of_nonneg_of_le (fun z ↦ by split_ifs <;> positivity)
      (fun z ↦ by split_ifs <;> simp [abs_nonneg]) hsum_abs
  have hdiff_fn (z : J) :
      (if z.1 ≤ q then approxJump u z.1 else 0) - (if z.1 ≤ p then approxJump u z.1 else 0) =
        if z.1 ∈ Ioc p q then approxJump u z.1 else 0 := by
    by_cases hzp : z.1 ≤ p
    · simp [hzp, hzp.trans hpq, show z.1 ∉ Ioc p q from fun h ↦ h.1.not_ge hzp]
    · by_cases hzq : z.1 ≤ q
      · simp [hzp, hzq, show z.1 ∈ Ioc p q from ⟨not_le.mp hzp, hzq⟩]
      · simp [hzp, hzq, show z.1 ∉ Ioc p q from fun h ↦ hzq h.2]
  rw [hpure q, hpure p, ← (hsum_x q).tsum_sub (hsum_x p), funext hdiff_fn]
  have hsum_s : Summable (fun z : J ↦ if z.1 ∈ Ioc p q then approxJump u z.1 else 0) :=
    Summable.of_norm_bounded hsum_ioc fun z ↦ by split_ifs <;> simp
  exact (norm_tsum_le_tsum_norm hsum_s.norm).trans_eq
    (tsum_congr fun z ↦ by split_ifs <;> simp [Real.norm_eq_abs])

/-- Small-scale oscillation bound for the right-continuous representative of `u ∈ BV(a, b)`:
for every `η > 0`, there exists `δ ∈ (0, η]` such that `|uR x - uR y| < maxJump a b u + 2 * η`
whenever `|x - y| < δ` in `(a, b)`, and on any subinterval `[p, q] ⊂ (a, b)` of length `< δ`, `uR`
stays within `2 * η` of `[min(uR p, uR q), max(uR p, uR q)]`. -/
theorem exists_bv_oscillation_bound_Ioo {a b : ℝ} (hab : a < b) {u uR : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (huR_bv : BoundedVariationOn uR univ)
    (huR_rlim : ∀ x ∈ Ico a b, uR.rightLim x = uR x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧
      (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, |x - y| < δ → |uR x - uR y| < maxJump a b u + 2 * η) ∧
      (∀ p ∈ Ioo a b, ∀ q ∈ Ioo a b, p ≤ q → q - p < δ → ∀ x ∈ Icc p q,
        min (uR p) (uR q) - 2 * η ≤ uR x ∧ uR x ≤ max (uR p) (uR q) + 2 * η) := by
  classical
  obtain ⟨u_a, u_j, u_c, -, huR_eq, hua_ac, -, -, -, -, huj_eq, -, -, huc_cont, -, -⟩ :=
    exists_three_part_decomposition_Ioo hab hu huR_bv huR_rlim huR_ae
  let w : ℝ → ℝ := fun x ↦ u_a x + u_c x
  have hw_unif : UniformContinuousOn w (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous
    (((by simpa [uIcc_of_le hab.le] using hua_ac.continuousOn : ContinuousOn u_a (Icc a b))).add
      huc_cont)
  obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := Metric.uniformContinuousOn_iff.mp hw_unif η hη
  obtain ⟨-, hsum_j, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  let J := approxJumpSet a b u
  obtain ⟨FJ, hFJ⟩ := Filter.eventually_atTop.mp <|
    (tendsto_order.mp hsum_j.hasSum).1 ((∑' z : J, |approxJump u z.1|) - η) (by linarith)
  have hsum_out : Summable (fun z : J ↦ if z ∈ FJ then 0 else |approxJump u z.1|) :=
    Summable.of_nonneg_of_le (fun z ↦ by split_ifs <;> positivity)
      (fun z ↦ by split_ifs <;> simp [abs_nonneg]) hsum_j
  have hsum_ioc (p q : ℝ) :
      Summable (fun z : J ↦ if z.1 ∈ Ioc p q then |approxJump u z.1| else 0) :=
    Summable.of_nonneg_of_le (fun z ↦ by split_ifs <;> positivity)
      (fun z ↦ by split_ifs <;> simp [abs_nonneg]) hsum_j
  have htail : ∑' z : J, (if z ∈ FJ then 0 else |approxJump u z.1|) < η := by
    have hsum_in : Summable (fun z : J ↦ if z ∈ FJ then |approxJump u z.1| else 0) :=
      summable_of_ne_finset_zero fun z hz ↦ ite_eq_right hz
    have hadd : (∑' z : J, if z ∈ FJ then |approxJump u z.1| else 0) +
        (∑' z : J, if z ∈ FJ then 0 else |approxJump u z.1|) = ∑' z : J, |approxJump u z.1| := by
      rw [← hsum_in.tsum_add hsum_out]
      exact tsum_congr fun z ↦ by by_cases hz : z ∈ FJ <;> simp [hz]
    have hfin : (∑' z : J, if z ∈ FJ then |approxJump u z.1| else 0) =
        ∑ z ∈ FJ, |approxJump u z.1| := by
      rw [tsum_eq_sum fun z hz ↦ ite_eq_right hz]
      exact Finset.sum_congr rfl fun z hz ↦ ite_eq_left hz
    linarith [hFJ FJ le_rfl]
  let pairs := (FJ ×ˢ FJ).filter fun pq ↦ pq.1 ≠ pq.2
  let δ_sep : ℝ := Finset.inf' (insert 1 (pairs.image fun pq ↦ |pq.1.1 - pq.2.1|))
    (Finset.insert_nonempty _ _) id
  have hδ_sep_pos : 0 < δ_sep := by
    rw [Finset.lt_inf'_iff]; intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact zero_lt_one
    · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hd'
      exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_filter.mp hpq).2 (Subtype.ext h))
  let δ : ℝ := min η (min δ_w δ_sep)
  have hδ_pos : 0 < δ := lt_min hη (lt_min hδ_w_pos hδ_sep_pos)
  have hmost_one : ∀ z₁ ∈ FJ, ∀ z₂ ∈ FJ, |z₁.1 - z₂.1| < δ → z₁ = z₂ :=
    fun z₁ hz₁ z₂ hz₂ hlt ↦ by
      by_contra hne
      have hle : δ_sep ≤ |z₁.1 - z₂.1| := Finset.inf'_le id <| Finset.mem_insert_of_mem <|
        Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩, rfl⟩
      linarith [min_le_right η (min δ_w δ_sep), min_le_right δ_w δ_sep]
  have huj_no_FJ : ∀ p q : ℝ, p ≤ q → (∀ z ∈ FJ, z.1 ∉ Ioc p q) → |u_j q - u_j p| < η :=
    fun p q hpq hnone ↦ (jumpSeries_diff_le hab hu huj_eq hpq).trans_lt <|
      lt_of_le_of_lt ((hsum_ioc p q).tsum_le_tsum (fun z ↦ by
        by_cases hz : z ∈ FJ
        · rw [ite_eq_right (hnone z hz), ite_eq_left hz]
        · rw [ite_eq_right hz]; split_ifs <;> simp [abs_nonneg]) hsum_out) htail
  have huj_any : ∀ p q : ℝ, p ≤ q → q - p < δ → |u_j q - u_j p| < maxJump a b u + η :=
    fun p q hpq _ ↦ by
      by_cases hex : ∃ z₀ ∈ FJ, z₀.1 ∈ Ioc p q
      · obtain ⟨z₀, hz₀_FJ, hz₀_ioc⟩ := hex
        have honly : ∀ z ∈ FJ, z.1 ∈ Ioc p q → z = z₀ := fun z hz hm ↦
          hmost_one z hz z₀ hz₀_FJ (abs_lt.mpr
            ⟨by linarith [hm.1, hz₀_ioc.2], by linarith [hm.2, hz₀_ioc.1]⟩)
        have h1 : Summable (fun z : J ↦ if z = z₀ then |approxJump u z₀.1| else 0) :=
          summable_of_ne_finset_zero (s := {z₀}) fun z hz ↦
            ite_eq_right (Finset.notMem_singleton.mp hz)
        have h1_sum : (∑' z : J, if z = z₀ then |approxJump u z₀.1| else 0) =
            |approxJump u z₀.1| := by
          rw [tsum_eq_single z₀ fun z hz ↦ ite_eq_right hz, ite_eq_left rfl]
        have hle_split : (∑' z : J, if z.1 ∈ Ioc p q then |approxJump u z.1| else 0) ≤
            |approxJump u z₀.1| + ∑' z : J, if z ∈ FJ then 0 else |approxJump u z.1| := by
          rw [← h1_sum, ← h1.tsum_add hsum_out]
          refine (hsum_ioc p q).tsum_le_tsum (fun z ↦ ?_) (h1.add hsum_out)
          by_cases hz : z ∈ FJ
          · by_cases hioc : z.1 ∈ Ioc p q
            · have heq := honly z hz hioc; subst heq; simp [hz, hioc]
            · rw [ite_eq_right hioc]; positivity
          · rw [ite_eq_right (show z ≠ z₀ from fun h ↦ hz (h ▸ hz₀_FJ)), zero_add, ite_eq_right hz]
            split_ifs <;> simp [abs_nonneg]
        exact (jumpSeries_diff_le hab hu huj_eq hpq).trans_lt (lt_of_le_of_lt hle_split
          (add_lt_add_of_le_of_lt (abs_approxJump_le_maxJump hu z₀.2) htail))
      · push Not at hex; linarith [huj_no_FJ p q hpq hex, maxJump_nonneg a b u]
  have hw_est : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, |x - y| < δ → |w x - w y| < η :=
    fun x hx y hy hlt ↦ by
      simpa [Real.dist_eq] using hδ_w x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
        (by rw [Real.dist_eq]; exact hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨δ, hδ_pos, min_le_left _ _, fun x hx y hy hlt ↦ ?_, fun p hp q hq hpq hlen x hx ↦ ?_⟩
  · have hdecomp : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → t - s < δ →
        |uR t - uR s| < maxJump a b u + 2 * η := fun s hs t ht hst hts ↦ by
      rw [show uR t - uR s = (w t - w s) + (u_j t - u_j s) by
        rw [huR_eq t ht, huR_eq s hs]; dsimp [w]; ring]
      exact (abs_add_le _ _).trans_lt (by
        linarith [hw_est t ht s hs (by rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hts),
          huj_any s t hst hts])
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm]
      exact hdecomp x hx y hy hxy (by rwa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hlt)
    · exact hdecomp y hy x hx hyx (by rwa [abs_of_nonneg (sub_nonneg.mpr hyx)] at hlt)
  · have hx_ioo : x ∈ Ioo a b := ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
    have hclose : (|uR x - uR p| < 2 * η) ∨ (|uR q - uR x| < 2 * η) := by
      by_cases hex1 : ∃ z₁ ∈ FJ, z₁.1 ∈ Ioc p x
      · right; obtain ⟨z₁, hz₁_FJ, hz₁_ioc⟩ := hex1
        have hnone2 : ∀ z ∈ FJ, z.1 ∉ Ioc x q := fun z hz hm ↦
          hm.1.not_ge ((hmost_one z₁ hz₁_FJ z hz (abs_lt.mpr
            ⟨by linarith [hz₁_ioc.1, hm.2], by linarith [hz₁_ioc.2, hm.1]⟩)) ▸ hz₁_ioc.2)
        rw [show uR q - uR x = (w q - w x) + (u_j q - u_j x) by
          rw [huR_eq q hq, huR_eq x hx_ioo]; dsimp [w]; ring]
        exact (abs_add_le _ _).trans_lt (by
          linarith [hw_est q hq x hx_ioo
            (by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]),
            huj_no_FJ x q hx.2 hnone2])
      · left; push Not at hex1
        rw [show uR x - uR p = (w x - w p) + (u_j x - u_j p) by
          rw [huR_eq x hx_ioo, huR_eq p hp]; dsimp [w]; ring]
        exact (abs_add_le _ _).trans_lt (by
          linarith [hw_est x hx_ioo p hp
            (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]),
            huj_no_FJ p x hx.1 hex1])
    rcases hclose with hxp | hqx
    · rw [abs_lt] at hxp
      exact ⟨by linarith [min_le_left (uR p) (uR q)], by linarith [le_max_left (uR p) (uR q)]⟩
    · rw [abs_lt] at hqx
      exact ⟨by linarith [min_le_right (uR p) (uR q)], by linarith [le_max_right (uR p) (uR q)]⟩

/-! ### 2. Partition clamping construction and Lemma 5.3 (`LVtrunE`) -/

private lemma clamp_double_bounds {K L U t : ℝ} (hK : 0 ≤ K) (hLU : L ≤ U)
    (hLK : L ≤ K) (hUK : -K ≤ U) :
    let L' := max (-K) L; let U' := min K U
    L' ≤ U' ∧ L' ≤ min (max t L') U' ∧ min (max t L') U' ≤ U' ∧ |min (max t L') U'| ≤ K := by
  intro L' U'
  have hLU' : L' ≤ U' := max_le (le_min (by linarith) hUK) (le_min hLK hLU)
  refine ⟨hLU', le_min (le_max_right t L') hLU', min_le_right _ _, abs_le.mpr
    ⟨(le_max_left (-K) L).trans (le_min (le_max_right t L') hLU'),
     (min_le_right (max t L') U').trans (min_le_left K U)⟩⟩

private lemma clamp_subinterval_le_dist {L U t z : ℝ} (hLU : L ≤ U) (hz : z ∈ Icc L U) :
    |min (max t L) U - z| ≤ |t - z| := by
  rcases le_total t L with htL | hLt
  · rw [max_eq_right htL, min_eq_left hLU, abs_of_nonpos (sub_nonpos.mpr hz.1),
      abs_of_nonpos (sub_nonpos.mpr (htL.trans hz.1))]
    linarith
  · rcases le_total t U with htU | hUt
    · rw [max_eq_left hLt, min_eq_left htU]
    · rw [max_eq_left (hLU.trans hUt), min_eq_right hUt, abs_of_nonneg (sub_nonneg.mpr hz.2),
        abs_of_nonneg (sub_nonneg.mpr (hz.2.trans hUt))]
      linarith

private lemma absolutelyContinuousOnInterval_mono_sub {v : ℝ → ℝ} {a b p q : ℝ}
    (hv : AbsolutelyContinuousOnInterval v a b) (ha : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    AbsolutelyContinuousOnInterval v p q := by
  have h1 := ((TauCeti.absolutelyContinuousOnInterval_iff_and (c := p)
    (by rw [uIcc_of_le (ha.trans (hpq.trans hq))]; exact ⟨ha, hpq.trans hq⟩)).mp hv).2
  exact ((TauCeti.absolutelyContinuousOnInterval_iff_and (c := q)
    (by rw [uIcc_of_le (hpq.trans hq)]; exact ⟨hpq, hq⟩)).mp h1).1

private lemma exists_mesh_partition_ae_convergent {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {uSeqRep : ℕ → ℝ → ℝ} {uR : ℝ → ℝ}
    (hae_pt : ∀ᵐ x ∂volume.restrict (Ioo a b), Tendsto (fun k ↦ uSeqRep k x) atTop (𝓝 (uR x))) :
    ∃ (m : ℕ) (x : ℕ → ℝ),
      1 ≤ m ∧ x 0 = a ∧ x (m + 1) = b ∧
      (∀ i ≤ m, x i < x (i + 1)) ∧ (∀ i ≤ m, x (i + 1) - x i < δ) ∧
      (∀ i : Fin m, x (i.1 + 1) ∈ Ioo a b ∧
        Tendsto (fun k ↦ uSeqRep k (x (i.1 + 1))) atTop (𝓝 (uR (x (i.1 + 1))))) := by
  let S : Set ℝ := {z ∈ Ioo a b | Tendsto (fun k ↦ uSeqRep k z) atTop (𝓝 (uR z))}
  have hS_full : volume (Ioo a b \ S) = 0 := by
    have hae_sub := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae_pt)
    refine measure_mono_null (fun z hz ↦ ?_) hae_sub
    exact fun h ↦ hz.2 ⟨hz.1, h hz.1⟩
  have hS_dense : ∀ p q : ℝ, a ≤ p → p < q → q ≤ b → ∃ z ∈ S, z ∈ Ioo p q := by
    classical
    intro p q hap hpq hqb
    have hpos : (0 : ℝ≥0∞) < volume (Ioo p q) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq)
    have hposS : (0 : ℝ≥0∞) < volume (Ioo p q ∩ S) := by
      by_contra h0; rw [not_lt, le_zero_iff] at h0
      have hsub : Ioo p q ⊆ (Ioo p q ∩ S) ∪ (Ioo a b \ S) := fun z hz ↦
        if hzS : z ∈ S then Or.inl ⟨hz, hzS⟩
        else Or.inr ⟨⟨hap.trans_lt hz.1, hz.2.trans_le hqb⟩, hzS⟩
      have hle : volume (Ioo p q) ≤ volume (Ioo p q ∩ S) + volume (Ioo a b \ S) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      rw [h0, hS_full, add_zero] at hle; exact hpos.not_ge hle
    obtain ⟨z, hzp, hzS⟩ := nonempty_of_measure_ne_zero hposS.ne'
    exact ⟨z, hzS, hzp⟩
  let h : ℝ := min ((b - a) / 3) (δ / 3)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / h)
  have hN_ge : 3 ≤ N := by
    have h1 : (3 : ℝ) ≤ (b - a) / h := by
      rw [le_div_iff₀ hh_pos]; linarith [min_le_left ((b - a) / 3) (δ / 3)]
    exact Nat.lt_of_lt_of_le (Nat.cast_lt.mp (by linarith : (2 : ℝ) < (N : ℝ))) le_rfl
  let m : ℕ := N - 1
  have hm_eq : m + 1 = N := Nat.sub_add_cancel (by omega)
  have hm_ge : 1 ≤ m := by omega
  let step : ℝ := (b - a) / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) (by positivity)
  have hstep_lt : step < h := by
    dsimp [step]; rw [show ((m : ℝ) + 1) = (N : ℝ) by exact_mod_cast hm_eq, div_lt_iff₀
      (by positivity)]
    have := (div_lt_iff₀ hh_pos).mp hN; nlinarith
  have hgrid_in (i : Fin m) : ∃ z ∈ S,
      z ∈ Ioo (a + ((i.1 : ℝ) + 1) * step - step / 3)
              (a + ((i.1 : ℝ) + 1) * step + step / 3) := by
    have : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
    have hi_le : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.2
    have hmb : a + ((m : ℝ) + 1) * step = b := by dsimp [step]; field_simp; ring
    exact hS_dense _ _ (by nlinarith) (by linarith) (by nlinarith)
  choose pt hpt_S hpt_ioo using hgrid_in
  let x : ℕ → ℝ := fun i ↦ if i = 0 then a else if hi : i - 1 < m then pt ⟨i - 1, hi⟩ else b
  have hx0 : x 0 = a := ite_eq_left rfl
  have hx_end : x (m + 1) = b := by dsimp [x]; simp
  have hx_inner (j : ℕ) (hj : j < m) : x (j + 1) = pt ⟨j, hj⟩ := by dsimp [x]; simp [hj]
  have hstep_bds (i : ℕ) (hi : i ≤ m) : x i < x (i + 1) ∧ x (i + 1) - x i < δ := by
    have h3step : 3 * step < δ := by linarith [hstep_lt, min_le_right ((b - a) / 3) (δ / 3)]
    have hmb : a + ((m : ℝ) + 1) * step = b := by dsimp [step]; field_simp; ring
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hx0, hx_inner 0 hm_ge]
      have hm0 := hpt_ioo ⟨0, hm_ge⟩; simp only [CharP.cast_eq_zero, zero_add, one_mul] at hm0
      exact ⟨by linarith [hm0.1], by linarith [hm0.2]⟩
    · have hi1 : i - 1 < m := by omega
      have hsub_add : i - 1 + 1 = i := by omega
      have hxi : x i = pt ⟨i - 1, hi1⟩ := by
        have h := hx_inner (i - 1) hi1; rwa [hsub_add] at h
      have hlt1 := hpt_ioo ⟨i - 1, hi1⟩
      have hcast1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hsub_add
      rw [hcast1] at hlt1; rw [hxi]
      by_cases him : i = m
      · subst him; rw [hx_end]; exact ⟨by linarith [hlt1.2], by linarith [hlt1.1]⟩
      · have hi2 : i < m := by omega
        rw [hx_inner i hi2]; have hlt2 := hpt_ioo ⟨i, hi2⟩
        exact ⟨by linarith [hlt1.2, hlt2.1], by linarith [hlt1.1, hlt2.2]⟩
  exact ⟨m, x, hm_ge, hx0, hx_end, fun i hi ↦ (hstep_bds i hi).1, fun i hi ↦ (hstep_bds i hi).2,
    fun i ↦ by rw [hx_inner i.1 i.2]; exact hpt_S i⟩

private lemma exists_strictAnti_eps_levels {P : ℕ → ℕ → Prop} (hP : ∀ n, ∀ᶠ k in atTop, P n k) :
    ∃ K₀ : ℕ → ℕ, StrictMono K₀ ∧ ∀ n k, K₀ n ≤ k → P n k := by
  choose N hN using fun n ↦ eventually_atTop.mp (hP n)
  let K₀ : ℕ → ℕ := Nat.rec (N 0) (fun n prev ↦ max (prev + 1) (N (n + 1)))
  have hK₀_ge (n : ℕ) : N n ≤ K₀ n := by
    cases n with | zero => exact le_rfl | succ m => exact le_max_right _ _
  exact ⟨K₀, strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_left _ _), fun n k hk ↦ hN n k ((hK₀_ge n).trans hk)⟩

private noncomputable def levelOfIndex (K₀ : ℕ → ℕ) (hK₀ : StrictMono K₀) (k : ℕ) : ℕ :=
  if K₀ 0 ≤ k then Nat.find (⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hK₀.id_le (k + 1))⟩ :
    ∃ n : ℕ, k < K₀ (n + 1)) else 0

private lemma levelOfIndex_ge {K₀ : ℕ → ℕ} (hK₀ : StrictMono K₀) {k : ℕ} (hk : K₀ 0 ≤ k) :
    K₀ (levelOfIndex K₀ hK₀ k) ≤ k := by
  classical
  dsimp [levelOfIndex]; rw [ite_eq_left hk]; generalize_proofs hex
  cases h : Nat.find hex with
  | zero => exact hk
  | succ m => exact not_lt.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self m))

private lemma ge_levelOfIndex_of_ge {K₀ : ℕ → ℕ} (hK₀ : StrictMono K₀) {n k : ℕ}
    (hk : K₀ n ≤ k) : n ≤ levelOfIndex K₀ hK₀ k := by
  classical
  dsimp [levelOfIndex]; rw [ite_eq_left ((hK₀.monotone (Nat.zero_le n)).trans hk)]
  generalize_proofs hex; by_contra hlt; push Not at hlt
  have hfind := Nat.find_spec hex
  have hle : K₀ (Nat.find hex + 1) ≤ K₀ n := hK₀.monotone hlt
  omega

private noncomputable def cellClamp (x : ℕ → ℝ) (v : ℝ → ℝ) (η K : ℝ) (i : ℕ) (z : ℝ) : ℝ :=
  min (max (v z) (max (-K) (min (v (x i)) (v (x (i + 1))) - η)))
    (min K (max (v (x i)) (v (x (i + 1))) + η))

private noncomputable def interiorClampRec (x : ℕ → ℝ) (v : ℝ → ℝ) (η K : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => v (x 1)
  | 1, _ => v (x 1)
  | n + 2, z => if z ≤ x (n + 1) then interiorClampRec x v η K (n + 1) z else
      cellClamp x v η K (n + 1) z

private noncomputable def partitionClamp (x : ℕ → ℝ) (m : ℕ) (v : ℝ → ℝ) (η K : ℝ) (z : ℝ) : ℝ :=
  if z ≤ x 1 then v (x 1) else if x m ≤ z then v (x m) else interiorClampRec x v η K m z

private lemma cellClamp_endpoint_left {m : ℕ} {x : ℕ → ℝ} {v : ℝ → ℝ} {η K : ℝ} (hη : 0 ≤ η)
    (hK : ∀ j ≤ m, |v (x j)| ≤ K) {i : ℕ} (hi : i + 1 ≤ m) :
    cellClamp x v η K i (x i) = v (x i) := by
  have hvi := abs_le.mp (hK i (by omega))
  rw [cellClamp, max_eq_left (max_le hvi.1 (sub_le_self _ hη |>.trans'
      (sub_le_sub_right (min_le_left _ _) η))),
    min_eq_left (le_min hvi.2 (le_add_of_le_of_nonneg (le_max_left _ _) hη))]

private lemma cellClamp_endpoint_right {m : ℕ} {x : ℕ → ℝ} {v : ℝ → ℝ} {η K : ℝ} (hη : 0 ≤ η)
    (hK : ∀ j ≤ m, |v (x j)| ≤ K) {i : ℕ} (hi : i + 1 ≤ m) :
    cellClamp x v η K i (x (i + 1)) = v (x (i + 1)) := by
  have hvi := abs_le.mp (hK (i + 1) hi)
  rw [cellClamp, max_eq_left (max_le hvi.1 (sub_le_self _ hη |>.trans'
      (sub_le_sub_right (min_le_right _ _) η))),
    min_eq_left (le_min hvi.2 (le_add_of_le_of_nonneg (le_max_right _ _) hη))]

private lemma monotone_of_succ_lt {m : ℕ} {x : ℕ → ℝ} (hx_mono : ∀ i ≤ m, x i < x (i + 1))
    {p q : ℕ} (hpq : p ≤ q) (hqm : q ≤ m + 1) : x p ≤ x q := by
  induction q with
  | zero => cases Nat.le_zero.mp hpq; exact le_rfl
  | succ r ihr =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact (ihr (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hx_mono r (by omega)).le

private lemma strictMono_of_succ_lt {m : ℕ} {x : ℕ → ℝ} (hx_mono : ∀ i ≤ m, x i < x (i + 1))
    {p q : ℕ} (hpq : p < q) (hqm : q ≤ m + 1) : x p < x q := by
  have hsub : q - 1 + 1 = q := by omega
  exact (monotone_of_succ_lt hx_mono (by omega : p ≤ q - 1) (by omega)).trans_lt
    (hsub ▸ hx_mono (q - 1) (by omega))

private lemma interiorClampRec_eq_cellClamp {m : ℕ} {x : ℕ → ℝ} {v : ℝ → ℝ} {η K : ℝ}
    (hη : 0 ≤ η) (hK : ∀ j ≤ m, |v (x j)| ≤ K) (hx_mono : ∀ i ≤ m, x i < x (i + 1)) :
    ∀ k ≤ m, ∀ i, 1 ≤ i → i + 1 ≤ k → ∀ z ∈ Icc (x i) (x (i + 1)),
      interiorClampRec x v η K k z = cellClamp x v η K i z := by
  intro k; induction k with
  | zero => intro _ i _ hik _ _; omega
  | succ k' ih =>
    cases k' with
    | zero => intro _ i _ hik _ _; omega
    | succ j =>
      intro hkm i hi1 hik z hz
      dsimp [interiorClampRec]
      rcases eq_or_lt_of_le (show i ≤ j + 1 by omega) with rfl | hlt
      · rcases eq_or_lt_of_le hz.1 with hzx | hzx
        · rw [← hzx, ite_eq_left le_rfl, cellClamp_endpoint_left hη hK (by omega)]
          cases j with
          | zero => rfl
          | succ s =>
            rw [ih (by omega) (s + 1) (by omega) le_rfl (x (s + 2))
              ⟨(hx_mono (s + 1) (by omega)).le, le_rfl⟩,
              cellClamp_endpoint_right hη hK (by omega)]
        · rw [ite_eq_right (not_le.mpr hzx)]
      · rw [ite_eq_left (hz.2.trans (monotone_of_succ_lt hx_mono (by omega) (by omega)))]
        exact ih (by omega) i hi1 (by omega) z hz

private lemma partitionClamp_first_cell {x : ℕ → ℝ} {m : ℕ} {v : ℝ → ℝ} {η K z : ℝ}
    (hz : z ≤ x 1) : partitionClamp x m v η K z = v (x 1) :=
  ite_eq_left hz

private lemma partitionClamp_last_cell {x : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hx_mono : ∀ i ≤ m, x i < x (i + 1)) {v : ℝ → ℝ} {η K z : ℝ} (hz : x m ≤ z) :
    partitionClamp x m v η K z = v (x m) := by
  dsimp [partitionClamp]
  rcases eq_or_lt_of_le hm with rfl | hm1
  · by_cases hz1 : z ≤ x 1
    · rw [ite_eq_left hz1]
    · rw [ite_eq_right hz1, ite_eq_left hz]
  · rw [ite_eq_right (not_le.mpr ((strictMono_of_succ_lt hx_mono hm1 (by omega)).trans_le hz)),
      ite_eq_left hz]

private lemma partitionClamp_eq_cellClamp {x : ℕ → ℝ} {m : ℕ} (hx_mono : ∀ i ≤ m, x i < x (i + 1))
    {v : ℝ → ℝ} {η K : ℝ} (hη : 0 ≤ η) (hK : ∀ j ≤ m, |v (x j)| ≤ K)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i + 1 ≤ m) {z : ℝ} (hz : z ∈ Icc (x i) (x (i + 1))) :
    partitionClamp x m v η K z = cellClamp x v η K i z := by
  dsimp [partitionClamp]
  rcases eq_or_lt_of_le ((monotone_of_succ_lt hx_mono hi1 (by omega)).trans hz.1) with hx1z | hx1z
  · subst hx1z
    have hi_eq : i = 1 := by
      by_contra hne; linarith [hz.1, strictMono_of_succ_lt hx_mono
        (lt_of_le_of_ne hi1 (Ne.symm hne)) (by omega)]
    subst hi_eq; rw [ite_eq_left le_rfl, cellClamp_endpoint_left hη hK him]
  · rw [ite_eq_right (not_le.mpr hx1z)]
    rcases eq_or_lt_of_le (hz.2.trans (monotone_of_succ_lt hx_mono him (by omega))) with hzm | hzm
    · rw [ite_eq_left hzm.symm.le]
      have him_eq : i + 1 = m := by
        by_contra hne; linarith [hz.2, strictMono_of_succ_lt hx_mono
          (lt_of_le_of_ne him hne) (by omega)]
      have hzx : z = x (i + 1) := by rw [him_eq]; exact hzm
      rw [hzx, cellClamp_endpoint_right hη hK him, ← him_eq]
    · rw [ite_eq_right (not_le.mpr hzm)]
      exact interiorClampRec_eq_cellClamp hη hK hx_mono m le_rfl i hi1 him z hz

private lemma locate_cell_Icc {m : ℕ} {x : ℕ → ℝ} (hm : 1 ≤ m) {z : ℝ} (hz1 : x 1 ≤ z)
    (hzm : z ≤ x m) :
    (z = x 1) ∨ ∃ i, 1 ≤ i ∧ i + 1 ≤ m ∧ z ∈ Icc (x i) (x (i + 1)) := by
  have aux : ∀ k ≤ m, 1 ≤ k → z ≤ x k →
      z = x 1 ∨ ∃ i, 1 ≤ i ∧ i + 1 ≤ k ∧ z ∈ Icc (x i) (x (i + 1)) := by
    intro k hk hk1 hzk
    induction k with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (show 1 ≤ r + 1 from hk1) with _ | hr1
      · left; have hr0 : r = 0 := by omega
        subst hr0; exact le_antisymm hzk hz1
      · by_cases hzr : z ≤ x r
        · rcases ih (by omega) (by omega) hzr with rfl | ⟨i, hi1, hir, hzi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi1, by omega, hzi⟩
        · exact Or.inr ⟨r, by omega, le_rfl, (not_le.mp hzr).le, hzk⟩
  exact aux m le_rfl hm hzm

private lemma cell_clamp_lu_bounds {m : ℕ} {x : ℕ → ℝ} {v : ℝ → ℝ} {η K : ℝ} (hη : 0 ≤ η)
    (hK_nn : 0 ≤ K) (hK : ∀ j ≤ m, |v (x j)| ≤ K) {i : ℕ} (hi : i + 1 ≤ m) (t : ℝ) :
    let L := max (-K) (min (v (x i)) (v (x (i + 1))) - η)
    let U := min K (max (v (x i)) (v (x (i + 1))) + η)
    L ≤ U ∧ L ≤ min (max t L) U ∧ min (max t L) U ≤ U ∧ |min (max t L) U| ≤ K := by
  have hvi := abs_le.mp (hK i (by omega))
  exact clamp_double_bounds hK_nn
    ((sub_le_self _ hη).trans (le_add_of_le_of_nonneg min_le_max hη))
    ((sub_le_self _ hη).trans ((min_le_left _ _).trans hvi.2))
    (hvi.1.trans (le_add_of_le_of_nonneg (le_max_left _ _) hη))

private lemma partitionClamp_props {a b η K : ℝ} (hη : 0 < η)
    {m : ℕ} (hm : 1 ≤ m) {x : ℕ → ℝ} (hx0 : x 0 = a) (hxm1 : x (m + 1) = b)
    (hx_mono : ∀ i ≤ m, x i < x (i + 1)) {v : ℝ → ℝ}
    (hv_ac : AbsolutelyContinuousOnInterval v a b) (hv_K : ∀ z ∈ Icc a b, |v z| ≤ K) :
    let w := partitionClamp x m v η K
    AbsolutelyContinuousOnInterval w a b ∧
      (∀ z ∈ Icc a b, |w z| ≤ K) ∧
      deriv w =ᵐ[volume.restrict (Ioo a b)] {z | w z = v z}.indicator (deriv v) ∧
      {z ∈ Ioo a b | w z ≠ v z} ⊆
        Ioo a (x 1) ∪ Ioo (x m) b ∪
          ⋃ i : Fin (m - 1), {z ∈ Icc (x (i.1 + 1)) (x (i.1 + 2)) | w z ≠ v z} := by
  intro w
  have hx_in : ∀ j ≤ m + 1, x j ∈ Icc a b := fun j hj ↦
    ⟨hx0 ▸ monotone_of_succ_lt hx_mono (Nat.zero_le j) hj,
     hxm1 ▸ monotone_of_succ_lt hx_mono hj le_rfl⟩
  have hxK : ∀ j ≤ m, |v (x j)| ≤ K := fun j hj ↦ hv_K (x j) (hx_in j (by omega))
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hxK 0 (Nat.zero_le m))
  let s : Fin (m + 2) → ℝ := fun j ↦ x j.1
  have hcell_ac : ∀ j : Fin (m + 1),
      AbsolutelyContinuousOnInterval w (s j.castSucc) (s j.succ) := fun j ↦ by
    dsimp [s, Fin.castSucc, Fin.succ]
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · rw [hj0]; exact (LipschitzWith.const (v (x 1))).lipschitzOnWith.absolutelyContinuousOnInterval
        |>.congr fun z hz ↦ by
          rw [uIcc_of_le (hx_mono 0 (Nat.zero_le m)).le] at hz
          exact (partitionClamp_first_cell hz.2).symm
    · by_cases hjm : j.1 = m
      · rw [hjm]
        exact (LipschitzWith.const (v (x m))).lipschitzOnWith.absolutelyContinuousOnInterval.congr
          fun z hz ↦ by
            rw [uIcc_of_le (hx_mono m le_rfl).le] at hz
            exact (partitionClamp_last_cell hm hx_mono hz.1).symm
      · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
        have hjm1 : j.1 + 1 ≤ m := by omega
        have hsub_ac := absolutelyContinuousOnInterval_mono_sub hv_ac
          (hx_in j.1 (by omega)).1 (hx_mono j.1 (by omega)).le (hx_in (j.1 + 1) (by omega)).2
        have hLU := cell_clamp_lu_bounds hη.le hK_nn hxK hjm1 (v a)
        exact (clamp_subinterval_ac_and_deriv (hx_mono j.1 (by omega)).le hLU.1 hsub_ac).1.congr
          fun z hz ↦ by
            rw [uIcc_of_le (hx_mono j.1 (by omega)).le] at hz
            exact (partitionClamp_eq_cellClamp hx_mono hη.le hxK hj1 hjm1 hz).symm
  have hw_ac : AbsolutelyContinuousOnInterval w a b := by
    have h0 : s 0 = a := hx0; have hl : s (Fin.last (m + 1)) = b := hxm1
    simpa only [h0, hl] using AbsolutelyContinuousOnInterval.of_subdivision hcell_ac
  have hw_K : ∀ z ∈ Icc a b, |w z| ≤ K := fun z _ ↦ by
    by_cases hz1 : z ≤ x 1
    · change |partitionClamp x m v η K z| ≤ K; rw [partitionClamp_first_cell hz1]; exact hxK 1 hm
    · by_cases hzm : x m ≤ z
      · change |partitionClamp x m v η K z| ≤ K
        rw [partitionClamp_last_cell hm hx_mono hzm]; exact hxK m le_rfl
      · rcases locate_cell_Icc hm (not_le.mp hz1).le (not_le.mp hzm).le with
            rfl | ⟨i, hi1, him, hzi⟩
        · exact absurd le_rfl hz1
        · change |partitionClamp x m v η K z| ≤ K
          rw [partitionClamp_eq_cellClamp hx_mono hη.le hxK hi1 him hzi]
          exact (cell_clamp_lu_bounds hη.le hK_nn hxK him (v z)).2.2.2
  have hw_deriv : deriv w =ᵐ[volume.restrict (Ioo a b)] {z | w z = v z}.indicator (deriv v) := by
    let P : Finset ℝ := (Finset.range (m + 2)).image x
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have h_notP : ∀ᵐ z ∂volume, z ∉ (P : Set ℝ) := compl_mem_ae_iff.mpr (by
      simpa using P.finite_toSet.countable.measure_zero volume)
    filter_upwards [h_notP, hv_ac.ae_differentiableAt, hw_ac.ae_differentiableAt,
      ae_deriv_eq_on_coincidence (f := w) (g := v)] with z hz_notP hdv hdw hcoinc hz_ioo
    have hab_le : a ≤ b := hx0 ▸ hxm1 ▸ monotone_of_succ_lt hx_mono (Nat.zero_le _) le_rfl
    have hzu : z ∈ uIcc a b := by rw [uIcc_of_le hab_le]; exact Ioo_subset_Icc_self hz_ioo
    by_cases heq : w z = v z
    · rw [indicator_of_mem heq]; exact hcoinc (hdw hzu) (hdv hzu) heq
    · rw [indicator_of_notMem heq]
      have hz_not : ∀ j ≤ m, z ≠ x j := fun j hj h ↦ hz_notP (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), h.symm⟩))
      by_cases hz1 : z < x 1
      · have hmem : Iio (x 1) ∈ 𝓝 z := Iio_mem_nhds hz1
        have hev : w =ᶠ[𝓝 z] fun _ ↦ v (x 1) :=
          Filter.eventually_of_mem hmem fun y hy ↦ partitionClamp_first_cell hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hz1' : x 1 < z := lt_of_le_of_ne (not_lt.mp hz1) (hz_not 1 hm).symm
        by_cases hzm : x m < z
        · have hmem : Ioi (x m) ∈ 𝓝 z := Ioi_mem_nhds hzm
          have hev : w =ᶠ[𝓝 z] fun _ ↦ v (x m) :=
            Filter.eventually_of_mem hmem fun y hy ↦ partitionClamp_last_cell hm hx_mono hy.le
          rw [hev.deriv_eq, deriv_const]
        · rcases locate_cell_Icc hm hz1'.le
              (lt_of_le_of_ne (not_lt.mp hzm) (hz_not m le_rfl)).le with
              rfl | ⟨i, hi1, him, hzi⟩
          · exact absurd rfl hz1'.ne
          · have hzi_ioo : z ∈ Ioo (x i) (x (i + 1)) :=
              ⟨lt_of_le_of_ne hzi.1 (hz_not i (by omega)).symm,
               lt_of_le_of_ne hzi.2 (hz_not (i + 1) him)⟩
            have hv_cont : ContinuousOn v (Icc a b) := by
              simpa [uIcc_of_le hab_le] using hv_ac.continuousOn
            have hv_ca : ContinuousAt v z :=
              (hv_cont z (Ioo_subset_Icc_self hz_ioo)).continuousAt
                (Icc_mem_nhds hz_ioo.1 hz_ioo.2)
            let L := max (-K) (min (v (x i)) (v (x (i + 1))) - η)
            let U := min K (max (v (x i)) (v (x (i + 1))) + η)
            have hLU := (cell_clamp_lu_bounds hη.le hK_nn hxK him (v z)).1
            have hweq : w z = min (max (v z) L) U :=
              partitionClamp_eq_cellClamp hx_mono hη.le hxK hi1 him hzi
            have hcell_nhds : ∀ᶠ y in 𝓝 z, w y = cellClamp x v η K i y := by
              have hmem : Ioo (x i) (x (i + 1)) ∈ 𝓝 z := Ioo_mem_nhds hzi_ioo.1 hzi_ioo.2
              exact Filter.eventually_of_mem hmem fun y hy ↦
                partitionClamp_eq_cellClamp hx_mono hη.le hxK hi1 him (Ioo_subset_Icc_self hy)
            rcases (show v z < L ∨ U < v z by
              by_contra h; push Not at h
              exact heq (by rw [hweq, max_eq_left h.1, min_eq_left h.2])) with hlt | hgt
            · have hev : w =ᶠ[𝓝 z] fun _ ↦ L := by
                filter_upwards [hcell_nhds, hv_ca.eventually (gt_mem_nhds hlt)] with y hyc hylt
                rw [hyc]; dsimp [cellClamp, L]; rw [max_eq_right hylt.le, min_eq_left hLU]
              rw [hev.deriv_eq, deriv_const]
            · have hev : w =ᶠ[𝓝 z] fun _ ↦ U := by
                filter_upwards [hcell_nhds, hv_ca.eventually (lt_mem_nhds hgt)] with y hyc hygt
                rw [hyc]; dsimp [cellClamp, U]
                rw [max_eq_left (hLU.trans hygt.le), min_eq_right hygt.le]
              rw [hev.deriv_eq, deriv_const]
  refine ⟨hw_ac, hw_K, hw_deriv, fun z ⟨hz_ioo, hne⟩ ↦ ?_⟩
  by_cases hz1 : z < x 1
  · exact Or.inl (Or.inl ⟨hz_ioo.1, hz1⟩)
  · by_cases hzm : x m < z
    · exact Or.inl (Or.inr ⟨hzm, hz_ioo.2⟩)
    · right
      rcases locate_cell_Icc hm (not_lt.mp hz1) (not_lt.mp hzm) with rfl | ⟨i, _, _, hzi⟩
      · exact absurd (partitionClamp_first_cell le_rfl) hne
      · have h1 : (i - 1) + 1 = i := by omega
        have h2 : (i - 1) + 2 = i + 1 := by omega
        refine mem_iUnion.mpr ⟨⟨i - 1, by omega⟩, ?_, hne⟩; rwa [h1, h2]

private lemma nonneg_and_abs_le_of_rc {a b K : ℝ} (hab : a < b) {u uR : ℝ → ℝ}
    (hK : MemLinftyLe a b K u) (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) : 0 ≤ K ∧ ∀ x ∈ Ioo a b, |uR x| ≤ K := by
  have hKR : ∀ᵐ x ∂volume.restrict (Ioo a b), |uR x| ≤ K := by
    filter_upwards [(memLinftyLe_iff u).mp hK, huR_ae] with x hx hxu; rwa [hxu]
  have hne : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr fun h0 ↦ by
    have hv := congrArg (fun μ : Measure ℝ ↦ μ (Ioo a b)) h0
    simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hv; linarith
  obtain ⟨_, hx₀⟩ := hKR.exists
  refine ⟨(abs_nonneg _).trans hx₀, fun x hx ↦ ?_⟩
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (continuous_abs.continuousAt.comp_continuousWithinAt (huR_rc x)) (|uR x| - K) (sub_pos.mpr hgt)
  let r := min (x + δ) b
  have hsub : Ioo x r ⊆ Ioo a b := fun _ hz ↦ ⟨hx.1.trans hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo x r), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hKR,
      ae_restrict_mem measurableSet_Ioo] with z hle hz
    have hb := hball hz.1.le (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      exact (sub_lt_sub_right (hz.2.trans_le (min_le_left _ _)) x).trans_eq
        (add_sub_cancel_left x δ))
    dsimp only [Function.comp_apply] at hb; rw [Real.dist_eq] at hb
    have h1 := (abs_lt.mp hb).1
    have h2 : |uR z| - |uR x| ≤ |uR z| - |uR x| := le_rfl
    linarith [hle]
  have hbot : volume.restrict (Ioo x r) = 0 := by
    rw [← ae_eq_bot]; exact eventually_false_iff_eq_bot.mp hfalse
  have hm0 := congrArg (fun μ : Measure ℝ ↦ μ (Ioo x r)) hbot
  simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hm0
  linarith [lt_min (lt_add_of_pos_right x hδ) hx.2]

private lemma flatNormIoo_admissible_sub_trunc {a b : ℝ} {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    {γ₁ γ₂ : SignedMeasure (Ioo a b)}
    (hu₁ : MemBV volume (iooOpens a b) u₁) (hg₁ : IntegrableOn g₁ (Ioo a b) volume)
    (hγ₁ : γ₁ = lebesgueDensityMeasure a b g₁)
    (hu₂ : MemBV volume (iooOpens a b) u₂) (hg₂ : IntegrableOn g₂ (Ioo a b) volume)
    (hγ₂ : γ₂ = lebesgueDensityMeasure a b g₂)
    (hs₁ : bvSingularPart a b u₁ = 0) (hs₂ : bvSingularPart a b u₂ = 0) :
    flatNormIoo a b (γ₁ - γ₂) ≤ (∫ x in Ioo a b, |u₁ x - u₂ x|) +
      ∫ x in Ioo a b, |(bvACDeriv a b u₁ x - g₁ x) - (bvACDeriv a b u₂ x - g₂ x)| := by
  have h₁ : γ₁ = bvDeriv a b u₁ - lebesgueDensityMeasure a b (fun x ↦ bvACDeriv a b u₁ x - g₁ x) :=
    by rw [hγ₁, bvDeriv_eq_add_singularPart u₁, hs₁, add_zero,
         lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u₁) hg₁]; abel
  have h₂ : γ₂ = bvDeriv a b u₂ - lebesgueDensityMeasure a b (fun x ↦ bvACDeriv a b u₂ x - g₂ x) :=
    by rw [hγ₂, bvDeriv_eq_add_singularPart u₂, hs₂, add_zero,
         lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u₂) hg₂]; abel
  let ξ : ℝ → ℝ := fun x ↦ (bvACDeriv a b u₁ x - g₁ x) - (bvACDeriv a b u₂ x - g₂ x)
  have hξ_int : IntegrableOn ξ (Ioo a b) volume :=
    ((integrableOn_bvACDeriv a b u₁).sub hg₁).sub ((integrableOn_bvACDeriv a b u₂).sub hg₂)
  have hleb_sub := lebesgueDensityMeasure_sub
    (g₁ := fun x ↦ bvACDeriv a b u₁ x - g₁ x) (g₂ := fun x ↦ bvACDeriv a b u₂ x - g₂ x)
    ((integrableOn_bvACDeriv a b u₁).sub hg₁) ((integrableOn_bvACDeriv a b u₂).sub hg₂)
  have hdiff : γ₁ - γ₂ = bvDeriv a b (u₁ - u₂) - lebesgueDensityMeasure a b ξ := by
    change _ = _ - lebesgueDensityMeasure a b (fun x ↦ (bvACDeriv a b u₁ x - g₁ x) -
      (bvACDeriv a b u₂ x - g₂ x))
    rw [h₁, h₂, hleb_sub, bvDeriv_sub hu₁ hu₂]; abel
  rw [hdiff]; refine (flatNormIoo_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [bvDeriv_def, derivSignedMeasure_def]
    exact flatNormIoo_bvDeriv_le_integral_abs (hu₁.sub hu₂)
  · rw [lebesgueDensityMeasure_def, lebesgueIoo_def]
    exact flatNormIoo_withDensityᵥ_le_integral_abs hξ_int

private lemma ac_of_continuous_ae_eq_memW11Ioo {a b : ℝ} (hab : a < b) {u rep : ℝ → ℝ}
    (hw : MemW11Ioo a b u) (hrep : Continuous rep)
    (hae_rep : rep =ᵐ[volume.restrict (Ioo a b)] u) :
    AbsolutelyContinuousOnInterval rep a b := by
  obtain ⟨v, hv_ac, -, hv_ae⟩ := (memW11Ioo_iff_exists_absolutelyContinuous hab).mp hw
  have hv_cont : ContinuousOn v (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hv_ac.continuousOn
  let v_ext : ℝ → ℝ := fun x ↦ v (projIcc a b hab.le x)
  have hv_ext_cont : Continuous v_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hv_cont).comp continuous_projIcc
  have heq_ioo : ∀ z ∈ Ioo a b, rep z = v_ext z := fun z hz ↦ by
    by_contra hne
    have hopen : IsOpen (Ioo a b ∩ {y | rep y ≠ v_ext y}) :=
      isOpen_Ioo.inter (isOpen_ne_fun hrep hv_ext_cont)
    have hae_v : rep =ᵐ[volume.restrict (Ioo a b)] v_ext :=
      hae_rep.trans (hv_ae.symm.trans (ae_restrict_of_forall_mem measurableSet_Ioo
        fun y hy ↦ by dsimp [v_ext]; rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hy)]))
    have hnull : volume (Ioo a b ∩ {y | rep y ≠ v_ext y}) = 0 := by
      have hae' := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae_v)
      exact measure_mono_null (fun y hy ↦ fun h ↦ hy.2 (h hy.1)) hae'
    exact (hopen.measure_pos volume ⟨z, hz, hne⟩).ne' hnull
  have heq_icc : EqOn v rep (uIcc a b) := fun z hz ↦ by
    rw [uIcc_of_le hab.le] at hz
    have hve := closure_minimal (fun y hy ↦ (heq_ioo y hy).symm)
      (isClosed_eq hv_ext_cont hrep) ((closure_Ioo hab.ne).symm ▸ hz)
    simpa [v_ext, projIcc_of_mem hab.le hz] using hve
  exact hv_ac.congr heq_icc

private lemma cellClamp_est {m i : ℕ} (_hi1 : 1 ≤ i) (him : i + 1 ≤ m)
    {x : ℕ → ℝ} {v uR : ℝ → ℝ} {η K σ z : ℝ} (hη : 0 < η) (hK_nn : 0 ≤ K)
    (hvK : ∀ j ≤ m, |v (x j)| ≤ K) (hvzK : |v z| ≤ K) (huRzK : |uR z| ≤ K)
    (hv1 : |v (x i) - uR (x i)| < η) (hv2 : |v (x (i + 1)) - uR (x (i + 1))| < η)
    (hosc : |uR (x i) - uR (x (i + 1))| < σ + 2 * η)
    (hcell : min (uR (x i)) (uR (x (i + 1))) - 2 * η ≤ uR z ∧
      uR z ≤ max (uR (x i)) (uR (x (i + 1))) + 2 * η) :
    let w := cellClamp x v (4 * η) K i z
    |w - uR z| ≤ |v z - uR z| ∧ |w - uR z| < σ + 9 * η ∧ (|v z - uR z| < η → w = v z) := by
  intro w
  have hm1 : uR (x i) - η ≤ v (x i) := by linarith [abs_lt.mp hv1]
  have hm2 : uR (x (i + 1)) - η ≤ v (x (i + 1)) := by linarith [abs_lt.mp hv2]
  have hp1 : v (x i) ≤ uR (x i) + η := by linarith [abs_lt.mp hv1]
  have hp2 : v (x (i + 1)) ≤ uR (x (i + 1)) + η := by linarith [abs_lt.mp hv2]
  have hmin_lb : min (uR (x i)) (uR (x (i + 1))) - η ≤ min (v (x i)) (v (x (i + 1))) :=
    le_min ((sub_le_sub_right (min_le_left _ _) _).trans hm1)
      ((sub_le_sub_right (min_le_right _ _) _).trans hm2)
  have hmin_ub : min (v (x i)) (v (x (i + 1))) ≤ min (uR (x i)) (uR (x (i + 1))) + η := by
    rcases le_total (uR (x i)) (uR (x (i + 1))) with h | h
    · exact (min_le_left _ _).trans (by rw [min_eq_left h]; exact hp1)
    · exact (min_le_right _ _).trans (by rw [min_eq_right h]; exact hp2)
  have hmax_ub : max (v (x i)) (v (x (i + 1))) ≤ max (uR (x i)) (uR (x (i + 1))) + η :=
    max_le (hp1.trans (by linarith [le_max_left (uR (x i)) (uR (x (i + 1)))]))
      (hp2.trans (by linarith [le_max_right (uR (x i)) (uR (x (i + 1)))]))
  have hmax_lb : max (uR (x i)) (uR (x (i + 1))) - η ≤ max (v (x i)) (v (x (i + 1))) := by
    rcases le_total (uR (x i)) (uR (x (i + 1))) with h | h
    · rw [max_eq_right h]; exact hm2.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact hm1.trans (le_max_left _ _)
  let L := max (-K) (min (v (x i)) (v (x (i + 1))) - 4 * η)
  let U := min K (max (v (x i)) (v (x (i + 1))) + 4 * η)
  have hLU := cell_clamp_lu_bounds (by positivity : 0 ≤ 4 * η) hK_nn hvK him (v z)
  have huR_lu : uR z ∈ Icc L U := ⟨max_le (abs_le.mp huRzK).1 (by linarith [hcell.1]),
    le_min (abs_le.mp huRzK).2 (by linarith [hcell.2])⟩
  have hdiam : max (uR (x i)) (uR (x (i + 1))) - min (uR (x i)) (uR (x (i + 1))) < σ + 2 * η := by
    rw [max_sub_min_eq_abs, abs_sub_comm]; exact hosc
  have hw_lo : min (uR (x i)) (uR (x (i + 1))) - 5 * η ≤ w :=
    (le_max_of_le_right (by linarith)).trans hLU.2.1
  have hw_hi : w ≤ max (uR (x i)) (uR (x (i + 1))) + 5 * η :=
    hLU.2.2.1.trans ((min_le_right _ _).trans (by linarith))
  refine ⟨clamp_subinterval_le_dist hLU.1 huR_lu,
    abs_lt.mpr ⟨by linarith, by linarith⟩, fun hlt ↦ ?_⟩
  have hv_lu : v z ∈ Icc L U := ⟨max_le (abs_le.mp hvzK).1 (by linarith [hcell.1, abs_lt.mp hlt]),
    le_min (abs_le.mp hvzK).2 (by linarith [hcell.2, abs_lt.mp hlt])⟩
  dsimp [w, cellClamp]; rw [max_eq_left hv_lu.1, min_eq_left hv_lu.2]

private lemma setIntegral_abs_le_sqrt_mul_l2 {a b C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {ξ : ℝ → ℝ} (hξ : MemLp ξ 2 (volume.restrict (Ioo a b)))
    (hL2 : ∫ z in Ioo a b, ξ z ^ 2 ≤ C₀) {S : Set ℝ} (hS_sub : S ⊆ Ioo a b) :
    ∫ z in S, |ξ z| ≤ Real.sqrt C₀ * Real.sqrt (volume.real S) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hS_sub le_rfl)
  have hξS : MemLp ξ 2 (volume.restrict S) := hξ.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hξS1 : Integrable ξ (volume.restrict S) := hξS.integrable (by norm_num)
  have h_eLp : eLpNorm ξ 1 (volume.restrict S) ≤
      eLpNorm ξ 2 (volume.restrict S) * (volume.restrict S univ) ^ (1 / 1 - 1 / (2 : ℝ)) := by
    simpa [one_div] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hξS.aestronglyMeasurable
  have h1_eq : (∫ z in S, |ξ z|) = (eLpNorm ξ 1 (volume.restrict S)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hξS1.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hξS1.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have h2_le : (eLpNorm ξ 2 (volume.restrict S)).toReal ≤ Real.sqrt C₀ := by
    refine (Real.le_sqrt ENNReal.toReal_nonneg hC₀).mpr ?_
    rw [hξS.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, inv_eq_one_div,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (setIntegral_mono_set hξ.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hS_sub)).trans (by simpa only [Real.norm_eq_abs, sq_abs] using hL2)
  have hvol_eq : ((volume.restrict S univ) ^ (1 / 1 - 1 / (2 : ℝ))).toReal =
      Real.sqrt (volume.real S) := by
    have h12 : (1 : ℝ) / 1 - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, Measure.real, Real.sqrt_eq_rpow]
  rw [h1_eq, ← hvol_eq]
  have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top hξS.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top (volume.restrict S) univ))) h_eLp
  rw [ENNReal.toReal_mul] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right h2_le ENNReal.toReal_nonneg)

/-- Truncated recovery sequence with optimal `L^∞` jump bound (`Lemma LVtrunE`,
`main.tex:857–950`): given `(u, γ)` admissible with `‖u‖_{L^∞} ≤ K` and an approximating
sequence `(uSeq, γSeq)` in `W^{1,1}(a, b) × 𝓜(a, b)` with `uSeq → u` a.e. and in `L¹` and
`γSeq → γ` in the flat norm, there exists a modified admissible sequence `(uBar, γBar)` in
`W^{1,1}(a, b) × 𝓜(a, b)` with `γBar k = gBar k ℒ¹`, `E_{ε_k}(uBar_k, γBar_k) ≤ E_{ε_k}(u_k, γ_k)`,
`uBar_k → u` a.e. and in `L^q` for all `1 ≤ q < ∞`, `limsup ‖uBar_k - u‖_{L^∞} ≤ maxJump a b u`,
and `γBar_k → γ` in the flat norm whenever the energies are uniformly bounded. -/
theorem exists_truncated_recovery_limsup_maxJump {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (_hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (_hg : IntegrableOn g (Ioo a b) volume)
    (_hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (_hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {uSeq : ℕ → L1Ioo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)}
    (hadm : ∀ k, IsApproxAdmissible a b K (uSeq k) (γSeq k))
    (hu_ae_conv : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ (uSeq k : ℝ → ℝ) x) atTop (𝓝 ((u : ℝ → ℝ) x)))
    (hu_l1 : Tendsto uSeq atTop (𝓝 u))
    (hγ_flat : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γSeq k)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ))) :
    ∃ (uBar : ℕ → L1Ioo a b) (γBar : ℕ → SignedMeasure (Ioo a b))
      (uBarRep gBar : ℕ → ℝ → ℝ) (uR : ℝ → ℝ),
      BoundedVariationOn uR univ ∧
      (∀ x ∈ Ico a b, uR.rightLim x = uR x) ∧
      (uR =ᵐ[volume.restrict (Ioo a b)] u) ∧
      (∀ k, IsApproxAdmissible a b K (uBar k) (γBar k)) ∧
      (∀ k, γBar k = lebesgueDensityMeasure a b (gBar k)) ∧
      (∀ k, IntegrableOn (gBar k) (Ioo a b) volume) ∧
      (∀ k, uBarRep k =ᵐ[volume.restrict (Ioo a b)] uBar k) ∧
      (∀ k, AbsolutelyContinuousOnInterval (uBarRep k) a b) ∧
      (∀ k, ∀ x ∈ Icc a b, |uBarRep k x| ≤ K) ∧
      (∀ k, approxEnergy a b c₀ K (ε k) (uBar k) (γBar k) ≤
        approxEnergy a b c₀ K (ε k) (uSeq k) (γSeq k)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b),
        Tendsto (fun k ↦ (uBar k : ℝ → ℝ) x) atTop (𝓝 ((u : ℝ → ℝ) x))) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ (uBar k : ℝ → ℝ) x - (u : ℝ → ℝ) x) q
          (volume.restrict (Ioo a b))) atTop (𝓝 0)) ∧
      Tendsto uBar atTop (𝓝 u) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
        essSup (fun x ↦ ENNReal.ofReal |(uBar k : ℝ → ℝ) x - (u : ℝ → ℝ) x|)
            (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal (maxJump a b u + η) ∧
        ∀ x ∈ Ioo a b, |uBarRep k x - uR x| ≤ maxJump a b u + η) ∧
      ((∃ C₀ : ℝ, ∀ k, approxEnergy a b c₀ K (ε k) (uSeq k) (γSeq k) ≤ (C₀ : EReal)) →
        Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γBar k)) atTop
          (𝓝 (FlatMeasureIoo.ofSignedMeasure γ))) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  obtain ⟨uR, huR_bv, -, -, huR_rlim_all, huR_rc, huR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab hu
  obtain ⟨hK_nn, huR_bd⟩ := nonneg_and_abs_le_of_rc hab hK huR_rc huR_ae
  choose gSeq hgSeq_int hγSeq_eq hgSeq_l2 using
    fun k ↦ ((isApproxAdmissible_iff a b K _ _).mp (hadm k)).2.2
  have hw_seq (k : ℕ) : MemW11Ioo a b (uSeq k) := ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm k)).1
  have hK_seq (k : ℕ) : MemLinftyLe a b K (uSeq k) :=
    ((isApproxAdmissible_iff _ _ _ _ _).mp (hadm k)).2.1
  choose uSeqRep huSeqRep_cont huSeqRep_ae _ _ _ huSeqRep_K using
    fun k ↦ exists_continuous_rep_of_memW11Ioo hab (hw_seq k)
  have huSeqRep_ac (k : ℕ) : AbsolutelyContinuousOnInterval (uSeqRep k) a b :=
    ac_of_continuous_ae_eq_memW11Ioo hab (hw_seq k) (huSeqRep_cont k) (huSeqRep_ae k)
  have huSeqRep_K_icc (k : ℕ) : ∀ z ∈ Icc a b, |uSeqRep k z| ≤ K :=
    fun z _ ↦ (huSeqRep_K k K (hK_seq k)).2 z
  have huSeqRep_ae_conv : ∀ᵐ z ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ uSeqRep k z) atTop (𝓝 (uR z)) := by
    filter_upwards [hu_ae_conv, huR_ae, ae_all_iff.mpr huSeqRep_ae] with z hzc hzu hzs
    rw [hzu]; exact hzc.congr fun k ↦ (hzs k).symm
  have hosc (n : ℕ) := exists_bv_oscillation_bound_Ioo hab hu huR_bv (fun x _ ↦ huR_rlim_all x)
    huR_ae (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  choose δ_n hδ_pos hδ_le hδ_osc hδ_cell using hosc
  choose m_n x_n hm_n hx0_n hx_end_n hx_mono_n hx_mesh_n hx_pt_n using
    fun n ↦ exists_mesh_partition_ae_convergent hab (hδ_pos n) huSeqRep_ae_conv
  have hu_meas : TendstoInMeasure (volume.restrict (Ioo a b)) (fun k ↦ uSeqRep k) atTop uR :=
    TendstoInMeasure.congr' (Eventually.of_forall fun k ↦ (huSeqRep_ae k).symm)
      huR_ae.symm (tendstoInMeasure_of_tendsto_Lp hu_l1)
  let P_lvl (n k : ℕ) : Prop :=
    volume.restrict (Ioo a b) {z | 1 / ((n : ℝ) + 1) ≤ |uSeqRep k z - uR z|} ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      (∀ i : Fin (m_n n),
        |uSeqRep k (x_n n (i.1 + 1)) - uR (x_n n (i.1 + 1))| < 1 / ((n : ℝ) + 1)) ∧
      x_n n 1 - a < 1 / ((n : ℝ) + 1) ∧ b - x_n n (m_n n) < 1 / ((n : ℝ) + 1)
  have hP_ev (n : ℕ) : ∀ᶠ k in atTop, P_lvl n k := by
    have hη_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ k in atTop,
        volume.restrict (Ioo a b) {z | 1 / ((n : ℝ) + 1) ≤ |uSeqRep k z - uR z|} ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      refine ((tendsto_order.mp (hu_meas (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        (ENNReal.ofReal_pos.mpr hη_pos))).2 (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        (ENNReal.ofReal_pos.mpr hη_pos)).mono fun k hk ↦ le_of_lt ?_
      convert hk using 2; ext z; simp only [mem_ofPred_eq, edist_dist, Real.dist_eq]
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
    have h2 : ∀ᶠ k in atTop, ∀ i : Fin (m_n n),
        |uSeqRep k (x_n n (i.1 + 1)) - uR (x_n n (i.1 + 1))| < 1 / ((n : ℝ) + 1) := by
      rw [eventually_all]; intro i
      filter_upwards [(tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp
        (hx_pt_n n i).2)).2 (1 / ((n : ℝ) + 1)) hη_pos] with k hk
      simpa only [Real.norm_eq_abs] using hk
    have h3 : x_n n 1 - a < 1 / ((n : ℝ) + 1) := by
      have hm0 := hx_mesh_n n 0 (Nat.zero_le _); rw [hx0_n n] at hm0; linarith [hδ_le n]
    have h4 : b - x_n n (m_n n) < 1 / ((n : ℝ) + 1) := by
      have hmm := hx_mesh_n n (m_n n) le_rfl; rw [hx_end_n n] at hmm; linarith [hδ_le n]
    filter_upwards [h1, h2] with k hk1 hk2 using ⟨hk1, hk2, h3, h4⟩
  obtain ⟨K₀, hK₀_mono, hK₀_spec⟩ := exists_strictAnti_eps_levels hP_ev
  let lvl : ℕ → ℕ := fun k ↦ levelOfIndex K₀ hK₀_mono k
  let uBarRep : ℕ → ℝ → ℝ := fun k z ↦ if k < K₀ 0 then uSeqRep k z else
    partitionClamp (x_n (lvl k)) (m_n (lvl k)) (uSeqRep k) (4 / ((lvl k : ℝ) + 1)) K z
  have huBarRep_ac (k : ℕ) : AbsolutelyContinuousOnInterval (uBarRep k) a b := by
    dsimp [uBarRep]; split_ifs
    · exact huSeqRep_ac k
    · exact (partitionClamp_props (by positivity) (hm_n _) (hx0_n _) (hx_end_n _) (hx_mono_n _)
        (huSeqRep_ac k) (huSeqRep_K_icc k)).1
  have huBarRep_K (k : ℕ) : ∀ z ∈ Icc a b, |uBarRep k z| ≤ K := by
    dsimp [uBarRep]; split_ifs
    · exact huSeqRep_K_icc k
    · exact (partitionClamp_props (by positivity) (hm_n _) (hx0_n _) (hx_end_n _) (hx_mono_n _)
        (huSeqRep_ac k) (huSeqRep_K_icc k)).2.1
  have huBarRep_deriv (k : ℕ) : deriv (uBarRep k) =ᵐ[volume.restrict (Ioo a b)]
      {z | uBarRep k z = uSeqRep k z}.indicator (deriv (uSeqRep k)) := by
    dsimp [uBarRep]; split_ifs with hk0
    · filter_upwards with z; simp
    · exact (partitionClamp_props (by positivity) (hm_n _) (hx0_n _) (hx_end_n _) (hx_mono_n _)
        (huSeqRep_ac k) (huSeqRep_K_icc k)).2.2.1
  have huBarRep_int (k : ℕ) : IntegrableOn (uBarRep k) (Ioo a b) volume :=
    (((by simpa [uIcc_of_le hab.le] using (huBarRep_ac k).continuousOn :
      ContinuousOn (uBarRep k) (Icc a b))).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
  let uBar : ℕ → L1Ioo a b :=
    fun k ↦ (memLp_one_iff_integrable.mpr (huBarRep_int k)).toLp (uBarRep k)
  have huBar_ae (k : ℕ) : uBarRep k =ᵐ[volume.restrict (Ioo a b)] uBar k :=
    (memLp_one_iff_integrable.mpr (huBarRep_int k)).coeFn_toLp.symm
  have huBar_w11 (k : ℕ) : MemW11Ioo a b (uBar k) :=
    (memW11Ioo_iff_exists_absolutelyContinuous hab).mpr ⟨uBarRep k, huBarRep_ac k,
      (bvDeriv_of_absolutelyContinuousOnInterval hab (huBarRep_ac k)).2.1, huBar_ae k⟩
  have huBar_K (k : ℕ) : MemLinftyLe a b K (uBar k) := by
    rw [memLinftyLe_iff]
    filter_upwards [(huBar_ae k).symm, ae_restrict_mem measurableSet_Ioo] with z hzu hz_ioo
    rw [hzu]; exact huBarRep_K k z (Ioo_subset_Icc_self hz_ioo)
  let gBar : ℕ → ℝ → ℝ := fun k z ↦
    if z ∈ Ioo a b ∧ uBarRep k z = uSeqRep k z then gSeq k z else 0
  let γBar : ℕ → SignedMeasure (Ioo a b) := fun k ↦ lebesgueDensityMeasure a b (gBar k)
  have hS_meas (k : ℕ) : MeasurableSet (Ioo a b ∩ {z | uBarRep k z = uSeqRep k z}) := by
    have hcont : ContinuousOn (fun z ↦ uBarRep k z - uSeqRep k z) (Icc a b) :=
      (by simpa [uIcc_of_le hab.le] using (huBarRep_ac k).continuousOn :
        ContinuousOn (uBarRep k) (Icc a b)).sub
        (by simpa [uIcc_of_le hab.le] using (huSeqRep_ac k).continuousOn)
    have hcl := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton (t := {0}))
    have hinter : Ioo a b ∩ {z | uBarRep k z = uSeqRep k z} =
        Ioo a b ∩ (Icc a b ∩ (fun z ↦ uBarRep k z - uSeqRep k z) ⁻¹' {0}) := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Ioo_subset_Icc_self h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hinter]; exact measurableSet_Ioo.inter hcl.measurableSet
  have hgBar_eq_ind (k : ℕ) :
      gBar k = (Ioo a b ∩ {z | uBarRep k z = uSeqRep k z}).indicator (gSeq k) :=
    funext fun z ↦ by
      dsimp [gBar]; by_cases h : z ∈ Ioo a b ∧ uBarRep k z = uSeqRep k z
      · rw [ite_eq_left h, indicator_of_mem h]
      · rw [ite_eq_right h, indicator_of_notMem h]
  have hgBar_int (k : ℕ) : IntegrableOn (gBar k) (Ioo a b) volume := by
    rw [hgBar_eq_ind k]; exact (hgSeq_int k).indicator (hS_meas k)
  have hderiv_diff_ae (k : ℕ) :
      (fun z ↦ bvACDeriv a b (uBar k) z - gBar k z) =ᵐ[volume.restrict (Ioo a b)]
        (Ioo a b ∩ {z | uBarRep k z = uSeqRep k z}).indicator
          (fun z ↦ bvACDeriv a b (uSeq k) z - gSeq k z) := by
    filter_upwards [(MemW11Ioo.deriv_ae_eq_bvACDeriv hab (huBarRep_ac k) (huBar_ae k)).symm,
      (MemW11Ioo.deriv_ae_eq_bvACDeriv hab (huSeqRep_ac k) (huSeqRep_ae k)).symm,
      huBarRep_deriv k, ae_restrict_mem measurableSet_Ioo] with z hz1 hz2 hdw hz_ioo
    rw [hz1, hdw, hgBar_eq_ind k]
    by_cases heq : uBarRep k z = uSeqRep k z
    · rw [indicator_of_mem heq,
        indicator_of_mem (show z ∈ Ioo a b ∩ {z | uBarRep k z = uSeqRep k z} from ⟨hz_ioo, heq⟩),
        indicator_of_mem (show z ∈ Ioo a b ∩ {z | uBarRep k z = uSeqRep k z} from ⟨hz_ioo, heq⟩),
        hz2]
    · have hnm : z ∉ Ioo a b ∩ {z | uBarRep k z = uSeqRep k z} := fun h ↦ heq h.2
      rw [indicator_of_notMem heq, indicator_of_notMem hnm, indicator_of_notMem hnm, sub_zero]
  have hgBar_l2 (k : ℕ) : MemLp (fun z ↦ bvACDeriv a b (uBar k) z - gBar k z) 2
      (volume.restrict (Ioo a b)) :=
    MemLp.ae_eq (hderiv_diff_ae k).symm ((hgSeq_l2 k).indicator (hS_meas k).nullMeasurableSet)
  have hadm_bar (k : ℕ) : IsApproxAdmissible a b K (uBar k) (γBar k) :=
    ⟨huBar_w11 k, huBar_K k, gBar k, hgBar_int k, rfl, hgBar_l2 k⟩
  have hE_le (k : ℕ) : approxEnergy a b c₀ K (ε k) (uBar k) (γBar k) ≤
      approxEnergy a b c₀ K (ε k) (uSeq k) (γSeq k) := by
    rw [approxEnergy_eq_of_admissible hc₀ (hε_pos k) (huBar_w11 k) (huBar_K k) (hgBar_int k)
        (hgBar_l2 k),
      hγSeq_eq k, approxEnergy_eq_of_admissible hc₀ (hε_pos k) (hw_seq k) (hK_seq k)
        (hgSeq_int k) (hgSeq_l2 k), EReal.coe_le_coe_iff]
    have hae_sq : (fun z ↦ (bvACDeriv a b (uBar k) z - gBar k z) ^ 2)
        =ᵐ[volume.restrict (Ioo a b)] fun z ↦
          ((Ioo a b ∩ {z | uBarRep k z = uSeqRep k z}).indicator
            (fun y ↦ bvACDeriv a b (uSeq k) y - gSeq k y) z) ^ 2 :=
      (hderiv_diff_ae k).mono fun _ hz ↦ congrArg (· ^ 2) hz
    have hsq_le : (∫ z in Ioo a b, (bvACDeriv a b (uBar k) z - gBar k z) ^ 2) ≤
        ∫ z in Ioo a b, (bvACDeriv a b (uSeq k) z - gSeq k z) ^ 2 := by
      rw [integral_congr_ae hae_sq]
      refine setIntegral_mono ((hgBar_l2 k).integrable_sq.congr hae_sq)
        (hgSeq_l2 k).integrable_sq fun z ↦ ?_
      by_cases hz : z ∈ Ioo a b ∩ {z | uBarRep k z = uSeqRep k z}
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, sq, mul_zero]; exact sq_nonneg _
    have hnavg_le : ∀ z, nonlocalAvg a b (ε k) (gBar k) z ≤ nonlocalAvg a b (ε k) (gSeq k) z :=
      fun z ↦ by
        rw [nonlocalAvg_def, nonlocalAvg_def]
        refine mul_le_mul_of_nonneg_left (setIntegral_mono
          (IntegrableOn.mono_set (hgBar_int k).norm (nonlocalWindow_def a b (ε k) z ▸
            inter_subset_right))
          (IntegrableOn.mono_set (hgSeq_int k).norm (nonlocalWindow_def a b (ε k) z ▸
            inter_subset_right))
          fun y ↦ by dsimp [gBar]; split_ifs <;> simp [abs_nonneg])
          (inv_nonneg.mpr measureReal_nonneg)
    have hF_le : (∫ z in Ioo a b, cohesiveF c₀ (ε k * nonlocalAvg a b (ε k) (gBar k) z)) ≤
        ∫ z in Ioo a b, cohesiveF c₀ (ε k * nonlocalAvg a b (ε k) (gSeq k) z) :=
      setIntegral_mono
        (integrableOn_cohesiveF_nonlocalAvg hab (hε_pos k) (hgBar_int k) Ioo_subset_Icc_self)
        (integrableOn_cohesiveF_nonlocalAvg hab (hε_pos k) (hgSeq_int k) Ioo_subset_Icc_self)
        fun z ↦ monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left (hnavg_le z) (hε_pos k).le)
    exact add_le_add hsq_le (mul_le_mul_of_nonneg_left hF_le (inv_nonneg.mpr (hε_pos k).le))
  have hxK_fn (k n j : ℕ) (hj : j ≤ m_n n) : |uSeqRep k (x_n n j)| ≤ K :=
    huSeqRep_K_icc k (x_n n j)
      ⟨hx0_n n ▸ monotone_of_succ_lt (hx_mono_n n) (Nat.zero_le _) (by omega),
       hx_end_n n ▸ monotone_of_succ_lt (hx_mono_n n) (by omega) le_rfl⟩
  have hcell_data (k n i : ℕ) (hk : K₀ n ≤ k) (hi1 : 1 ≤ i) (him : i + 1 ≤ m_n n)
      {z : ℝ} (hzi : z ∈ Icc (x_n n i) (x_n n (i + 1))) :
      let w := cellClamp (x_n n) (uSeqRep k) (4 / ((n : ℝ) + 1)) K i z
      |w - uR z| ≤ |uSeqRep k z - uR z| ∧
      |w - uR z| < maxJump a b u + 9 / ((n : ℝ) + 1) ∧
      (|uSeqRep k z - uR z| < 1 / ((n : ℝ) + 1) → w = uSeqRep k z) := by
    have hP := hK₀_spec n k hk
    let i₁ : Fin (m_n n) := ⟨i - 1, by omega⟩; let i₂ : Fin (m_n n) := ⟨i, by omega⟩
    have hi1_eq : i₁.1 + 1 = i := by dsimp [i₁]; omega
    have hpt1 := (hx_pt_n n i₁).1; rw [hi1_eq] at hpt1
    have hpt2 := (hx_pt_n n i₂).1
    have hk1 := hP.2.1 i₁; rw [hi1_eq] at hk1
    have hk2 := hP.2.1 i₂
    have hosc_d : |uR (x_n n i) - uR (x_n n (i + 1))| <
        maxJump a b u + 2 * (1 / ((n : ℝ) + 1)) :=
      hδ_osc n (x_n n i) hpt1 (x_n n (i + 1)) hpt2 (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx_mono_n n i (by omega)))]
        exact hx_mesh_n n i (by omega))
    have hcell_d := hδ_cell n (x_n n i) hpt1 (x_n n (i + 1)) hpt2
      (hx_mono_n n i (by omega)).le (hx_mesh_n n i (by omega)) z hzi
    have hz_ioo : z ∈ Ioo a b := ⟨hpt1.1.trans_le hzi.1, hzi.2.trans_lt hpt2.2⟩
    have hres := cellClamp_est hi1 him (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hK_nn
      (hxK_fn k n) (huSeqRep_K_icc k z (Ioo_subset_Icc_self hz_ioo)) (huR_bd z hz_ioo)
      hk1 hk2 hosc_d hcell_d
    rw [show 4 * (1 / ((n : ℝ) + 1)) = 4 / ((n : ℝ) + 1) by ring,
      show 9 * (1 / ((n : ℝ) + 1)) = 9 / ((n : ℝ) + 1) by ring] at hres
    exact hres
  have hLinf_est : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      ∀ z ∈ Ioo a b, |uBarRep k z - uR z| ≤ maxJump a b u + η := by
    intro η hη; obtain ⟨N, hN⟩ := exists_nat_gt (9 / η)
    have hN9 : 9 / ((N : ℝ) + 1) ≤ η := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [(div_lt_iff₀ hη).mp (hN.trans (lt_add_one _))])
    filter_upwards [Filter.eventually_ge_atTop (K₀ N)] with k hk
    have hk0 : K₀ 0 ≤ k := (hK₀_mono.monotone (Nat.zero_le N)).trans hk
    set n := lvl k
    have h9_le : 9 / ((n : ℝ) + 1) ≤ η :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (ge_levelOfIndex_of_ge hK₀_mono hk) 1)).trans hN9
    have hkn : K₀ n ≤ k := levelOfIndex_ge hK₀_mono hk0
    have hP := hK₀_spec n k hkn
    have hbar_eq : uBarRep k = partitionClamp (x_n n) (m_n n) (uSeqRep k) (4 / ((n : ℝ) + 1)) K :=
      funext fun _ ↦ ite_eq_right (not_lt.mpr hk0)
    have h_bd_le : 3 * (1 / ((n : ℝ) + 1)) ≤ 9 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) this.le
    intro z hz_ioo
    by_cases hz1 : z ≤ x_n n 1
    · rw [hbar_eq, partitionClamp_first_cell hz1]
      have hpt1 := (hx_pt_n n ⟨0, hm_n n⟩).1; change x_n n 1 ∈ Ioo a b at hpt1
      have hk1 := hP.2.1 ⟨0, hm_n n⟩
      change |uSeqRep k (x_n n 1) - uR (x_n n 1)| < 1 / ((n : ℝ) + 1) at hk1
      have hm0 := hx_mesh_n n 0 (Nat.zero_le _); rw [hx0_n n] at hm0
      have hosc1 := hδ_osc n (x_n n 1) hpt1 z hz_ioo
        (by rw [abs_of_nonneg (sub_nonneg.mpr hz1)]; linarith [hz_ioo.1])
      have htri : |uSeqRep k (x_n n 1) - uR z| ≤
          |uSeqRep k (x_n n 1) - uR (x_n n 1)| + |uR (x_n n 1) - uR z| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (uSeqRep k (x_n n 1) - uR (x_n n 1)) (uR (x_n n 1) - uR z)
      linarith
    · by_cases hzm : x_n n (m_n n) ≤ z
      · rw [hbar_eq, partitionClamp_last_cell (hm_n n) (hx_mono_n n) hzm]
        let im : Fin (m_n n) := ⟨m_n n - 1, Nat.sub_lt (hm_n n) zero_lt_one⟩
        have hsub : im.1 + 1 = m_n n := Nat.sub_add_cancel (hm_n n)
        have hptm := (hx_pt_n n im).1; rw [hsub] at hptm
        have hkm := hP.2.1 im; rw [hsub] at hkm
        have hmm := hx_mesh_n n (m_n n) le_rfl; rw [hx_end_n n] at hmm
        have hoscm := hδ_osc n (x_n n (m_n n)) hptm z hz_ioo
          (by rw [abs_of_nonpos (sub_nonpos.mpr hzm), neg_sub]; linarith [hz_ioo.2])
        have htri : |uSeqRep k (x_n n (m_n n)) - uR z| ≤
            |uSeqRep k (x_n n (m_n n)) - uR (x_n n (m_n n))| +
              |uR (x_n n (m_n n)) - uR z| := by
          simpa only [sub_add_sub_cancel] using abs_add_le
            (uSeqRep k (x_n n (m_n n)) - uR (x_n n (m_n n))) (uR (x_n n (m_n n)) - uR z)
        linarith
      · rcases locate_cell_Icc (hm_n n) (not_le.mp hz1).le (not_le.mp hzm).le with
            rfl | ⟨i, hi1, him, hzi⟩
        · exact absurd le_rfl hz1
        · rw [hbar_eq, partitionClamp_eq_cellClamp (hx_mono_n n) (by positivity) (hxK_fn k n)
            hi1 him hzi]
          exact ((hcell_data k n i hkn hi1 him hzi).2.1).le.trans (add_le_add_right h9_le _)
  have hbad_vol_tend : Tendsto (fun k ↦
      volume.restrict (Ioo a b) {z | uBarRep k z ≠ uSeqRep k z}) atTop (𝓝 0) := by
    have hupper : ∀ᶠ k in atTop, volume.restrict (Ioo a b) {z | uBarRep k z ≠ uSeqRep k z} ≤
        ENNReal.ofReal (3 / ((lvl k : ℝ) + 1)) := by
      filter_upwards [Filter.eventually_ge_atTop (K₀ 0)] with k hk0
      set n := lvl k; have hkn := levelOfIndex_ge hK₀_mono hk0; have hP := hK₀_spec n k hkn
      have hbar_eq : uBarRep k = partitionClamp (x_n n) (m_n n) (uSeqRep k) (4 / ((n : ℝ) + 1)) K :=
        funext fun _ ↦ ite_eq_right (not_lt.mpr hk0)
      have hsub_bad : Ioo a b ∩ {z | uBarRep k z ≠ uSeqRep k z} ⊆
          {z ∈ Ioo a b | 1 / ((n : ℝ) + 1) ≤ |uSeqRep k z - uR z|} ∪
            Ioo a (x_n n 1) ∪ Ioo (x_n n (m_n n)) b := fun z ⟨hz_ioo, hne⟩ ↦ by
        rw [hbar_eq] at hne
        rcases (partitionClamp_props (by positivity) (hm_n n) (hx0_n n) (hx_end_n n)
          (hx_mono_n n) (huSeqRep_ac k) (huSeqRep_K_icc k)).2.2.2 ⟨hz_ioo, hne⟩ with
          (hfirst | hlast) | hmid
        · exact Or.inl (Or.inr hfirst)
        · exact Or.inr hlast
        · left; left; obtain ⟨i, hi_mem, hi_ne⟩ := mem_iUnion.mp hmid
          refine ⟨hz_ioo, ?_⟩; by_contra hlt; push Not at hlt
          rw [partitionClamp_eq_cellClamp (hx_mono_n n) (by positivity) (hxK_fn k n)
            (Nat.le_add_left 1 i.1) (by omega) hi_mem] at hi_ne
          exact hi_ne ((hcell_data k n (i.1 + 1) hkn (Nat.le_add_left 1 i.1) (by omega)
            hi_mem).2.2 hlt)
      rw [Measure.restrict_apply' measurableSet_Ioo, inter_comm]
      have h1 : volume {z ∈ Ioo a b | 1 / ((n : ℝ) + 1) ≤ |uSeqRep k z - uR z|} ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        have := hP.1
        rwa [Measure.restrict_apply' measurableSet_Ioo, show {z | 1 / ((n : ℝ) + 1) ≤
            |uSeqRep k z - uR z|} ∩ Ioo a b = {z ∈ Ioo a b | 1 / ((n : ℝ) + 1) ≤
            |uSeqRep k z - uR z|} from by ext z; simp [and_comm]] at this
      have h2 : volume (Ioo a (x_n n 1)) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal hP.2.2.1.le
      have h3 : volume (Ioo (x_n n (m_n n)) b) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal hP.2.2.2.le
      have hsum_le : volume {z ∈ Ioo a b | 1 / ((n : ℝ) + 1) ≤ |uSeqRep k z - uR z|} +
          volume (Ioo a (x_n n 1)) + volume (Ioo (x_n n (m_n n)) b) ≤
          ENNReal.ofReal (3 / ((n : ℝ) + 1)) := by
        refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      exact (measure_mono hsub_bad).trans
        (((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans hsum_le)
    have hlvl_tend : Tendsto (fun k ↦ ENNReal.ofReal (3 / ((lvl k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      have hinv : Tendsto (fun n : ℕ ↦ 3 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
      exact hinv.comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨K₀ N, fun _ hk ↦ ge_levelOfIndex_of_ge hK₀_mono hk⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlvl_tend
      (Eventually.of_forall fun _ ↦ zero_le) hupper
  have huBarRep_ae_conv : ∀ᵐ z ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ uBarRep k z) atTop (𝓝 (uR z)) := by
    filter_upwards [huSeqRep_ae_conv, ae_restrict_mem measurableSet_Ioo] with z hz_seq hz_ioo
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]; rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
      (tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp hz_seq)).2 η hη
    obtain ⟨N₃₁, hN₃₁⟩ := exists_nat_gt (1 / (z - a))
    obtain ⟨N₃₂, hN₃₂⟩ := exists_nat_gt (1 / (b - z))
    refine ⟨max N₁ (K₀ (max N₃₁ N₃₂)), fun k hk ↦ ?_⟩
    have hkN₁ : N₁ ≤ k := (le_max_left _ _).trans hk
    have hkK : K₀ (max N₃₁ N₃₂) ≤ k := (le_max_right _ _).trans hk
    have hk0 : K₀ 0 ≤ k := (hK₀_mono.monotone (Nat.zero_le _)).trans hkK
    set n := lvl k; have hlvl_ge := ge_levelOfIndex_of_ge hK₀_mono hkK
    have ha_gt : 1 / ((n : ℝ) + 1) < z - a := (one_div_lt (sub_pos.mpr hz_ioo.1)
      (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp (hN₃₁.trans_le (by
        exact_mod_cast ((le_max_left N₃₁ N₃₂).trans hlvl_ge).trans (Nat.le_succ _)))
    have hb_gt : 1 / ((n : ℝ) + 1) < b - z := (one_div_lt (sub_pos.mpr hz_ioo.2)
      (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp (hN₃₂.trans_le (by
        exact_mod_cast ((le_max_right N₃₁ N₃₂).trans hlvl_ge).trans (Nat.le_succ _)))
    have hx1_lt : x_n n 1 < z := by
      have hm0 := hx_mesh_n n 0 (Nat.zero_le _); rw [hx0_n n] at hm0; linarith [hδ_le n]
    have hxm_lt : z < x_n n (m_n n) := by
      have hmm := hx_mesh_n n (m_n n) le_rfl; rw [hx_end_n n] at hmm; linarith [hδ_le n]
    have hbar_eq : uBarRep k = partitionClamp (x_n n) (m_n n) (uSeqRep k) (4 / ((n : ℝ) + 1)) K :=
      funext fun _ ↦ ite_eq_right (not_lt.mpr hk0)
    rcases locate_cell_Icc (hm_n n) hx1_lt.le hxm_lt.le with hzx | ⟨i, hi1, him, hzi⟩
    · exact absurd hzx hx1_lt.ne'
    · have hle := (hcell_data k n i (levelOfIndex_ge hK₀_mono hk0) hi1 him hzi).1
      rw [hbar_eq, partitionClamp_eq_cellClamp (hx_mono_n n) (by positivity) (hxK_fn k n)
        hi1 him hzi]
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hle.trans_lt
        (by simpa [Real.norm_eq_abs] using hN₁ k hkN₁)
  have huBar_ae_conv : ∀ᵐ z ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ (uBar k : ℝ → ℝ) z) atTop (𝓝 ((u : ℝ → ℝ) z)) := by
    filter_upwards [huBarRep_ae_conv, huR_ae, ae_all_iff.mpr huBar_ae] with z hz_conv hz_uR hz_bar
    rw [← hz_uR]; exact hz_conv.congr fun k ↦ hz_bar k
  have huBar_lq : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
      Tendsto (fun k ↦ eLpNorm (fun z ↦ (uBar k : ℝ → ℝ) z - (u : ℝ → ℝ) z) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
    intro q _ hq_top; let C_bd : ℝ≥0 := ⟨2 * K, by positivity⟩
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hq_top (C := C_bd)
      (Eventually.of_forall fun k ↦ Lp.aestronglyMeasurable (uBar k))
      (memLp_const (1 : ℝ)) ?_ huBar_ae_conv
    refine Eventually.of_forall fun k ↦ ?_
    filter_upwards [(huBar_ae k).symm, huR_ae.symm, ae_restrict_mem measurableSet_Ioo] with
      z hzb hzu hz_ioo
    simp only [eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.coe_nnreal_eq]
    refine ENNReal.ofReal_le_ofReal ?_; rw [hzb, hzu]
    exact (abs_sub _ _).trans (by
      change _ ≤ 2 * K; linarith [huBarRep_K k z (Ioo_subset_Icc_self hz_ioo), huR_bd z hz_ioo])
  have huBar_l1 : Tendsto uBar atTop (𝓝 u) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']; exact huBar_lq 1 le_rfl ENNReal.one_ne_top
  have hLinf_essSup : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      essSup (fun z ↦ ENNReal.ofReal |(uBar k : ℝ → ℝ) z - (u : ℝ → ℝ) z|)
          (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal (maxJump a b u + η) ∧
        ∀ z ∈ Ioo a b, |uBarRep k z - uR z| ≤ maxJump a b u + η := by
    intro η hη; filter_upwards [hLinf_est η hη] with k hk
    refine ⟨essSup_le_of_ae_le _ ?_, hk⟩
    filter_upwards [(huBar_ae k).symm, huR_ae.symm, ae_restrict_mem measurableSet_Ioo] with
      z hzb hzu hz_ioo
    rw [hzb, hzu]; exact ENNReal.ofReal_le_ofReal (hk z hz_ioo)
  have hγBar_flat : (∃ C₀ : ℝ, ∀ k, approxEnergy a b c₀ K (ε k) (uSeq k) (γSeq k) ≤ (C₀ : EReal)) →
      Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γBar k)) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
    rintro ⟨C₀, hC₀⟩
    have hL2_seq_bd (k : ℕ) :
        (∫ z in Ioo a b, (bvACDeriv a b (uSeq k) z - gSeq k z) ^ 2) ≤ C₀ := by
      have hk := hC₀ k
      rw [hγSeq_eq k, approxEnergy_eq_of_admissible hc₀ (hε_pos k) (hw_seq k) (hK_seq k)
        (hgSeq_int k) (hgSeq_l2 k), EReal.coe_le_coe_iff] at hk
      have hnn2 : 0 ≤ (ε k)⁻¹ *
          ∫ x in Ioo a b, cohesiveF c₀ (ε k * nonlocalAvg a b (ε k) (gSeq k) x) :=
        mul_nonneg (inv_nonneg.mpr (hε_pos k).le) (integral_nonneg fun x ↦
          cohesiveF_nonneg hc₀ (mul_nonneg (hε_pos k).le (nonlocalAvg_nonneg _ _ _ _ x)))
      linarith
    have hC₀_nn : 0 ≤ C₀ :=
      (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ∫ z in Ioo a b,
        (bvACDeriv a b (uSeq 0) z - gSeq 0 z) ^ 2).trans (hL2_seq_bd 0)
    have hdiff_flat : Tendsto (fun k ↦ flatNormIoo a b (γBar k - γSeq k)) atTop (𝓝 0) := by
      let u1_term (k : ℕ) : ℝ := ∫ z in Ioo a b, |(uBar k : ℝ → ℝ) z - (uSeq k : ℝ → ℝ) z|
      let u2_term (k : ℕ) : ℝ := Real.sqrt C₀ *
        Real.sqrt (volume.real (Ioo a b ∩ {z | uBarRep k z ≠ uSeqRep k z}))
      have hu1_tend : Tendsto u1_term atTop (𝓝 0) := by
        have hl1_sub : Tendsto (fun k ↦ ‖uBar k - uSeq k‖) atTop (𝓝 0) := by
          simpa using tendsto_iff_norm_sub_tendsto_zero.mp (huBar_l1.sub hu_l1)
        refine hl1_sub.congr fun k ↦ ?_; rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae ((Lp.coeFn_sub (uBar k) (uSeq k)).mono fun z hz ↦ by
          dsimp only; rw [hz, Pi.sub_apply, Real.norm_eq_abs])
      have hu2_tend : Tendsto u2_term atTop (𝓝 0) := by
        have hvol_real : Tendsto (fun k ↦
            volume.real (Ioo a b ∩ {z | uBarRep k z ≠ uSeqRep k z})) atTop (𝓝 0) := by
          have hm_eq (k : ℕ) : volume.real (Ioo a b ∩ {z | uBarRep k z ≠ uSeqRep k z}) =
              (volume.restrict (Ioo a b) {z | uBarRep k z ≠ uSeqRep k z}).toReal := by
            rw [Measure.real, Measure.restrict_apply' measurableSet_Ioo, inter_comm]
          simp_rw [hm_eq]; rw [← ENNReal.toReal_zero]
          exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbad_vol_tend
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hvol_real).const_mul (Real.sqrt C₀)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hu1_tend.add hu2_tend) (fun _ ↦ flatNormIoo_nonneg _) fun k ↦ ?_
      refine (flatNormIoo_admissible_sub_trunc (huBar_w11 k).memBV (hgBar_int k) rfl
        (hw_seq k).memBV (hgSeq_int k) (hγSeq_eq k)
        (huBar_w11 k).bvSingularPart_eq_zero (hw_seq k).bvSingularPart_eq_zero).trans
        (add_le_add le_rfl ?_)
      let S := Ioo a b ∩ {z | uBarRep k z ≠ uSeqRep k z}
      have hS_eq : S = Ioo a b \ (Ioo a b ∩ {z | uBarRep k z = uSeqRep k z}) := by
        ext z; simp only [S, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, ne_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h3⟩ ↦ h2 h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩⟩
      have hS_meas : MeasurableSet S := hS_eq ▸ measurableSet_Ioo.diff (hS_meas k)
      have hae_diff : (fun z ↦ |(bvACDeriv a b (uBar k) z - gBar k z) -
          (bvACDeriv a b (uSeq k) z - gSeq k z)|) =ᵐ[volume.restrict (Ioo a b)]
          S.indicator (fun z ↦ |bvACDeriv a b (uSeq k) z - gSeq k z|) := by
        filter_upwards [hderiv_diff_ae k, ae_restrict_mem measurableSet_Ioo] with z hz hz_ioo
        rw [hz]
        by_cases heq : uBarRep k z = uSeqRep k z
        · have hm : z ∈ Ioo a b ∩ {z | uBarRep k z = uSeqRep k z} := ⟨hz_ioo, heq⟩
          have hnm : z ∉ S := fun h : z ∈ S ↦ h.2 heq
          rw [indicator_of_mem hm, sub_self, abs_zero, indicator_of_notMem hnm]
        · have hm : z ∈ S := ⟨hz_ioo, heq⟩
          have hnm : z ∉ Ioo a b ∩ {z | uBarRep k z = uSeqRep k z} := fun h ↦ heq h.2
          rw [indicator_of_notMem hnm, zero_sub, abs_neg, indicator_of_mem hm]
      rw [integral_congr_ae hae_diff, setIntegral_indicator hS_meas,
        inter_eq_right.mpr inter_subset_left]
      exact setIntegral_abs_le_sqrt_mul_l2 hC₀_nn (hgSeq_l2 k) (hL2_seq_bd k)
        inter_subset_left
    rw [tendsto_flatMeasureIoo_iff]; rw [tendsto_flatMeasureIoo_iff] at hγ_flat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff_flat.add hγ_flat) (fun _ ↦ flatNormIoo_nonneg _) fun k ↦ ?_
    rw [show γBar k - γ = (γBar k - γSeq k) + (γSeq k - γ) by abel]; exact flatNormIoo_add_le _ _
  exact ⟨uBar, γBar, uBarRep, gBar, uR, huR_bv, fun x _ ↦ huR_rlim_all x, huR_ae,
    hadm_bar, fun _ ↦ rfl, hgBar_int, huBar_ae, huBarRep_ac, huBarRep_K, hE_le,
    huBar_ae_conv, huBar_lq, huBar_l1, hLinf_essSup, hγBar_flat⟩

end Papers.arxiv_2106_06470
