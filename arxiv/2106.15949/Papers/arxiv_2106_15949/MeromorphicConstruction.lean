module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15949.Defs

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Meromorphic Construction with Prescribed Simple Poles

This module formalizes the construction of a meromorphic function in the half-plane
$\Re z > \alpha$ with prescribed simple poles and nonzero integer residues in the vertical strip
$\alpha < \Re z < 1$, together with inverse-quadratic decay on $\Re z > 1$, following I. Bochkov
and R. Romanov, *On zeroes and poles of Helson zeta functions* (`arXiv:2106.15949`).

We prove the construction directly in the general setting where the pole set has no accumulation
points off the vertical line $\Re z = \alpha$ (`HasNoAccPtOffLine α S`), obtaining the case of
no accumulation points at finite distance (`HasNoFiniteAccPt S`) as an immediate corollary.

## Main declarations

- `Papers.arxiv_2106_15949.auxRat`: the auxiliary rational function
  $g_{z_0}(z) = (z - z_0)^{-1} (z - z_0 + 1)^{-2n}$.
- `Papers.arxiv_2106_15949.exists_auxRat_bounds`: uniform smallness of `auxRat z₀ n` on
  $\Re z > 1$, for $|z - z_0| > 20$, and on the shifted half-plane
  $\Re z \ge \alpha + 2(\Re z_0 - \alpha)$, together with its exact simple-pole decomposition.
- `Papers.arxiv_2106_15949.exists_meromorphic_prescribed_poles_offLine`: Mittag-Leffler-type
  construction of a meromorphic function on $\Re z > \alpha$ with prescribed simple poles and
  nonzero integer residues on any subset of the strip $\alpha < \Re z < 1$ having no accumulation
  points off $\Re z = \alpha$, and satisfying $|z|^2 |g(z)| \le M$ on $\Re z > 1$.
- `Papers.arxiv_2106_15949.exists_meromorphic_prescribed_poles`: specialization to pole sets
  having no accumulation points at finite distance.

## Source correspondence

- `main.tex` (`arXiv:2106.15949`):
  - Lines 151--160: `auxRat`, `exists_auxRat_bounds` (properties (i)--(iii) and the shifted
    half-plane bound used for sets accumulating only on $\Re z = \alpha$).
  - Lines 162--172: `exists_meromorphic_prescribed_poles` (Lemma 3).
  - Line 174: `exists_meromorphic_prescribed_poles_offLine` (generalization to sets having no
    accumulation points off $\Re z = \alpha$).

## Formalization notes

None. All proofs use only standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped Complex

namespace Papers.arxiv_2106_15949

section AuxiliaryRational

/-- The auxiliary rational function $g_{z_0}(z) = \frac{1}{(z - z_0)(z - z_0 + 1)^{2n}}$. -/
noncomputable def auxRat (z₀ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ((z - z₀) * (z - z₀ + 1) ^ (2 * n))⁻¹

/-- Definitional unfolding of `auxRat`. -/
theorem auxRat_def (z₀ : ℂ) (n : ℕ) :
    auxRat z₀ n = fun z ↦ ((z - z₀) * (z - z₀ + 1) ^ (2 * n))⁻¹ := by
  rfl

/-- Pointwise evaluation of `auxRat`. -/
@[simp]
theorem auxRat_apply (z₀ : ℂ) (n : ℕ) (z : ℂ) :
    auxRat z₀ n z = ((z - z₀) * (z - z₀ + 1) ^ (2 * n))⁻¹ := by
  rfl

private theorem auxRat_shift_ne_zero {α : ℝ} (hα0 : 0 ≤ α) {z₀ z : ℂ}
    (hz₀ : z₀ ∈ verticalStrip α 1) (hz : z ∈ rightHalfPlane α) :
    z - z₀ + 1 ≠ 0 := by
  intro h
  have hre : (z - z₀ + 1).re = 0 := by rw [h, Complex.zero_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hre
  simp only [mem_verticalStrip_iff, mem_rightHalfPlane_iff] at hz₀ hz
  linarith

private theorem auxRat_analyticOnNhd {α : ℝ} (hα0 : 0 ≤ α) {z₀ : ℂ}
    (hz₀ : z₀ ∈ verticalStrip α 1) (n : ℕ) :
    AnalyticOnNhd ℂ (auxRat z₀ n) (rightHalfPlane α \ {z₀}) := by
  intro z hz
  have hz_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz.2
  have hshift_ne : z - z₀ + 1 ≠ 0 := auxRat_shift_ne_zero hα0 hz₀ hz.1
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ w - z₀) z := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ (w - z₀ + 1) ^ (2 * n)) z :=
    (h1.add analyticAt_const).pow (2 * n)
  exact (h1.mul h2).inv (mul_ne_zero hz_ne (pow_ne_zero (2 * n) hshift_ne))

private theorem auxRat_simple_pole_decomp {α : ℝ} (hα0 : 0 ≤ α) {z₀ : ℂ}
    (hz₀ : z₀ ∈ verticalStrip α 1) (n : ℕ) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane α) ∧
      ∀ z ∈ rightHalfPlane α \ {z₀}, auxRat z₀ n z = 1 / (z - z₀) + h z := by
  let h : ℂ → ℂ := fun z ↦
    -(∑ k ∈ Finset.range (2 * n), (z - z₀ + 1) ^ k) / (z - z₀ + 1) ^ (2 * n)
  refine ⟨h, ?_, ?_⟩
  · intro z hz
    have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w - z₀ + 1) z :=
      (analyticAt_id.sub analyticAt_const).add analyticAt_const
    have hnum : AnalyticAt ℂ (fun w : ℂ ↦ -(∑ k ∈ Finset.range (2 * n), (w - z₀ + 1) ^ k)) z :=
      (Finset.analyticAt_fun_sum (Finset.range (2 * n)) fun k _ ↦ hshift.pow k).neg
    have hden : AnalyticAt ℂ (fun w : ℂ ↦ (w - z₀ + 1) ^ (2 * n)) z := hshift.pow (2 * n)
    have hden_ne : (z - z₀ + 1) ^ (2 * n) ≠ 0 :=
      pow_ne_zero (2 * n) (auxRat_shift_ne_zero hα0 hz₀ hz)
    exact hnum.div hden hden_ne
  · intro z hz
    have hz_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz.2
    have hshift_ne : (z - z₀ + 1) ^ (2 * n) ≠ 0 :=
      pow_ne_zero (2 * n) (auxRat_shift_ne_zero hα0 hz₀ hz.1)
    have hgeom : (∑ k ∈ Finset.range (2 * n), (z - z₀ + 1) ^ k) * (z - z₀) =
        (z - z₀ + 1) ^ (2 * n) - 1 := by
      simpa only [add_sub_cancel_right] using geom_sum_mul (z - z₀ + 1) (2 * n)
    simp only [auxRat_apply, h]
    field_simp [hz_ne, hshift_ne]
    linear_combination hgeom

private theorem norm_auxRat_lt_of_lower_bounds {z₀ z : ℂ} {n : ℕ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C)
    (h1 : δ ≤ ‖z - z₀‖) (h2 : 1 + δ ≤ ‖z - z₀ + 1‖)
    (hn : (C * δ)⁻¹ < (1 + δ) ^ (2 * n)) :
    ‖auxRat z₀ n z‖ < C := by
  have hpow : (1 + δ) ^ (2 * n) ≤ ‖z - z₀ + 1‖ ^ (2 * n) :=
    pow_le_pow_left₀ (by linarith) h2 (2 * n)
  have hmul : δ * (1 + δ) ^ (2 * n) ≤ ‖z - z₀‖ * ‖z - z₀ + 1‖ ^ (2 * n) :=
    mul_le_mul h1 hpow (pow_nonneg (by linarith) _) (le_trans hδ.le h1)
  have hCinv : C⁻¹ < δ * (1 + δ) ^ (2 * n) := by
    have hmul_lt := mul_lt_mul_of_pos_left hn hδ
    have hcancel : δ * (C * δ)⁻¹ = C⁻¹ := by field_simp [hC.ne', hδ.ne']
    rwa [hcancel] at hmul_lt
  have hdenom_gt : C⁻¹ < ‖z - z₀‖ * ‖z - z₀ + 1‖ ^ (2 * n) := lt_of_lt_of_le hCinv hmul
  rw [auxRat_apply, norm_inv, norm_mul, norm_pow]
  have hinv := inv_strictAnti₀ (inv_pos.mpr hC) hdenom_gt
  rwa [inv_inv] at hinv

/-- For any point $z_0$ in the strip $\alpha < \Re z_0 < 1$ (with $0 \le \alpha$) and any $C > 0$,
there exists $n \in \mathbb{N}$ such that `auxRat z₀ n` has a simple pole of residue $1$ at $z_0$,
is analytic elsewhere in $\Re z > \alpha$, and has modulus $< C$ on $\Re z > 1$, for
$|z - z_0| > 20$, and on the shifted half-plane $\Re z \ge \alpha + 2(\Re z_0 - \alpha)$. -/
theorem exists_auxRat_bounds {α : ℝ} (hα0 : 0 ≤ α)
    {z₀ : ℂ} (hz₀ : z₀ ∈ verticalStrip α 1) {C : ℝ} (hC : 0 < C) :
    ∃ n : ℕ,
      (∀ z ∈ rightHalfPlane 1, ‖auxRat z₀ n z‖ < C) ∧
      AnalyticOnNhd ℂ (auxRat z₀ n) (rightHalfPlane α \ {z₀}) ∧
      (∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane α) ∧
        ∀ z ∈ rightHalfPlane α \ {z₀}, auxRat z₀ n z = 1 / (z - z₀) + h z) ∧
      (∀ z ∈ rightHalfPlane α, 20 < ‖z - z₀‖ → ‖auxRat z₀ n z‖ < C) ∧
      (∀ z ∈ rightHalfPlane α, α + 2 * (z₀.re - α) ≤ z.re → ‖auxRat z₀ n z‖ < C) := by
  have hz₀' : α < z₀.re ∧ z₀.re < 1 := mem_verticalStrip_iff.mp hz₀
  set δ : ℝ := min (min (1 - z₀.re) (z₀.re - α)) 18
  have hδ_pos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨⟨by linarith [hz₀'.2], by linarith [hz₀'.1]⟩, by norm_num⟩
  have hδ_le₁ : δ ≤ 1 - z₀.re := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le₂ : δ ≤ z₀.re - α := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le₃ : δ ≤ 18 := min_le_right _ _
  have hbase : 1 < (1 + δ) ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_gt_atTop (C * δ)⁻¹).exists
  have hn' : (C * δ)⁻¹ < (1 + δ) ^ (2 * n) := by rwa [pow_mul]
  have h_of_re : ∀ z : ℂ, δ ≤ (z - z₀).re → ‖auxRat z₀ n z‖ < C := by
    intro z hre
    have h1 : δ ≤ ‖z - z₀‖ := le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have h2 : 1 + δ ≤ ‖z - z₀ + 1‖ := by
      have hre' : 1 + δ ≤ (z - z₀ + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith
      exact le_trans hre' (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    exact norm_auxRat_lt_of_lower_bounds hδ_pos hC h1 h2 hn'
  refine ⟨n, ?_, auxRat_analyticOnNhd hα0 hz₀ n, auxRat_simple_pole_decomp hα0 hz₀ n, ?_, ?_⟩
  · intro z hz
    simp only [mem_rightHalfPlane_iff] at hz
    exact h_of_re z (by simp only [Complex.sub_re]; linarith)
  · intro z _ h20
    have h1 : δ ≤ ‖z - z₀‖ := by linarith
    have h2 : 1 + δ ≤ ‖z - z₀ + 1‖ := by
      have htri : ‖z - z₀‖ - ‖(-1 : ℂ)‖ ≤ ‖(z - z₀) - (-1 : ℂ)‖ :=
        norm_sub_norm_le (z - z₀) (-1 : ℂ)
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri
      linarith
    exact norm_auxRat_lt_of_lower_bounds hδ_pos hC h1 h2 hn'
  · intro z _ hre_bound
    exact h_of_re z (by simp only [Complex.sub_re]; linarith)

end AuxiliaryRational

section DecayAndSeriesHelpers

private theorem countable_of_hasNoAccPtOffLine {α : ℝ} {S : Set ℂ}
    (hS_sub : S ⊆ verticalStrip α 1) (hS_acc : HasNoAccPtOffLine α S) :
    S.Countable := by
  let K : ℕ → Set ℂ := fun k ↦
    Icc (α + 1 / ((k : ℝ) + 1)) 1 ×ℂ Icc (-(k : ℝ)) (k : ℝ)
  have hfin : ∀ k : ℕ, (S ∩ K k).Finite := by
    intro k
    refine hS_acc.inter_isCompact_finite (isCompact_Icc.reProdIm isCompact_Icc) fun z hz ↦ ?_
    simp only [K, Complex.mem_reProdIm, mem_Icc] at hz
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [mem_rightHalfPlane_iff]
    linarith [hz.1.1]
  have hcov : S ⊆ ⋃ k : ℕ, S ∩ K k := by
    intro z hz
    have hz_strip := hS_sub hz
    simp only [mem_verticalStrip_iff] at hz_strip
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hz_strip.1)
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge |z.im|
    refine mem_iUnion.mpr ⟨max k₁ k₂, hz, ?_⟩
    simp only [K, Complex.mem_reProdIm, mem_Icc]
    have hle₁ : (k₁ : ℝ) + 1 ≤ (max k₁ k₂ : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 1
    have hdiv : 1 / ((max k₁ k₂ : ℕ) + 1 : ℝ) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle₁
    have him : |z.im| ≤ (max k₁ k₂ : ℕ) :=
      le_trans hk₂ (by exact_mod_cast le_max_right k₁ k₂)
    exact ⟨⟨by linarith, hz_strip.2.le⟩, abs_le.mp him⟩
  exact (countable_iUnion fun k ↦ (hfin k).countable).mono hcov

private theorem summable_half_pow_comp_inj {ι : Type*} {e : ι → ℕ}
    (he : Function.Injective e) :
    Summable (fun p : ι ↦ ((1 : ℝ) / 2) ^ (e p + 1)) ∧
      (∑' p : ι, ((1 : ℝ) / 2) ^ (e p + 1)) ≤ 1 := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) :=
    summable_geometric_two.comp_injective Nat.succ_injective
  have hsum_nat : (∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1)) = 1 := by
    have hmul : (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) =
        fun n ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ n := by
      ext n
      rw [pow_succ']
    rw [hmul, tsum_mul_left, tsum_geometric_two]
    norm_num
  have hcomp : Summable (fun p : ι ↦ ((1 : ℝ) / 2) ^ (e p + 1)) :=
    hgeom.comp_injective he
  refine ⟨hcomp, ?_⟩
  calc
    (∑' p : ι, ((1 : ℝ) / 2) ^ (e p + 1))
        ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) := by
          refine hcomp.tsum_le_of_sum_le fun t ↦ ?_
          classical
          calc
            ∑ p ∈ t, ((1 : ℝ) / 2) ^ (e p + 1)
                = ∑ n ∈ t.image e, ((1 : ℝ) / 2) ^ (n + 1) := by
                  rw [Finset.sum_image (fun _ _ _ _ h ↦ he h)]
            _ ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1) :=
                  hgeom.sum_le_tsum (t.image e) (fun _ _ ↦ by positivity)
    _ = 1 := hsum_nat

/-- The holomorphic decay factor $G_1(z) = e^{-z} z^{-2}$. -/
private noncomputable def decayFactor (z : ℂ) : ℂ :=
  Complex.exp (-z) * z⁻¹ ^ 2

private theorem decayFactor_ne_zero {α : ℝ} (hα0 : 0 < α) {z : ℂ} (hz : z ∈ rightHalfPlane α) :
    decayFactor z ≠ 0 := by
  simp only [mem_rightHalfPlane_iff] at hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    linarith
  exact mul_ne_zero (Complex.exp_ne_zero (-z)) (pow_ne_zero 2 (inv_ne_zero hz0))

private theorem analyticOnNhd_decayFactor {α : ℝ} (hα0 : 0 < α) :
    AnalyticOnNhd ℂ decayFactor (rightHalfPlane α) := by
  intro z hz
  simp only [mem_rightHalfPlane_iff] at hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    linarith
  exact analyticAt_id.neg.cexp.mul ((analyticAt_id.inv hz0).pow 2)

private theorem norm_sq_mul_decayFactor_le_one {z : ℂ} (hz : z ∈ rightHalfPlane 1) :
    ‖z‖ ^ 2 * ‖decayFactor z‖ ≤ 1 := by
  simp only [mem_rightHalfPlane_iff] at hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    linarith
  have hnorm_pos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  rw [decayFactor, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow, norm_inv]
  have hcancel : ‖z‖ ^ 2 * (Real.exp (-z.re) * ‖z‖⁻¹ ^ 2) = Real.exp (-z.re) := by
    field_simp [hnorm_pos]
  rw [hcancel]
  exact Real.exp_le_one_iff.mpr (by linarith)

private theorem tsum_split_finset {ι : Type*} [DecidableEq ι] {f : ι → ℂ} (F : Finset ι)
    (htail : Summable (fun p : ι ↦ if p ∈ F then (0 : ℂ) else f p)) :
    (∑' p : ι, f p) = (∑ p ∈ F, f p) + ∑' p : ι, (if p ∈ F then (0 : ℂ) else f p) := by
  have hhead : Summable (fun p : ι ↦ if p ∈ F then f p else 0) :=
    summable_of_ne_finset_zero (s := F) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
  have hhead_eq : (∑' p : ι, if p ∈ F then f p else 0) = ∑ p ∈ F, f p := by
    rw [tsum_eq_sum (s := F) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    refine Finset.sum_congr rfl fun p hp ↦ by simp [hp]
  have hadd : (fun p : ι ↦ (if p ∈ F then f p else 0) + (if p ∈ F then 0 else f p)) = f := by
    ext p
    by_cases hp : p ∈ F <;> simp [hp]
  calc
    (∑' p : ι, f p)
        = ∑' p : ι, ((if p ∈ F then f p else 0) + (if p ∈ F then 0 else f p)) := by rw [hadd]
    _ = (∑' p : ι, if p ∈ F then f p else 0) +
          ∑' p : ι, (if p ∈ F then (0 : ℂ) else f p) := hhead.tsum_add htail
    _ = (∑ p ∈ F, f p) + ∑' p : ι, (if p ∈ F then (0 : ℂ) else f p) := by
          rw [hhead_eq]

private theorem isPoleOfOrderAt_one_of_decomp {g h : ℂ → ℂ} {p c : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hpU : p ∈ U) (hc : c ≠ 0) (hh : AnalyticOnNhd ℂ h U)
    (hge : ∀ z ∈ U \ {p}, g z = c / (z - p) + h z) :
    MeromorphicAt g p ∧ Complex.IsPoleOfOrderAt g p 1 := by
  have hev : g =ᶠ[𝓝[≠] p] fun z ↦ c / (z - p) + h z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with z hz_ne hzU
    exact hge z ⟨hzU, hz_ne⟩
  have hmero_rhs : MeromorphicAt (fun z ↦ c / (z - p) + h z) p := by
    have h1 : MeromorphicAt (fun z : ℂ ↦ c / (z - p)) p :=
      (MeromorphicAt.const c p).div (analyticAt_id.sub analyticAt_const).meromorphicAt
    exact h1.add (hh p hpU).meromorphicAt
  have hmero : MeromorphicAt g p := hmero_rhs.congr hev.symm
  refine ⟨hmero, ?_⟩
  rw [Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero]
  refine ⟨Nat.one_pos, hmero, c, hc, ?_⟩
  have hev_mul : (fun z ↦ (z - p) ^ 1 * g z) =ᶠ[𝓝[≠] p] fun z ↦ c + (z - p) * h z := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hzg hz_ne
    have hsub_ne : z - p ≠ 0 := sub_ne_zero.mpr hz_ne
    rw [pow_one, hzg, mul_add, mul_div_cancel₀ c hsub_ne]
  have htend : Tendsto (fun z ↦ c + (z - p) * h z) (𝓝[≠] p) (𝓝 c) := by
    have hcont : ContinuousAt (fun z ↦ c + (z - p) * h z) p :=
      continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul (hh p hpU).continuousAt)
    simpa only [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' hev_mul.symm

end DecayAndSeriesHelpers

section PrescribedPoles

/-- For any subset $S \subset \{\alpha < \Re z < 1\}$ (with $0 < \alpha < 1$) having no
accumulation points off the vertical line $\Re z = \alpha$, and any nonzero integer residues
$m : S \to \mathbb{Z} \setminus \{0\}$, there exists a function $g$ meromorphic on
$\Re z > \alpha$ whose poles in $\Re z > \alpha$ are precisely the points of $S$, all simple with
residue $m(p)$ at $p \in S$, analytic on $\Re z > 1$, and satisfying
$\sup_{\Re z > 1} |z|^2 |g(z)| < \infty$. -/
theorem exists_meromorphic_prescribed_poles_offLine
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Set ℂ} (hS_sub : S ⊆ verticalStrip α 1)
    (hS_acc : HasNoAccPtOffLine α S)
    {m : ℂ → ℤ} (hm : ∀ p ∈ S, m p ≠ 0) :
    ∃ g : ℂ → ℂ,
      HasSimplePolesWithResidues α g S (fun p ↦ (m p : ℂ)) ∧
      (∀ z ∈ rightHalfPlane α, Complex.IsPoleAt g z ↔ z ∈ S) ∧
      (∀ p ∈ S, Complex.IsPoleOfOrderAt g p 1) ∧
      AnalyticOnNhd ℂ g (rightHalfPlane 1) ∧
      ∃ M : ℝ, ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M := by
  classical
  have hS_cnt : S.Countable := countable_of_hasNoAccPtOffLine hS_sub hS_acc
  have : Countable S := hS_cnt.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S
  obtain ⟨hu_sum, hu_le⟩ := summable_half_pow_comp_inj he
  let u : S → ℝ := fun p ↦ ((1 : ℝ) / 2) ^ (e p + 1)
  have hG₁_ne : ∀ p : S, decayFactor p.1 ≠ 0 := fun p ↦
    decayFactor_ne_zero hα0 (verticalStrip_subset_rightHalfPlane α 1 (hS_sub p.2))
  have hm_ne : ∀ p : S, (m p.1 : ℂ) ≠ 0 := fun p ↦ Int.cast_ne_zero.mpr (hm p.1 p.2)
  let C : S → ℝ := fun p ↦ ‖decayFactor p.1‖ * u p / ‖(m p.1 : ℂ)‖
  have hC_pos : ∀ p : S, 0 < C p := fun p ↦ by
    have h1 : 0 < ‖decayFactor p.1‖ := norm_pos_iff.mpr (hG₁_ne p)
    have h2 : 0 < u p := by positivity
    have h3 : 0 < ‖(m p.1 : ℂ)‖ := norm_pos_iff.mpr (hm_ne p)
    exact div_pos (mul_pos h1 h2) h3
  have hex : ∀ p : S, ∃ n : ℕ,
      (∀ z ∈ rightHalfPlane 1, ‖auxRat p.1 n z‖ < C p) ∧
      AnalyticOnNhd ℂ (auxRat p.1 n) (rightHalfPlane α \ {p.1}) ∧
      (∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane α) ∧
        ∀ z ∈ rightHalfPlane α \ {p.1}, auxRat p.1 n z = 1 / (z - p.1) + h z) ∧
      (∀ z ∈ rightHalfPlane α, 20 < ‖z - p.1‖ → ‖auxRat p.1 n z‖ < C p) ∧
      (∀ z ∈ rightHalfPlane α, α + 2 * (p.1.re - α) ≤ z.re → ‖auxRat p.1 n z‖ < C p) :=
    fun p ↦ exists_auxRat_bounds hα0.le (hS_sub p.2) (hC_pos p)
  choose n hn1 hn_ana hn_pole hn20 hn_re using hex
  let gTerm : S → ℂ → ℂ := fun p z ↦ (m p.1 : ℂ) * auxRat p.1 (n p) z / decayFactor p.1
  let g : ℂ → ℂ := fun z ↦ decayFactor z * ∑' p : S, gTerm p z
  have hterm_le : ∀ p : S, ∀ z : ℂ, ‖auxRat p.1 (n p) z‖ < C p → ‖gTerm p z‖ ≤ u p := by
    intro p z hlt
    have h1 : 0 < ‖decayFactor p.1‖ := norm_pos_iff.mpr (hG₁_ne p)
    have h2 : 0 < ‖(m p.1 : ℂ)‖ := norm_pos_iff.mpr (hm_ne p)
    have hnorm : ‖gTerm p z‖ = ‖(m p.1 : ℂ)‖ * ‖auxRat p.1 (n p) z‖ / ‖decayFactor p.1‖ := by
      simp only [gTerm, norm_div, norm_mul]
    rw [hnorm]
    have hmul := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt h2) h1
    have hsimp : ‖(m p.1 : ℂ)‖ * C p / ‖decayFactor p.1‖ = u p := by
      simp only [C]
      field_simp [h1.ne', h2.ne']
    exact (hsimp ▸ hmul).le
  have hterm_ana : ∀ p : S, AnalyticOnNhd ℂ (gTerm p) (rightHalfPlane α \ {p.1}) := by
    intro p z hz
    exact (analyticAt_const.mul (hn_ana p z hz)).div analyticAt_const (hG₁_ne p)
  have hlocal_split : ∀ z₀ ∈ rightHalfPlane α,
      ∃ r > 0, Metric.ball z₀ r ⊆ rightHalfPlane α ∧
        ∃ F : Finset S,
          (∀ hz₀S : z₀ ∈ S, (⟨z₀, hz₀S⟩ : S) ∈ F) ∧
          AnalyticOnNhd ℂ (fun z ↦ ∑' p : S, if p ∈ F then (0 : ℂ) else gTerm p z)
            (Metric.ball z₀ r) ∧
          ∀ z ∈ Metric.ball z₀ r,
            (∑' p : S, gTerm p z) =
              (∑ p ∈ F, gTerm p z) + ∑' p : S, if p ∈ F then (0 : ℂ) else gTerm p z := by
    intro z₀ hz₀
    simp only [mem_rightHalfPlane_iff] at hz₀
    let r : ℝ := (z₀.re - α) / 2
    have hr : 0 < r := by
      dsimp only [r]
      linarith
    let η : ℝ := z₀.re - r - α
    have hη : 0 < η := by
      dsimp only [η, r]
      linarith
    have hball_sub : Metric.ball z₀ r ⊆ rightHalfPlane α := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre : |z.re - z₀.re| < r :=
        lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀)) hz
      simp only [mem_rightHalfPlane_iff]
      linarith [(abs_lt.mp hre).1]
    let K : Set ℂ := Icc (α + η / 2) 1 ×ℂ Icc (z₀.im - r - 20) (z₀.im + r + 20)
    have hK_fin : (S ∩ K).Finite := by
      refine hS_acc.inter_isCompact_finite (isCompact_Icc.reProdIm isCompact_Icc) fun w hw ↦ ?_
      simp only [K, Complex.mem_reProdIm, mem_Icc] at hw
      simp only [mem_rightHalfPlane_iff]
      linarith [hw.1.1]
    have hF_fin : {p : S | p.1 ∈ K}.Finite :=
      hK_fin.preimage Subtype.val_injective.injOn |>.subset fun p hp ↦ ⟨p.2, hp⟩
    let F : Finset S := hF_fin.toFinset
    have htail_bound : ∀ p : S, p ∉ F → ∀ z ∈ Metric.ball z₀ r,
        z ∈ rightHalfPlane α \ {p.1} ∧ ‖gTerm p z‖ ≤ u p := by
      intro p hpF z hz
      have hpK : p.1 ∉ K := by
        simpa [F, hF_fin.mem_toFinset] using hpF
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff : |z.re - z₀.re| < r :=
        lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀)) hz
      have him_diff : |z.im - z₀.im| < r :=
        lt_of_le_of_lt (Complex.abs_im_le_norm (z - z₀)) hz
      have hz_re : α + η < z.re := by linarith [(abs_lt.mp hre_diff).1]
      have hz_α : z ∈ rightHalfPlane α := by
        simp only [mem_rightHalfPlane_iff]
        linarith
      by_cases hpre : p.1.re ≤ α + η / 2
      · have hne : z ≠ p.1 := by
          intro h
          rw [h] at hz_re
          linarith
        have hre_cond : α + 2 * (p.1.re - α) ≤ z.re := by linarith
        exact ⟨⟨hz_α, hne⟩, hterm_le p z (hn_re p z hz_α hre_cond)⟩
      · push Not at hpre
        have hp_strip := hS_sub p.2
        simp only [mem_verticalStrip_iff] at hp_strip
        have hp_re_mem : p.1.re ∈ Icc (α + η / 2) 1 := ⟨hpre.le, hp_strip.2.le⟩
        have hp_im_nmem : p.1.im ∉ Icc (z₀.im - r - 20) (z₀.im + r + 20) := fun him ↦
          hpK ⟨hp_re_mem, him⟩
        simp only [mem_Icc, not_and_or, not_le] at hp_im_nmem
        have h20 : 20 < ‖z - p.1‖ := by
          have him_gt : 20 < |(z - p.1).im| := by
            rw [Complex.sub_im]
            rcases hp_im_nmem with hlt | hgt
            · rw [abs_of_pos (by linarith [(abs_lt.mp him_diff).1])]
              linarith [(abs_lt.mp him_diff).1]
            · rw [abs_of_neg (by linarith [(abs_lt.mp him_diff).2])]
              linarith [(abs_lt.mp him_diff).2]
          exact lt_of_lt_of_le him_gt (Complex.abs_im_le_norm (z - p.1))
        have hne : z ≠ p.1 := by
          intro h
          rw [h, sub_self, norm_zero] at h20
          linarith
        exact ⟨⟨hz_α, hne⟩, hterm_le p z (hn20 p z hz_α h20)⟩
    have htail_diff : DifferentiableOn ℂ
        (fun z ↦ ∑' p : S, if p ∈ F then (0 : ℂ) else gTerm p z) (Metric.ball z₀ r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu_sum (fun p ↦ ?_) Metric.isOpen_ball
        (fun p z hz ↦ ?_)
      · by_cases hp : p ∈ F
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          exact fun z hz ↦ (hterm_ana p z (htail_bound p hp z hz).1).differentiableAt
            |>.differentiableWithinAt
      · by_cases hp : p ∈ F
        · simp only [hp, ↓reduceIte, norm_zero]
          positivity
        · simp only [hp, ↓reduceIte]
          exact (htail_bound p hp z hz).2
    refine ⟨r, hr, hball_sub, F, ?_, htail_diff.analyticOnNhd Metric.isOpen_ball, fun z hz ↦ ?_⟩
    · intro hz₀S
      rw [hF_fin.mem_toFinset]
      have hz₀_strip := hS_sub hz₀S
      simp only [mem_verticalStrip_iff] at hz₀_strip
      simp only [K, Complex.mem_reProdIm, mem_Icc]
      exact ⟨⟨by linarith, hz₀_strip.2.le⟩, ⟨by linarith, by linarith⟩⟩
    · refine tsum_split_finset F (Summable.of_norm_bounded hu_sum fun p ↦ ?_)
      by_cases hp : p ∈ F
      · simp only [hp, ↓reduceIte, norm_zero]
        positivity
      · simp only [hp, ↓reduceIte]
        exact (htail_bound p hp z hz).2
  have hg_ana_compl : ∀ z₀ ∈ rightHalfPlane α \ S, AnalyticAt ℂ g z₀ := by
    intro z₀ ⟨hz₀α, hz₀S⟩
    obtain ⟨r, hr, hball_sub, F, _, htail_ana, hsplit⟩ := hlocal_split z₀ hz₀α
    let U : Set ℂ := Metric.ball z₀ r \ (F.image Subtype.val : Set ℂ)
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff (Finset.finite_toSet _).isClosed
    have hz₀U : z₀ ∈ U := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, not_exists, not_and]
      intro p _ hp
      exact hz₀S (hp ▸ p.2)
    have hsum_ana : AnalyticAt ℂ
        (fun z ↦ decayFactor z * ((∑ p ∈ F, gTerm p z) +
          ∑' p : S, if p ∈ F then (0 : ℂ) else gTerm p z)) z₀ := by
      have hhead : AnalyticAt ℂ (fun z ↦ ∑ p ∈ F, gTerm p z) z₀ := by
        refine Finset.analyticAt_fun_sum F fun p _ ↦ hterm_ana p z₀ ⟨hz₀α, ?_⟩
        exact fun h ↦ hz₀S (h ▸ p.2)
      exact (analyticOnNhd_decayFactor hα0 z₀ hz₀α).mul
        (hhead.add (htail_ana z₀ (Metric.mem_ball_self hr)))
    refine hsum_ana.congr ?_
    filter_upwards [hU_open.mem_nhds hz₀U] with z hz
    simp only [g, hsplit z hz.1]
  have hg_pole_decomp : ∀ p₀ ∈ S,
      ∃ U : Set ℂ, IsOpen U ∧ p₀ ∈ U ∧ U ⊆ rightHalfPlane α ∧
        ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
          ∀ z ∈ U \ {p₀}, g z = (m p₀ : ℂ) / (z - p₀) + h z := by
    intro p₀ hp₀
    have hp₀α : p₀ ∈ rightHalfPlane α := verticalStrip_subset_rightHalfPlane α 1 (hS_sub hp₀)
    obtain ⟨r, hr, hball_sub, F, hmemF, htail_ana, hsplit⟩ := hlocal_split p₀ hp₀α
    let p₀' : S := ⟨p₀, hp₀⟩
    have hp₀'F : p₀' ∈ F := hmemF hp₀
    let F' : Finset S := F.erase p₀'
    let U : Set ℂ := Metric.ball p₀ r \ (F'.image Subtype.val : Set ℂ)
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff (Finset.finite_toSet _).isClosed
    have hp₀U : p₀ ∈ U := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, not_exists, not_and]
      intro p hpF' hp_eq
      have : p = p₀' := Subtype.ext hp_eq
      exact (Finset.mem_erase.mp hpF').1 this
    have hU_sub_ball : U ⊆ Metric.ball p₀ r := sdiff_subset
    have hU_sub : U ⊆ rightHalfPlane α := Subset.trans hU_sub_ball hball_sub
    obtain ⟨h₀, hh₀_ana, hh₀_eq⟩ := hn_pole p₀'
    let H₁ : ℂ → ℂ := fun z ↦
      decayFactor z * ((∑ p ∈ F', gTerm p z) + ∑' p : S, if p ∈ F then (0 : ℂ) else gTerm p z)
    have hH₁_ana : AnalyticOnNhd ℂ H₁ U := by
      intro z hz
      have hhead : AnalyticAt ℂ (fun w ↦ ∑ p ∈ F', gTerm p w) z := by
        refine Finset.analyticAt_fun_sum F' fun p hpF' ↦ hterm_ana p z ⟨hU_sub hz, ?_⟩
        intro hzp
        exact hz.2 (by
          simp only [Finset.coe_image, mem_image, Finset.mem_coe]
          exact ⟨p, hpF', hzp.symm⟩)
      exact (analyticOnNhd_decayFactor hα0 z (hU_sub hz)).mul
        (hhead.add (htail_ana z (hU_sub_ball hz)))
    let H : ℂ → ℂ := fun z ↦
      ((m p₀ : ℂ) / decayFactor p₀) * dslope decayFactor p₀ z +
        ((m p₀ : ℂ) / decayFactor p₀) * (decayFactor z * h₀ z) + H₁ z
    have hH_ana : AnalyticOnNhd ℂ H U := by
      have hdslope : AnalyticOnNhd ℂ (dslope decayFactor p₀) U :=
        ((analyticOnNhd_decayFactor hα0).mono hU_sub).dslope p₀
      intro z hz
      have h1 : AnalyticAt ℂ
          (fun w ↦ ((m p₀ : ℂ) / decayFactor p₀) * dslope decayFactor p₀ w) z :=
        analyticAt_const.mul (hdslope z hz)
      have h2 : AnalyticAt ℂ
          (fun w ↦ ((m p₀ : ℂ) / decayFactor p₀) * (decayFactor w * h₀ w)) z :=
        analyticAt_const.mul
          ((analyticOnNhd_decayFactor hα0 z (hU_sub hz)).mul (hh₀_ana z (hU_sub hz)))
      exact (h1.add h2).add (hH₁_ana z hz)
    refine ⟨U, hU_open, hp₀U, hU_sub, H, hH_ana, fun z ⟨hzU, hzp₀⟩ ↦ ?_⟩
    have hG₁p₀ : decayFactor p₀ ≠ 0 := hG₁_ne p₀'
    have hzp₀_ne : z - p₀ ≠ 0 := sub_ne_zero.mpr hzp₀
    have hsum_F : (∑ p ∈ F, gTerm p z) = gTerm p₀' z + ∑ p ∈ F', gTerm p z :=
      (Finset.add_sum_erase F (fun p ↦ gTerm p z) hp₀'F).symm
    have haux_eq : auxRat p₀ (n p₀') z = 1 / (z - p₀) + h₀ z :=
      hh₀_eq z ⟨hU_sub hzU, hzp₀⟩
    have hdslope_eq : dslope decayFactor p₀ z = (decayFactor z - decayFactor p₀) / (z - p₀) := by
      rw [dslope_of_ne decayFactor hzp₀, slope_def_field]
    have hg_eq : g z = decayFactor z * gTerm p₀' z + H₁ z := by
      simp only [g, H₁, hsplit z (hU_sub_ball hzU), hsum_F, add_assoc, mul_add]
    rw [hg_eq]
    simp only [gTerm, H, p₀', haux_eq, hdslope_eq]
    field_simp [hG₁p₀, hzp₀_ne]
    ring
  have hg_poles : ∀ p ∈ S, MeromorphicAt g p ∧ Complex.IsPoleOfOrderAt g p 1 := by
    intro p hp
    obtain ⟨U, hU_open, hpU, _, h, hh_ana, hge⟩ := hg_pole_decomp p hp
    exact isPoleOfOrderAt_one_of_decomp hU_open hpU (Int.cast_ne_zero.mpr (hm p hp)) hh_ana hge
  refine ⟨g, ?_, ?_, fun p hp ↦ (hg_poles p hp).2, ?_, 1, ?_⟩
  · rw [hasSimplePolesWithResidues_iff]
    refine ⟨?_, ?_, fun p hp _ ↦ hg_pole_decomp p hp⟩
    · intro z hz
      by_cases hzS : z ∈ S
      · exact (hg_poles z hzS).1
      · exact (hg_ana_compl z ⟨hz, hzS⟩).meromorphicAt
    · exact fun z hz ↦ (hg_ana_compl z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    constructor
    · intro hpole
      by_contra hzS
      exact hpole.not_isRemovableSingularityAt
        (Complex.isRemovableSingularityAt_of_analyticAt (hg_ana_compl z ⟨hz, hzS⟩))
    · intro hzS
      exact (hg_poles z hzS).2.isPoleAt
  · intro z hz
    have hzα : z ∈ rightHalfPlane α := rightHalfPlane_subset_rightHalfPlane hα1.le hz
    have hzS : z ∉ S := by
      intro hmem
      have hstrip := hS_sub hmem
      simp only [mem_verticalStrip_iff, mem_rightHalfPlane_iff] at hstrip hz
      linarith
    exact hg_ana_compl z ⟨hzα, hzS⟩
  · intro z hz
    have hbound : ∀ p : S, ‖gTerm p z‖ ≤ u p := fun p ↦ hterm_le p z (hn1 p z hz)
    have hsum_norm : Summable (fun p : S ↦ ‖gTerm p z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hu_sum
    have htsum_le : ‖∑' p : S, gTerm p z‖ ≤ 1 := by
      calc
        ‖∑' p : S, gTerm p z‖ ≤ ∑' p : S, ‖gTerm p z‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' p : S, u p := hsum_norm.tsum_le_tsum hbound hu_sum
        _ ≤ 1 := hu_le
    have hgz : ‖g z‖ ≤ ‖decayFactor z‖ := by
      calc
        ‖g z‖ = ‖decayFactor z‖ * ‖∑' p : S, gTerm p z‖ := norm_mul _ _
        _ ≤ ‖decayFactor z‖ * 1 := mul_le_mul_of_nonneg_left htsum_le (norm_nonneg _)
        _ = ‖decayFactor z‖ := mul_one _
    calc
      ‖z‖ ^ 2 * ‖g z‖ ≤ ‖z‖ ^ 2 * ‖decayFactor z‖ :=
        mul_le_mul_of_nonneg_left hgz (sq_nonneg _)
      _ ≤ 1 := norm_sq_mul_decayFactor_le_one hz

/-- For any subset $S \subset \{\alpha < \Re z < 1\}$ (with $0 < \alpha < 1$) having no
accumulation points at finite distance, and any nonzero integer residues
$m : S \to \mathbb{Z} \setminus \{0\}$, there exists a function $g$ meromorphic on
$\Re z > \alpha$ whose poles in $\Re z > \alpha$ are precisely the points of $S$, all simple with
residue $m(p)$ at $p \in S$, analytic on $\Re z > 1$, and satisfying
$\sup_{\Re z > 1} |z|^2 |g(z)| < \infty$. -/
theorem exists_meromorphic_prescribed_poles
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Set ℂ} (hS_sub : S ⊆ verticalStrip α 1)
    (hS_acc : HasNoFiniteAccPt S)
    {m : ℂ → ℤ} (hm : ∀ p ∈ S, m p ≠ 0) :
    ∃ g : ℂ → ℂ,
      HasSimplePolesWithResidues α g S (fun p ↦ (m p : ℂ)) ∧
      (∀ z ∈ rightHalfPlane α, Complex.IsPoleAt g z ↔ z ∈ S) ∧
      (∀ p ∈ S, Complex.IsPoleOfOrderAt g p 1) ∧
      AnalyticOnNhd ℂ g (rightHalfPlane 1) ∧
      ∃ M : ℝ, ∀ z ∈ rightHalfPlane 1, ‖z‖ ^ 2 * ‖g z‖ ≤ M :=
  exists_meromorphic_prescribed_poles_offLine hα0 hα1 hS_sub (hS_acc.hasNoAccPtOffLine α) hm

end PrescribedPoles

end Papers.arxiv_2106_15949
