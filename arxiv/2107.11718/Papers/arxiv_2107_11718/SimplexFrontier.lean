module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.QuarticEndpoint

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2107_11718.Existence
import Papers.arxiv_2107_11718.LopesConvexity
import Papers.arxiv_2107_11718.PotentialRegularity

/-!
# Classification of Simplex Minimizers for $\alpha > 4$ on the Centrifugal Line $\beta = 2$

This module establishes the simplex minimizer characterization in the super-quartic regime
($\alpha > 4, \beta = 2$) for `main.tex` (Theorem `\ref{b=2}`(iii)),
building on the canonical regular simplex and quartic-quadratic endpoint theory in
`Papers.«arxiv-2107.11718».QuarticEndpoint`.

## Main declarations

* Super-quartic simplex regime ($\alpha > 4, \beta = 2$):
  `Papers.«arxiv-2107.11718».interactionKernel_gt_four_ge`,
  `Papers.«arxiv-2107.11718».interactionKernel_gt_four_eq_iff`,
  `Papers.«arxiv-2107.11718».interactionEnergy_of_isUnitSimplexUniform`,
  `Papers.«arxiv-2107.11718».isUnitSimplexUniform_of_support_sphere_and_pairwise_unit_dist`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform`,
  `Papers.«arxiv-2107.11718».isGlobalMinimizer_centered_gt_four_two_iff_isUnitSimplexUniform`.

## Source correspondence

* `main.tex`:
  - Theorem `\ref{b=2}`(iii) (lines 680–685).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Super-quartic simplex regime ($\alpha > 4, \beta = 2$) -/

section SuperQuarticSimplex

private lemma interactionKernel_gt_four_diff_factor {n : ℕ} {α : ℝ} (hα : 4 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    let s : ℝ := ‖z‖ ^ 2
    let q : ℝ := α / 2 - 1
    interactionKernel α 2 z - (2 - 4 / α) * interactionKernel 4 2 z =
      (1 / α) * (s * (s ^ q - q * s + (q - 1))) := by
  intro s q
  have hα0 : α ≠ 0 := by linarith
  have hs_nonneg : 0 ≤ s := sq_nonneg _
  have hr_alpha : ‖z‖ ^ α = s ^ (q + 1) := by
    have hq1 : q + 1 = α / 2 := by dsimp [q]; ring
    rw [hq1]; dsimp [s]
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    congr 1; push_cast; ring
  have hsp : s ^ (q + 1) = s ^ q * s := by
    rcases hs_nonneg.eq_or_lt with hs0 | hspos
    · have hq0 : q ≠ 0 := by dsimp [q]; linarith
      have hq1 : q + 1 ≠ 0 := by dsimp [q]; linarith
      rw [← hs0, Real.zero_rpow hq1, Real.zero_rpow hq0, zero_mul]
    · rw [Real.rpow_add hspos, Real.rpow_one]
  rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply,
    interactionKernel_apply, powerKernel_apply, powerKernel_apply,
    show (4 : ℝ) = (4 : ℕ) by norm_num, show (2 : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, hr_alpha, hsp]
  have h4 : ‖z‖ ^ (4 : ℕ) = s ^ 2 := by dsimp [s]; ring
  have h2 : ‖z‖ ^ (2 : ℕ) = s := rfl
  rw [h4, h2]; dsimp [q]; field_simp; ring

/-- Sharp pointwise comparison between $W_{\alpha,2}$ and $(2 - 4/\alpha) W_{4,2}$ for
$\alpha > 4$. -/
theorem interactionKernel_gt_four_ge {n : ℕ} {α : ℝ} (hα : 4 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    (2 - 4 / α) * interactionKernel 4 2 z ≤ interactionKernel α 2 z := by
  rw [← sub_nonneg, interactionKernel_gt_four_diff_factor hα z]
  have hs : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hq : 1 < α / 2 - 1 := by linarith
  have hpq : (α / 2 - 1).HolderConjugate ((α / 2 - 1) / ((α / 2 - 1) - 1)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hq]
  have hy := Real.young_inequality_of_nonneg hs zero_le_one hpq
  rw [mul_one, Real.one_rpow] at hy
  have hq_pos : 0 < α / 2 - 1 := zero_lt_one.trans hq
  have hmul := mul_le_mul_of_nonneg_left hy hq_pos.le
  have hcancel : (α / 2 - 1) * ((‖z‖ ^ 2) ^ (α / 2 - 1) / (α / 2 - 1) +
      1 / ((α / 2 - 1) / ((α / 2 - 1) - 1))) =
      (‖z‖ ^ 2) ^ (α / 2 - 1) + ((α / 2 - 1) - 1) := by
    have hα2 : α - 2 ≠ 0 := by linarith
    field_simp [hq_pos.ne', (sub_pos.mpr hq).ne', hα2]
  rw [hcancel] at hmul
  exact mul_nonneg (by positivity) (mul_nonneg hs (by linarith))

/-- Equality characterization for `interactionKernel_gt_four_ge`: equality holds iff
`‖z‖ = 0 ∨ ‖z‖ = 1`. -/
theorem interactionKernel_gt_four_eq_iff {n : ℕ} {α : ℝ} (hα : 4 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    (2 - 4 / α) * interactionKernel 4 2 z = interactionKernel α 2 z ↔
      ‖z‖ = 0 ∨ ‖z‖ = 1 := by
  rw [eq_comm, ← sub_eq_zero, interactionKernel_gt_four_diff_factor hα z,
    mul_eq_zero, mul_eq_zero]
  have hα_ne : (1 / α : ℝ) ≠ 0 := by positivity
  simp only [hα_ne, false_or]
  have hs : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hq : 1 < α / 2 - 1 := by linarith
  have hq_pos : 0 < α / 2 - 1 := zero_lt_one.trans hq
  have hpq : (α / 2 - 1).HolderConjugate ((α / 2 - 1) / ((α / 2 - 1) - 1)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hq]
  have hiff : (‖z‖ ^ 2) ^ (α / 2 - 1) - (α / 2 - 1) * ‖z‖ ^ 2 + (α / 2 - 1 - 1) = 0 ↔
      ‖z‖ ^ 2 = 1 := by
    have heq_y : (‖z‖ ^ 2) ^ (α / 2 - 1) - (α / 2 - 1) * ‖z‖ ^ 2 + (α / 2 - 1 - 1) = 0 ↔
        ‖z‖ ^ 2 * 1 = (‖z‖ ^ 2) ^ (α / 2 - 1) / (α / 2 - 1) +
          1 ^ ((α / 2 - 1) / ((α / 2 - 1) - 1)) / ((α / 2 - 1) / ((α / 2 - 1) - 1)) := by
      rw [Real.one_rpow]
      have hclear : (‖z‖ ^ 2) ^ (α / 2 - 1) / (α / 2 - 1) +
          1 / ((α / 2 - 1) / ((α / 2 - 1) - 1)) =
          ((‖z‖ ^ 2) ^ (α / 2 - 1) + (α / 2 - 1 - 1)) / (α / 2 - 1) := by
        field_simp [hq_pos.ne', (sub_pos.mpr hq).ne']
      rw [hclear, mul_one, eq_div_iff hq_pos.ne']
      constructor <;> intro h <;> linarith
    rw [heq_y, Real.young_inequality_eq_iff_of_nonneg hs zero_le_one hpq, Real.one_rpow]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, Real.one_rpow]⟩
    have hpow := congrArg (fun t : ℝ ↦ t ^ (1 / (α / 2 - 1))) h1
    rwa [← Real.rpow_mul hs, mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.one_rpow] at hpow
  rw [hiff, sq_eq_zero_iff, sq_eq_one_iff]
  refine ⟨fun h ↦ h.imp id fun h2 ↦ h2.resolve_right (by linarith [norm_nonneg z]),
    fun h ↦ h.imp id Or.inl⟩

/-- Exact interaction energy of any unit regular $n$-simplex measure
$\mu \in \mathcal{P}_{\Delta^n}$ at $\beta = 2$. -/
theorem interactionEnergy_of_isUnitSimplexUniform {n : ℕ} {α : ℝ} (hα : 0 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsUnitSimplexUniform μ) :
    interactionEnergy (interactionKernel α 2) μ =
      ((-(n : ℝ) * (α - 2) / (4 * α * ((n : ℝ) + 1)) : ℝ) : EReal) := by
  have hsupp := hμ.hasCompactSupportMeasure
  have := hsupp.isProbabilityMeasure
  obtain ⟨x, hx, rfl⟩ := isUnitSimplexUniform_iff.mp hμ
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α 2 (z.1 - z.2)) :=
    (continuous_interactionKernel hα.le zero_le_two).comp (continuous_fst.sub continuous_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α 2 (z.1 - z.2))
      ((((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (x i)).prod
        (((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (x i))) :=
    integrable_continuous_prod hsupp hsupp hcont
  rw [interactionEnergy_of_integrable hint, integral_prod _ hint]
  congr 1
  rw [show (n + 1 : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl]
  simp_rw [integral_uniformFinsetDirac]
  simp only [smul_eq_mul]
  have hterm (i j : Fin (n + 1)) :
      interactionKernel α 2 (x i - x j) = if i = j then 0 else 1 / α - 1 / 2 := by
    by_cases hij : i = j
    · subst hij; simp [Real.zero_rpow hα.ne']
    · simp [hij, interactionKernel_apply, powerKernel_apply, hx i j hij]
  simp_rw [hterm]
  have hsum_j (i : Fin (n + 1)) :
      (∑ j : Fin (n + 1), if i = j then (0 : ℝ) else 1 / α - 1 / 2) =
        (n : ℝ) * (1 / α - 1 / 2) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ i = j)).card = n := by
      rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ i = j) = Finset.univ.erase i by
        ext j; simp [eq_comm]]
      simp
    rw [hcard]
  simp_rw [hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hα0 : α ≠ 0 := hα.ne'
  field_simp; ring

private lemma measure_eq_sum_dirac_of_compl_finset_eq_zero {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {F : Finset (EuclideanSpace ℝ (Fin n))} (hF : μ (F : Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0) :
    μ = ∑ v ∈ F, μ {v} • Measure.dirac v := by
  ext A hA
  have hdecomp : μ A = μ (A ∩ (F : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [← measure_inter_add_sdiff A F.finite_toSet.measurableSet,
      measure_mono_null (s := A \ (F : Set (EuclideanSpace ℝ (Fin n)))) (fun _ hx ↦ hx.2) hF,
      add_zero]
  have hunion : A ∩ (F : Set (EuclideanSpace ℝ (Fin n))) = ⋃ v ∈ F, A ∩ {v} := by
    ext y; simp [and_comm]
  have hdisj : Set.PairwiseDisjoint (F : Set (EuclideanSpace ℝ (Fin n))) (fun v ↦ A ∩ {v}) :=
    fun u _ v _ huv ↦ Disjoint.mono inf_le_right inf_le_right (disjoint_singleton.mpr huv)
  rw [hdecomp, hunion, measure_biUnion_finset hdisj fun v _ ↦ hA.inter (measurableSet_singleton v)]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ A
  · have hA1 : A ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr hv)
    rw [hA1, Measure.dirac_apply' _ hA, Set.indicator_of_mem hv, Pi.one_apply, mul_one]
  · have hA0 : A ∩ {v} = ∅ := inter_singleton_eq_empty.mpr hv
    rw [hA0, measure_empty, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hv, mul_zero]

/-- Geometric rigidity: any centered probability measure supported on the sphere of radius
$\sqrt{n / (2n + 2)}$ whose support points have pairwise distances in $\{0, 1\}$ is uniform on the
vertices of a unit regular $n$-simplex. -/
theorem isUnitSimplexUniform_of_support_sphere_and_pairwise_unit_dist {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ)
    (hsphere : μ.support ⊆
      sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)))
    (hdist : ∀ x ∈ μ.support, ∀ y ∈ μ.support, ‖x - y‖ = 0 ∨ ‖x - y‖ = 1) :
    IsUnitSimplexUniform μ := by
  have := hc.isProbabilityMeasure
  let Rsq : ℝ := (n : ℝ) / (2 * (n : ℝ) + 2)
  let c : ℝ := (1 : ℝ) / (2 * (n : ℝ) + 2)
  have hnorm_sq {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ μ.support) : ‖v‖ ^ 2 = Rsq := by
    rw [mem_sphere_zero_iff_norm.mp (hsphere hv), Real.sq_sqrt (by positivity)]
  have hgram {v w : EuclideanSpace ℝ (Fin n)} (hv : v ∈ μ.support) (hw : w ∈ μ.support) :
      ⟪v, w⟫ = (if v = w then 1 / 2 else 0) - c := by
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hnorm_sq hv]; dsimp only [Rsq, c]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    · simp only [hvw, ↓reduceIte]
      have hd1 : ‖v - w‖ = 1 :=
        (hdist v hv w hw).resolve_left fun h0 ↦ hvw (sub_eq_zero.mp (norm_eq_zero.mp h0))
      have hsq : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * ⟪v, w⟫ := by rw [norm_sub_sq_real]; ring
      rw [hd1, one_pow, hnorm_sq hv, hnorm_sq hw] at hsq
      dsimp only [Rsq, c] at hsq ⊢
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp at hsq ⊢; linarith
  have hgram_indep {S : Finset (EuclideanSpace ℝ (Fin n))}
      (hS : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ μ.support)
      {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha0 : ∑ v ∈ S, a v = 0)
      (hlin : ∑ v ∈ S, a v • v = 0) : ∀ v ∈ S, a v = 0 := by
    have hnorm0 : ‖∑ v ∈ S, a v • v‖ ^ 2 = 0 := by rw [hlin, norm_zero, sq, zero_mul]
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hnorm0
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hnorm0
    have hrew : ∑ v ∈ S, ∑ w ∈ S, a v * (a w * ⟪v, w⟫) = (1 / 2 : ℝ) * ∑ v ∈ S, a v ^ 2 := by
      have hterm (v w : EuclideanSpace ℝ (Fin n)) (hv : v ∈ S) (hw : w ∈ S) :
          a v * (a w * ⟪v, w⟫) =
            (if v = w then (1 / 2 : ℝ) * a v ^ 2 else 0) - c * (a v * a w) := by
        rw [hgram (hS hv) (hS hw)]
        by_cases hvw : v = w
        · subst hvw; simp only [↓reduceIte]; ring
        · simp only [hvw, ↓reduceIte]; ring
      calc ∑ v ∈ S, ∑ w ∈ S, a v * (a w * ⟪v, w⟫)
          = ∑ v ∈ S, ∑ w ∈ S, ((if v = w then (1 / 2 : ℝ) * a v ^ 2 else 0) - c * (a v * a w)) :=
            Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun w hw ↦ hterm v w hv hw
        _ = (∑ v ∈ S, ∑ w ∈ S, if v = w then (1 / 2 : ℝ) * a v ^ 2 else 0) -
              c * ∑ v ∈ S, a v * ∑ w ∈ S, a w := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * ∑ v ∈ S, a v ^ 2 := by
            simp_rw [ha0, mul_zero, Finset.sum_const_zero, mul_zero, sub_zero, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    rw [hrew] at hnorm0
    have hsq_sum : ∑ v ∈ S, a v ^ 2 = 0 := by linarith
    intro v hv
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq_sum v hv)
  have hcard_le : ∀ S : Finset (EuclideanSpace ℝ (Fin n)),
      (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ μ.support → S.card ≤ n + 1 := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp
    · let S' := S.erase v₀
      have hli : LinearIndependent ℝ (fun u : S' ↦ (u : EuclideanSpace ℝ (Fin n)) - v₀) := by
        rw [Fintype.linearIndependent_iff]
        intro d hd
        let a : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦
          if h : v ∈ S' then d ⟨v, h⟩ else if v = v₀ then - ∑ u : S', d u else 0
        have ha0 : ∑ v ∈ S, a v = 0 := by
          rw [← Finset.add_sum_erase S a hv₀]
          have hv₀_not : v₀ ∉ S' := Finset.notMem_erase v₀ S
          have hv₀_val : a v₀ = - ∑ u : S', d u := by simp [a, hv₀_not]
          have hrest : ∑ v ∈ S', a v = ∑ u : S', d u := by
            rw [← Finset.sum_coe_sort S']
            exact Finset.sum_congr rfl fun u _ ↦ by simp [a, u.2]
          change a v₀ + ∑ v ∈ S', a v = 0
          rw [hv₀_val, hrest, neg_add_cancel]
        have hlin : ∑ v ∈ S, a v • v = 0 := by
          rw [← Finset.add_sum_erase S (fun v ↦ a v • v) hv₀]
          have hv₀_not : v₀ ∉ S' := Finset.notMem_erase v₀ S
          have hv₀_val : a v₀ = - ∑ u : S', d u := by simp [a, hv₀_not]
          have hrest : ∑ v ∈ S', a v • v = ∑ u : S', d u • (u : EuclideanSpace ℝ (Fin n)) := by
            rw [← Finset.sum_coe_sort S']
            exact Finset.sum_congr rfl fun u _ ↦ by simp [a, u.2]
          change a v₀ • v₀ + ∑ v ∈ S', a v • v = 0
          rw [hv₀_val, hrest, neg_smul, Finset.sum_smul]
          have hsub : (- ∑ u : S', d u • v₀) + ∑ u : S', d u • (u : EuclideanSpace ℝ (Fin n)) =
              ∑ u : S', d u • ((u : EuclideanSpace ℝ (Fin n)) - v₀) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_sub]; abel
          rw [hsub, hd]
        intro u
        simpa [a, u.2] using hgram_indep hS ha0 hlin u.1 (Finset.mem_of_mem_erase u.2)
      have hcard' := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Finset.card_erase_of_mem hv₀, finrank_euclideanSpace_fin] at hcard'
      omega
  have hfin : μ.support.Finite := by
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    have hle := hcard_le S hS_sub; omega
  let F : Finset (EuclideanSpace ℝ (Fin n)) := hfin.toFinset
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin n))) = μ.support := hfin.coe_toFinset
  have hF_compl : μ (F : Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0 := by
    rw [hF_coe]; exact Measure.measure_compl_support
  have hμ_eq : μ = ∑ v ∈ F, μ {v} • Measure.dirac v :=
    measure_eq_sum_dirac_of_compl_finset_eq_zero hF_compl
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ (μ {v}).toReal
  have hw_sum : ∑ v ∈ F, w v = 1 := by
    have huniv := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν univ) hμ_eq
    simp only [measure_univ, sum_apply, smul_apply, smul_eq_mul, mul_one] at huniv
    have htoReal := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_one, ENNReal.toReal_sum fun v _ ↦ measure_ne_top μ {v}] at htoReal
    exact htoReal.symm
  have hcenter_sum : ∑ u ∈ F, w u • u = 0 := by
    have h0 := hc.integral_eq_zero
    conv_lhs at h0 => rw [hμ_eq]
    have hint_f : ∀ s : Finset (EuclideanSpace ℝ (Fin n)),
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
          (∑ u ∈ s, μ {u} • Measure.dirac u) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((integrable_dirac (by simp)).smul_measure (measure_ne_top μ {a})).add_measure ih
    have heq_f : ∀ s : Finset (EuclideanSpace ℝ (Fin n)),
        ∫ x, x ∂(∑ u ∈ s, μ {u} • Measure.dirac u) = ∑ u ∈ s, w u • u := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          integral_add_measure ((integrable_dirac (by simp)).smul_measure (measure_ne_top μ {a}))
            (hint_f s),
          integral_smul_measure, integral_dirac, ih]
    rwa [heq_f] at h0
  have hw_eq : ∀ v ∈ F, w v = 1 / ((n : ℝ) + 1) := by
    intro v hv
    have hv_supp : v ∈ μ.support := hF_coe ▸ hv
    have hinner0 : ⟪v, ∑ u ∈ F, w u • u⟫ = 0 := by rw [hcenter_sum, inner_zero_right]
    rw [inner_sum] at hinner0
    simp_rw [inner_smul_right] at hinner0
    have hrew : ∑ u ∈ F, w u * ⟪v, u⟫ = (1 / 2 : ℝ) * w v - c * ∑ u ∈ F, w u := by
      have hterm (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ F) :
          w u * ⟪v, u⟫ = (if v = u then (1 / 2 : ℝ) * w v else 0) - c * w u := by
        rw [hgram hv_supp (hF_coe ▸ hu)]
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte]; ring
        · simp only [hvu, ↓reduceIte]; ring
      calc ∑ u ∈ F, w u * ⟪v, u⟫
          = ∑ u ∈ F, ((if v = u then (1 / 2 : ℝ) * w v else 0) - c * w u) :=
            Finset.sum_congr rfl fun u hu ↦ hterm u hu
        _ = (∑ u ∈ F, if v = u then (1 / 2 : ℝ) * w v else 0) - c * ∑ u ∈ F, w u := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * w v - c * ∑ u ∈ F, w u := by simp [hv]
    rw [hrew, hw_sum, mul_one] at hinner0
    dsimp only [c] at hinner0
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp at hinner0 ⊢; linarith
  have hF_card : F.card = n + 1 := by
    have h1 := hw_sum
    simp_rw [Finset.sum_congr rfl hw_eq, Finset.sum_const, nsmul_eq_mul] at h1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    exact Nat.cast_injective (R := ℝ) (by push_cast; field_simp at h1; linarith)
  let e : Fin (n + 1) ≃ F := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hF_card]) |>.symm
  let x : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i : EuclideanSpace ℝ (Fin n))
  refine isUnitSimplexUniform_iff.mpr ⟨x, fun i j hij ↦ ?_, ?_⟩
  · have hne : x i ≠ x j := Subtype.coe_injective.ne (e.injective.ne hij)
    exact (hdist (x i) (hF_coe ▸ (e i).2) (x j) (hF_coe ▸ (e j).2)).resolve_left
      fun h0 ↦ hne (sub_eq_zero.mp (norm_eq_zero.mp h0))
  · rw [hμ_eq, Finset.smul_sum,
      ← Finset.sum_coe_sort F fun u ↦ μ {u} • Measure.dirac u,
      ← Equiv.sum_comp e fun u : F ↦ μ {(u : EuclideanSpace ℝ (Fin n))} •
        Measure.dirac (u : EuclideanSpace ℝ (Fin n))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hwi := hw_eq (x i) (e i).2
    have hmeas : μ {x i} = ENNReal.ofReal (w (x i)) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ {x i})).symm
    rw [hmeas, hwi, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, one_div]

/-- Classification of global minimizers over all probability measures for $\alpha > 4$ and
$\beta = 2$: $\mu$ minimizes $\mathcal{E}_{W_{\alpha,2}}$ on $\mathcal{P}(\mathbb{R}^n)$ iff
$\mu \in \mathcal{P}_{\Delta^n}$. -/
theorem isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform {n : ℕ} {α : ℝ}
    (hα : 4 < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel α 2) {ν | IsProbabilityMeasure ν} μ ↔
      IsUnitSimplexUniform μ := by
  have hα_pos : 0 < α := by linarith
  have hc_pos : 0 < 2 - 4 / α := by rw [sub_pos, div_lt_iff₀ hα_pos]; linarith
  have hmin_val_eq :
      ((2 - 4 / α : ℝ) : EReal) * ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) =
        ((-(n : ℝ) * (α - 2) / (4 * α * ((n : ℝ) + 1)) : ℝ) : EReal) := by
    rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hα0 : α ≠ 0 := hα_pos.ne'
    field_simp; ring
  have hlower_all : ∀ ν : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure ν →
      ((-(n : ℝ) * (α - 2) / (4 * α * ((n : ℝ) + 1)) : ℝ) : EReal) ≤
        interactionEnergy (interactionKernel α 2) ν := by
    intro ν hν
    by_cases htop : interactionEnergy (interactionKernel α 2) ν = ⊤
    · rw [htop]; exact le_top
    have hlt : interactionEnergy (interactionKernel α 2) ν < ⊤ := lt_top_iff_ne_top.mpr htop
    have hα_int := integrable_norm_rpow_of_interactionEnergy_lt_top
      (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < α) hlt
    have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ν := by
      simpa only [Real.rpow_one] using
        integrable_norm_rpow_of_le zero_le_one (by linarith : (1 : ℝ) ≤ α) hα_int
    have hid_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) ν :=
      (integrable_norm_iff aestronglyMeasurable_id).mp h1_int
    let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂ν
    let ν₀ : Measure (EuclideanSpace ℝ (Fin n)) := ν.map (fun x ↦ x - m)
    have hm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
      continuous_id.sub continuous_const
    have hν₀_prob : IsProbabilityMeasure ν₀ :=
      ⟨by rw [Measure.map_apply hm_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hν₀_1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ν₀ := by
      rw [integrable_map_measure continuous_norm.aestronglyMeasurable
        hm_cont.measurable.aemeasurable]
      refine (h1_int.add (integrable_const ‖m‖)).mono'
        (continuous_norm.comp hm_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le x m
    have hν₀_c : IsCentered ν₀ := by
      refine isCentered_iff.mpr ⟨hν₀_prob, hν₀_1, ?_⟩
      rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
        hm_cont.measurable.aemeasurable aestronglyMeasurable_id,
        integral_sub hid_int (integrable_const m), integral_const, probReal_univ, one_smul,
        sub_self]
    have hE_shift : interactionEnergy (interactionKernel α 2) ν₀ =
        interactionEnergy (interactionKernel α 2) ν :=
      interactionEnergy_map_sub_right (measurable_interactionKernel α 2) ν m
    have hlt₀ : interactionEnergy (interactionKernel α 2) ν₀ < ⊤ := by rwa [hE_shift]
    have hα_int₀ := integrable_norm_rpow_of_interactionEnergy_lt_top
      (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < α) hlt₀
    have h4_int₀ := integrable_norm_rpow_of_le (by norm_num : (0 : ℝ) ≤ 4) hα.le hα_int₀
    have hprod_α := integrable_interactionKernel_prod_of_moments
      (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ α) hα_int₀ hα_int₀
    have hprod_4 := integrable_interactionKernel_prod_of_moments
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4) h4_int₀ h4_int₀
    have hcomp : ((2 - 4 / α : ℝ) : EReal) * interactionEnergy (interactionKernel 4 2) ν₀ ≤
        interactionEnergy (interactionKernel α 2) ν₀ := by
      rw [interactionEnergy_of_integrable hprod_4, interactionEnergy_of_integrable hprod_α]
      norm_cast
      have hmul_le : (2 - 4 / α) * (∫ z, interactionKernel 4 2 (z.1 - z.2) ∂(ν₀.prod ν₀)) ≤
          ∫ z, interactionKernel α 2 (z.1 - z.2) ∂(ν₀.prod ν₀) := by
        rw [← integral_const_mul]
        exact integral_mono (hprod_4.const_mul _) hprod_α fun z ↦
          interactionKernel_gt_four_ge hα (z.1 - z.2)
      linarith
    have h42_ge := interactionEnergy_four_two_ge_of_isCentered n hν₀_c
    have h42_prod : ((2 - 4 / α : ℝ) : EReal) *
        ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) ≤
        ((2 - 4 / α : ℝ) : EReal) * interactionEnergy (interactionKernel 4 2) ν₀ := by
      rw [interactionEnergy_of_integrable hprod_4] at h42_ge ⊢
      norm_cast at h42_ge ⊢
      exact mul_le_mul_of_nonneg_left h42_ge hc_pos.le
    rw [← hE_shift, ← hmin_val_eq]
    exact h42_prod.trans hcomp
  constructor
  · intro hmin
    have : IsProbabilityMeasure μ := hmin.mem
    have hsupp := hmin.hasCompactSupportMeasure
      (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < α)
    let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂μ
    let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := μ.map (fun x ↦ x - m)
    have hμ₀_c : IsCentered μ₀ := hsupp.isCentered_map_sub_integral
    have := hμ₀_c.isProbabilityMeasure
    have hμ₀_supp : HasCompactSupportMeasure μ₀ := by
      simpa only [μ₀, sub_eq_add_neg] using hsupp.map_add (-m)
    have hE_shift : interactionEnergy (interactionKernel α 2) μ₀ =
        interactionEnergy (interactionKernel α 2) μ :=
      interactionEnergy_map_sub_right (measurable_interactionKernel α 2) μ m
    have hle_simp :=
      hmin.le (isUnitSimplexUniform_centeredUnitSimplexMeasure n).isProbabilityMeasure
    rw [interactionEnergy_of_isUnitSimplexUniform hα_pos
      (isUnitSimplexUniform_centeredUnitSimplexMeasure n), ← hE_shift] at hle_simp
    have hE_eq : interactionEnergy (interactionKernel α 2) μ₀ =
        ((-(n : ℝ) * (α - 2) / (4 * α * ((n : ℝ) + 1)) : ℝ) : EReal) :=
      le_antisymm hle_simp (hlower_all μ₀ hμ₀_c.isProbabilityMeasure)
    have hprod_α := integrable_interactionKernel_prod_of_moments
      (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ α)
      (hμ₀_supp.integrable_norm_rpow hα_pos.le) (hμ₀_supp.integrable_norm_rpow hα_pos.le)
    have hprod_4 := integrable_interactionKernel_prod_of_moments
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
      (hμ₀_supp.integrable_norm_rpow (by norm_num)) (hμ₀_supp.integrable_norm_rpow (by norm_num))
    have hcomp : ((2 - 4 / α : ℝ) : EReal) * interactionEnergy (interactionKernel 4 2) μ₀ ≤
        interactionEnergy (interactionKernel α 2) μ₀ := by
      rw [interactionEnergy_of_integrable hprod_4, interactionEnergy_of_integrable hprod_α]
      norm_cast
      have hmul_le : (2 - 4 / α) * (∫ z, interactionKernel 4 2 (z.1 - z.2) ∂(μ₀.prod μ₀)) ≤
          ∫ z, interactionKernel α 2 (z.1 - z.2) ∂(μ₀.prod μ₀) := by
        rw [← integral_const_mul]
        exact integral_mono (hprod_4.const_mul _) hprod_α fun z ↦
          interactionKernel_gt_four_ge hα (z.1 - z.2)
      linarith
    have h42_ge := interactionEnergy_four_two_ge_of_isCentered n hμ₀_c
    have h42_prod : ((2 - 4 / α : ℝ) : EReal) *
        ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) ≤
        ((2 - 4 / α : ℝ) : EReal) * interactionEnergy (interactionKernel 4 2) μ₀ := by
      rw [interactionEnergy_of_integrable hprod_4] at h42_ge ⊢
      norm_cast at h42_ge ⊢
      exact mul_le_mul_of_nonneg_left h42_ge hc_pos.le
    have hsand1 : ((2 - 4 / α : ℝ) : EReal) * interactionEnergy (interactionKernel 4 2) μ₀ =
        ((2 - 4 / α : ℝ) : EReal) * ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) :=
      le_antisymm (hcomp.trans (hE_eq.trans hmin_val_eq.symm).le) h42_prod
    have hsand2 : ((2 - 4 / α : ℝ) : EReal) * interactionEnergy (interactionKernel 4 2) μ₀ =
        interactionEnergy (interactionKernel α 2) μ₀ :=
      le_antisymm hcomp (hE_eq.trans (hmin_val_eq.symm.trans hsand1.symm)).le
    have hE42_eq : interactionEnergy (interactionKernel 4 2) μ₀ =
        ((-(n : ℝ) / (8 * ((n : ℝ) + 1)) : ℝ) : EReal) := by
      rw [interactionEnergy_of_integrable hprod_4] at hsand1 ⊢
      norm_cast at hsand1 ⊢
      exact mul_left_cancel₀ hc_pos.ne' hsand1
    have hmin42 : IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} μ₀ :=
      isGlobalMinimizer_iff.mpr
        ⟨hμ₀_c, fun ν hν ↦ hE42_eq.le.trans (interactionEnergy_four_two_ge_of_isCentered n hν)⟩
    have hsphere₀ : μ₀.support ⊆
        sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)) :=
      ((isGlobalMinimizer_centered_four_two_iff_support hμ₀_c).mp hmin42).1
    have hdiff_int0 : ∫ z, (interactionKernel α 2 (z.1 - z.2) -
        (2 - 4 / α) * interactionKernel 4 2 (z.1 - z.2)) ∂(μ₀.prod μ₀) = 0 := by
      rw [interactionEnergy_of_integrable hprod_4,
        interactionEnergy_of_integrable hprod_α] at hsand2
      norm_cast at hsand2
      rw [integral_sub hprod_α (hprod_4.const_mul _), integral_const_mul]; linarith
    have hdiff_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        interactionKernel α 2 (z.1 - z.2) -
          (2 - 4 / α) * interactionKernel 4 2 (z.1 - z.2)) :=
      ((continuous_interactionKernel hα_pos.le zero_le_two).comp
        (continuous_fst.sub continuous_snd)).sub
        (continuous_const.mul ((continuous_interactionKernel (by norm_num) zero_le_two).comp
          (continuous_fst.sub continuous_snd)))
    have hae_diff := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        sub_nonneg.mpr (interactionKernel_gt_four_ge hα (z.1 - z.2)))
      (hprod_α.sub (hprod_4.const_mul _))).mp hdiff_int0
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        interactionKernel α 2 (z.1 - z.2) -
          (2 - 4 / α) * interactionKernel 4 2 (z.1 - z.2) = 0} :=
      isClosed_eq hdiff_cont continuous_const
    have hsupp_prod : (μ₀.prod μ₀).support ⊆
        {z | interactionKernel α 2 (z.1 - z.2) -
          (2 - 4 / α) * interactionKernel 4 2 (z.1 - z.2) = 0} :=
      Measure.support_subset_of_isClosed hclosed (ae_iff.mp hae_diff)
    have hunif₀ : IsUnitSimplexUniform μ₀ := by
      refine isUnitSimplexUniform_of_support_sphere_and_pairwise_unit_dist hμ₀_c hsphere₀
        fun x hx y hy ↦ ?_
      have hmem_prod : (x, y) ∈ (μ₀.prod μ₀).support := by
        rw [Measure.mem_support_iff_forall] at hx hy ⊢
        intro W hW
        obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
        refine lt_of_lt_of_le ?_ (measure_mono hUV)
        rw [Measure.prod_prod]
        exact ENNReal.mul_pos (hx U hU).ne' (hy V hV).ne'
      have h0 := hsupp_prod hmem_prod
      simp only [mem_ofPred_eq, sub_eq_zero] at h0
      exact (interactionKernel_gt_four_eq_iff hα (x - y)).mp h0.symm
    have hmap_back : μ₀.map (· + m) = μ := by
      dsimp only [μ₀]
      rw [Measure.map_map (measurable_add_const m) (measurable_sub_const m)]
      have hid : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x + m) ∘ fun x ↦ x - m) = id := by
        ext x; simp [Function.comp_apply]
      rw [hid, Measure.map_id]
    rw [← hmap_back]; exact hunif₀.map_add_const m
  · intro hunif
    refine isGlobalMinimizer_iff.mpr ⟨hunif.isProbabilityMeasure, fun ν hν ↦ ?_⟩
    rw [interactionEnergy_of_isUnitSimplexUniform hα_pos hunif]
    exact hlower_all ν hν

/-- Classification of centered global minimizers for $\alpha > 4$ and $\beta = 2$: $\mu$ minimizes
$\mathcal{E}_{W_{\alpha,2}}$ on $\mathcal{P}_0(\mathbb{R}^n)$ iff
$\mu \in \mathcal{P}_{\Delta^n} \cap \mathcal{P}_0(\mathbb{R}^n)$. -/
theorem isGlobalMinimizer_centered_gt_four_two_iff_isUnitSimplexUniform {n : ℕ}
    {α : ℝ} (hα : 4 < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel α 2) {ν | IsCentered ν} μ ↔
      IsUnitSimplexUniform μ ∧ IsCentered μ := by
  constructor
  · intro hmin
    have hc : IsCentered μ := hmin.mem
    have hle := hmin.le (isCentered_centeredUnitSimplexMeasure n)
    have hprob_min : IsGlobalMinimizer (interactionKernel α 2) {ν | IsProbabilityMeasure ν} μ :=
      isGlobalMinimizer_iff.mpr ⟨hc.isProbabilityMeasure, fun ν hν ↦ hle.trans
        ((isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform hα).mpr
          (isUnitSimplexUniform_centeredUnitSimplexMeasure n) |>.le hν)⟩
    exact ⟨(isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform hα).mp hprob_min, hc⟩
  · rintro ⟨hunif, hc⟩
    exact isGlobalMinimizer_iff.mpr ⟨hc, fun _ (hν : IsCentered _) ↦
      ((isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform hα).mpr hunif).le
        hν.isProbabilityMeasure⟩

end SuperQuarticSimplex

end Papers.arxiv_2107_11718
