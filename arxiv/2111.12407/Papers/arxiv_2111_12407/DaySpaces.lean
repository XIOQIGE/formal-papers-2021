module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amra Rekić-Vuković, Nermin Okičić,
   "Another look at the continuity of moduli of noncompact convexity", arXiv:2111.12407v1,
   https://arxiv.org/abs/2111.12407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.SequenceSpaceModuli
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2111_12407.MinimalModulus

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Day Spaces and Goebel–Sękowski Moduli of Noncompact Convexity

This module constructs Day's Banach spaces `DayD1 = (⊕_{n ≥ 0} ℓ_1^{n+1})_{ℓ_2}` and
`DayDInf = (⊕_{n ≥ 0} ℓ_∞^{n+1})_{ℓ_2}` as `ℓ_2`-direct sums of finite-dimensional `PiLp q`
blocks (`DaySpace q`), establishes Goebel–Sękowski's closed-form evaluations of their Hausdorff,
Istrăţescu, and Kuratowski moduli of noncompact convexity:

* `Δ_{DaySpace q, χ}(ε) = 1 - √(1 - ε ^ 2)` for `ε ∈ [0, 1]`,
* `Δ_{DaySpace q, β}(ε) = 1 - √(1 - ε ^ 2 / 2)` for `ε ∈ [0, √2]`,
* `Δ_{DaySpace q, α}(ε) = 1 - √(1 - (ε / 2) ^ 2)` for `ε ∈ [0, 2]`,

and deduces via Theorem 2.8 that the Kuratowski measure of noncompactness `α` is neither
minimalizable nor strictly minimalizable on `DayD1` or `DayDInf` (`arXiv:2111.12407v1`, Section 2,
lines 239–242).

## Main declarations

* `Papers.arxiv_2111_12407.DaySpace`, `Papers.arxiv_2111_12407.DayD1`,
  `Papers.arxiv_2111_12407.DayDInf`.
* `Papers.arxiv_2111_12407.daySpace_hausdorffModulus`,
  `Papers.arxiv_2111_12407.daySpace_istratescuModulus`,
  `Papers.arxiv_2111_12407.daySpace_kuratowskiModulus`.
* `Papers.arxiv_2111_12407.dayD1_kuratowskiModulus`,
  `Papers.arxiv_2111_12407.dayD1_istratescuModulus`,
  `Papers.arxiv_2111_12407.dayD1_kuratowskiModulus_lt_istratescuModulus`,
  `Papers.arxiv_2111_12407.not_isMinimalizable_kuratowski_dayD1`.
* `Papers.arxiv_2111_12407.dayDInf_kuratowskiModulus`,
  `Papers.arxiv_2111_12407.dayDInf_istratescuModulus`,
  `Papers.arxiv_2111_12407.dayDInf_kuratowskiModulus_lt_istratescuModulus`,
  `Papers.arxiv_2111_12407.not_isMinimalizable_kuratowski_dayDInf`.

## Source correspondence

* Section 2 (lines 239–242) of `arXiv:2111.12407v1`: Goebel–Sękowski formulas for `Δ_{D_1, α}`,
  `Δ_{D_1, β}`, `Δ_{D_∞, α}`, and `Δ_{D_∞, β}`, and non-minimalizability of `α` on `D_1` and `D_∞`.

## Formalization Notes

* The strict inequality `Δ_{D_1(D_∞), α}(ε) ≠ Δ_{D_1(D_∞), β}(ε)` (line 240) holds for
  `ε ∈ (0, √2]` (`dayD1_kuratowskiModulus_lt_istratescuModulus`,
  `dayDInf_kuratowskiModulus_lt_istratescuModulus`), whereas both sides equal `0` at `ε = 0` and
  `1` for `ε ≥ 2`.
-/

@[expose] public section

namespace Papers.arxiv_2111_12407

open Set Metric Bornology Filter Topology
open scoped ENNReal

/-- The `ℓ_2`-direct sum `(⊕_{n ≥ 0} ℓ_q^{n+1})_{ℓ_2}` of finite-dimensional `PiLp q` blocks of
dimension `n + 1`, instantiating Day's Banach spaces `DayD1` (`q = 1`) and `DayDInf` (`q = ∞`). -/
abbrev DaySpace (q : ℝ≥0∞) [Fact (1 ≤ q)] : Type :=
  lp (fun n : ℕ ↦ PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) 2

/-- Day's space `D_1 = (⊕_{n ≥ 0} ℓ_1^{n+1})_{ℓ_2}`. -/
abbrev DayD1 : Type := DaySpace 1

/-- Day's space `D_∞ = (⊕_{n ≥ 0} ℓ_∞^{n+1})_{ℓ_2}`. -/
abbrev DayDInf : Type := DaySpace ∞

private noncomputable def dayTrunc (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) :
    DaySpace q →L[ℝ] DaySpace q :=
  ∑ k ∈ Finset.range N,
    (lp.singleContinuousLinearMap ℝ (fun n : ℕ ↦ PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) 2 k).comp
      (lp.evalCLM ℝ (fun n : ℕ ↦ PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) 2 k)

private noncomputable def dayTail (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) :
    DaySpace q →L[ℝ] DaySpace q :=
  ContinuousLinearMap.id ℝ _ - dayTrunc q N

private lemma sum_single_eq_dayTrunc (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (x : DaySpace q) :
    (∑ k ∈ Finset.range N, lp.single 2 k (x k)) = dayTrunc q N x := by
  ext k j
  have h1 : (∑ i ∈ Finset.range N, lp.single 2 i (x i)) k =
      if k < N then x k else 0 := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single]
    rw [Finset.sum_pi_single]
    simp [Finset.mem_range]
  have h2 : dayTrunc q N x k = if k < N then x k else 0 := by
    simp only [dayTrunc, sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, lp.evalCLM_apply, lp.singleContinuousLinearMap_apply, lp.coeFn_sum,
      Finset.sum_apply, lp.coeFn_single]
    rw [Finset.sum_pi_single]
    simp [Finset.mem_range]
  rw [h1, h2]

private lemma dayTrunc_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (x : DaySpace q) (k : ℕ) :
    dayTrunc q N x k = if k < N then x k else 0 := by
  simp only [dayTrunc, sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, lp.evalCLM_apply, lp.singleContinuousLinearMap_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_single]
  rw [Finset.sum_pi_single]
  simp [Finset.mem_range]

private lemma dayTail_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (x : DaySpace q) (k : ℕ) :
    dayTail q N x k = if N ≤ k then x k else 0 := by
  change x k - dayTrunc q N x k = _
  rw [dayTrunc_apply]
  split_ifs with h1 h2 h2
  · omega
  · simp
  · simp
  · omega

private lemma norm_sq_daySpace_split (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (x : DaySpace q) :
    ‖x‖ ^ 2 = ‖dayTrunc q N x‖ ^ 2 + ‖dayTail q N x‖ ^ 2 := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hx := lp.hasSum_norm hp0 x
  have h1 := lp.hasSum_norm hp0 (dayTrunc q N x)
  have h2 := lp.hasSum_norm hp0 (dayTail q N x)
  rw [htr] at hx h1 h2
  have hpt : (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) =
      fun n ↦ ‖dayTrunc q N x n‖ ^ (2 : ℝ) + ‖dayTail q N x n‖ ^ (2 : ℝ) := by
    ext n
    rw [dayTrunc_apply, dayTail_apply]
    by_cases hn : n < N
    · have hge : ¬ N ≤ n := by omega
      simp [hn, hge]
    · have hge : N ≤ n := by omega
      simp [hn, hge]
  rw [hpt] at hx
  simpa [Real.rpow_two] using hx.unique (h1.add h2)

private lemma norm_dayTrunc_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (x : DaySpace q) :
    ‖dayTrunc q N x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_daySpace_split q N x, sq_nonneg ‖dayTail q N x‖,
    norm_nonneg (dayTrunc q N x), norm_nonneg x]

private lemma norm_dayTail_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (x : DaySpace q) :
    ‖dayTail q N x‖ ≤ ‖x‖ := by
  nlinarith [norm_sq_daySpace_split q N x, sq_nonneg ‖dayTrunc q N x‖,
    norm_nonneg (dayTail q N x), norm_nonneg x]

private lemma tendsto_dayTrunc (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : DaySpace q) :
    Tendsto (fun N ↦ dayTrunc q N x) atTop (𝓝 x) :=
  ((lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat).congr
    fun N ↦ sum_single_eq_dayTrunc q N x

private lemma tendsto_norm_dayTail (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : DaySpace q) :
    Tendsto (fun N ↦ ‖dayTail q N x‖) atTop (𝓝 0) := by
  simpa [dayTail] using ((tendsto_const_nhds (x := x)).sub (tendsto_dayTrunc q x)).norm

private lemma totallyBounded_image_dayTrunc (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    {Q : Set (DaySpace q)} (hQ : IsBounded Q) :
    TotallyBounded (dayTrunc q N '' Q) := by
  let E_fin := Π k : Fin N, PiLp q (fun _ : Fin (k.1 + 1) ↦ ℝ)
  let Φ : E_fin →L[ℝ] DaySpace q :=
    ∑ k : Fin N, (lp.singleContinuousLinearMap ℝ
      (fun n : ℕ ↦ PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) 2 k.1).comp
        (ContinuousLinearMap.proj k)
  let F : Submodule ℝ (DaySpace q) := LinearMap.range Φ.toLinearMap
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨R, hR⟩ := hQ.subset_closedBall 0
  refine ((isCompact_closedBall (0 : F) R).image continuous_subtype_val).totallyBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hmemF : dayTrunc q N x ∈ F := by
    refine ⟨fun k ↦ x k.1, ?_⟩
    ext m l
    have hval : Φ (fun k ↦ x k.1) m = dayTrunc q N x m := by
      simp only [Φ, sum_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, lp.singleContinuousLinearMap_apply,
        lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, dayTrunc_apply]
      by_cases hm : m < N
      · rw [ite_eq_left hm, Finset.sum_eq_single ⟨m, hm⟩]
        · simp; rfl
        · rintro ⟨j, hj⟩ _ hne
          have hjm : m ≠ j := fun h ↦ hne (Fin.ext h.symm)
          simp [hjm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
        have hjm : m ≠ j := by omega
        simp [hjm]
    exact congrArg (fun v : PiLp q _ ↦ v l) hval
  exact ⟨⟨dayTrunc q N x, hmemF⟩, mem_closedBall_zero_iff.mpr
    ((norm_dayTrunc_le q N x).trans (mem_closedBall_zero_iff.mp (hR hx))), rfl⟩

private local instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨by norm_num⟩

private noncomputable def dayEmbedL2 (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2) →ₗᵢ[ℝ] DaySpace q where
  toFun x := ⟨fun n ↦ PiLp.single q (0 : Fin (n + 1)) (x n), by
    have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hmem : Memℓp (fun n : ℕ ↦ x n) 2 := hp2 ▸ lp.memℓp x
    refine memℓp_gen ?_
    convert hmem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) using 2 with n
    rw [PiLp.norm_single]⟩
  map_add' x y := by
    ext n j
    change (PiLp.single q (0 : Fin (n + 1)) (x n + y n) : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) j =
      (PiLp.single q (0 : Fin (n + 1)) (x n) : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) j +
        (PiLp.single q (0 : Fin (n + 1)) (y n) : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) j
    simp only [PiLp.single_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext n j
    change (PiLp.single q (0 : Fin (n + 1)) (c * x n) : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) j =
      c * (PiLp.single q (0 : Fin (n + 1)) (x n) : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) j
    simp only [PiLp.single_apply]
    split_ifs <;> ring
  norm_map' x := by
    have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hp0 : (0 : ℝ) < (ENNReal.ofReal 2).toReal := by norm_num
    have hp0' : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have htr : (ENNReal.ofReal 2).toReal = (2 : ℝ≥0∞).toReal := by norm_num
    have hx := lp.hasSum_norm hp0 x
    rw [htr] at hx
    let fx : DaySpace q := ⟨fun n ↦ PiLp.single q (0 : Fin (n + 1)) (x n), by
      have hmem : Memℓp (fun n : ℕ ↦ x n) 2 := hp2 ▸ lp.memℓp x
      refine memℓp_gen ?_
      convert hmem.summable hp0' using 2 with n
      rw [PiLp.norm_single]⟩
    have hfx : HasSum (fun n : ℕ ↦ ‖fx n‖ ^ (2 : ℝ≥0∞).toReal) (‖fx‖ ^ (2 : ℝ≥0∞).toReal) :=
      lp.hasSum_norm hp0' fx
    have hpt : (fun n : ℕ ↦ ‖fx n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal := by
      ext n
      change ‖(PiLp.single q (0 : Fin (n + 1)) (x n) :
        PiLp q (fun _ : Fin (n + 1) ↦ ℝ))‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [PiLp.norm_single]
    rw [hpt] at hfx
    exact Real.rpow_left_injOn hp0'.ne' (norm_nonneg fx) (norm_nonneg x) (hfx.unique hx)

private lemma not_finiteDimensional_daySpace (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ¬ FiniteDimensional ℝ (DaySpace q) := by
  intro hfd
  have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2)) :=
    FiniteDimensional.of_injective (dayEmbedL2 q).toLinearMap (dayEmbedL2 q).injective
  exact NormedSpace.not_finiteDimensional_lp 2 (by norm_num) inferInstance

private lemma daySpace_modulus_le_l2_kuratowski (q : ℝ≥0∞) [Fact (1 ≤ q)] (ε : ℝ) :
    NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.kuratowskiMeasure ε ≤
      NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
        Metric.kuratowskiMeasure ε := by
  let ι := dayEmbedL2 q
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨NormedSpace.noncompactConvexityModulus_le_one _ _ _, fun A hA hαA ↦ ?_⟩
  have himg_sub : ι '' A ⊆ Metric.closedBall (0 : DaySpace q) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, ι.norm_map]
    exact mem_closedBall_zero_iff.mp (hA hx)
  have himg_bdd : IsBounded (ι '' A) := Metric.isBounded_closedBall.subset himg_sub
  have hα_le : Metric.kuratowskiMeasure A ≤ Metric.kuratowskiMeasure (ι '' A) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨n, U, hU_cov, hU_diam⟩ :=
      Metric.exists_hasDiamCover_of_kuratowskiMeasure_lt himg_bdd
        (lt_add_of_pos_right (Metric.kuratowskiMeasure (ι '' A)) hδ)
    refine Metric.kuratowskiMeasure_le_of_hasDiamCover
      (add_nonneg (Metric.kuratowskiMeasure_nonneg _) hδ.le)
      (Metric.hasDiamCover_iff.mpr ⟨fun i ↦ ι ⁻¹' U i, fun x hx ↦ ?_, fun i ↦ ?_⟩)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cov (mem_image_of_mem ι hx))
      exact mem_iUnion.mpr ⟨i, hxi⟩
    · have hpre_bdd : IsBounded (ι ⁻¹' U i) := by
        obtain ⟨R, hR⟩ := (hU_diam i).1.subset_closedBall 0
        refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
        rw [← ι.norm_map]
        exact mem_closedBall_zero_iff.mp (hR hx)
      refine ⟨hpre_bdd, Metric.diam_le_of_forall_dist_le
        (add_nonneg (Metric.kuratowskiMeasure_nonneg _) hδ.le) fun x hx y hy ↦ ?_⟩
      rw [← ι.isometry.dist_eq]
      exact (Metric.dist_le_diam_of_mem (hU_diam i).1 hx hy).trans (hU_diam i).2
  have hconv_img : convexHull ℝ (ι '' A) = ι '' convexHull ℝ A :=
    (LinearMap.image_convexHull ι.toLinearMap A).symm
  have hinf_eq : Metric.infDist (0 : DaySpace q) (convexHull ℝ (ι '' A)) =
      Metric.infDist (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2)) (convexHull ℝ A) := by
    rw [hconv_img, ← map_zero ι, Metric.infDist_image ι.isometry]
  have hmod := NormedSpace.noncompactConvexityModulus_le himg_sub (hαA.trans_le hα_le)
  rwa [hinf_eq] at hmod

private lemma daySpace_modulus_le_l2_istratescu (q : ℝ≥0∞) [Fact (1 ≤ q)] (ε : ℝ) :
    NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.istratescuNoncompactness ε ≤
      NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
        Metric.istratescuNoncompactness ε := by
  let ι := dayEmbedL2 q
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨NormedSpace.noncompactConvexityModulus_le_one _ _ _, fun A hA hβA ↦ ?_⟩
  have himg_sub : ι '' A ⊆ Metric.closedBall (0 : DaySpace q) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, ι.norm_map]
    exact mem_closedBall_zero_iff.mp (hA hx)
  have himg_bdd : IsBounded (ι '' A) := Metric.isBounded_closedBall.subset himg_sub
  have hβ_le : Metric.istratescuNoncompactness A ≤ Metric.istratescuNoncompactness (ι '' A) := by
    rw [Metric.istratescuNoncompactness_def]
    refine csSup_le (insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨_, x, hx_inj, hx_mem, hx_sep⟩)
    · exact Metric.istratescuNoncompactness_nonneg _
    · refine Metric.le_istratescuNoncompactness_of_isInfinitelySeparated himg_bdd
        ⟨fun n ↦ ι (x n), ι.injective.comp hx_inj, fun n ↦ mem_image_of_mem ι (hx_mem n),
          fun m n hmn ↦ ?_⟩
      rw [ι.isometry.dist_eq]
      exact hx_sep hmn
  have hconv_img : convexHull ℝ (ι '' A) = ι '' convexHull ℝ A :=
    (LinearMap.image_convexHull ι.toLinearMap A).symm
  have hinf_eq : Metric.infDist (0 : DaySpace q) (convexHull ℝ (ι '' A)) =
      Metric.infDist (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2)) (convexHull ℝ A) := by
    rw [hconv_img, ← map_zero ι, Metric.infDist_image ι.isometry]
  have hmod := NormedSpace.noncompactConvexityModulus_le himg_sub (hβA.trans_le hβ_le)
  rwa [hinf_eq] at hmod

private lemma daySpace_norm_add_sq_of_disjoint (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {x y : DaySpace q} (hdisj : ∀ n : ℕ, x n = 0 ∨ y n = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hx := lp.hasSum_norm hp0 x
  have hy := lp.hasSum_norm hp0 y
  have hxy := lp.hasSum_norm hp0 (x + y)
  rw [htr] at hx hy hxy
  have hpt : (fun n : ℕ ↦ ‖(x + y) n‖ ^ (2 : ℝ)) = fun n ↦ ‖x n‖ ^ (2 : ℝ) + ‖y n‖ ^ (2 : ℝ) := by
    ext n
    have hadd : (x + y) n = x n + y n := rfl
    rw [hadd]
    rcases hdisj n with hxn | hyn
    · simp [hxn]
    · simp [hyn]
  rw [hpt] at hxy
  simpa [Real.rpow_two] using hxy.unique (hx.add hy)

private lemma daySpace_norm_sum_sq_of_pairwise_disjoint {ι : Type*} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (s : Finset ι) (u : ι → DaySpace q)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℕ, u i n = 0 ∨ u j n = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      ← ih (fun i hi j hj hij ↦ hdisj i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)]
    refine daySpace_norm_add_sq_of_disjoint q fun n ↦ ?_
    by_cases han : u a n = 0
    · exact Or.inl han
    · right
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hab : a ≠ b := fun h ↦ hat (h ▸ hb)
      rcases hdisj a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) hab n with h1 | h2
      · exact False.elim (han h1)
      · exact h2

private lemma daySpace_exists_subseq_tendsto_block (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : ℕ → DaySpace q) {C : ℝ} (hC : ∀ m, ‖x m‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y : DaySpace q, (∀ n : ℕ, Tendsto (fun m ↦ x (φ m) n) atTop (𝓝 (y n))) ∧ ‖y‖ ≤ C := by
  have hmem_ball : ∀ m n, x m n ∈ Metric.closedBall (0 : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) C :=
      fun m n ↦ by
    rw [mem_closedBall_zero_iff]
    exact (lp.norm_apply_le_norm (by norm_num) (x m) n).trans (hC m)
  have : ∀ n : ℕ, ProperSpace (PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) :=
    fun n ↦ FiniteDimensional.proper ℝ _
  have : ∀ n : ℕ, CompactSpace (Metric.closedBall (0 : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) C) :=
    fun n ↦ isCompact_iff_compactSpace.mp (isCompact_closedBall 0 C)
  let f : ℕ → ∀ n : ℕ, Metric.closedBall (0 : PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) C :=
    fun m n ↦ ⟨x m n, hmem_ball m n⟩
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := f) fun m ↦ mem_univ (f m)
  have hy_coord : ∀ n : ℕ, Tendsto (fun m ↦ x (φ m) n) atTop (𝓝 (g n).1) := fun n ↦
    continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply n).continuousAt.tendsto.comp hφ_tend)
  have hpi : Tendsto (fun m ↦ (x (φ m) : ∀ n, PiLp q (fun _ : Fin (n + 1) ↦ ℝ)))
      atTop (𝓝 fun n ↦ (g n).1) := tendsto_pi_nhds.mpr hy_coord
  refine ⟨φ, hφ_mono, ⟨fun n ↦ (g n).1, lp.memℓp_of_tendsto (isBounded_iff_forall_norm_le.mpr
    ⟨C, by rintro _ ⟨m, rfl⟩; exact hC (φ m)⟩) hpi⟩, hy_coord,
    lp.norm_le_of_tendsto (Eventually.of_forall fun m ↦ hC (φ m)) hpi⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_norm_dayTrunc_of_tendsto_block (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    {z : ℕ → DaySpace q} (hz : ∀ n : ℕ, Tendsto (fun m ↦ z m n) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ‖dayTrunc q N (z m)‖) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq : ∀ x : DaySpace q, ‖dayTrunc q N x‖ ^ 2 = ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 := fun x ↦ by
    have hs := lp.norm_sum_single (E := fun n : ℕ ↦ PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) hp0
      (fun k ↦ x k) (Finset.range N)
    rw [htr, sum_single_eq_dayTrunc q N] at hs
    simpa [Real.rpow_two] using hs
  have hsum : Tendsto (fun m ↦ ‖dayTrunc q N (z m)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    exact tendsto_finset_sum_zero (Finset.range N) fun k _ ↦ by
      simpa using ((hz k).norm.pow 2)
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsum)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

private lemma daySpace_istratescu_le_sqrt_two_mul_hausdorff (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {Q : Set (DaySpace q)} (hQ : IsBounded Q) :
    Metric.istratescuNoncompactness Q ≤ Real.sqrt 2 * Metric.hausdorffNoncompactness Q := by
  have hχ0 : 0 ≤ Metric.hausdorffNoncompactness Q := Metric.hausdorffNoncompactness_nonneg Q
  rcases (Metric.istratescuNoncompactness_nonneg Q).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · refine le_of_not_gt fun hlt ↦ ?_
    set s := (Real.sqrt 2 * Metric.hausdorffNoncompactness Q +
      Metric.istratescuNoncompactness Q) / 2
    have hs_gt : Real.sqrt 2 * Metric.hausdorffNoncompactness Q < s := by dsimp [s]; linarith
    have hs_lt : s < Metric.istratescuNoncompactness Q := by dsimp [s]; linarith
    have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs_gt
    obtain ⟨t, hts, x, -, hx_mem, hx_sep⟩ :=
      Metric.exists_isInfinitelySeparated_of_lt_istratescuNoncompactness hs_pos.le hs_lt
    obtain ⟨C, hC⟩ := hQ.subset_closedBall 0
    obtain ⟨φ, hφ_mono, y, hy_block, -⟩ := daySpace_exists_subseq_tendsto_block q x
      fun m ↦ mem_closedBall_zero_iff.mp (hC (hx_mem m))
    let z : ℕ → DaySpace q := fun m ↦ x (φ m) - y
    have hz_block : ∀ n : ℕ, Tendsto (fun m ↦ z m n) atTop (𝓝 0) := fun n ↦ by
      simpa [z, lp.coeFn_sub, Pi.sub_apply] using (hy_block n).sub_const (y n)
    have htp : ∀ δ : ℝ, 0 < δ →
        t ^ 2 ≤ 2 * (Metric.hausdorffNoncompactness Q + 5 * δ) ^ 2 := fun δ hδ ↦ by
      obtain ⟨S, hS_fin, hS_net⟩ := Metric.hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ
        (lt_add_of_pos_right _ hδ)
      have hev : ∀ᶠ N in atTop, ∀ a ∈ S, ‖dayTail q N a‖ < δ :=
        (Filter.eventually_all_finite hS_fin).mpr fun a _ ↦
          (Metric.tendsto_nhds.mp (tendsto_norm_dayTail q a) δ hδ).mono
            fun N hN ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp (tendsto_norm_dayTail q y) δ hδ)
      set N₀ := max N₁ N₂
      have hQ_tail : ∀ m : ℕ, ‖dayTail q N₀ (x (φ m))‖ ≤
          Metric.hausdorffNoncompactness Q + 2 * δ := fun m ↦ by
        obtain ⟨a, haS, hxa⟩ := hS_net (x (φ m)) (hx_mem (φ m))
        rw [dist_eq_norm] at hxa
        have haN₀ : ‖dayTail q N₀ a‖ < δ := hN₁ N₀ (le_max_left N₁ N₂) a haS
        calc ‖dayTail q N₀ (x (φ m))‖
            = ‖dayTail q N₀ (x (φ m) - a) + dayTail q N₀ a‖ := by rw [← map_add, sub_add_cancel]
          _ ≤ ‖dayTail q N₀ (x (φ m) - a)‖ + ‖dayTail q N₀ a‖ := norm_add_le _ _
          _ ≤ ‖x (φ m) - a‖ + ‖dayTail q N₀ a‖ := by gcongr; exact norm_dayTail_le q N₀ _
          _ ≤ Metric.hausdorffNoncompactness Q + 2 * δ := by linarith
      have hy_N₀ : ‖dayTail q N₀ y‖ < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₂ N₀ (le_max_right N₁ N₂)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp (tendsto_norm_dayTrunc_of_tendsto_block q N₀ hz_block) δ hδ)
      have hz_bound : ∀ m ≥ M, ‖z m‖ ≤ Metric.hausdorffNoncompactness Q + 4 * δ := fun m hm ↦ by
        have hdecomp : z m = dayTrunc q N₀ (z m) + dayTail q N₀ (x (φ m)) - dayTail q N₀ y := by
          ext k j
          have hk : z m k = (dayTrunc q N₀ (z m) + dayTail q N₀ (x (φ m)) - dayTail q N₀ y) k := by
            simp only [z, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
              dayTrunc_apply, dayTail_apply]
            by_cases hlt_k : k < N₀
            · have hge_k : ¬ N₀ ≤ k := by omega
              simp [hlt_k, hge_k]
            · have hge_k : N₀ ≤ k := by omega
              simp [hlt_k, hge_k]
          exact congrArg (fun v : PiLp q _ ↦ v j) hk
        have htr_m : ‖dayTrunc q N₀ (z m)‖ < δ := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM m hm
        rw [hdecomp]
        exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
          (by linarith [hQ_tail m])
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp (tendsto_norm_dayTail q (z M)) δ hδ)
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
        (Metric.tendsto_nhds.mp (tendsto_norm_dayTrunc_of_tendsto_block q N hz_block) δ hδ)
      set k := max (M + 1) K₀
      have hkM : M < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
      have hdist : t ≤ ‖z M - z k‖ := by
        rw [show z M - z k = x (φ M) - x (φ k) from sub_sub_sub_cancel_right _ _ _, ← dist_eq_norm]
        exact hx_sep (hφ_mono.injective.ne hkM.ne)
      have hzM_tail : ‖dayTail q N (z M)‖ < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
      have hzk_trunc : ‖dayTrunc q N (z k)‖ < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₀ k (le_max_right _ _)
      have htr_le : ‖dayTrunc q N (z M - z k)‖ ≤ Metric.hausdorffNoncompactness Q + 5 * δ := by
        rw [map_sub]
        exact (norm_sub_le _ _).trans
          (by linarith [norm_dayTrunc_le q N (z M), hz_bound M le_rfl])
      have htail_le : ‖dayTail q N (z M - z k)‖ ≤ Metric.hausdorffNoncompactness Q + 5 * δ := by
        rw [map_sub]
        exact (norm_sub_le _ _).trans
          (by linarith [norm_dayTail_le q N (z k), hz_bound k hkM.le])
      calc t ^ 2
          ≤ ‖z M - z k‖ ^ 2 := pow_le_pow_left₀ (by linarith) hdist 2
        _ = ‖dayTrunc q N (z M - z k)‖ ^ 2 + ‖dayTail q N (z M - z k)‖ ^ 2 :=
            norm_sq_daySpace_split q N (z M - z k)
        _ ≤ 2 * (Metric.hausdorffNoncompactness Q + 5 * δ) ^ 2 := by
            nlinarith [norm_nonneg (dayTrunc q N (z M - z k)),
              norm_nonneg (dayTail q N (z M - z k))]
    have hlim : Tendsto (fun n : ℕ ↦
        2 * (Metric.hausdorffNoncompactness Q + 5 * (1 / ((n : ℝ) + 1))) ^ 2)
        atTop (𝓝 (2 * (Metric.hausdorffNoncompactness Q + 5 * 0) ^ 2)) :=
      Tendsto.const_mul 2 ((tendsto_const_nhds.add
        (Tendsto.const_mul 5 tendsto_one_div_add_atTop_nhds_zero_nat)).pow 2)
    have htsq : t ^ 2 ≤ 2 * Metric.hausdorffNoncompactness Q ^ 2 := by
      have h := ge_of_tendsto hlim
        (Eventually.of_forall fun n : ℕ ↦ htp (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
      simpa using h
    have ht_le : t ≤ Real.sqrt 2 * Metric.hausdorffNoncompactness Q := by
      have ht0 : 0 ≤ t := by linarith
      rw [← Real.sqrt_sq ht0, ← Real.sqrt_sq hχ0, ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt htsq
    linarith

private lemma daySpace_exists_block_seq (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {A : Set (DaySpace q)} (hA_ne : A.Nonempty)
    {c δ : ℝ} (hex_tail : ∀ n : ℕ, ∃ x ∈ A, c < ‖dayTail q n x‖)
    (hex_fin_tail : ∀ y : DaySpace q, ∃ N : ℕ, ∀ m ≥ N, ‖dayTail q m y‖ < δ) :
    ∃ (x : ℕ → DaySpace q) (N : ℕ → ℕ), StrictMono N ∧
      (∀ j, x j ∈ A) ∧
      (∀ j, ‖dayTail q (N j) (x j)‖ < δ) ∧
      (∀ j, c < ‖dayTail q (N j) (x (j + 1))‖) := by
  classical
  choose f hf_mem hf_tail using hex_tail
  choose M hM using hex_fin_tail
  let step : (DaySpace q × ℕ) → (DaySpace q × ℕ) :=
    fun prev ↦ (f prev.2, max (prev.2 + 1) (M (f prev.2)))
  let x₀ := hA_ne.some
  let N₀ := max 1 (M x₀)
  let seq : ℕ → DaySpace q × ℕ := Nat.rec (x₀, N₀) fun _ prev ↦ step prev
  have hrec : ∀ k, seq (k + 1) = (f (seq k).2, max ((seq k).2 + 1) (M (f (seq k).2))) :=
    fun _ ↦ rfl
  let x_seq : ℕ → DaySpace q := fun j ↦ (seq j).1
  let N_seq : ℕ → ℕ := fun j ↦ (seq j).2
  refine ⟨x_seq, N_seq,
    strictMono_nat_of_lt_succ fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [N_seq]; rw [hrec j]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · cases j with
    | zero => exact hA_ne.some_mem
    | succ k => dsimp only [x_seq]; rw [hrec k]; exact hf_mem _
  · cases j with
    | zero => exact hM x₀ N₀ (le_max_right _ _)
    | succ k => dsimp only [x_seq, N_seq]; rw [hrec k]; exact hM _ _ (le_max_right _ _)
  · dsimp only [x_seq, N_seq]; rw [hrec j]; exact hf_tail _

private lemma daySpace_infDist_le_of_lt_hausdorff (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {A : Set (DaySpace q)} (hA_sub : A ⊆ Metric.closedBall 0 1) (hA_ne : A.Nonempty)
    {c : ℝ} (hc0 : 0 < c) (hcA : c < Metric.hausdorffNoncompactness A) :
    Metric.infDist 0 (convexHull ℝ A) ≤ Real.sqrt (1 - c ^ 2) := by
  have hA_bdd : IsBounded A := Metric.isBounded_closedBall.subset hA_sub
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hex_tail : ∀ n : ℕ, ∃ x ∈ A, c < ‖dayTail q n x‖ := fun n ↦ by
    by_contra hnot; push Not at hnot
    have hχ_le : Metric.hausdorffNoncompactness A ≤ c := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨S, hS_fin, hS_net⟩ :=
        Metric.totallyBounded_iff_hasFiniteEpsNet.mp
          (totallyBounded_image_dayTrunc q n hA_bdd) η hη
      refine Metric.hausdorffNoncompactness_le_of_hasFiniteEpsNet (by positivity)
        ⟨S, hS_fin, fun x hx ↦ ?_⟩
      obtain ⟨s, hsS, hxs⟩ := hS_net (dayTrunc q n x) (mem_image_of_mem _ hx)
      have htri := dist_triangle x (dayTrunc q n x) s
      have htail : dist x (dayTrunc q n x) = ‖dayTail q n x‖ := by
        rw [dist_eq_norm]; rfl
      exact ⟨s, hsS, by linarith [hnot x hx]⟩
    linarith
  have hex_fin_tail : ∀ y : DaySpace q, ∃ N : ℕ, ∀ m ≥ N, ‖dayTail q m y‖ < δ := fun y ↦ by
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (tendsto_norm_dayTail q y) δ hδ)
    exact ⟨N, fun m hm ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN m hm⟩
  obtain ⟨x, N, hN_mono, hx_mem, htail_lt, htail_gt⟩ :=
    daySpace_exists_block_seq q hA_ne hex_tail hex_fin_tail
  have htrunc_le : ∀ j, ‖dayTrunc q (N j) (x (j + 1))‖ ≤ Real.sqrt (1 - c ^ 2) := fun j ↦ by
    have hx1 : ‖x (j + 1)‖ ^ 2 ≤ 1 := by
      have hn : ‖x (j + 1)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hA_sub (hx_mem (j + 1)))
      nlinarith [norm_nonneg (x (j + 1))]
    have hsplit := norm_sq_daySpace_split q (N j) (x (j + 1))
    have hc_sq : c ^ 2 < ‖dayTail q (N j) (x (j + 1))‖ ^ 2 :=
      pow_lt_pow_left₀ (htail_gt j) hc0.le two_ne_zero
    exact Real.le_sqrt_of_sq_le (by linarith)
  let h : ℕ → DaySpace q :=
    fun j ↦ dayTrunc q (N (j + 1)) (x (j + 1)) - dayTrunc q (N j) (x (j + 1))
  have hdecomp : ∀ j, x (j + 1) =
      dayTrunc q (N j) (x (j + 1)) + h j + dayTail q (N (j + 1)) (x (j + 1)) := fun j ↦ by
    ext m n_idx
    have hlt : N j < N (j + 1) := hN_mono (Nat.lt_add_one j)
    have hval : (x (j + 1) m : PiLp q _) =
        (dayTrunc q (N j) (x (j + 1)) m + h j m + dayTail q (N (j + 1)) (x (j + 1)) m) := by
      simp only [h, lp.coeFn_sub, Pi.sub_apply, dayTrunc_apply, dayTail_apply]
      split_ifs <;> first | omega | abel
    exact congrArg (fun v : PiLp q _ ↦ v n_idx) hval
  have hh_norm : ∀ j, ‖h j‖ ≤ 1 := fun j ↦ by
    have hdisj : ∀ n : ℕ, dayTrunc q (N j) (x (j + 1)) n = 0 ∨ h j n = 0 := fun n ↦ by
      by_cases hn : n < N j
      · right
        have hlt : n < N (j + 1) := hn.trans (hN_mono (Nat.lt_add_one j))
        have hsub_n : h j n = dayTrunc q (N (j + 1)) (x (j + 1)) n -
            dayTrunc q (N j) (x (j + 1)) n := rfl
        rw [hsub_n, dayTrunc_apply, dayTrunc_apply]
        simp [hn, hlt]
      · left; simp [dayTrunc_apply, hn]
    have hsq := daySpace_norm_add_sq_of_disjoint q hdisj
    have hsum_eq : dayTrunc q (N j) (x (j + 1)) + h j = dayTrunc q (N (j + 1)) (x (j + 1)) := by
      dsimp [h]; abel
    rw [hsum_eq] at hsq
    have htr_le : ‖dayTrunc q (N (j + 1)) (x (j + 1))‖ ≤ 1 :=
      (norm_dayTrunc_le q (N (j + 1)) (x (j + 1))).trans
        (mem_closedBall_zero_iff.mp (hA_sub (hx_mem (j + 1))))
    have htr_sq : ‖dayTrunc q (N (j + 1)) (x (j + 1))‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (dayTrunc q (N (j + 1)) (x (j + 1)))]
    nlinarith [norm_nonneg (h j), sq_nonneg ‖dayTrunc q (N j) (x (j + 1))‖]
  have hh_disj : ∀ i j : ℕ, i ≠ j → ∀ n : ℕ, h i n = 0 ∨ h j n = 0 := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → ∀ n : ℕ, h i n = 0 ∨ h j n = 0 := fun {i j} hij n ↦ by
      have hleN : N (i + 1) ≤ N j := hN_mono.monotone (Nat.succ_le_of_lt hij)
      by_cases hn : n < N (i + 1)
      · right
        have hn1 : n < N j := hn.trans_le hleN
        have hn2 : n < N (j + 1) := hn1.trans (hN_mono (Nat.lt_add_one j))
        have hsub_n : h j n = dayTrunc q (N (j + 1)) (x (j + 1)) n -
            dayTrunc q (N j) (x (j + 1)) n := rfl
        rw [hsub_n, dayTrunc_apply, dayTrunc_apply]
        simp [hn1, hn2]
      · left
        have hn0 : ¬ n < N i := fun hlt ↦ hn (hlt.trans (hN_mono (Nat.lt_add_one i)))
        have hsub_n : h i n = dayTrunc q (N (i + 1)) (x (i + 1)) n -
            dayTrunc q (N i) (x (i + 1)) n := rfl
        rw [hsub_n, dayTrunc_apply, dayTrunc_apply]
        simp [hn, hn0]
    intro i j hij n
    rcases lt_trichotomy i j with h1 | rfl | h2
    exacts [hlt_disj h1 n, False.elim (hij rfl), (hlt_disj h2 n).symm]
  have hzk : ∀ k : ℕ, 1 ≤ k →
      Metric.infDist 0 (convexHull ℝ A) ≤
        Real.sqrt (1 - c ^ 2) + (k : ℝ) ^ (-1 / (2 : ℝ)) + δ := by
    intro k hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let z : DaySpace q := ∑ j ∈ Finset.range k, ((k : ℝ)⁻¹) • x (j + 1)
    have hsum_inv : ∑ _j ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    have hz_mem : z ∈ convexHull ℝ A :=
      (convex_convexHull ℝ A).sum_mem (fun _ _ ↦ by positivity) hsum_inv
        fun j _ ↦ subset_convexHull ℝ A (hx_mem (j + 1))
    have hz_eq : z = ((k : ℝ)⁻¹) • ∑ j ∈ Finset.range k, x (j + 1) := Finset.smul_sum.symm
    have hsum_eq : ∑ j ∈ Finset.range k, x (j + 1) =
        (∑ j ∈ Finset.range k, dayTrunc q (N j) (x (j + 1))) +
        (∑ j ∈ Finset.range k, h j) +
        (∑ j ∈ Finset.range k, dayTail q (N (j + 1)) (x (j + 1))) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hdecomp j
    have hh_sum : ‖∑ j ∈ Finset.range k, h j‖ ≤ Real.sqrt k := by
      have hsq : ‖∑ j ∈ Finset.range k, h j‖ ^ 2 ≤ k := by
        rw [daySpace_norm_sum_sq_of_pairwise_disjoint q (Finset.range k) h
          (fun i _ j _ hij ↦ hh_disj i j hij)]
        calc ∑ j ∈ Finset.range k, ‖h j‖ ^ 2
            ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by nlinarith [hh_norm j, norm_nonneg (h j)]
          _ = k := by simp
      exact Real.le_sqrt_of_sq_le hsq
    have h1 : ‖∑ j ∈ Finset.range k, dayTrunc q (N j) (x (j + 1))‖ ≤
        k * Real.sqrt (1 - c ^ 2) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ htrunc_le j).trans (by simp))
    have h3 : ‖∑ j ∈ Finset.range k, dayTail q (N (j + 1)) (x (j + 1))‖ ≤ k * δ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (htail_lt (j + 1)).le).trans (by simp))
    have htri : ‖∑ j ∈ Finset.range k, x (j + 1)‖ ≤
        k * Real.sqrt (1 - c ^ 2) + Real.sqrt k + k * δ := by
      rw [hsum_eq]
      exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
        (add_le_add (add_le_add h1 hh_sum) h3)
    have hpow_k : (k : ℝ)⁻¹ * Real.sqrt k = (k : ℝ) ^ (-1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos]
      norm_num
    have hnorm_z : ‖z‖ ≤ Real.sqrt (1 - c ^ 2) + (k : ℝ) ^ (-1 / (2 : ℝ)) + δ := by
      rw [hz_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      calc (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.range k, x (j + 1)‖
          ≤ (k : ℝ)⁻¹ * (k * Real.sqrt (1 - c ^ 2) + Real.sqrt k + k * δ) :=
            mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hk_pos.le)
        _ = Real.sqrt (1 - c ^ 2) + (k : ℝ) ^ (-1 / (2 : ℝ)) + δ := by
            rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul, hpow_k,
              ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    exact (Metric.infDist_le_dist_of_mem hz_mem).trans (by simpa [dist_zero_left] using hnorm_z)
  have hpow_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 / (2 : ℝ))) atTop (𝓝 0) := by
    have hneg : (-1 / (2 : ℝ)) = -(1 / (2 : ℝ)) := by ring
    rw [hneg]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt (1 - c ^ 2) + (k : ℝ) ^ (-1 / (2 : ℝ)) + δ)
      atTop (𝓝 (Real.sqrt (1 - c ^ 2) + δ)) := by
    simpa using (tendsto_const_nhds.add hpow_lim).add tendsto_const_nhds
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hzk⟩)

private lemma daySpace_dual_block_norm_sq_sum_le (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : StrongDual ℝ (DaySpace q)) (hg : ‖g‖ = 1) (M : ℕ) :
    let g_n : ∀ n : ℕ, StrongDual ℝ (PiLp q (fun _ : Fin (n + 1) ↦ ℝ)) :=
      fun n ↦ g.comp (lp.singleContinuousLinearMap ℝ
        (fun k : ℕ ↦ PiLp q (fun _ : Fin (k + 1) ↦ ℝ)) 2 n)
    ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 ≤ 1 := by
  intro g_n
  have hex_unit : ∀ k : ℕ, ∃ v : PiLp q (fun _ : Fin (k + 1) ↦ ℝ),
      ‖v‖ ≤ 1 ∧ g_n k v = ‖g_n k‖ := fun k ↦ by
    have : ProperSpace (PiLp q (fun _ : Fin (k + 1) ↦ ℝ)) := FiniteDimensional.proper ℝ _
    obtain ⟨v, hv_mem, hv_max⟩ := (isCompact_closedBall
      (0 : PiLp q (fun _ : Fin (k + 1) ↦ ℝ)) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one) (g_n k).continuous.continuousOn
    refine ⟨v, mem_closedBall_zero_iff.mp hv_mem, le_antisymm ?_ ?_⟩
    · exact ((le_abs_self _).trans ((g_n k).le_opNorm v)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hv_mem))
    · have h0_le : 0 ≤ g_n k v :=
        (norm_nonneg (g_n k 0)).trans
          (by simpa using hv_max (Metric.mem_closedBall_self zero_le_one))
      refine ContinuousLinearMap.opNorm_le_bound (g_n k) h0_le fun w ↦ ?_
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hpos_w : g_n k ((‖w‖⁻¹ : ℝ) • w) ≤ g_n k v := hv_max <| by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']
        have hneg_w : g_n k (-(‖w‖⁻¹ : ℝ) • w) ≤ g_n k v := hv_max <| by
          rw [mem_closedBall_zero_iff, neg_smul, norm_neg, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
        rw [map_smul, smul_eq_mul] at hpos_w
        rw [neg_smul, map_neg, map_smul, smul_eq_mul] at hneg_w
        have habs : |g_n k w| ≤ g_n k v * ‖w‖ := by
          rw [abs_le]
          constructor
          · have := mul_le_mul_of_nonneg_right hneg_w hw_pos.le
            field_simp [hw_pos.ne'] at this; linarith
          · have := mul_le_mul_of_nonneg_right hpos_w hw_pos.le
            field_simp [hw_pos.ne'] at this; linarith
        simpa [Real.norm_eq_abs] using habs
  choose v hv_norm hv_eq using hex_unit
  let u_vec : ℕ → DaySpace q := fun k ↦
    ‖g_n k‖ • lp.single (E := fun m ↦ PiLp q (fun _ : Fin (m + 1) ↦ ℝ)) 2 k (v k)
  let w : DaySpace q := ∑ k ∈ Finset.range M, u_vec k
  have hw_sq : ‖w‖ ^ 2 ≤ ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 := by
    have hdisj : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j →
        ∀ n : ℕ, u_vec i n = 0 ∨ u_vec j n = 0 := by
      intro i _ j _ hij n
      by_cases hni : n = i
      · right
        have hnj : n ≠ j := hni ▸ hij
        simp [u_vec, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_eq_of_ne hnj]
      · left
        simp [u_vec, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_eq_of_ne hni]
    rw [daySpace_norm_sum_sq_of_pairwise_disjoint q (Finset.range M) u_vec hdisj]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only [u_vec]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), lp.norm_single (by norm_num), mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hv_norm k, norm_nonneg (v k)])
  have hgw : g w = ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u_vec]
    rw [map_smul, smul_eq_mul]
    have hval : g (lp.single 2 k (v k)) = g_n k (v k) := rfl
    rw [hval, hv_eq k, sq]
  have hgw_le : ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 ≤ ‖w‖ := by
    calc ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2
        = g w := hgw.symm
      _ ≤ ‖g w‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖w‖ := g.le_opNorm w
      _ = ‖w‖ := by rw [hg, one_mul]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg w]

private lemma daySpace_kuratowski_le_of_infDist_pos (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {A : Set (DaySpace q)} (hA_sub : A ⊆ Metric.closedBall 0 1) (hA_ne : A.Nonempty)
    (hd_pos : 0 < Metric.infDist 0 (convexHull ℝ A)) :
    Metric.kuratowskiMeasure A ≤
      2 * Real.sqrt (1 - Metric.infDist 0 (convexHull ℝ A) ^ 2) := by
  have hA_bdd : IsBounded A := Metric.isBounded_closedBall.subset hA_sub
  set d : ℝ := Metric.infDist 0 (convexHull ℝ A)
  have hd1 : d ≤ 1 := by
    have hmem : dist (0 : DaySpace q) hA_ne.some ≤ 1 := by
      rw [dist_zero_left]; exact mem_closedBall_zero_iff.mp (hA_sub hA_ne.some_mem)
    exact (Metric.infDist_le_dist_of_mem (subset_convexHull ℝ A hA_ne.some_mem)).trans hmem
  have hα_bound : ∀ δ ∈ Set.Ioo (0 : ℝ) (d / 2),
      Metric.kuratowskiMeasure A ≤ 2 * Real.sqrt (1 - (d - 2 * δ) ^ 2) := by
    intro δ hδ
    set r := d - δ
    have hr_pos : 0 < r := by dsimp [r]; linarith [hδ.2]
    have hdisj : Disjoint (Metric.ball (0 : DaySpace q) r) (convexHull ℝ A) := by
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hle : d ≤ dist (0 : DaySpace q) x := Metric.infDist_le_dist_of_mem hx2
      rw [mem_ball_zero_iff, ← dist_zero_left] at hx1
      have hlt_r : dist (0 : DaySpace q) x < d - δ := hx1
      linarith [hδ.1]
    obtain ⟨f, u, hfu1, hfu2⟩ := geometric_hahn_banach_open
      (convex_ball (0 : DaySpace q) r) Metric.isOpen_ball (convex_convexHull ℝ A) hdisj
    have hu_pos : 0 < u := by simpa using hfu1 0 (mem_ball_zero_iff.mpr (by simpa using hr_pos))
    have hf_norm_le : ‖f‖ ≤ u / r := by
      refine ContinuousLinearMap.opNorm_le_bound f (by positivity) fun z ↦ ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hθ_lim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * ‖f z‖) atTop
            (𝓝 ((1 - 0) * ‖f z‖)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const _
        have hle : (1 - 0) * ‖f z‖ ≤ (u / r) * ‖z‖ := by
          refine le_of_tendsto hθ_lim (Eventually.of_forall fun n : ℕ ↦ ?_)
          set θ : ℝ := 1 - 1 / ((n : ℝ) + 2)
          have hθ0 : 0 < θ := by
            have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            dsimp [θ]; linarith
          have hθ1 : θ < 1 := by
            have : 0 < 1 / ((n : ℝ) + 2) := by positivity
            dsimp [θ]; linarith
          have hmem : ∀ s : ℝ, |s| = 1 → ((s * θ * r) / ‖z‖) • z ∈ Metric.ball (0 : _) r := by
            intro s hs
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, hs,
              one_mul, abs_of_pos hθ0, abs_of_pos hr_pos, abs_norm, div_mul_cancel₀ _ hz_pos.ne']
            exact mul_lt_of_lt_one_left hr_pos hθ1
          have hpos_f : θ * f z < (u / r) * ‖z‖ := by
            have hlt := hfu1 (((1 * θ * r) / ‖z‖) • z) (hmem 1 abs_one)
            rw [one_mul, map_smul, smul_eq_mul] at hlt
            calc θ * f z = (‖z‖ / r) * (((θ * r) / ‖z‖) * f z) := by
                  field_simp [hz_pos.ne', hr_pos.ne']
              _ < (‖z‖ / r) * u := mul_lt_mul_of_pos_left hlt (by positivity)
              _ = (u / r) * ‖z‖ := by ring
          have hneg_f : -(θ * f z) < (u / r) * ‖z‖ := by
            have hlt := hfu1 ((((-1 : ℝ) * θ * r) / ‖z‖) • z) (hmem (-1) (by norm_num))
            rw [map_smul, smul_eq_mul] at hlt
            calc -(θ * f z) = (‖z‖ / r) * ((((-1 : ℝ) * θ * r) / ‖z‖) * f z) := by
                  field_simp [hz_pos.ne', hr_pos.ne']
              _ < (‖z‖ / r) * u := mul_lt_mul_of_pos_left hlt (by positivity)
              _ = (u / r) * ‖z‖ := by ring
          have habs : |θ * f z| ≤ (u / r) * ‖z‖ := (abs_lt.mpr ⟨by linarith, hpos_f⟩).le
          rwa [Real.norm_eq_abs, ← abs_of_pos hθ0, ← abs_mul]
        simpa using hle
    have hf_pos : 0 < ‖f‖ := by
      have hb₀ := hfu2 hA_ne.some (subset_convexHull ℝ A hA_ne.some_mem)
      have hle : u ≤ ‖f‖ * ‖hA_ne.some‖ := hb₀.trans ((le_abs_self _).trans (f.le_opNorm _))
      by_contra hnot
      have hf0 : ‖f‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg f)
      rw [hf0, zero_mul] at hle; linarith
    let g : StrongDual ℝ (DaySpace q) := (‖f‖⁻¹) • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
    have hg_ge : ∀ x ∈ A, r ≤ g x := fun x hx ↦ by
      have hfx := hfu2 x (subset_convexHull ℝ A hx)
      have hru : r * ‖f‖ ≤ u := by rw [mul_comm]; exact (le_div_iff₀ hr_pos).mp hf_norm_le
      calc r = ‖f‖⁻¹ * (r * ‖f‖) := by field_simp [hf_pos.ne']
        _ ≤ ‖f‖⁻¹ * u := mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hf_pos.le)
        _ ≤ ‖f‖⁻¹ * f x := mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr hf_pos.le)
        _ = g x := rfl
    let g_n : ∀ k : ℕ, StrongDual ℝ (PiLp q (fun _ : Fin (k + 1) ↦ ℝ)) :=
      fun k ↦ g.comp (lp.singleContinuousLinearMap ℝ
        (fun m : ℕ ↦ PiLp q (fun _ : Fin (m + 1) ↦ ℝ)) 2 k)
    have hsum_range : ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 ≤ 1 :=
      daySpace_dual_block_norm_sq_sum_le q g hg_norm
    have hc_sum : Summable (fun k ↦ ‖g_n k‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_range
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ.1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
      hc_sum.hasSum.tendsto_sum_nat (δ ^ 2 / 2) (half_pos hδsq))
    have hico_lt : ∀ M ≥ N, ∑ k ∈ Finset.Ico N M, ‖g_n k‖ ^ 2 < δ ^ 2 := fun M hNM ↦ by
      have h1 := hN N le_rfl; have h2 := hN M hNM; rw [Real.dist_eq, abs_lt] at h1 h2
      have hsplit : ∑ k ∈ Finset.range M, ‖g_n k‖ ^ 2 =
          (∑ k ∈ Finset.range N, ‖g_n k‖ ^ 2) + ∑ k ∈ Finset.Ico N M, ‖g_n k‖ ^ 2 :=
        (Finset.sum_range_add_sum_Ico _ hNM).symm
      linarith
    have htrunc_ge : ∀ x ∈ A, d - 2 * δ ≤ ‖dayTrunc q N x‖ := fun x hx ↦ by
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hA_sub hx)
      have hM_le : ∀ M ≥ N, g (dayTrunc q M x) ≤ ‖dayTrunc q N x‖ + δ := fun M hNM ↦ by
        have hsum_g : g (dayTrunc q M x) = ∑ k ∈ Finset.range M, g_n k (x k) := by
          rw [← sum_single_eq_dayTrunc, map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ rfl
        have hsplit : ∑ k ∈ Finset.range M, ‖g_n k‖ * ‖x k‖ =
            (∑ k ∈ Finset.range N, ‖g_n k‖ * ‖x k‖) +
              ∑ k ∈ Finset.Ico N M, ‖g_n k‖ * ‖x k‖ :=
          (Finset.sum_range_add_sum_Ico _ hNM).symm
        have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun k ↦ ‖g_n k‖)
          (fun k ↦ ‖x k‖)
        have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico N M) (fun k ↦ ‖g_n k‖)
          (fun k ↦ ‖x k‖)
        have hgN : Real.sqrt (∑ k ∈ Finset.range N, ‖g_n k‖ ^ 2) ≤ 1 :=
          Real.sqrt_le_one.mpr (hsum_range N)
        have hgIco : Real.sqrt (∑ k ∈ Finset.Ico N M, ‖g_n k‖ ^ 2) ≤ δ :=
          (Real.sqrt_le_sqrt (hico_lt M hNM).le).trans_eq (Real.sqrt_sq hδ.1.le)
        have hxN : Real.sqrt (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) = ‖dayTrunc q N x‖ := by
          have hs := lp.norm_sum_single (E := fun n : ℕ ↦ PiLp q (fun _ : Fin (n + 1) ↦ ℝ))
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (fun k ↦ x k) (Finset.range N)
          have htr2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
          rw [htr2, sum_single_eq_dayTrunc q N] at hs
          have hs' : ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 = ‖dayTrunc q N x‖ ^ 2 := by
            simpa [Real.rpow_two] using hs.symm
          rw [hs', Real.sqrt_sq (norm_nonneg _)]
        have hxIco : Real.sqrt (∑ k ∈ Finset.Ico N M, ‖x k‖ ^ 2) ≤ 1 := by
          have hs := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
            x (Finset.Ico N M)
          have htr2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
          rw [htr2] at hs
          have hle1 : ∑ k ∈ Finset.Ico N M, ‖x k‖ ^ 2 ≤ 1 := by
            have hsq1 : ‖x‖ ^ (2 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx1 zero_le_two
            simpa [Real.rpow_two] using hs.trans hsq1
          exact Real.sqrt_le_one.mpr hle1
        calc g (dayTrunc q M x)
            = ∑ k ∈ Finset.range M, g_n k (x k) := hsum_g
          _ ≤ ∑ k ∈ Finset.range M, ‖g_n k‖ * ‖x k‖ :=
              Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans ((g_n k).le_opNorm (x k))
          _ = (∑ k ∈ Finset.range N, ‖g_n k‖ * ‖x k‖) +
                ∑ k ∈ Finset.Ico N M, ‖g_n k‖ * ‖x k‖ := hsplit
          _ ≤ Real.sqrt (∑ k ∈ Finset.range N, ‖g_n k‖ ^ 2) *
                Real.sqrt (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) +
                Real.sqrt (∑ k ∈ Finset.Ico N M, ‖g_n k‖ ^ 2) *
                Real.sqrt (∑ k ∈ Finset.Ico N M, ‖x k‖ ^ 2) := add_le_add hcs1 hcs2
          _ ≤ 1 * ‖dayTrunc q N x‖ + δ * 1 := by
              rw [hxN]
              exact add_le_add (mul_le_mul_of_nonneg_right hgN (norm_nonneg _))
                (mul_le_mul hgIco hxIco (Real.sqrt_nonneg _) hδ.1.le)
          _ = ‖dayTrunc q N x‖ + δ := by ring
      have hgx_le : g x ≤ ‖dayTrunc q N x‖ + δ :=
        le_of_tendsto (g.continuous.continuousAt.tendsto.comp (tendsto_dayTrunc q x))
          (eventually_atTop.mpr ⟨N, hM_le⟩)
      have hgx_ge := hg_ge x hx; dsimp [r] at hgx_ge; linarith
    set R_tail := Real.sqrt (1 - (d - 2 * δ) ^ 2)
    have htail_bound : ∀ x ∈ A, ‖dayTail q N x‖ ≤ R_tail := fun x hx ↦ by
      have hx1 : ‖x‖ ^ 2 ≤ 1 := by
        have hn := mem_closedBall_zero_iff.mp (hA_sub hx)
        nlinarith [norm_nonneg x]
      have htr_sq : (d - 2 * δ) ^ 2 ≤ ‖dayTrunc q N x‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith [hδ.2]) (htrunc_ge x hx) 2
      have hsplit := norm_sq_daySpace_split q N x
      exact Real.le_sqrt_of_sq_le (by linarith)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨S, hS_fin, hS_net⟩ := Metric.totallyBounded_iff_hasFiniteEpsNet.mp
      (totallyBounded_image_dayTrunc q N hA_bdd) (η / 2) (half_pos hη)
    let e := hS_fin.toFinset.equivFin
    refine Metric.kuratowskiMeasure_le_of_hasDiamCover (n := hS_fin.toFinset.card) (by positivity)
      (Metric.hasDiamCover_iff.mpr
        ⟨fun i ↦ {x ∈ A | dist (dayTrunc q N x) (e.symm i).1 < η / 2}, ?_, ?_⟩)
    · intro x hx
      obtain ⟨s, hsS, hxs⟩ := hS_net (dayTrunc q N x) (mem_image_of_mem _ hx)
      exact mem_iUnion.mpr ⟨e ⟨s, hS_fin.mem_toFinset.mpr hsS⟩, by simpa using ⟨hx, hxs⟩⟩
    · intro i
      set s := (e.symm i).1
      refine ⟨hA_bdd.subset fun _ hx ↦ hx.1,
        Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_⟩
      have hx_eq : dayTrunc q N x + dayTail q N x = x := by
        change dayTrunc q N x + (x - dayTrunc q N x) = x; abel
      have hy_eq : dayTrunc q N y + dayTail q N y = y := by
        change dayTrunc q N y + (y - dayTrunc q N y) = y; abel
      have hsub : x - y = (dayTrunc q N x - s) - (dayTrunc q N y - s) +
          (dayTail q N x - dayTail q N y) := by
        conv_lhs => rw [← hx_eq, ← hy_eq]
        abel
      have h1 : ‖dayTrunc q N x - s‖ < η / 2 := by rw [← dist_eq_norm]; exact hx.2
      have h2 : ‖dayTrunc q N y - s‖ < η / 2 := by rw [← dist_eq_norm]; exact hy.2
      have h3 : ‖dayTail q N x‖ ≤ R_tail := htail_bound x hx.1
      have h4 : ‖dayTail q N y‖ ≤ R_tail := htail_bound y hy.1
      rw [dist_eq_norm, hsub]
      calc ‖(dayTrunc q N x - s) - (dayTrunc q N y - s) + (dayTail q N x - dayTail q N y)‖
          ≤ ‖dayTrunc q N x - s‖ + ‖dayTrunc q N y - s‖ +
              (‖dayTail q N x‖ + ‖dayTail q N y‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
        _ ≤ η / 2 + η / 2 + (R_tail + R_tail) := by gcongr
        _ = 2 * R_tail + η := by ring
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (1 - (d - 2 * ((d / 2) / ((n : ℝ) + 2))) ^ 2))
      atTop (𝓝 (2 * Real.sqrt (1 - d ^ 2))) := by
    have hseq : Tendsto (fun n : ℕ ↦ (d / 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : Continuous (fun t : ℝ ↦ 2 * Real.sqrt (1 - (d - 2 * t) ^ 2)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)))
    have h := hcont.continuousAt.tendsto.comp hseq
    dsimp only [Function.comp_def] at h
    rwa [mul_zero, sub_zero] at h
  refine ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦ hα_bound _ ⟨?_, ?_⟩)
  · exact div_pos (half_pos hd_pos) (by positivity)
  · exact div_lt_self (half_pos hd_pos) (by linarith)

private lemma sqrt_eq_rpow_half (x : ℝ) : (x : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm

/-- **Goebel–Sękowski Hausdorff modulus** on `DaySpace q` (`1 ≤ q ≤ ∞`):
`Δ_{DaySpace q, χ}(ε) = 1 - √(1 - ε ^ 2)` for `ε ∈ [0, 1]`. -/
theorem daySpace_hausdorffModulus (q : ℝ≥0∞) [Fact (1 ≤ q)] {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.hausdorffNoncompactness ε =
      1 - Real.sqrt (1 - ε ^ 2) := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  rcases hε.2.eq_or_lt with rfl | hε1
  · simp only [one_pow, sub_self, Real.sqrt_zero, sub_zero]
    refine le_antisymm (NormedSpace.noncompactConvexityModulus_le_one _ _ _)
      (NormedSpace.le_noncompactConvexityModulus_iff.mpr ⟨le_rfl, fun A hA hχA ↦ ?_⟩)
    have hball : Metric.hausdorffNoncompactness (Metric.closedBall (0 : DaySpace q) 1) = 1 :=
      Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional
        (not_finiteDimensional_daySpace q) 0
    have hle := Metric.hausdorffNoncompactness_mono hA Metric.isBounded_closedBall
    linarith
  · refine le_antisymm ?_ ?_
    · have hlim : Tendsto (fun n : ℕ ↦ 1 - Real.sqrt (1 - (ε + (1 - ε) / ((n : ℝ) + 2)) ^ 2))
          atTop (𝓝 (1 - Real.sqrt (1 - ε ^ 2))) := by
        have hseq : Tendsto (fun n : ℕ ↦ ε + (1 - ε) / ((n : ℝ) + 2)) atTop (𝓝 (ε + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hcont : Continuous (fun t : ℝ ↦ 1 - Real.sqrt (1 - t ^ 2)) :=
          continuous_const.sub
            (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
        have h := hcont.continuousAt.tendsto.comp hseq
        dsimp only [Function.comp_def] at h
        rwa [add_zero] at h
      refine ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦ ?_)
      set r := ε + (1 - ε) / ((n : ℝ) + 2)
      have hr_gt : ε < r := by
        have : 0 < (1 - ε) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hε1) (by positivity)
        dsimp [r]; linarith
      have hr_lt : r < 1 := by
        have : (1 - ε) / ((n : ℝ) + 2) < 1 - ε := div_lt_self (sub_pos.mpr hε1) (by linarith)
        dsimp [r]; linarith
      have hr_pos : 0 < r := hε.1.trans_lt hr_gt
      let ι := dayEmbedL2 q
      let u : ℕ → DaySpace q := fun m ↦
        Real.sqrt (1 - r ^ 2) • ι (NormedSpace.lpBasis 2 (by norm_num) 0) +
          r • ι (NormedSpace.lpBasis 2 (by norm_num) (m + 1))
      have hu_norm : ∀ m, ‖u m‖ ≤ 1 := fun m ↦ by
        have hdisj : ∀ k : ℕ,
            (Real.sqrt (1 - r ^ 2) • ι (NormedSpace.lpBasis 2 (by norm_num) 0)) k = 0 ∨
              (r • ι (NormedSpace.lpBasis 2 (by norm_num) (m + 1))) k = 0 := fun k ↦ by
          rcases eq_or_ne k 0 with rfl | hk0
          · right
            rw [lp.coeFn_smul, Pi.smul_apply, ← norm_eq_zero, norm_smul]
            have hsingle : ‖ι (NormedSpace.lpBasis 2 (by norm_num) (m + 1)) 0‖ =
                ‖NormedSpace.lpBasis 2 (by norm_num) (m + 1) 0‖ :=
              PiLp.norm_single q (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) _
            rw [hsingle, NormedSpace.lpBasis_apply]
            simp
          · left
            rw [lp.coeFn_smul, Pi.smul_apply, ← norm_eq_zero, norm_smul]
            have hsingle : ‖ι (NormedSpace.lpBasis 2 (by norm_num) 0) k‖ =
                ‖NormedSpace.lpBasis 2 (by norm_num) 0 k‖ :=
              PiLp.norm_single q (fun _ : Fin (k + 1) ↦ ℝ) (0 : Fin (k + 1)) _
            rw [hsingle, NormedSpace.lpBasis_apply]
            simp [hk0]
        have hsq := daySpace_norm_add_sq_of_disjoint q hdisj
        rw [norm_smul, norm_smul, ι.norm_map, ι.norm_map,
          NormedSpace.norm_lpBasis, NormedSpace.norm_lpBasis, mul_one, mul_one,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hr_pos.le,
          Real.sq_sqrt (by nlinarith)] at hsq
        have hsq1 : ‖u m‖ ^ 2 = 1 := by dsimp [u]; linarith
        nlinarith [norm_nonneg (u m)]
      have hu_sub : Set.range u ⊆ Metric.closedBall 0 1 :=
        range_subset_iff.mpr fun m ↦ mem_closedBall_zero_iff.mpr (hu_norm m)
      have hu_bdd : IsBounded (Set.range u) := Metric.isBounded_closedBall.subset hu_sub
      have hu_dist : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → dist (u m₁) (u m₂) = Real.sqrt 2 * r :=
          fun {m₁ m₂} hne ↦ by
        have hsub : u m₁ - u m₂ =
            r • ι (NormedSpace.lpBasis 2 (by norm_num) (m₁ + 1) -
              NormedSpace.lpBasis 2 (by norm_num) (m₂ + 1)) := by
          dsimp [u]; rw [map_sub]; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hr_pos.le, ι.norm_map,
          NormedSpace.norm_lpBasis_sub 2 (by norm_num) (Nat.succ_ne_succ_iff.mpr hne),
          sqrt_eq_rpow_half 2, mul_comm]
      have hu_inj : Function.Injective u := fun m₁ m₂ heq ↦ by
        by_contra hne
        have hd := hu_dist hne; rw [heq, dist_self] at hd
        have : 0 < Real.sqrt 2 * r := by positivity
        linarith
      have hβ_ge : Real.sqrt 2 * r ≤ Metric.istratescuNoncompactness (Set.range u) :=
        Metric.le_istratescuNoncompactness_of_isInfinitelySeparated hu_bdd
          ⟨u, hu_inj, fun m ↦ mem_range_self m, fun _ _ hne ↦ (hu_dist hne).ge⟩
      have hχ_ge : r ≤ Metric.hausdorffNoncompactness (Set.range u) := by
        have h := hβ_ge.trans (daySpace_istratescu_le_sqrt_two_mul_hausdorff q hu_bdd)
        exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr zero_lt_two)
      have hinf_ge : Real.sqrt (1 - r ^ 2) ≤ Metric.infDist 0 (convexHull ℝ (Set.range u)) := by
        let eval00 : DaySpace q →L[ℝ] ℝ :=
          (PiLp.proj (𝕜 := ℝ) q (fun _ : Fin 1 ↦ ℝ) 0).comp
            (lp.evalCLM ℝ (fun k : ℕ ↦ PiLp q (fun _ : Fin (k + 1) ↦ ℝ)) 2 0)
        have hconv : Convex ℝ {w : DaySpace q | eval00 w = Real.sqrt (1 - r ^ 2)} :=
          (convex_singleton (Real.sqrt (1 - r ^ 2))).linear_preimage eval00.toLinearMap
        have hu00 : Set.range u ⊆ {w : DaySpace q | eval00 w = Real.sqrt (1 - r ^ 2)} := by
          rintro _ ⟨m, rfl⟩
          have hval : eval00 (u m) = Real.sqrt (1 - r ^ 2) *
              (PiLp.single q (0 : Fin 1) (NormedSpace.lpBasis 2 (by norm_num) 0 0) :
                PiLp q (fun _ : Fin 1 ↦ ℝ)) 0 +
              r * (PiLp.single q (0 : Fin 1) (NormedSpace.lpBasis 2 (by norm_num) (m + 1) 0) :
                PiLp q (fun _ : Fin 1 ↦ ℝ)) 0 := rfl
          change eval00 (u m) = Real.sqrt (1 - r ^ 2)
          rw [hval]
          simp [NormedSpace.lpBasis_apply]
        refine (Metric.le_infDist (convexHull_nonempty_iff.mpr ⟨_, mem_range_self 0⟩)).mpr
          fun z hz ↦ ?_
        have hz00 : eval00 z = Real.sqrt (1 - r ^ 2) := convexHull_min hu00 hconv hz
        have hle1 : |eval00 z| ≤ ‖z 0‖ := by
          simpa [eval00, Real.norm_eq_abs] using PiLp.norm_apply_le (z 0) 0
        have hle2 : ‖z 0‖ ≤ ‖z‖ := lp.norm_apply_le_norm (by norm_num) z 0
        rw [hz00, abs_of_nonneg (Real.sqrt_nonneg _)] at hle1
        rw [dist_zero_left]; exact hle1.trans hle2
      exact (NormedSpace.noncompactConvexityModulus_le hu_sub (hr_gt.trans_le hχ_ge)).trans
        (by linarith)
    · refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
        ⟨sub_le_self 1 (Real.sqrt_nonneg _), fun A hA_sub hA_χ ↦ ?_⟩
      have hA_ne : A.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.hausdorffNoncompactness_empty] at hA_χ
        linarith [hε.1]
      have hlim : Tendsto
          (fun n : ℕ ↦ Real.sqrt
            (1 - (ε + (Metric.hausdorffNoncompactness A - ε) / ((n : ℝ) + 2)) ^ 2))
          atTop (𝓝 (Real.sqrt (1 - ε ^ 2))) := by
        have hseq : Tendsto
            (fun n : ℕ ↦ ε + (Metric.hausdorffNoncompactness A - ε) / ((n : ℝ) + 2))
            atTop (𝓝 (ε + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hcont : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
        have h := hcont.continuousAt.tendsto.comp hseq
        dsimp only [Function.comp_def] at h
        rwa [add_zero] at h
      have hinf_le : Metric.infDist 0 (convexHull ℝ A) ≤ Real.sqrt (1 - ε ^ 2) := by
        refine ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦
          daySpace_infDist_le_of_lt_hausdorff q hA_sub hA_ne ?_ ?_)
        · have : 0 < (Metric.hausdorffNoncompactness A - ε) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr hA_χ) (by positivity)
          linarith [hε.1]
        · have : (Metric.hausdorffNoncompactness A - ε) / ((n : ℝ) + 2) <
              Metric.hausdorffNoncompactness A - ε := div_lt_self (sub_pos.mpr hA_χ) (by linarith)
          linarith
      linarith

/-- **Goebel–Sękowski Istrăţescu modulus** on `DaySpace q` (`1 ≤ q ≤ ∞`):
`Δ_{DaySpace q, β}(ε) = 1 - √(1 - ε ^ 2 / 2)` for `ε ∈ [0, √2]`. -/
theorem daySpace_istratescuModulus (q : ℝ≥0∞) [Fact (1 ≤ q)] {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) :
    NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.istratescuNoncompactness ε =
      1 - Real.sqrt (1 - ε ^ 2 / 2) := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hup : NormedSpace.noncompactConvexityModulus (DaySpace q)
      Metric.istratescuNoncompactness ε ≤ 1 - Real.sqrt (1 - ε ^ 2 / 2) := by
    have hle := daySpace_modulus_le_l2_istratescu q ε
    have hε' : ε ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (1 / (2 : ℝ))) := by
      rwa [sqrt_eq_rpow_half 2]
    rw [NormedSpace.lp_noncompactConvexityModulus_istratescu 2 one_lt_two hε',
      Real.rpow_two, sqrt_eq_rpow_half] at hle
    exact hle
  refine le_antisymm hup (NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨sub_le_self 1 (Real.sqrt_nonneg _), fun A hA_sub hA_β ↦ ?_⟩)
  have hA_bdd : IsBounded A := Metric.isBounded_closedBall.subset hA_sub
  have hβ_le_χ := daySpace_istratescu_le_sqrt_two_mul_hausdorff q hA_bdd
  have hball : Metric.hausdorffNoncompactness (Metric.closedBall (0 : DaySpace q) 1) = 1 :=
    Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional
      (not_finiteDimensional_daySpace q) 0
  have hχ_le_1 : Metric.hausdorffNoncompactness A ≤ 1 :=
    (Metric.hausdorffNoncompactness_mono hA_sub Metric.isBounded_closedBall).trans_eq hball
  rcases hε.2.eq_or_lt with rfl | hε_lt
  · have : Real.sqrt 2 * Metric.hausdorffNoncompactness A ≤ Real.sqrt 2 :=
      mul_le_of_le_one_right (Real.sqrt_nonneg 2) hχ_le_1
    linarith
  · have hχ_gt : ε / Real.sqrt 2 < Metric.hausdorffNoncompactness A :=
      (div_lt_iff₀' (Real.sqrt_pos.mpr zero_lt_two)).mpr (hA_β.trans_le hβ_le_χ)
    have hmem : ε / Real.sqrt 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hε.1 (Real.sqrt_nonneg 2),
        (div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr hε_lt.le⟩
    have hmod := (NormedSpace.le_noncompactConvexityModulus_iff.mp
      (daySpace_hausdorffModulus q hmem).ge).2 A hA_sub hχ_gt
    have hsq : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    rwa [hsq] at hmod

/-- **Goebel–Sękowski Kuratowski modulus** on `DaySpace q` (`1 ≤ q ≤ ∞`):
`Δ_{DaySpace q, α}(ε) = 1 - √(1 - (ε / 2) ^ 2)` for `ε ∈ [0, 2]`. -/
theorem daySpace_kuratowskiModulus (q : ℝ≥0∞) [Fact (1 ≤ q)] {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.kuratowskiMeasure ε =
      1 - Real.sqrt (1 - (ε / 2) ^ 2) := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hup : NormedSpace.noncompactConvexityModulus (DaySpace q)
      Metric.kuratowskiMeasure ε ≤ 1 - Real.sqrt (1 - (ε / 2) ^ 2) := by
    have hle := daySpace_modulus_le_l2_kuratowski q ε
    rw [NormedSpace.lp_noncompactConvexityModulus_kuratowski 2 one_lt_two hε,
      Real.rpow_two, sqrt_eq_rpow_half] at hle
    exact hle
  refine le_antisymm hup (NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨sub_le_self 1 (Real.sqrt_nonneg _), fun A hA_sub hA_α ↦ ?_⟩)
  rcases hε.2.eq_or_lt with rfl | hε2
  · have hle := (Metric.kuratowskiMeasure_mono hA_sub Metric.isBounded_closedBall).trans <| by
      simpa using Metric.kuratowskiMeasure_closedBall_le (x := (0 : DaySpace q)) zero_le_one
    linarith
  · have hA_ne : A.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.kuratowskiMeasure_empty] at hA_α
      linarith [hε.1]
    set d : ℝ := Metric.infDist 0 (convexHull ℝ A)
    rcases (Metric.infDist_nonneg (x := (0 : DaySpace q)) (s := convexHull ℝ A)).eq_or_lt with
        hd0 | hd_pos
    · have hd0' : d = 0 := hd0.symm
      rw [hd0', sub_zero]
      exact sub_le_self 1 (Real.sqrt_nonneg _)
    · have hd1 : d ≤ 1 := by
        have hmem : dist (0 : DaySpace q) hA_ne.some ≤ 1 := by
          rw [dist_zero_left]; exact mem_closedBall_zero_iff.mp (hA_sub hA_ne.some_mem)
        exact (Metric.infDist_le_dist_of_mem (subset_convexHull ℝ A hA_ne.some_mem)).trans hmem
      have hα_le := daySpace_kuratowski_le_of_infDist_pos q hA_sub hA_ne hd_pos
      have hε2_le : ε / 2 ≤ Real.sqrt (1 - d ^ 2) := by dsimp [d]; linarith
      have hsq_le : (ε / 2) ^ 2 ≤ 1 - d ^ 2 := by
        calc (ε / 2) ^ 2 ≤ Real.sqrt (1 - d ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by linarith [hε.1]) hε2_le 2
          _ = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith [hd_pos.le])
      have hd_le : d ≤ Real.sqrt (1 - (ε / 2) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      have hd_le' : Metric.infDist 0 (convexHull ℝ A) ≤ Real.sqrt (1 - (ε / 2) ^ 2) := hd_le
      linarith

/-- Goebel–Sękowski Kuratowski modulus on Day's space `D_1`:
`Δ_{D_1, α}(ε) = 1 - √(1 - (ε / 2) ^ 2)` for `ε ∈ [0, 2]`. -/
theorem dayD1_kuratowskiModulus {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    NormedSpace.noncompactConvexityModulus DayD1 Metric.kuratowskiMeasure ε =
      1 - Real.sqrt (1 - (ε / 2) ^ 2) :=
  daySpace_kuratowskiModulus 1 hε

/-- Goebel–Sękowski Istrăţescu modulus on Day's space `D_1`:
`Δ_{D_1, β}(ε) = 1 - √(1 - ε ^ 2 / 2)` for `ε ∈ [0, √2]`. -/
theorem dayD1_istratescuModulus {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) :
    NormedSpace.noncompactConvexityModulus DayD1 Metric.istratescuNoncompactness ε =
      1 - Real.sqrt (1 - ε ^ 2 / 2) :=
  daySpace_istratescuModulus 1 hε

/-- Goebel–Sękowski Kuratowski modulus on Day's space `D_∞`:
`Δ_{D_∞, α}(ε) = 1 - √(1 - (ε / 2) ^ 2)` for `ε ∈ [0, 2]`. -/
theorem dayDInf_kuratowskiModulus {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    NormedSpace.noncompactConvexityModulus DayDInf Metric.kuratowskiMeasure ε =
      1 - Real.sqrt (1 - (ε / 2) ^ 2) :=
  daySpace_kuratowskiModulus ∞ hε

/-- Goebel–Sękowski Istrăţescu modulus on Day's space `D_∞`:
`Δ_{D_∞, β}(ε) = 1 - √(1 - ε ^ 2 / 2)` for `ε ∈ [0, √2]`. -/
theorem dayDInf_istratescuModulus {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) :
    NormedSpace.noncompactConvexityModulus DayDInf Metric.istratescuNoncompactness ε =
      1 - Real.sqrt (1 - ε ^ 2 / 2) :=
  daySpace_istratescuModulus ∞ hε

private lemma daySpace_kuratowski_lt_istratescu (q : ℝ≥0∞) [Fact (1 ≤ q)] {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (Real.sqrt 2)) :
    NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.kuratowskiMeasure ε <
      NormedSpace.noncompactConvexityModulus (DaySpace q) Metric.istratescuNoncompactness ε := by
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [daySpace_kuratowskiModulus q ⟨hε.1.le, hε.2.trans hsqrt2_le⟩,
    daySpace_istratescuModulus q ⟨hε.1.le, hε.2⟩]
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hε_sq_le : ε ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ hε.1.le hε.2 2).trans_eq (Real.sq_sqrt zero_le_two)
  have hlt_rad : 1 - ε ^ 2 / 2 < 1 - (ε / 2) ^ 2 := by
    have : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
    linarith
  have hsqrt_lt : Real.sqrt (1 - ε ^ 2 / 2) < Real.sqrt (1 - (ε / 2) ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith) hlt_rad
  linarith

/-- Strict separation `Δ_{D_1, α}(ε) < Δ_{D_1, β}(ε)` for every `ε ∈ (0, √2]`. -/
theorem dayD1_kuratowskiModulus_lt_istratescuModulus {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (Real.sqrt 2)) :
    NormedSpace.noncompactConvexityModulus DayD1 Metric.kuratowskiMeasure ε <
      NormedSpace.noncompactConvexityModulus DayD1 Metric.istratescuNoncompactness ε :=
  daySpace_kuratowski_lt_istratescu 1 hε

/-- Strict separation `Δ_{D_∞, α}(ε) < Δ_{D_∞, β}(ε)` for every `ε ∈ (0, √2]`. -/
theorem dayDInf_kuratowskiModulus_lt_istratescuModulus {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (Real.sqrt 2)) :
    NormedSpace.noncompactConvexityModulus DayDInf Metric.kuratowskiMeasure ε <
      NormedSpace.noncompactConvexityModulus DayDInf Metric.istratescuNoncompactness ε :=
  daySpace_kuratowski_lt_istratescu ∞ hε

/-- On Day's space `D_1`, the Kuratowski measure of noncompactness `α` is neither minimalizable nor
strictly minimalizable. -/
theorem not_isMinimalizable_kuratowski_dayD1 :
    ¬ Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set DayD1 → ℝ) ∧
      ¬ Metric.IsStrictlyMinimalizable (Metric.kuratowskiMeasure : Set DayD1 → ℝ) := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  exact not_isMinimalizable_kuratowski_of_modulus_ne DayD1 zero_le_one
    (dayD1_kuratowskiModulus_lt_istratescuModulus ⟨zero_lt_one, h1_le_sqrt2⟩).ne

/-- On Day's space `D_∞`, the Kuratowski measure of noncompactness `α` is neither minimalizable nor
strictly minimalizable. -/
theorem not_isMinimalizable_kuratowski_dayDInf :
    ¬ Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set DayDInf → ℝ) ∧
      ¬ Metric.IsStrictlyMinimalizable (Metric.kuratowskiMeasure : Set DayDInf → ℝ) := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  exact not_isMinimalizable_kuratowski_of_modulus_ne DayDInf zero_le_one
    (dayDInf_kuratowskiModulus_lt_istratescuModulus ⟨zero_lt_one, h1_le_sqrt2⟩).ne

end Papers.arxiv_2111_12407
