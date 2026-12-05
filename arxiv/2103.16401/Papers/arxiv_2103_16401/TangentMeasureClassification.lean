module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.PlaneMeasures
public import Papers.arxiv_2103_16401.TangentMeasures

import PaperLib.Probability.RandomMeasure.VagueConvergence

/-!
# Mattila [Mat05] Lemma 2.5: Null Spheres, Doubling, and Normalized Blow-Up Convergence

This module formalizes Mattila's [Mat05] precompactness, local doubling, and normalized blow-up
convergence lemma (Lemma 2.5) on $\mathbb{P}^n$ at points with a unique tangent measure ray.

## Main declarations

* `ParabolicSpace.sphere_measure_eq_zero_of_hasUniqueTangentMeasure`,
  `ParabolicSpace.frontier_closedBall_measure_eq_zero_of_hasUniqueTangentMeasure`: nullity of
  spheres and closed-ball frontiers centered at `0` under a unique tangent measure ray.
* `ParabolicSpace.parabolicRadialBump`: continuous compactly supported radial cutoff equal to `1`
  on `closedBall 0 1` and supported in `closedBall 0 2`.
* `ParabolicSpace.tendstoVague_inv_bump_smul_map_blowUp_of_hasUniqueTangentMeasure`,
  `ParabolicSpace.tendstoVague_inv_closedBall_smul_map_blowUp_of_hasUniqueTangentMeasure`:
  continuous-scale vague convergence of normalized blow-ups as `r → 0⁺` at points with a unique
  tangent measure.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function MeasureTheory Measure Metric Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace ParabolicSpace

noncomputable section

/-! ### 1. Mattila [Mat05] Lemma 2.5: Null Spheres, Doubling, and Normalized Blow-Up Convergence -/

section Lemma25

variable {n : ℕ}

/-- If `tangentMeasures μ a` is a single ray `{c • ν | 0 < c}`, then every sphere centered at `0`
of positive radius `r > 0` has `ν`-measure zero. -/
theorem sphere_measure_eq_zero_of_hasUniqueTangentMeasure
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure ν]
    {a : ParabolicSpace n} (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν})
    {r : ℝ} (hr : 0 < r) :
    ν (sphere (0 : ParabolicSpace n) r) = 0 := by
  have hν_mem : ν ∈ tangentMeasures μ a := by
    rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  have hscale : ∀ {s : ℝ}, 0 < s → ∃ c : ℝ≥0, 0 < c ∧
      ν (sphere (0 : ParabolicSpace n) s) = (c : ℝ≥0∞) * ν (sphere (0 : ParabolicSpace n) 1) := by
    intro s hs
    have hmap := map_dilate_inv_mem_tangentMeasures hν_mem hs
    rw [hray] at hmap
    obtain ⟨c, hc, hce⟩ := hmap
    refine ⟨c, hc, ?_⟩
    have hev := congr_arg (fun m : Measure (ParabolicSpace n) ↦ m (sphere (0 : ParabolicSpace n) 1))
      hce
    rw [Measure.map_apply (continuous_dilate s⁻¹).measurable isClosed_sphere.measurableSet,
      smul_apply, ENNReal.smul_def, smul_eq_mul] at hev
    have hpre :
        dilate s⁻¹ ⁻¹' sphere (0 : ParabolicSpace n) 1 = sphere (0 : ParabolicSpace n) s := by
      ext p
      simp only [mem_preimage, mem_sphere, dist_zero_right, homNorm_dilate (inv_nonneg.2 hs.le),
        inv_mul_eq_one₀ hs.ne', eq_comm]
    rwa [hpre] at hev
  by_contra hne
  obtain ⟨cr, -, hcr⟩ := hscale hr
  have hs1_ne : ν (sphere (0 : ParabolicSpace n) 1) ≠ 0 := fun h0 ↦
    hne (by rw [hcr, h0, mul_zero])
  have hs_pos : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, 0 < ν (sphere (0 : ParabolicSpace n) s) := by
    intro s hs
    obtain ⟨cs, hcs, hcs_eq⟩ := hscale (by linarith [hs.1] : 0 < s)
    rw [hcs_eq]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hcs.ne') hs1_ne
  let A : ℕ → Set ℝ := fun k ↦ {s ∈ Ioo (1 / 2 : ℝ) 1 | ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν (sphere 0 s)}
  have hcov : Ioo (1 / 2 : ℝ) 1 ⊆ ⋃ k : ℕ, A k := fun s hs ↦ by
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hs_pos s hs).ne'
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    refine mem_iUnion.2 ⟨k - 1, hs, ?_⟩
    have hk1 : ((k - 1 : ℕ) : ℝ≥0∞) + 1 = (k : ℝ≥0∞) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
    rw [hk1]
    exact hk.le
  have hfin : ∀ k : ℕ, (A k).Finite := fun k ↦ by
    by_contra hinf
    have hinf' : (A k).Infinite := hinf
    have hball_lt : ν (closedBall (0 : ParabolicSpace n) 1) < ⊤ :=
      (isCompact_closedBall (0 : ParabolicSpace n) 1).measure_lt_top
    have hδ_ne : (((k : ℝ≥0∞) + 1)⁻¹) ≠ 0 :=
      ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hδ_ne hball_lt.ne
    obtain ⟨F, hFA, hFcard⟩ := hinf'.exists_subset_card_eq M
    have hdisj : (F : Set ℝ).PairwiseDisjoint (fun s ↦ sphere (0 : ParabolicSpace n) s) := by
      intro s _ t _ hst
      rw [Function.onFun, Set.disjoint_iff]
      intro p ⟨hps, hpt⟩
      exact hst ((mem_sphere.1 hps).symm.trans (mem_sphere.1 hpt))
    have hsum : ∑ s ∈ F, ν (sphere (0 : ParabolicSpace n) s) =
        ν (⋃ s ∈ F, sphere (0 : ParabolicSpace n) s) :=
      (measure_biUnion_finset hdisj fun _ _ ↦ isClosed_sphere.measurableSet).symm
    have hsub :
        (⋃ s ∈ F, sphere (0 : ParabolicSpace n) s) ⊆ closedBall (0 : ParabolicSpace n) 1 := by
      refine iUnion₂_subset fun s hs ↦ ?_
      exact sphere_subset_closedBall.trans (closedBall_subset_closedBall (hFA hs).1.2.le)
    have hle : (M : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν (closedBall (0 : ParabolicSpace n) 1) := by
      calc (M : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹
          = ∑ _s ∈ F, ((k : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
        _ ≤ ∑ s ∈ F, ν (sphere (0 : ParabolicSpace n) s) :=
            Finset.sum_le_sum fun s hs ↦ (hFA hs).2
        _ = ν (⋃ s ∈ F, sphere (0 : ParabolicSpace n) s) := hsum
        _ ≤ ν (closedBall (0 : ParabolicSpace n) 1) := measure_mono hsub
    exact hM.not_ge hle
  have hcnt : (Ioo (1 / 2 : ℝ) 1).Countable :=
    (Set.countable_iUnion fun k ↦ (hfin k).countable).mono hcov
  have hmk : Cardinal.mk ↑(Ioo (1 / 2 : ℝ) 1) = Cardinal.continuum :=
    Cardinal.mk_Ioo_real (by norm_num)
  exact Cardinal.aleph0_lt_continuum.not_ge (hmk ▸ hcnt.le_aleph0)

/-- Frontier of `closedBall 0 r` (`r > 0`) has `ν`-measure zero under unique tangent measure. -/
theorem frontier_closedBall_measure_eq_zero_of_hasUniqueTangentMeasure
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure ν]
    {a : ParabolicSpace n} (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν})
    {r : ℝ} (hr : 0 < r) :
    ν (frontier (closedBall (0 : ParabolicSpace n) r)) = 0 :=
  measure_mono_null frontier_closedBall_subset_sphere
    (sphere_measure_eq_zero_of_hasUniqueTangentMeasure hray hr)

/-- Continuous compactly supported radial cutoff equal to `1` on `closedBall 0 1` and supported in
`closedBall 0 2`. -/
@[expose]
def parabolicRadialBump (n : ℕ) : C_c(ParabolicSpace n, ℝ) :=
  ⟨⟨fun p ↦ max 0 (min 1 (2 - p.homNorm)), by fun_prop⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ParabolicSpace n) 2)
      fun p hp ↦ by
        rw [mem_closedBall, dist_zero_right]
        by_contra hlt
        have hge : 2 < p.homNorm := not_le.1 hlt
        exact hp (max_eq_left (min_le_of_right_le (by linarith)))⟩

/-- Explicit unfolding formula for `parabolicRadialBump`. -/
theorem parabolicRadialBump_def (n : ℕ) :
    (parabolicRadialBump n : ParabolicSpace n → ℝ) = fun p ↦ max 0 (min 1 (2 - p.homNorm)) := rfl

@[simp, grind =]
theorem parabolicRadialBump_apply (n : ℕ) (p : ParabolicSpace n) :
    parabolicRadialBump n p = max 0 (min 1 (2 - p.homNorm)) := rfl

private lemma parabolicRadialBump_mem_Icc (n : ℕ) (p : ParabolicSpace n) :
    parabolicRadialBump n p ∈ Icc (0 : ℝ) 1 := by
  simp [parabolicRadialBump_apply]

private lemma parabolicRadialBump_eq_one {p : ParabolicSpace n}
    (hp : p ∈ closedBall (0 : ParabolicSpace n) 1) :
    parabolicRadialBump n p = 1 := by
  rw [mem_closedBall, dist_zero_right] at hp
  simp [parabolicRadialBump_apply, min_eq_left (by linarith : 1 ≤ 2 - p.homNorm)]

private lemma support_and_ball_bounds_of_mem_tangentMeasures
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    {a : ParabolicSpace n} (hν : ν ∈ tangentMeasures μ a) :
    a ∈ μ.support ∧ ∀ {r : ℝ}, 0 < r → 0 < μ (closedBall a r) ∧ μ (closedBall a r) < ⊤ := by
  rcases hν with ⟨hν0, hνloc, cs, rs, -, hrs, hrs0, hv⟩
  have : IsLocallyFiniteMeasure ν := hνloc
  have hν_ball : ∃ R : ℝ, 0 < R ∧ 0 < ν (ball (0 : ParabolicSpace n) R) := by
    by_contra! hnot
    have h0 : ν univ = 0 := by
      have huniv : (univ : Set (ParabolicSpace n)) = ⋃ k : ℕ, ball 0 ((k : ℝ) + 1) := by
        ext p; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
        obtain ⟨k, hk⟩ := exists_nat_gt (dist p 0)
        exact ⟨k, hk.trans (lt_add_one _)⟩
      rw [huniv]
      exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.1 (hnot ((k : ℝ) + 1) (by positivity))
    exact hν0 (Measure.ext fun s _ ↦ measure_mono_null (subset_univ s) h0)
  obtain ⟨R, hR, hνR⟩ := hν_ball
  have hlim := hνR.trans_le (hv.measure_isOpen_le_liminf isOpen_ball)
  have hev_pos : ∀ᶠ i in atTop,
      0 < (cs i • Measure.map (blowUp a (rs i)) μ) (ball (0 : ParabolicSpace n) R) :=
    eventually_lt_of_lt_liminf hlim
  have ha_supp : a ∈ μ.support := by
    rw [(nhds_basis_ball (x := a)).mem_measureSupport]
    intro ρ hρ
    have hmul0 : Tendsto (fun i ↦ rs i * R) atTop (𝓝 0) := by simpa using hrs0.mul_const R
    obtain ⟨i, hi_pos, hi_lt⟩ := (hev_pos.and (hmul0.eventually (gt_mem_nhds hρ))).exists
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_ball_zero μ a (hrs i) R] at hi_pos
    have hμ_pos : 0 < μ (ball a (rs i * R)) := pos_iff_ne_zero.2 fun h0 ↦ by
      rw [h0, mul_zero] at hi_pos; exact hi_pos.false
    exact hμ_pos.trans_le (measure_mono (ball_subset_ball hi_lt.le))
  refine ⟨ha_supp, fun {r} hr ↦ ⟨?_, (isCompact_closedBall a r).measure_lt_top⟩⟩
  exact ((Measure.mem_support_iff_forall a).1 ha_supp _ (ball_mem_nhds a hr)).trans_le
    (measure_mono ball_subset_closedBall)

private noncomputable def bumpIntegral (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n)
    (r : ℝ) : ℝ :=
  ∫ p, parabolicRadialBump n (blowUp a r p) ∂μ

private lemma bumpIntegral_eq_integral_map (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n)
    {r : ℝ} (_hr : r ≠ 0) :
    bumpIntegral μ a r = ∫ p, parabolicRadialBump n p ∂Measure.map (blowUp a r) μ :=
  (integral_map (continuous_blowUp a r).measurable.aemeasurable
    (parabolicRadialBump n).continuous.aestronglyMeasurable).symm

private lemma closedBall_le_ofReal_bumpIntegral (μ : Measure (ParabolicSpace n))
    [IsLocallyFiniteMeasure μ] (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r) :
    μ (closedBall a r) ≤ ENNReal.ofReal (bumpIntegral μ a r) := by
  have : IsLocallyFiniteMeasure (Measure.map (blowUp a r) μ) :=
    isLocallyFiniteMeasure_map_blowUp μ a hr.ne'
  have hball_eq : (Measure.map (blowUp a r) μ) (closedBall 0 1) = μ (closedBall a r) := by
    simpa using map_blowUp_closedBall_zero μ a hr 1
  rw [← hball_eq, bumpIntegral_eq_integral_map μ a hr.ne']
  exact (parabolicRadialBump n).integrable.measure_le_integral
    (ae_of_all _ fun p ↦ (parabolicRadialBump_mem_Icc n p).1)
    fun p hp ↦ (parabolicRadialBump_eq_one hp).ge

private lemma bumpIntegral_pos {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    {a : ParabolicSpace n} (hν : ν ∈ tangentMeasures μ a) {r : ℝ} (hr : 0 < r) :
    0 < bumpIntegral μ a r :=
  ENNReal.ofReal_pos.1
    (((support_and_ball_bounds_of_mem_tangentMeasures hν).2 hr).1.trans_le
      (closedBall_le_ofReal_bumpIntegral μ a hr))

private lemma continuousOn_bumpIntegral
    (μ : Measure (ParabolicSpace n)) [IsLocallyFiniteMeasure μ] (a : ParabolicSpace n) :
    ContinuousOn (bumpIntegral μ a) (Ioi 0) := by
  intro r₀ hr₀
  refine ContinuousAt.continuousWithinAt ?_
  have hr₀_pos : 0 < r₀ := hr₀
  let K : Set (ParabolicSpace n) := closedBall a (4 * r₀)
  have hK_fin : μ K ≠ ⊤ := (isCompact_closedBall a (4 * r₀)).measure_lt_top.ne
  have hbound : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator measurableSet_closedBall
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ ↦ (1 : ℝ))) ?_ ?_
    hbound ?_
  · refine eventually_of_mem (Ioo_mem_nhds (half_lt_self hr₀_pos)
      (lt_mul_of_one_lt_left hr₀_pos one_lt_two)) fun r _ ↦ ?_
    exact ((parabolicRadialBump n).continuous.comp (continuous_blowUp a r)).aestronglyMeasurable
  · refine eventually_of_mem (Ioo_mem_nhds (half_lt_self hr₀_pos)
      (lt_mul_of_one_lt_left hr₀_pos one_lt_two)) fun r ⟨hr_lo, hr_hi⟩ ↦ ae_of_all μ fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (parabolicRadialBump_mem_Icc n _).1]
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]; exact (parabolicRadialBump_mem_Icc n _).2
    · rw [indicator_of_notMem hp]
      have hr_pos : 0 < r := (half_pos hr₀_pos).trans hr_lo
      have hgt : 4 * r₀ < dist p a := not_le.1 (mt mem_closedBall.2 hp)
      have hnorm : 2 < (blowUp a r p).homNorm := by
        rw [← dist_zero_right, ← blowUp_self a r, dist_blowUp a hr_pos]
        calc (2 : ℝ) = (2 * r₀)⁻¹ * (4 * r₀) := by field_simp [hr₀_pos.ne']; norm_num
          _ < r⁻¹ * (4 * r₀) :=
              mul_lt_mul_of_pos_right (inv_strictAnti₀ hr_pos hr_hi) (by positivity)
          _ < r⁻¹ * dist p a := mul_lt_mul_of_pos_left hgt (inv_pos.2 hr_pos)
      exact le_of_eq (max_eq_left (min_le_of_right_le (by linarith)))
  · refine ae_of_all μ fun p ↦ ?_
    have hr_cont : ContinuousAt (fun r : ℝ ↦ blowUp a r p) r₀ := by
      simp only [blowUp_def, dilate_def]
      refine continuous_mk.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
      · exact (continuousAt_inv₀ hr₀_pos.ne').smul continuousAt_const
      · exact ((continuousAt_inv₀ hr₀_pos.ne').pow 2).mul continuousAt_const
    exact ((parabolicRadialBump n).continuous.continuousAt.comp hr_cont).tendsto

private noncomputable def compDilateCc (f : C_c(ParabolicSpace n, ℝ)) {M : ℝ} (hM : 0 < M) :
    C_c(ParabolicSpace n, ℝ) :=
  ⟨⟨fun p ↦ f (dilate M p), f.continuous.comp (continuous_dilate M)⟩,
    (f.hasCompactSupport.comp_homeomorph (dilateHomeomorph hM.ne')).isCompact⟩

private lemma compDilateCc_apply (f : C_c(ParabolicSpace n, ℝ)) {M : ℝ} (hM : 0 < M)
    (p : ParabolicSpace n) : compDilateCc f hM p = f (dilate M p) := rfl

private noncomputable def dilateBump (n : ℕ) (M : ℝ) (hM : 0 < M) : C_c(ParabolicSpace n, ℝ) :=
  compDilateCc (parabolicRadialBump n) (inv_pos.2 hM)

private lemma dilateBump_apply (n : ℕ) (M : ℝ) (hM : 0 < M) (p : ParabolicSpace n) :
    dilateBump n M hM p = parabolicRadialBump n (dilate M⁻¹ p) := rfl

private noncomputable def compOfPreimageClosedBall (f : C_c(ParabolicSpace n, ℝ))
    {T : ParabolicSpace n → ParabolicSpace n} (hT : Continuous T) {R M : ℝ}
    (hfR : tsupport f ⊆ closedBall (0 : ParabolicSpace n) R)
    (hpre : ∀ p, T p ∈ closedBall (0 : ParabolicSpace n) R →
      p ∈ closedBall (0 : ParabolicSpace n) M) :
    C_c(ParabolicSpace n, ℝ) :=
  ⟨⟨fun p ↦ f (T p), f.continuous.comp hT⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ParabolicSpace n) M)
      fun p hp ↦ hpre p (hfR (subset_tsupport f hp))⟩

private lemma compOfPreimageClosedBall_apply (f : C_c(ParabolicSpace n, ℝ))
    {T : ParabolicSpace n → ParabolicSpace n} (hT : Continuous T) {R M : ℝ}
    (hfR : tsupport f ⊆ closedBall (0 : ParabolicSpace n) R)
    (hpre : ∀ p, T p ∈ closedBall (0 : ParabolicSpace n) R →
      p ∈ closedBall (0 : ParabolicSpace n) M)
    (p : ParabolicSpace n) :
    compOfPreimageClosedBall f hT hfR hpre p = f (T p) := rfl

private lemma tendstoVague_map_pointwise_bound {f : C_c(ParabolicSpace n, ℝ)} {R M : ℝ}
    (hM : 0 < M) (hf_tsupp : tsupport f ⊆ closedBall (0 : ParabolicSpace n) R)
    {T T₀ : ParabolicSpace n → ParabolicSpace n}
    (hpre : ∀ p, T p ∈ closedBall 0 R → p ∈ closedBall 0 M)
    (hpre₀ : ∀ p, T₀ p ∈ closedBall 0 R → p ∈ closedBall 0 M)
    {ε₁ δ δ₀ : ℝ} (hε₁ : 0 < ε₁) (hδ₀ : δ ≤ δ₀) (hδ1 : δ ≤ 1)
    (huc : ∀ x ∈ closedBall (0 : ParabolicSpace n) (R + 1),
      ∀ y ∈ closedBall (0 : ParabolicSpace n) (R + 1), dist x y < δ₀ → dist (f x) (f y) < ε₁)
    (hunif : ∀ p ∈ closedBall (0 : ParabolicSpace n) M, dist (T p) (T₀ p) < δ)
    (p : ParabolicSpace n) :
    |f (T p) - f (T₀ p)| ≤ ε₁ * dilateBump n M hM p := by
  have hnonneg : 0 ≤ dilateBump n M hM p := (parabolicRadialBump_mem_Icc n _).1
  by_cases hpM : p ∈ closedBall (0 : ParabolicSpace n) M
  · have hone : dilateBump n M hM p = 1 := by
      apply parabolicRadialBump_eq_one
      rw [mem_closedBall, dist_zero_right, homNorm_dilate (inv_nonneg.2 hM.le)]
      exact (inv_mul_le_iff₀ hM).2 (by simpa [dist_zero_right] using mem_closedBall.1 hpM)
    have hdist : dist (T p) (T₀ p) < δ := hunif p hpM
    rw [hone, mul_one, ← Real.dist_eq]
    by_cases h1 : T p ∈ closedBall (0 : ParabolicSpace n) R
    · have h1' : T p ∈ closedBall (0 : ParabolicSpace n) (R + 1) :=
        closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) h1
      have h2' : T₀ p ∈ closedBall (0 : ParabolicSpace n) (R + 1) := mem_closedBall.2 <| by
        linarith [dist_triangle_left (T₀ p) 0 (T p), mem_closedBall.1 h1, hdist.trans_le hδ1]
      exact (huc (T p) h1' (T₀ p) h2' (hdist.trans_le hδ₀)).le
    · by_cases h2 : T₀ p ∈ closedBall (0 : ParabolicSpace n) R
      · have h2' : T₀ p ∈ closedBall (0 : ParabolicSpace n) (R + 1) :=
          closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) h2
        have h1' : T p ∈ closedBall (0 : ParabolicSpace n) (R + 1) := mem_closedBall.2 <| by
          linarith [dist_triangle (T p) (T₀ p) 0, mem_closedBall.1 h2, hdist.trans_le hδ1]
        exact (huc (T p) h1' (T₀ p) h2' (hdist.trans_le hδ₀)).le
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ h1 (hf_tsupp h),
          image_eq_zero_of_notMem_tsupport fun h ↦ h2 (hf_tsupp h), dist_self]
        exact hε₁.le
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hpM (hpre p (hf_tsupp h)),
      image_eq_zero_of_notMem_tsupport fun h ↦ hpM (hpre₀ p (hf_tsupp h)), sub_zero, abs_zero]
    exact mul_nonneg hε₁.le hnonneg

private lemma tendstoVague_map_of_tendsto {ι : Type*} {l : Filter ι}
    {η : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    [∀ i, IsLocallyFiniteMeasure (η i)] (hη : TendstoVague l η ν)
    {T : ι → ParabolicSpace n → ParabolicSpace n} {T₀ : ParabolicSpace n → ParabolicSpace n}
    (hT_cont : ∀ i, Continuous (T i)) (hT₀_cont : Continuous T₀)
    (hpre : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧
      (∀ p, T₀ p ∈ closedBall 0 R → p ∈ closedBall 0 M) ∧
      ∀ᶠ i in l, ∀ p, T i p ∈ closedBall 0 R → p ∈ closedBall 0 M)
    (hunif : ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l, ∀ p ∈ closedBall (0 : ParabolicSpace n) M, dist (T i p) (T₀ p) < δ) :
    TendstoVague l (fun i ↦ Measure.map (T i) (η i)) (Measure.map T₀ ν) := by
  intro f
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ParabolicSpace n)
  have hR : 0 < max R₀ 1 := lt_max_of_lt_right zero_lt_one
  have hf_tsupp : tsupport f ⊆ closedBall (0 : ParabolicSpace n) (max R₀ 1) :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨M, hM, hpre₀, hpre_ev⟩ := hpre (max R₀ 1) hR
  have hmap₀ : ∫ p, f p ∂Measure.map T₀ ν =
      ∫ p, compOfPreimageClosedBall f hT₀_cont hf_tsupp hpre₀ p ∂ν :=
    integral_map hT₀_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hmap₀, Metric.tendsto_nhds]
  intro ε hε
  have hI_pos : 0 < ∫ p, dilateBump n M hM p ∂ν + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun p ↦ (parabolicRadialBump_mem_Icc n _).1)
      zero_lt_one
  have hε₁_pos : 0 < ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1)) := by positivity
  have huc : UniformContinuousOn f (closedBall (0 : ParabolicSpace n) (max R₀ 1 + 1)) :=
    (isCompact_closedBall (0 : ParabolicSpace n) (max R₀ 1 + 1)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.1 huc _ hε₁_pos
  have hδ_pos : 0 < min δ₀ 1 := lt_min hδ₀_pos zero_lt_one
  have hf₀_lim := Metric.tendsto_nhds.1 (hη (compOfPreimageClosedBall f hT₀_cont hf_tsupp hpre₀))
    (ε / 2) (half_pos hε)
  have hφ_lim := Metric.tendsto_nhds.1 (hη (dilateBump n M hM)) 1 zero_lt_one
  filter_upwards [hpre_ev, hunif M hM (min δ₀ 1) hδ_pos, hf₀_lim, hφ_lim] with
    i hi_pre hi_unif hi_f₀ hi_φ
  have hmap_i : ∫ p, f p ∂Measure.map (T i) (η i) =
      ∫ p, compOfPreimageClosedBall f (hT_cont i) hf_tsupp hi_pre p ∂η i :=
    integral_map (hT_cont i).measurable.aemeasurable f.continuous.aestronglyMeasurable
  let fi := compOfPreimageClosedBall f (hT_cont i) hf_tsupp hi_pre
  let f₀ := compOfPreimageClosedBall f hT₀_cont hf_tsupp hpre₀
  have hdiff_le : ∀ p, |fi p - f₀ p| ≤
      (ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1))) * dilateBump n M hM p :=
    tendstoVague_map_pointwise_bound hM hf_tsupp hi_pre hpre₀ hε₁_pos (min_le_left δ₀ 1)
      (min_le_right δ₀ 1) hδ₀ hi_unif
  have hI_bound : ∫ p, dilateBump n M hM p ∂η i < ∫ p, dilateBump n M hM p ∂ν + 1 := by
    rw [Real.dist_eq] at hi_φ
    linarith [(abs_lt.1 hi_φ).2]
  have h1 : |∫ p, fi p ∂η i - ∫ p, f₀ p ∂η i| ≤
      (ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1))) * ∫ p, dilateBump n M hM p ∂η i := by
    calc |∫ p, fi p ∂η i - ∫ p, f₀ p ∂η i|
        = |∫ p, (fi p - f₀ p) ∂η i| := by rw [integral_sub fi.integrable f₀.integrable]
      _ ≤ ∫ p, |fi p - f₀ p| ∂η i := abs_integral_le_integral_abs
      _ ≤ ∫ p, (ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1))) * dilateBump n M hM p ∂η i :=
          integral_mono (fi.integrable.sub f₀.integrable).abs
            ((dilateBump n M hM).integrable.const_mul _) hdiff_le
      _ = (ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1))) * ∫ p, dilateBump n M hM p ∂η i :=
          integral_const_mul _ _
  have h2 : (ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1))) * ∫ p, dilateBump n M hM p ∂η i <
      ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hI_bound hε₁_pos
    have hεI : (ε / (2 * (∫ p, dilateBump n M hM p ∂ν + 1))) *
        (∫ p, dilateBump n M hM p ∂ν + 1) = ε / 2 := by
      field_simp [hI_pos.ne']
    linarith
  rw [hmap_i, Real.dist_eq]
  rw [Real.dist_eq] at hi_f₀
  exact (abs_sub_le (∫ p, fi p ∂η i) (∫ p, f₀ p ∂η i) (∫ p, f₀ p ∂ν)).trans_lt (by linarith)

private lemma tendstoVague_map_dilate_inv_of_tendsto
    {η : ℕ → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    [∀ k, IsLocallyFiniteMeasure (η k)] (hη : TendstoVague atTop η ν)
    {u : ℝ} (hu : 0 < u) {us : ℕ → ℝ} (hus : ∀ k, 0 < us k) (hus_lim : Tendsto us atTop (𝓝 u)) :
    TendstoVague atTop (fun k ↦ Measure.map (dilate (us k)⁻¹) (η k))
      (Measure.map (dilate u⁻¹) ν) := by
  refine tendstoVague_map_of_tendsto hη (fun k ↦ continuous_dilate (us k)⁻¹) (continuous_dilate u⁻¹)
    (fun R hR ↦ ⟨2 * u * R, by positivity, fun p hp ↦ ?_, ?_⟩) (fun M hM δ hδ ↦ ?_)
  · rw [mem_closedBall, dist_zero_right] at hp ⊢
    rw [homNorm_dilate (inv_nonneg.2 hu.le)] at hp
    exact ((inv_mul_le_iff₀ hu).1 hp).trans (by nlinarith)
  · filter_upwards [hus_lim.eventually (gt_mem_nhds (by linarith : u < 2 * u))] with k hk p hp
    rw [mem_closedBall, dist_zero_right] at hp ⊢
    rw [homNorm_dilate (inv_nonneg.2 (hus k).le)] at hp
    exact ((inv_mul_le_iff₀ (hus k)).1 hp).trans (mul_le_mul_of_nonneg_right hk.le hR.le)
  · have hinv : Tendsto (fun k ↦ (us k)⁻¹) atTop (𝓝 u⁻¹) := hus_lim.inv₀ hu.ne'
    have hε1 : ∀ᶠ k in atTop, |(us k)⁻¹ - u⁻¹| * M < δ / 2 := by
      have h1 : Tendsto (fun k ↦ |(us k)⁻¹ - u⁻¹| * M) atTop (𝓝 (|u⁻¹ - u⁻¹| * M)) :=
        (hinv.sub tendsto_const_nhds).abs.mul_const M
      rw [sub_self, abs_zero, zero_mul] at h1
      exact h1.eventually (gt_mem_nhds (half_pos hδ))
    have hε2 : ∀ᶠ k in atTop, |(us k)⁻¹ ^ 2 - u⁻¹ ^ 2| * M ^ 2 < (δ / 2) ^ 2 := by
      have h2 : Tendsto (fun k ↦ |(us k)⁻¹ ^ 2 - u⁻¹ ^ 2| * M ^ 2) atTop
          (𝓝 (|u⁻¹ ^ 2 - u⁻¹ ^ 2| * M ^ 2)) :=
        ((hinv.pow 2).sub tendsto_const_nhds).abs.mul_const (M ^ 2)
      rw [sub_self, abs_zero, zero_mul] at h2
      exact h2.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hε1, hε2] with k hk1 hk2 p hp
    rw [mem_closedBall, dist_zero_right] at hp
    have hx_le : ‖p.x‖ ≤ M := (norm_x_le_homNorm p).trans hp
    have ht_le : |p.t| ≤ M ^ 2 :=
      (abs_t_le_homNorm_sq p).trans (pow_le_pow_left₀ (homNorm_nonneg _) hp 2)
    have hdx : ‖((us k)⁻¹ - u⁻¹) • p.x‖ < δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hx_le (abs_nonneg _)).trans_lt hk1
    have hdt : |((us k)⁻¹ ^ 2 - u⁻¹ ^ 2) * p.t| < (δ / 2) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht_le (abs_nonneg _)).trans_lt hk2
    rw [dist_eq, homNorm_def, sub_x, sub_t, dilate_x, dilate_t, dilate_x, dilate_t,
      ← sub_smul, ← sub_mul, ← Real.sqrt_sq hδ.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq1 : ‖((us k)⁻¹ - u⁻¹) • p.x‖ ^ 2 < (δ / 2) ^ 2 :=
      pow_lt_pow_left₀ hdx (norm_nonneg _) two_ne_zero
    nlinarith

private lemma integral_parabolicRadialBump_pos_of_zero_mem_support
    {ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure ν]
    (h0_supp : (0 : ParabolicSpace n) ∈ ν.support) :
    0 < ∫ p, parabolicRadialBump n p ∂ν := by
  have hball : 0 < ν (ball (0 : ParabolicSpace n) 1) :=
    (Measure.mem_support_iff_forall 0).1 h0_supp _ (ball_mem_nhds 0 zero_lt_one)
  have hle : ν (closedBall (0 : ParabolicSpace n) 1) ≤
      ENNReal.ofReal (∫ p, parabolicRadialBump n p ∂ν) :=
    (parabolicRadialBump n).integrable.measure_le_integral
      (ae_of_all _ fun p ↦ (parabolicRadialBump_mem_Icc n p).1)
      fun p hp ↦ (parabolicRadialBump_eq_one hp).ge
  exact ENNReal.ofReal_pos.1 ((hball.trans_le (measure_mono ball_subset_closedBall)).trans_le hle)

private lemma doubling_contradiction_zero_limit
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    (hν0 : ν ≠ 0) [IsLocallyFiniteMeasure ν] {a : ParabolicSpace n}
    (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν})
    {M : ℝ} (hM_pos : 0 < M)
    (hM_BC : (∫ p, parabolicRadialBump n p ∂ν) /
      (∫ p, parabolicRadialBump n (dilate 2 p) ∂ν) < M)
    {sk ρ : ℕ → ℝ} (hsk_pos : ∀ k, 0 < sk k) (hρ_pos : ∀ k, 0 < ρ k)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) (hsk_le : ∀ k, sk k ≤ ρ k)
    (hsk_eq : ∀ k, sk k < ρ k →
      bumpIntegral μ a (2 * sk k) = M * bumpIntegral μ a (sk k) ∧
        ∀ s ∈ Icc (sk k) (ρ k), bumpIntegral μ a (2 * s) ≤ M * bumpIntegral μ a s)
    (hzero : Tendsto (fun k ↦ sk k / ρ k) atTop (𝓝 0)) : False := by
  have hν_mem : ν ∈ tangentMeasures μ a := by rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  have h0_supp : (0 : ParabolicSpace n) ∈ ν.support :=
    zero_mem_support_of_tangentMeasures_eq_ray hν0 hray
  let φ := parabolicRadialBump n
  let φ₂ := compDilateCc φ two_pos
  have hB_pos : 0 < ∫ p, φ p ∂ν := integral_parabolicRadialBump_pos_of_zero_mem_support h0_supp
  have hC_pos : 0 < ∫ p, φ₂ p ∂ν := by
    have hball : 0 < ν (ball (0 : ParabolicSpace n) (1 / 2)) :=
      (Measure.mem_support_iff_forall 0).1 h0_supp _ (ball_mem_nhds 0 (by positivity))
    have hle : ν (closedBall (0 : ParabolicSpace n) (1 / 2)) ≤ ENNReal.ofReal (∫ p, φ₂ p ∂ν) := by
      refine φ₂.integrable.measure_le_integral
        (ae_of_all _ fun p ↦ (parabolicRadialBump_mem_Icc n _).1) fun p hp ↦ ?_
      refine (parabolicRadialBump_eq_one ?_).ge
      rw [mem_closedBall, dist_zero_right] at hp ⊢
      rw [homNorm_dilate zero_le_two]
      linarith
    exact ENNReal.ofReal_pos.1 ((hball.trans_le (measure_mono ball_subset_closedBall)).trans_le hle)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds zero_lt_one))
  let ψ : ℕ → ℕ := fun k ↦ k + K₁
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right hab K₁
  have hψ_lt : ∀ k, sk (ψ k) < ρ (ψ k) := fun k ↦
    (div_lt_one (hρ_pos (ψ k))).1 (hK₁ (k + K₁) (Nat.le_add_left K₁ k))
  have hzero' : Tendsto (fun k ↦ sk (ψ k) / ρ (ψ k)) atTop (𝓝 0) :=
    hzero.comp (tendsto_add_atTop_nat K₁)
  have hpow : ∀ k j : ℕ, 2 ^ j * (2 * sk (ψ k)) ≤ ρ (ψ k) →
      bumpIntegral μ a (2 ^ j * (2 * sk (ψ k))) ≤ M ^ j * bumpIntegral μ a (2 * sk (ψ k)) := by
    intro k j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hle_prev : 2 ^ j * (2 * sk (ψ k)) ≤ ρ (ψ k) := by
        have : (2 : ℝ) ^ j * (2 * sk (ψ k)) ≤ 2 ^ (j + 1) * (2 * sk (ψ k)) := by
          rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) j, hsk_pos (ψ k)]
        exact this.trans hj
      have hge_sk : sk (ψ k) ≤ 2 ^ j * (2 * sk (ψ k)) := by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
        nlinarith [hsk_pos (ψ k)]
      have hstep := (hsk_eq (ψ k) (hψ_lt k)).2 (2 ^ j * (2 * sk (ψ k))) ⟨hge_sk, hle_prev⟩
      have hmul : 2 ^ (j + 1) * (2 * sk (ψ k)) = 2 * (2 ^ j * (2 * sk (ψ k))) := by
        rw [pow_succ]; ring
      rw [hmul]
      calc bumpIntegral μ a (2 * (2 ^ j * (2 * sk (ψ k))))
          ≤ M * bumpIntegral μ a (2 ^ j * (2 * sk (ψ k))) := hstep
        _ ≤ M * (M ^ j * bumpIntegral μ a (2 * sk (ψ k))) :=
            mul_le_mul_of_nonneg_left (ih hle_prev) hM_pos.le
        _ = M ^ (j + 1) * bumpIntegral μ a (2 * sk (ψ k)) := by rw [pow_succ]; ring
  have hF2_pos : ∀ k, 0 < bumpIntegral μ a (2 * sk (ψ k)) := fun k ↦
    bumpIntegral_pos hν_mem (mul_pos two_pos (hsk_pos (ψ k)))
  let σk : ℕ → Measure (ParabolicSpace n) := fun k ↦
    (bumpIntegral μ a (2 * sk (ψ k))).toNNReal⁻¹ • Measure.map (blowUp a (2 * sk (ψ k))) μ
  have hbdd : ∀ R : ℝ, 0 < R → ∃ B₀ < (⊤ : ℝ≥0∞), ∀ k, σk k (closedBall 0 R) ≤ B₀ := by
    intro R hR
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt R one_lt_two
    have hev_j : ∀ᶠ k in atTop, 2 ^ j * (2 * sk (ψ k)) ≤ ρ (ψ k) := by
      filter_upwards
        [hzero'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 ^ (j + 1) : ℝ)⁻¹))]
        with k hk
      have hle : sk (ψ k) ≤ (2 ^ (j + 1) : ℝ)⁻¹ * ρ (ψ k) :=
        ((div_lt_iff₀ (hρ_pos (ψ k))).1 hk).le
      calc 2 ^ j * (2 * sk (ψ k))
          = 2 ^ (j + 1) * sk (ψ k) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (j + 1) * ((2 ^ (j + 1) : ℝ)⁻¹ * ρ (ψ k)) := by gcongr
        _ = ρ (ψ k) := by field_simp
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev_j
    let B₀ : ℝ≥0∞ := max (ENNReal.ofReal (M ^ j))
      ((Finset.range K₀).sup fun k ↦ σk k (closedBall 0 R))
    have hB₀_lt : B₀ < ⊤ := by
      refine max_lt ENNReal.ofReal_lt_top ((Finset.sup_lt_iff (by simp)).2 fun k _ ↦ ?_)
      have : IsLocallyFiniteMeasure (Measure.map (blowUp a (2 * sk (ψ k))) μ) :=
        isLocallyFiniteMeasure_map_blowUp μ a (mul_pos two_pos (hsk_pos (ψ k))).ne'
      exact (isCompact_closedBall (0 : ParabolicSpace n) R).measure_lt_top
    refine ⟨B₀, hB₀_lt, fun k ↦ ?_⟩
    by_cases hk : k < K₀
    · exact le_max_of_le_right (Finset.le_sup (f := fun k ↦ σk k (closedBall 0 R))
        (Finset.mem_range.2 hk))
    · refine le_max_of_le_left ?_
      have h2j := hpow k j (hK₀ k (not_lt.1 hk))
      have hF_ne : bumpIntegral μ a (2 * sk (ψ k)) ≠ 0 := (hF2_pos k).ne'
      have hbal : (Measure.map (blowUp a (2 * sk (ψ k))) μ) (closedBall 0 R) ≤
          ENNReal.ofReal (bumpIntegral μ a (2 ^ j * (2 * sk (ψ k)))) := by
        calc (Measure.map (blowUp a (2 * sk (ψ k))) μ) (closedBall 0 R)
            ≤ (Measure.map (blowUp a (2 * sk (ψ k))) μ) (closedBall 0 (2 ^ j)) :=
              measure_mono (closedBall_subset_closedBall hj.le)
          _ = μ (closedBall a (2 * sk (ψ k) * 2 ^ j)) :=
              map_blowUp_closedBall_zero μ a (mul_pos two_pos (hsk_pos (ψ k))) (2 ^ j)
          _ = μ (closedBall a (2 ^ j * (2 * sk (ψ k)))) := by rw [mul_comm]
          _ ≤ ENNReal.ofReal (bumpIntegral μ a (2 ^ j * (2 * sk (ψ k)))) :=
              closedBall_le_ofReal_bumpIntegral μ a (mul_pos (pow_pos zero_lt_two j)
                (mul_pos two_pos (hsk_pos (ψ k))))
      have hcoe : (((bumpIntegral μ a (2 * sk (ψ k))).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal (bumpIntegral μ a (2 * sk (ψ k)))⁻¹ := by
        rw [← Real.toNNReal_inv, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (inv_nonneg.2 (hF2_pos k).le)]
      change (((bumpIntegral μ a (2 * sk (ψ k))).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) *
          (Measure.map (blowUp a (2 * sk (ψ k))) μ) (closedBall 0 R) ≤ ENNReal.ofReal (M ^ j)
      rw [hcoe]
      calc ENNReal.ofReal (bumpIntegral μ a (2 * sk (ψ k)))⁻¹ *
            (Measure.map (blowUp a (2 * sk (ψ k))) μ) (closedBall 0 R)
          ≤ ENNReal.ofReal (bumpIntegral μ a (2 * sk (ψ k)))⁻¹ *
            ENNReal.ofReal (bumpIntegral μ a (2 ^ j * (2 * sk (ψ k)))) := by gcongr
        _ = ENNReal.ofReal ((bumpIntegral μ a (2 * sk (ψ k)))⁻¹ *
              bumpIntegral μ a (2 ^ j * (2 * sk (ψ k)))) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 (hF2_pos k).le)).symm
        _ ≤ ENNReal.ofReal ((bumpIntegral μ a (2 * sk (ψ k)))⁻¹ *
              (M ^ j * bumpIntegral μ a (2 * sk (ψ k)))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2j (inv_nonneg.2 (hF2_pos k).le))
        _ = ENNReal.ofReal (M ^ j) := by congr 1; field_simp [hF_ne]
  obtain ⟨σ, φsub, hσ_loc, hφsub_mono, hσ_lim, -⟩ :=
    exists_subseq_tendstoVague_of_closedBall_le σk hbdd
  have hint_φ : ∫ p, φ p ∂σ = 1 := by
    have hconst : Tendsto (fun m ↦ ∫ p, φ p ∂σk (φsub m)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have hne := (hF2_pos (φsub m)).ne'
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        ← bumpIntegral_eq_integral_map μ a (mul_pos two_pos (hsk_pos (ψ (φsub m)))).ne',
        NNReal.coe_inv, Real.coe_toNNReal _ (hF2_pos _).le]
      exact (inv_mul_cancel₀ hne).symm
    exact tendsto_nhds_unique (hσ_lim φ) hconst
  have hσ0 : σ ≠ 0 := fun h0 ↦ by simp [h0] at hint_φ
  have h2sk_tend : Tendsto (fun m ↦ 2 * sk (ψ (φsub m))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul (hρ0.comp (hψ_mono.comp hφsub_mono).tendsto_atTop))
      (Eventually.of_forall fun m ↦ (mul_pos two_pos (hsk_pos _)).le)
      (Eventually.of_forall fun m ↦ mul_le_mul_of_nonneg_left (hsk_le _) zero_le_two)
  have hσ_mem : σ ∈ tangentMeasures μ a :=
    ⟨hσ0, hσ_loc, fun m ↦ (bumpIntegral μ a (2 * sk (ψ (φsub m)))).toNNReal⁻¹,
      fun m ↦ 2 * sk (ψ (φsub m)),
      fun m ↦ inv_pos.2 (Real.toNNReal_pos.2 (hF2_pos (φsub m))),
      fun m ↦ mul_pos two_pos (hsk_pos _), h2sk_tend, hσ_lim⟩
  rw [hray] at hσ_mem
  obtain ⟨c, hc_pos, rfl⟩ := hσ_mem
  have hint_φ2 : ∫ p, φ₂ p ∂(c • ν) = M⁻¹ := by
    have hconst : Tendsto (fun m ↦ ∫ p, φ₂ p ∂σk (φsub m)) atTop (𝓝 M⁻¹) := by
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have hF_eq : bumpIntegral μ a (2 * sk (ψ (φsub m))) =
          M * bumpIntegral μ a (sk (ψ (φsub m))) :=
        (hsk_eq (ψ (φsub m)) (hψ_lt (φsub m))).1
      have hmap_φ2 : ∫ p, φ₂ p ∂Measure.map (blowUp a (2 * sk (ψ (φsub m)))) μ =
          bumpIntegral μ a (sk (ψ (φsub m))) := by
        have hint : ∫ p, φ₂ p ∂Measure.map (blowUp a (2 * sk (ψ (φsub m)))) μ =
            ∫ p, φ₂ (blowUp a (2 * sk (ψ (φsub m))) p) ∂μ :=
          integral_map (continuous_blowUp a (2 * sk (ψ (φsub m)))).measurable.aemeasurable
            (map_continuous φ₂).aestronglyMeasurable
        rw [hint]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        change φ (dilate 2 (blowUp a (2 * sk (ψ (φsub m))) p)) =
          φ (blowUp a (sk (ψ (φsub m))) p)
        have hdil : dilate 2 (blowUp a (2 * sk (ψ (φsub m))) p) =
            blowUp a (sk (ψ (φsub m))) p := by
          rw [blowUp_def, blowUp_def, ← dilate_mul]
          congr 1; field_simp [(hsk_pos (ψ (φsub m))).ne']
        rw [hdil]
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hmap_φ2,
        NNReal.coe_inv, Real.coe_toNNReal _ (hF2_pos (φsub m)).le]
      change M⁻¹ =
        (bumpIntegral μ a (2 * sk (ψ (φsub m))))⁻¹ * bumpIntegral μ a (sk (ψ (φsub m)))
      rw [hF_eq, mul_inv, mul_assoc,
        inv_mul_cancel₀ (bumpIntegral_pos hν_mem (hsk_pos (ψ (φsub m)))).ne', mul_one]
    exact tendsto_nhds_unique (hσ_lim φ₂) hconst
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hint_φ hint_φ2
  have hcne : (c : ℝ) ≠ 0 := (NNReal.coe_pos.2 hc_pos).ne'
  have hCB_eq : (∫ p, φ₂ p ∂ν) / (∫ p, φ p ∂ν) = M⁻¹ := by
    calc (∫ p, φ₂ p ∂ν) / (∫ p, φ p ∂ν)
        = ((c : ℝ) * ∫ p, φ₂ p ∂ν) / ((c : ℝ) * ∫ p, φ p ∂ν) := by field_simp [hcne]
      _ = M⁻¹ / 1 := by rw [hint_φ2, hint_φ]
      _ = M⁻¹ := div_one _
  have hM_inv : M⁻¹ < (∫ p, φ₂ p ∂ν) / (∫ p, φ p ∂ν) := by
    have : (M : ℝ)⁻¹ < ((∫ p, φ p ∂ν) / (∫ p, φ₂ p ∂ν))⁻¹ :=
      inv_strictAnti₀ (div_pos hB_pos hC_pos) hM_BC
    simpa [inv_div] using this
  exact hM_inv.ne' hCB_eq

private lemma doubling_contradiction_pos_limit
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    (hν0 : ν ≠ 0) [IsLocallyFiniteMeasure ν] {a : ParabolicSpace n}
    (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν})
    {M : ℝ} (hM_AB : (∫ p, parabolicRadialBump n (dilate 2⁻¹ p) ∂ν) /
      (∫ p, parabolicRadialBump n p ∂ν) < M)
    {c' : ℕ → ℝ≥0} {ρ : ℕ → ℝ} (hc'_pos : ∀ k, 0 < c' k) (hρ_pos : ∀ k, 0 < ρ k)
    (hρ_lim : TendstoVague atTop (fun k ↦ c' k • Measure.map (blowUp a (ρ k)) μ) ν)
    {sk : ℕ → ℝ} (hsk_pos : ∀ k, 0 < sk k)
    (hsk_ge : ∀ k, M * bumpIntegral μ a (sk k) ≤ bumpIntegral μ a (2 * sk k))
    {u : ℝ} (hu_pos : 0 < u) (hu_lim : Tendsto (fun k ↦ sk k / ρ k) atTop (𝓝 u)) : False := by
  have hν_mem : ν ∈ tangentMeasures μ a := by rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  have h0_supp : (0 : ParabolicSpace n) ∈ ν.support :=
    zero_mem_support_of_tangentMeasures_eq_ray hν0 hray
  let φ := parabolicRadialBump n
  let φhalf := compDilateCc φ (by positivity : (0 : ℝ) < 2⁻¹)
  have hB_pos : 0 < ∫ p, φ p ∂ν := integral_parabolicRadialBump_pos_of_zero_mem_support h0_supp
  have hloc_k : ∀ k, IsLocallyFiniteMeasure (c' k • Measure.map (blowUp a (ρ k)) μ) := fun k ↦ by
    have := isLocallyFiniteMeasure_map_blowUp μ a (hρ_pos k).ne'
    infer_instance
  have hv_dil := tendstoVague_map_dilate_inv_of_tendsto hρ_lim hu_pos
    (fun k ↦ div_pos (hsk_pos k) (hρ_pos k)) hu_lim
  have hv_sk : TendstoVague atTop (fun k ↦ c' k • Measure.map (blowUp a (sk k)) μ)
      (Measure.map (dilate u⁻¹) ν) := by
    refine fun f ↦ (hv_dil f).congr fun k ↦ ?_
    have hmap : Measure.map (dilate (sk k / ρ k)⁻¹) (c' k • Measure.map (blowUp a (ρ k)) μ) =
        c' k • Measure.map (blowUp a (sk k)) μ := by
      rw [Measure.map_smul _ (continuous_dilate _).measurable.aemeasurable,
        Measure.map_map (continuous_dilate _).measurable (continuous_blowUp _ _).measurable,
        dilate_inv_comp_blowUp a (hρ_pos k).ne' (sk k / ρ k)]
      have hmul : ρ k * (sk k / ρ k) = sk k := by field_simp [(hρ_pos k).ne']
      rw [hmul]
    dsimp only
    rw [hmap]
  have hσ_mem : Measure.map (dilate u⁻¹) ν ∈ tangentMeasures μ a :=
    map_dilate_inv_mem_tangentMeasures hν_mem hu_pos
  rw [hray] at hσ_mem
  obtain ⟨c, hc_pos, hσ_eq⟩ := hσ_mem
  rw [hσ_eq] at hv_sk
  have hlim_B' : Tendsto (fun k ↦ (c' k : ℝ) * bumpIntegral μ a (sk k)) atTop
      (𝓝 ((c : ℝ) * ∫ p, φ p ∂ν)) := by
    have h1 : ∫ p, φ p ∂(c • ν) = (c : ℝ) * ∫ p, φ p ∂ν := by
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    rw [← h1]
    refine (hv_sk φ).congr fun k ↦ ?_
    dsimp only
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      bumpIntegral_eq_integral_map μ a (hsk_pos k).ne']
  have hlim_A' : Tendsto (fun k ↦ (c' k : ℝ) * bumpIntegral μ a (2 * sk k)) atTop
      (𝓝 ((c : ℝ) * ∫ p, φhalf p ∂ν)) := by
    have h1 : ∫ p, φhalf p ∂(c • ν) = (c : ℝ) * ∫ p, φhalf p ∂ν := by
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    rw [← h1]
    refine (hv_sk φhalf).congr fun k ↦ ?_
    dsimp only
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    congr 1
    have hint : ∫ p, φhalf p ∂Measure.map (blowUp a (sk k)) μ =
        ∫ p, φhalf (blowUp a (sk k) p) ∂μ :=
      integral_map (continuous_blowUp a (sk k)).measurable.aemeasurable
        (map_continuous φhalf).aestronglyMeasurable
    rw [hint]
    change ∫ p, φ (dilate 2⁻¹ (blowUp a (sk k) p)) ∂μ = bumpIntegral μ a (2 * sk k)
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hcomp := congr_fun (dilate_inv_comp_blowUp a (hsk_pos k).ne' 2) p
    dsimp only [Function.comp_apply] at hcomp ⊢
    rw [hcomp, mul_comm (sk k) 2]
  have hcB_pos : 0 < (c : ℝ) * ∫ p, φ p ∂ν := mul_pos (NNReal.coe_pos.2 hc_pos) hB_pos
  have hratio : Tendsto (fun k ↦ bumpIntegral μ a (2 * sk k) / bumpIntegral μ a (sk k)) atTop
      (𝓝 (((c : ℝ) * ∫ p, φhalf p ∂ν) / ((c : ℝ) * ∫ p, φ p ∂ν))) := by
    refine (Filter.Tendsto.div hlim_A' hlim_B' hcB_pos.ne').congr fun k ↦ ?_
    have hcne : (c' k : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hc'_pos k)).ne'
    dsimp only [Pi.div_apply]
    field_simp [hcne]
  have hratio_ge : ∀ k, M ≤ bumpIntegral μ a (2 * sk k) / bumpIntegral μ a (sk k) := fun k ↦
    (le_div_iff₀ (bumpIntegral_pos hν_mem (hsk_pos k))).2 (hsk_ge k)
  have hM_le : M ≤ ((c : ℝ) * ∫ p, φhalf p ∂ν) / ((c : ℝ) * ∫ p, φ p ∂ν) :=
    ge_of_tendsto hratio (Eventually.of_forall hratio_ge)
  have hcne : (c : ℝ) ≠ 0 := (NNReal.coe_pos.2 hc_pos).ne'
  have hAB_eq : ((c : ℝ) * ∫ p, φhalf p ∂ν) / ((c : ℝ) * ∫ p, φ p ∂ν) =
      (∫ p, φhalf p ∂ν) / (∫ p, φ p ∂ν) := by field_simp [hcne]
  rw [hAB_eq] at hM_le
  exact hM_AB.not_ge hM_le

private lemma exists_max_doubling_scale
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    {a : ParabolicSpace n} (_hν_mem : ν ∈ tangentMeasures μ a)
    {M r k_rho : ℝ} (_hM_pos : 0 < M)
    (hr_pos : 0 < r) (hr_lt : r < k_rho) (hlt : M * bumpIntegral μ a r < bumpIntegral μ a (2 * r)) :
    ∃ s ∈ Icc r k_rho, M * bumpIntegral μ a s ≤ bumpIntegral μ a (2 * s) ∧
      (s < k_rho → bumpIntegral μ a (2 * s) = M * bumpIntegral μ a s ∧
        ∀ t ∈ Icc s k_rho, bumpIntegral μ a (2 * t) ≤ M * bumpIntegral μ a t) := by
  let F := bumpIntegral μ a
  let S : Set ℝ := {s ∈ Icc r k_rho | M * F s ≤ F (2 * s)}
  have hne : S.Nonempty := ⟨r, ⟨le_rfl, hr_lt.le⟩, hlt.le⟩
  have hbdd : BddAbove S := ⟨k_rho, fun s hs ↦ hs.1.2⟩
  have hsub : Icc r k_rho ⊆ Ioi 0 := fun s hs ↦ hr_pos.trans_le hs.1
  have hcontF : ContinuousOn (fun s ↦ F (2 * s) - M * F s) (Icc r k_rho) :=
    ((continuousOn_bumpIntegral μ a).comp (continuous_const_mul 2).continuousOn
      fun s hs ↦ mul_pos two_pos (hsub hs)).sub
      ((continuousOn_bumpIntegral μ a).mono hsub |>.const_smul M)
  have hpre : S = Icc r k_rho ∩ (fun s ↦ F (2 * s) - M * F s) ⁻¹' Ici 0 := by
    ext s; simp only [S, mem_sep_iff, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
  have hcl : IsClosed S := hpre ▸ hcontF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem : sSup S ∈ S := hcl.csSup_mem hne hbdd
  refine ⟨sSup S, hmem.1, hmem.2, fun hlt_rho ↦ ?_⟩
  have hgt : ∀ s ∈ Ioc (sSup S) k_rho, F (2 * s) < M * F s := fun s hs ↦ by
    by_contra! hle
    exact hs.1.not_ge (le_csSup hbdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have heq : F (2 * sSup S) = M * F (sSup S) := by
    have hsk_pos : 0 < sSup S := hr_pos.trans_le hmem.1.1
    have hF_cont : ∀ s : ℝ, 0 < s → ContinuousAt F s := fun s hs ↦
      (continuousOn_bumpIntegral μ a s hs).continuousAt (Ioi_mem_nhds hs)
    have hsub_cont : ContinuousAt (fun s ↦ F (2 * s) - M * F s) (sSup S) :=
      ((hF_cont (2 * sSup S) (by positivity)).comp (continuous_const_mul 2).continuousAt).sub
        ((hF_cont (sSup S) hsk_pos).const_smul M)
    let seq : ℕ → ℝ := fun j ↦ sSup S + (k_rho - sSup S) / ((j : ℝ) + 2)
    have hseq_lim : Tendsto seq atTop (𝓝 (sSup S)) := by
      have hd : Tendsto (fun j : ℕ ↦ (k_rho - sSup S) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add hd
    have hseq_le : ∀ j, F (2 * seq j) - M * F (seq j) ≤ 0 := fun j ↦ by
      have hj1 : sSup S < seq j := by
        dsimp [seq]; linarith [div_pos (sub_pos.2 hlt_rho) (by positivity : (0 : ℝ) < (j : ℝ) + 2)]
      have hj2 : seq j ≤ k_rho := by
        dsimp [seq]
        have hle1 : (k_rho - sSup S) / ((j : ℝ) + 2) ≤ k_rho - sSup S :=
          div_le_self (sub_nonneg.2 hlt_rho.le) (by linarith)
        linarith
      exact sub_nonpos.2 (hgt (seq j) ⟨hj1, hj2⟩).le
    have hle0 : F (2 * sSup S) - M * F (sSup S) ≤ 0 :=
      le_of_tendsto (hsub_cont.tendsto.comp hseq_lim) (Eventually.of_forall hseq_le)
    linarith [hmem.2]
  exact ⟨heq, fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_lt
    · exact heq.le
    · exact (hgt s ⟨hs_lt, hs.2⟩).le⟩

private lemma exists_doubling_bumpIntegral
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    (hν0 : ν ≠ 0) [IsLocallyFiniteMeasure ν] {a : ParabolicSpace n}
    (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) :
    ∃ M R₀ : ℝ, 0 < M ∧ 0 < R₀ ∧
      ∀ r ∈ Ioo 0 R₀, bumpIntegral μ a (2 * r) ≤ M * bumpIntegral μ a r := by
  by_contra! hnot
  have hν_mem : ν ∈ tangentMeasures μ a := by rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  have h0_supp : (0 : ParabolicSpace n) ∈ ν.support :=
    zero_mem_support_of_tangentMeasures_eq_ray hν0 hray
  let φ := parabolicRadialBump n
  let φ₂ := compDilateCc φ two_pos
  let φhalf := compDilateCc φ (by positivity : (0 : ℝ) < 2⁻¹)
  have hB_pos : 0 < ∫ p, φ p ∂ν := integral_parabolicRadialBump_pos_of_zero_mem_support h0_supp
  have hC_pos : 0 < ∫ p, φ₂ p ∂ν := by
    have hball : 0 < ν (ball (0 : ParabolicSpace n) (1 / 2)) :=
      (Measure.mem_support_iff_forall 0).1 h0_supp _ (ball_mem_nhds 0 (by positivity))
    have hle : ν (closedBall (0 : ParabolicSpace n) (1 / 2)) ≤ ENNReal.ofReal (∫ p, φ₂ p ∂ν) := by
      refine φ₂.integrable.measure_le_integral
        (ae_of_all _ fun p ↦ (parabolicRadialBump_mem_Icc n _).1) fun p hp ↦ ?_
      refine (parabolicRadialBump_eq_one ?_).ge
      rw [mem_closedBall, dist_zero_right] at hp ⊢
      rw [homNorm_dilate zero_le_two]
      linarith
    exact ENNReal.ofReal_pos.1 ((hball.trans_le (measure_mono ball_subset_closedBall)).trans_le hle)
  have hA_nn : 0 ≤ ∫ p, φhalf p ∂ν :=
    integral_nonneg fun p ↦ (parabolicRadialBump_mem_Icc n _).1
  let M : ℝ := max ((∫ p, φhalf p ∂ν) / (∫ p, φ p ∂ν)) ((∫ p, φ p ∂ν) / (∫ p, φ₂ p ∂ν)) + 1
  have hM_AB : (∫ p, φhalf p ∂ν) / (∫ p, φ p ∂ν) < M :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM_BC : (∫ p, φ p ∂ν) / (∫ p, φ₂ p ∂ν) < M :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hM_pos : 0 < M := lt_of_le_of_lt (div_nonneg hA_nn hB_pos.le) hM_AB
  rcases hν_mem with ⟨-, -, c', ρ, hc'_pos, hρ_pos, hρ0, hρ_lim⟩
  have hex_rk : ∀ k, ∃ r ∈ Ioo 0 (ρ k),
      M * bumpIntegral μ a r < bumpIntegral μ a (2 * r) := fun k ↦ hnot M (ρ k) hM_pos (hρ_pos k)
  choose rk hrk_in hrk_lt using hex_rk
  have hex_sk : ∀ k, ∃ s ∈ Icc (rk k) (ρ k),
      M * bumpIntegral μ a s ≤ bumpIntegral μ a (2 * s) ∧
        (s < ρ k → bumpIntegral μ a (2 * s) = M * bumpIntegral μ a s ∧
          ∀ t ∈ Icc s (ρ k), bumpIntegral μ a (2 * t) ≤ M * bumpIntegral μ a t) := fun k ↦
    exists_max_doubling_scale ⟨hν0, inferInstance, c', ρ, hc'_pos, hρ_pos, hρ0, hρ_lim⟩
      hM_pos (hrk_in k).1 (hrk_in k).2 (hrk_lt k)
  choose sk hsk_mem hsk_ge hsk_eq using hex_sk
  have hsk_pos : ∀ k, 0 < sk k := fun k ↦ (hrk_in k).1.trans_le (hsk_mem k).1
  have hus_mem : ∀ k, sk k / ρ k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨div_nonneg (hsk_pos k).le (hρ_pos k).le, (div_le_one (hρ_pos k)).2 (hsk_mem k).2⟩
  obtain ⟨u, hu_mem, ψ₀, hψ₀_mono, hu_lim⟩ := isCompact_Icc.isSeqCompact hus_mem
  rcases eq_or_lt_of_le hu_mem.1 with rfl | hu_pos
  · exact doubling_contradiction_zero_limit hν0 hray hM_pos hM_BC
      (fun k ↦ hsk_pos (ψ₀ k)) (fun k ↦ hρ_pos (ψ₀ k)) (hρ0.comp hψ₀_mono.tendsto_atTop)
      (fun k ↦ (hsk_mem (ψ₀ k)).2) (fun k ↦ hsk_eq (ψ₀ k)) hu_lim
  · exact doubling_contradiction_pos_limit hν0 hray hM_AB
      (fun k ↦ hc'_pos (ψ₀ k)) (fun k ↦ hρ_pos (ψ₀ k)) (hρ_lim.comp hψ₀_mono.tendsto_atTop)
      (fun k ↦ hsk_pos (ψ₀ k)) (fun k ↦ hsk_ge (ψ₀ k)) hu_pos hu_lim

/-- Continuous-scale vague convergence of normalized blow-ups using the radial cutoff
`parabolicRadialBump`: if `tangentMeasures μ a = {c • ν | 0 < c}`, then
`(∫ p, parabolicRadialBump n (blowUp a r p) ∂μ).toNNReal⁻¹ • Measure.map (blowUp a r) μ`
converges vaguely as `r → 0⁺` to `(∫ p, parabolicRadialBump n p ∂ν).toNNReal⁻¹ • ν`. -/
theorem tendstoVague_inv_bump_smul_map_blowUp_of_hasUniqueTangentMeasure
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    (hν0 : ν ≠ 0) [IsLocallyFiniteMeasure ν] {a : ParabolicSpace n}
    (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧
      TendstoVague (𝓝[>] 0)
        (fun r ↦ (∫ p, parabolicRadialBump n (blowUp a r p) ∂μ).toNNReal⁻¹ •
          Measure.map (blowUp a r) μ)
        (c₀ • ν) := by
  have hν_mem : ν ∈ tangentMeasures μ a := by rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  have h0_supp : (0 : ParabolicSpace n) ∈ ν.support :=
    zero_mem_support_of_tangentMeasures_eq_ray hν0 hray
  let φ : C_c(ParabolicSpace n, ℝ) := parabolicRadialBump n
  let B : ℝ := ∫ p, φ p ∂ν
  have hB_pos : 0 < B := by
    have hball : 0 < ν (ball (0 : ParabolicSpace n) 1) :=
      (Measure.mem_support_iff_forall 0).1 h0_supp _ (ball_mem_nhds 0 zero_lt_one)
    have hle : ν (closedBall (0 : ParabolicSpace n) 1) ≤ ENNReal.ofReal B :=
      φ.integrable.measure_le_integral
        (ae_of_all _ fun p ↦ (parabolicRadialBump_mem_Icc n p).1)
        fun p hp ↦ (parabolicRadialBump_eq_one hp).ge
    exact ENNReal.ofReal_pos.1 ((hball.trans_le (measure_mono ball_subset_closedBall)).trans_le hle)
  let c₀ : ℝ≥0 := B.toNNReal⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.2 (Real.toNNReal_pos.2 hB_pos)
  refine ⟨c₀, hc₀_pos, fun f ↦ ?_⟩
  obtain ⟨M, R₀, hM_pos, hR₀_pos, hdoub⟩ := exists_doubling_bumpIntegral hν0 hray
  let F : ℝ → ℝ := bumpIntegral μ a
  let η : ℝ → Measure (ParabolicSpace n) := fun r ↦
    (F r).toNNReal⁻¹ • Measure.map (blowUp a r) μ
  change Tendsto (fun r ↦ ∫ p, f p ∂(η r)) (𝓝[>] 0) (𝓝 (∫ p, f p ∂(c₀ • ν)))
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hex_r : ∀ k : ℕ, ∃ r : ℝ,
      0 < r ∧ r < ((k : ℝ) + 1)⁻¹ ∧ ε ≤ dist (∫ p, f p ∂(η r)) (∫ p, f p ∂(c₀ • ν)) := by
    intro k
    obtain ⟨r, hr_dist, hr_in⟩ :=
      (hfreq.and_eventually
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))).exists
    exact ⟨r, hr_in.1, hr_in.2, hr_dist⟩
  choose rs hrs_pos hrs_lt hrs_dist using hex_r
  have hrs0 : Tendsto rs atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun k ↦ (hrs_pos k).le) (Eventually.of_forall fun k ↦ (hrs_lt k).le)
  have hpow : ∀ j : ℕ, ∀ r : ℝ, 0 < r → 2 ^ j * r < R₀ →
      F (2 ^ j * r) ≤ M ^ j * F r := by
    intro j
    induction j with
    | zero => intro r _ _; simp
    | succ j ih =>
      intro r hr hj
      have hj_le : 2 ^ j * r < R₀ := by
        have : (2 : ℝ) ^ j * r ≤ 2 ^ (j + 1) * r := by
          nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) j, pow_succ (2 : ℝ) j]
        exact this.trans_lt hj
      have hmid_in : 2 ^ j * r ∈ Ioo 0 R₀ := ⟨by positivity, hj_le⟩
      have hstep := hdoub (2 ^ j * r) hmid_in
      have hmul : F (2 ^ (j + 1) * r) = F (2 * (2 ^ j * r)) := by rw [pow_succ]; ring_nf
      rw [hmul]
      calc F (2 * (2 ^ j * r)) ≤ M * F (2 ^ j * r) := hstep
        _ ≤ M * (M ^ j * F r) := mul_le_mul_of_nonneg_left (ih r hr hj_le) hM_pos.le
        _ = M ^ (j + 1) * F r := by rw [pow_succ]; ring
  have hbdd : ∀ R : ℝ, 0 < R → ∃ B₀ < (⊤ : ℝ≥0∞), ∀ k, η (rs k) (closedBall 0 R) ≤ B₀ := by
    intro R hR
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt R one_lt_two
    have hev_j : ∀ᶠ k in atTop, 2 ^ j * rs k < R₀ := by
      have hmul0 : Tendsto (fun k ↦ (2 : ℝ) ^ j * rs k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ j)).mul hrs0
      exact hmul0.eventually (gt_mem_nhds hR₀_pos)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev_j
    let B₀ : ℝ≥0∞ := max (ENNReal.ofReal (M ^ j))
      ((Finset.range K₀).sup fun k ↦ η (rs k) (closedBall 0 R))
    have hB₀_lt : B₀ < ⊤ := by
      refine max_lt ENNReal.ofReal_lt_top ((Finset.sup_lt_iff (by simp)).2 fun k _ ↦ ?_)
      have : IsLocallyFiniteMeasure (Measure.map (blowUp a (rs k)) μ) :=
        isLocallyFiniteMeasure_map_blowUp μ a (hrs_pos k).ne'
      exact (isCompact_closedBall (0 : ParabolicSpace n) R).measure_lt_top
    refine ⟨B₀, hB₀_lt, fun k ↦ ?_⟩
    by_cases hk : k < K₀
    · exact le_max_of_le_right (Finset.le_sup (f := fun k ↦ η (rs k) (closedBall 0 R))
        (Finset.mem_range.2 hk))
    · refine le_max_of_le_left ?_
      have hFr_pos := bumpIntegral_pos hν_mem (hrs_pos k)
      have hFr_ne : F (rs k) ≠ 0 := hFr_pos.ne'
      have h2j := hpow j (rs k) (hrs_pos k) (hK₀ k (not_lt.1 hk))
      have hbal : (Measure.map (blowUp a (rs k)) μ) (closedBall 0 R) ≤
          ENNReal.ofReal (F (2 ^ j * rs k)) := by
        calc (Measure.map (blowUp a (rs k)) μ) (closedBall 0 R)
            ≤ (Measure.map (blowUp a (rs k)) μ) (closedBall 0 (2 ^ j)) :=
              measure_mono (closedBall_subset_closedBall hj.le)
          _ = μ (closedBall a (rs k * 2 ^ j)) := map_blowUp_closedBall_zero μ a (hrs_pos k) (2 ^ j)
          _ = μ (closedBall a (2 ^ j * rs k)) := by rw [mul_comm]
          _ ≤ ENNReal.ofReal (F (2 ^ j * rs k)) :=
              closedBall_le_ofReal_bumpIntegral μ a (mul_pos (pow_pos zero_lt_two j) (hrs_pos k))
      have hcoe : (((F (rs k)).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (F (rs k))⁻¹ := by
        rw [← Real.toNNReal_inv, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (inv_nonneg.2 hFr_pos.le)]
      change (((F (rs k)).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) *
          (Measure.map (blowUp a (rs k)) μ) (closedBall 0 R) ≤ ENNReal.ofReal (M ^ j)
      rw [hcoe]
      calc ENNReal.ofReal (F (rs k))⁻¹ * (Measure.map (blowUp a (rs k)) μ) (closedBall 0 R)
          ≤ ENNReal.ofReal (F (rs k))⁻¹ * ENNReal.ofReal (F (2 ^ j * rs k)) := by gcongr
        _ = ENNReal.ofReal ((F (rs k))⁻¹ * F (2 ^ j * rs k)) :=
            (ENNReal.ofReal_mul (inv_nonneg.2 hFr_pos.le)).symm
        _ ≤ ENNReal.ofReal ((F (rs k))⁻¹ * (M ^ j * F (rs k))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2j (inv_nonneg.2 hFr_pos.le))
        _ = ENNReal.ofReal (M ^ j) := by congr 1; field_simp [hFr_ne]
  obtain ⟨σ, ψ, hσ_loc, hψ_mono, hσ_lim, -⟩ :=
    exists_subseq_tendstoVague_of_closedBall_le (fun k ↦ η (rs k)) hbdd
  have hint_φ : ∫ p, φ p ∂σ = 1 := by
    have hconst : Tendsto (fun m ↦ ∫ p, φ p ∂η (rs (ψ m))) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have hFr_pos := bumpIntegral_pos hν_mem (hrs_pos (ψ m))
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        ← bumpIntegral_eq_integral_map μ a (hrs_pos (ψ m)).ne',
        NNReal.coe_inv, Real.coe_toNNReal _ hFr_pos.le]
      exact (inv_mul_cancel₀ hFr_pos.ne').symm
    exact tendsto_nhds_unique (hσ_lim φ) hconst
  have hσ0 : σ ≠ 0 := fun h0 ↦ by simp [h0] at hint_φ
  have hσ_mem : σ ∈ tangentMeasures μ a :=
    ⟨hσ0, hσ_loc, fun m ↦ (F (rs (ψ m))).toNNReal⁻¹, fun m ↦ rs (ψ m),
      fun m ↦ inv_pos.2 (Real.toNNReal_pos.2 (bumpIntegral_pos hν_mem (hrs_pos (ψ m)))),
      fun m ↦ hrs_pos (ψ m), hrs0.comp hψ_mono.tendsto_atTop, hσ_lim⟩
  rw [hray] at hσ_mem
  obtain ⟨c, -, rfl⟩ := hσ_mem
  have hc_eq : c = c₀ := by
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hint_φ
    apply NNReal.coe_injective
    calc (c : ℝ) = (c : ℝ) * B * B⁻¹ := by field_simp [hB_pos.ne']
      _ = 1 * B⁻¹ := by rw [hint_φ]
      _ = (c₀ : ℝ) := by simp [c₀, Real.coe_toNNReal _ hB_pos.le]
  rw [hc_eq] at hσ_lim
  have hf_lim := hσ_lim f
  rw [Metric.tendsto_nhds] at hf_lim
  obtain ⟨m, hm⟩ := (hf_lim ε hε_pos).exists
  exact (hrs_dist (ψ m)).not_gt hm

/-- Continuous-scale vague convergence of blow-ups normalized by `(μ (closedBall a r))⁻¹`: if `μ`
is locally finite and `tangentMeasures μ a = {c • ν | 0 < c}` (`ν ≠ 0`, `IsLocallyFiniteMeasure ν`),
then `a ∈ μ.support`, `0 < μ (closedBall a r) < ⊤` for all `r > 0`, and there exists `c₀ > 0`
such that `((μ (closedBall a r)).toReal⁻¹).toNNReal • Measure.map (blowUp a r) μ` converges vaguely
to `c₀ • ν` as `r → 0⁺`. -/
theorem tendstoVague_inv_closedBall_smul_map_blowUp_of_hasUniqueTangentMeasure
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    (hν0 : ν ≠ 0) [IsLocallyFiniteMeasure ν] {a : ParabolicSpace n}
    (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) :
    a ∈ μ.support ∧
      (∀ {r : ℝ}, 0 < r → 0 < μ (closedBall a r) ∧ μ (closedBall a r) < ⊤) ∧
      ∃ c₀ : ℝ≥0, 0 < c₀ ∧
        TendstoVague (𝓝[>] 0)
          (fun r ↦ ((μ (closedBall a r)).toReal⁻¹).toNNReal • Measure.map (blowUp a r) μ)
          (c₀ • ν) := by
  have hν_mem : ν ∈ tangentMeasures μ a := by rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  obtain ⟨ha_supp, hball⟩ := support_and_ball_bounds_of_mem_tangentMeasures hν_mem
  obtain ⟨c₁, hc₁_pos, hv_bump⟩ :=
    tendstoVague_inv_bump_smul_map_blowUp_of_hasUniqueTangentMeasure hν0 hray
  let η : ℝ → Measure (ParabolicSpace n) := fun r ↦
    if 0 < r then (bumpIntegral μ a r).toNNReal⁻¹ • Measure.map (blowUp a r) μ else 0
  have hη_loc : ∀ r, IsLocallyFiniteMeasure (η r) := fun r ↦ by
    dsimp [η]
    split_ifs with hr
    · have := isLocallyFiniteMeasure_map_blowUp μ a hr.ne'
      infer_instance
    · infer_instance
  have hη_eq : ∀ {r : ℝ}, 0 < r →
      η r = (bumpIntegral μ a r).toNNReal⁻¹ • Measure.map (blowUp a r) μ := fun hr ↦ by
    dsimp [η]; exact ite_eq_left_iff.mpr fun h ↦ (h hr).elim
  have hv_η : TendstoVague (𝓝[>] 0) η (c₁ • ν) := fun f ↦
    (hv_bump f).congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by
      dsimp only; rw [hη_eq hr]; rfl)
  have hfr : (c₁ • ν) (frontier (closedBall (0 : ParabolicSpace n) 1)) = 0 := by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
      frontier_closedBall_measure_eq_zero_of_hasUniqueTangentMeasure hray zero_lt_one, mul_zero]
  have hmeas_ball := hv_η.tendsto_measure_of_null_frontier measurableSet_closedBall
    (by simpa [isClosed_closedBall.closure_eq] using isCompact_closedBall (0 : ParabolicSpace n) 1)
    hfr
  have h0_supp : (0 : ParabolicSpace n) ∈ ν.support :=
    zero_mem_support_of_tangentMeasures_eq_ray hν0 hray
  have hball_pos : 0 < (c₁ • ν) (closedBall (0 : ParabolicSpace n) 1) := by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hc₁_pos.ne')
      (((Measure.mem_support_iff_forall 0).1 h0_supp _ (ball_mem_nhds 0 zero_lt_one)).trans_le
        (measure_mono ball_subset_closedBall)).ne'
  have hball_lt : (c₁ • ν) (closedBall (0 : ParabolicSpace n) 1) < ⊤ :=
    (isCompact_closedBall (0 : ParabolicSpace n) 1).measure_lt_top
  let d : ℝ := ((c₁ • ν) (closedBall (0 : ParabolicSpace n) 1)).toReal
  have hd_pos : 0 < d := ENNReal.toReal_pos hball_pos.ne' hball_lt.ne
  have hd_lim : Tendsto (fun r ↦ (μ (closedBall a r)).toReal / bumpIntegral μ a r)
      (𝓝[>] 0) (𝓝 d) := by
    have h1 := (ENNReal.tendsto_toReal hball_lt.ne).comp hmeas_ball
    refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have hFr_pos := bumpIntegral_pos hν_mem hr
    dsimp [Function.comp_apply]
    rw [hη_eq hr, smul_apply, ENNReal.smul_def, smul_eq_mul,
      map_blowUp_closedBall_zero μ a hr 1, mul_one, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_inv, Real.coe_toNNReal _ hFr_pos.le, div_eq_inv_mul]
  have hinv_lim : Tendsto (fun r ↦ (bumpIntegral μ a r / (μ (closedBall a r)).toReal).toNNReal)
      (𝓝[>] 0) (𝓝 d⁻¹.toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp
      ((hd_lim.inv₀ hd_pos.ne').congr fun r ↦ inv_div _ _)
  let c₀ : ℝ≥0 := d⁻¹.toNNReal * c₁
  have hc₀_pos : 0 < c₀ := mul_pos (Real.toNNReal_pos.2 (inv_pos.2 hd_pos)) hc₁_pos
  refine ⟨ha_supp, hball, c₀, hc₀_pos, fun f ↦ ?_⟩
  have hsmul : Tendsto (fun r ↦ ∫ p, f p ∂((bumpIntegral μ a r /
      (μ (closedBall a r)).toReal).toNNReal • η r)) (𝓝[>] 0) (𝓝 (∫ p, f p ∂(c₀ • ν))) := by
    simpa [c₀, mul_smul] using (hv_η.smul hinv_lim) f
  refine hsmul.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
  rw [hη_eq hr, ← mul_smul]
  have hFr_pos := bumpIntegral_pos hν_mem hr
  have hμr_pos : 0 < (μ (closedBall a r)).toReal :=
    ENNReal.toReal_pos (hball hr).1.ne' (hball hr).2.ne
  congr 2
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hFr_pos.le,
    Real.coe_toNNReal _ (div_nonneg hFr_pos.le hμr_pos.le),
    Real.coe_toNNReal _ (inv_nonneg.2 hμr_pos.le)]
  field_simp [hFr_pos.ne', hμr_pos.ne']

end Lemma25

end

end ParabolicSpace

end Papers.arxiv_2103_16401
