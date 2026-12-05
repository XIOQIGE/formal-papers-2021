module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.ProfileDecompositionEnergy

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Distribution.TestFunction.Lp

/-!
# Maximal Profile Energy and Frame Weak Continuity in $\dot{BV}(\mathbb{R}^N)$

This module provides the maximal profile norm functional and weak continuity under shifting
centers used in the greedy bubble extraction of Theorem 2.4 of Lin Zhao, *Cocompact imbedding
theorem for functions of bounded variation into Lorentz spaces* (`arXiv:2112.02327v1`, Section 2):

* `Papers.arxiv_2112_02327.achievableProfileNorms`: the set of $\dot{BV}(\mathbb{R}^N)$ norms
  of weak limits along rescaled and translated subsequences.
* `Papers.arxiv_2112_02327.maxProfileNorm`: the supremum $\delta((v_k))$ of achievable
  weak-limit norms, together with its nonnegativity, monotonicity under subsequences, and
  equivalence with $\mathcal{D}$-vanishing (`IsScaleShiftVanishing`) when $\delta((v_k)) = 0$.
-/

public section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology Distributions

section MaximalProfileNorm

private lemma nontrivial_euclideanSpace_frames (N : ℕ) [NeZero N] :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne N))

lemma tendstoWeak_unique {N : ℕ}
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {w₁ w₂ : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (h₁ : DotBV.TendstoWeak atTop u w₁) (h₂ : DotBV.TendstoWeak atTop u w₂) :
    w₁ = w₂ := by
  let E := EuclideanSpace ℝ (Fin N)
  refine DotBV.ext ?_
  have hae_ball (m : ℕ) : (w₁ : E → ℝ) =ᵐ[volume.restrict (closedBall (0 : E) (m + 1))] w₂ := by
    have hzero :
        ∫⁻ x in closedBall (0 : E) (m + 1), ‖(w₁ : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ ∂volume = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
      have hε' : 0 < ε / 2 := ENNReal.half_pos hε.ne'
      obtain ⟨k, hk₁, hk₂⟩ :=
        ((ENNReal.tendsto_nhds_zero.1 (h₁.tendsto_setLIntegral (closedBall 0 (m + 1))
          (isCompact_closedBall _ _)) (ε / 2) hε').and
         (ENNReal.tendsto_nhds_zero.1 (h₂.tendsto_setLIntegral (closedBall 0 (m + 1))
          (isCompact_closedBall _ _)) (ε / 2) hε')).exists
      have hm1 : AEMeasurable (fun x ↦ ‖(u k : E → ℝ) x - (w₁ : E → ℝ) x‖ₑ)
          (volume.restrict (closedBall (0 : E) (m + 1))) :=
        ((u k).locallyIntegrable.sub
          w₁.locallyIntegrable).aestronglyMeasurable.restrict.aemeasurable.eNorm
      calc ∫⁻ x in closedBall (0 : E) (m + 1), ‖(w₁ : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ ∂volume
          ≤ ∫⁻ x in closedBall (0 : E) (m + 1),
              (‖(u k : E → ℝ) x - (w₁ : E → ℝ) x‖ₑ +
                ‖(u k : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ) ∂volume := by
            refine setLIntegral_mono' measurableSet_closedBall fun x _ ↦ ?_
            calc ‖(w₁ : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ
                = ‖((w₁ : E → ℝ) x - (u k : E → ℝ) x) +
                    ((u k : E → ℝ) x - (w₂ : E → ℝ) x)‖ₑ := by congr 1; ring
              _ ≤ ‖(w₁ : E → ℝ) x - (u k : E → ℝ) x‖ₑ +
                    ‖(u k : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ := eNorm_add_le _ _
              _ = ‖(u k : E → ℝ) x - (w₁ : E → ℝ) x‖ₑ +
                    ‖(u k : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ := by rw [eNorm_sub_rev]
        _ = (∫⁻ x in closedBall (0 : E) (m + 1), ‖(u k : E → ℝ) x - (w₁ : E → ℝ) x‖ₑ ∂volume) +
              ∫⁻ x in closedBall (0 : E) (m + 1), ‖(u k : E → ℝ) x - (w₂ : E → ℝ) x‖ₑ ∂volume :=
            lintegral_add_left' hm1 _
        _ ≤ ε / 2 + ε / 2 := add_le_add hk₁ hk₂
        _ = ε := ENNReal.add_halves ε
        _ = 0 + ε := (zero_add _).symm
    change ∫⁻ x in closedBall (0 : E) (m + 1),
      ‖((w₁ : E → ℝ) - (w₂ : E → ℝ)) x‖ₑ ∂volume = 0 at hzero
    rw [lintegral_eq_zero_iff'
      ((w₁.locallyIntegrable.sub
        w₂.locallyIntegrable).aestronglyMeasurable.restrict.aemeasurable.eNorm)] at hzero
    filter_upwards [hzero] with x hx
    change ‖((w₁ : E → ℝ) - (w₂ : E → ℝ)) x‖ₑ = 0 at hx
    simp only [Pi.sub_apply, eNorm_eq_zero, sub_eq_zero] at hx
    exact hx
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : E | ¬ (w₁ : E → ℝ) x = (w₂ : E → ℝ) x} ⊆
      ⋃ m : ℕ, closedBall (0 : E) (m + 1) ∩ {x : E | ¬ (w₁ : E → ℝ) x = (w₂ : E → ℝ) x} := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨m, ⟨mem_closedBall.2 (by rw [dist_zero_right]; linarith), hx⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  have h1 := hae_ball m
  rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_closedBall,
    inter_comm] at h1

lemma tendstoWeak_const {N : ℕ}
    (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    DotBV.TendstoWeak atTop (fun _ : ℕ ↦ w) w := by
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K _ ↦ ?_)
    ⟨‖w‖, .of_forall fun _ ↦ le_rfl⟩
  simp

lemma setLIntegral_enorm_le_of_norm {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Set (EuclideanSpace ℝ (Fin N)))
    (v : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    ∫⁻ x in K, ‖(v : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ∂volume ≤
      dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N))) *
        ENNReal.ofReal ‖v‖ * (volume K) ^ (1 - 1 / (dotBVSobolevExp N).toReal) := by
  let E := EuclideanSpace ℝ (Fin N)
  set p := dotBVSobolevExp N
  have h1 := (dotBV_lorentz_embedding hN (one_le_dotBVSobolevExp hN) v).1
  rw [eLorentzNorm_same_eq_eLpNorm v.locallyIntegrable.aestronglyMeasurable,
    ← ofReal_norm v] at h1
  calc ∫⁻ x in K, ‖(v : E → ℝ) x‖ₑ ∂volume
      = eLpNorm (v : E → ℝ) 1 (volume.restrict K) :=
        (eLpNorm_one_eq_lintegral_eNorm v.locallyIntegrable.aestronglyMeasurable.restrict).symm
    _ ≤ eLpNorm (v : E → ℝ) p (volume.restrict K) *
          (volume.restrict K Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
          (one_le_dotBVSobolevExp hN) v.locallyIntegrable.aestronglyMeasurable.restrict
    _ = eLpNorm (v : E → ℝ) p (volume.restrict K) * (volume K) ^ (1 - 1 / p.toReal) := by
        simp
    _ ≤ eLpNorm (v : E → ℝ) p volume * (volume K) ^ (1 - 1 / p.toReal) :=
        mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity)
    _ ≤ dotBVSobolevSharpConst (volume : Measure E) * ENNReal.ofReal ‖v‖ *
          (volume K) ^ (1 - 1 / p.toReal) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

lemma tendstoWeak_scaleShift_center_and_seq {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : ℤ) {z : ℕ → EuclideanSpace ℝ (Fin N)} {z₀ : EuclideanSpace ℝ (Fin N)}
    (hz : Tendsto z atTop (𝓝 z₀))
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) (hu : DotBV.TendstoWeak atTop u w) :
    DotBV.TendstoWeak atTop (fun k ↦ DotBV.scaleShift d (z k) (u k))
      (DotBV.scaleShift d z₀ w) := by
  have _ := nontrivial_euclideanSpace_frames N
  let E := EuclideanSpace ℝ (Fin N)
  have hd : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
  set p := dotBVSobolevExp N
  have hp0 : p ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hptop : p ≠ ∞ := dotBVSobolevExp_ne_top N
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rw [sub_nonneg, div_le_one (ENNReal.toReal_pos hp0 hptop)]
    simpa using ENNReal.toReal_mono hptop (one_le_dotBVSobolevExp hN)
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
    ⟨M, .of_forall fun k ↦ by
      rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift d (z k))]
      exact hM k⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hK_fin : volume K ≠ ∞ := hK.measure_lt_top.ne
  set M_K : ℝ≥0∞ := (volume K) ^ (1 - 1 / p.toReal) + 1
  have hMK_pos : 0 < M_K := by positivity
  have hMK_ne : M_K ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hexp_nn hK_fin, ENNReal.one_ne_top⟩
  let δ : ℝ≥0∞ := (ε / 6) / M_K
  have hδ0 : δ ≠ 0 := ENNReal.div_ne_zero.2 ⟨(ENNReal.div_pos hε.ne' (by norm_num)).ne', hMK_ne⟩
  have hw_lp : MemLp (w : E → ℝ) p volume := by
    simpa [p, hd] using DotBV.memLp_oneStar (by simpa [hd] using hN) w
  obtain ⟨g, hgc, hwg, hg_supp, -⟩ :=
    hw_lp.exists_hasCompactSupport_eLpNorm_sub_le hptop (ENNReal.half_pos hδ0).ne'
  let eUniv : (⊤ : Opens E) ≃ₜ E := Homeomorph.Set.univ E
  have hgc' : HasCompactSupport (g ∘ eUniv) := hgc.comp_homeomorph eUniv
  have hg_supp' : Continuous (g ∘ eUniv) := hg_supp.comp eUniv.continuous
  let μ₀ : Measure ↥(⊤ : Opens E) := Measure.map eUniv.symm (volume : Measure E)
  have : IsFiniteMeasureOnCompacts μ₀ :=
    ⟨fun (K : Set ↥(⊤ : Opens E)) hK ↦ by
      rw [Measure.map_apply eUniv.symm.measurable hK.measurableSet]
      have hpre : eUniv.symm ⁻¹' K = eUniv '' K := by
        ext x
        exact ⟨fun hx ↦ ⟨eUniv.symm x, hx, eUniv.apply_symm_apply x⟩,
          fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha⟩
      rw [hpre]
      exact (hK.image eUniv.continuous).measure_lt_top⟩
  obtain ⟨φ, hφ_lp'⟩ := hgc'.exists_testFunction_eLpNorm_sub_le (n := (⊤ : ℕ∞)) (Ω := (⊤ : Opens E))
    (μ := μ₀) hg_supp' hptop (ENNReal.half_pos hδ0).ne'
  have hφ_lp : eLpNorm (g - (φ : E → ℝ)) p volume ≤ δ / 2 := by
    have hmap : Measure.map eUniv μ₀ = (volume : Measure E) := by
      dsimp [μ₀]
      rw [Measure.map_map eUniv.continuous.measurable eUniv.symm.measurable]
      have hid : (eUniv ∘ eUniv.symm : E → E) = id := funext fun x ↦ eUniv.apply_symm_apply x
      rw [hid, Measure.map_id]
    rw [← hmap, eLpNorm_map_measure
      (hg_supp.sub φ.continuous).aestronglyMeasurable eUniv.continuous.aemeasurable]
    exact hφ_lp'
  have hwφ_lp : eLpNorm ((w : E → ℝ) - (φ : E → ℝ)) p volume ≤ δ := by
    have htri : (w : E → ℝ) - (φ : E → ℝ) = ((w : E → ℝ) - g) + (g - (φ : E → ℝ)) := by ring
    rw [htri, ← ENNReal.add_halves δ]
    exact (eLpNorm_add_le (one_le_dotBVSobolevExp hN)).trans (add_le_add hwg hφ_lp)
  let hφ_mem : MemDotBV (volume : Measure E) (φ : E → ℝ) :=
    (φ.contDiff.of_le (by simp)).memDotBV_of_hasCompactSupport φ.hasCompactSupport
  let wφ := DotBV.ofFunction (φ : E → ℝ) hφ_mem
  have hwφ_sub : eLpNorm ((w - wφ : DotBV (volume : Measure E)) : E → ℝ) p volume ≤ δ := by
    refine (eLpNorm_congr_ae ?_).trans_le hwφ_lp
    filter_upwards [DotBV.coeFn_sub w wφ, DotBV.coeFn_ofFunction (φ : E → ℝ) hφ_mem] with x h1 h2
    rw [h1, Pi.sub_apply]
    dsimp only [wφ]
    rw [h2]; rfl
  obtain ⟨R_z, hRz⟩ := (Metric.tendsto_nhds.1 hz 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_ball (0 : E)
  let K' : Set E := closedBall (0 : E) ((2 : ℝ) ^ d * (max R_K 1 + (‖z₀‖ + 1)))
  have hK'_comp : IsCompact K' := isCompact_closedBall _ _
  have hmap_K : ∀ k ≥ R_z, ∀ x ∈ K, (2 : ℝ) ^ d • (x - z k) ∈ K' := by
    intro k hk x hxK
    rw [mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (zpow_nonneg two_pos.le _)]
    have hxR : ‖x‖ ≤ max R_K 1 :=
      (by simpa [mem_ball_zero_iff] using hRK hxK : ‖x‖ < R_K).le.trans (le_max_left _ _)
    have hzk : ‖z k‖ ≤ ‖z₀‖ + 1 := by
      have hd1 : ‖z k - z₀‖ < 1 := by simpa [dist_eq_norm] using hRz k hk
      calc ‖z k‖ = ‖(z k - z₀) + z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z k - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hsub : ‖x - z k‖ ≤ max R_K 1 + (‖z₀‖ + 1) :=
      (norm_sub_le x (z k)).trans (add_le_add hxR hzk)
    exact mul_le_mul_of_nonneg_left hsub (zpow_nonneg two_pos.le _)
  set c : ℝ := (2 : ℝ) ^ (((N : ℤ) - 1) * d)
  have hc_pos : 0 < c := zpow_pos two_pos _
  set r : ℝ := (2 : ℝ) ^ d
  have hr_pos : 0 < r := zpow_pos two_pos _
  have hev1 : ∀ᶠ k in atTop,
      ∫⁻ x in K, ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x‖ₑ ∂volume ≤ ε / 3 := by
    let T (zk : E) : E ≃ₜ E :=
      (Homeomorph.subRight zk).trans (Homeomorph.smul (Units.mk0 r hr_pos.ne'))
    have hT_map (zk : E) : Measure.map (T zk).toMeasurableEquiv (volume : Measure E) =
        ENNReal.ofReal (|r ^ N|⁻¹) • volume := by
      have hme : Measurable (fun x : E ↦ x - zk) := by fun_prop
      rw [show ((T zk).toMeasurableEquiv : E → E) = (r • ·) ∘ (· - zk) from funext fun _ ↦ rfl,
        ← Measure.map_map (measurable_const_smul r) hme,
        (measurePreserving_sub_right volume zk).map_eq,
        Measure.map_addHaar_smul volume hr_pos.ne', hd, abs_inv]
    have hlim_u := hu.tendsto_setLIntegral K' hK'_comp
    have hε_u_pos : 0 < c * |r ^ N|⁻¹ :=
      mul_pos hc_pos (inv_pos.2 (abs_pos.2 (pow_ne_zero N hr_pos.ne')))
    have hε_u_top : ENNReal.ofReal (c * |r ^ N|⁻¹) ≠ ∞ := ENNReal.ofReal_ne_top
    have hdiv_pos : (ε / 3) / ENNReal.ofReal (c * |r ^ N|⁻¹) ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨(ENNReal.div_pos hε.ne' (by norm_num)).ne', hε_u_top⟩
    filter_upwards [eventually_ge_atTop R_z,
      ENNReal.tendsto_nhds_zero.1 hlim_u _ (pos_iff_ne_zero.2 hdiv_pos)] with k hk hku
    have hae_k : (fun x ↦ ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x‖ₑ) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal c * ‖((u k : E → ℝ) - (w : E → ℝ)) (r • (x - z k))‖ₑ := by
      filter_upwards [DotBV.scaleShift_apply_ae (μ := (volume : Measure E)) d (z k) (u k - w),
        dotBVScaleShiftFun_congr_ae (μ := (volume : Measure E)) d (z k)
          (DotBV.coeFn_sub (u k) w)] with x h1 h2
      rw [h1.trans h2, hd, dotBVScaleShiftFun_apply, eNorm_mul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos hc_pos]
    rw [lintegral_congr_ae (ae_restrict_of_ae hae_k)]
    calc ∫⁻ x in K, ENNReal.ofReal c *
          ‖((u k : E → ℝ) - (w : E → ℝ)) (r • (x - z k))‖ₑ ∂volume
        ≤ ∫⁻ x : E, ENNReal.ofReal c *
            K'.indicator (fun y ↦ ‖((u k : E → ℝ) - (w : E → ℝ)) y‖ₑ) (T (z k) x) ∂volume := by
          rw [← lintegral_indicator hK.measurableSet]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ K
          · have hxT : T (z k) x ∈ K' := hmap_K k hk x hx
            rw [indicator_of_mem hx, indicator_of_mem hxT]; rfl
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = ENNReal.ofReal c * ∫⁻ x : E,
            K'.indicator (fun y ↦ ‖((u k : E → ℝ) - (w : E → ℝ)) y‖ₑ) (T (z k) x) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal c * (ENNReal.ofReal (|r ^ N|⁻¹) *
            ∫⁻ y in K', ‖((u k : E → ℝ) - (w : E → ℝ)) y‖ₑ ∂volume) := by
          have h1 := lintegral_map_equiv (μ := (volume : Measure E))
            (K'.indicator fun y ↦ ‖((u k : E → ℝ) - (w : E → ℝ)) y‖ₑ) (T (z k)).toMeasurableEquiv
          rw [hT_map, lintegral_smul_measure, smul_eq_mul,
            lintegral_indicator hK'_comp.measurableSet] at h1
          change ENNReal.ofReal c * ∫⁻ x : E,
            K'.indicator (fun y ↦ ‖((u k : E → ℝ) - (w : E → ℝ)) y‖ₑ)
              ((T (z k)).toMeasurableEquiv x) ∂volume = _
          rw [← h1]
      _ = ENNReal.ofReal (c * |r ^ N|⁻¹) *
            ∫⁻ y in K', ‖((u k : E → ℝ) - (w : E → ℝ)) y‖ₑ ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
      _ ≤ ENNReal.ofReal (c * |r ^ N|⁻¹) *
            ((ε / 3) / ENNReal.ofReal (c * |r ^ N|⁻¹)) :=
          mul_le_mul_right hku _
      _ = ε / 3 := ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hε_u_pos).ne' hε_u_top
  have hev2 : ∀ᶠ k in atTop,
      ∫⁻ x in K, ‖(DotBV.scaleShift d (z k) wφ : E → ℝ) x -
        (DotBV.scaleShift d z₀ wφ : E → ℝ) x‖ₑ ∂volume ≤ ε / 3 := by
    have huc : UniformContinuous (φ : E → ℝ) :=
      φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous
    have h_unif : Tendsto (fun k ↦ ∫⁻ x in K,
        ENNReal.ofReal c * ‖φ (r • (x - z k)) - φ (r • (x - z₀))‖ₑ ∂volume) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      obtain ⟨δ', hδ'_pos, hδ'_bound⟩ : ∃ δ' : ℝ, 0 < δ' ∧
          ENNReal.ofReal (c * δ') * volume K ≤ η := by
        have h1 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (c * t) * volume K) (𝓝 0) (𝓝 0) := by
          have ht := ENNReal.tendsto_ofReal
            ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)
          simpa using ENNReal.Tendsto.mul_const ht (Or.inr hK_fin)
        obtain ⟨s, hs0, hs⟩ := Metric.mem_nhds_iff.1 (h1 (ge_mem_nhds hη))
        exact ⟨s / 2, half_pos hs0, hs (by simp [abs_of_pos hs0, half_lt_self hs0])⟩
      obtain ⟨θ, hθ_pos, hθ_uc⟩ := Metric.uniformContinuous_iff.1 huc δ' hδ'_pos
      filter_upwards [Metric.tendsto_nhds.1 hz (θ / r) (div_pos hθ_pos hr_pos)] with k hk
      calc ∫⁻ x in K, ENNReal.ofReal c * ‖φ (r • (x - z k)) - φ (r • (x - z₀))‖ₑ ∂volume
          ≤ ∫⁻ _ in K, ENNReal.ofReal (c * δ') ∂volume := by
            refine setLIntegral_mono' hK.measurableSet fun x _ ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hc_pos.le]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc_pos.le)
            have hdist : dist (r • (x - z k)) (r • (x - z₀)) < θ := by
              rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hr_pos.le, norm_sub_rev]
              rw [dist_eq_norm] at hk
              calc r * ‖z k - z₀‖ < r * (θ / r) := mul_lt_mul_of_pos_left hk hr_pos
                _ = θ := mul_div_cancel₀ _ hr_pos.ne'
            exact (by simpa [Real.dist_eq] using hθ_uc hdist : |φ _ - φ _| < δ').le
        _ = ENNReal.ofReal (c * δ') * volume K := setLIntegral_const K _
        _ ≤ η := hδ'_bound
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h_unif (ε / 3)
      (ENNReal.div_pos hε.ne' (by norm_num))] with k hk
    have hae_k : (fun x ↦ ‖(DotBV.scaleShift d (z k) wφ : E → ℝ) x -
        (DotBV.scaleShift d z₀ wφ : E → ℝ) x‖ₑ) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal c * ‖φ (r • (x - z k)) - φ (r • (x - z₀))‖ₑ := by
      filter_upwards [DotBV.scaleShift_apply_ae (μ := (volume : Measure E)) d (z k) wφ,
        DotBV.scaleShift_apply_ae (μ := (volume : Measure E)) d z₀ wφ,
        dotBVScaleShiftFun_congr_ae (μ := (volume : Measure E)) d (z k)
          (DotBV.coeFn_ofFunction (φ : E → ℝ) hφ_mem),
        dotBVScaleShiftFun_congr_ae (μ := (volume : Measure E)) d z₀
          (DotBV.coeFn_ofFunction (φ : E → ℝ) hφ_mem)] with x h1 h2 h3 h4
      rw [h1.trans h3, h2.trans h4, hd, dotBVScaleShiftFun_apply, dotBVScaleShiftFun_apply,
        ← mul_sub, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hc_pos]
    rwa [lintegral_congr_ae (ae_restrict_of_ae hae_k)]
  have htail_bound (zk : E) :
      ∫⁻ x in K, ‖(DotBV.scaleShift d zk (w - wφ) : E → ℝ) x‖ₑ ∂volume ≤ ε / 6 := by
    have hMK_ge : volume K ^ (1 - 1 / p.toReal) ≤ M_K := le_self_add
    rw [one_div] at hMK_ge
    calc ∫⁻ x in K, ‖(DotBV.scaleShift d zk (w - wφ) : E → ℝ) x‖ₑ ∂volume
        = eLpNorm (DotBV.scaleShift d zk (w - wφ) : E → ℝ) 1 (volume.restrict K) :=
          (eLpNorm_one_eq_lintegral_eNorm
            (DotBV.scaleShift d zk (w - wφ)).locallyIntegrable.aestronglyMeasurable.restrict).symm
      _ ≤ eLpNorm (DotBV.scaleShift d zk (w - wφ) : E → ℝ) p (volume.restrict K) *
            (volume.restrict K Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
            (one_le_dotBVSobolevExp hN)
            (DotBV.scaleShift d zk (w - wφ)).locallyIntegrable.aestronglyMeasurable.restrict
      _ ≤ eLpNorm (DotBV.scaleShift d zk (w - wφ) : E → ℝ) p volume * M_K := by
          simp only [one_div, ENNReal.toReal_one, inv_one, Measure.restrict_apply_univ]
          exact mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) hMK_ge
      _ = eLpNorm ((w - wφ : DotBV (volume : Measure E)) : E → ℝ) p volume * M_K := by
          rw [← eLorentzNorm_same_eq_eLpNorm
              (DotBV.scaleShift d zk (w - wφ)).locallyIntegrable.aestronglyMeasurable,
            (scaleShift_isometry_dotBV_and_lorentz hN d zk p (w - wφ)).2,
            eLorentzNorm_same_eq_eLpNorm (w - wφ).locallyIntegrable.aestronglyMeasurable]
      _ ≤ δ * M_K := mul_le_mul_left hwφ_sub _
      _ = ε / 6 := ENNReal.div_mul_cancel hMK_pos.ne' hMK_ne
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hsplit : (fun x ↦ ‖(DotBV.scaleShift d (z k) (u k) : E → ℝ) x -
      (DotBV.scaleShift d z₀ w : E → ℝ) x‖ₑ) =ᵐ[volume.restrict K]
      fun x ↦ ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x +
        ((DotBV.scaleShift d (z k) (w - wφ) : E → ℝ) x +
          (((DotBV.scaleShift d (z k) wφ : E → ℝ) x - (DotBV.scaleShift d z₀ wφ : E → ℝ) x) -
            (DotBV.scaleShift d z₀ (w - wφ) : E → ℝ) x))‖ₑ := by
    filter_upwards [ae_restrict_of_ae (DotBV.coeFn_sub (u k) w),
      ae_restrict_of_ae (DotBV.coeFn_sub w wφ),
      ae_restrict_of_ae (DotBV.coeFn_sub (DotBV.scaleShift d (z k) (u k))
        (DotBV.scaleShift d (z k) w)),
      ae_restrict_of_ae (DotBV.coeFn_sub (DotBV.scaleShift d (z k) w)
        (DotBV.scaleShift d (z k) wφ)),
      ae_restrict_of_ae (DotBV.coeFn_sub (DotBV.scaleShift d z₀ w)
        (DotBV.scaleShift d z₀ wφ))] with x _ _ ha hb hc
    have e1 : DotBV.scaleShift d (z k) (u k) - DotBV.scaleShift d (z k) w =
        DotBV.scaleShift d (z k) (u k - w) := (map_sub _ _ _).symm
    have e2 : DotBV.scaleShift d (z k) w - DotBV.scaleShift d (z k) wφ =
        DotBV.scaleShift d (z k) (w - wφ) := (map_sub _ _ _).symm
    have e3 : DotBV.scaleShift d z₀ w - DotBV.scaleShift d z₀ wφ =
        DotBV.scaleShift d z₀ (w - wφ) := (map_sub _ _ _).symm
    rw [e1] at ha; rw [e2] at hb; rw [e3] at hc
    simp only [Pi.sub_apply] at ha hb hc
    congr 1
    linarith
  rw [lintegral_congr_ae hsplit]
  have hpt_le : ∀ x : E,
      ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x +
        ((DotBV.scaleShift d (z k) (w - wφ) : E → ℝ) x +
          (((DotBV.scaleShift d (z k) wφ : E → ℝ) x - (DotBV.scaleShift d z₀ wφ : E → ℝ) x) -
            (DotBV.scaleShift d z₀ (w - wφ) : E → ℝ) x))‖ₑ ≤
      ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x‖ₑ +
        (‖(DotBV.scaleShift d (z k) (w - wφ) : E → ℝ) x‖ₑ +
          (‖(DotBV.scaleShift d (z k) wφ : E → ℝ) x - (DotBV.scaleShift d z₀ wφ : E → ℝ) x‖ₑ +
            ‖(DotBV.scaleShift d z₀ (w - wφ) : E → ℝ) x‖ₑ)) := fun x ↦ by
    refine (eNorm_add_le _ _).trans (add_le_add_right ((eNorm_add_le _ _).trans ?_) _)
    refine add_le_add_right ?_ _
    simpa only [sub_eq_add_neg, eNorm_neg] using
      eNorm_add_le
        ((DotBV.scaleShift d (z k) wφ : E → ℝ) x - (DotBV.scaleShift d z₀ wφ : E → ℝ) x)
        (-(DotBV.scaleShift d z₀ (w - wφ) : E → ℝ) x)
  have hm_a : AEMeasurable (fun x ↦ ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x‖ₑ)
      (volume.restrict K) :=
    (DotBV.scaleShift d (z k)
      (u k - w)).locallyIntegrable.aestronglyMeasurable.restrict.aemeasurable.eNorm
  have hm_b : AEMeasurable (fun x ↦ ‖(DotBV.scaleShift d (z k) (w - wφ) : E → ℝ) x‖ₑ)
      (volume.restrict K) :=
    (DotBV.scaleShift d (z k)
      (w - wφ)).locallyIntegrable.aestronglyMeasurable.restrict.aemeasurable.eNorm
  have hm_c : AEMeasurable (fun x ↦
      ‖(DotBV.scaleShift d (z k) wφ : E → ℝ) x - (DotBV.scaleShift d z₀ wφ : E → ℝ) x‖ₑ)
      (volume.restrict K) :=
    ((DotBV.scaleShift d (z k) wφ).locallyIntegrable.sub
      (DotBV.scaleShift d z₀ wφ).locallyIntegrable).aestronglyMeasurable.restrict.aemeasurable.eNorm
  calc ∫⁻ x in K, _ ∂volume
      ≤ ∫⁻ x in K, (‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x‖ₑ +
          (‖(DotBV.scaleShift d (z k) (w - wφ) : E → ℝ) x‖ₑ +
            (‖(DotBV.scaleShift d (z k) wφ : E → ℝ) x - (DotBV.scaleShift d z₀ wφ : E → ℝ) x‖ₑ +
              ‖(DotBV.scaleShift d z₀ (w - wφ) : E → ℝ) x‖ₑ))) ∂volume :=
        lintegral_mono hpt_le
    _ = (∫⁻ x in K, ‖(DotBV.scaleShift d (z k) (u k - w) : E → ℝ) x‖ₑ ∂volume) +
          ((∫⁻ x in K, ‖(DotBV.scaleShift d (z k) (w - wφ) : E → ℝ) x‖ₑ ∂volume) +
            ((∫⁻ x in K, ‖(DotBV.scaleShift d (z k) wφ : E → ℝ) x -
              (DotBV.scaleShift d z₀ wφ : E → ℝ) x‖ₑ ∂volume) +
              ∫⁻ x in K, ‖(DotBV.scaleShift d z₀ (w - wφ) : E → ℝ) x‖ₑ ∂volume)) := by
        rw [lintegral_add_left' hm_a, lintegral_add_left' hm_b, lintegral_add_left' hm_c]
    _ ≤ ε / 3 + (ε / 6 + (ε / 3 + ε / 6)) :=
        add_le_add hk1 (add_le_add (htail_bound (z k)) (add_le_add hk2 (htail_bound z₀)))
    _ = ε := by
        have h1 : ε / 3 + ε / 3 = 2 * (ε / 3) := by
          rw [two_mul]
        have h2 : ε / 6 + ε / 6 = ε / 3 := by
          have h6 : ε / 6 = (ε / 3) / 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
              ← ENNReal.mul_inv (by norm_num) (by norm_num), show (3 : ℝ≥0∞) * 2 = 6 by norm_num]
          rw [h6, ENNReal.add_halves]
        calc ε / 3 + (ε / 6 + (ε / 3 + ε / 6))
            = (ε / 3 + ε / 3) + (ε / 6 + ε / 6) := by ac_rfl
          _ = 2 * (ε / 3) + ε / 3 := by rw [h1, h2]
          _ = 3 * (ε / 3) := by
              rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul]
          _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- The set of norms of weak limits in $\dot{BV}(\mathbb{R}^N)$ obtained along rescaled and
translated subsequences of `v`. -/
def achievableProfileNorms {N : ℕ} [NeZero N]
    (v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) : Set ℝ :=
  {c : ℝ | ∃ (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (φ : ℕ → ℕ) (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N)),
    StrictMono φ ∧
    DotBV.TendstoWeak atTop
      (fun k ↦ (DotBV.scaleShift (j k) (y k)).symm (v (φ k))) w ∧
    c = ‖w‖}

/-- Membership characterization for `achievableProfileNorms`. -/
lemma achievableProfileNorms_iff {N : ℕ} [NeZero N]
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))} {c : ℝ} :
    c ∈ achievableProfileNorms v ↔
      ∃ (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
        (φ : ℕ → ℕ) (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N)),
        StrictMono φ ∧
        DotBV.TendstoWeak atTop
          (fun k ↦ (DotBV.scaleShift (j k) (y k)).symm (v (φ k))) w ∧
        c = ‖w‖ := by
  unfold achievableProfileNorms
  rfl

/-- The maximal weak-limit norm along rescaled and translated subsequences of `v`
($\delta((v_k)) = \sup \{ \|w\|_{\dot{BV}} : g[j_k, y_k]^{-1} v_{\varphi(k)} \rightharpoonup w \}$).
-/
noncomputable def maxProfileNorm {N : ℕ} [NeZero N]
    (v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) : ℝ :=
  sSup (achievableProfileNorms v)

/-- Unfolding lemma for `maxProfileNorm`. -/
lemma maxProfileNorm_def {N : ℕ} [NeZero N]
    (v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    maxProfileNorm v = sSup (achievableProfileNorms v) := by
  unfold maxProfileNorm
  rfl

lemma achievableProfileNorms_nonempty {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M) :
    (achievableProfileNorms v).Nonempty := by
  have _ := nontrivial_euclideanSpace_frames N
  obtain ⟨w, φ, hφ, hw, _⟩ := exists_subseq_tendstoWeak_dotBV hN hM
  have h0 (u : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
      (DotBV.scaleShift (0 : ℤ) (0 : EuclideanSpace ℝ (Fin N))).symm u = u := by
    refine DotBV.ext ?_
    rw [DotBV.scaleShift_symm]
    filter_upwards [DotBV.scaleShift_apply_ae (-0)
      (-((2 : ℝ) ^ (0 : ℤ) • (0 : EuclideanSpace ℝ (Fin N)))) u] with x hx
    simpa [dotBVScaleShiftFun_apply] using hx
  refine ⟨‖w‖, w, φ, fun _ ↦ 0, fun _ ↦ 0, hφ, ?_, rfl⟩
  simpa only [h0, Function.comp_def] using hw

lemma bddAbove_achievableProfileNorms {N : ℕ} [NeZero N]
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M) :
    BddAbove (achievableProfileNorms v) := by
  have _ := nontrivial_euclideanSpace_frames N
  refine ⟨M, ?_⟩
  rintro c ⟨w, φ, j, y, _, hw, rfl⟩
  refine (DotBV.norm_le_liminf_of_tendstoWeak hw).trans ?_
  have hfreq : ∀ᶠ k in atTop, ‖(DotBV.scaleShift (j k) (y k)).symm (v (φ k))‖ ≤ M :=
    .of_forall fun k ↦ by
      rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift (j k) (y k)).symm]
      exact hM (φ k)
  exact liminf_le_of_frequently_le hfreq.frequently
    (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)

lemma maxProfileNorm_nonneg {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M) :
    0 ≤ maxProfileNorm v := by
  obtain ⟨c, w, φ, j, y, hφ, hw, rfl⟩ := achievableProfileNorms_nonempty hN hM
  exact (norm_nonneg w).trans
    (le_csSup (bddAbove_achievableProfileNorms hM) ⟨w, φ, j, y, hφ, hw, rfl⟩)

lemma norm_le_maxProfileNorm {N : ℕ} [NeZero N]
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M)
    {w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {φ : ℕ → ℕ} {j : ℕ → ℤ} {y : ℕ → EuclideanSpace ℝ (Fin N)}
    (hφ : StrictMono φ)
    (hw : DotBV.TendstoWeak atTop
      (fun k ↦ (DotBV.scaleShift (j k) (y k)).symm (v (φ k))) w) :
    ‖w‖ ≤ maxProfileNorm v :=
  le_csSup (bddAbove_achievableProfileNorms hM) ⟨w, φ, j, y, hφ, hw, rfl⟩

lemma maxProfileNorm_comp_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    maxProfileNorm (v ∘ ψ) ≤ maxProfileNorm v := by
  refine csSup_le (achievableProfileNorms_nonempty hN fun k ↦ hM (ψ k)) ?_
  rintro c ⟨w, φ, j, y, hφ, hw, rfl⟩
  exact norm_le_maxProfileNorm hM (hψ.comp hφ) hw

lemma isScaleShiftVanishing_of_maxProfileNorm_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M) (hzero : maxProfileNorm v = 0) :
    IsScaleShiftVanishing N v := by
  have _ := nontrivial_euclideanSpace_frames N
  rw [isScaleShiftVanishing_def]
  intro j y
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_)
    ⟨M, .of_forall fun k ↦ by
      rw [LinearIsometryEquiv.norm_map (DotBV.scaleShift (j k) (y k))]
      exact hM k⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ, hfar⟩ := extraction_of_frequently_atTop hnot
  let u' : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    fun k ↦ (DotBV.scaleShift (-j (φ k)) (-((2 : ℝ) ^ (j (φ k)) • y (φ k)))).symm (v (φ k))
  have hu'_eq (k : ℕ) : u' k = DotBV.scaleShift (j (φ k)) (y (φ k)) (v (φ k)) := by
    dsimp [u']
    rw [DotBV.scaleShift_symm]
    congr 2
    · abel
    · rw [smul_neg, neg_neg, smul_smul, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        neg_add_cancel, zpow_zero, one_smul]
  have hu'_bdd (k : ℕ) : ‖u' k‖ ≤ M := by
    rw [hu'_eq k, LinearIsometryEquiv.norm_map (DotBV.scaleShift _ _)]
    exact hM (φ k)
  obtain ⟨w, ψ, hψ, hw, _⟩ := exists_subseq_tendstoWeak_dotBV hN hu'_bdd
  have hw_le : ‖w‖ ≤ maxProfileNorm v :=
    norm_le_maxProfileNorm hM (hφ.comp hψ) hw
  have hw0 : w = 0 := norm_eq_zero.1 (le_antisymm (hzero ▸ hw_le) (norm_nonneg w))
  subst hw0
  have hlim0 := (hw.tendsto_setLIntegral K hK).eventually (gt_mem_nhds hε)
  obtain ⟨k, hk1, hk2⟩ := (hlim0.and (.of_forall fun k ↦ hfar (ψ k))).exists
  have hrew : (u' ∘ ψ) k = DotBV.scaleShift (j (φ (ψ k))) (y (φ (ψ k))) (v (φ (ψ k))) :=
    hu'_eq (ψ k)
  rw [hrew] at hk1
  exact hk2 hk1.le

end MaximalProfileNorm

end Papers.arxiv_2112_02327
