module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.MeshSpaces
public import Papers.arxiv_2106_01646.SobolevScale

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Piecewise-Constant `S_h^0` Approximation Estimates in `L^2` and `[H^{1/2}_{,0}]'`

Approximation error estimates for the `L^2`-orthogonal projection `P_h` onto `S_h^0(0, T)` and
`S_h^0(\Sigma)` in `L^2` and in `[H^{1/2}_{,0}]'` from Section 5 of Steinbach, Urzúa-Torres,
and Zank (`arXiv:2106.01646v1`), proved under standard Lean axioms.

## Main declarations

* `norm_sub_l2ProjPiecewiseConst_le_h1`, `norm_sub_l2ProjPiecewiseConst_le_hsOne`:
  local Poincaré–Wirtinger `H^1(0, T) \to L^2(0, T)` projection estimate.
* `norm_sub_l2ProjPiecewiseConst_le_of_hs`,
  `norm_sub_l2ProjPiecewiseConst_le_of_hHalfRightZero`: fractional `H^s \to L^2` and
  `H^{1/2}_{,0} \to L^2` projection estimates.
* `l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_of_mem`,
  `norm_dual_sub_l2ProjPiecewiseConst_le`, `norm_dual_sub_l2ProjPiecewiseConst_le_of_hs`,
  `norm_sub_l2ProjPiecewiseConstSigma_le_of_hs`,
  `norm_dual_sub_l2ProjPiecewiseConstSigma_le_of_hs`,
  `infDist_piecewiseConstSpaceSigma_le_of_hs`: Aubin–Nitsche dual estimates and `\Sigma` bounds.

## Source correspondence & errata

`paper.tex`, Section 5 (`lines 971–1005`). Source discrepancies: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Local Poincaré–Wirtinger and `H^1 \to L^2` Projection Estimate -/

private lemma integrableOn_l2_Ioo {T : ℝ} (g : L2Interval T) :
    IntegrableOn (g : ℝ → ℝ) (Set.Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  exact (Lp.memLp g).integrable one_le_two

private lemma intervalIntegrable_l2 {T : ℝ} (g : L2Interval T) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable (g : ℝ → ℝ) volume a b := by
  have hint : IntegrableOn (g : ℝ → ℝ) (Set.Icc 0 T) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact integrableOn_l2_Ioo g
  exact intervalIntegrable_iff.mpr
    (hint.mono_set (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)))

private lemma intervalIntegral_congr_ae_Ioo {T a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ T)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Set.Ioo 0 T)] g) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono
    (show Set.Ioo a b ⊆ Set.Ioo 0 T from fun _ hs ↦ ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩)
    le_rfl) hfg)

private lemma sum_setIntegral_elemInterval {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioo 0 T) volume) :
    ∫ t in Set.Ioo 0 T, F t = ∑ i : Fin N, ∫ t in M.elemInterval i, F t := by
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin N)), M.elemInterval i) ⊆ Set.Ioo 0 T := by
    simp only [Finset.mem_univ, Set.iUnion_true, Set.iUnion_subset_iff]
    exact M.elemInterval_subset_Ioo
  have hae : (⋃ i ∈ (Finset.univ : Finset (Fin N)), M.elemInterval i) =ᵐ[volume] Set.Ioo 0 T := by
    rw [ae_eq_set]
    have hpart := M.elemInterval_ae_partition hT
    rw [ae_restrict_iff' measurableSet_Ioo] at hpart
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null (fun t ht ↦ by
        intro hmem; rcases hmem ht.1 with ⟨i, hi⟩
        exact ht.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)) hpart⟩
  rw [setIntegral_congr_set hae.symm]
  exact integral_biUnion_finset Finset.univ
    (fun i _ ↦ by rw [TimeIntervalMesh.elemInterval_def]; exact measurableSet_Ioo)
    (fun _ _ _ _ hij ↦ M.pairwiseDisjoint_elemInterval hij)
    (fun i _ ↦ hF.mono_set (M.elemInterval_subset_Ioo i))

private lemma norm_sub_l2ProjPiecewiseConst_le_norm {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (u : L2Interval T) :
    ‖u - l2ProjPiecewiseConst hT M u‖ ≤ ‖u‖ := by
  simpa using norm_sub_l2ProjPiecewiseConst_le_of_mem hT M u (Submodule.zero_mem _)

private lemma sq_intervalIntegral_le_elemLen_mul {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) (g : L2Interval T) {s t : ℝ}
    (hs : s ∈ M.elemInterval i) (ht : t ∈ M.elemInterval i) :
    (∫ r in s..t, (g : ℝ → ℝ) r) ^ 2 ≤
      M.elemLen i * ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2 := by
  have hle_case : ∀ {x y : ℝ}, x ∈ M.elemInterval i → y ∈ M.elemInterval i → x ≤ y →
      (∫ r in x..y, (g : ℝ → ℝ) r) ^ 2 ≤
        M.elemLen i * ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2 := by
    intro x y hx hy hxy
    rw [TimeIntervalMesh.elemInterval_def] at hx hy
    have hsub_i : Set.Ioo x y ⊆ M.elemInterval i := by
      rw [TimeIntervalMesh.elemInterval_def]
      exact fun r hr ↦ ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩
    have hg_i : MemLp (g : ℝ → ℝ) 2 (volume.restrict (M.elemInterval i)) :=
      (Lp.memLp g).mono_measure (Measure.restrict_mono (M.elemInterval_subset_Ioo i) le_rfl)
    have : IsFiniteMeasure (volume.restrict (Set.Ioo x y)) :=
      isFiniteMeasure_restrict.2 (by simp)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_const (1 : ℝ)) (hg_i.mono_measure (Measure.restrict_mono hsub_i le_rfl))
    simp only [one_mul, one_pow] at hcs
    rw [intervalIntegral.integral_of_le hxy, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hvol : ∫ _ in Set.Ioo x y, (1 : ℝ) = y - x := by simp [Real.volume_real_Ioo_of_le hxy]
    rw [hvol] at hcs
    have hlen : y - x ≤ M.elemLen i := by rw [TimeIntervalMesh.elemLen_def]; linarith [hx.1, hy.2]
    have hint_mono : ∫ r in Set.Ioo x y, ((g : ℝ → ℝ) r) ^ 2 ≤
        ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2 :=
      setIntegral_mono_set hg_i.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hr ↦ hsub_i hr)
    exact hcs.trans (mul_le_mul hlen hint_mono
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (M.elemLen_pos i).le)
  rcases le_total s t with hst | hts
  · exact hle_case hs ht hst
  · rw [intervalIntegral.integral_symm, neg_sq]; exact hle_case ht hs hts

/-- Local Poincaré–Wirtinger `H^1(0, T) \to L^2(0, T)` projection error estimate:
`‖u - P_h u‖_{L^2(0, T)} \le h ‖\partial_t u‖_{L^2(0, T)}`. -/
theorem norm_sub_l2ProjPiecewiseConst_le_h1 {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (u : H1Interval hT) :
    ‖TauCeti.W1p.value u - l2ProjPiecewiseConst hT M (TauCeti.W1p.value u)‖ ≤
      M.maxMeshSize (M.numElem_pos hT) * ‖TauCeti.W1p.gradient u‖ := by
  let v : L2Interval T := TauCeti.W1p.value u
  let g : L2Interval T := TauCeti.W1p.gradient u
  let Pv : L2Interval T := l2ProjPiecewiseConst hT M v
  let h : ℝ := M.maxMeshSize (M.numElem_pos hT)
  obtain ⟨c, hc⟩ := h1Interval_exists_const_add_volterraL2 hT u
  let G : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, (g : ℝ → ℝ) r
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := continuousOn_volterraRaw hT g
  have hv_ae : (v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ c + G t := by
    have hc' : v = constInterval hT c + volterraL2 hT g := hc
    filter_upwards [Lp.coeFn_add (constInterval hT c) (volterraL2 hT g),
      coeFn_constInterval hT c, coeFn_volterraL2 hT g] with t ha hc0 hv0
    rw [hc', ha, Pi.add_apply, hc0, hv0]
  have helem : ∀ i : Fin N,
      ∫ t in M.elemInterval i, ((v - Pv : L2Interval T) : ℝ → ℝ) t ^ 2 ≤
        h ^ 2 * ∫ t in M.elemInterval i, ((g : ℝ → ℝ) t) ^ 2 := by
    intro i
    let a := M.nodes i.castSucc; let b := M.nodes i.succ
    have hab : a < b := M.strictMono_nodes (Fin.castSucc_lt_succ (i := i))
    have ha_cc : a ∈ Set.Icc 0 T := M.nodes_mem_Icc i.castSucc
    have hb_cc : b ∈ Set.Icc 0 T := M.nodes_mem_Icc i.succ
    have hmeas_elem : MeasurableSet (M.elemInterval i) := by
      rw [TimeIntervalMesh.elemInterval_def]; exact measurableSet_Ioo
    have hmean_eq : ∫ s in a..b, (v : ℝ → ℝ) s = ∫ s in a..b, (c + G s) :=
      intervalIntegral_congr_ae_Ioo hab.le ha_cc.1 hb_cc.2 hv_ae
    let B : ℝ := Real.sqrt (M.elemLen i * ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2)
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hB_sq : B ^ 2 = M.elemLen i * ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2 :=
      Real.sq_sqrt (mul_nonneg (M.elemLen_pos i).le
        (setIntegral_nonneg hmeas_elem fun _ _ ↦ sq_nonneg _))
    have hae_sub : ∀ᵐ t ∂volume.restrict (M.elemInterval i),
        ((v - Pv : L2Interval T) : ℝ → ℝ) t ^ 2 ≤ B ^ 2 := by
      filter_upwards [ae_mono (Measure.restrict_mono (M.elemInterval_subset_Ioo i) le_rfl)
          (Lp.coeFn_sub v Pv),
        ae_mono (Measure.restrict_mono (M.elemInterval_subset_Ioo i) le_rfl) hv_ae,
        coeFn_l2ProjPiecewiseConst_on_elem hT M v i,
        ae_restrict_mem hmeas_elem] with t hsub hv_t hPv_t ht
      rw [hsub, Pi.sub_apply, hv_t, hPv_t]
      change (c + G t - (M.elemLen i)⁻¹ * ∫ s in a..b, (v : ℝ → ℝ) s) ^ 2 ≤ B ^ 2
      rw [hmean_eq]
      have hG_int : IntervalIntegrable (fun s ↦ c + G s) volume a b :=
        ((ContinuousOn.const_add hG_cont c).mono (Set.uIcc_of_le hab.le ▸
          Set.Icc_subset_Icc ha_cc.1 hb_cc.2)).intervalIntegrable
      have hdiff_int : c + G t - (M.elemLen i)⁻¹ * ∫ s in a..b, (c + G s) =
          (M.elemLen i)⁻¹ * ∫ s in a..b, (G t - G s) := by
        have hct : c + G t = (M.elemLen i)⁻¹ * ∫ _ in a..b, (c + G t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, ← TimeIntervalMesh.elemLen_def,
            ← mul_assoc, inv_mul_cancel₀ (M.elemLen_pos i).ne', one_mul]
        conv_lhs => rw [hct]
        rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hG_int]
        exact congr_arg _ (intervalIntegral.integral_congr fun s _ ↦ by ring)
      rw [hdiff_int]
      have habs_int : |(M.elemLen i)⁻¹ * ∫ s in a..b, (G t - G s)| ≤ B := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (M.elemLen_pos i))]
        have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self (M.elemInterval_subset_Ioo i ht)
        have hpt_bd : ∀ s ∈ Set.Ioo a b, |G t - G s| ≤ B := fun s hs ↦ by
          have hs_elem : s ∈ M.elemInterval i := by
            rw [TimeIntervalMesh.elemInterval_def]; exact hs
          have hs_cc : s ∈ Set.Icc 0 T :=
            Set.Ioo_subset_Icc_self (M.elemInterval_subset_Ioo i hs_elem)
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_l2 g ⟨le_rfl, hT.le⟩ hs_cc)
            (intervalIntegrable_l2 g hs_cc ht_cc)
          rw [show G t - G s = ∫ r in s..t, (g : ℝ → ℝ) r by dsimp only [G]; linarith]
          have habs := sq_le_sq.mp
            ((sq_intervalIntegral_le_elemLen_mul M i g hs_elem ht).trans_eq hB_sq.symm)
          rwa [abs_of_nonneg hB_nn] at habs
        have hint_diff : IntervalIntegrable (fun s ↦ G t - G s) volume a b :=
          (((continuousOn_const.sub hG_cont).mono (Set.Icc_subset_Icc ha_cc.1 hb_cc.2)).mono
            (Set.uIcc_of_le hab.le).le).intervalIntegrable
        have hmono_int : ∫ s in a..b, |G t - G s| ≤ ∫ _ in a..b, B := by
          rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_mono_on (hint_diff.norm.1.mono_set Set.Ioo_subset_Ioc_self)
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioo hpt_bd
        have hconst_B : ∫ _ in a..b, B = M.elemLen i * B := by
          rw [intervalIntegral.integral_const, smul_eq_mul, ← TimeIntervalMesh.elemLen_def]
        calc
          (M.elemLen i)⁻¹ * |∫ s in a..b, (G t - G s)|
              ≤ (M.elemLen i)⁻¹ * ∫ _ in a..b, B := mul_le_mul_of_nonneg_left
                ((intervalIntegral.abs_integral_le_integral_abs hab.le).trans hmono_int)
                (inv_nonneg.mpr (M.elemLen_pos i).le)
          _ = B := by rw [hconst_B, ← mul_assoc, inv_mul_cancel₀ (M.elemLen_pos i).ne', one_mul]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_int 2
    have h_int_sub : IntegrableOn (fun t ↦ ((v - Pv : L2Interval T) : ℝ → ℝ) t ^ 2)
        (M.elemInterval i) volume :=
      ((Lp.memLp (v - Pv)).mono_measure
        (Measure.restrict_mono (M.elemInterval_subset_Ioo i) le_rfl)).integrable_sq
    have h_int_const : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (M.elemInterval i) volume :=
      integrableOn_const (by
        rw [TimeIntervalMesh.elemInterval_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    calc
      ∫ t in M.elemInterval i, ((v - Pv : L2Interval T) : ℝ → ℝ) t ^ 2
          ≤ ∫ _ in M.elemInterval i, B ^ 2 :=
            setIntegral_mono_ae_restrict h_int_sub h_int_const hae_sub
      _ = M.elemLen i * B ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, TimeIntervalMesh.elemInterval_def,
              Real.volume_Ioo, ← TimeIntervalMesh.elemLen_def,
              ENNReal.toReal_ofReal (M.elemLen_pos i).le]
      _ = (M.elemLen i) ^ 2 * ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2 := by rw [hB_sq]; ring
      _ ≤ h ^ 2 * ∫ r in M.elemInterval i, ((g : ℝ → ℝ) r) ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (M.elemLen_pos i).le
              (M.elemLen_le_maxMeshSize (M.numElem_pos hT) i) 2)
            (setIntegral_nonneg hmeas_elem fun _ _ ↦ sq_nonneg _)
  have hsq : ‖v - Pv‖ ^ 2 ≤ (h * ‖g‖) ^ 2 := by
    rw [norm_sq_l2Interval, mul_pow, norm_sq_l2Interval,
      sum_setIntegral_elemInterval hT M (Lp.memLp (v - Pv)).integrable_sq,
      sum_setIntegral_elemInterval hT M (Lp.memLp g).integrable_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ helem i
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg (M.maxMeshSize_pos _).le
    (norm_nonneg g))) |>.trans' (le_abs_self _)

/-- Local `H^1(0, T) \to L^2(0, T)` projection error estimate in terms of the spectral
`HsInterval hT 1` norm. -/
theorem norm_sub_l2ProjPiecewiseConst_le_hsOne {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (u : HsInterval hT 1 zero_le_one) :
    ‖u.val - l2ProjPiecewiseConst hT M u.val‖ ≤ M.maxMeshSize (M.numElem_pos hT) * ‖u‖ := by
  let v : H1Interval hT := (h1IntervalEquivHsOne hT).symm u
  have hv_val : TauCeti.W1p.value v = u.val := by
    rw [← h1IntervalEquivHsOne_val hT v, LinearIsometryEquiv.apply_symm_apply]
  have hv_norm : ‖TauCeti.W1p.gradient v‖ ≤ ‖u‖ := by
    have hsq : ‖TauCeti.W1p.gradient v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← (h1IntervalEquivHsOne hT).symm.norm_map u, H1Interval.norm_sq_eq hT v]
      linarith [sq_nonneg ‖TauCeti.W1p.value v‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  calc
    ‖u.val - l2ProjPiecewiseConst hT M u.val‖
        = ‖TauCeti.W1p.value v - l2ProjPiecewiseConst hT M (TauCeti.W1p.value v)‖ := by
          rw [hv_val]
    _ ≤ M.maxMeshSize (M.numElem_pos hT) * ‖TauCeti.W1p.gradient v‖ :=
          norm_sub_l2ProjPiecewiseConst_le_h1 hT M v
    _ ≤ M.maxMeshSize (M.numElem_pos hT) * ‖u‖ :=
          mul_le_mul_of_nonneg_left hv_norm (M.maxMeshSize_pos _).le

/-! ### 2. Fractional `H^s \to L^2` and `H^{1/2}_{,0} \to L^2` Projection Estimates -/

/-- Fractional `H^s(0, T) \to L^2(0, T)` piecewise-constant projection estimate (`0 \le s \le 1`):
`‖u - P_h u‖_{L^2(0, T)} \le 2 h^s ‖u‖_{H^s(0, T)}`. -/
theorem norm_sub_l2ProjPiecewiseConst_le_of_hs {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (u : HsInterval hT s hs) :
    ‖u.val - l2ProjPiecewiseConst hT M u.val‖ ≤
      2 * (M.maxMeshSize (M.numElem_pos hT)) ^ s * ‖u‖ := by
  let h : ℝ := M.maxMeshSize (M.numElem_pos hT)
  have hpos : 0 < h := M.maxMeshSize_pos (M.numElem_pos hT)
  rcases le_or_gt 1 h with hh | hh
  · have h1 : ‖u.val - l2ProjPiecewiseConst hT M u.val‖ ≤ ‖u‖ :=
      (norm_sub_l2ProjPiecewiseConst_le_norm hT M u.val).trans u.norm_coeL2_le
    nlinarith [Real.one_le_rpow hh hs, norm_nonneg u]
  · obtain ⟨u_lo, u_hi, hsplit, hlo, hhi⟩ :=
      exists_split_hsInterval hT hs hs1 u (R := h⁻¹) ((one_le_inv₀ hpos).mpr hh.le)
    have hdecomp : u.val - l2ProjPiecewiseConst hT M u.val =
        (u_lo.val - l2ProjPiecewiseConst hT M u_lo.val) +
          (u_hi - l2ProjPiecewiseConst hT M u_hi) := by rw [hsplit, map_add]; abel
    have hpow1 : h * (h⁻¹) ^ (1 - s) = h ^ s := by
      rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_sub]
      nth_rw 1 [← Real.rpow_one h]; rw [← Real.rpow_add hpos]; congr 1; ring
    have h1 : ‖u_lo.val - l2ProjPiecewiseConst hT M u_lo.val‖ ≤ h ^ s * ‖u‖ :=
      (norm_sub_l2ProjPiecewiseConst_le_hsOne hT M u_lo).trans
        ((mul_le_mul_of_nonneg_left hlo hpos.le).trans_eq (by rw [← mul_assoc, hpow1]))
    have h2 : ‖u_hi - l2ProjPiecewiseConst hT M u_hi‖ ≤ h ^ s * ‖u‖ := by
      have hpow2 : (h⁻¹) ^ (-s) = h ^ s := by
        rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_neg]
      exact (norm_sub_l2ProjPiecewiseConst_le_norm hT M u_hi).trans
        (hhi.trans_eq (by rw [hpow2]))
    calc
      ‖u.val - l2ProjPiecewiseConst hT M u.val‖
          ≤ ‖u_lo.val - l2ProjPiecewiseConst hT M u_lo.val‖ +
            ‖u_hi - l2ProjPiecewiseConst hT M u_hi‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ h ^ s * ‖u‖ + h ^ s * ‖u‖ := add_le_add h1 h2
      _ = 2 * h ^ s * ‖u‖ := by ring

private lemma norm_val_sq_le_hHalfRightZero {T : ℝ} (hT : 0 < T) (φ : HHalfRightZero hT) :
    ‖φ.val‖ ^ 2 ≤ (2 * T / Real.pi) * ‖φ‖ ^ 2 := by
  have h2 := (hasSum_sq_halfIntCosBasis_repr hT φ.halfVal).mul_left (2 * T / Real.pi)
  rw [← HHalfRightZero.norm_eq] at h2
  refine hasSum_le (fun k ↦ ?_) (hasSum_sq_halfIntCosBasis_repr hT φ.val) h2
  rw [φ.val_eq, halfIntCosBasis_repr_halfInvCosCLM, mul_pow, inv_pow,
    Real.sq_sqrt (halfIntFreq_pos hT k).le]
  exact mul_le_mul_of_nonneg_right (inv_halfIntFreq_le hT k) (sq_nonneg _)

private lemma backwardVolterraL2_eq_backwardVolterraIntCLM {T : ℝ} (hT : 0 < T)
    (w : L2Interval T) : backwardVolterraL2 hT w = backwardVolterraIntCLM hT w := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_backwardVolterraL2 hT w, coeFn_backwardVolterraIntCLM hT w] with t ht1 ht2
  rw [ht1, ht2]

private lemma norm_sq_sum_halfIntSinLp {T : ℝ} (hT : 0 < T) (S : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ k ∈ S, c k • halfIntSinLp hT k‖ ^ 2 = ∑ k ∈ S, (c k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum]
  simp_rw [inner_smul_left, conj_trivial, inner_smul_right, inner_halfIntSinLp]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk]) (fun h ↦ absurd hk h)]
  simp [sq]

/-- Energy-space `H^{1/2}_{,0}(0, T) \to L^2(0, T)` piecewise-constant projection estimate:
`‖φ - P_h φ‖_{L^2(0, T)} \le 2 h^{1/2} ‖φ‖_{H^{1/2}_{,0}(0, T)}`. -/
theorem norm_sub_l2ProjPiecewiseConst_le_of_hHalfRightZero {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (φ : HHalfRightZero hT) :
    ‖φ.val - l2ProjPiecewiseConst hT M φ.val‖ ≤
      2 * (M.maxMeshSize (M.numElem_pos hT)) ^ (1 / 2 : ℝ) * ‖φ‖ := by
  let h : ℝ := M.maxMeshSize (M.numElem_pos hT)
  have hpos : 0 < h := M.maxMeshSize_pos (M.numElem_pos hT)
  rcases lt_or_ge (2 * T / Real.pi) h with hh | hh
  · have hnorm_le : ‖φ.val‖ ≤ h ^ (1 / 2 : ℝ) * ‖φ‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
        rw [mul_pow, ← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        exact (norm_val_sq_le_hHalfRightZero hT φ).trans
          (mul_le_mul_of_nonneg_right hh.le (sq_nonneg _))
    exact (norm_sub_l2ProjPiecewiseConst_le_norm hT M φ.val).trans (hnorm_le.trans (by
      nlinarith [Real.rpow_nonneg hpos.le (1 / 2 : ℝ), norm_nonneg φ]))
  · let R : ℝ := h⁻¹
    have hR_pos : 0 < R := inv_pos.mpr hpos
    let S : Finset ℕ :=
      (Finset.range (Nat.ceil (R * T / Real.pi) + 1)).filter (fun k ↦ halfIntFreq T k ≤ R)
    have hk_mem_S : ∀ k : ℕ, halfIntFreq T k ≤ R → k ∈ S := fun k hk ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk⟩
      have h1 : (k : ℝ) * Real.pi / T ≤ halfIntFreq T k := by
        rw [halfIntFreq_def, div_le_div_iff₀ hT (by positivity)]; nlinarith [Real.pi_pos]
      have hk_le : (k : ℝ) ≤ R * T / Real.pi :=
        ((le_div_iff₀ Real.pi_pos).mpr ((div_le_iff₀ hT).mp (h1.trans hk) |>.trans_eq (by ring)))
      exact Nat.lt_succ_of_le (Nat.le_ceil _ |>.trans'
        (Nat.cast_le.mp (hk_le.trans (Nat.le_ceil (R * T / Real.pi)))))
    let a : ℕ → ℝ := fun k ↦ (halfIntCosBasis hT).repr φ.val k
    let φ_lo : L2Interval T := ∑ k ∈ S, a k • halfIntCosLp hT k
    let φ_hi : L2Interval T := φ.val - φ_lo
    let g : L2Interval T := - ∑ k ∈ S, (halfIntFreq T k * a k) • halfIntSinLp hT k
    have hφ_lo_eq : φ_lo = backwardVolterraL2 hT g := by
      rw [backwardVolterraL2_eq_backwardVolterraIntCLM]
      dsimp only [g, φ_lo]
      rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, backwardVolterraIntCLM_halfIntSinLp, smul_smul, mul_neg, neg_smul, neg_neg,
        mul_assoc, mul_comm (a k) _, ← mul_assoc, mul_inv_cancel₀ (halfIntFreq_ne_zero hT k),
        one_mul]
    let v_lo : H1RightZero hT := ⟨φ_lo, g, hφ_lo_eq⟩
    let u_lo : H1Interval hT := h1RightZeroToH1Interval hT v_lo
    have h_sum_spec : HasSum (fun k : ℕ ↦ halfIntFreq T k * (a k) ^ 2) (‖φ‖ ^ 2) := by
      have hs := hasSum_sq_halfIntCosBasis_repr hT φ.halfVal
      rw [← HHalfRightZero.norm_eq] at hs
      refine hs.congr_fun fun k ↦ ?_
      dsimp only [a]
      rw [φ.val_eq, halfIntCosBasis_repr_halfInvCosCLM, mul_pow, inv_pow,
        Real.sq_sqrt (halfIntFreq_pos hT k).le]
      field_simp [halfIntFreq_ne_zero hT k]
    have hg_norm : ‖g‖ ≤ R ^ (1 / 2 : ℝ) * ‖φ‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
        dsimp only [g]
        rw [norm_neg, norm_sq_sum_halfIntSinLp hT S (fun k ↦ halfIntFreq T k * a k), mul_pow,
          ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hR_pos.le,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have hS_le : ∑ k ∈ S, (halfIntFreq T k * a k) ^ 2 ≤
            R * ∑ k ∈ S, halfIntFreq T k * (a k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hfreq : halfIntFreq T k ≤ R := (Finset.mem_filter.mp hk).2
          have hnn : 0 ≤ halfIntFreq T k * (a k) ^ 2 :=
            mul_nonneg (halfIntFreq_pos hT k).le (sq_nonneg _)
          calc (halfIntFreq T k * a k) ^ 2 = halfIntFreq T k * (halfIntFreq T k * (a k) ^ 2) :=
                by ring
            _ ≤ R * (halfIntFreq T k * (a k) ^ 2) := mul_le_mul_of_nonneg_right hfreq hnn
        refine hS_le.trans (mul_le_mul_of_nonneg_left ?_ hR_pos.le)
        rw [← h_sum_spec.tsum_eq]
        exact h_sum_spec.summable.sum_le_tsum S fun _ _ ↦
          mul_nonneg (halfIntFreq_pos hT _).le (sq_nonneg _)
    have hhi_norm : ‖φ_hi‖ ≤ R ^ (-1 / 2 : ℝ) * ‖φ‖ := by
      have hrepr_hi : ∀ k : ℕ,
          (halfIntCosBasis hT).repr φ_hi k = if k ∈ S then 0 else a k := fun k ↦ by
        dsimp only [φ_hi, φ_lo]
        rw [map_sub, map_sum, lp.coeFn_sub, Pi.sub_apply]
        have hsum_k : (∑ j ∈ S, (halfIntCosBasis hT).repr (a j • halfIntCosLp hT j)) k =
            if k ∈ S then a k else 0 := by
          have hpt : (∑ j ∈ S, (halfIntCosBasis hT).repr (a j • halfIntCosLp hT j)) k =
              ∑ j ∈ S, a j * if k = j then 1 else 0 := by
            rw [lp.coeFn_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← halfIntCosBasis_apply hT j,
              HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
          rw [hpt]; split_ifs with hk
          · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [Ne.symm hjk])
              (fun h ↦ absurd hk h)]
            simp
          · exact Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h.symm ▸ hj)]
        change a k - (∑ j ∈ S, (halfIntCosBasis hT).repr (a j • halfIntCosLp hT j)) k = _
        rw [hsum_k]; split_ifs <;> simp
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, ← Real.rpow_natCast (R ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hR_pos.le,
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      refine hasSum_le (fun k ↦ ?_) (hasSum_sq_halfIntCosBasis_repr hT φ_hi)
        (h_sum_spec.mul_left R⁻¹)
      rw [hrepr_hi k]; split_ifs with hk
      · rw [zero_pow two_ne_zero]
        exact mul_nonneg (inv_nonneg.mpr hR_pos.le)
          (mul_nonneg (halfIntFreq_pos hT k).le (sq_nonneg _))
      · have h1 : 1 ≤ R⁻¹ * halfIntFreq T k := by
          rw [← div_eq_inv_mul, one_le_div hR_pos]
          exact le_of_lt (lt_of_not_ge fun hle ↦ hk (hk_mem_S k hle))
        calc (a k) ^ 2 = 1 * (a k) ^ 2 := (one_mul _).symm
          _ ≤ (R⁻¹ * halfIntFreq T k) * (a k) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = R⁻¹ * (halfIntFreq T k * (a k) ^ 2) := by ring
    have hdecomp : φ.val - l2ProjPiecewiseConst hT M φ.val =
        (φ_lo - l2ProjPiecewiseConst hT M φ_lo) + (φ_hi - l2ProjPiecewiseConst hT M φ_hi) := by
      rw [show φ.val = φ_lo + φ_hi by simp [φ_hi], map_add]; abel
    have hlo_pow : h * R ^ (1 / 2 : ℝ) = h ^ (1 / 2 : ℝ) := by
      dsimp only [R]; rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
      nth_rw 1 [← Real.rpow_one h]; rw [← Real.rpow_add hpos]; congr 1; norm_num
    have hu_lo_val : TauCeti.W1p.value u_lo = φ_lo := value_h1RightZeroToH1Interval hT v_lo
    have hlo_est : ‖φ_lo - l2ProjPiecewiseConst hT M φ_lo‖ ≤ h ^ (1 / 2 : ℝ) * ‖φ‖ := by
      rw [← hu_lo_val]
      exact (norm_sub_l2ProjPiecewiseConst_le_h1 hT M u_lo).trans <| by
        rw [gradient_h1RightZeroToH1Interval]
        exact (mul_le_mul_of_nonneg_left hg_norm hpos.le).trans_eq (by rw [← mul_assoc, hlo_pow])
    have hhi_pow : R ^ (-1 / 2 : ℝ) = h ^ (1 / 2 : ℝ) := by
      dsimp only [R]; rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_div, neg_neg]
    have hhi_est : ‖φ_hi - l2ProjPiecewiseConst hT M φ_hi‖ ≤ h ^ (1 / 2 : ℝ) * ‖φ‖ :=
      (norm_sub_l2ProjPiecewiseConst_le_norm hT M φ_hi).trans
        (hhi_norm.trans_eq (by rw [hhi_pow]))
    calc
      ‖φ.val - l2ProjPiecewiseConst hT M φ.val‖
          ≤ ‖φ_lo - l2ProjPiecewiseConst hT M φ_lo‖ +
            ‖φ_hi - l2ProjPiecewiseConst hT M φ_hi‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ h ^ (1 / 2 : ℝ) * ‖φ‖ + h ^ (1 / 2 : ℝ) * ‖φ‖ := add_le_add hlo_est hhi_est
      _ = 2 * h ^ (1 / 2 : ℝ) * ‖φ‖ := by ring

/-! ### 3. Dual `[H^{1/2}_{,0}]'` Approximation Estimates and `\Sigma` Bounds -/

/-- The canonical embedding `L^2(\Sigma) \to [H^{1/2}_{,0}(\Sigma)]'` maps
`piecewiseConstSubmoduleSigmaL2` into `piecewiseConstSpaceSigma`. -/
theorem l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_of_mem {T : ℝ} (hT : 0 < T)
    {N₀ NL : ℕ} (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    {v_h : L2Sigma T} (hv : v_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML) :
    l2ToHHalfRightZeroSigmaDual hT v_h ∈ piecewiseConstSpaceSigma hT M₀ ML := by
  rw [piecewiseConstSubmoduleSigmaL2_def] at hv
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨k, rfl⟩
    rw [← piecewiseConstBasisDual_def]; exact piecewiseConstBasisDual_mem_space hT M₀ ML k
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Aubin–Nitsche dual estimate in `[H^{1/2}_{,0}(0, T)]'`:
`‖f - P_h f‖_{[H^{1/2}_{,0}(0, T)]'} \le 2 h^{1/2} ‖f - P_h f‖_{L^2(0, T)}`. -/
theorem norm_dual_sub_l2ProjPiecewiseConst_le {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (f : L2Interval T) :
    ‖l2ToHHalfRightZeroDual hT (f - l2ProjPiecewiseConst hT M f)‖ ≤
      2 * (M.maxMeshSize (M.numElem_pos hT)) ^ (1 / 2 : ℝ) *
        ‖f - l2ProjPiecewiseConst hT M f‖ := by
  let h : ℝ := M.maxMeshSize (M.numElem_pos hT)
  have hpos : 0 < h := M.maxMeshSize_pos (M.numElem_pos hT)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  rw [Real.norm_eq_abs, l2ToHHalfRightZeroDual_apply]
  have horth : ⟪f - l2ProjPiecewiseConst hT M f, l2ProjPiecewiseConst hT M φ.val⟫_ℝ = 0 :=
    inner_sub_l2ProjPiecewiseConst hT M f _ (l2ProjPiecewiseConst_mem hT M φ.val)
  have hinner_eq : ⟪f - l2ProjPiecewiseConst hT M f, φ.val⟫_ℝ =
      ⟪f - l2ProjPiecewiseConst hT M f, φ.val - l2ProjPiecewiseConst hT M φ.val⟫_ℝ := by
    rw [inner_sub_right, horth, sub_zero]
  rw [hinner_eq]
  exact (abs_real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (norm_sub_l2ProjPiecewiseConst_le_of_hHalfRightZero hT M φ)
      (norm_nonneg _)).trans_eq (by ring)

/-- Dual-norm `H^s(0, T)` piecewise-constant approximation estimate for `0 \le s \le 1`:
`‖u - P_h u‖_{[H^{1/2}_{,0}(0, T)]'} \le 4 h^{s + 1/2} ‖u‖_{H^s(0, T)}`. -/
theorem norm_dual_sub_l2ProjPiecewiseConst_le_of_hs {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (u : HsInterval hT s hs) :
    ‖l2ToHHalfRightZeroDual hT (u.val - l2ProjPiecewiseConst hT M u.val)‖ ≤
      4 * (M.maxMeshSize (M.numElem_pos hT)) ^ (s + 1 / 2 : ℝ) * ‖u‖ := by
  let h : ℝ := M.maxMeshSize (M.numElem_pos hT)
  have hpos : 0 < h := M.maxMeshSize_pos (M.numElem_pos hT)
  have hcomb : 2 * h ^ (1 / 2 : ℝ) * (2 * h ^ s * ‖u‖) =
      4 * (h ^ s * h ^ (1 / 2 : ℝ)) * ‖u‖ := by ring
  calc
    ‖l2ToHHalfRightZeroDual hT (u.val - l2ProjPiecewiseConst hT M u.val)‖
        ≤ 2 * h ^ (1 / 2 : ℝ) * ‖u.val - l2ProjPiecewiseConst hT M u.val‖ :=
          norm_dual_sub_l2ProjPiecewiseConst_le hT M u.val
    _ ≤ 2 * h ^ (1 / 2 : ℝ) * (2 * h ^ s * ‖u‖) := mul_le_mul_of_nonneg_left
          (norm_sub_l2ProjPiecewiseConst_le_of_hs hT M hs hs1 u) (by positivity)
    _ = 4 * h ^ (s + 1 / 2 : ℝ) * ‖u‖ := by rw [hcomb, ← Real.rpow_add hpos]

private lemma norm_l2ToHHalfRightZeroSigmaDual_sq_le {T : ℝ} (hT : 0 < T) (z : L2Sigma T) :
    ‖l2ToHHalfRightZeroSigmaDual hT z‖ ^ 2 ≤
      ‖l2ToHHalfRightZeroDual hT (WithLp.fst z)‖ ^ 2 +
        ‖l2ToHHalfRightZeroDual hT (WithLp.snd z)‖ ^ 2 := by
  let d₀ := l2ToHHalfRightZeroDual hT (WithLp.fst z)
  let dL := l2ToHHalfRightZeroDual hT (WithLp.snd z)
  have hbound : ‖l2ToHHalfRightZeroSigmaDual hT z‖ ≤ Real.sqrt (‖d₀‖ ^ 2 + ‖dL‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ ↦ ?_
    rw [Real.norm_eq_abs, l2ToHHalfRightZeroSigmaDual_apply]
    have h1 : |⟪(WithLp.ofLp z).1, (WithLp.ofLp φ).1.val⟫_ℝ| ≤ ‖d₀‖ * ‖WithLp.fst φ‖ := by
      rw [WithLp.ofLp_fst z, WithLp.ofLp_fst φ, ← l2ToHHalfRightZeroDual_apply hT]
      exact d₀.le_opNorm (WithLp.fst φ)
    have h2 : |⟪(WithLp.ofLp z).2, (WithLp.ofLp φ).2.val⟫_ℝ| ≤ ‖dL‖ * ‖WithLp.snd φ‖ := by
      rw [WithLp.ofLp_snd z, WithLp.ofLp_snd φ, ← l2ToHHalfRightZeroDual_apply hT]
      exact dL.le_opNorm (WithLp.snd φ)
    have hcs : (‖d₀‖ * ‖WithLp.fst φ‖ + ‖dL‖ * ‖WithLp.snd φ‖) ^ 2 ≤
        (Real.sqrt (‖d₀‖ ^ 2 + ‖dL‖ ^ 2) * ‖φ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2 φ]
      change (‖d₀‖ * ‖WithLp.fst φ‖ + ‖dL‖ * ‖WithLp.snd φ‖) ^ 2 ≤
        (‖d₀‖ ^ 2 + ‖dL‖ ^ 2) * (‖WithLp.fst φ‖ ^ 2 + ‖WithLp.snd φ‖ ^ 2)
      nlinarith [sq_nonneg (‖d₀‖ * ‖WithLp.snd φ‖ - ‖dL‖ * ‖WithLp.fst φ‖)]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
      ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hcs)
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt (by positivity))

private lemma norm_sq_combine_le {a b u v C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ C * u) (h2 : b ≤ C * v) : a ^ 2 + b ^ 2 ≤ C ^ 2 * (u ^ 2 + v ^ 2) := by
  have hsq1 := pow_le_pow_left₀ ha h1 2; have hsq2 := pow_le_pow_left₀ hb h2 2; nlinarith

/-- Product `H^s(\Sigma) \to L^2(\Sigma)` piecewise-constant projection error estimate for
`0 \le s \le 1`. -/
theorem norm_sub_l2ProjPiecewiseConstSigma_le_of_hs {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w : HsSigma hT s hs) :
    ‖HsSigma.coeL2 w - l2ProjPiecewiseConstSigma hT M₀ ML (HsSigma.coeL2 w)‖ ≤
      2 * (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^ s *
        ‖w‖ := by
  let h₀ := M₀.maxMeshSize (M₀.numElem_pos hT); let hL := ML.maxMeshSize (ML.numElem_pos hT)
  let h := max h₀ hL
  have h_pos : 0 < h := lt_of_lt_of_le (M₀.maxMeshSize_pos _) (le_max_left _ _)
  let z := HsSigma.coeL2 w - l2ProjPiecewiseConstSigma hT M₀ ML (HsSigma.coeL2 w)
  have hfst : WithLp.fst z =
      (WithLp.fst w).val - l2ProjPiecewiseConst hT M₀ (WithLp.fst w).val := by simp [z]
  have hsnd : WithLp.snd z =
      (WithLp.snd w).val - l2ProjPiecewiseConst hT ML (WithLp.snd w).val := by simp [z]
  have hz1 : ‖WithLp.fst z‖ ≤ 2 * h ^ s * ‖WithLp.fst w‖ := hfst ▸
    (norm_sub_l2ProjPiecewiseConst_le_of_hs hT M₀ hs hs1 (WithLp.fst w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (M₀.maxMeshSize_pos _).le (le_max_left _ _) hs) zero_le_two)
        (norm_nonneg _))
  have hz2 : ‖WithLp.snd z‖ ≤ 2 * h ^ s * ‖WithLp.snd w‖ := hsnd ▸
    (norm_sub_l2ProjPiecewiseConst_le_of_hs hT ML hs hs1 (WithLp.snd w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ML.maxMeshSize_pos _).le (le_max_right _ _) hs) zero_le_two)
        (norm_nonneg _))
  refine (pow_le_pow_iff_left₀ (norm_nonneg z)
    (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h_pos.le s)) (norm_nonneg w))
    two_ne_zero).mp ?_
  rw [norm_sq_l2Sigma z, mul_pow, WithLp.prod_norm_sq_eq_of_L2 w]
  exact norm_sq_combine_le (norm_nonneg _) (norm_nonneg _) hz1 hz2

/-- Product `H^s(\Sigma) \to [H^{1/2}_{,0}(\Sigma)]'` piecewise-constant projection error estimate
for `0 \le s \le 1`. -/
theorem norm_dual_sub_l2ProjPiecewiseConstSigma_le_of_hs {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w : HsSigma hT s hs) :
    ‖l2ToHHalfRightZeroSigmaDual hT
        (HsSigma.coeL2 w - l2ProjPiecewiseConstSigma hT M₀ ML (HsSigma.coeL2 w))‖ ≤
      4 * (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^
        (s + 1 / 2 : ℝ) * ‖w‖ := by
  let h₀ := M₀.maxMeshSize (M₀.numElem_pos hT); let hL := ML.maxMeshSize (ML.numElem_pos hT)
  let h := max h₀ hL
  have h_pos : 0 < h := lt_of_lt_of_le (M₀.maxMeshSize_pos _) (le_max_left _ _)
  let z := HsSigma.coeL2 w - l2ProjPiecewiseConstSigma hT M₀ ML (HsSigma.coeL2 w)
  have hfst : WithLp.fst z =
      (WithLp.fst w).val - l2ProjPiecewiseConst hT M₀ (WithLp.fst w).val := by simp [z]
  have hsnd : WithLp.snd z =
      (WithLp.snd w).val - l2ProjPiecewiseConst hT ML (WithLp.snd w).val := by simp [z]
  have hz1 : ‖l2ToHHalfRightZeroDual hT (WithLp.fst z)‖ ≤
      4 * h ^ (s + 1 / 2 : ℝ) * ‖WithLp.fst w‖ := hfst ▸
    (norm_dual_sub_l2ProjPiecewiseConst_le_of_hs hT M₀ hs hs1 (WithLp.fst w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (M₀.maxMeshSize_pos _).le (le_max_left _ _) (by linarith))
        (by positivity)) (norm_nonneg _))
  have hz2 : ‖l2ToHHalfRightZeroDual hT (WithLp.snd z)‖ ≤
      4 * h ^ (s + 1 / 2 : ℝ) * ‖WithLp.snd w‖ := hsnd ▸
    (norm_dual_sub_l2ProjPiecewiseConst_le_of_hs hT ML hs hs1 (WithLp.snd w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ML.maxMeshSize_pos _).le (le_max_right _ _) (by linarith))
        (by positivity)) (norm_nonneg _))
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg h_pos.le _)) (norm_nonneg w)) two_ne_zero).mp ?_
  refine (norm_l2ToHHalfRightZeroSigmaDual_sq_le hT z).trans ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 w]
  exact norm_sq_combine_le (norm_nonneg _) (norm_nonneg _) hz1 hz2

/-- Best-approximation bound in `[H^{1/2}_{,0}(\Sigma)]'` for `S_h^0(\Sigma)` and
`w \in H^s(\Sigma)` (`0 \le s \le 1`). -/
theorem infDist_piecewiseConstSpaceSigma_le_of_hs {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w : HsSigma hT s hs) :
    Metric.infDist (l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w))
        (piecewiseConstSpaceSigma hT M₀ ML : Set (StrongDual ℝ (HHalfRightZeroSigma hT))) ≤
      4 * (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^
        (s + 1 / 2 : ℝ) * ‖w‖ := by
  let v_h : L2Sigma T := l2ProjPiecewiseConstSigma hT M₀ ML (HsSigma.coeL2 w)
  have hv_mem : l2ToHHalfRightZeroSigmaDual hT v_h ∈
      (piecewiseConstSpaceSigma hT M₀ ML : Set (StrongDual ℝ (HHalfRightZeroSigma hT))) :=
    l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_of_mem hT M₀ ML
      (l2ProjPiecewiseConstSigma_mem hT M₀ ML (HsSigma.coeL2 w))
  calc
    Metric.infDist (l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w))
        (piecewiseConstSpaceSigma hT M₀ ML : Set (StrongDual ℝ (HHalfRightZeroSigma hT)))
        ≤ dist (l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w))
            (l2ToHHalfRightZeroSigmaDual hT v_h) := Metric.infDist_le_dist_of_mem hv_mem
    _ = ‖l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w - v_h)‖ := by
          rw [dist_eq_norm, ← map_sub]
    _ ≤ 4 * (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^
          (s + 1 / 2 : ℝ) * ‖w‖ :=
          norm_dual_sub_l2ProjPiecewiseConstSigma_le_of_hs hT M₀ ML hs hs1 w

end Papers.arxiv_2106_01646
