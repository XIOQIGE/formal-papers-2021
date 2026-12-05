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
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Localized Jump Lower Bound on the `Γ`-Lower Limit (`arXiv:2106.06470v2`)

Localized single-jump and countable-jump lower bounds on the sequential `Γ`-lower limit
`seqGammaLiminfOn` over arbitrary open subsets `A ⊆ (a, b)` for bounded-variation displacements
`u ∈ BV(a, b)` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».single_jump_le_liminf_local_energy`: localized single-jump lower
  bound for `W^{1,1}(a, b)` sequences converging in measure on `A ⊆ (a, b)`.
- `Papers.«arxiv-2106.06470».jump_le_seqGammaLiminfOnENNReal`: `ℝ≥0∞`-valued localized countable
  jump lower bound on `seqGammaLiminfOnENNReal`.
- `Papers.«arxiv-2106.06470».jump_le_seqGammaLiminfOn`: `EReal`-valued localized countable jump
  lower bound on `seqGammaLiminfOn`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: estimate from below 1d`, Subsection
  `subsec: estimate from below jump part 1d`, Proposition `JPEP` (`main.tex:808–848`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Localized jump lower bound on `seqGammaLiminfOn` -/

private lemma exists_pt_in_Ioo_close_of_measure_lt {p q L δ : ℝ} {v uR : ℝ → ℝ}
    (huR : ∀ y ∈ Ioo p q, |uR y - L| < δ / 2)
    (hmeas : volume.restrict (Ioo p q) {y | δ / 2 ≤ |v y - uR y|} < ENNReal.ofReal (q - p)) :
    ∃ y ∈ Ioo p q, |v y - L| < δ := by
  by_contra hnone; push Not at hnone
  have hsub : Ioo p q ⊆ {y | δ / 2 ≤ |v y - uR y|} := fun y hy ↦ by
    have htri : |v y - L| ≤ |v y - uR y| + |uR y - L| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (v y - uR y) (uR y - L)
    change δ / 2 ≤ |v y - uR y|; linarith [huR y hy, hnone y hy]
  exact hmeas.not_ge <| Real.volume_Ioo (a := p) (b := q) ▸
    (Measure.restrict_apply_self volume (Ioo p q)).symm.le.trans (measure_mono hsub)

private lemma absolutelyContinuousOnInterval_mono_sub {v : ℝ → ℝ} {a b p q : ℝ}
    (hv : AbsolutelyContinuousOnInterval v a b) (ha : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    AbsolutelyContinuousOnInterval v p q := by
  have hab : a ≤ b := ha.trans (hpq.trans hq)
  have hpb : p ≤ b := hpq.trans hq
  have h1 := ((absolutelyContinuousOnInterval_iff_and (c := p)
    (by rw [uIcc_of_le hab]; exact ⟨ha, hpb⟩)).mp hv).2
  exact ((absolutelyContinuousOnInterval_iff_and (c := q)
    (by rw [uIcc_of_le hpb]; exact ⟨hpq, hq⟩)).mp h1).1

private lemma tendstoInMeasure_mono_set {A B : Set ℝ} (hAB : A ⊆ B)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : TendstoInMeasure (volume.restrict B) f atTop g) :
    TendstoInMeasure (volume.restrict A) f atTop g := fun η hη ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h η hη)
    (fun _ ↦ bot_le) (fun _ ↦ Measure.restrict_mono_set volume hAB _)

private lemma setIntegral_abs_le_sqrt_mul {s : Set ℝ} {w : ℝ → ℝ} {L C₀ : ℝ}
    (hL : 0 < L) (hC₀ : 0 < C₀) (hs_fin : volume s < ⊤) (hs_len : volume.real s ≤ L)
    (hw_abs : IntegrableOn (fun x ↦ |w x|) s volume)
    (hw : IntegrableOn (fun x ↦ w x ^ 2) s volume) (hw_sq : ∫ x in s, w x ^ 2 ≤ C₀) :
    ∫ x in s, |w x| ≤ Real.sqrt (L * C₀) := by
  let t : ℝ := Real.sqrt (C₀ / L)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hC₀ hL)
  have hpw : ∀ x, |w x| ≤ (1 / (2 * t)) * w x ^ 2 + t / 2 := fun x ↦ by
    have hsq := sq_nonneg (|w x| - t); rw [sub_sq, sq_abs] at hsq
    have hdiv := (le_div_iff₀' (by linarith : 0 < 2 * t)).mpr
      (by linarith : 2 * t * |w x| ≤ w x ^ 2 + t ^ 2)
    linarith [show (w x ^ 2 + t ^ 2) / (2 * t) = (1 / (2 * t)) * w x ^ 2 + t / 2 by field_simp]
  have hc_int : IntegrableOn (fun _ ↦ t / 2) s volume := integrableOn_const hs_fin.ne
  have hmono : ∫ x in s, |w x| ≤
      ∫ x in s, ((1 / (2 * t)) * w x ^ 2 + t / 2) := setIntegral_mono hw_abs
    ((hw.const_mul (1 / (2 * t))).add hc_int) hpw
  rw [integral_add (hw.const_mul _) hc_int, integral_const_mul, setIntegral_const,
    smul_eq_mul] at hmono
  have ht_sq : t ^ 2 = C₀ / L := Real.sq_sqrt (div_nonneg hC₀.le hL.le)
  have h1 : (1 / (2 * t)) * C₀ = (L / 2) * t := by
    have h2t : 2 * t ≠ 0 := by linarith
    have hL0 : L ≠ 0 := hL.ne'
    field_simp; nlinarith [ht_sq, div_mul_cancel₀ C₀ hL0]
  have hLt : L * t = Real.sqrt (L * C₀) := by
    calc L * t = Real.sqrt (L ^ 2) * Real.sqrt (C₀ / L) := by rw [Real.sqrt_sq hL.le]
      _ = Real.sqrt (L ^ 2 * (C₀ / L)) := (Real.sqrt_mul (sq_nonneg L) (C₀ / L)).symm
      _ = Real.sqrt (L * C₀) := by congr 1; field_simp
  calc ∫ x in s, |w x| ≤ 1 / (2 * t) * (∫ x in s, w x ^ 2) + volume.real s * (t / 2) := hmono
    _ ≤ 1 / (2 * t) * C₀ + L * (t / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hw_sq (by positivity))
          (mul_le_mul_of_nonneg_right hs_len (by positivity))
    _ = L * t := by linarith
    _ = Real.sqrt (L * C₀) := hLt

/-- Localized single-jump lower bound for sequences converging in measure on an open set
`A ⊆ (a, b)`, requiring only `W^{1,1}` regularity and local energy finiteness without any `L^∞`
bound or flat-norm measure convergence. -/
theorem single_jump_le_liminf_local_energy {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u) {A : Set ℝ} (hA_open : IsOpen A)
    (hA_sub : A ⊆ Ioo a b) {x₀ : ℝ} (hx₀ : x₀ ∈ A) {uSeq gSeq : ℕ → ℝ → ℝ}
    (hu_meas : TendstoInMeasure (volume.restrict A) uSeq atTop u)
    (hw11 : ∀ n, MemW11Ioo a b (uSeq n))
    (hg_int : ∀ n, IntegrableOn (gSeq n) (Ioo a b) volume)
    (hl2 : ∀ n, MemLp (fun x ↦ bvACDeriv a b (uSeq n) x - gSeq n x) 2
      (volume.restrict (Ioo a b))) :
    ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump u x₀| / 2)) ≤
      liminf (fun n ↦ ENNReal.ofReal
        ((∫ x in A, (bvACDeriv a b (uSeq n) x - gSeq n x) ^ 2) +
          (ε n)⁻¹ * ∫ x in A, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) (gSeq n) x))) atTop := by
  let E : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal
    ((∫ x in A, (bvACDeriv a b (uSeq n) x - gSeq n x) ^ 2) +
      (ε n)⁻¹ * ∫ x in A, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) (gSeq n) x))
  change ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump u x₀| / 2)) ≤ liminf E atTop
  by_cases htop : liminf E atTop = ⊤
  · rw [htop]; exact le_top
  obtain ⟨idx, hidx_lim, hidx_top⟩ := exists_seq_tendsto_liminf (u := E) (f := atTop)
  obtain ⟨ψ, hψ_mono, hφ_mono⟩ := strictMono_subseq_of_tendsto_atTop hidx_top
  let φ : ℕ → ℕ := idx ∘ ψ
  have hφ_lim : Tendsto (E ∘ φ) atTop (𝓝 (liminf E atTop)) := hidx_lim.comp hψ_mono.tendsto_atTop
  have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  let C₀ : ℝ := (liminf E atTop).toReal + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hE_bdd : ∀ᶠ k in atTop, E (φ k) < ENNReal.ofReal C₀ :=
    (tendsto_order.mp hφ_lim).2 _ <| ENNReal.ofReal_toReal htop ▸
      (ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mpr (by dsimp [C₀]; linarith)
  obtain ⟨uR, huR_bv, -, -, -, -, huR_ae, -, -⟩ := exists_rightContinuous_univ_bv_rep_Ioo hab hu
  have hjump_eq : approxJump u x₀ = uR.rightLim x₀ - uR.leftLim x₀ :=
    (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu huR_bv huR_ae).2.2 x₀ (hA_sub hx₀)
  choose v hv_ac _ hv_ae using fun k ↦
    (memW11Ioo_iff_exists_absolutelyContinuous hab).mp (hw11 (φ k))
  have hv_meas : TendstoInMeasure (volume.restrict A) v atTop uR :=
    TendstoInMeasure.congr'
      (Eventually.of_forall fun k ↦
        EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hA_sub (hv_ae k)))
      (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hA_sub huR_ae))
      (hu_meas.comp hφ_atTop)
  obtain ⟨rA, hrA_pos, hrA_sub⟩ := Metric.isOpen_iff.mp hA_open x₀ hx₀
  have h_for_δ : ∀ δ ∈ Ioo 0 (rA / 2),
      ENNReal.ofReal (2 * cohesiveF c₀
        ((1 / 2) * max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0)) ≤
      liminf E atTop := by
    intro δ ⟨hδ_pos, hδ_lt⟩
    have h2δ_sub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ A := fun y hy ↦ hrA_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_step⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (huR_bv.tendsto_rightLim x₀) (δ / 2) (half_pos hδ_pos)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_step⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (huR_bv.tendsto_leftLim x₀) (δ / 2) (half_pos hδ_pos)
    let ρ : ℝ := min δ (min δ₁ δ₂)
    have hρ_pos : 0 < ρ := lt_min hδ_pos (lt_min hδ₁_pos hδ₂_pos)
    have huR_r : ∀ y ∈ Ioo x₀ (x₀ + ρ), |uR y - uR.rightLim x₀| < δ / 2 := fun y hy ↦ by
      simpa [Real.dist_eq] using hδ₁_step hy.1 (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2, (min_le_right δ (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂)])
    have huR_l : ∀ y ∈ Ioo (x₀ - ρ) x₀, |uR y - uR.leftLim x₀| < δ / 2 := fun y hy ↦ by
      simpa [Real.dist_eq] using hδ₂_step hy.2 (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
        linarith [hy.1, (min_le_right δ (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂)])
    have hmeas_ev : ∀ᶠ k in atTop,
        volume.restrict A {y | δ / 2 ≤ |v k y - uR y|} < ENNReal.ofReal ρ := by
      refine ((tendsto_order.mp (hv_meas (ENNReal.ofReal (δ / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).2
        (ENNReal.ofReal ρ) (ENNReal.ofReal_pos.mpr hρ_pos)).mono fun k hk ↦ ?_
      convert hk using 2; ext y; simp only [mem_ofPred_eq, edist_dist, Real.dist_eq]
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
    have hall : ∀ᶠ k in atTop,
        ENNReal.ofReal (2 * cohesiveF c₀
          ((1 / 2) * max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0)) ≤ E (φ k) := by
      filter_upwards [hE_bdd, hmeas_ev,
        (tendsto_order.mp (hε_lim.comp hφ_atTop)).2 (δ / 2) (half_pos hδ_pos)]
        with k hk_bdd hk_meas hk_ε
      have hρ_le_δ : ρ ≤ δ := min_le_left _ _
      obtain ⟨x_pos, hx_pos_mem, hx_pos_est⟩ := exists_pt_in_Ioo_close_of_measure_lt huR_r <|
        (Measure.restrict_mono_set volume
          ((Ioo_subset_Ioo (by linarith) (by linarith)).trans h2δ_sub) _).trans_lt (by simpa)
      obtain ⟨x_neg, hx_neg_mem, hx_neg_est⟩ := exists_pt_in_Ioo_close_of_measure_lt huR_l <|
        (Measure.restrict_mono_set volume
          ((Ioo_subset_Ioo (by linarith) (by linarith)).trans h2δ_sub) _).trans_lt (by simpa)
      have hx_ord : x_neg < x_pos := hx_neg_mem.2.trans hx_pos_mem.1
      have hα_ge : a ≤ x₀ - 2 * δ := le_of_forall_pos_lt_add fun η hη ↦ by
        let z : ℝ := x₀ - 2 * δ + min (η / 2) δ
        have hz_mem : z ∈ Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) :=
          ⟨by dsimp [z]; linarith [lt_min (half_pos hη) hδ_pos],
            by dsimp [z]; linarith [min_le_right (η / 2) δ]⟩
        linarith [(hA_sub (h2δ_sub hz_mem)).1, min_le_left (η / 2) δ]
      have hβ_le : x₀ + 2 * δ ≤ b := le_of_forall_pos_lt_add fun η hη ↦ by
        let z : ℝ := x₀ + 2 * δ - min (η / 2) δ
        have hz_mem : z ∈ Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) :=
          ⟨by dsimp [z]; linarith [min_le_right (η / 2) δ],
            by dsimp [z]; linarith [lt_min (half_pos hη) hδ_pos]⟩
        linarith [(hA_sub (h2δ_sub hz_mem)).2, min_le_left (η / 2) δ]
      have hk_ε' : ε (φ k) < δ / 2 := hk_ε
      have hnonloc := two_mul_cohesiveF_half_setIntegral_le_nonlocal_subinterval
        hα_ge (by linarith) hβ_le hc₀ (hε_pos (φ k)) (hg_int (φ k))
        (Ioo_subset_Ioo (by linarith [hx_neg_mem.1]) (by linarith [hx_pos_mem.2]) :
          Ioo x_neg x_pos ⊆ _)
      have hsq_int : IntegrableOn (fun x ↦ (bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x) ^ 2)
          A volume := IntegrableOn.mono_set (hl2 (φ k)).integrable_sq hA_sub
      have hF_int : IntegrableOn
          (fun x ↦ cohesiveF c₀ (ε (φ k) * nonlocalAvg a b (ε (φ k)) (gSeq (φ k)) x)) A volume :=
        integrableOn_cohesiveF_nonlocalAvg hab (hε_pos (φ k)) (hg_int (φ k))
          (hA_sub.trans Ioo_subset_Icc_self)
      have hE_nn2 : 0 ≤ (ε (φ k))⁻¹ *
          ∫ x in A, cohesiveF c₀ (ε (φ k) * nonlocalAvg a b (ε (φ k)) (gSeq (φ k)) x) :=
        mul_nonneg (inv_nonneg.mpr (hε_pos (φ k)).le) (integral_nonneg fun x ↦
          cohesiveF_nonneg hc₀ (mul_nonneg (hε_pos (φ k)).le (nonlocalAvg_nonneg _ _ _ _ x)))
      have hsq_le_C₀ : ∫ x in A, (bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x) ^ 2 ≤ C₀ := by
        linarith [(ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mp hk_bdd]
      have hsub_A : Ioo x_neg x_pos ⊆ A :=
        (Ioo_subset_Ioo (by linarith [hx_neg_mem.1]) (by linarith [hx_pos_mem.2])).trans h2δ_sub
      have hsub_ab : Ioo x_neg x_pos ⊆ Ioo a b := hsub_A.trans hA_sub
      have hint_diff : IntegrableOn (fun x ↦ |bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x|)
          (Ioo x_neg x_pos) volume :=
        IntegrableOn.mono_set ((hl2 (φ k)).integrable one_le_two).norm hsub_ab
      have hftc : |v k x_pos - v k x_neg| ≤
          ∫ x in Ioo x_neg x_pos, |bvACDeriv a b (uSeq (φ k)) x| := by
        have hv_sub := absolutelyContinuousOnInterval_mono_sub (hv_ac k)
          (by linarith [hx_neg_mem.1]) hx_ord.le (by linarith [hx_pos_mem.2])
        rw [← hv_sub.integral_deriv_eq_sub, intervalIntegral.integral_of_le hx_ord.le,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact abs_integral_le_integral_abs.trans_eq <| integral_congr_ae <|
          (ae_restrict_of_ae_restrict_of_subset hsub_ab
            (MemW11Ioo.deriv_ae_eq_bvACDeriv hab (hv_ac k) (hv_ae k))).mono fun _ hx ↦
              congrArg abs hx
      have hcs : ∫ x in Ioo x_neg x_pos, |bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x| ≤
          Real.sqrt (2 * δ * C₀) :=
        setIntegral_abs_le_sqrt_mul (by linarith) hC₀_pos (by simp [Real.volume_Ioo])
          (by rw [Real.volume_real_Ioo_of_le hx_ord.le]; linarith [hx_pos_mem.2, hx_neg_mem.1])
          hint_diff (hsq_int.mono_set hsub_A)
          ((setIntegral_mono_set hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hsub_A)).trans hsq_le_C₀)
      have hg_lower : max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0 ≤
          ∫ x in Ioo x_neg x_pos, |gSeq (φ k) x| := by
        refine max_le ?_ (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
        have hint_u' : IntegrableOn (fun x ↦ |bvACDeriv a b (uSeq (φ k)) x|)
            (Ioo x_neg x_pos) volume :=
          IntegrableOn.mono_set (integrableOn_bvACDeriv a b (uSeq (φ k))).norm hsub_ab
        have hint_g : IntegrableOn (fun x ↦ |gSeq (φ k) x|) (Ioo x_neg x_pos) volume :=
          IntegrableOn.mono_set (hg_int (φ k)).norm hsub_ab
        have htri_int : ∫ x in Ioo x_neg x_pos, |bvACDeriv a b (uSeq (φ k)) x| ≤
            (∫ x in Ioo x_neg x_pos, |bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x|) +
              ∫ x in Ioo x_neg x_pos, |gSeq (φ k) x| := by
          rw [← integral_add hint_diff hint_g]
          exact setIntegral_mono hint_u' (hint_diff.add hint_g) fun x ↦ by
            simpa only [sub_add_cancel] using
              abs_add_le (bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x) (gSeq (φ k) x)
        have hj_tri : |approxJump u x₀| ≤ |v k x_pos - v k x_neg| + 2 * δ := by
          rw [hjump_eq, show uR.rightLim x₀ - uR.leftLim x₀ =
            (uR.rightLim x₀ - v k x_pos) + (v k x_pos - v k x_neg) +
              (v k x_neg - uR.leftLim x₀) by ring]
          linarith [abs_add_le ((uR.rightLim x₀ - v k x_pos) + (v k x_pos - v k x_neg))
            (v k x_neg - uR.leftLim x₀), abs_add_le (uR.rightLim x₀ - v k x_pos)
            (v k x_pos - v k x_neg), abs_sub_comm (uR.rightLim x₀) (v k x_pos)]
        linarith
      have hF_sub_A := setIntegral_mono_set hF_int
        (Eventually.of_forall fun x ↦ cohesiveF_nonneg hc₀
          (mul_nonneg (hε_pos (φ k)).le (nonlocalAvg_nonneg _ _ _ _ x)))
        (Eventually.of_forall h2δ_sub)
      refine ENNReal.ofReal_le_ofReal ?_
      have hnn1 : 0 ≤ ∫ x in A, (bvACDeriv a b (uSeq (φ k)) x - gSeq (φ k) x) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : 2 * cohesiveF c₀
            ((1 / 2) * max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0) ≤
          2 * cohesiveF c₀ ((1 / 2) * ∫ x in Ioo x_neg x_pos, |gSeq (φ k) x|) :=
        mul_le_mul_of_nonneg_left
          (monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left hg_lower (by norm_num))) zero_le_two
      have h2 := mul_le_mul_of_nonneg_left hF_sub_A (inv_nonneg.mpr (hε_pos (φ k)).le)
      linarith
    rw [← hφ_lim.liminf_eq]; exact le_liminf_of_le (by isBoundedDefault) hall
  have hcont : Continuous (fun δ : ℝ ↦ ENNReal.ofReal (2 * cohesiveF c₀
      ((1 / 2) * max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0))) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_cohesiveF c₀).comp
      (by fun_prop : Continuous fun δ : ℝ ↦
        (1 / 2 : ℝ) * max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0)))
  have hcont_lim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (2 * cohesiveF c₀
      ((1 / 2) * max (|approxJump u x₀| - 2 * δ - Real.sqrt (2 * δ * C₀)) 0)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump u x₀| / 2)))) := by
    have hval : ENNReal.ofReal (2 * cohesiveF c₀
        ((1 / 2) * max (|approxJump u x₀| - 2 * (0 : ℝ) - Real.sqrt (2 * 0 * C₀)) 0)) =
        ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump u x₀| / 2)) := by
      simp only [mul_zero, zero_mul, sub_zero, Real.sqrt_zero,
        max_eq_left (abs_nonneg (approxJump u x₀))]
      ring_nf
    rw [← hval]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hcont_lim (by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hrA_pos)] with δ hδ using h_for_δ δ hδ)

private lemma single_jump_le_seqGammaLiminfOnENNReal {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} (hu : MemBV volume (iooOpens a b) u)
    {A : Set ℝ} (hA_open : IsOpen A) (hA_sub : A ⊆ Ioo a b) {x₀ : ℝ} (hx₀ : x₀ ∈ A) :
    ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump u x₀| / 2)) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ A := by
  rw [seqGammaLiminfOnENNReal_def]
  refine le_iInf fun uSeq ↦ le_iInf fun γSeq ↦ le_iInf fun hconv ↦ ?_
  let F : ℕ → ℝ≥0∞ := fun n ↦ approxEnergyOnENNReal a b c₀ K (ε n) (uSeq n) (γSeq n) A
  by_cases htop : liminf F atTop = ⊤
  · rw [htop]; exact le_top
  obtain ⟨idx, hidx_lim, hidx_top⟩ := exists_seq_tendsto_liminf (u := F) (f := atTop)
  obtain ⟨ψ, hψ_mono, hφ_mono⟩ := strictMono_subseq_of_tendsto_atTop hidx_top
  let φ : ℕ → ℕ := idx ∘ ψ
  have hφ_lim : Tendsto (F ∘ φ) atTop (𝓝 (liminf F atTop)) := hidx_lim.comp hψ_mono.tendsto_atTop
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp <|
    (tendsto_order.mp hφ_lim).2 ⊤ (lt_top_iff_ne_top.mpr htop)
  let τ : ℕ → ℕ := fun k ↦ φ (k + k₀)
  have hτ_atTop : Tendsto τ atTop atTop := hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat k₀)
  have hτ_lim : Tendsto (F ∘ τ) atTop (𝓝 (liminf F atTop)) :=
    hφ_lim.comp (tendsto_add_atTop_nat k₀)
  have hadm : ∀ k, IsApproxAdmissible a b K (uSeq (τ k)) (γSeq (τ k)) := fun k ↦ by
    by_contra hnot
    exact (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).ne (approxEnergyOnENNReal_of_not_admissible hnot A)
  choose gSub hgSub_int hγSub_eq hgSub_l2 using
    fun k ↦ ((isApproxAdmissible_iff a b K _ _).mp (hadm k)).2.2
  have hu_meas : TendstoInMeasure (volume.restrict A)
      (fun k ↦ (uSeq (τ k) : ℝ → ℝ)) atTop (u : ℝ → ℝ) :=
    tendstoInMeasure_mono_set hA_sub <|
      (tendstoInMeasure_of_tendsto_Lp ((tendstoL1Flat_iff _ _ _ _ _ _).mp hconv).1).comp hτ_atTop
  have hloc := single_jump_le_liminf_local_energy hab hc₀ (fun k ↦ hε_pos (τ k))
    (hε_lim.comp hτ_atTop) hu hA_open hA_sub hx₀ hu_meas
    (fun k ↦ ((isApproxAdmissible_iff a b K _ _).mp (hadm k)).1) hgSub_int hgSub_l2
  have hF_eq : ∀ k, ENNReal.ofReal
      ((∫ x in A, (bvACDeriv a b (uSeq (τ k)) x - gSub k x) ^ 2) +
        (ε (τ k))⁻¹ * ∫ x in A, cohesiveF c₀ (ε (τ k) * nonlocalAvg a b (ε (τ k)) (gSub k) x)) =
      F (τ k) := fun k ↦ by
    have hadm_k := (isApproxAdmissible_iff a b K _ _).mp (hadm k)
    have heq := approxEnergyOn_eq_of_admissible hc₀ (hε_pos (τ k)) hadm_k.1 hadm_k.2.1
      (hgSub_int k) (hgSub_l2 k) hA_sub
    rw [← hγSub_eq k, approxEnergyOn_def] at heq
    have hnn : 0 ≤ (∫ x in A, (bvACDeriv a b (uSeq (τ k)) x - gSub k x) ^ 2) +
        (ε (τ k))⁻¹ * ∫ x in A, cohesiveF c₀ (ε (τ k) * nonlocalAvg a b (ε (τ k)) (gSub k) x) :=
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (hε_pos (τ k)).le) (integral_nonneg fun x ↦
          cohesiveF_nonneg hc₀ (mul_nonneg (hε_pos (τ k)).le (nonlocalAvg_nonneg _ _ _ _ x))))
    exact (EReal.coe_ennreal_injective
      (by rw [heq, EReal.coe_ennreal_ofReal, max_eq_left hnn])).symm
  simp_rw [hF_eq] at hloc
  change ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump (u : ℝ → ℝ) x₀| / 2)) ≤
    liminf (F ∘ τ) atTop at hloc
  rwa [hτ_lim.liminf_eq] at hloc

private lemma exists_disjoint_open_intervals_in_open {A : Set ℝ} (hA : IsOpen A)
    {T : Type*} (F : Finset T) (val : T → ℝ) (hinj : Injective val)
    (hmem : ∀ x ∈ F, val x ∈ A) :
    ∃ r : T → ℝ, (∀ x ∈ F, 0 < r x) ∧ (∀ x ∈ F, Ioo (val x - r x) (val x + r x) ⊆ A) ∧
      (F : Set T).PairwiseDisjoint (fun x ↦ Ioo (val x - r x) (val x + r x)) := by
  classical
  have hexA : ∀ x : T, ∃ δ > 0, x ∈ F → Ioo (val x - δ) (val x + δ) ⊆ A := fun x ↦ by
    by_cases hx : x ∈ F
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hA (val x) (hmem x hx)
      refine ⟨δ, hδ, fun _ y hy ↦ hsub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hx h)⟩
  choose δA hδA_pos hδA_sub using hexA
  let r' : T → ℝ := fun x ↦
    Finset.inf' (insert (δA x) ((F.erase x).image (fun y ↦ |val x - val y| / 2)))
      (Finset.insert_nonempty _ _) id
  refine ⟨r', fun x _ ↦ ?_, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]; intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hδA_pos x
    · obtain ⟨y, hy_er, rfl⟩ := Finset.mem_image.mp hd'
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hy_er).symm)))
  · have hle : r' x ≤ δA x := Finset.inf'_le _ (Finset.mem_insert_self _ _)
    exact (Ioo_subset_Ioo (by linarith) (by linarith)).trans (hδA_sub x hx)
  · rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
    have hrx : r' x ≤ |val x - val y| / 2 := Finset.inf'_le _ <| Finset.mem_insert_of_mem <|
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
    have hry : r' y ≤ |val y - val x| / 2 := Finset.inf'_le _ <| Finset.mem_insert_of_mem <|
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    rw [abs_sub_comm (val y)] at hry
    have hdist : |val x - val y| ≤ |val x - z| + |z - val y| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (val x - z) (z - val y)
    have hzx' : |val x - z| < r' x := abs_lt.mpr ⟨by linarith [hzx.2], by linarith [hzx.1]⟩
    have hzy' : |z - val y| < r' y := abs_lt.mpr ⟨by linarith [hzy.1], by linarith [hzy.2]⟩
    linarith

private lemma finset_sum_seqGammaLiminfOnENNReal_le {a b c₀ K : ℝ} {ε : ℕ → ℝ}
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {T : Type*} (F : Finset T) (U : T → Set ℝ)
    (hopen : ∀ x ∈ F, IsOpen (U x)) (hdisj : (F : Set T).PairwiseDisjoint U) :
    ∑ x ∈ F, seqGammaLiminfOnENNReal a b c₀ K ε u γ (U x) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ (⋃ x ∈ F, U x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert x₀ s hx₀ ih =>
    have hs_open : ∀ x ∈ s, IsOpen (U x) := fun x hx ↦ hopen x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert hx₀, Finset.set_biUnion_insert]
    exact (add_le_add le_rfl (ih hs_open
      (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert x₀ s))))).trans
      (seqGammaLiminfOnENNReal_superadditive (isOpen_biUnion hs_open).measurableSet
        (Set.disjoint_iUnion₂_right.mpr fun y hy ↦ hdisj (Finset.mem_insert_self x₀ s)
          (Finset.mem_insert_of_mem hy) (fun heq ↦ hx₀ (heq ▸ hy))))

/-- `ℝ≥0∞`-valued localized jump lower bound on `seqGammaLiminfOnENNReal` over any open subset
`A ⊆ (a, b)` for `u ∈ BV(a, b)`. -/
theorem jump_le_seqGammaLiminfOnENNReal {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} (γ : SignedMeasure (Ioo a b)) (hu : MemBV volume (iooOpens a b) u)
    {A : Set ℝ} (hA_open : IsOpen A) (hA_sub : A ⊆ Ioo a b) :
    2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump u x.1| / 2))) ≤
      seqGammaLiminfOnENNReal a b c₀ K ε u γ A := by
  let uFn : ℝ → ℝ := u
  change (2 : ℝ≥0∞) * (∑' x : {x : ℝ // x ∈ approxJumpSet a b uFn ∧ x ∈ A},
      ENNReal.ofReal (cohesiveF c₀ (|approxJump uFn x.1| / 2))) ≤
    seqGammaLiminfOnENNReal a b c₀ K ε u γ A
  rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
  refine iSup_le fun F ↦ ?_
  rw [Finset.mul_sum]
  obtain ⟨r, hr_pos, hr_sub, hr_disj⟩ := exists_disjoint_open_intervals_in_open hA_open F
    (fun x : {x : ℝ // x ∈ approxJumpSet a b uFn ∧ x ∈ A} ↦ x.1)
    (fun _ _ h ↦ Subtype.ext h) (fun x _ ↦ x.2.2)
  let I : {x : ℝ // x ∈ approxJumpSet a b uFn ∧ x ∈ A} → Set ℝ :=
    fun x ↦ Ioo (x.1 - r x) (x.1 + r x)
  refine ((Finset.sum_le_sum fun x hx ↦ ?_).trans
    (finset_sum_seqGammaLiminfOnENNReal_le F I (fun _ _ ↦ isOpen_Ioo) hr_disj)).trans
    (seqGammaLiminfOnENNReal_mono (iUnion₂_subset hr_sub))
  rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (cohesiveF c₀ (|approxJump uFn x.1| / 2)) =
      ENNReal.ofReal (2 * cohesiveF c₀ (|approxJump uFn x.1| / 2)) by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]]
  exact single_jump_le_seqGammaLiminfOnENNReal hab hc₀ hε_pos hε_lim hu isOpen_Ioo
    ((hr_sub x hx).trans hA_sub) ⟨by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩

private lemma summable_cohesiveF_jump_sub {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀) {u : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (A : Set ℝ) :
    Summable (fun x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A} ↦
      cohesiveF c₀ (|approxJump u x.1| / 2)) := by
  classical
  obtain ⟨-, hsum_abs, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  have hsum_all : Summable (fun x : approxJumpSet a b u ↦
      cohesiveF c₀ (|approxJump u x.1| / 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
      (fun _ ↦ (cohesiveF_le_mul hc₀ _).trans_eq (by ring)) (hsum_abs.mul_left (c₀ / 2))
  let emb : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A} ↪ approxJumpSet a b u :=
    ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x₁ x₂ h ↦
      Subtype.ext (congrArg (fun z : approxJumpSet a b u ↦ z.1) h)⟩
  refine summable_of_sum_le
    (c := ∑' y : approxJumpSet a b u, cohesiveF c₀ (|approxJump u y.1| / 2))
    (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity)) fun F ↦ ?_
  calc ∑ x ∈ F, cohesiveF c₀ (|approxJump u x.1| / 2)
      = ∑ y ∈ F.map emb, cohesiveF c₀ (|approxJump u y.1| / 2) :=
        (Finset.sum_map F emb
          fun y : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u y.1| / 2)).symm
    _ ≤ ∑' y : approxJumpSet a b u, cohesiveF c₀ (|approxJump u y.1| / 2) :=
        hsum_all.sum_le_tsum (F.map emb) fun _ _ ↦ cohesiveF_nonneg hc₀ (by positivity)

/-- Localized jump lower bound on `seqGammaLiminfOn` over any open subset `A ⊆ (a, b)` for
`u ∈ BV(a, b)`. -/
theorem jump_le_seqGammaLiminfOn {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L1Ioo a b} (γ : SignedMeasure (Ioo a b)) (hu : MemBV volume (iooOpens a b) u)
    {A : Set ℝ} (hA_open : IsOpen A) (hA_sub : A ⊆ Ioo a b) :
    ((2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b u ∧ x ∈ A},
        cohesiveF c₀ (|approxJump u x.1| / 2) : ℝ) : EReal) ≤
      seqGammaLiminfOn a b c₀ K ε u γ A := by
  let uFn : ℝ → ℝ := u
  have hterm_nn : ∀ x : {x : ℝ // x ∈ approxJumpSet a b uFn ∧ x ∈ A},
      0 ≤ cohesiveF c₀ (|approxJump uFn x.1| / 2) :=
    fun _ ↦ cohesiveF_nonneg hc₀ (div_nonneg (abs_nonneg _) zero_le_two)
  have hsum_A := summable_cohesiveF_jump_sub hab hc₀ hu A
  let S : ℝ := 2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b uFn ∧ x ∈ A},
    cohesiveF c₀ (|approxJump uFn x.1| / 2)
  have hS_nn : 0 ≤ S := mul_nonneg zero_le_two (tsum_nonneg hterm_nn)
  have htsum_enn : ENNReal.ofReal S =
      (2 : ℝ≥0∞) * ∑' x : {x : ℝ // x ∈ approxJumpSet a b uFn ∧ x ∈ A},
        ENNReal.ofReal (cohesiveF c₀ (|approxJump uFn x.1| / 2)) := by
    dsimp only [S]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_A]
  have hS_ereal : (S : EReal) = (ENNReal.ofReal S).toEReal := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hS_nn]
  change (S : EReal) ≤ seqGammaLiminfOn a b c₀ K ε u γ A
  rw [hS_ereal, ← toEReal_seqGammaLiminfOnENNReal, EReal.coe_ennreal_le_coe_ennreal_iff, htsum_enn]
  exact jump_le_seqGammaLiminfOnENNReal hab hc₀ hε_pos hε_lim γ hu hA_open hA_sub

end Papers.arxiv_2106_06470
